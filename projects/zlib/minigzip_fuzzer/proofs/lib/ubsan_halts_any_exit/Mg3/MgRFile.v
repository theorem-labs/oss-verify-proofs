(** * Mg3.MgRFile — a file read through a read fd, in GzStW's ghost (       , minigzip S3, 2026-11-03)

    [rfile s fd p F off]: [fd] is a read fd (lps's FdFile) on [p] at offset [off], and [p] holds [F].  A read of [n]
    bytes through it is answered with [F]'s next [min n (|F| - off)] bytes ([read_resW]), and the offset moves by
    their number: [c_read_rfile].  minigzip's .gz file is read this way by gzread's gz_load. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* #2049 (       m11): a read fd holds an INODE (State.FdFile i off), so the file is named by its inode and its
   bytes are the inode's (was: the path and fs_lookup) *)
Definition rfile (s : GSt) (fd : Z) (p : Fs.ino) (F : list Z) (off : Z) : Prop :=
  gfd s fd = Some (FdFile p (Z_to_bv 64 off)) /\ fs_ino_data (gs_fs s) p = gz_bytes F
  /\ 0 <= off <= zlen F /\ zlen F < 2 ^ 62 /\ Forall (fun b => 0 <= b < 256) F.

Lemma map_unsigned_gz_bytes : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (gz_bytes l) = l.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity|]. inversion H as [|b0 l0 Hb Hl]; subst.
  cbn [gz_bytes map]. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  f_equal. exact (IH Hl).
Qed.

(** The ghost outside the read fd [fd] is kept: the files, and every other fd. *)
Definition rq (fd : Z) (s0 s : GSt) : Prop :=
  gs_fs s = gs_fs s0 /\ forall k, k <> Z_to_bv 64 fd -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k.

Lemma rq_refl : forall fd s, rq fd s s. Proof. intros fd s. split; [reflexivity| intros; reflexivity]. Qed.

Lemma rq_trans : forall fd s0 s1 s2, rq fd s0 s1 -> rq fd s1 s2 -> rq fd s0 s2.
Proof.
  intros fd s0 s1 s2 [F1 K1] [F2 K2]. split; [congruence|]. intros k Hk. rewrite (K2 k Hk). exact (K1 k Hk).
Qed.

Lemma gq_rq : forall fd s0 s, gq s0 s -> rq fd s0 s.
Proof. intros fd s0 s [E1 E2]. split; [exact E2|]. intros k _. rewrite E1. reflexivity. Qed.

Lemma rq_gq : forall fd s0 s1 s2, rq fd s0 s1 -> gq s1 s2 -> rq fd s0 s2.
Proof. intros fd s0 s1 s2 H1 H2. exact (rq_trans fd s0 s1 s2 H1 (gq_rq fd s1 s2 H2)). Qed.

Lemma rfile_gq : forall s0 s fd p F off, gq s0 s -> rfile s0 fd p F off -> rfile s fd p F off.
Proof. intros s0 s fd p F off [E1 E2] (G & Fp & R). unfold rfile, gfd in *. rewrite E1, E2. exact (conj G (conj Fp R)). Qed.

(** A step that keeps [gq] keeps any [gq]-stable invariant. *)
Lemma SALL_gq_stable : forall {A} (Inv : GSt -> Prop) (m : @M GSt A) (P : A -> GSt -> Prop),
  (forall s s', gq s s' -> Inv s -> Inv s') ->
  (forall s1, SALL (gq s1) m (fun a s => gq s1 s /\ P a s)) ->
  SALL Inv m (fun a s => Inv s /\ P a s).
Proof.
  intros A Inv m P HS H s Hs. eapply all_ret_mono; [| exact (H s s (gq_refl s))].
  intros [|[a s']]; cbn; [intros; exact I|]. intros [Hq HP]. exact (conj (HS s s' Hq Hs) HP).
Qed.

Lemma SALL_gq_stable' : forall {A} (Inv : GSt -> Prop) (m : @M GSt A),
  (forall s s', gq s s' -> Inv s -> Inv s') ->
  (forall s1, SALL (gq s1) m (fun _ => gq s1)) ->
  SALL Inv m (fun _ s => Inv s).
Proof.
  intros A Inv m HS H s Hs. eapply all_ret_mono; [| exact (H s s (gq_refl s))].
  intros [|[a s']]; cbn; [intros; exact I|]. intros Hq. exact (HS s s' Hq Hs).
Qed.

(** The read side's ghost invariant: [fd] reads [F] at [off]; the rest of the ghost is [s0]'s. *)
Definition rst (fd : Z) (p : Fs.ino) (F : list Z) (s0 : GSt) (off : Z) (s : GSt) : Prop :=
  rfile s fd p F off /\ rq fd s0 s.

Lemma rst_gq : forall fd p F s0 off s s', gq s s' -> rst fd p F s0 off s -> rst fd p F s0 off s'.
Proof. intros fd p F s0 off s s' Hq [Hr Hk]. split; [exact (rfile_gq s s' fd p F off Hq Hr)| exact (rq_gq fd s0 s s' Hk Hq)]. Qed.

Section RFile.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).

(** One read through a read fd: [F]'s next bytes, the offset moved past them. *)
Theorem c_read_rfile : forall (s0 : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  rfile s0 fd p F off -> fd_rangeb fd = true -> 0 < n <= 0x7ffff000 ->
  SALL (fun s => s = s0) (c_read gops fd n)
    (fun r s' => r = inl (zlen (lsub F off n), lsub F off n) /\ rfile s' fd p F (off + zlen (lsub F off n))
                 /\ rq fd s0 s').
Proof.
  intros s0 fd n p F off (Gf & Fp & Ho & HF & Hb) Hfd Hn.
  set (bs := lsub F off n).
  assert (Hbs : zlen bs = Z.min n (zlen F - off)).
  { unfold bs, lsub. unfold zlen in *. rewrite length_firstn, length_skipn. lia. }
  assert (Erd : read_resW s0 fd n = Some (zlen bs, gz_bytes bs,
             set_ghost (fd_insert (gs_fds s0) (Z_to_bv 64 fd) (FdFile p (Z_to_bv 64 off + len_word (gz_bytes bs))%bv))
                       (gs_fs s0) s0)).
  { unfold read_resW. cbv zeta. unfold gfd in Gf. rewrite Gf.
    replace (rw_pos_einvalb (Z_to_bv 64 off) n) with false.
    2:{ symmetry. unfold rw_pos_einvalb. rewrite unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite Fp.
    assert (Efr : file_read (gz_bytes F) (Z_to_bv 64 off) (Z_to_bv 64 n) = gz_bytes bs).
    { rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
      unfold bs, lsub, gz_bytes. rewrite skipn_map, firstn_map. reflexivity. }
    rewrite Efr. unfold zlen. rewrite gz_bytes_length. reflexivity. }
  unfold c_read. cbn [gsys_read gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun r s => r = (zlen bs, bs) /\ rfile s fd p F (off + zlen bs) /\ rq fd s0 s).
  - unfold g_sys_readW. apply SALL_get. intros s1.
    eapply SALL_pre with (Inv := fun s => s = s0 /\ s1 = s0); [intros s [-> ->]; split; reflexivity|].
    intros s [-> ->]. rewrite Hfd. replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). cbn [andb]. rewrite Erd.
    unfold pick_z.
    eapply (SALL_bind (fun s => s = s0)) with (Q := fun _ s => s = s0); [| | reflexivity].
    + eapply SALL_bind with (Q := fun _ s => s = s0); [apply SALL_pick; intros s bs' Hs; exact Hs|].
      intros bs'. apply SALL_ret. intros s Hs; exact Hs.
    + intros B. eapply SALL_bind with (Q := fun _ s => s = s0).
      * apply SALL_sys. intros s rsp a Hs _. exact Hs.
      * intros []. eapply SALL_bind with (Q := fun _ s => rfile s fd p F (off + zlen bs) /\ rq fd s0 s).
        -- apply SALL_put. intros s _. split; [split; [| split; [exact Fp| split; [| split; [exact HF| exact Hb]]]]|].
           ++ rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. f_equal. f_equal.
              apply bv_eq. rewrite bv_add_unsigned. unfold len_word. rewrite gz_bytes_length.
              rewrite !unsigned_lit by (unfold zlen in *; lia).
              rewrite bv_wrap_small by (unfold bv_modulus, zlen in *; lia). unfold zlen. lia.
           ++ unfold zlen in *. lia.
           ++ split; [reflexivity|]. intros k Hk. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
              destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
        -- intros []. apply SALL_ret. intros s Hs. split; [| exact Hs].
           rewrite map_unsigned_gz_bytes; [reflexivity|]. unfold bs. apply lsub_bytes. exact Hb.
  - intros [r bs']. cbv beta iota. apply SALL_ret. intros s [E Hs]. injection E as -> ->.
    split; [| exact Hs]. unfold sys_failed.
    replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; unfold zlen; lia).
    rewrite andb_false_r. reflexivity.
Qed.

(** The same, inside the read side's ghost invariant. *)
Theorem c_read_rst : forall (s0 : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  fd_rangeb fd = true -> 0 < n <= 0x7ffff000 ->
  SALL (rst fd p F s0 off) (c_read gops fd n)
    (fun r s' => r = inl (zlen (lsub F off n), lsub F off n) /\ rst fd p F s0 (off + zlen (lsub F off n)) s').
Proof.
  intros s0 fd n p F off Hfd Hn s [Hr Hq].
  eapply all_ret_mono; [| exact (c_read_rfile s fd n p F off Hr Hfd Hn s eq_refl)].
  intros [|[r s']]; cbn; [intros; exact I|]. intros (E & Hr' & Hq'). split; [exact E|].
  split; [exact Hr'| exact (rq_trans fd s0 s s' Hq Hq')].
Qed.

(** The same for any fd number: off lps's fd range the read is [munr] (no leaf). *)
Theorem c_read_rst_any : forall (s0 : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  0 < n <= 0x7ffff000 ->
  SALL (rst fd p F s0 off) (c_read gops fd n)
    (fun r s' => r = inl (zlen (lsub F off n), lsub F off n) /\ rst fd p F s0 (off + zlen (lsub F off n)) s').
Proof.
  intros s0 fd n p F off Hn. destruct (fd_rangeb fd) eqn:Hfd; [exact (c_read_rst s0 fd n p F off Hfd Hn)|].
  unfold c_read. cbn [gsys_read gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun _ _ => False).
  - unfold g_sys_readW. apply SALL_get. intros s1. rewrite Hfd. cbn [andb]. apply SALL_unr.
  - intros a s [].
Qed.

End RFile.
