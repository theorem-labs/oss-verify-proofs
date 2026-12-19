(** * Mg3.MgStdioR — musl stdio's reads, in        's GzStdioMg model (       , minigzip S3, 2026-11-03)

    On a read fd that reads [F] at [off] ([MgRFile.rst]): read(2) and readv(2) at the syscall level answer [F]'s next
    bytes and move the offset ([readW_rst], [readv2W_rst]); fread on a read FILE returns the file's next
    [min n (|F| - pos)] bytes ([mg_fread_rf]), the FILE's buffer holding the bytes read ahead ([rfF]). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWClose MgRFile MgRLoad MgROpen
  MgStdioF MgGzLemmas MgRDecomp.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section StdioR.
Context {CE__ : Ceiling}.

(** lps's read answer on a read fd: [F]'s next bytes, the offset moved past them. *)
Lemma read_resW_rf : forall (s : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  rfile s fd p F off -> 0 < n <= 0x7ffff000 ->
  exists s', read_resW s fd n = Some (zlen (lsub F off n), gz_bytes (lsub F off n), s')
             /\ rfile s' fd p F (off + zlen (lsub F off n)) /\ rq fd s s' /\ gs_p s' = gs_p s.
Proof.
  intros s fd n p F off (Gf & Fp & Ho & HF & Hb) Hn.
  set (bs := lsub F off n).
  assert (Hbs : zlen bs = Z.min n (zlen F - off)) by (unfold bs; apply lsub_zlen_min; lia).
  exists (set_ghost (fd_insert (gs_fds s) (Z_to_bv 64 fd) (FdFile p (Z_to_bv 64 off + len_word (gz_bytes bs))%bv))
                    (gs_fs s) s).
  split.
  { unfold read_resW. cbv zeta. unfold gfd in Gf. rewrite Gf.
    replace (rw_pos_einvalb (Z_to_bv 64 off) n) with false.
    2:{ symmetry. unfold rw_pos_einvalb. rewrite unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite Fp.
    assert (Efr : file_read (gz_bytes F) (Z_to_bv 64 off) (Z_to_bv 64 n) = gz_bytes bs).
    { rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
      unfold bs, lsub, gz_bytes. rewrite skipn_map, firstn_map. reflexivity. }
    rewrite Efr. unfold zlen. rewrite gz_bytes_length. reflexivity. }
  split.
  { split; [| split; [exact Fp| split; [| split; [exact HF| exact Hb]]]].
    - rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. f_equal. f_equal.
      apply bv_eq. rewrite bv_add_unsigned. unfold len_word. rewrite gz_bytes_length.
      rewrite !unsigned_lit by (unfold zlen in *; lia).
      rewrite bv_wrap_small by (unfold bv_modulus, zlen in *; lia). unfold zlen. lia.
    - unfold zlen in *. lia. }
  split; [| reflexivity].
  split; [reflexivity|]. intros k Hk. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
  destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
Qed.

Lemma rfile_bytes : forall s fd p F off, rfile s fd p F off -> Forall (fun b => 0 <= b < 256) F.
Proof. intros s fd p F off (_ & _ & _ & _ & H). exact H. Qed.

(** read(2) at the syscall on a read fd. *)
Theorem readW_rst : forall (s0 : GSt) (fd n : Z) (p : Fs.ino) (F : list Z) (off : Z),
  0 < n <= 0x7ffff000 ->
  SALL (rst fd p F s0 off) (g_sys_readW fd n)
    (fun r s => r = (zlen (lsub F off n), lsub F off n) /\ rst fd p F s0 (off + zlen (lsub F off n)) s).
Proof.
  intros s0 fd n p F off Hn. unfold g_sys_readW. apply SALL_get. intros s1.
  eapply SALL_pre with (Inv := fun s => s = s1 /\ rst fd p F s0 off s1); [intros s [H ->]; split; [reflexivity| exact H]|].
  apply SALL_hypC. intros [Hr Hq].
  destruct (read_resW_rf s1 fd n p F off Hr Hn) as (s' & Erd & Hr' & Hq' & _).
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)); [| apply SALL_unr].
  rewrite Erd. unfold pick_z.
  eapply SALL_bind with (Q := fun _ s => s = s1).
  { eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_pick; intros s bs Hs; exact Hs|].
    intros bs. apply SALL_ret. intros s Hs; exact Hs. }
  intros B. eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
  intros [].
  eapply SALL_bind with (Q := fun _ s => s = s'); [apply SALL_put; intros s _; reflexivity|].
  intros []. apply SALL_ret. intros s ->. split.
  - rewrite map_unsigned_gz_bytes; [reflexivity|]. apply lsub_bytes. exact (rfile_bytes _ _ _ _ _ Hr).
  - split; [exact Hr'| exact (rq_trans fd s0 s1 s' Hq Hq')].
Qed.

(** readv(2) of two vectors at the syscall on a read fd: read's answer for their total. *)
Theorem readv2W_rst : forall (s0 : GSt) (fd n0 n1 : Z) (p : Fs.ino) (F : list Z) (off : Z),
  0 < n0 -> 0 < n1 -> n0 + n1 <= 0x7ffff000 ->
  SALL (rst fd p F s0 off) (g_sys_readv2W fd n0 n1)
    (fun r s => r = (zlen (lsub F off (n0 + n1)), lsub F off (n0 + n1))
                /\ rst fd p F s0 (off + zlen (lsub F off (n0 + n1))) s).
Proof.
  intros s0 fd n0 n1 p F off H0 H1 Hn. unfold g_sys_readv2W. apply SALL_get. intros s1.
  eapply SALL_pre with (Inv := fun s => s = s1 /\ rst fd p F s0 off s1); [intros s [H ->]; split; [reflexivity| exact H]|].
  apply SALL_hypC. intros [Hr Hq].
  destruct (read_resW_rf s1 fd (n0 + n1) p F off Hr ltac:(lia)) as (s' & Erd & Hr' & Hq' & _).
  destruct (fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000)); [| apply SALL_unr].
  rewrite Erd. unfold pick_z.
  eapply SALL_bind with (Q := fun _ s => s = s1).
  { eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_pick; intros s bs Hs; exact Hs|].
    intros bs. apply SALL_ret. intros s Hs; exact Hs. }
  intros B0.
  eapply SALL_bind with (Q := fun _ s => s = s1).
  { eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_pick; intros s bs Hs; exact Hs|].
    intros bs. apply SALL_ret. intros s Hs; exact Hs. }
  intros B1. eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
  intros [].
  eapply SALL_bind with (Q := fun _ s => s = s'); [apply SALL_put; intros s _; reflexivity|].
  intros []. apply SALL_ret. intros s ->. split.
  - rewrite map_unsigned_gz_bytes; [reflexivity|]. apply lsub_bytes. exact (rfile_bytes _ _ _ _ _ Hr).
  - split; [exact Hr'| exact (rq_trans fd s0 s1 s' Hq Hq')].
Qed.

(** A read FILE on [p], which holds [F], at position [pos]: the fd reads at [off], the buffer holds the bytes
    between; at end-of-file the fd is at the end. *)
Definition rfF (s : GSt) (f : mfile) (p : Fs.ino) (F : list Z) (pos : Z) : Prop :=
  mf_wr f = false /\ exists off, rfile s (mf_fd f) p F off /\ 0 <= pos <= off
  /\ mf_buf f = lsub F pos (off - pos) /\ (mf_eof f = true -> off = zlen F).

(** The FILE's own fields (its block, fd and direction) and the ghost outside its fd, from [s0]. *)
Definition rkeep (f0 : mfile) (s0 : GSt) (f : mfile) (s : GSt) : Prop :=
  mf_fd f = mf_fd f0 /\ mf_ptr f = mf_ptr f0 /\ mf_wr f = mf_wr f0 /\ rq (mf_fd f0) s0 s.

Lemma rkeep_trans : forall f0 s0 f1 s1 f2 s2, rkeep f0 s0 f1 s1 -> rkeep f1 s1 f2 s2 -> rkeep f0 s0 f2 s2.
Proof.
  intros f0 s0 f1 s1 f2 s2 (E1 & E2 & E3 & Q1) (F1 & F2 & F3 & Q2). split; [congruence|]. split; [congruence|].
  split; [congruence|]. rewrite E1 in Q2. exact (rq_trans _ _ _ _ Q1 Q2).
Qed.

Lemma rfF_off : forall s f p F pos, rfF s f p F pos -> 0 <= pos <= zlen F.
Proof. intros s f p F pos (_ & off & (_ & _ & Ho & _) & Hp & _). lia. Qed.

(** __stdio_read on a read FILE with nothing buffered: the next [min len (|F| - pos)] bytes. *)
Theorem mg_stdio_read_rf : forall (s0 : GSt) (f : mfile) (p : Fs.ino) (F : list Z) (pos len : Z),
  rfF s0 f p F pos -> mf_buf f = [] -> 1 <= len <= 0x7ffff000 - FBUFSIZ ->
  SALL (fun s => s = s0) (mg_stdio_read f len)
    (fun r s => fst r = lsub F pos (Z.min len (zlen F - pos))
                /\ rfF s (snd r) p F (pos + Z.min len (zlen F - pos)) /\ rkeep f s0 (snd r) s
                /\ (mf_buf (snd r) = [] \/ Z.min len (zlen F - pos) = len)
                /\ (Z.min len (zlen F - pos) = 0 -> mf_eof (snd r) = true)).
Proof.
  intros s0 f p F pos len (Hwr & off & Hr & Hp & Hb & He) Hb0 Hlen.
  assert (Ho : 0 <= off <= zlen F) by (destruct Hr as (_ & _ & H & _); exact H).
  assert (Epos : pos = off).
  { rewrite Hb0 in Hb. symmetry in Hb. apply (f_equal zlen) in Hb. rewrite lsub_zlen_min in Hb by lia.
    change (zlen (@nil Z)) with 0 in Hb. lia. }
  subst pos.
  set (L := if len =? 1 then FBUFSIZ else len - 1 + FBUFSIZ).
  assert (HL : len <= L /\ 0 < L <= 0x7ffff000) by (unfold L, FBUFSIZ in *; destruct (len =? 1) eqn:E;
                                                   [apply Z.eqb_eq in E; lia| lia]).
  unfold mg_stdio_read.
  eapply SALL_bind with (Q := fun r s => r = (zlen (lsub F off L), lsub F off L) /\ rst (mf_fd f) p F s0 (off + zlen (lsub F off L)) s).
  { apply (SALL_pre (rst (mf_fd f) p F s0 off)); [intros s ->; split; [exact Hr| apply rq_refl]|].
    unfold L. destruct (len =? 1) eqn:E1.
    - apply readW_rst. unfold FBUFSIZ. lia.
    - replace (len - 1 + FBUFSIZ) with ((len - 1) + FBUFSIZ) by lia. apply readv2W_rst; unfold FBUFSIZ in *; [| lia| lia].
      apply Z.eqb_neq in E1. lia. }
  intros [r bs]. cbv beta iota. apply SALL_pure_l. intros E. injection E as -> ->.
  assert (Ez : zlen (lsub F off L) = Z.min L (zlen F - off)) by (apply lsub_zlen_min; lia).
  replace (zlen (lsub F off L) <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
  apply SALL_point. intros s1 [Hr1 Hq1].
  destruct (zlen (lsub F off L) =? 0) eqn:E0; cbv iota.
  - apply Z.eqb_eq in E0. assert (EF : zlen F - off = 0) by lia.
    apply SALL_ret. intros s ->. cbn [fst snd]. rewrite EF. replace (Z.min len 0) with 0 by lia.
    rewrite Z.add_0_r, lsub_zero. split; [reflexivity|]. split.
    + split; [exact Hwr|]. exists off. rewrite E0, Z.add_0_r in Hr1. split; [exact Hr1|]. split; [lia|].
      split; [cbn [mf_buf mf_with_eof]; rewrite Hb0, Z.sub_diag; reflexivity| intros _; lia].
    + split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| exact Hq1]]]|].
      split; [left; exact Hb0| intros _; reflexivity].
  - apply Z.eqb_neq in E0.
    destruct (zlen (lsub F off L) <=? len - 1) eqn:E1; cbv iota.
    + apply Z.leb_le in E1. assert (Em : Z.min len (zlen F - off) = zlen F - off) by lia.
      apply SALL_ret. intros s ->. cbn [fst snd]. rewrite Em.
      assert (EL : lsub F off L = lsub F off (zlen F - off)).
      { rewrite (lsub_min F off L) by lia. f_equal. lia. }
      split; [exact EL|]. split.
      * split; [exact Hwr|]. exists (off + zlen (lsub F off L)). split; [exact Hr1|]. split; [lia|].
        split; [rewrite Hb0; replace (off + zlen (lsub F off L) - (off + (zlen F - off))) with 0 by lia; reflexivity|].
        intros Hee. apply He in Hee. lia.
      * split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| exact Hq1]]]|].
        split; [left; exact Hb0| intros; lia].
    + apply Z.leb_gt in E1. assert (Em : Z.min len (zlen F - off) = len) by lia.
      apply SALL_ret. intros s ->. cbn [fst snd]. rewrite Em.
      split.
      { unfold lsub. rewrite firstn_firstn. f_equal. lia. }
      split.
      * split; [exact Hwr|]. exists (off + zlen (lsub F off L)). split; [exact Hr1|]. split; [lia|].
        split; [cbn [mf_buf mf_with_buf]|].
        -- rewrite skipn_lsub by lia. rewrite (lsub_min F (off + len) (L - len)) by lia. f_equal. lia.
        -- cbn [mf_eof mf_with_buf]. intros Hee. apply He in Hee. lia.
      * split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| exact Hq1]]]|].
        split; [right; reflexivity| intros; lia].
Qed.

Lemma rkeep_refl : forall f s, rkeep f s f s.
Proof. intros f s. split; [reflexivity| split; [reflexivity| split; [reflexivity| apply rq_refl]]]. Qed.

(** fread's loop once the buffer is empty: the next [min len (|F| - pos)] bytes. *)
Theorem mg_fread_loop_rf : forall (fuel : nat) (s0 : GSt) (f : mfile) (p : Fs.ino) (F : list Z) (pos len : Z),
  rfF s0 f p F pos -> (mf_buf f = [] \/ len <= 0) -> len <= 0x7ffff000 - FBUFSIZ ->
  SALL (fun s => s = s0) (mg_fread_loop fuel f len)
    (fun r s => fst r = lsub F pos (Z.min (Z.max 0 len) (zlen F - pos))
                /\ rfF s (snd r) p F (pos + Z.min (Z.max 0 len) (zlen F - pos)) /\ rkeep f s0 (snd r) s).
Proof.
  induction fuel as [|fuel IH]; intros s0 f p F pos len Hf Hb Hl.
  { cbn [mg_fread_loop]. apply SALL_unr. }
  pose proof (rfF_off _ _ _ _ _ Hf) as Hpos.
  cbn [mg_fread_loop]. destruct (len <=? 0) eqn:El; cbv iota.
  { apply Z.leb_le in El. apply SALL_ret. intros s ->. cbn [fst snd].
    replace (Z.min (Z.max 0 len) (zlen F - pos)) with 0 by lia. rewrite Z.add_0_r, lsub_zero.
    split; [reflexivity|]. split; [exact Hf| apply rkeep_refl]. }
  apply Z.leb_gt in El. destruct Hb as [Hb|Hb]; [| lia].
  destruct (mf_eof f) eqn:Ee; cbv iota.
  { pose proof Hf as (_ & off & Hr & Hp & Hbf & He). specialize (He Ee).
    assert (Epos : pos = zlen F).
    { rewrite Hb in Hbf. symmetry in Hbf. apply (f_equal zlen) in Hbf. rewrite lsub_zlen_min in Hbf by lia.
      change (zlen (@nil Z)) with 0 in Hbf. lia. }
    apply SALL_ret. intros s ->. cbn [fst snd].
    replace (Z.min (Z.max 0 len) (zlen F - pos)) with 0 by lia. rewrite Z.add_0_r, lsub_zero.
    split; [reflexivity|]. split; [exact Hf| apply rkeep_refl]. }
  eapply SALL_bind; [exact (mg_stdio_read_rf s0 f p F pos len Hf Hb ltac:(lia))|].
  intros [bs f']. cbv beta iota. apply SALL_point. intros s1 (Ebs & Hf1 & Hk1 & Hbuf1 & Heof1).
  cbn [fst snd] in Ebs, Hf1, Hk1, Hbuf1, Heof1.
  set (m := Z.min len (zlen F - pos)) in *.
  assert (Hm : 0 <= m <= zlen F - pos) by (unfold m; lia).
  assert (Ezb : zlen bs = m) by (rewrite Ebs; rewrite lsub_zlen_min by lia; lia).
  destruct (zlen bs =? 0) eqn:Ez; cbv iota.
  - apply Z.eqb_eq in Ez. apply SALL_ret. intros s ->. cbn [fst snd].
    replace (Z.max 0 len) with len by lia. fold m. assert (Em : m = 0) by lia. rewrite Em, Z.add_0_r, lsub_zero.
    split; [reflexivity|]. rewrite Em, Z.add_0_r in Hf1. split; [exact Hf1| exact Hk1].
  - apply Z.eqb_neq in Ez.
    assert (Hb2 : mf_buf f' = [] \/ len - zlen bs <= 0) by (destruct Hbuf1 as [H|H]; [left; exact H| right; lia]).
    eapply SALL_bind; [exact (IH s1 f' p F (pos + m) (len - zlen bs) Hf1 Hb2 ltac:(lia))|].
    intros [rest f'']. cbv beta iota. apply SALL_ret. intros s (Er & Hf2 & Hk2). cbn [fst snd] in *.
    rewrite Ezb in Er, Hf2.
    assert (E2 : Z.min (Z.max 0 (len - m)) (zlen F - (pos + m)) = 0) by (unfold m; lia).
    rewrite E2 in Er, Hf2. rewrite lsub_zero in Er. rewrite Z.add_0_r in Hf2. subst rest.
    replace (Z.max 0 len) with len by lia. fold m. rewrite app_nil_r.
    split; [exact Ebs|]. split; [exact Hf2|]. exact (rkeep_trans _ _ _ _ _ _ Hk1 Hk2).
Qed.

(** fread(buf, 1, n, f) on a read FILE: the next [min n (|F| - pos)] bytes. *)
Theorem mg_fread_rf : forall (s0 : GSt) (f : mfile) (p : Fs.ino) (F : list Z) (pos n : Z),
  rfF s0 f p F pos -> 0 <= n <= 0x7ffff000 - FBUFSIZ ->
  SALL (fun s => s = s0) (mg_fread f n)
    (fun r s => fst r = lsub F pos (Z.min n (zlen F - pos))
                /\ rfF s (snd r) p F (pos + Z.min n (zlen F - pos)) /\ rkeep f s0 (snd r) s).
Proof.
  intros s0 f p F pos n Hf Hn. pose proof Hf as (Hwr & off & Hr & Hp & Hbf & He).
  pose proof (rfF_off _ _ _ _ _ Hf) as Hpos.
  assert (Ho : 0 <= off <= zlen F) by (destruct Hr as (_ & _ & H & _); exact H).
  assert (Hzb : zlen (mf_buf f) = off - pos) by (rewrite Hbf; rewrite lsub_zlen_min by lia; lia).
  unfold mg_fread. cbv zeta.
  set (k := Z.min (zlen (mf_buf f)) n).
  assert (Hk : 0 <= k <= off - pos /\ k <= n) by (unfold k; lia).
  set (f1 := mf_with_buf (skipn (Z.to_nat k) (mf_buf f)) f).
  assert (Hf1 : rfF s0 f1 p F (pos + k)).
  { split; [exact Hwr|]. exists off. split; [exact Hr|]. split; [lia|].
    split; [| exact He]. cbn [f1 mf_buf mf_with_buf]. rewrite Hbf, skipn_lsub by lia. f_equal. lia. }
  assert (Hb1 : mf_buf f1 = [] \/ n - k <= 0).
  { destruct (Z.le_ge_cases (zlen (mf_buf f)) n) as [H|H].
    - left. cbn [f1 mf_buf mf_with_buf]. apply skipn_all2. unfold k, zlen in *. lia.
    - right. unfold k. lia. }
  eapply SALL_bind; [exact (mg_fread_loop_rf (S (Z.to_nat (n - k))) s0 f1 p F (pos + k) (n - k) Hf1 Hb1 ltac:(lia))|].
  intros [rest f']. cbv beta iota. apply SALL_ret. intros s (Er & Hf' & Hk'). cbn [fst snd] in *.
  assert (Ef : firstn (Z.to_nat k) (mf_buf f) = lsub F pos k).
  { rewrite Hbf. unfold lsub. rewrite firstn_firstn. f_equal. lia. }
  assert (Esum : k + Z.min (Z.max 0 (n - k)) (zlen F - (pos + k)) = Z.min n (zlen F - pos)) by lia.
  split.
  { rewrite Ef, Er, lsub_split by lia. rewrite Esum. reflexivity. }
  split.
  { replace (pos + Z.min n (zlen F - pos)) with (pos + k + Z.min (Z.max 0 (n - k)) (zlen F - (pos + k))) by lia.
    exact Hf'. }
  exact Hk'.
Qed.

(** open(2) at the syscall: an errno and nothing changed, or lps's lowest free fd and the open's ghost. *)
Lemma open_gen : forall (s1 : GSt) (path : list Z) (fl md : Z),
  SALL (fun s => s = s1) (g_sys_openW path fl md)
    (fun v s => (v < 0 /\ sys_failed v = true /\ s = s1)
             \/ (0 <= v /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None
                 /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s1)).
Proof.
  intros s1 path fl md. unfold g_sys_openW. apply SALL_get. intros s2.
  eapply SALL_pre with (Inv := fun s => s = s1 /\ s2 = s1); [intros s [-> ->]; split; reflexivity|].
  intros s [-> ->]. cbv zeta.
  destruct (open_guardW s1 (bytes_of path) (Z.lor fl O_LARGEFILE)); [exact I|].
  eapply (SALL_bind (fun s => s = s1)) with
    (Q := fun v s => s = s1 /\ ((v < 0 /\ sys_failed v = true) \/ (0 <= v /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None))); [| | reflexivity].
  - apply SALL_sys. intros s rsp v -> E. split; [reflexivity|]. unfold dec_open_g in E.
    destruct (dec_rz fd_ok rsp) as [v0|] eqn:Er; [| discriminate E].
    destruct (v0 <? 0) eqn:Hn.
    + injection E as <-. left. apply Z.ltb_lt in Hn. split; [exact Hn|]. destruct (dec_rz_Some fd_ok rsp v0 Er) as [(e & _ & -> & He)| (_ & _ & Hv)]; [| lia]. unfold sys_failed. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
    + destruct (open_okb s1 (bytes_of path) (Z.lor fl O_LARGEFILE) && (v0 =? bv_unsigned (alloc_fd (gs_fds s1)))
                && match fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) with None => true | Some _ => false end)
        eqn:Eo; [| discriminate E].
      injection E as <-. right. apply Z.ltb_ge in Hn. split; [exact Hn|].
      apply andb_true_iff in Eo as [Eo Ef]. apply andb_true_iff in Eo as [_ Ev]. apply Z.eqb_eq in Ev.
      rewrite Ev, Z_to_bv_bv_unsigned. destruct (fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1))); [discriminate Ef|].
      reflexivity.
  - intros v. apply SALL_hypC. intros [(Hn & Hf) | (Hv & Hfree)].
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). apply SALL_ret. intros s ->.
      left. split; [exact Hn| split; [exact Hf| reflexivity]].
    + replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
      eapply SALL_bind with (Q := fun _ s => s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s1);
        [apply SALL_upd; intros s ->; reflexivity|].
      intros []. apply SALL_ret. intros s ->. right. split; [exact Hv| split; [exact Hfree| reflexivity]].
Qed.

(**        m18 (NEW): [open_gen] with lps's verdict: an fd is bound only where the open can succeed
    ([GzSt.open_okb], so [GzSt.open_target] binds something). *)
Lemma open_gen_ok : forall (s1 : GSt) (path : list Z) (fl md : Z),
  SALL (fun s => s = s1) (g_sys_openW path fl md)
    (fun v s => (v < 0 /\ sys_failed v = true /\ s = s1)
             \/ (0 <= v /\ open_okb s1 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                 /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None
                 /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s1)).
Proof.
  intros s1 path fl md. unfold g_sys_openW. apply SALL_get. intros s2.
  eapply SALL_pre with (Inv := fun s => s = s1 /\ s2 = s1); [intros s [-> ->]; split; reflexivity|].
  intros s [-> ->]. cbv zeta.
  destruct (open_guardW s1 (bytes_of path) (Z.lor fl O_LARGEFILE)); [exact I|].
  eapply (SALL_bind (fun s => s = s1)) with
    (Q := fun v s => s = s1 /\ ((v < 0 /\ sys_failed v = true)
                                \/ (0 <= v /\ open_okb s1 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                                    /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None))); [| | reflexivity].
  - apply SALL_sys. intros s rsp v -> E. split; [reflexivity|]. unfold dec_open_g in E.
    destruct (dec_rz fd_ok rsp) as [v0|] eqn:Er; [| discriminate E].
    destruct (v0 <? 0) eqn:Hn.
    + injection E as <-. left. apply Z.ltb_lt in Hn. split; [exact Hn|]. destruct (dec_rz_Some fd_ok rsp v0 Er) as [(e & _ & -> & He)| (_ & _ & Hv)]; [| lia]. unfold sys_failed. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
    + destruct (open_okb s1 (bytes_of path) (Z.lor fl O_LARGEFILE) && (v0 =? bv_unsigned (alloc_fd (gs_fds s1)))
                && match fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) with None => true | Some _ => false end)
        eqn:Eo; [| discriminate E].
      injection E as <-. right. apply Z.ltb_ge in Hn. split; [exact Hn|].
      apply andb_true_iff in Eo as [Eo Ef]. apply andb_true_iff in Eo as [Eok Ev]. split; [exact Eok|].
      apply Z.eqb_eq in Ev.
      rewrite Ev, Z_to_bv_bv_unsigned. destruct (fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1))); [discriminate Ef|].
      reflexivity.
  - intros v. apply SALL_hypC. intros [(Hn & Hf) | (Hv & Hok & Hfree)].
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). apply SALL_ret. intros s ->.
      left. split; [exact Hn| split; [exact Hf| reflexivity]].
    + replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
      eapply SALL_bind with (Q := fun _ s => s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s1);
        [apply SALL_upd; intros s ->; reflexivity|].
      intros []. apply SALL_ret. intros s ->. right.
      split; [exact Hv| split; [exact Hok| split; [exact Hfree| reflexivity]]].
Qed.

(**        m18 (NEW): what fopen's write open binds on a file: the inode, emptied, at offset 0 (a create makes
    the inode; on a file it finds, the open empties it). *)
Lemma fw_target_w : forall fs p i off fs',
  open_target fs p (Z.lor FOPEN_W O_LARGEFILE) = Some (FdFileW i off, fs') ->
  fs_ino_data fs' i = [] /\ off = Z_to_bv 64 0.
Proof.
  intros fs p i off fs' H. unfold open_target in H.
  replace (open_word (Z.lor FOPEN_W O_LARGEFILE) =? 0) with false in H by (vm_compute; reflexivity).
  replace (open_appendb (Z.lor FOPEN_W O_LARGEFILE)) with false in H by (vm_compute; reflexivity).
  replace (open_exclb (Z.lor FOPEN_W O_LARGEFILE)) with false in H by (vm_compute; reflexivity).
  destruct (open_res fs p (Z.lor FOPEN_W O_LARGEFILE)) as [k [j| |[|]|lb]|par nm|kn|pre| | |dp nm];
    cbv iota beta in H; try discriminate H.
  - injection H as <- <- <-. split; [apply fs_ino_data_set_eq| reflexivity].
  - injection H as <- <- <-. split; [apply ino_data_create_eq| reflexivity].
Qed.

Lemma open_ghost_dq : forall p fl v s1, dq v s1 (open_ghost p fl v s1).
Proof.
  intros p fl v s1 k Hk. unfold open_ghost. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
  destruct (bv_eqb (Z_to_bv 64 v) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
Qed.

Lemma open_ghost_fd : forall p fl v s1, gfd (open_ghost p fl v s1) v = Some (open_entry (gs_fs s1) p fl).
Proof. intros p fl v s1. unfold open_ghost. rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. reflexivity. Qed.

(** fopen(path, "rb") of a name whose read open binds the inode [i], which holds [F]: a read FILE at 0 on a fd that
    was free, or an errno.         m18 (#2049): by inode (was: the name's lookup holds [F]). *)
Theorem mg_fopen_rf : forall (s0 : GSt) (path : list Z) (i : Fs.ino) (F : list Z),
  open_target (gs_fs s0) (bytes_of path) 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
  fs_ino_data (gs_fs s0) i = gz_bytes F -> zlen F < 2 ^ 62 -> Forall (fun b => 0 <= b < 256) F ->
  SALL (fun s => s = s0) (mg_fopen path false)
    (fun r s => gs_fs s = gs_fs s0 /\
       match r with
       | inl f => rfF s f i F 0 /\ mf_buf f = [] /\ 0 <= mf_fd f
                  /\ fd_lookup (gs_fds s0) (Z_to_bv 64 (mf_fd f)) = None /\ dq (mf_fd f) s0 s
       | inr _ => exists fd, dq fd s0 s
       end).
Proof.
  intros s0 path i F HT HF HL HB. unfold mg_fopen.
  assert (Hw0 : open_word (Z.lor FOPEN_R O_LARGEFILE) = 0) by (vm_compute; reflexivity).
  assert (HT1 : open_target (gs_fs s0) (bytes_of path) (Z.lor FOPEN_R O_LARGEFILE)
                = Some (FdFile i (Z_to_bv 64 0), gs_fs s0)).
  { rewrite <- HT. unfold open_target, open_res. rewrite Hw0. reflexivity. }
  eapply SALL_bind; [apply open_gen|]. intros v. cbv beta. apply SALL_or.
  { apply SALL_pure_l. intros Hn. apply SALL_pure_l. intros _. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
    apply SALL_ret. intros s ->. split; [reflexivity|]. exists 0. apply dq_refl. }
  apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros Hfree.
  replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
  set (s1 := open_ghost (bytes_of path) (Z.lor FOPEN_R O_LARGEFILE) v s0).
  assert (Fs1 : gs_fs s1 = gs_fs s0) by (unfold s1, open_ghost; cbn [gs_fs set_ghost]; unfold open_fs; rewrite HT1; reflexivity).
  assert (Gf1 : gfd s1 v = Some (FdFile i (Z_to_bv 64 0))).
  { unfold s1. rewrite open_ghost_fd. unfold open_entry. rewrite HT1. reflexivity. }
  unfold mg_fdopen.
  eapply SALL_bind with (Q := fun o s => gq s1 s).
  { eapply SALL_bind; [apply SALL_pre with (Inv := gq s1); [intros s ->; apply gq_refl| apply g_malloc_gq]|].
    intros [ptr|]; cbv iota; [| apply ret_gq].
    eapply SALL_bind; [apply ret_gq|]. intros []. apply ret_gq. }
  intros [ptr|]; cbv iota.
  - apply SALL_ret. intros s [E1 E2]. split; [rewrite E2; exact Fs1|]. cbn [mf_fd mf_buf mf_wr mf_eof].
    split.
    + split; [reflexivity|]. exists 0. split.
      * split; [unfold gfd in *; rewrite E1; exact Gf1|]. split; [rewrite E2, Fs1; exact HF|].
        split; [unfold zlen; lia|]. split; [exact HL| exact HB].
      * split; [lia|]. split; [reflexivity| intros E; discriminate E].
    + split; [reflexivity|]. split; [exact Hv|]. split; [exact Hfree|].
      intros k Hk. rewrite E1. exact (open_ghost_dq _ _ _ _ k Hk).
  - apply SALL_point. intros s2 [E1 E2].
    eapply SALL_bind; [exact (g_close_keep s2 v Hv)|]. intros r. cbv beta.
    apply SALL_point. intros s3 (Fs3 & Dq3 & _ & _).
    eapply SALL_bind; [apply SALL_pre with (Inv := gq s3); [intros s ->; apply gq_refl| unfold pick_z; eapply SALL_bind; [apply mpick_gq| intros bs; apply ret_gq]]|].
    intros e. apply SALL_ret. intros s [G1 G2]. split; [rewrite G2, Fs3, E2; exact Fs1|].
    exists v. intros k Hk. rewrite G1, (Dq3 k Hk). unfold gfd in *. rewrite E1. exact (open_ghost_dq _ _ _ _ k Hk).
Qed.

(** fopen(path, "w" / "wb"): a write FILE on what the write open binds ([GzSt.open_target]), on a fd that was free:
    a write FILE with no bytes when it binds a file; or an errno, the file system as it was or as the open left it.
           m18 (#2049): stated by [open_target] (the open may create the name, or empty the inode it finds; no frame
    by name: a create changes the names). *)
Theorem mg_fopen_wf : forall (s0 : GSt) (path : list Z),
  SALL (fun s => s = s0) (mg_fopen path true)
    (fun r s =>
       match r with
       | inl f => exists e, open_target (gs_fs s0) (bytes_of path) (Z.lor FOPEN_W O_LARGEFILE) = Some (e, gs_fs s)
                  /\ gfd s (mf_fd f) = Some e /\ mf_wr f = true /\ mf_buf f = []
                  /\ (forall i off, e = FdFileW i off -> wfF s f i [])
                  /\ 0 <= mf_fd f /\ fd_lookup (gs_fds s0) (Z_to_bv 64 (mf_fd f)) = None /\ dq (mf_fd f) s0 s
       | inr _ => (gs_fs s = gs_fs s0
                   \/ exists e, open_target (gs_fs s0) (bytes_of path) (Z.lor FOPEN_W O_LARGEFILE) = Some (e, gs_fs s))
                  /\ exists fd, dq fd s0 s
       end).
Proof.
  intros s0 path. unfold mg_fopen.
  set (p := bytes_of path).
  eapply SALL_bind; [apply open_gen_ok|]. intros v. cbv beta. apply SALL_or.
  { apply SALL_pure_l. intros Hn. apply SALL_pure_l. intros _. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
    apply SALL_ret. intros s ->. split; [left; reflexivity|]. exists 0. apply dq_refl. }
  apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros Hok. apply SALL_pure_l. intros Hfree.
  replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
  set (s1 := open_ghost p (Z.lor FOPEN_W O_LARGEFILE) v s0).
  destruct (open_target (gs_fs s0) p (Z.lor FOPEN_W O_LARGEFILE)) as [[e fs1]|] eqn:HT;
    [| unfold open_okb in Hok; rewrite HT in Hok; discriminate Hok].
  assert (Fs1 : gs_fs s1 = fs1).
  { unfold s1, open_ghost. cbn [gs_fs set_ghost]. unfold open_fs. rewrite HT. reflexivity. }
  assert (Gf1 : gfd s1 v = Some e).
  { unfold s1. rewrite open_ghost_fd. unfold open_entry. rewrite HT. reflexivity. }
  assert (Hemp : forall i off, e = FdFileW i off -> fs_ino_data fs1 i = [] /\ off = Z_to_bv 64 0).
  { intros i off ->. exact (fw_target_w (gs_fs s0) p i off fs1 HT). }
  unfold mg_fdopen.
  eapply SALL_bind with (Q := fun o s => gq s1 s).
  { eapply SALL_bind; [apply SALL_pre with (Inv := gq s1); [intros s ->; apply gq_refl| apply g_malloc_gq]|].
    intros [ptr|]; cbv iota; [| apply ret_gq].
    eapply SALL_bind with (Q := fun _ s => gq s1 s); [| intros []; apply ret_gq].
    eapply SALL_bind with (Q := fun _ s => gq s1 s).
    - unfold g_sys_ioctlFW. apply SALL_get. intros s2. eapply SALL_pre with (Inv := gq s1); [intros s [H _]; exact H|].
      destruct (fd_rangeb v); [| apply SALL_unr]. apply SALL_sys. intros s rsp a Hs _. exact Hs.
    - intros r. destruct (r =? 0); [apply SALL_unr| apply ret_gq]. }
  intros [ptr|]; cbv iota.
  - apply SALL_ret. intros s [E1 E2]. cbn [mf_fd mf_buf mf_wr mf_eof].
    exists e. split; [rewrite E2, Fs1; reflexivity|].
    split; [unfold gfd in *; rewrite E1; exact Gf1|]. split; [reflexivity|]. split; [reflexivity|].
    split.
    { intros i off Ee. destruct (Hemp i off Ee) as [Hd ->]. split; [reflexivity|]. exists []. split.
      - split; [unfold gfd in *; rewrite E1, Gf1, Ee; reflexivity|].
        split; [rewrite E2, Fs1, Hd; reflexivity| unfold zlen; cbn; lia].
      - split; [reflexivity| unfold zlen, FBUFSIZ; cbn; lia]. }
    split; [exact Hv|]. split; [exact Hfree|].
    intros k Hk. rewrite E1. exact (open_ghost_dq _ _ _ _ k Hk).
  - apply SALL_point. intros s2 [E1 E2].
    eapply SALL_bind; [exact (g_close_keep s2 v Hv)|]. intros r. cbv beta.
    apply SALL_point. intros s3 (Fs3 & Dq3 & _ & _).
    eapply SALL_bind; [apply SALL_pre with (Inv := gq s3); [intros s ->; apply gq_refl| unfold pick_z;
                         eapply SALL_bind; [apply mpick_gq| intros bs; apply ret_gq]]|].
    intros e0. apply SALL_ret. intros s [G1 G2]. split.
    { right. exists e. rewrite G2, Fs3, E2, Fs1. reflexivity. }
    exists v. intros k Hk. rewrite G1, (Dq3 k Hk). rewrite E1. exact (open_ghost_dq _ _ _ _ k Hk).
Qed.

(** fclose of a read FILE whose buffer is empty: the files kept, the other fds kept. *)
Theorem mg_fclose_rf : forall (s0 : GSt) (f : mfile), mf_buf f = [] -> 0 <= mf_fd f ->
  SALL (fun s => s = s0) (mg_fclose f)
    (fun r s => gs_fs s = gs_fs s0 /\ dq (mf_fd f) s0 s
                /\ (r = 0 -> fd_lookup (gs_fds s) (Z_to_bv 64 (mf_fd f)) = None)).
Proof.
  intros s0 f Hb Hfd. unfold mg_fclose. rewrite Hb. replace (zlen (@nil Z) =? 0) with true by reflexivity. cbv iota.
  apply SALL_bind_ret. eapply SALL_bind; [exact (g_close_keep s0 (mf_fd f) Hfd)|]. intros r. cbv beta.
  apply SALL_point. intros s2 (Fs2 & Dq2 & Hr2 & _).
  eapply SALL_bind with (Q := fun _ s => gq s2 s); [apply SALL_pre with (Inv := gq s2); [intros s ->; apply gq_refl| apply g_free_gq]|].
  intros a. apply SALL_ret. intros s [E1 E2]. split; [rewrite E2; exact Fs2|]. split.
  - intros k Hk. rewrite E1. exact (Dq2 k Hk).
  - intros Er. rewrite E1. apply Hr2. destruct (r =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| discriminate Er].
Qed.

(** unlink(path): the fds kept; one key [k] may go (the name the parent walk ends on), every other name kept; the
    bytes of every inode kept but the one [k] named ([io], from the parent walk), whose row may go.         m18
    (#2049): the frame by key and inode (was: every other path's lookup kept). *)
Theorem unlink_keep : forall (s0 : GSt) (path : list Z),
  SALL (fun s => s = s0) (g_unlinkatW path 0)
    (fun _ s => gs_fds s = gs_fds s0 /\
       exists k io, (forall q, path_eqb q k = false -> fs_lookup (gs_fs s) q = fs_lookup (gs_fs s0) q)
         /\ (forall j, io <> Some j -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
         /\ match io with
            | Some j => exists kd b, gres_parent (gs_fs s0) (bytes_of path) = (Fs.RFound k (Fs.EFile j), kd, b)
            | None => True
            end).
Proof.
  intros s0 path. unfold g_unlinkatW. apply SALL_get. intros s1. eapply SALL_pre with (Inv := fun s => s = s0 /\ s1 = s0); [intros s [-> ->]; split; reflexivity|]. intros s [-> ->]. cbv zeta.
  replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  destruct (unlink_guardW s0 (bytes_of path) false); [exact I|].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun _ s => s = s0); [apply SALL_sys; intros s rsp a Hs _; exact Hs| | reflexivity].
  intros v. destruct (v =? 0); cbv iota.
  - eapply SALL_bind with (Q := fun _ s => s = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) (bytes_of path) false) s0);
      [apply SALL_upd; intros s ->; reflexivity|].
    intros []. apply SALL_ret. intros s ->. split; [reflexivity|]. cbn [gs_fs set_ghost]. unfold unlink_fs. cbv iota.
    destruct (gres_parent (gs_fs s0) (bytes_of path)) as [[r kd] b] eqn:Eg.
    destruct r as [k [j| |d|lb]|par nm|kn|pre| | |dp nm]; cbv iota;
      try (exists (bytes_of path), None; split; [intros q _; reflexivity| split; [intros j0 _; reflexivity| exact I]]).
    + exists k, (Some j). split; [intros q Hq; rewrite Fs.fs_lookup_unlink_file; apply fs_lookup_remove_other; exact Hq|].
      split; [| exists kd, b; reflexivity].
      intros j0 Hj0. assert (Hne : Z.eqb j0 j = false) by (apply Z.eqb_neq; intros ->; apply Hj0; reflexivity).
      unfold Fs.fs_unlink_file. cbv zeta.
      destruct (Nat.eqb (Fs.fs_ino_names (fs_remove (gs_fs s0) k) j) 0); cbv iota; [| reflexivity].
      unfold fs_ino_data, Fs.fs_drop_inode, Fs.fs_inode, Fs.fs_with_inodes. cbn [Fs.fs_inodes].
      rewrite Fs.itab_find_drop_neq by exact Hne. reflexivity.
    + exists k, None. split; [intros q Hq; apply fs_lookup_remove_other; exact Hq|].
      split; [intros j0 _; reflexivity| exact I].
  - apply SALL_ret. intros s ->. split; [reflexivity|]. exists (bytes_of path), None.
    split; [intros q _; reflexivity| split; [intros j0 _; reflexivity| exact I]].
Qed.

End StdioR.
