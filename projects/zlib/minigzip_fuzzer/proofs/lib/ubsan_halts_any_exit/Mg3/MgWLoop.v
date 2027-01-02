(** * Mg3.MgWLoop — gz_comp's write-out loop on a write fd, at minigzip's instance (       , minigzip S3, 2026-11-03)

    [wloop_ok]: on a handle whose fd is a write fd ([MgWFile.wfile_w]), GzWrite's [gz_wloop] writes [out] between
    [x.next] and [next_out], every byte (lps answers a write fd so, whatever the file's size), and returns 0 with
    [x.next] at [next_out].  If the file held [file] at its end ([MgWFile.wfile]) and the bytes fit below 2^62, it
    then holds [file] followed by exactly those bytes.  It never takes the error arm. NEW.
    zlib 1.4 (s2, 2026-11-12): the handle returned is [set_xnext next_out (wl_g g)] ([again] cleared when the loop
    wrote), where 1.3.1 had [set_xnext next_out g]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma set_xnext_twice : forall {ptr DS IS} (g : gzst ptr DS IS) a b, set_xnext a (set_xnext b g) = set_xnext a g.
Proof. intros. reflexivity. Qed.

Lemma set_xnext_same : forall {ptr DS IS} (g : gzst ptr DS IS) a, x_next (g_x g) = a -> set_xnext a g = g.
Proof.
  intros ptr DS IS g a E. unfold set_xnext, set_x. rewrite <- E.
  destruct g as [s0 x0 m0 f0 p0 z0 w0 i0 o0 d0 h0 st0 e0 pa0 l0 sg0 r0 sk0 se0 er0 ms0 sm0].
  destruct x0. reflexivity.
Qed.

Lemma lsub_len : forall l off n, 0 <= off -> 0 <= n -> off + n <= zlen l -> zlen (lsub l off n) = n.
Proof.
  intros l off n H0 H1 H2. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma firstn_add' : forall {A} (l : list A) a b, firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A l. induction l as [|x l IH]; intros a b.
  - destruct a; destruct b; reflexivity.
  - destruct a as [|a]; cbn; [reflexivity| f_equal; apply IH].
Qed.

Lemma in_firstn' : forall {A} n (l : list A) x, In x (firstn n l) -> In x l.
Proof. intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

Lemma in_skipn' : forall {A} n (l : list A) x, In x (skipn n l) -> In x l.
Proof. intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. right. exact H. Qed.

Lemma lsub_split : forall l off a b, 0 <= off -> 0 <= a -> 0 <= b ->
  lsub l off a ++ lsub l (off + a) b = lsub l off (a + b).
Proof.
  intros l off a b H0 Ha Hb. unfold lsub.
  rewrite (Z2Nat.inj_add off a) by lia. rewrite (Z2Nat.inj_add a b) by lia.
  rewrite Nat.add_comm, <- skipn_skipn. apply eq_sym, firstn_add'.
Qed.

Lemma zlen_app' : forall (a b : list Z), zlen (a ++ b) = zlen a + zlen b.
Proof. intros a b. unfold zlen. rewrite length_app. lia. Qed.

Lemma lsub_zero : forall l off, lsub l off 0 = [].
Proof. intros. reflexivity. Qed.

Lemma lsub_bytes : forall l off n, Forall (fun b => 0 <= b < 256) l -> Forall (fun b => 0 <= b < 256) (lsub l off n).
Proof.
  intros l off n H. unfold lsub. rewrite Forall_forall in *. intros x Hx. apply H.
  exact (in_skipn' _ _ _ (in_firstn' _ _ _ Hx)).
Qed.

Section WLoop.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

(** One write through a write fd, at the instance: every byte, the ghost's write.
    #2049 (       m4): the fd writes at the end of a known file [file] on the inode [i], and the write ends below
    2^62 (lps's position test, MgWFile.write_resW_wfile). *)
Lemma c_write_w : forall (s0 : GSt) (fd : Z) (i : Fs.ino) (file bs : list Z),
  wfile s0 fd i file -> fd_rangeb fd = true -> bs <> [] -> zlen file + zlen bs < 2 ^ 62 ->
  SALL (fun s => s = s0) (c_write gops fd bs)
    (fun r s' => r = inl (zlen bs) /\ s' = write_ghost fd (gz_bytes bs) s0).
Proof.
  intros s0 fd i file bs Hw Hfd Hb Hl.
  destruct (write_resW_wfile s0 fd i file bs Hw Hb Hl) as [EW _].
  assert (Hz : 1 <= zlen bs) by (destruct bs; [contradiction| unfold zlen; cbn [length]; lia]).
  (* zlib 1.4 line (NWriteR): the write ghost first asks whether lps refuses the write; a write-only fd is never
     refused *)
  assert (WN : wref_ghostW s0 fd (zlen bs) = None)
    by (destruct (wfile_wfile_w _ _ _ _ Hw) as (off & data & Gw & _); unfold wref_ghostW; rewrite Gw; reflexivity).
  unfold c_write. cbn [gsys_write gr_opsMg gzopsMg gbind gret].
  eapply SALL_bind with (Q := fun v s => v = zlen bs /\ s = write_ghost fd (gz_bytes bs) s0).
  - unfold g_sys_writeW. apply SALL_get. intros s1.
    eapply SALL_pre with (Inv := fun s => s = s0 /\ s1 = s0); [intros s [-> ->]; split; reflexivity|].
    intros s [-> ->]. rewrite Hfd. replace (1 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia).
    cbn [andb]. change (bytes_of bs) with (gz_bytes bs). rewrite WN, EW.
    eapply (SALL_bind (fun s => s = s0)) with (Q := fun v s => v = zlen bs /\ s = s0); [| | reflexivity].
    + apply SALL_sys. intros s rsp a -> Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> _]. split; reflexivity.
    + intros v. eapply SALL_bind with (Q := fun _ s => v = zlen bs /\ s = write_ghost fd (gz_bytes bs) s0).
      * apply SALL_put. intros s [Hv _]. split; [exact Hv| reflexivity].
      * intros []. apply SALL_ret. intros s [Hv ->]. split; [exact Hv| reflexivity].
  - intros v. apply SALL_ret. intros s [-> Hs]. split; [| exact Hs].
    unfold sys_failed. replace (-4095 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia).
    replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(** zlib 1.4 (s2, 2026-11-12): gz_wloop clears [again] before each write, so the handle it returns is [g] with
    [again] at 0 if anything was pending in [out], and [g] itself if not.  [wl_g g] is that handle but for [x.next];
    every field of it other than [again] is [g]'s (by computation). *)
Definition wl_g (g : G) : G :=
  set_again (if x_next (g_x g) <? s_nout (g_strm g) then 0 else g_again g) g.

(** For the callers: [wl_g g] is [g] with some value of [again]. *)
Lemma wl_g_eq : forall g : G, exists a, wl_g g = set_again a g.
Proof. intros g. eexists. reflexivity. Qed.

Lemma wl_g_same : forall g : G, x_next (g_x g) = s_nout (g_strm g) -> set_xnext (s_nout (g_strm g)) (wl_g g) = g.
Proof.
  intros g E. unfold wl_g. rewrite <- E, Z.ltb_irrefl.
  destruct g as [s0 x0]. destruct x0. reflexivity.
Qed.

Lemma wl_g_step : forall (g : G) b, x_next (g_x g) < s_nout (g_strm g) ->
  set_xnext (s_nout (g_strm g)) (wl_g (set_xnext b (set_again 0 g))) = set_xnext (s_nout (g_strm g)) (wl_g g).
Proof.
  intros g b E. unfold wl_g. rewrite (proj2 (Z.ltb_lt _ _) E).
  match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(** gz_comp's write-out loop.
    #2049 (       m4): the fd's file is known ([file0], [wfile]) and the bytes still to write fit below 2^62 with
    it, for lps's position test; the conclusion is the 1.4 one. *)
Lemma wloop_ok : forall (n : nat) (g : G) (p : Fs.ino) (s0 : GSt) (file0 : list Z),
  wfile s0 (g_fd g) p file0 -> fd_rangeb (g_fd g) = true ->
  0 <= x_next (g_x g) <= s_nout (g_strm g) -> s_nout (g_strm g) <= zlen (b_data (g_out g)) ->
  zlen file0 + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
  SALL (fun s => s = s0) (gz_wloop gops n g)
    (fun r s' => snd r = 0 /\ fst r = set_xnext (s_nout (g_strm g)) (wl_g g) /\ wfile_w s' (g_fd g) p
                 /\ forall file, wfile s0 (g_fd g) p file ->
                      zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                      wfile s' (g_fd g) p
                        (file ++ lsub (b_data (g_out g)) (x_next (g_x g)) (s_nout (g_strm g) - x_next (g_x g)))).
Proof.
  induction n as [|n IH]; intros g p s0 file0 Hw Hfd Hx Hn Hl.
  - cbn [gz_wloop]. apply SALL_unr.
  - cbn [gz_wloop]. cbv zeta.
    destruct (x_next (g_x g) <? s_nout (g_strm g)) eqn:Elt.
    + apply Z.ltb_lt in Elt.
      set (put := Z.min (s_nout (g_strm g) - x_next (g_x g)) GZ_MAXPUT).
      assert (Hput : 1 <= put <= s_nout (g_strm g) - x_next (g_x g)) by (unfold put, GZ_MAXPUT; lia).
      set (bs := lsub (b_data (g_out g)) (x_next (g_x g)) put).
      assert (Hbs : zlen bs = put) by (unfold bs; apply lsub_len; lia).
      assert (Hne : bs <> []).
      { intros E. rewrite E in Hbs. unfold zlen in Hbs. cbn in Hbs. clearbody put. clear -Hbs Hput. lia. }
      assert (Hf0 : 0 <= zlen file0) by (unfold zlen; lia).
      assert (Hl0 : zlen file0 + zlen bs < 2 ^ 62) by (rewrite Hbs; clearbody put; clear -Hl Hput Hf0; lia).
      cbn [gbind gr_opsMg gzopsMg].
      eapply SALL_bind with (Q := fun r s => r = inl (zlen bs) /\ s = write_ghost (g_fd g) (gz_bytes bs) s0).
      * exact (c_write_w s0 (g_fd g) p file0 bs Hw Hfd Hne Hl0).
      * intros r. intros s [-> ->]. cbv iota.
        rewrite Hbs.
        destruct (write_resW_wfile s0 (g_fd g) p file0 bs Hw Hne Hl0) as [_ Hw1].
        (* 1.4: the loop goes on from [set_again 0 g] *)
        set (g1 := set_xnext (x_next (g_x g) + put) (set_again 0 g)).
        assert (E1x : x_next (g_x g1) = x_next (g_x g) + put) by reflexivity.
        assert (E1n : s_nout (g_strm g1) = s_nout (g_strm g)) by reflexivity.
        assert (E1o : g_out g1 = g_out g) by reflexivity.
        assert (E1f : g_fd g1 = g_fd g) by reflexivity.
        pose proof (IH g1 p (write_ghost (g_fd g) (gz_bytes bs) s0) (file0 ++ bs)) as H.
        rewrite E1x, E1n, E1o, E1f in H.
        specialize (H Hw1 Hfd ltac:(clearbody put g1; lia) Hn
                      ltac:(rewrite zlen_app', Hbs; clearbody put g1; lia) _ eq_refl).
        eapply all_ret_mono; [| exact H].
        intros [|[[g' r'] s']]; cbn [okS]; [intros; exact I|].
        intros (Er & Eg & Hw2 & Hf2). split; [exact Er|].
        split; [cbn [fst] in Eg |- *; rewrite Eg; unfold g1; apply wl_g_step; exact Elt|].
        split; [exact Hw2|].
        intros file Hf Hfl.
        assert (Hfb : zlen file + zlen bs < 2 ^ 62) by (rewrite Hbs; clearbody put; clear -Hfl Hput; lia).
        destruct (write_resW_wfile s0 (g_fd g) p file bs Hf Hne Hfb) as [_ Hf1].
        specialize (Hf2 (file ++ bs) Hf1
                      ltac:(rewrite zlen_app', Hbs; clearbody put; clear -Hfl Hput; lia)).
        rewrite <- app_assoc in Hf2. unfold bs in Hf2.
        rewrite lsub_split in Hf2 by (clearbody put; lia).
        replace (put + (s_nout (g_strm g) - (x_next (g_x g) + put))) with (s_nout (g_strm g) - x_next (g_x g))
          in Hf2 by lia.
        exact Hf2.
    + apply Z.ltb_ge in Elt. assert (Ex : x_next (g_x g) = s_nout (g_strm g)) by lia.
      cbn [gret gr_opsMg gzopsMg]. apply SALL_ret. intros s ->. split; [reflexivity|].
      split; [cbn [fst]; symmetry; apply wl_g_same; exact Ex|].
      split; [exact (wfile_wfile_w _ _ _ _ Hw)|].
      intros file Hf _. rewrite Ex, Z.sub_diag, lsub_zero, app_nil_r. exact Hf.
Qed.

End WLoop.
