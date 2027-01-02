(** * Mg3.MgWWrite — gz_comp, gz_write and gzwrite on a write handle's session, at minigzip's instance (       ,
      minigzip S3, 2026-11-03)

    From a handle with its buffers ([MgWSess.wsess], writing with no error, no seek, no reset pending: [wmode]; [in]
    of 2 * size bytes with its input below size: [ishape]; a caller's buffer never pending: [wsrc]):
    - [comp_nf]: gz_comp(Z_NO_FLUSH) returns 0 and leaves nothing pending;
    - [wdir_ok]: gz_write's large branch (the caller's buffer as next_in) feeds the session the buffer;
    - [wbuf_ok]: gz_write's small branch (copies into [in], compressing whenever it fills) does the same;
    - [gz_write_ok] / [gzwrite_ok]: gzwrite of [len] bytes returns [len] and feeds the session those bytes.
    No write ever fails (a write fd), and no deflate call returns Z_STREAM_ERROR. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgS5Call MgGzLemmas MgWSess.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWInit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2c.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WWrite.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m6): the .gz file is named by its inode (MgWFile m3); [x0] is a deflateInit2 state (as
   MgWSess's [X0]), and every theorem that feeds the session bounds what it was fed (MG_MAXSIZE), for the output
   bound that lps's position test needs (MgWSess.outs_small) *)
Variable p : Fs.ino.
Variable x0 : deflate_state.
Hypothesis X0 : exists (Gj : N -> Z -> Z) (lv st : Z),
  0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ x0 = dinitG2_of Gj cs0 lv st.
Local Notation wsess := (wsess p x0).

(* zlib 1.4 (s2, 2026-11-12): the pending seek the writing entries test is [skip] ([GzWrite.gz_seek_pending]:
   `if (state->skip && gz_zero(state) == -1)`); [g_seek] is a ghost of it at 1.4.  So the last conjunct is
   [g_skip g = 0] where the 1.3.1 text had [g_seek g = 0]. *)
Definition wmode (g : G) : Prop :=
  g_mode g = GZ_WRITE /\ g_err g = Z_OK /\ g_direct g = 0 /\ g_reset g = 0 /\ g_skip g = 0.

Definition ishape (g : G) : Prop :=
  zlen (b_data (g_in g)) = 2 * g_size g /\ bytes_ok (b_data (g_in g))
  /\ forall off, s_src (g_strm g) = SrcIn off -> off + s_ain (g_strm g) <= g_size g.

Definition wsrc (g : G) : Prop := s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off.

Lemma gcore_eq : forall (g g' : G), gcore g' = gcore g ->
  g_mode g' = g_mode g /\ g_err g' = g_err g /\ g_direct g' = g_direct g /\ g_reset g' = g_reset g
  /\ g_skip g' = g_skip g /\ g_size g' = g_size g /\ g_in g' = g_in g /\ g_fd g' = g_fd g
  /\ g_want g' = g_want g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g.
Proof.
  intros g g' E. unfold gcore in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19
                                       E20 E21 E22.
  repeat split; assumption.
Qed.

Lemma wmode_core : forall (g g' : G), gcore g' = gcore g -> wmode g -> wmode g'.
Proof.
  intros g g' E (H1 & H2 & H3 & H4 & H5). destruct (gcore_eq g g' E) as (F1 & F2 & F3 & F4 & F5 & _).
  unfold wmode. rewrite F1, F2, F3, F4, F5. repeat split; assumption.
Qed.

Lemma ishape_keep : forall (g g' : G), gcore g' = gcore g -> srckeep g g' -> ishape g -> ishape g'.
Proof.
  intros g g' E K (H1 & H2 & H3). destruct (gcore_eq g g' E) as (_ & _ & _ & _ & _ & F6 & F7 & _).
  unfold ishape. rewrite F6, F7. split; [exact H1|]. split; [exact H2|].
  intros off' Es'. unfold srckeep in K. rewrite Es' in K.
  destruct (s_src (g_strm g)) as [off|bs off] eqn:Es; [| contradiction].
  specialize (H3 off eq_refl). lia.
Qed.

Lemma wsrc_keep : forall (g g' : G), srckeep g g' -> in_avail g' = [] -> hshape g' -> wsrc g -> wsrc g'.
Proof.
  intros g g' K E Hsh _ Hn. exfalso. apply Hn.
  destruct Hsh as (_ & _ & _ & _ & _ & _ & Hain & _). rewrite E in Hain. unfold zlen in Hain. cbn in Hain.
  clear -Hain. lia.
Qed.

(** gz_comp at Z_NO_FLUSH. *)
Theorem comp_nf : forall (g : G) (s0 : GSt) (fed : list Z),
  zlen fed <= 1048576 ->
  wsess g s0 fed -> wmode g ->
  SALL (fun s => s = s0) (gz_comp gops gfuel g Z_NO_FLUSH)
    (fun r s' => snd r = 0 /\ wsess (fst r) s' fed /\ in_avail (fst r) = [] /\ gcore (fst r) = gcore g
                 /\ srckeep g (fst r)).
Proof.
  intros g s0 fed HL Hs (Hm & He & Hd & Hr & Hk).
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & _ & _ & _ & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _).
  unfold gz_comp. cbn [gbind gret gr_opsMg gzopsMg].
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g0 r0] s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. rewrite Hd. cbv iota. cbn [negb Z.eqb].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, false) /\ s = s0); [| | reflexivity].
  { rewrite Hr. cbn [negb Z.eqb]. apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g1 st] s [E ->]. injection E as -> ->. cbv beta iota.
  eapply SALL_bind; [exact (dloop_nf vsnprintf gfuel p x0 X0 gfuel g s0 fed Z_OK HL Hs)| | reflexivity].
  intros [g2 r2] s (E1 & E2 & E3 & E4 & E5). cbn [fst snd] in E1, E2, E3, E4, E5. subst r2.
  cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
  replace (Z_NO_FLUSH =? Z_FINISH) with false by reflexivity. cbv iota.
  unfold mret. cbn [all_ret okS fst snd].
  split; [reflexivity|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4| exact E5].
Qed.

Lemma lsub_full : forall (l : list Z), lsub l 0 (zlen l) = l.
Proof. intros l. unfold lsub, zlen. rewrite Nat2Z.id. cbn [skipn]. apply firstn_all. Qed.

(** The caller's buffer handed to the session as next_in (gz_write's large branch). *)
Lemma wsess_user : forall (g : G) (s : GSt) (fed buf : list Z) (q : Z),
  wsess g s fed -> in_avail g = [] -> bytes_ok buf -> zlen buf < 2 ^ 31 ->
  wsess (set_pos q (set_ain (zlen buf) (set_src (SrcUser buf 0) g))) s (fed ++ buf).
Proof.
  intros g s fed buf q Hs E0 Hb Hl.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  rewrite E0 in Eav. symmetry in Eav. apply app_eq_nil in Eav. destruct Eav as [-> ->].
  exists d, ops, [], codes, outs, buf.
  split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
  split; [rewrite Efed, app_nil_r; reflexivity|].
  split; [unfold in_avail; cbn; apply lsub_full|].
  split; [exact Hb|].
  split.
  { destruct Hsh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    unfold hshape. cbn. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|]. split; [exact H6|].
    split; [unfold in_avail; cbn; rewrite lsub_full; reflexivity|].
    split; [unfold zlen in *; lia| unfold src_off; cbn; lia]. }
  split; [exact Hw|].
  exact Hfile.
Qed.

(** A handle with nothing pending, its [next_in] pointed back at [in] (zlib 1.4: gz_write's large branch ends so). *)
Lemma wsess_src0 : forall (g : G) (s : GSt) (fed : list Z),
  wsess g s fed -> s_ain (g_strm g) = 0 -> wsess (set_src (SrcIn 0) g) s fed.
Proof.
  intros g s fed Hs Ea.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hwf
                  & Hfile).
  destruct Hsh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  assert (E0 : in_avail g = []).
  { rewrite Ea in H7. destruct (in_avail g); [reflexivity| unfold zlen in H7; cbn in H7; lia]. }
  exists d, ops, u, codes, outs, added.
  split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
  split; [exact Efed|]. split; [unfold in_avail; cbn; rewrite Ea; rewrite <- Eav, E0; reflexivity|].
  split; [exact Hby|]. split; [| split; [exact Hwf| exact Hfile]].
  unfold hshape. cbn.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|]. split; [unfold in_avail; cbn; rewrite Ea; reflexivity|].
  split; [exact H8| unfold src_off; cbn; lia].
Qed.

(** The session through a change of the allocator's ghost only ([MgWInit.gq]: fds and file system kept). *)
Lemma wsess_gq : forall (g : G) (s0 s : GSt) (fed : list Z), gq s0 s -> wsess g s0 fed -> wsess g s fed.
Proof.
  intros g s0 s fed HQ (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hwf
                        & Hfile).
  exists d, ops, u, codes, outs, added.
  split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
  split; [exact Efed|]. split; [exact Eav|]. split; [exact Hby|]. split; [exact Hsh|].
  split; [exact (wfile_w_gq s0 s _ _ HQ Hwf)|].
  intros Hlt. destruct (Hfile Hlt) as (file & Eo & Hf). exists file. split; [exact Eo|].
  exact (wfile_gq s0 s _ _ _ HQ Hf).
Qed.

(** zlib 1.4: every writing entry first calls gz_error(state, Z_OK, NULL).  It frees a message if the handle has one
    (the allocator's ghost only) and stores err = Z_OK: the handle is [g] but for [err] / [msg]. *)
Lemma gz_error_ok_w : forall (s0 : GSt) (g : G),
  SALL (fun s => s = s0) (gz_error gops g Z_OK None)
    (fun g' s => gq s0 s /\ (g' = set_err Z_OK g \/ g' = set_err Z_OK (set_msg None g))).
Proof.
  intros s0 g.
  assert (H : SALL (gq s0) (gz_error gops g Z_OK None)
                (fun g' s => gq s0 s /\ (g' = set_err Z_OK g \/ g' = set_err Z_OK (set_msg None g)))).
  { unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
    eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ (g1 = g \/ g1 = set_msg None g)).
    - destruct (g_msg g) as [[q bs]|].
      + eapply SALL_bind with (Q := fun _ s => gq s0 s).
        * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
        * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| right; reflexivity].
      + apply SALL_ret. intros s Hs. split; [exact Hs| left; reflexivity].
    - intros g1. cbv beta iota zeta. apply SALL_ret. intros s (Hs & E). split; [exact Hs|].
      destruct E as [-> | ->]; [left| right]; reflexivity. }
  intros s ->. exact (H s0 (gq_refl s0)).
Qed.

(** gz_write's large branch: the caller's buffer as next_in, one gz_comp(Z_NO_FLUSH) (the buffer is below UINT_MAX).
    zlib 1.4 (s2, 2026-11-12): the position is advanced AFTER gz_comp, by what it consumed (all of it here); the
    loop's flag is [None] (nothing left) where 1.3.1 had [false]. *)
Theorem wdir_ok : forall (n : nat) (g : G) (s0 : GSt) (fed buf : list Z),
  wsess g s0 fed -> in_avail g = [] -> wmode g -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen (fed ++ buf) <= 1048576 ->
  SALL (fun s => s = s0) (gz_wdir_loop gops gfuel n (set_src (SrcUser buf 0) g) (zlen buf))
    (fun r s' => snd r = None /\ wsess (fst r) s' (fed ++ buf) /\ in_avail (fst r) = []
                 /\ gcore (fst r) = gcore (set_pos (x_pos (g_x g) + zlen buf) g)
                 /\ (exists off, s_src (g_strm (fst r)) = SrcUser buf off)).
Proof.
  intros [|n] g s0 fed buf Hs E0 Hm Hb Hl HLf; cbn [gz_wdir_loop]; [apply SALL_unr|].
  replace (Z.min (zlen buf) UINT_MAX) with (zlen buf) by (unfold UINT_MAX; lia).
  cbv zeta. cbn [gbind gret gr_opsMg gzopsMg].
  set (g1 := set_ain (zlen buf) (set_src (SrcUser buf 0) g)).
  assert (Hs1 : wsess g1 s0 (fed ++ buf))
    by exact (wsess_user g s0 fed buf (x_pos (g_x g)) Hs E0 Hb ltac:(lia)).
  assert (Hm1 : wmode g1) by exact Hm.
  eapply SALL_bind; [exact (comp_nf g1 s0 (fed ++ buf) HLf Hs1 Hm1)|].
  intros [g2 r2] s (E1 & E2 & E3 & E4 & E5). cbn [fst snd] in E1, E2, E3, E4, E5. subst r2. cbv beta iota.
  (* gz_comp consumed everything: avail_in is 0 *)
  pose proof E2 as (d2 & ops2 & u2 & codes2 & outs2 & added2 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
  assert (Ea2 : s_ain (g_strm g2) = 0).
  { destruct Hsh2 as (_ & _ & _ & _ & _ & _ & Hain2 & _). rewrite E3 in Hain2. symmetry. exact Hain2. }
  rewrite Ea2. replace (0 =? -1) with false by reflexivity. cbv iota.
  rewrite Z.sub_0_r, Z.sub_diag. cbn [Z.eqb]. cbv iota.
  unfold mret. cbn [all_ret okS fst snd].
  split; [reflexivity|]. split; [exact E2|]. split; [exact E3|]. split.
  { assert (E4' : gcore g2 = gcore g) by exact E4.
    unfold gcore in E4' |- *.
    injection E4' as F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 F17 F18 F19 F20 F21 F22.
    cbn. congruence. }
  cbn [g_strm set_pos set_x].
  unfold srckeep in E5. unfold g1 in E5. cbn in E5.
  destruct (s_src (g_strm g2)) as [o|b o]; [contradiction| destruct E5 as [-> _]; exists o; reflexivity].
Qed.

Lemma bytes_ok_lput : forall l off bs, bytes_ok l -> bytes_ok bs -> bytes_ok (lput l off bs).
Proof.
  intros l off bs Hl Hb. unfold lput. apply bytes_ok_app; [apply bytes_ok_firstn; exact Hl|].
  apply bytes_ok_app; [exact Hb| apply bytes_ok_skipn; exact Hl].
Qed.

(** Bytes copied into [in] after its pending input (gz_write's small branch). *)
Lemma wsess_feed_in : forall (g1 : G) (s : GSt) (fed chunk : list Z) (o1 q : Z),
  wsess g1 s fed -> s_src (g_strm g1) = SrcIn o1 -> ishape g1 -> bytes_ok chunk ->
  o1 + s_ain (g_strm g1) + zlen chunk <= g_size g1 ->
  let g2 := set_pos q (set_ain (s_ain (g_strm g1) + zlen chunk)
                         (set_inb (lput (b_data (g_in g1)) (o1 + s_ain (g_strm g1)) chunk) g1)) in
  wsess g2 s (fed ++ chunk) /\ ishape g2 /\ s_src (g_strm g2) = SrcIn o1.
Proof.
  intros g1 s fed chunk o1 q Hs Esrc (Hin & Hinb & Hio) Hch Hfit g2.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  destruct Hsh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  pose proof (Hio o1 Esrc) as Hio1.
  assert (Ech : 0 <= zlen chunk) by (unfold zlen; lia).
  assert (Eav1 : in_avail g1 = lsub (b_data (g_in g1)) o1 (s_ain (g_strm g1))) by (unfold in_avail; rewrite Esrc; reflexivity).
  assert (Ho1 : 0 <= o1) by (unfold src_off in H9; rewrite Esrc in H9; exact H9).
  assert (Eav2 : in_avail g2 = in_avail g1 ++ chunk).
  { rewrite Eav1.
    change (in_avail g2) with
      (match s_src (g_strm g1) with
       | SrcIn off => lsub (lput (b_data (g_in g1)) (o1 + s_ain (g_strm g1)) chunk) off (s_ain (g_strm g1) + zlen chunk)
       | SrcUser bs off => lsub bs off (s_ain (g_strm g1) + zlen chunk)
       end).
    rewrite Esrc. apply lsub_lput_end; [exact Ho1| lia| rewrite Hin; lia]. }
  split; [| split].
  - exists d, ops, u, codes, outs, (added ++ chunk).
    split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
    split; [rewrite Efed, app_assoc; reflexivity|].
    split; [rewrite Eav2, Eav, app_assoc; reflexivity|].
    split; [rewrite app_assoc; apply bytes_ok_app; [exact Hby| exact Hch]|].
    split.
    + unfold hshape. change (g_size g2) with (g_size g1). change (g_out g2) with (g_out g1).
      change (g_x g2) with (mkX (x_have (g_x g1)) (x_next (g_x g1)) q).
      change (s_nout (g_strm g2)) with (s_nout (g_strm g1)). change (s_aout (g_strm g2)) with (s_aout (g_strm g1)).
      change (g_fd g2) with (g_fd g1). change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + zlen chunk).
      change (src_off g2) with (src_off g1). cbn [x_next].
      split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
      split; [exact H6|]. split; [rewrite Eav2; unfold zlen in *; rewrite length_app; lia|].
      split; [lia| exact H9].
    + split; [exact Hw|]. exact Hfile.
  - unfold ishape. change (g_size g2) with (g_size g1). change (s_src (g_strm g2)) with (s_src (g_strm g1)).
    change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + zlen chunk).
    change (b_data (g_in g2)) with (lput (b_data (g_in g1)) (o1 + s_ain (g_strm g1)) chunk).
    split; [rewrite zlen_lput; [exact Hin| lia| rewrite Hin; lia]|].
    split; [apply bytes_ok_lput; assumption|].
    intros off E. rewrite Esrc in E. injection E as <-. lia.
  - exact Esrc.
Qed.

(** gz_write's small branch.  zlib 1.4 (s2, 2026-11-12): the loop returns once the caller's bytes are all copied
    (no gz_comp then); its flag is [None] where 1.3.1 had [false]. *)
Theorem wbuf_ok : forall (n : nat) (g : G) (s0 : GSt) (fed buf : list Z),
  wsess g s0 fed -> wmode g -> ishape g -> wsrc g -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen (fed ++ buf) <= 1048576 ->
  SALL (fun s => s = s0) (gz_wbuf_loop gops gfuel n g buf (zlen buf))
    (fun r s' => snd r = None /\ wsess (fst r) s' (fed ++ buf) /\ wmode (fst r) /\ ishape (fst r) /\ wsrc (fst r)).
Proof.
  induction n as [|n IH]; intros g s0 fed buf Hs Hm Hi Hw Hb Hl HLf; cbn [gz_wbuf_loop]; [apply SALL_unr|]. cbv zeta.
  (* the handle the copy starts from: input in [in], at [o1] *)
  assert (G1 : exists o1, s_src (g_strm (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)) = SrcIn o1
               /\ wsess (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) s0 fed
               /\ ishape (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)
               /\ wmode (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)).
  { destruct (s_ain (g_strm g) =? 0) eqn:Ea.
    - apply Z.eqb_eq in Ea. exists 0. split; [reflexivity|].
      destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hwf
                      & Hfile).
      destruct Hsh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (E0 : in_avail g = []).
      { rewrite Ea in H7. destruct (in_avail g); [reflexivity| unfold zlen in H7; cbn in H7; lia]. }
      split; [| split].
      + exists d, ops, u, codes, outs, added.
        split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
        split; [exact Efed|]. split; [unfold in_avail; cbn; rewrite Ea; rewrite <- Eav, E0; reflexivity|].
        split; [exact Hby|]. split; [| split; [exact Hwf| exact Hfile]].
        unfold hshape. cbn.
        split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
        split; [exact H6|]. split; [unfold in_avail; cbn; rewrite Ea; reflexivity|].
        split; [exact H8| unfold src_off; cbn; lia].
      + destruct Hi as (I1 & I2 & I3). split; [exact I1|]. split; [exact I2|]. intros off E. cbn in E.
        injection E as <-. cbn. rewrite Ea. lia.
      + exact Hm.
    - apply Z.eqb_neq in Ea. destruct (Hw Ea) as [o1 Eo]. exists o1. split; [exact Eo|].
      split; [exact Hs|]. split; [exact Hi| exact Hm]. }
  destruct G1 as (o1 & Eo1 & Hs1 & Hi1 & Hm1).
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) in *. clearbody g1.
  assert (Eoff : in_off g1 = o1) by (unfold in_off; rewrite Eo1; reflexivity).
  rewrite Eoff.
  pose proof Hi1 as (_ & _ & Hio). specialize (Hio o1 Eo1).
  pose proof Hs1 as (d1 & ops1 & u1 & codes1 & outs1 & added1 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh1 & _).
  pose proof Hsh1 as ((Hsz0 & Hsz1) & _ & _ & _ & _ & _ & _ & (Ha0 & Ha1) & _).
  set (copy := Z.min (g_size g1 - (o1 + s_ain (g_strm g1))) (zlen buf)).
  assert (Hcp : 0 <= copy <= zlen buf) by (unfold copy; lia).
  assert (Hchl : zlen (lsub buf 0 copy) = copy) by (apply lsub_len; lia).
  assert (Hchb : bytes_ok (lsub buf 0 copy)) by (apply lsub_bytes; exact Hb).
  pose proof (wsess_feed_in g1 s0 fed (lsub buf 0 copy) o1 (x_pos (g_x g1) + copy) Hs1 Eo1 Hi1 Hchb
                ltac:(rewrite Hchl; unfold copy; lia)) as F.
  cbv zeta in F. rewrite Hchl in F. destruct F as (Hs2 & Hi2 & Eo2).
  set (g2 := set_pos (x_pos (g_x g1) + copy)
               (set_ain (s_ain (g_strm g1) + copy)
                  (set_inb (lput (b_data (g_in g1)) (o1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))) in *.
  assert (Hm2 : wmode g2) by exact Hm1.
  cbn [gbind gret gr_opsMg gzopsMg].
  destruct (zlen buf - copy =? 0) eqn:El.
  - apply Z.eqb_eq in El. cbv iota.
    (* 1.4: everything is copied: the loop returns at once *)
    apply SALL_ret. intros s ->. cbn [fst snd].
    assert (Ech : lsub buf 0 copy = buf) by (replace copy with (zlen buf) by lia; apply lsub_full).
    rewrite Ech in Hs2.
    split; [reflexivity|]. split; [exact Hs2|]. split; [exact Hm2|]. split; [exact Hi2|].
    intros _. exists o1. exact Eo2.
  - apply Z.eqb_neq in El. cbv iota.
    eapply SALL_bind;
      [exact (comp_nf g2 s0 (fed ++ lsub buf 0 copy) ltac:(rewrite zlen_app', Hchl; rewrite zlen_app' in HLf; lia)
                Hs2 Hm2)|].
    intros [g3 r] s (E1 & E2 & E3 & E4 & E5). cbn [fst snd] in E1, E2, E3, E4, E5. subst r. cbv beta iota.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    assert (Esk : zlen (skipn (Z.to_nat copy) buf) = zlen buf - copy) by (apply zlen_skipn; lia).
    rewrite <- Esk.
    pose proof E2 as (d3 & ops3 & u3 & codes3 & outs3 & added3 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh3 & _).
    pose proof (IH g3 s (fed ++ lsub buf 0 copy) (skipn (Z.to_nat copy) buf) E2 (wmode_core g2 g3 E4 Hm2)
                  (ishape_keep g2 g3 E4 E5 Hi2) (wsrc_keep g2 g3 E5 E3 Hsh3 ltac:(intros _; exists o1; exact Eo2))
                  (bytes_ok_skipn _ _ Hb) ltac:(rewrite Esk; lia)
                  ltac:(rewrite !zlen_app', Hchl, Esk; rewrite zlen_app' in HLf; lia)) as H.
    eapply all_ret_mono; [| exact (H s eq_refl)].
    intros [|[[g4 f4] s4]]; cbn [okS]; [intros; exact I|].
    intros (F1 & F2 & F3 & F4 & F5). split; [exact F1|]. split; [| split; [exact F3| split; [exact F4| exact F5]]].
    rewrite <- app_assoc in F2. unfold lsub in F2. cbn [skipn] in F2. rewrite firstn_skipn in F2. exact F2.
Qed.

(** What a write handle keeps between gzwrite calls. *)
Definition wstate (g : G) (s : GSt) (fed : list Z) : Prop := wsess g s fed /\ wmode g /\ ishape g /\ wsrc g.

(** gz_write of [len] bytes on a handle with buffers: [len], the session fed those bytes. *)
Theorem gz_write_ok : forall (g : G) (s0 : GSt) (fed buf : list Z),
  wstate g s0 fed -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen (fed ++ buf) <= 1048576 ->
  SALL (fun s => s = s0) (gz_write gops gfuel g buf (zlen buf))
    (fun r s' => snd r = zlen buf /\ wstate (fst r) s' (fed ++ buf)).
Proof.
  intros g s0 fed buf (Hs & Hm & Hi & Hw) Hb Hl HLf.
  assert (HL : zlen fed <= 1048576) by (rewrite zlen_app' in HLf; assert (0 <= zlen buf) by (unfold zlen; lia); lia).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  pose proof Hs as (d & ops & u & codes & outs & added & _ & _ & _ & _ & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _ & _ & _ & _ & _ & Hain & (Ha0 & Ha1) & _).
  unfold gz_write. cbn [gbind gret gr_opsMg gzopsMg].
  replace (zlen buf =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g0 r0] s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  unfold gz_seek_pending. rewrite Hm5. cbn [negb Z.eqb].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0); [| | reflexivity].
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g1 r1] s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (zlen buf <? g_size g) eqn:Esm.
  - (* small: copy into [in] *)
    eapply SALL_bind; [exact (wbuf_ok gfuel g s0 fed buf Hs Hm Hi Hw Hb Hl HLf)| | reflexivity].
    intros [g2 f] s (E1 & E2 & E3 & E4 & E5). cbn [fst snd] in E1, E2, E3, E4, E5. subst f. cbv beta iota.
    unfold mret. cbn [all_ret okS fst snd]. split; [reflexivity|]. split; [exact E2|]. split; [exact E3|].
    split; [exact E4| exact E5].
  - (* large: what is pending first, then the caller's buffer as next_in *)
    eapply (SALL_bind (fun s => s = s0)) with
      (Q := fun r s => snd r = 0 /\ wsess (fst r) s fed /\ in_avail (fst r) = [] /\ gcore (fst r) = gcore g
                       /\ srckeep g (fst r)); [| | reflexivity].
    { destruct (negb (s_ain (g_strm g) =? 0)) eqn:Ea.
      - exact (comp_nf g s0 fed HL Hs Hm).
      - apply SALL_ret. intros s ->. cbn [fst snd]. split; [reflexivity|]. split; [exact Hs|].
        split; [| split; [reflexivity| apply srckeep_refl; reflexivity]].
        apply negb_false_iff, Z.eqb_eq in Ea. rewrite Ea in Hain.
        destruct (in_avail g); [reflexivity| unfold zlen in Hain; cbn in Hain; lia]. }
    intros [g2 r2] s (E1 & E2 & E3 & E4 & E5). cbn [fst snd] in E1, E2, E3, E4, E5. subst r2. cbv beta iota.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof (wmode_core g g2 E4 Hm) as Hm2'.
    eapply SALL_bind; [exact (wdir_ok gfuel g2 s fed buf E2 E3 Hm2' Hb Hl HLf)| | reflexivity].
    intros [g3 f] s' (F1 & F2 & F3 & F4 & (o & F5)). cbn [fst snd] in F1, F2, F3, F4, F5. subst f. cbv beta iota.
    (* zlib 1.4: after the direct loop next_in points back at [in] *)
    unfold mret. cbn [all_ret okS fst snd]. split; [reflexivity|].
    assert (Ea3 : s_ain (g_strm g3) = 0).
    { pose proof F2 as (d3 & ops3 & u3 & codes3 & outs3 & added3 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh3 & _).
      destruct Hsh3 as (_ & _ & _ & _ & _ & _ & Hain3 & _). rewrite F3 in Hain3. symmetry. exact Hain3. }
    split; [exact (wsess_src0 g3 s' (fed ++ buf) F2 Ea3)|].
    assert (Ec : gcore g3 = gcore (set_pos (x_pos (g_x g2) + zlen buf) g2)) by exact F4.
    destruct (gcore_eq _ _ Ec) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    destruct (gcore_eq _ _ E4) as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & _).
    split.
    + change (wmode g3).
      unfold wmode in *. cbn in C1, C2, C3, C4, C5. rewrite C1, C2, C3, C4, C5, D1, D2, D3, D4, D5.
      repeat split; assumption.
    + split.
      * destruct Hi as (I1 & I2 & I3). unfold ishape.
        change (g_size (set_src (SrcIn 0) g3)) with (g_size g3).
        change (g_in (set_src (SrcIn 0) g3)) with (g_in g3).
        cbn in C6, C7. rewrite C6, C7, D6, D7.
        split; [exact I1|]. split; [exact I2|]. intros off E. cbn in E. injection E as <-. cbn. rewrite Ea3. lia.
      * intros _. exists 0. reflexivity.
Qed.

(** gzwrite at the API: [len] back, the handle at [wstate]. *)
Theorem gzwrite_ok : forall (g : G) (s0 : GSt) (fed buf : list Z),
  wstate g s0 fed -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen (fed ++ buf) <= 1048576 ->
  SALL (fun s => s = s0) (gzwrite gops gfuel (Some g) buf (zlen buf))
    (fun r s' => snd r = zlen buf /\ exists g', fst r = Some g' /\ wstate g' s' (fed ++ buf)).
Proof.
  intros g s0 fed buf Hst Hb Hl HLf.
  pose proof Hst as (Hs & Hm & Hi & Hw).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  unfold gzwrite. replace (not_writing g) with false by (unfold not_writing; rewrite Hm1, Hm2; reflexivity).
  replace (zlen buf >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  cbn [gbind gret gr_opsMg gzopsMg].
  (* zlib 1.4: gz_error(state, Z_OK, NULL) first; the handle is [g] but for err / msg, the state but for the
     allocator's ghost *)
  eapply SALL_bind; [exact (gz_error_ok_w s0 g)|].
  intros g1 s (HQ & Eg1). cbv beta iota.
  assert (Hst1 : wstate g1 s fed).
  { split; [| split; [| split]].
    - apply (wsess_gq g1 s0 s fed HQ). destruct Eg1 as [-> | ->]; exact Hs.
    - destruct Eg1 as [-> | ->];
        (split; [exact Hm1| split; [reflexivity| split; [exact Hm3| split; [exact Hm4| exact Hm5]]]]).
    - destruct Eg1 as [-> | ->]; exact Hi.
    - destruct Eg1 as [-> | ->]; exact Hw. }
  eapply (SALL_bind (fun s' => s' = s)); [exact (gz_write_ok g1 s fed buf Hst1 Hb Hl HLf)| | reflexivity].
  intros [g' r] s' (E1 & E2). cbn [fst snd] in E1, E2. subst r. cbv beta iota.
  unfold mret. cbn [all_ret okS fst snd]. split; [reflexivity|]. exists g'. split; [reflexivity| exact E2].
Qed.

End WWrite.
