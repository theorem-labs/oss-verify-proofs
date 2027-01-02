(** * MgEq.MgSoundS — S5's stdio: the plain FILE actions against the reference's (       , 2026-11-03; S5 P3b)

    GzStdioMg's three stdio nodes (TIOCGWINSZ, readv of two vectors, writev to a write FILE's fd) against MgRef's
    [r_ioctlF] / [r_readv2] / [r_writevF], then the FILE actions the harness makes, each against its MgRef twin:
    [mg_wvF], [mg_fdopen], [mg_fopen], [mg_stdio_read], [mg_fread_loop], [mg_fread], [mg_fwrite], [mg_fclose].
    A plain FILE and a reference FILE are related by [RF]: the same fd, mode, buffered bytes and EOF flag (the
    block's address is the plain side's own).  None of these nodes is refusable, and none emits an event. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Malloc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDPaths MgPDNodes MgRef MgSoundStmt MgSound MgSoundF MgSoundO.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The three stdio nodes: the ghost's answers and lps's steps                *)
(* ------------------------------------------------------------------------- *)

Lemma readv2_resW_mo : forall s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  read_resW s fd (n0 + n1) = Some (r, bs, s') -> nstep (NReadvF fd B0 n0 B1 n1) mo rsp mo' evs ->
  evs = [] /\ m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s'.
Proof.
  intros s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs EF EFS ER Hst.
  cbn [nstep] in Hst. destruct Hst as [-> Hst]. split; [reflexivity|]. rewrite EF, EFS in Hst.
  unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|];
    [| injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; reflexivity].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
    try (injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; reflexivity).
  destruct (rw_pos_einvalb off (n0 + n1)).
  - injection ER as _ _ <-. destruct Hst as [_ ->]. rewrite EF, EFS. split; reflexivity.
  - injection ER as _ _ <-.
    destruct Hst as [_ ->]. cbn [m_fds m_fs with_fds gs_fds gs_fs set_ghost].
    rewrite ?m_fds_with_fds, ?m_fs_with_fds.
    split; [first [reflexivity | rewrite EF; reflexivity]| first [exact EFS | reflexivity]].
Qed.

Lemma writev_resW_tr : forall s g fd bs r s1, gs_fds g = gs_fds s -> gs_fs g = gs_fs s ->
  writev_resW s fd bs = Some (r, s1) ->
  exists g1, writev_resW g fd bs = Some (r, g1) /\ gs_fds g1 = gs_fds s1 /\ gs_fs g1 = gs_fs s1.
Proof.
  intros s g fd bs r s1 E1 E2 H. unfold writev_resW, gfd, write_ghost in *. rewrite E1, E2.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H.
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection H as <- <-; eexists; split; [reflexivity| split; assumption]|].
  injection H as <- <-. eexists. split; [reflexivity|]. cbn [gs_fds gs_fs set_ghost]. split; reflexivity.
Qed.

Lemma writev_resW_mo : forall s fd bufs r s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> concat bufs <> [] ->
  writev_resW s fd (bytes_of (concat bufs)) = Some (r, s') -> nstep (NWritevF fd (map bytes_of bufs)) mo rsp mo' evs ->
  evs = [] /\ rsp = eff0 (Z_to_bv 64 r) /\ m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s'.
Proof.
  intros s fd bufs r s' mo rsp mo' evs EF EFS Hne EW Hst.
  cbn [nstep] in Hst. destruct Hst as [-> Hw]. split; [reflexivity|].
  assert (Ec : concat (map bytes_of bufs) = bytes_of (concat bufs)) by (unfold bytes_of; rewrite concat_map; reflexivity).
  rewrite Ec in Hw. unfold writev_res in Hw. rewrite EF, EFS in Hw.
  unfold writev_resW, gfd in EW. cbv zeta in Hw.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:L; [| discriminate EW].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate EW.
  destruct (bytes_of (concat bufs)) as [|b bs'] eqn:Eb.
  { exfalso. apply Hne. unfold bytes_of in Eb. apply map_eq_nil in Eb. exact Eb. }
  destruct (rw_pos_einvalb off (Z.of_nat (length (b :: bs')))).
  - injection EW as <- <-. destruct Hw as [-> ->]. rewrite EF, EFS.
    split; [unfold efferr; rewrite errno_ret_wz by (unfold EINVAL; lia); reflexivity| split; reflexivity].
  - injection EW as <- <-. destruct Hw as [-> ->]. unfold write_ghost. cbv zeta. rewrite L.
    rewrite Z_to_bv_bv_unsigned, m_fds_with_fds, m_fs_with_fds, m_fs_with_fs. cbn [gs_fds gs_fs set_ghost].
    split; [reflexivity| split; reflexivity].
Qed.

Lemma writev_resW_fs : forall s fd bs r s1, writev_resW s fd bs = Some (r, s1) ->
  gs_fs s1 = gs_fs s \/ exists i d, gs_fs s1 = Fs.fs_set_ino_data (gs_fs s) i d.
Proof.
  intros s fd bs r s1 H. unfold writev_resW, gfd in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|] eqn:L;
    try discriminate H.
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection H as _ <-; left; reflexivity|].
  injection H as _ <-. right. unfold write_ghost. cbv zeta. rewrite L. cbn [gs_fs set_ghost].
  eexists _, _. reflexivity.
Qed.

Lemma writev_resW_p : forall s fd bs r s1, writev_resW s fd bs = Some (r, s1) -> gs_p s1 = gs_p s.
Proof.
  intros s fd bs r s1 H. unfold writev_resW in H.
  destruct (gfd s fd) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|]; try discriminate H.
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))); injection H as _ <-; [reflexivity| apply write_ghost_p].
Qed.

Lemma writev_resW_range : forall s fd bs r s1, writev_resW s fd bs = Some (r, s1) -> -4095 <= r.
Proof.
  intros s fd bs r s1 H. unfold writev_resW in H.
  destruct (gfd s fd) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|]; try discriminate H.
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))); injection H as <- _; [unfold EINVAL; lia|].
  pose proof (bv_unsigned_in_range 64 (len_word bs)). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation on FILEs                                                     *)
(* ------------------------------------------------------------------------- *)

Definition RF (f : mfile) (rf : rfile) : Prop :=
  mf_fd f = rf_fd rf /\ mf_wr f = rf_wr rf /\ mf_buf f = rf_buf rf /\ mf_eof f = rf_eof rf.

Definition RFR {A} (x : A * mfile) (y : A * rfile) : Prop := fst x = fst y /\ RF (snd x) (snd y).

Section Stdio.
Context {CE__ : Ceiling}.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).

Local Notation RMiE := (RMiE nameok ne).
Local Notation SR := (SR nameok).

Lemma RMiE_if : forall {A B} (R : A -> B -> Prop) (b : bool) m1 m1' m2 m2',
  RMiE R m1 m2 -> RMiE R m1' m2' -> RMiE R (if b then m1 else m1') (if b then m2 else m2').
Proof. intros A B R b m1 m1' m2 m2' H1 H2. destruct b; assumption. Qed.

Lemma RMiE_ioctlF : forall fd, RMiE eq (g_sys_ioctlFW fd) (r_ioctlF fd).
Proof.
  intros fd s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost nameok s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_ioctlFW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (fd_rangeb fd) eqn:Eg; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_msys_inv in Hp as (rsp & evs & _ & Hst & Hd & -> & -> & Hw). rewrite refusable_plain_F in Hw by reflexivity. cbv iota in Hw. subst w'.
  apply dec_isW_Some in Hd as [-> _].
  cbn [nstep] in Hst. destruct Hst as (-> & -> & _).
  exists (ioctl_resW s fd), rs. split.
  - unfold mrpure, r_ioctlF, mbind, mget, mret. cbn -[fd_rangeb ioctl_resW]. rewrite Eg.
    unfold ioctl_resW, gfd. rewrite Q1. reflexivity.
  - split; [reflexivity|]. split; [apply TrR_nil|]. unfold SR. repeat split; assumption.
Qed.

Lemma RMiE_readv2 : forall fd n0 n1, RMiE eq (g_sys_readv2W fd n0 n1) (r_readv2 fd n0 n1).
Proof.
  intros fd n0 n1 s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost nameok s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_readv2W in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000)) eqn:Eg;
    [|exfalso; eapply wpathP_munr_inv; exact Hp].
  destruct (read_resW s fd (n0 + n1)) as [[[r bs] s1]|] eqn:ER; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_pick_z_bind_inv in Hp as [B0 Hp]. cbv beta in Hp.
  apply wpathP_pick_z_bind_inv in Hp as [B1 Hp]. cbv beta in Hp.
  apply wpathP_msys_bind_inv in Hp as (rsp & u & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  rewrite refusable_plain_F in Hk by reflexivity. cbv beta iota in Hk.
  apply wpathP_mput_bind_inv in Hk. cbv beta in Hk. apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
  destruct (readv2_resW_mo s fd B0 n0 B1 n1 r bs s1 mo rsp mo1 evs (eq_sym G1) (eq_sym G2) ER Hst) as (-> & M1 & M2).
  destruct (read_resW_tr s (ms_g rs) fd (n0 + n1) r bs s1 Q1 Q2 ER) as (g1 & ER' & F1 & F2).
  exists (r, map bv_unsigned bs), (ms_set_g g1 rs). split.
  - unfold mrpure, r_readv2, mbind, mget. cbn -[read_resW fd_rangeb]. rewrite Eg, ER'. reflexivity.
  - split; [reflexivity|]. split; [apply TrR_log; reflexivity|].
    split; [| rewrite (read_resW_p s fd (n0 + n1) r bs s1 ER); reflexivity].
    apply (SR_set_g nameok s1 mo1 w rs g1); [congruence| congruence| | exact F1| exact F2| exact R3].
    rewrite M2, (read_resW_fs s fd (n0 + n1) r bs s1 ER), G2. exact Hn.
Qed.

Lemma RMiE_writevF : forall fd bufs, RMiE eq (g_sys_writevFW fd bufs) (r_writevF fd bufs).
Proof.
  intros fd bufs s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost nameok s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_writevFW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (fd_rangeb fd && (1 <=? zlen (concat bufs)) && (zlen (concat bufs) <=? 0x7ffff000)
            && Nat.leb 1 (length bufs) && Nat.leb (length bufs) 1024) eqn:Eg;
    [|exfalso; eapply wpathP_munr_inv; exact Hp].
  assert (Hne : concat bufs <> []).
  { intros E. rewrite E in Eg. cbn in Eg. rewrite andb_false_r in Eg. discriminate Eg. }
  destruct (writev_resW s fd (bytes_of (concat bufs))) as [[r s1]|] eqn:EW;
    [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  rewrite refusable_plain_F in Hk by reflexivity. cbv beta iota in Hk.
  apply wpathP_mput_bind_inv in Hk. cbv beta in Hk. apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
  apply dec_isW_Some in Hd as [-> _].
  destruct (writev_resW_mo s fd bufs r s1 mo rsp mo1 evs (eq_sym G1) (eq_sym G2) Hne EW Hst) as (-> & _ & M1 & M2).
  destruct (writev_resW_tr s (ms_g rs) fd (bytes_of (concat bufs)) r s1 Q1 Q2 EW) as (g1 & EW' & F1 & F2).
  exists r, (ms_set_g g1 rs). split.
  - unfold mrpure, r_writevF, mbind, mget. cbn -[writev_resW fd_rangeb zlen]. rewrite Eg, EW'. reflexivity.
  - split; [reflexivity|]. split; [apply TrR_log; reflexivity|].
    split; [| rewrite (writev_resW_p s fd _ r s1 EW); reflexivity].
    apply (SR_set_g nameok s1 mo1 w rs g1); [congruence| congruence| | exact F1| exact F2| exact R3].
    destruct (writev_resW_fs s fd _ r s1 EW) as [E | (i & d & E)].
    + rewrite M2, E, G2. exact Hn.
    + rewrite M2, E, G2. apply NAMEOK_SET. exact Hn.
Qed.

(* ------------------------------------------------------------------------- *)
(* The FILE actions                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma RMiE_wvF : forall fd b bs, RMiE eq (mg_wvF fd b bs) (r_wvF fd b bs).
Proof.
  intros fd b bs. unfold mg_wvF, r_wvF.
  apply (RMiE_bind nameok ne) with (Ra := eq); [apply RMiE_writevF|]. intros r1 r2 <-.
  apply RMiE_if; [apply (RMiE_ret nameok ne); reflexivity| apply (RMiE_unr nameok ne)].
Qed.

Lemma RMiE_malloc_ok : forall n, Malloc.size_overflows n = false ->
  RMiE (fun a b => a <> None /\ b <> None) (g_malloc n) (r_malloc n).
Proof.
  intros n Hn s mo w rs tr a s' mo' w' HS Hp.
  destruct (RMiE_malloc nameok ne NE_NOMEM n s mo w rs tr a s' mo' w' HS Hp) as (b & rs' & E & Hr & T & S & O).
  exists b, rs'. split; [exact E|]. split; [|split; [exact T| split; [exact S| exact O]]].
  unfold mrpure, r_malloc in E. rewrite Hn in E. injection E as <- _.
  destruct a; [split; discriminate| contradiction].
Qed.

Lemma RMiE_fdopen : forall fd wr, RMiE (fun a b => a <> None /\ b <> None) (mg_fdopen fd wr) (r_fdopen fd wr).
Proof.
  intros fd wr. unfold mg_fdopen, r_fdopen.
  apply (RMiE_bind nameok ne) with (Ra := fun a b => a <> None /\ b <> None);
    [apply RMiE_malloc_ok; reflexivity|].
  intros o1 o2 [H1 H2]. destruct o1 as [p1|]; [|contradiction]. destruct o2 as [p2|]; [|contradiction].
  apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True).
  - destruct wr.
    + apply (RMiE_bind nameok ne) with (Ra := eq); [apply RMiE_ioctlF|]. intros r1 r2 <-.
      apply RMiE_if; [apply (RMiE_unr nameok ne)| apply (RMiE_ret nameok ne); exact I].
    + apply (RMiE_ret nameok ne). exact I.
  - intros ? ? _. apply (RMiE_ret nameok ne). split; discriminate.
Qed.

Lemma RMiE_fopen : forall path wr, bytes_of path <> [] -> (length (bytes_of path) < path_max)%nat ->
  RMiE (Rsum RF eq) (mg_fopen path wr) (r_fopen path wr).
Proof.
  intros path wr Hne Hlen. unfold mg_fopen, r_fopen.
  apply (RMiE_bind nameok ne) with (Ra := eq);
    [apply (RMiE_openW nameok ne NAMEOK_OPEN); assumption|].
  intros fd1 fd2 <-. apply RMiE_if; [apply (RMiE_ret nameok ne); reflexivity|].
  apply (RMiE_bind nameok ne) with (Ra := fun a b => a <> None /\ b <> None); [apply RMiE_fdopen|].
  intros o1 o2 [H1 H2]. destruct o1 as [p1|]; [|contradiction]. destruct o2 as [p2|]; [|contradiction].
  apply (RMiE_ret nameok ne). cbn. unfold RF. cbn. auto.
Qed.

Lemma RMiE_stdio_read : forall f rf len, RF f rf ->
  RMiE RFR (mg_stdio_read f len) (r_stdio_read rf len).
Proof.
  intros f rf len (E1 & E2 & E3 & E4). unfold mg_stdio_read, r_stdio_read. rewrite E1.
  apply (RMiE_bind nameok ne) with (Ra := eq).
  - apply RMiE_if.
    + eapply (RMiE_mono nameok ne); [apply RMiE_read|]. intros a b [H _]. exact H.
    + apply RMiE_readv2.
  - intros [r bs] p2 <-. cbv beta iota.
    apply RMiE_if; [apply (RMiE_unr nameok ne)|].
    apply RMiE_if; [apply (RMiE_ret nameok ne); split; [reflexivity| unfold RF; cbn; auto]|].
    apply RMiE_if; apply (RMiE_ret nameok ne); split; try reflexivity; unfold RF; cbn; auto.
Qed.

Lemma RMiE_fread_loop : forall fuel f rf len, RF f rf ->
  RMiE RFR (mg_fread_loop fuel f len) (r_fread_loop fuel rf len).
Proof.
  induction fuel as [|fuel IH]; intros f rf len HF; cbn [mg_fread_loop r_fread_loop];
    [apply (RMiE_unr nameok ne)|].
  pose proof HF as (E1 & E2 & E3 & E4). rewrite E4.
  apply RMiE_if; [apply (RMiE_ret nameok ne); split; [reflexivity| exact HF]|].
  apply RMiE_if; [apply (RMiE_ret nameok ne); split; [reflexivity| exact HF]|].
  apply (RMiE_bind nameok ne) with (Ra := RFR); [apply RMiE_stdio_read; exact HF|].
  intros [bs f1] [bs' rf1] [Hb HF1]. cbn [fst snd] in Hb, HF1. subst bs'. cbv beta iota.
  apply RMiE_if; [apply (RMiE_ret nameok ne); split; [reflexivity| exact HF1]|].
  apply (RMiE_bind nameok ne) with (Ra := RFR); [apply IH; exact HF1|].
  intros [rest f2] [rest' rf2] [Hr HF2]. cbn [fst snd] in Hr, HF2. subst rest'. cbv beta iota.
  apply (RMiE_ret nameok ne). split; [reflexivity| exact HF2].
Qed.

Lemma RMiE_fread : forall f rf n, RF f rf -> RMiE RFR (mg_fread f n) (r_fread rf n).
Proof.
  intros f rf n HF. pose proof HF as (E1 & E2 & E3 & E4). unfold mg_fread, r_fread. rewrite E3.
  apply (RMiE_bind nameok ne) with (Ra := RFR).
  - apply RMiE_fread_loop. unfold RF. cbn. auto.
  - intros [rest f1] [rest' rf1] [Hr HF1]. cbn [fst snd] in Hr, HF1. subst rest'. cbv beta iota.
    apply (RMiE_ret nameok ne). split; [reflexivity| exact HF1].
Qed.

Lemma RMiE_fwrite : forall f rf bs, RF f rf -> RMiE RFR (mg_fwrite f bs) (r_fwrite rf bs).
Proof.
  intros f rf bs HF. pose proof HF as (E1 & E2 & E3 & E4). unfold mg_fwrite, r_fwrite. rewrite E1, E3.
  apply RMiE_if.
  - apply (RMiE_bind nameok ne) with (Ra := eq); [apply RMiE_wvF|]. intros ? ? _.
    apply (RMiE_ret nameok ne). split; [reflexivity|]. unfold RF. cbn. auto.
  - apply (RMiE_ret nameok ne). split; [reflexivity|]. unfold RF. cbn. auto.
Qed.

Lemma RMiE_fclose : forall f rf, RF f rf -> RMiE eq (mg_fclose f) (r_fclose rf).
Proof.
  intros f rf HF. pose proof HF as (E1 & E2 & E3 & E4). unfold mg_fclose, r_fclose. rewrite E1, E2, E3.
  apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True).
  - apply RMiE_if; [apply (RMiE_ret nameok ne); exact I|].
    apply RMiE_if; [|apply (RMiE_unr nameok ne)].
    eapply (RMiE_mono nameok ne); [apply RMiE_wvF|]. intros; exact I.
  - intros ? ? _. apply (RMiE_bind nameok ne) with (Ra := eq).
    + eapply (RMiE_mono nameok ne); [apply RMiE_close|]. intros x y [H _]. exact H.
    + intros r1 r2 <-. apply (RMiE_bind nameok ne) with (Ra := fun _ _ => True); [apply (RMiE_free nameok ne NE_NOMEM)|].
      intros ? ? _. apply (RMiE_ret nameok ne). reflexivity.
Qed.

End Stdio.
