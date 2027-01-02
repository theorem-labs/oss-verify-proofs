(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA ZArmsKitkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import FrameSlots.

Section RunK.

Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Hypothesis get_set1 : forall v s, get1 (set1 v s) = v.
Hypothesis set_set1 : forall v w s, set1 v (set1 w s) = set1 v s.
Hypothesis set_get1 : forall s, set1 (get1 s) s = s.
Hypothesis get_set2 : forall v s, get2 (set2 v s) = v.
Hypothesis set_set2 : forall v w s, set2 v (set2 w s) = set2 v s.
Hypothesis set_get2 : forall s, set2 (get2 s) s = s.
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSDK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatIK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation rsimK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2).

Hint Rewrite @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.loop_live_dmap
             @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.alloc_this_repeat_dmap : rdmap.

Lemma mrep_aux_RT {A} (f1 : N -> MD S1 P1 zt zobj A) (f2 : N -> MD S2 P2 zt zobj A) :
  (forall i E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
     RSDatK E w (f1 i) (f2 i) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w'))) ->
  forall k i acc E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
    RSDatK E w (DslPrimD.mrep_aux k i f1 acc) (DslPrimD.mrep_aux k i f2 acc) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros Hf k. induction k as [|k IH]; intros i acc E w HT; cbn [DslPrimD.mrep_aux].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta. split; [reflexivity| exact HT].
  - eapply RSDat_bind_eqT; [apply Hf; exact HT|]. intros w' a HT'. cbv beta. apply IH. exact HT'.
Qed.

Lemma HKEEP1_unreached_loopD fuel : forall n, HKEEP1 step1 Phi1 (@unreached_loopD S1 P1 zt zobj fuel n).
Proof.
  induction fuel as [|f IH]; intros n; cbn [unreached_loopD].
  - apply HKEEP1_bind; [apply HKEEP1_get| intros d; cbv beta].
    destruct (d_pc d <? zlength (d_prog d)); [apply HKEEP1_unr| hk_gen].
  - apply HKEEP1_bind; [apply HKEEP1_get| intros d; cbv beta].
    destruct (d_pc d <? zlength (d_prog d)); [| hk_gen].
    apply HKEEP1_bind; [unfold unreached_stepD; cbv zeta; hk_gen| intros hit; cbv beta; apply IH].
Qed.

Section ZlibK.

Variables (zstep1 : N -> MD S1 P1 zt zobj Z) (zstep2 : N -> MD S2 P2 zt zobj Z).
Variables (zkd1 : zstrm -> deflate_state -> MD S1 P1 zt zobj unit) (zkd2 : zstrm -> deflate_state -> MD S2 P2 zt zobj unit).
Variables (zki1 : zstrm -> inflate_state -> MD S1 P1 zt zobj unit) (zki2 : zstrm -> inflate_state -> MD S2 P2 zt zobj unit).
Variables (zkg1 : GzStateS.gzst -> MD S1 P1 zt zobj unit) (zkg2 : GzStateS.gzst -> MD S2 P2 zt zobj unit).
Variables (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z).
Variables (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z).

Hypothesis HA : forall k, (k < 59)%N -> k <> 27%N ->
  forall E w, LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> frame_state w ->
    RSDatK E w (zstep1 k) (zstep2 k) eqA.
Hypothesis HKd : forall z ds, RSDK (zkd1 z ds) (zkd2 z ds).
Hypothesis HKi : forall z st, RSDK (zki1 z st) (zki2 z st).

Hypothesis HKgk : forall g, GzCloseRunS.gzclose_ok g -> RSDK (zkg1 g) (zkg2 g).

Hypothesis HKKd : forall z ds, HKEEP1 step1 Phi1 (zkd1 z ds).
Hypothesis HKKi : forall z st, HKEEP1 step1 Phi1 (zki1 z st).
Hypothesis HKKg : forall g, HKEEP1 step1 Phi1 (zkg1 g).
Variable e0 : Z.

#[local] Abbreviation TZ1 := (zlib_targetS_e malloc1 get1 set1 zstep1 zkd1 zki1 zkg1 zser_def zser_inf zser_gz zser_fd e0).
#[local] Abbreviation TZ2 := (zlib_targetS_e malloc2 get2 set2 zstep2 zkd2 zki2 zkg2 zser_def zser_inf zser_gz zser_fd e0).
#[local] Abbreviation PRE1K := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PRE1z (LROOM:=LROOM)).

Definition frame_ready (d : dstate P1 zt zobj) : Prop := PRE1K d /\ frame_state d.
Local Ltac tcbnZ := cbn [dtD_limits dtD_name dtD_ops dtD_init dtD_begin dtD_end dtD_step dtD_kill dtD_serialize zlib_targetS_e].

Lemma z_killS_Rk kind p n : Pk p -> RSDK (z_killS zkd1 zki1 zkg1 kind p n) (z_killS zkd2 zki2 zkg2 kind p n).
Proof.
  intros Hp. unfold z_killS. destruct p as [o|]; [destruct o|];
    first [apply HKd| apply HKi| apply (HKgk _ Hp)| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSD_ret'].
Qed.
Lemma HKEEP1_z_killS kind p n : HKEEP1 step1 Phi1 (z_killS zkd1 zki1 zkg1 kind p n).
Proof. unfold z_killS. destruct p as [o|]; [destruct o|]; first [apply HKKd| apply HKKi| apply HKKg| hk_gen]. Qed.

Lemma PRE1K_T : forall d : dstate P1 zt zobj, PRE1K d -> TBLk (d_h d).
Proof. intros d [_ HO]. exact (TBLk_of_OKH _ HO). Qed.

Lemma frame_ready_T : forall d : dstate P1 zt zobj, frame_ready d -> TBLk (d_h d).
Proof. intros d HPw. unfold frame_ready in HPw. destruct HPw as [HP _]. exact (PRE1K_T d HP). Qed.

Lemma frame_ready_keep : forall d d' : dstate P1 zt zobj, d_blocks d' = d_blocks d -> d_h d' = d_h d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_alloc_n d' = d_alloc_n d ->
  frame_ready d -> frame_ready d'.
Proof.
  intros d d' Hb Hh Ht Hp Ha HPw. unfold frame_ready in *. destruct HPw as [HP HW]. split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PRE1z_keep; eassumption.
  - unfold frame_state, frame_input, slot_input in *. rewrite Ht, Hh, Hp, Hb, Ha. exact HW.
Qed.

Lemma op_mutateS_RkT : forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatK E w (op_mutateS malloc1 get1 set1 zkd1 zki1 zkg1) (op_mutateS malloc2 get2 set2 zkd2 zki2 zkg2)
    (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Lz_req as HLz.
  pose proof z_killS_Rk as HKk. pose proof HKEEP1_z_killS as HKKk.
  unfold op_mutateS. grchain_withKT fatomK.
Qed.

Lemma z_stepS_Rk k : (k < 59)%N -> forall E (w : dstate (P1 * P2) zt zobj), frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w) ->
  RSDatK E w (z_stepS malloc1 get1 set1 zstep1 zkd1 zki1 zkg1 k) (z_stepS malloc2 get2 set2 zstep2 zkd2 zki2 zkg2 k) eqA.
Proof.
  intros Hk E w HPw. unfold frame_ready in HPw. destruct HPw as [[HR HO] HW].
  assert (HAk : k <> 27%N -> RSDatK E w (zstep1 k) (zstep2 k) eqA).
  { intros N27. apply HA; [exact Hk| exact N27| | |].
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_blocks_dmap, length_map in HR. exact HR.
    - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_h_dmap in HO. exact HO.
    - split; [exact (proj1 HW)|exact (proj1 (slot_input_map fst w) (proj2 HW))]. }
  unfold z_stepS. destruct (k =? 27)%N eqn:E27.
  { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_h_dmap in HO.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_post;
      [apply op_mutateS_RkT; exact (TBLk_of_OKH _ HO)| intros w' a1 a2 [Ha _]; exact Ha]. }
  apply N.eqb_neq in E27.
  destruct (28 <=? k)%N; [| exact (HAk E27)].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_tget_bind. cbv beta zeta.
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_t_dmap.
  destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys (d_t w))); [| exact (HAk E27)].
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Lz_req as HLz.
  grchain_with gratom_prim.
Qed.

Local Ltac rsxK :=
  first [ eassumption | reflexivity
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Lz_req
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ops59
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PRE1z_keep
        | exact z_stepS_Rk
        | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.z_beginS_R; rsxK)
        | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.z_endS_R; rsxK)
        | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.z_serS_R; rsxK) ].

Local Ltac rp_caseK := idtac; lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end.
Local Ltac rp_sideK := cbv beta zeta delta [pureD modifyD modify mret ret retD]; autorewrite with rdmap; repeat (progress rp_caseK); reflexivity.
Local Ltac rb_sideK := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.wfields; cbnp; repeat (progress rp_caseK); cbnp; autorewrite with rdmap; reflexivity.
Local Ltac rext_sideK := cbv beta zeta delta [modify]; autorewrite with rdmap; reflexivity.
Local Ltac ropenK := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat; cbv beta zeta delta [pureD modifyD modify putD ret retD];
  autorewrite with rdmap; repeat (progress rp_caseK); apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_mret; rb_sideK.

Lemma frame_iterD_RPk E (w : dstate (P1 * P2) zt zobj) :
  frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w) ->
  RSDatK E w (frame_iterD get1 set1 TZ1) (frame_iterD get2 set2 TZ2) eqA.
Proof.
  intros HP. unfold frame_iterD. tcbnZ.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind
    with (QA := fun w' a1 a2 => a1 = a2 /\ frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w')).
  { unfold frame_hdrD.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_pureG_P with (mw := @frame_hdrD unit (P1 * P2) zt zobj);
      [reflexivity| rp_sideK| rp_sideK| rb_sideK|].
    cbv beta. eapply frame_ready_keep; [| | | | | exact HP]; destruct (hdrZ (d_prog w) (d_pc w)) as [[? ?] ?]; reflexivity. }
  intros w1 raw1 raw2 [<- HP1].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind
    with (QA := fun w' a1 a2 => a1 = a2 /\ frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w')).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_modify_P
      with (w' := sd_budget (sd_nbits w1 0) (d_budget w1 + 1)); [rext_sideK| rext_sideK| rb_sideK|].
    cbv beta. eapply frame_ready_keep; [| | | | | exact HP1]; reflexivity. }
  intros w2 u1 u2 [_ HP2].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind_eq; [| intros w5 u5; ropenK].
  destruct (raw1 =? DSL_OP_VM).
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dsl_vopD_R; rsxK.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind
      with (QA := fun w' a1 a2 => a1 = a2 /\ frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w')).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_modify_P
        with (w' := sd_steps w2 (d_steps w2 + 1)); [rext_sideK| rext_sideK| rb_sideK|].
      cbv beta. eapply frame_ready_keep; [| | | | | exact HP2]; reflexivity. }
    intros w3 u3 u4 [_ HP3]. cbv zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind_eq;
      [ apply z_stepS_Rk; [apply N.mod_upper_bound; first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ops59| discriminate]| exact HP3]
      | intros w4 r; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.accountD_R; rsxK ].
Qed.

Lemma clear_kindD_RkT k : forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatK E w (clear_kindD TZ1 k) (clear_kindD TZ2 k) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. pose proof z_killS_Rk as HKk. pose proof HKEEP1_z_killS as HKKk.
  pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Lz_req as HLz.
  unfold clear_kindD. tcbnZ.
  eapply RSDat_bind_eqT;
    [| intros w' a HT'; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg; cbv beta; split; [reflexivity| exact HT']].
  unfold DslPrimD.mrep. apply mrep_aux_RT; [| exact HT].
  intros i E' w' HT'. cbv beta. grchain_withKT fatomK.
Qed.
Lemma clear_kinds_descD_RkT k : forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatK E w (clear_kinds_descD TZ1 k) (clear_kinds_descD TZ2 k) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  induction k as [|k IH]; intros E w HT; cbn [clear_kinds_descD].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta. split; [reflexivity| exact HT].
  - eapply RSDat_bind_eqT; [apply clear_kindD_RkT; exact HT|]. intros w' a HT'. cbv beta. apply IH. exact HT'.
Qed.
Lemma teardownD_RkT : forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatK E w (teardownD TZ1) (teardownD TZ2) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. pose proof z_killS_Rk as HKk. pose proof HKEEP1_z_killS as HKKk.
  unfold teardownD. tcbnZ.
  eapply RSDat_bind_eqT; [apply clear_kinds_descD_RkT; exact HT|]. intros w1 u HT1. cbv beta.
  eapply RSDat_bind_eqT;
    [| intros w2 a HT2; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg; cbv beta; split; [reflexivity| exact HT2]].
  unfold DslPrimD.mrep. apply mrep_aux_RT; [| exact HT1].
  intros i E' w' HT'. cbv beta. eapply dsl_hclear_Rk with (HK := HKk) (HKK := HKKk). exact HT'.
Qed.

Lemma HKEEP1_dsl_unreachedD : HKEEP1 step1 Phi1 (dsl_unreachedD get1 set1 TZ1).
Proof.
  unfold dsl_unreachedD. tcbnZ. apply HKEEP1_bind; [apply HKEEP1_get| intros d; cbv beta].
  destruct (zlength (d_prog d) <=? d_pc d); [hk_gen|].
  apply HKEEP1_bind; [apply HKEEP1_unreached_loopD| intros n; cbv beta].
  destruct (n =? 0); hk_gen.
Qed.
Lemma dsl_unreachedD_RT : forall E (w : dstate (P1 * P2) zt zobj), TBLk (d_h w) ->
  RSDatK E w (dsl_unreachedD get1 set1 TZ1) (dsl_unreachedD get2 set2 TZ2) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. apply RSDat_keepT; [exact HKEEP1_dsl_unreachedD| | exact HT].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dsl_unreachedD_R; rsxK.
Qed.

Lemma run_framesD_RIk (IF : dstate P1 zt zobj -> S1 -> Model -> Prop)
    (Hpre : forall d s mo, IF d s mo -> frame_ready d)
    (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (frame_iterD get1 set1 TZ1) d s mo
               (fun _ d' s' mo' => IF d' s' mo')) fuel :
  forall E w, RSDatIK IF E w (run_framesD get1 set1 TZ1 fuel) (run_framesD get2 set2 TZ2 fuel)
                (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  induction fuel as [|fuel IH]; intros E w; cbn [run_framesD];
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_getD_bind; autorewrite with rdmap.
  - destruct (loop_live w) eqn:HL.
    + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_unr.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_pure with (P := TBLk (d_h w));
        [intros s1 mo1 HI; pose proof (frame_ready_T _ (Hpre _ _ _ HI)) as HT;
         rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_h_dmap in HT; exact HT| intros HT].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta. split; [reflexivity| exact HT].
  - destruct (loop_live w) eqn:HL.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_pure
        with (P := frame_ready (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst w));
        [intros s1 mo1 HI; exact (Hpre _ _ _ HI)| intros HP].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_bind_conj;
        [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of;
          eapply frame_iterD_RPk; exact HP
        | | intros w' u1 u2 _; apply IH ].
      intros s1 mo1 HI. apply Hfr; [exact HI|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.loop_live_dmap. exact HL.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_pure with (P := TBLk (d_h w));
        [intros s1 mo1 HI; pose proof (frame_ready_T _ (Hpre _ _ _ HI)) as HT;
         rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.d_h_dmap in HT; exact HT| intros HT].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. cbv beta. split; [reflexivity| exact HT].
Qed.

Lemma rbodyD_RIk (IF IR : dstate P1 zt zobj -> S1 -> Model -> Prop)
    (Hpre : forall d s mo, IF d s mo -> frame_ready d)
    (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (frame_iterD get1 set1 TZ1) d s mo
               (fun _ d' s' mo' => IF d' s' mo'))
    (Hentry : forall d s mo, IR d s mo -> IF d s mo) E w rep :
  RSDatIK IR E w (rbodyD free1 get1 set1 TZ1 rep) (rbodyD free2 get2 set2 TZ2 rep) (fun w' r1 r2 => r1 = r2 /\ d_arena w' = []).
Proof.
  unfold rbodyD. tcbnZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_getD_bind. autorewrite with rdmap.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_bind_drop;
    [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_weaken; [exact Hentry| apply (run_framesD_RIk IF Hpre Hfr)]|].
  intros w1 u1 u2 [_ HT1].
  eapply RSDat_bind_eqT; [apply dsl_unreachedD_RT; exact HT1|]. intros w2 u HT2. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind; [apply teardownD_RkT; exact HT2|].
  intros w3 a1 a2 _. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_bind_eq;
    [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.z_endS_R; rsxK|].
  intros w4 ?. cbv beta.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.release_summary_R; try rsxK.
  intros w5 HA5. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_getD_bind. autorewrite with rdmap.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_retg. split; [reflexivity| exact HA5].
Qed.

Lemma run_repeatsD_RIk config payload (IK IR : nat -> dstate P1 zt zobj -> S1 -> Model -> Prop)
    (IF : dstate P1 zt zobj -> S1 -> Model -> Prop)
    (Hpre : forall d s mo, IF d s mo -> frame_ready d)
    (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (frame_iterD get1 set1 TZ1) d s mo
               (fun _ d' s' mo' => IF d' s' mo'))
    (Hentry : forall k d s mo, IR k d s mo -> IF d s mo)
    (Hinit : forall k d s mo, IK (S k) d s mo ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1
         (rinitD TZ1 config payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_terse config)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_step_max Lz config)) d s mo
         (fun _ d' s' mo' => IR k d' s' mo'))
    (Hbody : forall k rep d s mo, IR k d s mo ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (rbodyD free1 get1 set1 TZ1 rep) d s mo
         (fun _ d' s' mo' => IK k d' s' mo')) k :
  forall rep status any_failed E w, d_arena w = [] ->
  RSDatIK (IK k) E w
    (run_repeatsD free1 get1 set1 TZ1 k rep config payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_terse config)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_step_max Lz config) status any_failed)
    (run_repeatsD free2 get2 set2 TZ2 k rep config payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_terse config)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_step_max Lz config) status any_failed) eqA.
Proof.
  induction k as [|k IH]; intros rep status any_failed E w HA0; cbn [run_repeatsD].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat_ret.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_bind_conj;
      [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_of;
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rinitD_R; rsxK
      | intros s1 mo1 HI; exact (Hinit k _ _ _ HI)| ].
    intros w1 u1 u2 _.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDatI_bind_conj;
      [apply (rbodyD_RIk IF (IR k) Hpre Hfr (Hentry k))| intros s1 mo1 HI; exact (Hbody k rep _ _ _ HI)|].
    intros w2 [f1 s1'] [f2 s2'] [E12 HA2]. injection E12 as <- <-. cbv beta iota. apply IH. exact HA2.
Qed.

#[local] Abbreviation TW := (mkTargetD (St:=unit) (ptr:=P1 * P2) (T:=zt) (H:=zobj) Lz (dtD_name TZ1) 59%N (zt_init_e e0)
                              (retD tt) (retD tt) (fun _ => retD 0) (fun _ _ _ => retD tt) (fun _ _ _ => retD None)).

Theorem target_runD_RIk E bitmap config payload (IK IR : nat -> dstate P1 zt zobj -> S1 -> Model -> Prop)
    (IF : dstate P1 zt zobj -> S1 -> Model -> Prop)
    (Hpre : forall d s mo, IF d s mo -> frame_ready d)
    (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (frame_iterD get1 set1 TZ1) d s mo
               (fun _ d' s' mo' => IF d' s' mo'))
    (Hentry : forall k d s mo, IR k d s mo -> IF d s mo)
    (Hinit : forall k d s mo, IK (S k) d s mo ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1
         (rinitD TZ1 config payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_terse config)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_step_max Lz config)) d s mo
         (fun _ d' s' mo' => IR k d' s' mo'))
    (Hbody : forall k rep d s mo, IR k d s mo ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.PATHS1 step1 Phi1 (rbodyD free1 get1 set1 TZ1 rep) d s mo
         (fun _ d' s' mo' => IK k d' s' mo')) :
  CAP 0 [] [] E ->
  rsimK (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\
           IK (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config)) (init_dstate TZ1 bitmap config payload) s1 mo1)
        (target_runD free1 get1 set1 TZ1 bitmap config payload) (target_runD free2 get2 set2 TZ2 bitmap config payload)
        (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
Proof.
  intros HC0. unfold target_runD.
  change (init_dstate TZ1 bitmap config payload)
    with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap fst (init_dstate TW bitmap config payload)).
  change (init_dstate TZ2 bitmap config payload)
    with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.dmap snd (init_dstate TW bitmap config payload)).
  set (w0 := init_dstate TW bitmap config payload).
  cbv zeta.
  eapply rsim_bind.
  - eapply rsim_pre; [apply (run_repeatsD_RIk config payload IK IR IF Hpre Hfr Hentry Hinit Hbody _ _ _ _ E w0); reflexivity|].
    intros s1 mo1 s2 mo2 [HR HI]. split; [split; [exact HR| exact HC0]| exact HI].
  - intros [r1 d1] [r2 d2]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.QW. cbnp.
    apply rsim_exI. intros w'. apply rsim_pure. intros <-. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
    apply rsim_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|].
    exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.wblocks w'). exact (proj1 HR).
Qed.

Theorem runD_zlibS_e_Rk E bitmap config payload IK IR IF
    (IL : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Inv1LawsZ S1 P1 step1 Phi1 get1 set1 malloc1 free1 LROOM
            zstep1 zkd1 zki1 zkg1 zser_def zser_inf zser_gz zser_fd e0 config payload IK IR IF)
    (HSW : forall d s mo, IF d s mo -> frame_state d) :
  CAP 0 [] [] E ->
  rsimK (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\
          IK (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.rp_repeats config))
             (init_dstate (zlib_targetS_e malloc1 get1 set1 zstep1 zkd1 zki1 zkg1 zser_def zser_inf zser_gz zser_fd e0)
                bitmap config payload) s1 mo1)
        (runD_zlibS_e malloc1 free1 get1 set1 zstep1 zkd1 zki1 zkg1 zser_def zser_inf zser_gz zser_fd e0 bitmap config payload)
        (runD_zlibS_e malloc2 free2 get2 set2 zstep2 zkd2 zki2 zkg2 zser_def zser_inf zser_gz zser_fd e0 bitmap config payload)
        (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
Proof.
  intros HC0. unfold runD_zlibS_e.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.Inv1LawsZ in IL.
  destruct IL as [Hpre Hfr Hentry Hinit Hbody].
  exact (target_runD_RIk E bitmap config payload IK IR IF (fun d s mo HI => conj (Hpre d s mo HI) (HSW d s mo HI))
           Hfr Hentry Hinit Hbody HC0).
Qed.
End ZlibK.
End RunK.
