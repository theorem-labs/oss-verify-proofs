(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_zallocAW A_zsiteSAU RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU ASpKitFSAU ASpPresSAU ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ShzArithA ASpKitBSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require StepF.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA.
#[local] Abbreviation ablkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.



Definition SAU_TR_RZ1 : Z := (addr! (AddrAUS.f_target_run + 0x438)).
Definition SAU_TR_RZ2 : Z := (addr! (AddrAUS.f_target_run + 0x44c)).
Definition SAU_TR_RZ3 : Z := (addr! (AddrAUS.f_target_run + 0x460)).
Definition SAU_TR_RZ4 : Z := (addr! (AddrAUS.f_target_run + 0x474)).
Definition SAU_TR_RRESET : Z := (addr! (AddrAUS.f_target_run + 0x480)).

#[local] Abbreviation EQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.eqon.
Local Ltac zsz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.
Local Ltac zszin H := repeat match type of H with
  | context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v in H
  end.

 
Lemma eqon_shadow_spanSAU : forall {rc : runConstT} (m m' : mem) lo hi, 0 <= lo -> lo mod 8 = 0 ->
  (forall a', lo <= a' < hi -> EQ m m' (shadow_of a')) ->
  forall x, shadow_of lo <= x < shadow_of lo + (hi - lo) / 8 -> EQ m m' x.
Proof.
  intros rc m m' lo hi L0 L8 E x Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  assert (SX : SHB <= x) by (pose proof (Z.div_pos lo 8 L0 ltac:(lia)); lia).
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shadow_of_granule x SX). apply E. Z.div_mod_to_equations. lia.
Qed.

 
Lemma shadow_span_inSAU : forall lo hi P len, 0 <= lo -> lo mod 8 = 0 -> (hi - lo) mod 8 = 0 -> lo <= P -> 0 < len ->
  P + len <= hi -> forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P len) ->
  shadow_of lo <= a < shadow_of lo + (hi - lo) / 8.
Proof.
  intros lo hi P len L0 L8 H8 LP LN PH a Ha. unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma cb_size_4096SAU : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32769SAU : forall l, Z.of_nat (cells_size [CB 32769 l]) = 32769.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_65536SAU : forall l, Z.of_nat (cells_size [CB 65536 l]) = 65536.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_40001SAU : forall l, Z.of_nat (cells_size [CB 40001 l]) = 40001.
Proof. intros l. reflexivity. Qed.
Lemma cb_size_32768SAU : forall l, Z.of_nat (cells_size [CB 32768 l]) = 32768.
Proof. intros l. reflexivity. Qed.

 
Lemma sys_cells_eqonSAU : forall {rc : runConstT} (m m' : mem) s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= x
             < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent -> EQ m m' x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' s.
Proof.
  intros rc m m' s SC OUT.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_cells in *.
  destruct SC as (H1 & H2 & H3 & H4 & (j & H5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  assert (K : forall A cs, rw_cells psegsAUS m A cs ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= A ->
                A + Z.of_nat (cells_size cs) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent ->
                rw_cells psegsAUS m' A cs).
  { intros A cs H LO HI. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact H|].
    intros x Hx. apply OUT. lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.FBYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - apply K; [exact H1| lia|]. cbn [cells_size csize]. lia.
  - apply K; [exact H2| lia|]. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app. cbn [cells_size csize].
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size_app,
      ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_mapC4A,
      ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_descA, ?L4, ?L5, ?L6, ?L2.
    unfold SysState.NFD. cbn. lia.
  - apply K; [exact H3| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - apply K; [exact H4| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - exists j. apply K; [exact H5| lia|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.cells_size_CB1A.
    match goal with |- context [Z.of_nat ?n] => let z := eval vm_compute in (Z.of_nat n) in
      replace (Z.of_nat n) with z by (vm_compute; reflexivity) end. lia.
  - exact WF.
Qed.

Lemma zgrantA_fieldsSAU : forall (d : DS) p t,
  d_arena (zgrantA d p t) = (p, t) :: d_arena d /\ d_live (zgrantA d p t) = d_live d + t.
Proof. intros d p t. destruct d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA. cbn. split; reflexivity. Qed.

 
Local Ltac dvcbnSAU :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Local Ltac dvcbnSAU_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.

Definition zgrowSAU_c (c : vmc) (A t : Z) : vmc := set_arena c A (mv_live c + t).

Lemma zgrowSAU_rel : forall (hp : option zobj -> Z -> Prop) PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrantA d p t) (zgrowSAU_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA, zgrowSAU_c. dvcbnSAU_in RR. dvcbnSAU. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrowSAU_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= Z.of_N (DSL_LIVE_MAX DslZlib.Lz) ->
  vm_wf (zgrantA d p t).
Proof.
  intros d p t WF T0 TL. cbn in TL.
  destruct WF; constructor; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA; dvcbnSAU; try assumption. lia.
Qed.

Lemma set_arena_wfSAU : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.

 
Lemma slots_scSAU : forall {rc : runConstT} (m : mem) (S1 : Z) (s : trslotsSAU),
  rw_cells psegsAUS m (S1 + SAU_SLOT_OFF) (slotsSAU_cells s) ->
  rw_cells psegsAUS m (S1 + 224) [C8 (wz (ta_scw s)); C8 (wz (ta_scd s)); C8 (wz (ta_sco s)); C8 (wz (ta_sci s))].
Proof.
  intros rc m S1 s H.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_takeSAU _ _ _ 4
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_skipSAU _ _ _ 25 H)) as X.
  unfold slotsSAU_cells, slotsSAU_list in X.
  cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in X.
  unfold SAU_SLOT_OFF in X. replace (S1 + 24 + 200) with (S1 + 224) in X by lia. exact X.
Qed.

Lemma disjoint_from_subSAU : forall W A k A' k', disjoint_from W A k -> A <= A' -> A' + k' <= A + k -> disjoint_from W A' k'.
Proof.
  induction W as [|[l h] W IH]; cbn [disjoint_from]; intros A k A' k' H H1 H2; [exact I|].
  destruct H as [H3 H4]. split; [lia| exact (IH A k A' k' H4 H1 H2)].
Qed.



Section PenvKitSAU.
  Context {rc : runConstT}.
  #[local] Abbreviation shad := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad.

  Lemma penvA_m_munch6SAU : forall W (m m' : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m ->
    munch W m m' -> wmono psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe W ->
    disjoint_from W OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp 8 ->
    disjoint_from W AddrAUS.d___stack_chk_guard 8 ->
    disjoint_from W (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
      (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)
       - shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) ->
    disjoint_from W AddrAUS.img_lo (AddrAUS.f__start - AddrAUS.img_lo) ->
    disjoint_from W (shad AddrAUS.img_lo) (shad AddrAUS.f__start - shad AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
  Proof.
    intros W m m' (ASH & (cn & SSP) & RCL & STRS) MU WM D1 D2 D3 D4 D5 D6.
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM| exact D1]|].
    split.
    { exists cn. destruct SSP as [G1 G2].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard in *.
      split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add]; assumption. }
    split.
    { destruct RCL as [SH LT]. split; [| exact LT].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| exact D4| exact LT]. }
    eapply Forall_impl; [| exact STRS]. intros [a str] (B & FA & A0 & AH & U & AW).
    cbn [fst snd] in *. unfold zlength in AH.
    split.
    { eapply bytes_at_transport; [exact B| exact MU|]. eapply disjoint_from_subSAU; [exact D5| lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length]. lia. }
    split; [exact FA|]. split; [exact A0|]. split; [unfold zlength; exact AH|].
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
      eapply disjoint_from_subSAU; [exact D6| |];
        rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, zlength in *; Z.div_mod_to_equations; lia. }
    destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
    exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.
End PenvKitSAU.



Lemma implS_thenSAU : forall {rc : runConstT} {A} RNG (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.itree OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Nodes.node A)
    (P Q : A -> footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.implS psegsAUS RNG t P ms ->
  (forall r RNG' ms', P r RNG' ms' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG' (Q r RNG') ms') ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.implS psegsAUS RNG t Q ms.
Proof.
  intros rc A RNG t; revert RNG. induction t as [r|n k IH]; intros RNG P Q ms H K.
  - cbn in H |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [exact H|]. intros ms' HP. exact (K _ _ _ HP).
  - cbn in H |- *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' HF. eapply IH; [exact (Hk rsp RNG' HF)| exact K].
Qed.

Lemma implMDA_thenSAU : forall {rc : runConstT} {A} RNG (ma : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) (s : PStateA)
    (P Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG ma s P ms ->
  (forall a s' RNG' ms', P a s' RNG' ms' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG' (Q a s' RNG') ms') ->
  implMDA RNG ma s Q ms.
Proof.
  intros rc A RNG ma s P Q ms H K. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in *.
  eapply implS_thenSAU; [exact H|].
  intros [|[a s']] RNG' ms' HP; cbn in HP |- *.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. exact I.
  - exact (K _ _ _ _ HP).
Qed.

 
 
 
Section KitRSAU.
  Context {rc : runConstT}.

  

  Definition RstabSAU (F : actxA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsSAU) (sv : svregsSAU) (LA : list ablk3) (head armed : Z) : Prop :=
    arena_chain psegsAUS m head (d_arena d) LA
    /\ Forall (fun b : ablk3 => rw_cells psegsAUS m (ab3_addr b + 16)
                  [CB (Z.to_nat (ab3_size b - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (ab3_size b - 16)))]) LA
    /\ 0 <= armed < 256 /\ rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
    /\ rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ BaseSAU F RNG d st m /\ vhull_okA RNG m (V_A F)
    /\ sprivSAU F SPE s sv m.

   
  Definition rzregsSAU (F : actxA) (SPE ra n : Z) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word)
      : bvmap 5 word :=
    lregsSAU F SPE (wz ra) y5 y6 y7 (wz (V_A F)) (wz n) y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31.
End KitRSAU.

 
 
 
Lemma fpA_monoSAU : forall {rc : runConstT} F RNG RNG', fp_le RNG RNG' -> fpA F RNG -> fpA F RNG'.
Proof.
  intros rc F RNG RNG' LE (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng_mono; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption|].
  split; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption.
Qed.

 
Definition sc_ofSAU (k : Z) : Z := if k =? 1 then AddrAUS.d_sc_in else if k =? 2 then AddrAUS.d_sc_out else AddrAUS.d_sc_dict.

Section TrZSAU.
  Context {rc : runConstT}.

  

  Lemma tr_ZblkSAU : forall (k : Z) (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE P : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    k = 1 \/ k = 2 \/ k = 3 ->
    0 <= ac_sp F -> ac_sp F + 256 <= 2^47 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (ac_sp F + 224) 32 ->
    rw_cells psegsAUS m (ac_sp F + 224)
      [C8 (wz SAU_SCW_BASE); C8 (wz SAU_SCD_BASE); C8 (wz SAU_SCO_BASE); C8 (wz SAU_SCI_BASE)] ->
    rw_cells psegsAUS m (sc_ofSAU k) [C8 w] -> mem_inv psegsAUS m ->
    (forall (m' : mem) (y10 y11 : word), y10 = wz (V_A F) -> y11 = wz (if k =? 1 then 16384 else 32768) ->
       rw_cells psegsAUS m' (sc_ofSAU k) [C8 (wz P)] -> munch [(sc_ofSAU k, sc_ofSAU k + 8)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
         (MState.MS (lregsSAU F SPE (wz (if k =? 1 then SAU_TR_RZ2 else if k =? 2 then SAU_TR_RZ3 else SAU_TR_RZ4))
                       x5 x6 x7 y10 y11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
             FR (wz SAU_DSL_ZALLOC) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (lregsSAU F SPE (wz (if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3))
                    x5 x6 x7 (wz P) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          FR (wz (if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros k RNG Q F SPE P w m FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
      HK SP0 SPH RIMG RFR FRW CW MI K.
    pose proof sau_sc_bases as (B1 & B2 & B3 & B4).
    assert (US : bv_unsigned (Z_to_bv 64 (ac_sp F)) = ac_sp F) by (apply MState.unsigned_lit; lia).
    unfold lregsSAU in *. unfold SAU_SCW_BASE, SAU_SCD_BASE, SAU_SCO_BASE, SAU_SCI_BASE in *.
    unfold sc_ofSAU in *.
    set (S1 := ac_sp F) in *. clearbody S1.
    destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb] in *;
      unfold SAU_TR_RZ1, SAU_TR_RZ2, SAU_TR_RZ3, SAU_TR_RZ4, SAU_DSL_ZALLOC in *.
    - pose proof (munch_refl [(AddrAUS.d_sc_in, AddrAUS.d_sc_in + 8)] m) as MUs.
      pose proof (wmono_refl psegsAUS m) as WM.
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep.
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (MState.MS _ _ _ _ _ ?mx _) =>
        first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
      eapply K; [ try (f_equal; lia) | try reflexivity | exact CW | exact MUs | exact WM | exact MI ].
    - pose proof (munch_refl [(AddrAUS.d_sc_out, AddrAUS.d_sc_out + 8)] m) as MUs.
      pose proof (wmono_refl psegsAUS m) as WM.
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep.
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (MState.MS _ _ _ _ _ ?mx _) =>
        first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
      eapply K; [ try (f_equal; lia) | try reflexivity | exact CW | exact MUs | exact WM | exact MI ].
    - pose proof (munch_refl [(AddrAUS.d_sc_dict, AddrAUS.d_sc_dict + 8)] m) as MUs.
      pose proof (wmono_refl psegsAUS m) as WM.
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep.
      lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (MState.MS _ _ _ _ _ ?mx _) =>
        first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
      eapply K; [ try (f_equal; lia) | try reflexivity | exact CW | exact MUs | exact WM | exact MI ].
  Qed.

   
  Lemma tr_Z4SAU : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE P : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    0 <= ac_sp F -> ac_sp F + 256 <= 2^47 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (ac_sp F + 224) 32 ->
    rw_cells psegsAUS m (ac_sp F + 224)
      [C8 (wz SAU_SCW_BASE); C8 (wz SAU_SCD_BASE); C8 (wz SAU_SCO_BASE); C8 (wz SAU_SCI_BASE)] ->
    rw_cells psegsAUS m AddrAUS.d_sc_win [C8 w] -> mem_inv psegsAUS m ->
    (forall (m' : mem) (y11 : word), y11 = wz SAU_SCW_BASE ->
       rw_cells psegsAUS m' AddrAUS.d_sc_win [C8 (wz P)] -> munch [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
         (MState.MS (lregsSAU F SPE (wz SAU_TR_RRESET) x5 x6 x7 (wz P) y11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
             FR (wz SAU_SYSM_RESET) fc None m' (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q
      (MState.MS (lregsSAU F SPE (wz SAU_TR_RZ4) x5 x6 x7 (wz P) x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          FR (wz SAU_TR_RZ4) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q F SPE P w m FR fc x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31
      SP0 SPH RIMG RFR FRW CW MI K.
    pose proof sau_sc_bases as (B1 & B2 & B3 & B4).
    assert (US : bv_unsigned (Z_to_bv 64 (ac_sp F)) = ac_sp F) by (apply MState.unsigned_lit; lia).
    unfold lregsSAU in *. unfold SAU_SCW_BASE, SAU_SCD_BASE, SAU_SCO_BASE, SAU_SCI_BASE in *.
    unfold SAU_TR_RZ4, SAU_TR_RRESET, SAU_SYSM_RESET in *.
    set (S1 := ac_sp F) in *. clearbody S1.
    pose proof (munch_refl [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8)] m) as MUs.
    pose proof (wmono_refl psegsAUS m) as WM.
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep.
    lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (MState.MS _ _ _ _ _ ?mx _) =>
      first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
    eapply K; [ try reflexivity | exact CW | exact MUs | exact WM | exact MI ].
  Qed.
End TrZSAU.

 
 
 
Section FrRSAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB', actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' -> AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.

  

  Lemma rstab_keepSAU : forall F K SPE RNG RNG' (d : DS) st st' (m m' : mem) s sv LA head armed,
    spctx_okSAU F K SPE ->
    (forall b, In b LA -> 16 <= ab3_size b) ->
    RstabSAU F SPE RNG d st m s sv LA head armed ->
    (forall x, ac_sp F <= x < 2^47 -> EQ m m' x) ->
    (forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAUS.d_sc_in <= x < AddrAUS.d_sc_win + 8) -> EQ m m' x) ->
    (forall x, ac_fr F <= x < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
       ~ (V_A F <= x < V_A F + SAU_V_SIZE) -> EQ m m' x) ->
    (forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m' x) ->
    (forall a', ac_sp F <= a' < 2^47 -> EQ m m' (shadow_of a')) ->
    (forall a', ac_fr F <= a' < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
       EQ m m' (shadow_of a')) ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
               < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m' ->
    stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A ->
    psa_so st' = psa_so st -> fp_le RNG RNG' ->
    RstabSAU F SPE RNG' d st' m' s sv LA head armed.
  Proof.
    intros F K SPE RNG RNG' d st st' m m' s sv LA head armed SOK B16
      (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR) ES EI EF EB EHS EHF KHI MI' ST' RT' RR' PEN' SZ0' SW' SOE LE.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SOK) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SOK) as (ES1 & S32).
    pose proof SOK as (AOK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _ & _ & _ & _ & _ & _ & _ & _ & VIM & _).
    pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in EF, EHF.
    assert (FR0 : 0 <= ac_fr F) by (unfold V_A, SAU_V_OFF in VIM; lia).
    assert (FR8 : ac_fr F mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> (x < AddrAUS.d_sc_in \/ AddrAUS.d_sc_win + 8 <= x) -> EQ m m' x)
      by (intros iv x IN Hx HS; apply (EI iv x IN Hx); lia).
    assert (EHF' : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> EQ m m' x).
    { intros x Hx. apply (eqon_shadow_spanSAU m m' (ac_fr F) (ac_fr F + 2048) FR0 FR8 EHF).
      replace (ac_fr F + 2048 - ac_fr F) with 2048 by lia. exact Hx. }
    assert (KIMG : forall ACI A n, (exists iv, In iv CI /\ fst iv <= ACI /\ snd iv >= A + n /\ fst iv <= A) ->
                     A + n <= AddrAUS.d_sc_in \/ AddrAUS.d_sc_win + 8 <= A -> forall x, A <= x < A + n -> EQ m m' x).
    { intros ACI A n (iv & IN & L1 & L2 & L3) HS x Hx. apply (EI' iv x IN); lia. }
     
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|].
      intros x Hx. apply (EB b x); [apply in_or_app; right; exact Hb| lia]. }
    split.
    { apply Forall_forall. intros b Hb. pose proof (proj1 (Forall_forall _ _) PZ b Hb) as RC. cbv beta in RC.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RC|]. intros x Hx. pose proof (B16 b Hb) as B6.
      cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
      apply (EB b x); [apply in_or_app; right; exact Hb| lia]. }
     
    pose proof ACI_DSLC as (ivd & INd & Ld & Hd).
    assert (KD : forall A n, A_DSLC_LO <= A -> A + n <= A_DSLC_HI ->
                   (A + n <= AddrAUS.d_sc_in \/ AddrAUS.d_sc_win + 8 <= A) -> forall x, A <= x < A + n -> EQ m m' x).
    { intros A n L1 L2 HS x Hx. apply (EI' ivd x INd); lia. }
    split; [exact AR|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact ARMC|];
            intros x Hx; cbn in Hx; apply (KD AddrAUS.d_dsl_alloc_armed 1); unfold A_DSLC_LO, A_DSLC_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact FAR|];
            intros x Hx; cbn in Hx; apply (KD AddrAUS.d_fa_ready 1); unfold A_DSLC_LO, A_DSLC_HI; lia|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact IH|];
            intros x Hx; cbn in Hx; apply (KD AddrAUS.d_ihdr 48); unfold A_DSLC_LO, A_DSLC_HI; lia|].
     
    split.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZV|]. intros a Ha. apply EHF'.
      pose proof (shadow_span_inSAU (ac_fr F) (ac_fr F + 2048) (V_A F) SAU_V_SIZE FR0 FR8 ltac:(Z.div_mod_to_equations; lia)
                    ltac:(unfold V_A, SAU_V_OFF; lia) ltac:(unfold SAU_V_SIZE; lia) ltac:(unfold V_A, SAU_V_OFF, SAU_V_SIZE; lia) a Ha) as X.
      replace (ac_fr F + 2048 - ac_fr F) with 2048 in X by lia. exact X. }
     
    split.
    { destruct BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PEN & EV & SYS & SBUF).
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA)) by (apply in_or_app; left; exact INB).
      exists errv.
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A1|];
                intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A2|];
                intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A3|];
                intros x Hx; cbn in Hx; apply (KD PAEF_BLOCK 24); unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK in *; lia|].
        exists rest. split; [exact LRr|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact A4|].
        rewrite cb_size_4096SAU. intros x Hx. apply (KD PAEF_EXT 4096); unfold A_DSLC_LO, A_DSLC_HI, PAEF_EXT in *; lia. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5).
        exists flags, mode, tail, bufbytes.
        pose proof ACI_FILE as (ivf & INf & Lf & Hf). pose proof ACI_BUF as (ivb & INb & Lb & Hb).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F1|];
                intros x Hx; zszin Hx; apply (EI' ivf x INf); lia|].
        split; [exact F2|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact F3|];
                intros x Hx; zszin Hx; apply (EI' ivb x INb); lia|].
        split; [exact F4| exact F5]. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact PAY|]. intros a Ha.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
        apply (proj1 (EB (ac_buf F) a INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact CFG|]. intros a Ha.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Ha.
        apply (proj1 (EB (ac_buf F) a INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split.
      { pose proof ACI_ERRNO as (ive & INe & Le & He).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact ERR|].
        intros x Hx; cbn in Hx; apply (EI' ive x INe); try unfold RERRNO_A in *; lia. }
      split; [split; [apply ACI_GOTSTD; exact RR'| apply ACI_STDC; exact RR']|].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - pose proof ACI_AUXV as (iva & INa & La & Ha).
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact C1|].
          intros x Hx; cbn in Hx; apply (EI' iva x INa); try unfold RAUXV_CELL in *; lia.
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B1|]. intros a Ha.
          rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.bytes_at_eqon; [exact B2|]. intros a Ha.
          rewrite LN in Ha. apply (proj1 (ES a ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [exact RT'|]. split; [exact SZ0'|]. split; [exact SW'|].
      split; [exact (GS_FRAME m m' GLOB KHI)|].
      split; [exact PEN'|].
      split; [exact EV|].
      split.
      { eapply sys_cells_eqonSAU; [exact SYS|].
        intros x Hx. apply (EI' ivd x INd); clear - Ld Hd Hx;
          unfold A_DSLC_LO, A_DSLC_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *; lia. }
      { destruct SBUF as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
        split; [exists io; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S1|];
                rewrite cb_size_32769SAU; intros x Hx; apply (KD AddrAUS.d_sc_io 32769); unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [exists fb; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S2|];
                rewrite cb_size_65536SAU; intros x Hx; apply (KD AddrAUS.d_sc_file 65536); unfold A_DSLC_LO, A_DSLC_HI; lia|].
        split; [exists sa; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S3|];
                rewrite cb_size_40001SAU; intros x Hx; apply (KD AddrAUS.d_sc_astr 40001); unfold A_DSLC_LO, A_DSLC_HI; lia|].
        exists sw; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact S4|];
          rewrite cb_size_32768SAU; intros x Hx; apply (KD AddrAUS.d_ser_win 32768); unfold A_DSLC_LO, A_DSLC_HI; lia. } }
     
    split.
    { destruct VHU as (VHW & VHR). split; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact VHW|]. intros a Ha. apply EHF'.
      assert (HL : ac_fr F <= vhullA_lo (V_A F)) by (unfold vhullA_lo, V_A, SAU_V_OFF; Z.div_mod_to_equations; lia).
      assert (HH : vhullA_hi (V_A F) <= ac_fr F + 2048) by (unfold vhullA_hi, V_A, SAU_V_OFF, VSIZE; Z.div_mod_to_equations; lia).
      assert (HP : vhullA_lo (V_A F) < vhullA_hi (V_A F)) by (unfold vhullA_lo, vhullA_hi, VSIZE; Z.div_mod_to_equations; lia).
      pose proof (shadow_span_inSAU (ac_fr F) (ac_fr F + 2048) (vhullA_lo (V_A F)) (vhullA_hi (V_A F) - vhullA_lo (V_A F))
                    FR0 FR8 ltac:(Z.div_mod_to_equations; lia) HL ltac:(lia) ltac:(lia) a Ha) as X.
      replace (ac_fr F + 2048 - ac_fr F) with 2048 in X by lia. exact X. }
     
    { destruct SPR as ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW).
      pose proof (sv_cellsSAU_size sv) as E6.
      assert (SP0 : 0 <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
      assert (T : forall A cs, rw_cells psegsAUS m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^47 ->
                    rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply ES. lia. }
      assert (TF : forall A cs, rw_cells psegsAUS m A cs -> ac_fr F <= A -> A + Z.of_nat (cells_size cs) <= ac_fr F + 2048 ->
                     (A + Z.of_nat (cells_size cs) <= V_A F \/ V_A F + SAU_V_SIZE <= A) -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2 L3. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply EF; lia. }
      assert (TH : forall A cs, rw_cells psegsAUS m A cs -> shadow_of (ac_fr F) <= A ->
                     A + Z.of_nat (cells_size cs) <= shadow_of (ac_fr F) + 256 -> rw_cells psegsAUS m' A cs).
      { intros A cs R L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact R|].
        intros a Ha. apply EHF'. lia. }
      unfold sprivSAU, fkprivSAU.
      unfold SAU_SLOT_OFF, SAU_GAP_OFF, SAU_SLOT_FR2, SAU_S_OFF, SAU_TR_SAVES, SAU_V_OFF, SAU_V_SIZE, SAU_TR_MID, SAU_TR_LINE,
        SAU_TR_RZ, SAU_TR_FLAGW, SAU_TR_SH_TAIL_OFF in *.
      split; [exists j1; eapply T; [exact S1| lia| zsz; lia]|].
      split; [eapply T; [exact S2| lia| zsz; lia]|].
      split; [exists j3; eapply T; [exact S3| lia| zsz; lia]|].
      split; [eapply T; [exact S4| lia| zsz; lia]|].
      split; [exists j5; eapply T; [exact S5| lia| zsz; lia]|].
      split; [eapply T; [exact S6| lia| lia]|].
      split.
      { destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
        split; [eapply TF; [exact K1| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists j2; eapply TF; [exact K2| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists ln; eapply TF; [exact K3| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [exists j4; eapply TF; [exact K4| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [eapply TF; [exact K5| lia| zsz; lia| zsz; unfold V_A, SAU_V_OFF; lia]|].
        split; [eapply TH; [exact K6| lia| zsz; lia]|].
        eapply TH; [exact K7| lia| zsz; lia]. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ|]. intros a Ha.
        apply (eqon_shadow_spanSAU m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
        eapply shadow_span_inSAU; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.stk_eqon; [exact ST|]. intros a Ha. apply ES. lia. }
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SW|]. intros a Ha.
        apply (eqon_shadow_spanSAU m m' (ac_sp F) (2^47) SP0 ltac:(Z.div_mod_to_equations; lia) EHS).
        eapply shadow_span_inSAU; [| | | | | | exact Ha]; Z.div_mod_to_equations; lia. } }
  Qed.

  

  Lemma r_zallocSAU : forall F K SPE RNG (d : DS) st (m m0 : mem) s sv c LA armed w1 w2 w3 w4 (n ra : Z)
      (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSAU F K SPE -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    4096 <= ra < 2^47 -> ra mod 2 = 0 ->
    0 <= n <= Z.of_N (DSL_BUF_MAX DslZlib.Lz) -> 0 <= d_live d -> d_live d + (16 + n) <= Z.of_N (DSL_LIVE_MAX DslZlib.Lz) ->
    RstabSAU F SPE RNG d st m s sv LA (mv_arena c) armed ->
    (forall b, In b LA -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    VAT psegsAUS m (V_A F) c -> vmc_wf c -> mv_live c = d_live d ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz w2)] ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz w4)] ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    presFA AI F (winFSAU F SPE) m0 m ->
    (forall (p : aptrA) (A : Z) (st1 : PStateA) (RNG1 : footprint) (m1 : mem)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       fp_le RNG RNG1 -> psa_so st1 = psa_so st ->
       RstabSAU F SPE RNG1 (zgrantA d p (16 + n)) st1 m1 s sv ((p, A, 16 + n) :: LA) A armed ->
       (forall b, In b ((p, A, 16 + n) :: LA) -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
       VAT psegsAUS m1 (V_A F) (set_arena c A (mv_live c + (16 + n))) ->
       rw_cells psegsAUS m1 AddrAUS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAUS m1 AddrAUS.d_sc_out [C8 (wz w2)] ->
       rw_cells psegsAUS m1 AddrAUS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAUS m1 AddrAUS.d_sc_win [C8 (wz w4)] ->
       AHEAPa (ac_L F) RNG1 (psa_m st1) (map to_ablock (ac_lb F ++ (p, A, 16 + n) :: LA) ++ ac_fk F) m1 ->
       presFA AI F (winFSAU F SPE) m0 m1 -> mem_inv psegsAUS m1 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG1 (Q1 (true, zgrantA d p (16 + n)) st1 RNG1)
         (MState.MS (lregsSAU F SPE (wz ra) t0 t1 t2 (wz (A + 16)) a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6)
             FR (wz ra) fc None m1 (seg_rom psegsAUS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) st Q1
      (MState.MS (rzregsSAU F SPE ra n y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31) FR
          (wz SAU_DSL_ZALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE RNG d st m m0 s sv c LA armed w1 w2 w3 w4 n ra y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30
      y31 FR fc Q1 SP FP RSV RA1 RA2 NR L0 LOK RS BLA V WFC ELIVE SC1 SC2 SC3 SC4 HP PR0 KC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PENV & EV & SYS & SBUF).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    assert (ALS' : ac_lo F + ARM_STACK_A <= ac_sp F) by exact ALS.
    unfold ARM_STACK_A in ALS.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, SAU_V_OFF in *; lia).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (VINF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.v_in_fake LB (V_A F)).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
      split; [subst LB; apply in_or_app; right; exact INF|]. unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. lia. }
     
    unfold rzregsSAU, lregsSAU, SAU_DSL_ZALLOC.
    eapply implMDA_thenSAU.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.dsl_zalloc_specA AI
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok RESV
                RNG (ac_L F) (ac_sp F) (V_A F) n (ac_lo F) c d st LB m FR fc).
      all: first [ exact V | exact WFC | exact ELIVE | exact HP | exact VINF | exact RV | exact MEMI | exact STK | exact ALO
                 | exact UZ2 | exact UZ1 | exact RSV | exact RTC | exact SZV | exact FP1 | exact FP3 | exact FP6
                 | exact FP7
                 | (unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia)
                 | (clear - A32; Z.div_mod_to_equations; lia)
                 | (rewrite ELIVE; cbn in LOK; lia)
                 | (cbn in NR; lia)
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in *; lia)
                 | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A;
                    lia)
                 | lia ]. }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & -> & MI1 & ST1 & SOE
                    & RT1 & SZV1 & ZP & CASE).
     
    destruct b; [| exfalso; destruct CASE as (BIG & _); rewrite ELIVE in BIG; cbn in LOK; lia].
    destruct CASE as (p & A & -> & -> & BR & LV & HA2 & BLK & V1 & RA & RAS).
    replace (MState.ret_pc (wz ra)) with (wz ra) by (symmetry; apply MState.ret_pc_even; lia).
    pose proof BR as (BKa & BN0 & BTOP & BM16).
    pose proof BKa as BK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
     
    assert (KP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (ac_sp F) a ->
                   ~ (V_A F + 176 <= a < V_A F + 192) -> EQ m m1 a) by exact ZP.
    assert (NVA : forall a, (a < ac_fr F \/ ac_fr F + 2048 <= a) -> ~ (V_A F + 176 <= a < V_A F + 192))
      by (intros a Ha; unfold V_A, SAU_V_OFF; lia).
    assert (SHN : forall a', 0 <= a' < 2^47 -> shadow_of a' < ac_fr F \/ ac_fr F + 2048 <= shadow_of a').
    { intros a' Ha'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a') as H. unfold SHB. clear - FKF Ha' H. lia. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> EQ m m1 x)
      by (intros x Hx; apply KP; [lia| left; lia| apply NVA; lia]).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> EQ m m1 x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      apply KP; [lia| right; left; exists iv; split; [exact IN| lia]| apply NVA; lia]. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> EQ m m1 x).
    { intros x Hx NV. apply KP; [lia| | exact NV]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU. lia. }
    assert (KF' : forall x, ac_fr F <= x < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                    ~ (V_A F <= x < V_A F + SAU_V_SIZE) -> EQ m m1 x).
    { intros x Hx NV. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Hx.
      apply KF; [lia|]. intros H. apply NV. unfold SAU_V_SIZE. lia. }
     
    assert (BLB : forall b, In b (ac_lb F ++ LA) -> ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC)
                     (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN FK5' NE) as D.
      cbn in D. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in D. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m1 x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & BB1).
      pose proof (BLB b Hb) as DF.
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hx, DF. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
      apply KP; [lia| | apply NVA; lia]. right. right. left. exists (to_ablock (q, A0, n0)). split; [exact IN| cbn; lia]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a') -> EQ m m1 (shadow_of a')).
    { intros a' R H. apply KP;
        [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
         pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a'); unfold SHB; lia
        | | apply NVA; exact (SHN a' R)].
      right. right. right. exists a'. split; [exact H| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of]. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> EQ m m1 (shadow_of a')).
    { intros a' Ha. apply KH; [lia|]. right. right.
      exists SAU_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC).
      split; [exact FK5'| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU; lia]. }
    assert (KHF' : forall a', ac_fr F <= a' < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                     EQ m m1 (shadow_of a')).
    { intros a' Ha. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Ha. apply KHF. lia. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m1 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m1 (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      apply (KH a); [lia|]. right. left. exists iv. split; [exact Hiv| exact Hr]. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m1 (shadow_of a')) by (intros a' Ha; apply KH; [lia| left; lia]).
     
    assert (KSH : forall x, shadow_of (ac_sp F - ARM_STACK_A) <= x < shadow_of (ac_sp F - ARM_STACK_A)
                              + (ac_sp F - (ac_sp F - ARM_STACK_A)) / 8 -> EQ m m1 x).
    { apply (eqon_shadow_spanSAU m m1 (ac_sp F - ARM_STACK_A) (ac_sp F)).
      - unfold ARM_STACK_A. lia.
      - unfold ARM_STACK_A. clear - A32. Z.div_mod_to_equations. lia.
      - intros a' Ha'. apply KH; [unfold ARM_STACK_A in Ha'; lia| left; unfold ARM_STACK_A in Ha'; lia]. }
    assert (SZ01 : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ0|]. intros a Ha.
      apply KSH. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (SW1 : stk_shw psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SW|]. intros a Ha.
      apply KSH. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (RR1 : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m1 (Mem.wa i) = None)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HA2).
    assert (PEN1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m1).
    { destruct PENV as (PM & PRG). split.
      - exact (PENV_ZK F LB (ac_sp F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK) ZP HP HA2 PM).
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.penvA_rng_mono RNG RNG' FPLE PRG). }
     
    assert (RS1 : RstabSAU F SPE RNG' d s' m1 s sv LA (mv_arena c) armed).
    { exact (rstab_keepSAU F K SPE RNG RNG' d st s' m m1 s sv LA (mv_arena c) armed SP
               (fun b Hb => proj2 (BLA b Hb)) RS KS (fun iv x IN Hx _ => KI iv x IN Hx) KF' KB KHS KHF' KHI
               MI1 ST1 RT1 RR1 PEN1 SZ01 SW1 SOE FPLE). }
    pose proof RS1 as (CH' & PZ' & AR' & ARMC' & FAR' & IH' & SZV' & BASE' & VHU' & SPR').
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_takeSAU _ _ _ 2 BLK) as HD.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_skipSAU _ _ _ 2 BLK) as PL.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HD, PL.
     
    assert (KSC : forall A0 w, rw_cells psegsAUS m A0 [C8 w] -> A_DSLC_LO <= A0 -> A0 + 8 <= A_DSLC_HI ->
                    rw_cells psegsAUS m1 A0 [C8 w]).
    { intros A0 w H L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact H|].
      destruct ACI_DSLC as (iv & IN & I1 & I2). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
    pose proof (zgrantA_fieldsSAU d p (16 + n)) as (EAR & _).
    eapply KC.
    - exact FPLE.
    - exact SOE.
    -  
      split.
      { rewrite EAR. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [cbn in NR; lia|]. exists (mv_arena c). split; [exact HD| exact CH']. }
      split.
      { constructor; [| exact PZ']. cbn [ab3_addr ab3_size fst snd].
        replace (16 + n - 16) with n by lia. exact PL. }
      split; [exact AR'|]. split; [exact ARMC'|]. split; [exact FAR'|]. split; [exact IH'|]. split; [exact SZV'|].
      split; [exact BASE'|]. split; [exact VHU'| exact SPR'].
    - intros b0 [<-|Hb]; [| exact (BLA b0 Hb)]. unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact BKa| lia].
    - exact V1.
    - apply KSC; [exact SC1| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC2| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC3| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC4| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm; [| exact HA2].
      subst LB. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle.
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
      intros a Ha HC. unfold aclientA, winFSAU in HC.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in HC.
      destruct HC as [[H1 H2]|[(b0 & Hb & Hr)|[(b0 & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      + apply ZP; [exact Ha| left; lia| apply NVA; lia].
      + pose proof (BLB b0 ltac:(apply in_or_app; left; exact Hb)) as DF.
        apply ZP; [exact Ha| | apply NVA; destruct b0 as [[q A0] n0]; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; lia].
        right. right. left. exists (to_ablock b0).
        split; [subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
        destruct b0 as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
      + apply ZP; [exact Ha| | apply NVA; lia].
        right. right. left. exists b0. split; [subst LB; apply in_or_app; right; exact Hb| exact Hr].
      + destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
        apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]| apply NVA; lia].
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b0 & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK. lia. }
        destruct Ha' as [X|(b0 & Hb & Hr)].
        * apply ZP; [exact Ha| | apply NVA; exact (SHN a' A47)].
          right. right. right. exists a'. split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of].
        * destruct b0 as [[q|cl0] A0 n0].
          -- assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A0 n0) LB)
               by (subst LB; apply in_or_app; right; exact Hb).
             cbn in Hr.
             destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 n0 a' HP INb HA2
                         (or_intror INb) Hr) as [E W]. split; [exact E| intros _; exact W].
          -- apply ZP; [exact Ha| | apply NVA; exact (SHN a' A47)].
             right. right. right. exists a'. split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of].
             right. right. exists cl0, A0, n0. split; [subst LB; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
    - exact MI1.
  Qed.

  

  Definition RentSAU (F : actxA) (K : spconstSAU) (SPE : Z) (s : trslotsSAU) (sv : svregsSAU) (m0 : mem) (RNG0 : footprint)
      (ra n L : Z) (LA : list ablk3) (w1 w2 w3 w4 armed : Z) (d : DS) (st : PStateA) (RNG : footprint)
      (ms : machine_state) : Prop :=
    fp_le RNG0 RNG /\ fpA F RNG /\ d_live d = L
    /\ exists (c : vmc) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
              (m : mem),
      ms = MState.MS (rzregsSAU F SPE ra n y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31) FR
              (wz SAU_DSL_ZALLOC) fc None m (seg_rom psegsAUS)
      /\ frm0 fc
      /\ RstabSAU F SPE RNG d st m s sv LA (mv_arena c) armed
      /\ (forall b, In b LA -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b)
      /\ VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz w1)] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz w2)]
      /\ rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz w3)] /\ rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz w4)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ presFA AI F (winFSAU F SPE) m0 m.

   
  Lemma rstab_scSAU : forall F K SPE RNG (d : DS) st (m m' : mem) s sv LA head armed (SC : Z),
    spctx_okSAU F K SPE -> AddrAUS.d_sc_in <= SC -> SC <= AddrAUS.d_sc_win ->
    (forall b, In b LA -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    RstabSAU F SPE RNG d st m s sv LA head armed ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    munch [(SC, SC + 8)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    RstabSAU F SPE RNG d st m' s sv LA head armed
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m'
    /\ (forall m0, presFA AI F (winFSAU F SPE) m0 m -> presFA AI F (winFSAU F SPE) m0 m').
  Proof.
    intros F K SPE RNG d st m m' s sv LA head armed SC SP SCL SCH BLA RS HP MU WM MI'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    assert (ALS' : ac_lo F + ARM_STACK_A <= ac_sp F) by exact ALS.
    unfold ARM_STACK_A in ALS.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PENV & EV & SYS & SBUF).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
     
    assert (KO : forall x, 0 <= x < 2^64 -> (x < SC \/ SC + 8 <= x) -> EQ m m' x).
    { intros x Hx O. split; [apply MU; rewrite Mem.wa_unsigned by lia; cbn [outside]; split; [lia| exact I]| apply WM]. }
    assert (KSH : forall a', 0 <= a' < 2^47 -> EQ m m' (shadow_of a')).
    { intros a' Ha'. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a') as D8.
      apply KO; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB; lia. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> EQ m m' x) by (intros x Hx; apply KO; lia).
    assert (EI' : forall iv x, In iv CI -> fst iv <= x < snd iv -> ~ (AddrAUS.d_sc_in <= x < AddrAUS.d_sc_win + 8) -> EQ m m' x).
    { intros iv x IN Hx NS. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. apply KO; lia. }
    assert (KF' : forall x, ac_fr F <= x < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                    ~ (V_A F <= x < V_A F + SAU_V_SIZE) -> EQ m m' x).
    { intros x Hx NV. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Hx. apply KO; lia. }
    assert (BLO : forall b, In b (ac_lb F ++ LA) -> AddrAUS.img_hi <= ab3_addr b /\ 0 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & BB2 & BB1).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m' x)
      by (intros b x Hb Hx; pose proof (BLO b Hb); apply KO; lia).
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m' (shadow_of a')) by (intros a' Ha'; apply KSH; lia).
    assert (KHF' : forall a', ac_fr F <= a' < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                     EQ m m' (shadow_of a')).
    { intros a' Ha'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Ha'. apply KSH. lia. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. exact (KSH a ltac:(lia)). }
    assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.stk_eqon; [exact STK|]. intros a Ha. apply KO; lia. }
     
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m st) LB m').
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI (ac_L F) RNG (psa_m st) _ m m'
                [(SC, SC + 8)] HP MU WM _).
      destruct ACI_DSLC as (iv & IN & I1 & I2).
      constructor; [| constructor]. left. right. left. exists iv.
      split; [exact IN| cbn [fst snd]; unfold A_DSLC_LO, A_DSLC_HI in *; lia]. }
    assert (RT' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP' RTC).
    assert (RR' : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m' (Mem.wa i) = None)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP').
    assert (KSHs : forall x, shadow_of (ac_sp F - ARM_STACK_A) <= x < shadow_of (ac_sp F - ARM_STACK_A)
                               + (ac_sp F - (ac_sp F - ARM_STACK_A)) / 8 -> EQ m m' x).
    { apply (eqon_shadow_spanSAU m m' (ac_sp F - ARM_STACK_A) (ac_sp F)).
      - unfold ARM_STACK_A. lia.
      - unfold ARM_STACK_A. clear - A32. Z.div_mod_to_equations. lia.
      - intros a' Ha'. apply KSH. unfold ARM_STACK_A in Ha'. lia. }
    assert (SZ0' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ0|]. intros a Ha.
      apply KSHs. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (SW' : stk_shw psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SW|]. intros a Ha.
      apply KSHs. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (PEN' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m').
    { destruct PENV as (PM & PRG). split; [| exact PRG].
      eapply penvA_m_munch6SAU; [exact PM| exact MU| exact WM| | | | | |].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe. cbn [disjoint_from]. repeat split; try exact I; lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp. cbn [disjoint_from]. split; [lia| exact I].
      - cbn [disjoint_from]. split; [lia| exact I].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi
             disjoint_from].
        rewrite ?Z.shiftr_div_pow2 by lia. split; [Z.div_mod_to_equations; lia| exact I].
      - cbn [disjoint_from]. split; [lia| exact I].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
        cbn [disjoint_from]. rewrite ?Z.shiftr_div_pow2 by lia. split; [Z.div_mod_to_equations; lia| exact I]. }
    pose proof (rstab_keepSAU F K SPE RNG RNG d st st m m' s sv LA head armed SP (fun b Hb => proj2 (BLA b Hb)) RS KS EI' KF' KB
                  KHS KHF' KHI MI' ST' RT' RR' PEN' SZ0' SW' eq_refl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl RNG))
      as RS'.
    split; [exact RS'|]. split; [exact HP'|].
     
    intros m0 PR0. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [| exact I].
    unfold aclientA, winFSAU, alib_w in HC. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    + lia.
    + pose proof (BLO b ltac:(apply in_or_app; left; exact Hb)) as BB. lia.
    + pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKb. lia.
    + destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, A_DSLC_LO, A_DSLC_HI in *. lia.
    + assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK. lia. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a') as D8.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB. lia.
  Qed.

  

  Lemma r_stepkSAU : forall (k : Z) F K SPE (s : trslotsSAU) sv (m0 : mem) RNG0 armed (d : DS) st RNG ms L LA w1 w2 w3 w4 (n : Z)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    k = 1 \/ k = 2 \/ k = 3 ->
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invSAU F K s ->
    0 <= n <= Z.of_N (DSL_BUF_MAX DslZlib.Lz) -> 0 <= L -> L + (16 + n) <= Z.of_N (DSL_LIVE_MAX DslZlib.Lz) ->
    RentSAU F K SPE s sv m0 RNG0 (if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3) n L LA
      w1 w2 w3 w4 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentSAU F K SPE s sv m0 RNG0 (if k =? 1 then SAU_TR_RZ2 else if k =? 2 then SAU_TR_RZ3 else SAU_TR_RZ4)
         (if k =? 1 then 16384 else 32768) (L + (16 + n)) ((p, A, 16 + n) :: LA)
         (if k =? 1 then A + 16 else w1) (if k =? 2 then A + 16 else w2) (if k =? 3 then A + 16 else w3) w4 armed
         (zgrantA d p (16 + n)) st' RNG' ms' ->
       Q1 (true, zgrantA d p (16 + n)) st' RNG' ms') ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) st Q1 ms.
  Proof.
    intros k F K SPE s sv m0 RNG0 armed d st RNG ms L LA w1 w2 w3 w4 n Q1 HK SP RSV SLI NR L0 LOK RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x20 & x22 & x24 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    set (ra := if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3) in *.
    assert (RAB : 4096 <= ra < 2^47 /\ ra mod 2 = 0)
      by (subst ra; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; unfold SAU_TR_RZ1, SAU_TR_RZ2, SAU_TR_RZ3;
          (split; [lia| reflexivity])).
    set (SC := sc_ofSAU k) in *.
    assert (SCB : AddrAUS.d_sc_in <= SC /\ SC <= AddrAUS.d_sc_win)
      by (subst SC; unfold sc_ofSAU; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; lia).
    eapply (r_zallocSAU F K SPE RNG d st m m0 s sv c LA armed w1 w2 w3 w4 n ra
              y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 FR fc Q1 SP FP RSV);
      [exact (proj1 RAB)| exact (proj2 RAB)| exact NR| lia| lia| exact RS| exact BLA| exact V| exact WFC| exact ELIVE
      | exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 BLA1 V1 S1 S2 S3 S4 HP1 PR1 MI1.
     
    pose proof (fpA_monoSAU F RNG RNG1 LE1 FP) as FP1'.
    pose proof FP1' as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof SPR1 as (_ & SLOTS & _).
    pose proof (slots_scSAU m1 (ac_sp F) s SLOTS) as FRW.
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESCW & ESCD & ESCO & ESCI & _).
    rewrite ESCW, ESCD, ESCO, ESCI in FRW.
    assert (CWk : rw_cells psegsAUS m1 SC [C8 (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3))])
      by (subst SC; unfold sc_ofSAU; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; assumption).
    apply (tr_ZblkSAU k RNG1 _ F SPE (A + 16) (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3)) m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    - exact HK.
    - lia.
    - lia.
    - exact FI1.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FS1| lia| lia].
    - exact FRW.
    - exact CWk.
    - exact MI1.
    - intros m' y10 y11 E10 E11 CW' MU' WM' MI'. subst y10 y11. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (rstab_scSAU F K SPE RNG1 (zgrantA d p (16 + n)) st1 m1 m' s sv ((p, A, 16 + n) :: LA) A armed SC
                  SP (proj1 SCB) (proj2 SCB) BLA1 RS1 HP1 MU' WM' MI') as (RS2 & HP2 & PR2).
      pose proof (zgrantA_fieldsSAU d p (16 + n)) as (_ & ELV).
      pose proof (BLA1 (p, A, 16 + n) (or_introl eq_refl)) as (BKA & _).
      unfold ab3_addr, ab3_size in BKA. cbn [fst snd] in BKA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKA.
      assert (DJ : forall A0, (A0 + 8 <= SC \/ SC + 8 <= A0) -> disjoint_from [(SC, SC + 8)] A0 8)
        by (intros A0 H0; cbn [disjoint_from]; split; [lia| exact I]).
      apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption|].
      split; [exact FP1'|]. split; [rewrite ELV, DL; reflexivity|].
      exists (set_arena c A (mv_live c + (16 + n))),
        t0, t1, t2, a2, a3, a4, a5, a6, a7, x20, x22, x24, t3, t4, t5, t6, FR, fc, m'.
      split; [unfold rzregsSAU; reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA1|].
      split.
      { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V1| exact MU'|].
        rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE. split; [| exact I].
        subst SC. unfold sc_ofSAU. destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; unfold V_A, SAU_V_OFF in *; lia. }
      split; [apply set_arena_wfSAU; [exact WFC| unfold zu64; lia| unfold zu64; cbn in LOK; lia]|].
      split; [exact (zgrowSAU_rel hp _ _ d c p A (16 + n) REL)|].
      split; [apply zgrowSAU_wf; [exact WF| lia| lia]|].
      subst SC. unfold sc_ofSAU in *.
      destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb] in CW', MU', DJ |- *.
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia]|]).
      all: (split; [exact HP2| exact (PR2 m0 PR1)]).
  Qed.

  

  Lemma r_step4SAU : forall F K SPE (s : trslotsSAU) sv (m0 : mem) RNG0 armed (d : DS) st RNG ms (p1 p2 p3 : aptrA) A1 A2 A3
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invSAU F K s ->
    RentSAU F K SPE s sv m0 RNG0 SAU_TR_RZ4 32768 (SAU_ZSZ_A + SAU_ZSZ_B + SAU_ZSZ_C)
      [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] (A1 + 16) (A2 + 16) (A3 + 16) 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' (c' : vmc)
            (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32) (m' : mem),
       fp_le RNG0 RNG' -> fpA F RNG' -> frm0 fc ->
       RstabSAU F SPE RNG' (zgrantA d p SAU_ZSZ_C) st' m' s sv
         [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] A armed ->
       (forall b, In b [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] ->
          ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
       VAT psegsAUS m' (V_A F) c' -> mv_arena c' = A -> vmc_wf c' ->
       vm_rel hp (ac_pay F) (ac_cfg F) (zgrantA d p SAU_ZSZ_C) c' -> vm_wf (zgrantA d p SAU_ZSZ_C) ->
       rw_cells psegsAUS m' AddrAUS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAUS m' AddrAUS.d_sc_out [C8 (wz (A2 + 16))] ->
       rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAUS m' AddrAUS.d_sc_win [C8 (wz (A + 16))] ->
       AHEAPa (ac_L F) RNG' (psa_m st')
         (map to_ablock (ac_lb F ++ [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)])
          ++ ac_fk F) m' ->
       presFA AI F (winFSAU F SPE) m0 m' ->
       Q1 (true, zgrantA d p SAU_ZSZ_C) st' RNG'
         (MState.MS (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
                       x20 x22 x24 y28 y29 y30 y31)
             FR (wz SAU_SYSM_RESET) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 32768) d) st Q1 ms.
  Proof.
    intros F K SPE s sv m0 RNG0 armed d st RNG ms p1 p2 p3 A1 A2 A3 Q1 SP RSV SLI RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x20 & x22 & x24 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    eapply (r_zallocSAU F K SPE RNG d st m m0 s sv c [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] armed
              (A1 + 16) (A2 + 16) (A3 + 16) 0 32768 SAU_TR_RZ4
              y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 FR fc Q1 SP FP RSV);
      [unfold SAU_TR_RZ4; lia| unfold SAU_TR_RZ4; reflexivity| cbn; lia
      | rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; lia
      | rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; cbn; lia
      | exact RS| exact BLA| exact V| exact WFC| exact ELIVE
      | exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 BLA1 V1 S1 S2 S3 S4 HP1 PR1 MI1.
    replace (16 + 32768) with SAU_ZSZ_C in * by reflexivity.
    pose proof (fpA_monoSAU F RNG RNG1 LE1 FP) as FP1'.
    pose proof FP1' as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof SPR1 as (_ & SLOTS & _).
    pose proof (slots_scSAU m1 (ac_sp F) s SLOTS) as FRW.
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESCW & ESCD & ESCO & ESCI & _).
    rewrite ESCW, ESCD, ESCO, ESCI in FRW.
    apply (tr_Z4SAU RNG1 _ F SPE (A + 16) (wz 0) m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    - lia.
    - lia.
    - exact FI1.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FS1| lia| lia].
    - exact FRW.
    - exact S4.
    - exact MI1.
    - intros m' y11 E11 CW' MU' WM' MI'. subst y11. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (rstab_scSAU F K SPE RNG1 (zgrantA d p SAU_ZSZ_C) st1 m1 m' s sv
                  ((p, A, SAU_ZSZ_C) :: [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) A armed AddrAUS.d_sc_win
                  SP ltac:(lia) ltac:(lia) BLA1 RS1 HP1 MU' WM' MI') as (RS2 & HP2 & PR2).
      pose proof (BLA1 (p, A, SAU_ZSZ_C) (or_introl eq_refl)) as (BKA & _).
      unfold ab3_addr, ab3_size in BKA. cbn [fst snd] in BKA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKA.
      assert (DJ : forall A0, (A0 + 8 <= AddrAUS.d_sc_win \/ AddrAUS.d_sc_win + 8 <= A0) ->
                     disjoint_from [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8)] A0 8)
        by (intros A0 H0; cbn [disjoint_from]; split; [lia| exact I]).
      eapply (KQ p A st1 RNG1 (set_arena c A (mv_live c + SAU_ZSZ_C)) t0 t1 t2 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6 FR fc m').
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption.
      + exact FP1'.
      + exact FRM.
      + exact RS2.
      + exact BLA1.
      + unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V1| exact MU'|].
        rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE. split; [| exact I]. unfold V_A, SAU_V_OFF in *. lia.
      + reflexivity.
      + apply set_arena_wfSAU; [exact WFC| unfold zu64, SAU_ZSZ_C in *; lia| unfold zu64, SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C in *; lia].
      + exact (zgrowSAU_rel hp _ _ d c p A SAU_ZSZ_C REL).
      + apply zgrowSAU_wf; [exact WF| unfold SAU_ZSZ_C; lia| rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; cbn; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S1| exact MU'| apply DJ; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S2| exact MU'| apply DJ; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S3| exact MU'| apply DJ; lia].
      + exact CW'.
      + exact HP2.
      + exact (PR2 m0 PR1).
  Qed.
End FrRSAU.
