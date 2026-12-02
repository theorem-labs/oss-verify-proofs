(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ShadowA StackA LayoutA RTlsA PenvA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA TrampSysStmt2SA.
Open Scope Z_scope.

Local Notation PT := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation SE := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation D := TrampSysStmt2SA.PLAN_DEPTH_A.
Local Ltac closed_bound := vm_compute; first [reflexivity | discriminate].



Lemma plan28_static_window : forall F RNG m,
  ArmStmtSA.fpA F RNG -> ArmStmtSA.glob_shzSA m -> TrampSysStmt2SA.sys_asanA m RNG.
Proof.
  intros F RNG m (_ & _ & _ & R & _) (_ & S & W).
  unfold TrampSysStmt2SA.sys_asanA. split.
  - destruct S as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZS & _). exact ZS.
  - split.
    + unfold Callee6a.asan_win. split; [left; split; closed_bound|].
      split; [closed_bound|]. exists PT, (64 * ((SE + 63) / 64)).
      split; [reflexivity|]. split; [reflexivity|]. split; [closed_bound|]. split; [closed_bound|].
      eapply (ShadowKitA.shw_sub DASImg.psegsAS m ArmStmtSA.A_DSLC_LO
                 (ArmStmtSA.A_DSLC_HI - ArmStmtSA.A_DSLC_LO)); [closed_bound|closed_bound|closed_bound|closed_bound|closed_bound|exact W].
    + unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact R|closed_bound|closed_bound].
Qed.



Lemma plan28_call_environment {rc : runConstT} : forall librep hp AI F FB RNG d s m,
  ArmStmtSA.actx_okA F -> ArmStmtSA.ac_sp F = ArmStmtSA.ac_s1 F + SASpFrame.SA_DS_FRAME ->
  ArmStmtSA.fpA F RNG -> ArmStmtSA.MemInvA librep hp AI (ArmStmtSA.arm_ctxA F FB) RNG d s m ->
  let sp := Z_to_bv 64 (ArmStmtSA.ac_s1 F) in
  TrampSysStmt.sys_pre DASImg.psegsAS AddrAS.d_fabsent D m (DslZlibS.zt_sys (DState.d_t d))
      sp (Z_to_bv 64 RTlsA.RATP_A) (ArmStmtSA.ac_lo F)
  /\ TrampSysStmt2SA.sys_icpt_preA D m RNG sp (ArmStmtSA.ac_lo F)
  /\ ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
  /\ ExecF.rng RNG (ArmStmtSA.ac_lo F) (ArmStmtSA.ac_s1 F - ArmStmtSA.ac_lo F).
Proof.
  intros librep hp AI F FB RNG d s m (Al & Lo & Depth & Sp & Ab & _ & _ & Top & _) E FP
    (c & LA & LBL & errv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
       & Mi & St & _ & Rt & Sh & _ & _ & G & _ & Pe & _ & Sys & _).
  cbv zeta. pose proof FP as (Rs & _ & Ri & _).
  change (stk DASImg.psegsAS m (ArmStmtSA.ac_lo F) (ArmStmtSA.ac_sp F)) in St.
  change (StackA.stk_shz0 DASImg.psegsAS m (ArmStmtSA.ac_sp F) ArmStmtSA.ARM_STACK_A) in Sh.
  destruct Pe as ((Env & _) & _). destruct Env as (_ & Got & _ & Inited & _ & Real & _).
  assert (Slots : CalleeIF6a.rt_imem_slots m) by (split; [exact Got|]; split; assumption).
  pose proof (@ATOP_lo rc) as Floor. unfold SASpFrame.SA_DS_FRAME in E.
  unfold ArmStmtSA.ARM_STACK_A in Depth. change D with 4128.
  assert (SpU : bv_unsigned (Z_to_bv 64 (ArmStmtSA.ac_s1 F)) = ArmStmtSA.ac_s1 F)
    by (apply inr64_unsigned_lit; unfold inr64; lia).
  assert (Small : ArmStmtSA.ac_lo F <= ArmStmtSA.ac_s1 F <= ArmStmtSA.ac_sp F) by lia.
  assert (Bottom : LayoutA.HIGHMEM_LO <= ArmStmtSA.ac_s1 F - 4128) by (unfold LayoutA.HIGHMEM_LO; lia).
  split.
  - unfold TrampSysStmt.sys_pre. rewrite SpU. split; [exact Sys|].
    split; [exact (proj1 (stk_split DASImg.psegsAS m _ _ _ St Small))|].
    split; [lia|]. split; [exact Mi|]. split; [left; eapply Z.le_trans; [|exact Bottom]; closed_bound|closed_bound].
  - split.
    + unfold TrampSysStmt2SA.sys_icpt_preA. rewrite SpU.
      split; [lia|]. split; [exact Bottom|]. split; [lia|].
      split; [Z.div_mod_to_equations; lia|]. split.
      * unfold StackA.stk_shz0 in *. eapply ShadowKitA.shz0_sub; [| | | | |exact Sh]; unfold ArmStmtSA.ARM_STACK_A; lia.
      * split; [exact Rt|]. split; [exact Slots|exact (plan28_static_window F RNG m FP G)].
    + split; [exact Ri|]. eapply ExecF.rng_sub; [exact Rs|lia|lia].
Qed.

Lemma plan28_file_facts : forall s k ents n null,
  SysState.sysm_file_size s <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok s ->
  let s' := SysState.sysm_plan s k ents n null in
  SysState.sysm_file_size s' <= SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok s'.
Proof.
  intros s k ents n null [Cap Abs]. split.
  - unfold SysState.sysm_plan. destruct (k >=? SysState.NKINDS); exact Cap.
  - apply SysAbsentOk.sysm_plan_absent_ok. exact Abs.
Qed.
