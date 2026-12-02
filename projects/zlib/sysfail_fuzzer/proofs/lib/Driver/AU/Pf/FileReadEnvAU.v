(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA StackA LayoutA RTlsA PenvA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU TrampSysStmt2SAU.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Plan28CallEnvSA.
Local Notation D := TrampSysStmt2SAU.FGET_DEPTH_A.
Local Ltac closed_bound := vm_compute; first [reflexivity | discriminate].

Lemma get_call_environment30SA {rc : runConstT} : forall librep hp AI F FB RNG d s m,
  ArmStmtSAU.actx_okA F -> ArmStmtSAU.ac_sp F = ArmStmtSAU.ac_s1 F + SAUSpFrame.SAU_DS_FRAME ->
  ArmStmtSAU.fpA F RNG -> ArmStmtSAU.MemInvA librep hp AI (ArmStmtSAU.arm_ctxA F FB) RNG d s m ->
  let sp := Z_to_bv 64 (ArmStmtSAU.ac_s1 F) in
  TrampSysStmt.sys_pre DAUSImg.psegsAUS AddrAUS.d_fabsent D m (DslZlibS.zt_sys (DState.d_t d))
      sp (Z_to_bv 64 RTlsA.RATP_A) (ArmStmtSAU.ac_lo F)
  /\ TrampSysStmt2SAU.sys_icpt_preA D m RNG sp (ArmStmtSAU.ac_lo F)
  /\ ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
  /\ ExecF.rng RNG (ArmStmtSAU.ac_lo F) (ArmStmtSAU.ac_s1 F - ArmStmtSAU.ac_lo F).
Proof.
  intros librep hp AI F FB RNG d s m OK E FP M. cbv zeta.
  pose proof (Plan28CallEnvSA.plan28_call_environment librep hp AI F FB RNG d s m OK E FP M)
    as (Sys & Icpt & Ranges).
  destruct Sys as (Cells & Stack & _ & Mem & _ & Tp).
  destruct Icpt as (Image & _ & SpHi & Align & _ & Runtime).
  destruct OK as (_ & Floor & Depth & Sp & Ab & _).
  pose proof (@ATOP_lo rc) as ATop. unfold SAUSpFrame.SAU_DS_FRAME in E.
  unfold ArmStmtSAU.ARM_STACK_A in Depth. change D with 4144.
  assert (U : bv_unsigned (Z_to_bv 64 (ArmStmtSAU.ac_s1 F)) = ArmStmtSAU.ac_s1 F)
    by (apply inr64_unsigned_lit; unfold inr64; lia).
  assert (Low : LayoutA.HIGHMEM_LO <= ArmStmtSAU.ac_s1 F - 4144)
    by (unfold LayoutA.HIGHMEM_LO; lia).
  split.
  - unfold TrampSysStmt.sys_pre. refine (conj Cells (conj Stack (conj _ (conj Mem (conj _ Tp))))).
    + rewrite U. lia.
    + left. rewrite U. eapply Z.le_trans; [|exact Low]; closed_bound.
  - split; [|exact Ranges]. unfold TrampSysStmt2SAU.sys_icpt_preA.
    refine (conj Image (conj _ (conj SpHi (conj Align (conj _ Runtime))))); rewrite U; [exact Low|].
    assert (Sh : StackA.stk_shz0 DAUSImg.psegsAUS m (ArmStmtSAU.ac_sp F) ArmStmtSAU.ARM_STACK_A).
    { destruct M as (c & LA & LBL & errv & H). repeat first [exact (proj1 H) | apply proj2 in H]. }
    unfold StackA.stk_shz0 in *. eapply ShadowKitA.shz0_sub; [| | | | |exact Sh]; unfold ArmStmtSAU.ARM_STACK_A; lia.
Qed.
