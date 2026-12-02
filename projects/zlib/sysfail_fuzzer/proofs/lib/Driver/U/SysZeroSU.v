(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface AllocationControlWalk RDriver_iface RDriver_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.

   
  Definition SYSZ (mm : mem) : Prop := TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent mm SysState.sys_zero.

  Definition sysz_addr (a : Z) : Prop := TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrUS.d_fabsent.

   
  Lemma SYSZ_agree : forall (P : Z -> Prop) m m', magree psegsUS P m m' -> (forall a, sysz_addr a -> P a) -> SYSZ m -> SYSZ m'.
  Proof. intros P m m' AG HP H. unfold SYSZ in *. eapply SysCellsP.sys_cells_magree; [exact AG| exact HP| exact H]. Qed.

  Lemma SYSZ_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> SYSZ m -> SYSZ m'.
  Proof.
    intros LB SP m m' HP. apply (SYSZ_agree _ _ _ HP). intros a Ha. right; left.
    unfold sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  


  Lemma SYSZ_munch : forall W m m', munch W m m' -> wmono psegsUS m m' -> (forall a, sysz_addr a -> outside W a) -> SYSZ m -> SYSZ m'.
  Proof.
    intros W m m' MU WM HW. apply (SYSZ_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.

   
  Lemma SYSZ_init : forall m : mem,
    (forall a : word, (AddrUS.seg2_lo <= bv_unsigned a < AddrUS.img_hi)%Z -> outside (pcrt_written) (bv_unsigned a) -> m a = None) ->
    SYSZ m.
  Proof.
    intros m NONE. pose proof (sys_zero_rw m NONE) as ZR. unfold SYSZ, TrampSysStmt.sys_cells.
    split.
    { apply (InitMem.rw_cells_recast psegsUS m _ [CB 1 (repeat (Z_to_bv 8 0) 1)]).
      - apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; lia.
      - cbn; repeat split; exact I.
      - vm_compute; reflexivity.
      - vm_compute; reflexivity. }
    split.
    { apply (InitMem.rw_cells_recast psegsUS m _ [CB 1616 (repeat (Z_to_bv 8 0) 1616)]).
      - apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; lia.
      - cbn; repeat split; exact I.
      - vm_compute; reflexivity.
      - vm_compute; reflexivity. }
    split.
    { replace (map (Z_to_bv 8) (concat (SysState.s_tab SysState.sys_zero))) with (repeat (Z_to_bv 8 0) 1536) by (vm_compute; reflexivity).
      apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SYS_END; cbn; lia. }
    split.
    { assert (EF : Z.of_nat 1048576 = 1048576) by (vm_compute; reflexivity).
      assert (EN : 1048576%nat = Z.to_nat SysState.FILE_MAX)
        by (apply Nat2Z.inj; rewrite Z2Nat.id by (unfold SysState.FILE_MAX; lia); vm_compute; reflexivity).
      replace (map (Z_to_bv 8) (SysState.s_bytes SysState.sys_zero)) with (repeat (Z_to_bv 8 0) 1048576)
        by (cbn [SysState.s_bytes SysState.sys_zero]; rewrite map_repeat; rewrite <- EN; reflexivity).
      apply ZR; rewrite ?EF; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SYS_END; lia. }
    split.
    { exists (repeat (Z_to_bv 8 0) 4096).
      apply ZR; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SINK, TrampSysStmt.SYS_END; cbn; lia. }
    exact SysStateBody.sys_wf_zero.
  Qed.

   
  Lemma SYSZ_sys_cells : forall m, SYSZ m -> exists S : SysState.sysS, TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m S.
  Proof. intros m H. exists SysState.sys_zero. exact H. Qed.
End CANSEC1.
