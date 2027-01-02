(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require SASpInv.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS DriverInvariant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_S04_FL SA_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA SysOkInstDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DispatchSA D_DISPATCH_proofSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverDispatchA DriverRuntimeKitA DriverStackOperationA DriverSyncUnwindA DriverSlotsA DriverCallerFrameA DpreMinvA GzRhinvCA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
Local Open Scope Z_scope.
Section Dispatch.
  Context {rc : runConstT}.
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.
  Local Notation kit := DriverRuntimeKitA.kit.

  Variable resv : list (Z * Z).
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io).
  Local Notation killD := (ZArmsModelSA.ZKDA resv).
  Local Notation killI := (ZArmsModelSA.ZKIA resv).
  Local Notation killG := (ZArmsModelSA.ZKGA resv).
  Local Notation absent d := (SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d))).
  Local Notation call_ready := (fun F parent m d => absent d /\ DriverSyncUnwindA.before_dispatch F parent m /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_entry F parent m).
  Theorem dispatch
    (arms : forall k, (k < 59)%N -> DriverStackOperationA.at_dispatch resv k) :
    forall k, (k < 59)%N ->
      DispatchSA.dsl_step_call_stmtSA_for resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
        ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit call_ready k.
  Proof.
    eapply D_DISPATCH_proofSA.D_DISPATCH_for; [| |exact DriverDispatchA.exit_kit_keep|exact (DriverDispatchA.head resv)|exact DriverDispatchA.epilogue|exact arms].
    - intros F parent m d [abs _]. exact abs.
    - intros F FB m m' d parent s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid (_ & entry & slot & caller) ok offset keeps fb saved runtime.
      split; [exact runtime|]. split; [eapply DriverSyncUnwindA.arm_ready; eassumption|].
      split; [exact slot|]. exists parent. split; [reflexivity|]. eapply DriverCallerFrameA.kept; eassumption.
  Qed.
  Theorem frame
    (arms : forall k, (k < 59)%N -> DriverStackOperationA.at_dispatch resv k) :
    SA_S04_FL.frag_FLx_stmtSA_for resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit (fun F SPE sv d => absent d /\ SASpInv.unw_okSA F SPE sv /\ DriverSlotsA.slot F).
  Proof.
    eapply SA_S04_FL_proof.frag_FLx_for with (arm_ready:=call_ready); first [CoreCallsA.operation_frame | CoreCallsA.operation_cell
      |exact (dispatch arms) |apply DriverInvariant.preserves |exact DriverDispatchA.exit_kit_keep
      |apply DpreMinvA.dpre_of_minvSA; exact GzRhinvCA.gz_rhinv_model_CA
      |apply SysOkInstDA.sysok_keep59A_inst
      |solve [intros F SPE sv d [abs _]; exact abs]
      |solve [intros F K SPE k s sv m d ctx priv (abs & unwind & slot); split; [exact abs|]; split; [eapply DriverSyncUnwindA.before_step; eassumption|]; split; [exact slot|]; exists K, SPE, k, s, sv; auto]].
  Qed.
End Dispatch.
