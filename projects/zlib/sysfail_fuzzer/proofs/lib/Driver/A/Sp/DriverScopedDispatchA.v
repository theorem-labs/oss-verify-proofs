(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DsFrameSA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DispatchSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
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
  Variable scope : list (DslState.handle DslZlibS.zobj) -> Prop.
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io).
  Local Notation killD := (ZArmsModelSA.ZKDA resv).
  Local Notation killI := (ZArmsModelSA.ZKIA resv).
  Local Notation killG := (ZArmsModelSA.ZKGA resv).
  Local Notation absent d := (SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d))).
  Local Notation call_ready := (fun F parent m d => absent d /\ scope (DState.d_h d) /\ DriverSyncUnwindA.before_dispatch F parent m /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_entry F parent m).
  Theorem dispatch
    (arms : forall k, (k < 59)%N -> DriverScopedOperationA.at_dispatch resv scope k) :
    forall k, (k < 59)%N ->
      DispatchSA.dsl_step_call_stmtSA_for resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
        ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit call_ready k.
  Proof.
    intros k Hk.
    unfold dsl_step_call_stmtSA_for.
    intros F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre (Habs & table & entry & slot & caller).
    destruct (DriverDispatchA.head resv k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 FR fc m Hpre) as [HU HO].
    pose proof Hpre as (Hk' & AOK & ESP & FP & HMI & Hdi & Hroom & Hnb & Hrv & Hfr & Hgp & Htp & Hfc & Hek & Hgz & TOP).
    apply implMDA_evtF_postSA.
    assert (Hc : ((k < 28)%N \/ SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
                 \/ ((28 <= k)%N /\ SysState.FILE_MAX < SysState.sysm_file_size (zt_sys (d_t d)))).
    { destruct (N.lt_ge_cases k 28) as [Hlt|Hge]; [left; left; exact Hlt|].
      destruct (Z_le_gt_dec (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX) as [Hle|Hgt].
      - left; right; exact Hle.
      - right; split; [exact Hge| lia]. }
    destruct Hc as [Hc|[H28 Hsz]].
    -  
      eapply implMDA_evtFSA; [exact (HU Hc)|].
      intros ms1 (FB & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s7' & s8' & s9' & s10'
                  & t3' & t4' & t5' & t6' & FR' & fc' & m' & lo & mid & -> & Hfc1 & BK & HMI1 & TL1 & Hfr1 & Hfk1 & Hp1).
      assert (EK : kit m') by exact (DriverDispatchA.exit_kit_keep F (fun _ => False) m m' Hek Hp1 (minv_glob_shzSA LR HP AI _ _ _ _ _ HMI1)).
      eapply implMDA_monoSA.
      + eapply (arms k Hk F FB RNG d s lo mid (dsl_savesA (Z_to_bv 64 SA_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                  ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' FR' fc' m');
          try eassumption.
        * reflexivity.
        * split; [exact Hroom | exact table].
        * intros H28. destruct Hc as [Hc|Hc]; [lia| exact (conj Hc Habs)].
        * split; [exact EK|]. split; [eapply DriverSyncUnwindA.arm_ready; eassumption|].
          split; [exact slot|]. exists s0. split; [reflexivity|].
          eapply DriverCallerFrameA.kept; eassumption.
      + intros r s' RNG' ms' [FK Hpost].
        exact (epi_postSA LR HP AI DriverDispatchA.epilogue F FB k RNG RNG' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
                 AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
    -  
      eapply implMDA_monoSA; [exact (HO H28 Hsz)|].
      intros r s' RNG' ms' (FK & FB & m1 & BK & Hp1 & TL1 & Hpost).
      exact (epi_postSA LR HP AI DriverDispatchA.epilogue F FB k RNG RNG' d m m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
               AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
  Qed.
  Theorem frame
    (arms : forall k, (k < 59)%N -> DriverScopedOperationA.at_dispatch resv scope k) :
    SA_S04_FL.frag_FLx_stmtSA_for resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit (fun F SPE sv d => absent d /\ scope (DState.d_h d) /\ SASpInv.unw_okSA F SPE sv /\ DriverSlotsA.slot F).
  Proof.
    eapply SA_S04_FL_proof.frag_FLx_for with (arm_ready:=call_ready); first [CoreCallsA.operation_frame | CoreCallsA.operation_cell
      |exact (dispatch arms) |apply DriverInvariant.preserves |exact DriverDispatchA.exit_kit_keep
      |apply DpreMinvA.dpre_of_minvSA; exact GzRhinvCA.gz_rhinv_model_CA
      |apply SysOkInstDA.sysok_keep59A_inst
      |solve [intros F SPE sv d [abs _]; exact abs]
      |solve [intros F K SPE k s sv m d ctx priv (abs & table & unwind & slot); split; [exact abs|]; split; [exact table|]; split; [eapply DriverSyncUnwindA.before_step; eassumption|]; split; [exact slot|]; exists K, SPE, k, s, sv; auto]].
  Qed.
End Dispatch.
