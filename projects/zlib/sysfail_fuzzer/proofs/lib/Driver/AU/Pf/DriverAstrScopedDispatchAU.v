(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrScopedOperationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DsFrameSAU.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation implF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation fk_fsize := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverInvariant ZSerDI ZSerS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA SysOkInstDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S04_FL SAU_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA DriverStackOperationA
  DriverCallAU DriverSlotsA DriverCallerFrameA DpreMinvA GzRhinvCAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrControlAU DriverAstrCallsAU DriverAstrRepAU DriverAstrOperationsAU.
Section Dispatch.
  Context {rc : runConstT}.
  Local Notation LR := DriverAstrRepAU.rep.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSAU.AI_SA.
  Local Notation kit := DriverRuntimeKitA.kit.
  Variable resv : list (Z * Z).
  Variable scope : list (DslState.handle DslZlibS.zobj) -> Prop.
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io).
  Local Notation killD := (ZArmsModelSA.ZKDA resv).
  Local Notation killI := (ZArmsModelSA.ZKIA resv).
  Local Notation killG := (ZArmsModelSA.ZKGA resv).
  Local Notation absent d := (SysAbsentOk.sys_absent_ok (zt_sys (d_t d))).
  Local Notation call_ready := (fun F parent m (d : DS) => absent d /\ scope (DState.d_h d) /\ DriverSlotsA.slot F /\ DriverCallerFrameA.at_entry F parent m).

  Theorem dispatch
    (arms : forall k, (k < 59)%N -> DriverAstrScopedOperationAU.at_dispatch resv scope k) :
    forall k, (k < 59)%N -> DriverCallAU.call resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit call_ready k.
  Proof.
    intros k Hk. unfold DriverCallAU.call.
    intros F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre (abs & table & slot & caller).
    destruct (DriverAstrControlAU.dispatch_head resv k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 FR fc m Hpre) as [HU HO].
    pose proof Hpre as (Hk' & AOK & ESP & FP & HMI & Hdi & Hroom & Hnb & Hrv & Hfr & Hgp & Htp & Hfc & Hek & Hgz & TOP).
    apply implMDA_evtF_postSAU.
    assert (Hc : ((k < 28)%N \/ SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
                 \/ ((28 <= k)%N /\ SysState.FILE_MAX < SysState.sysm_file_size (zt_sys (d_t d)))).
    { destruct (N.lt_ge_cases k 28) as [Hlt|Hge]; [left; left; exact Hlt|].
      destruct (Z_le_gt_dec (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX) as [Hle|Hgt].
      - left; right; exact Hle.
      - right; split; [exact Hge| lia]. }
    destruct Hc as [Hc|[H28 Hsz]].
    -  
      eapply implMDA_evtFSAU; [exact (HU Hc)|].
      intros ms1 (FB & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s7' & s8' & s9' & s10'
                  & t3' & t4' & t5' & t6' & FR' & fc' & m' & lo & mid & -> & Hfc1 & BK & HMI1 & TL1 & Hfr1 & Hfk1 & Hp1).
      assert (EK : kit m') by exact (DriverDispatchA.exit_kit_keep F (fun _ => False) m m' Hek Hp1 (D_DISPATCH_proofSAU.minv_glob_shzSAU LR HP AI _ _ _ _ _ HMI1)).
      eapply implMDA_monoSAU.
      + eapply (arms k Hk F FB RNG d s lo mid (dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                  ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' FR' fc' m');
          try eassumption.
        * reflexivity.
        * split; [exact Hfr1|]. split; [exact slot|]. exists s0.
          split; [reflexivity|]. eapply DriverCallerFrameA.kept; eassumption.
        * split; [exact Hroom | exact table].
        * intros H28. destruct Hc as [Hc|Hc]; [lia| exact Hc].
        * split; assumption.
      + intros r s' RNG' ms' [FK Hpost].
        exact (epi_postSAU LR HP AI DriverAstrControlAU.epilogue F FB k RNG RNG' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
                 AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
    -  
      eapply implMDA_monoSAU; [exact (HO H28 Hsz)|].
      intros r s' RNG' ms' (FK & FB & m1 & BK & Hp1 & TL1 & Hpost).
      exact (epi_postSAU LR HP AI DriverAstrControlAU.epilogue F FB k RNG RNG' d m m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
               AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
  Qed.
  Theorem frame
    (arms : forall k, (k < 59)%N -> DriverAstrScopedOperationAU.at_dispatch resv scope k) :
    SAU_S04_FL.frag_FLx_stmtSAU_for resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit (fun F SPE sv d => absent d /\ scope (DState.d_h d) /\ SAUSpInv.unw_okSAU F SPE sv /\ DriverSlotsA.slot F).
  Proof.
    eapply SAU_S04_FL_proof.frag_FLx_for with (arm_ready:=call_ready); first [DriverAstrCallsAU.operation_frame | CoreCallsAU.operation_cell
      |exact (dispatch arms) |apply DriverInvariant.preserves |exact DriverDispatchA.exit_kit_keep
      |solve [intros F R d s m state invariant;
        apply (proj1 (DriverAstrRepAU.memory F R d s m)) in state;
        destruct state as [state _]; eapply DpreMinvA.dpre_of_minvSA;
        first [exact GzRhinvCAU.gz_rhinv_model_CA|exact state|exact invariant]]
      |apply SysOkInstDA.sysok_keep59A_inst
      |solve [intros F SPE sv d [abs _]; exact abs]
      |solve [intros F K SPE s sv m d ctx priv (abs & table & unwind & slot);
        split; [exact abs|]; split; [exact table|]; split; [exact slot|]; exists K, SPE, s, sv; auto]].
  Qed.
End Dispatch.
