(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU DispatchSAU D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA LibRepA DriverCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA.
Local Open Scope Z_scope.
Module Row := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverOperationsA.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition on_input (k:N) (d:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) : Prop.
Proof.
  let row:=eval hnf in (Row.operation resv k) in
  lazymatch row with forall F FB R dx,@?rest F FB R dx => exact (forall F FB R,rest F FB R d) end.
Defined.
Theorem dispatch_on (k:N) (bounded:(28<=k<59)%N) (covered:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->Prop) (arm:forall d,covered d -> on_input k d) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI DriverRuntimeKitA.kit (fun _ _ _ d=>covered d) k.
Proof.
  intros F R d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m
    pre domain.
  destruct (DriverDispatchA.head resv k ltac:(lia) F R d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m pre)
    as [enter skip].
  pose proof pre as (_ & ctx & stack & fp & mem & inv & room & bits & res & ret & gp0 & tp0 & frm & runtime & gzip & top).
  apply implMDA_evtF_postSAU.
  destruct (Z_le_gt_dec (SysState.sysm_file_size (DslZlibS.zt_sys (d_t d))) SysState.FILE_MAX) as [capped|over].
  - eapply implMDA_evtFSAU;[exact (enter (or_intror capped))|].
    intros ms (FB & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s7' & s8' & s9' & s10'
      & t3' & t4' & t5' & t6' & fr' & fc' & m' & lo & mid & -> & frm' & block & mem' & tail & frame & fake & keep).
    pose proof (DriverDispatchA.exit_kit_keep F (fun _=>False) m m' runtime keep (minv_glob_shzSAU LR HP AI _ _ _ _ _ mem')) as kit.
    set (saved:=dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
    eapply implMDA_monoSAU.
    + eapply (arm d domain F FB R s lo mid saved ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' fr' fc' m');
        try solve [eassumption|reflexivity].
      intros _. exact capped.
    + intros r s' R' ms' [range post]. exact (epi_postSAU LR HP AI DriverDispatchA.epilogue F FB k R R' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
        ctx stack block fp top range keep tail post).
  - eapply implMDA_monoSAU;[exact (skip ltac:(lia) ltac:(lia))|].
    intros r s' R' ms' (range & FB & m' & block & keep & tail & post).
    exact (epi_postSAU LR HP AI DriverDispatchA.epilogue F FB k R R' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
        ctx stack block fp top range keep tail post).
Qed.
End Driver.
