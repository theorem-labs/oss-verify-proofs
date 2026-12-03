(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepD.                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtIU ZcHkStmtIUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndHkU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section E.
  Context {rc : runConstT}.

                                                                            
  Theorem inflateEnd_hkU_e_of :
    (forall n, BrkKeep.brk_keeps (raw_malloc n)) -> (forall p, BrkKeep.brk_keeps (raw_free p)) ->
    forall hk req, ZcHkStmtIU.inflateEnd_hkU hk req -> ZcHkStmtIUE.inflateEnd_hkU_e hk req.
  Proof.
    intros KM KF hk req H. unfold ZcHkStmtIUE.inflateEnd_hkU_e.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab errv HA s z pv SR HP LR NDB ERR BRK AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM PVR PVA PVS.
    eapply implM_mono.
    { eapply (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free KM KF).
      - exact (H d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
                 lo ab errv HA s z pv SR HP LR NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM PVR PVA PVS).
      - exact BRK. }
    intros [zr d'] s' ms' [POST T]. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & EMS & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [exact EMS|]. split; [exact T| exact REST].
  Qed.

                                                                     
  Theorem inflateEnd_zc_e_ok :
    (forall n, BrkKeep.brk_keeps (raw_malloc n)) -> (forall p, BrkKeep.brk_keeps (raw_free p)) ->
    rfree_stmt -> ZcHkStmtIUE.inflateEnd_hkU_e ZRepU.HK_ZC req_zc.
  Proof. intros KM KF FREE. exact (inflateEnd_hkU_e_of KM KF _ _ (ZiEndHkU.inflateEnd_zc_ok FREE)). Qed.

  Theorem inflateEnd_fa_e_ok :
    (forall n, BrkKeep.brk_keeps (raw_malloc n)) -> (forall p, BrkKeep.brk_keeps (raw_free p)) ->
    rfree_stmt -> ZcHkStmtIUE.inflateEnd_hkU_e ZRepU.HK_FA req_fa.
  Proof. intros KM KF FREE. exact (inflateEnd_hkU_e_of KM KF _ _ (ZiEndHkU.inflateEnd_fa_ok FREE)). Qed.
End E.
