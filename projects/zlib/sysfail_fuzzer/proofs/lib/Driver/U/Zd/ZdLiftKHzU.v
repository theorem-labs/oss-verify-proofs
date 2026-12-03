(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdLiftU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLiftHzU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtKDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdReset2KHzU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section LiftKHz.
  Context {rc : runConstT}.
   
  Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
  Hypothesis DEQ_RESET : forall ds1 ds2 zc, dsizesU ds2 -> tree_lens ds2 -> (exists S p, dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
    snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
    /\ DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc)).
  Variables (za zf hdr : Z).

   
  Lemma deflateReset_lift_hz_k :
    ZdStmtKDU.deflateReset_stmtU_k (srep_def0_hz za zf hdr) -> ZdStmtKDU.deflateReset_stmtU_k (srep_def_hz za zf hdr).
  Proof.
    unfold ZdStmtKDU.deflateReset_stmtU_k.
    intros H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds ni ai no ao (ds2 & DQ & S0 & (R4a & R4b & R4c & RD)) PRE SA URC ATL PVR CUR.
    pose proof (ZdLiftHzU.srep0_shape_hz _ _ _ _ _ _ _ _ _ S0) as (SZ2 & TL2 & DI2).
    pose proof (DEQ_RESET ds ds2 (mkZCall [] 0 z) SZ2 TL2 DI2 DQ) as (ER & DQ').
    pose proof (conj R4a (conj R4b R4c)) as R4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRows14U.RS_reset14 ds (mkZCall [] 0 z) R4) as R4'.
    pose proof (proj1 (proj2 (proj2 (proj2 RDIS))) ds z R4 RD) as RD'. cbv zeta in RD'.
    eapply evt_mono.
    { exact (H0 L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo pv z ds2 ni ai no ao S0 PRE (stk_apart_twin _ _ _ _ _ _ DQ SA) URC ATL PVR CUR). }
    intros ms' P. unfold ZdStmt2DU.strm_ivls in *. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_def_blks _ _ DQ) in P.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [d1 r1], (Api14.deflateReset14_m ds2 (mkZCall [] 0 z)) as [d2 r2].
    cbn [fst snd] in ER, DQ', R4', RD'. subst r2.
    eapply zd_ret_mono; [exact P|]. intros m' (S' & CU').
    exact (conj (ZdLiftHzU.srep_def_of0_hz _ _ _ _ _ _ _ _ _ _ DQ' S' R4' RD') CU').
  Qed.

   
  Theorem deflateReset_stmtU_hz_k : (forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDU.ck_libDU (PropExec.mkFP F fc)) ->
    bv_unsigned (Z_to_bv 64 za) <> 0 -> bv_unsigned (Z_to_bv 64 zf) <> 0 -> 0 <= hdr ->
    ZdStmtKDU.deflateReset_stmtU_k (srep_def_hz za zf hdr).
  Proof.
    intros CK ZA0 ZF0 HDR0. apply deflateReset_lift_hz_k.
    exact (ZdReset2KHzU.deflateReset_stmtU0_hz_k_ok za zf hdr ZA0 ZF0 HDR0 CK).
  Qed.
End LiftKHz.



Theorem deflateReset_stmtU_k_zc {rc : runConstT} :
  ZdRdiStmtU.rdi_apisU ->
  (forall ds1 ds2 zc, dsizesU ds2 -> tree_lens ds2 -> (exists S p, dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
     snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
     /\ DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc))) ->
  (forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDU.ck_libDU (PropExec.mkFP F fc)) ->
  ZdStmtKDU.deflateReset_stmtU_k (srep_def_h HK_ZC).
Proof.
  intros RDIS DEQ_RESET CK. unfold srep_def_h, HK_ZC. cbn [hk_za hk_zf hk_hdr].
  apply (deflateReset_stmtU_hz_k RDIS DEQ_RESET); [exact CK | vm_compute; discriminate | vm_compute; discriminate | lia].
Qed.
