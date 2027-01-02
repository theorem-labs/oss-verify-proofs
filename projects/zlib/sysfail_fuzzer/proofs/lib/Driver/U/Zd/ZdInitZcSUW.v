(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalk1U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtUEW ZcHkStmtSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitZcClosedUEW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Lemma zcfix_errno_denSU : forall (D : DS),
  DslZlibS.zt_errno (d_t (sd_t D (DslZlibS.zt_set_errno (d_t D) DslZlibS.ENOMEM))) = DslZlibS.ENOMEM.
Proof.
  intros D. pose proof ZHooksSFacts.zt_errno_set as ZE. unfold ZHooksSFacts.zt_errno_set_stmt in ZE. exact (ZE _ _).
Qed.

Lemma zcfix_shape_denSU : forall (d : DS) B n1,
  sd_t (sd_alloc_n (sd_blocks d B) n1) (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM)
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d)
        (DslZlibS.zt_errno (d_t (sd_t (sd_alloc_n (sd_blocks d B) n1)
                                   (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM)))))) B)
      (d_alloc_n (sd_t (sd_alloc_n (sd_blocks d B) n1) (DslZlibS.zt_set_errno (d_t (sd_alloc_n (sd_blocks d B) n1)) DslZlibS.ENOMEM))).
Proof. intros d B n1. rewrite zcfix_errno_denSU. reflexivity. Qed.

Lemma zcfix_shape_okSU : forall (d : DS) B n1,
  sd_alloc_n (sd_blocks d B) n1
  = sd_alloc_n (sd_blocks (sd_t d (DslZlibS.zt_set_errno (d_t d) (DslZlibS.zt_errno (d_t (sd_alloc_n (sd_blocks d B) n1))))) B)
      (d_alloc_n (sd_alloc_n (sd_blocks d B) n1)).
Proof.
  intros d B n1. change (d_t (sd_alloc_n (sd_blocks d B) n1)) with (d_t d).
  pose proof ZHooksSFacts.zt_set_errno_same as ZS. unfold ZHooksSFacts.zt_set_errno_same_stmt in ZS. rewrite ZS. reflexivity.
Qed.

Section ZdInitZcSUW.
  Context {rc : runConstT}.

   
  Theorem init2_zc_okSUW : ZcHkStmtSUW.deflateInit2_zcSUW.
  Proof.
    unfold ZcHkStmtSUW.deflateInit2_zcSUW.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
      errv junk0 junk1 HP LBL0 AEF ERR ERRV BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0
      PVR PVBC LR WR MR SR.
    pose proof (@ZdInitZcClosedUEW.init2_zc_closed_e_full rc) as UE. unfold ZcHkStmtUEW.deflateInit2_zcU_eW in UE.
    apply ZHooksSFacts.zliftZC_implM_of.
    eapply implM_mono.
    { exact (UE d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv level wb ml st0
               errv junk0 junk1 HP LBL0 AEF ERR BRK0 AUX MI URO ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS PV8 PV0
               PVR PVBC LR WR MR SR). }
    intros [[os zr] d1] st' ms' HQ. cbn [fst snd] in *. cbv beta iota in HQ |- *.
    set (L := ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) in *.
    destruct HQ as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL &
                    E & HB & FRM' & DQ & AN & NBR & ND & LR' & HP' & SO & AEF' & MI' & ST' & ERR' & AUX' & RP & WR' & RC & OS).
    assert (D1 : exists n1, d1 = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1) by (exists (d_alloc_n d1); exact DQ).
    destruct D1 as [n1 ->]. clear DQ.
    unfold ZHooksSFacts.zc_errno_fix.
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL.
    destruct (ZHooksS.has_deny L) eqn:HD.
    -  
      split; [exact E|]. split; [exact FRM'|].
      split; [exact (zcfix_shape_denSU d (nb ++ d_blocks d) n1)|].
      split; [right; exact (zcfix_errno_denSU (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1))|].
      split; [exact AN|]. split; [exact NBR|]. split; [exact ND|]. split; [exact LR'|]. split; [exact HP'|].
      split; [exact HB|]. split; [exact SO|]. split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|].
      split; [rewrite (zcfix_errno_denSU (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n1)); exact ERR'|].
      split; [exact AUX'|]. split; [exact RP|]. split; [exact WR'|]. split; [exact RC|]. exact OS.
    -  
      split; [exact E|]. split; [exact FRM'|].
      split; [exact (zcfix_shape_okSU d (nb ++ d_blocks d) n1)|].
      split; [left; reflexivity|].
      split; [exact AN|]. split; [exact NBR|]. split; [exact ND|]. split; [exact LR'|]. split; [exact HP'|].
      split; [exact HB|]. split; [exact SO|]. split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|].
      split; [rewrite ERRV in ERR'; exact ERR'|].
      split; [exact AUX'|]. split; [exact RP|]. split; [exact WR'|]. split; [exact RC|]. exact OS.
  Qed.
End ZdInitZcSUW.
