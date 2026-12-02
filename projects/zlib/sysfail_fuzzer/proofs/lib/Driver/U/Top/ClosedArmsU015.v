(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsCFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepDef2_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepInf_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepDef2SU_proof inflateReset_sitePSU_proof inflateReset2_sitePSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2UClosedE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_15 ClosedArmsU003 ClosedArmsU016 AsmGzCloseU.

Section Arms.
Context {rc : runConstT}.
Lemma inf_hn_set_U : @AsmArmsU_15.P_15_LR_INF_HN_SET rc.
Proof.

    intros m d ps LA LBL slot z st n n' [HA LX] SLT NTH NR. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite nthN_nth in NTHn.
    assert (PS16 : length ps = 16%nat) by (eapply lux_ps16; exact LX).
    set (e' := {| h_kind := DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := n' |}).
    assert (HPe : h_p e' = h_p (nth (N.to_nat slot) (d_h d) h_empty)) by (rewrite NTHn; reflexivity).
    pose proof (lu_same SDEF SINF TREP ltac:(repkit) ltac:(repkit) ltac:(repkit) ltac:(repkit) TFP ltac:(repkit)
                  m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT') as LS.
    unfold inf_slot_set. rewrite set_nthN_set_nth.
    rewrite <- (LibRepDef2SU_proof.set_nth_nth_sameD2 ps (N.to_nat slot) 0) by lia.
    apply LS.
    -   rewrite HPe. apply Permutation_refl.
    -   intros a _. reflexivity.
    -  
      pose proof (lux_slot_rep LX (N.to_nat slot) SLT') as SR.
      rewrite NTHn in SR. unfold slot_rep in SR |- *. subst e'. cbn [h_kind h_p h_n] in SR |- *. exact SR.
    -  
      intros _ a FS TF. pose proof (lux_strm_tfp LX) as AP.
      apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; right; exists z, st; reflexivity| exact FS| exact TF].    
    -  
      intros _. apply (lux_words_same SDEF SINF TREP TFP m d ps LA LBL HA (N.to_nat slot) LX SLT');
        [rewrite NTHn; discriminate| intros [f Ef]; rewrite NTHn in Ef; discriminate].
    -  
      pose proof (lux_slot_ok SDEF SINF TREP TFP m d ps LA LBL HA (N.to_nat slot) LX SLT') as OK.
      rewrite NTHn in OK. unfold zt_slot_ok in OK |- *. subst e'. cbn [h_p h_n] in OK |- *. exact OK.
    -   apply bytes_tfp_new_lib. subst e'. reflexivity.
    -   apply slot_blk_nondef. subst e'. cbn [h_p]. intros z0 ds0 E. discriminate E.

Qed.

Lemma ireset_U : @AsmArmsU_15.P_15_inflateReset_sitePSU rc.
Proof.
  eapply inflateReset_sitePSU_proof.inflateReset_sitePSU_proof with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := ZtTfpSU.hfp);
    first [exact ClosedArmsU016.islot_U | low_rep rc | exact ZiReset2UClosedE.zi_resetHU_e].
Qed.
Lemma ireset2_U : @AsmArmsU_15.P_15_inflateReset2_sitePSU rc.
Proof.
  eapply inflateReset2_sitePSU_proof.inflateReset2_sitePSU_proof with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := ZtTfpSU.hfp);
    first [exact ClosedArmsU016.islot_U | low_rep rc | exact ZiReset2UClosedE.zi_reset2U_e].
Qed.
Definition closed_arm_15_U := @AsmArmsU_15.arm_15_U rc inf_hn_set_U AsmGzCloseU.kill_U ClosedArmsU003.want_inf_U ireset_U ireset2_U.
End Arms.
