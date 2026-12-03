(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookGUE.

Section BridgesEProof.
  Context {rc : runConstT}.

  Lemma zalloc_hook_denied_gE_zc : HookGUE.zalloc_hook_denied_gE_zc_stmt.
  Proof.
    intros D. unfold HookGUE.zalloc_hook_denied_gE. intros until errv. intros PRE HI HS HN HB.
    exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS ltac:(cbn in HN; lia) HB).
  Qed.

  Lemma zalloc_hook_granted_gE_zc : HookGUE.zalloc_hook_granted_gE_zc_stmt.
  Proof.
    intros G. unfold HookGUE.zalloc_hook_granted_gE. intros until errv. intros PRE HI HS HN HB BRK.
    eapply implM_mono; [exact (G dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 FR fc lo ab items size errv PRE BRK HI HS ltac:(cbn in HN; lia) HB)|].
    intros [q|] st' ms' K; [|exact I].
    eapply Exec.evt_mono; [exact K|].
    intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                 & A & EMS & BRK' & F0 & HP & SO & BODY & REST).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', A.
    cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC ZRepU.HK_ZC ZRepU.hk_hdr ZiStmtHkU.hi_req ZiStmtHkU.hi_X].
    rewrite !Z.add_0_r.
    split; [exact EMS|]. split; [exact BRK'|]. split; [exact F0|]. split; [exact HP|]. split; [exact SO|].
    split; [intros N0; exfalso; apply N0; reflexivity|]. split; [exact BODY| exact REST].
  Qed.

  Lemma zfree_hook_gE_zc : HookGUE.zfree_hook_gE_zc_stmt.
  Proof.
    intros ZF. unfold HookGUE.zfree_hook_gE. intros until n. intros.
    cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_ZC ZRepU.HK_ZC ZRepU.hk_hdr ZRepU.hk_zf]. rewrite Z.add_0_r.
    unfold ZcHookU.zc_zfree_raw in ZF. eapply ZF; eassumption.
  Qed.

  Lemma zalloc_hook_denied_gE_fa : HookGUE.zalloc_hook_denied_gE_fa_stmt.
  Proof.
    intros D. unfold HookGUE.zalloc_hook_denied_gE. intros until errv. intros PRE HI HS HN HB.
    exact (D dd st LB m ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab items size errv PRE HI HS HN HB).
  Qed.

  Lemma zfree_hook_gE_fa : HookGUE.zfree_hook_gE_fa_stmt.
  Proof.
    intros ZF. unfold HookGUE.zfree_hook_gE. intros until n. intros.
    cbn [ZiStmtHkU.hi_kind ZiStmtHkU.HI_FA ZRepU.HK_FA ZRepU.hk_hdr ZRepU.hk_zf].
    unfold HookRawU.zfree_hook_raw in ZF. eapply ZF; eassumption.
  Qed.
End BridgesEProof.
