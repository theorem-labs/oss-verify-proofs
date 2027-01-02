(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderEditMemoryAU DriverAstrDefHeaderEditRegionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderEditRegionAU DriverAstrDefHeaderEditMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.
Definition allocated (pre:list block):list(aptrA*Z) := map (fun '((p,_),n)=>(p,n)) pre.
Lemma extend {rc:runConstT} before m ps tail lb (old:LR m before ps tail lb) pre (d:DS) :
 d_arena d=allocated pre++d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 LR m d ps (pre++tail) lb.
Proof.
 revert d;induction pre as [|[[p a] n] rest ih];intros d arena handles table blocks.
 - eapply (DriverAstrRepAU.vm);[exact old|exact handles|exact table|exact blocks|exact arena].
 - set (prior:=sd_arena before (allocated rest++d_arena before)).
   assert (lib:LR m prior ps (rest++tail) lb) by (eapply ih;reflexivity).
   eapply (DriverAstrStreamLawsAU.arena m d ps (rest++tail) lb prior p a n);
      [exact arena|exact handles|exact table|exact blocks|exact lib].
Qed.
Section Edit.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(s:PStateA)(m mx:mem)(p:aptrA)(hb:Z)(pre tail lb:list block).
Let G:=arm_ctxA F FB. Let new:=pre++[(p,hb-16,96)]. Let la:=pre++(p,hb-16,96)::tail.
Lemma keep (before d:DS) c er :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> actx_siteA G ->
 MemInvAo LR HP AI G R d s m c la lb er ->
 LR m before (pws c) tail lb -> arena_blocks_ofA before tail ->
 d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before -> d_arena d=allocated new++d_arena before ->
 munch [(hb,hb+80);(ac_s1 F+64,ac_s1 F+96)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 LR mx before (pws c) tail lb /\ MemInvAo LR HP AI G R d s mx c la lb er.
Proof.
 intros ctx top site opened original mapped handles table blocks arena writes mono valid.
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (DriverAstrDefHeaderEditRegionAU.baseline F FB R s m mx p hb pre tail lb ctx top heap writes mono before _ original mapped) as retained.
 split;[exact retained|]. pose proof (proj1 original) as (HA & _ & _ & _ & _ & _ & l4 & _).
 pose proof (DriverAstrDefHeaderEditMemoryAU.reopen F FB R s m mx p hb pre tail lb ctx top site writes mono valid d c er opened l4)
   as (vat & rel & wf & chain & sc & heapx & _ & rest).
 pose proof (extend before mx (pws c) tail lb retained new d arena handles table blocks) as fresh.
 unfold new in fresh;rewrite <-app_assoc in fresh. exact (conj vat (conj rel (conj wf (conj chain (conj sc (conj heapx (conj fresh rest))))))).
Qed.
End Edit.
