(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Walk Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeFrameKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeFrameRulesAU CharNativeMemoryAU CharNativeClientsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Section Post.
  Context {rc:runConstT}.
  Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
  Local Notation heap:=(AMalloc_iface.AHEAP AI).
  Local Notation blocks:=GzCallAU.gz_blocksA.
  Local Notation zone L lo sp:=(CharNativeMemoryAU.completed (ABase.al_fake L) lo sp).
  Lemma clean L lo sp :
    CharNativeFrameRulesAU.gz_fk_okA L lo sp (zone L lo sp).
  Proof.
    unfold CharNativeFrameRulesAU.gz_fk_okA,CharNativeMemoryAU.completed.
    repeat (apply Forall_cons || apply Forall_nil);cbn [fst snd];tauto || intuition lia.
  Qed.
  Lemma keep_pre resv D ticks L R m mf st d LB LBL FK ra sp tp fc lo B :
    write_prekit44 AI resv D ticks L R m st d LB LBL FK ra sp tp fc lo B ->
    heap L R (psa_m st) (blocks LB LBL FK) mf ->
    mem_inv psegsAUS mf -> wmono psegsAUS m mf ->
    munch (zone L lo (bv_unsigned sp)) m mf ->
    write_prekit44 AI resv D ticks L R mf st d LB LBL FK ra sp tp fc lo B.
  Proof.
    intros PRE HP MI WM MU.
    pose proof PRE as [(HP0 & _ & _ & _ & _ & SYS & _ & _ & LO & _) _].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (_ & ST & _).
    pose proof (@RunDraw.atop_range rc) as ATR. change (ATOP+4096<=lo) in LO.
    assert (STF:stk psegsAUS mf lo (bv_unsigned sp)) by (eapply A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]).
    eapply CharNativeFrameRulesAU.fk_pre_keepA with (W:=zone L lo (bv_unsigned sp));
      first [exact PRE|exact HP|exact MI|exact STF|exact MU|exact WM|apply clean|
        exact GzCallInstSAU.gzc_sys_pre_lawA|exact GzCallInstSAU.gzc_errno_cell_lawA|
        exact GzCallInstSAU.gzc_sys_nextA|exact GzCallInstSAU.gzc_errno_nextA|
        exact (CharNativeFrameKeepAU.gzv_rauxv_fkwrA AI)|exact (CharNativeFrameKeepAU.gzv_sched_fkwrA AI)|
        exact (CharNativeFrameKeepAU.gzv_sys_fkwrA AI)|exact (CharNativeFrameKeepAU.gzv_errno_fkwrA AI)|
        exact (CharNativeFrameKeepAU.gzv_rt_fkwrA AI)|exact (CharNativeFrameKeepAU.gzv_glob_fkwrA AI)|
        exact (CharNativeFrameKeepAU.gzv_stksh_fkwrA AI)|exact (CharNativeFrameKeepAU.gzv_locale_fkwrA AI)].
  Qed.
  Lemma clients L R st bs m mf lo sp top X :
    heap L R st bs m -> ATOP+4096<=lo -> lo+4096<=top -> top<=sp-96 -> sp<2^47 -> top mod 8=0 ->
    wmono psegsAUS m mf -> munch (zone L lo sp) m mf -> CharNativeClientsAU.keeps_fake bs m mf ->
    GzCallInstSAU.gzc_apresA AI bs sp X m mf.
  Proof.
    intros HP LOW ROOM TOP SP T8 WM MU PREV.
    pose proof (CharNativeMemoryAU.allocated_bytes L R st bs m mf lo sp top HP LOW ROOM TOP SP T8
      (CharNativeMemoryAU.entered_within _ lo sp top 1 m mf MU)) as HB.
    eapply (GzCallInstSAU.gzc_apres_fkA AI L R st bs lo sp X m mf (zone L lo sp));
      try solve [eassumption|lia|apply clean].
    intros a range [(b & I & cover)|(ax & (cls & b & n & I & cover) & ->)].
    - destruct b as [[id|cls] b n];cbn in cover.
      + exact (proj1 (proj2 (HB id b n I) a cover)).
      + exact (proj1 (PREV cls b n a I cover)).
    - exact (proj2 (PREV cls b n ax I cover)).
  Qed.
  Lemma post resv D ticks L R m mf st d LB LBL FK ra sp tp fc lo B X top :
    write_prekit44 AI resv D ticks L R m st d LB LBL FK ra sp tp fc lo B ->
    lo+4096<=top -> top<=bv_unsigned sp-96 -> bv_unsigned sp<2^47 -> top mod 8=0 ->
    heap L R (psa_m st) (blocks LB LBL FK) mf -> mem_inv psegsAUS mf ->
    wmono psegsAUS m mf -> munch (zone L lo (bv_unsigned sp)) m mf ->
    CharNativeClientsAU.keeps_fake (blocks LB LBL FK) m mf ->
    write_postkit44 AI D sp tp L R LB LBL FK X lo m st d mf LBL fc B R.
  Proof.
    intros PRE ROOM TOP SP T8 HP MI WM MU PREV.
    pose proof (keep_pre resv D ticks L R m mf st d LB LBL FK ra sp tp fc lo B PRE HP MI WM MU) as PREF.
    destruct PRE as [(P1 & _ & _ & _ & _ & _ & _ & _ & P9 & _) _].
    destruct PREF as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ Q6) as (SYS & STF & CL).
    unfold write_postkit44,GzCallAU.gz_call_postA,GzCallAU.gz_xpostA,GzCallAU.gz_dpostA.
    split;[|exact (conj X4 (conj Q3 X11))].
    split;[apply AFpZone.fpk_refl|]. split;[exact MI|]. split;[exact STF|]. split;[exact Q4|].
    split;[exact Q1|]. split;[exact Q2|]. split;[eapply (clients L R (psa_m st) (blocks LB LBL FK) m mf lo (bv_unsigned sp) top _);eassumption|].
    split;[exact SYS|]. split;[exact (GzCallInstSAU.gzc_errno_cell_lawA _ _ _ _ _ Q7)|].
    split;[exact Q8|]. split;[exact (fun k I=>or_introl I)|]. split;[exact Q11|]. exact (conj Q12 (conj Q13 Q14)).
  Qed.
End Post.
