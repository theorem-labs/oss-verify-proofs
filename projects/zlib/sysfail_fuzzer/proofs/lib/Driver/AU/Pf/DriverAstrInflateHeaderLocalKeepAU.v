(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderRetainAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderRetainAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation block := (aptrA*Z*Z)%type.
Definition area F (stack_use:Z) := [(V_A F,V_A F+SAU_V_SIZE);(ac_s1 F-stack_use,ac_s1 F+120)].
Definition windows F := [(V_A F,V_A F+SAU_V_SIZE);(ac_s1 F-48,ac_s1 F+120)].
Section AnyOperand.
 Variable stack_use:Z.
 Hypothesis reserved:stack_use<=32768.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:footprint) (s:PStateA) (LA LBL:list block) (m mx:mem).
 #[local] Abbreviation G:=(arm_ctxA F FB).
 Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (site:actx_siteA G)
  (heap:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa G LA LBL) m)
  (mu:munch (area F stack_use) m mx) (mono:wmono psegsAUS m mx).
 Lemma apart_at b a n : In b (ac_lb G++LA++LBL) -> ab3_addr b<=a -> a+n<=ab3_addr b+ab3_size b -> disjoint_from (area F stack_use) a n.
 Proof.
   intros member low high. pose proof (V_apart_blk AI G 0 R s LA LBL m heap site b member) as disj.
   pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap member) as (_ & _ & limit).
   change (ab3_addr b+ab3_size b<=V_A F \/ V_A F+SAU_V_SIZE<=ab3_addr b) in disj.
   pose proof ctx as (_ & floor & depth & _). unfold SAU_DS_FRAME,ARM_STACK_A in *. cbn [area disjoint_from].
   split;[lia|split;[left;lia|exact I]].
 Qed.
 Lemma zeros_at pre : incl pre LA -> DriverAstrInflateHeaderScopeAU.cleared m pre -> DriverAstrInflateHeaderScopeAU.cleared mx pre.
 Proof.
   intros inside original p a n member. destruct (Z_lt_ge_dec n 16) as [lt|ge].
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact (original _ _ _ member)|]. intros x range;cbn [cells_size csize] in range. replace (Z.to_nat(n-16)) with 0%nat in range by lia;cbn in range;lia. }
   eapply rw_cells_transport;[exact (original _ _ _ member)|exact mu|exact mono|].
   assert (live:In (p,a,n) (ac_lb G++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;now apply inside).
   pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap live) as (_ & nn & _).
   cbn [cells_size csize]. eapply (apart_at (p,a,n));[exact live|change (a<=a+16);lia|change (a+16+Z.of_nat (Z.to_nat (n-16)+0) <= a+n);lia].
 Qed.
 Lemma baseline_at (d:DS) ps tail :
  incl tail LA -> LR m d ps tail LBL -> arena_blocks_ofA d tail ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa G LA LBL) mx -> LR mx d ps tail LBL.
 Proof.
  intros subset original mapped heapx. eapply (DriverAstrInflateHeaderRetainAU.library G R s LA LBL m mx heap d ps tail R _ _);[| |exact subset|exact original|exact mapped|exact heapx|exact (fun _ i=>i)].
  - intros b a member pos. assert (live:In b (ac_lb G++LA++LBL)).
    { apply in_app_or in member as [i|i];apply in_or_app;[now left|right]. apply in_app_or in i as [i|i];apply in_or_app;[left;now apply subset|now right]. }
    assert (ar:0<=a<2^64). { destruct (blkA_range AI _ _ _ _ _ _ _ _ heap live) as (blk & _ & below). pose proof (@ATOP_hi rc).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in blk;lia. }
    split;[apply mu;rewrite wa_unsigned by lia;eapply disjoint_outside;[eapply (apart_at b a 1);[exact live|lia|lia]|lia]|apply mono].
  - intros a pos. pose proof ctx as (_ & floor & depth & _). pose proof site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bounds & img & _).
    change (AddrAUS.img_hi<=V_A F) in img. pose proof (@ATOP_lo rc). unfold A_DSLC_LO,A_DSLC_HI,ARM_STACK_A,ATOP_MIN,SAU_DS_FRAME in *.
    split;[apply mu;rewrite wa_unsigned by lia;cbn [area outside];intuition lia|apply mono].
 Qed.
End AnyOperand.
Section Keep.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (R:footprint) (s:PStateA) (LA LBL:list block) (m mx:mem).
 #[local] Abbreviation G:=(arm_ctxA F FB).
 Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME) (site:actx_siteA G)
  (heap:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa G LA LBL) m)
  (mu:munch (windows F) m mx) (mono:wmono psegsAUS m mx).
 Lemma apart b a n : In b (ac_lb G++LA++LBL) -> ab3_addr b<=a -> a+n<=ab3_addr b+ab3_size b -> disjoint_from (windows F) a n.
 Proof. exact (apart_at 48 ltac:(lia) F FB R s LA LBL m ctx top site heap b a n). Qed.
 Lemma zeros pre : incl pre LA -> DriverAstrInflateHeaderScopeAU.cleared m pre -> DriverAstrInflateHeaderScopeAU.cleared mx pre.
 Proof. exact (zeros_at 48 ltac:(lia) F FB R s LA LBL m mx ctx top site heap mu mono pre). Qed.
 Lemma baseline (d:DS) ps tail :
  incl tail LA -> LR m d ps tail LBL -> arena_blocks_ofA d tail ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa G LA LBL) mx -> LR mx d ps tail LBL.
 Proof. exact (baseline_at 48 ltac:(lia) F FB R s LA LBL m mx ctx top site heap mu mono d ps tail). Qed.
End Keep.
