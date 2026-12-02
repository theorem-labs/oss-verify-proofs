(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderRetainAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderScopeA HeaderHeapA DriverAstrInflateHeaderRetainAU HeaderFieldsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (s:PStateA) (m mx:mem) (p:aptrA) (hb:Z) (pre tail lb:list (aptrA*Z*Z)).
Let G:=arm_ctxA F FB.
Local Notation b := (p,hb-16,96).
Let LA:=pre++b::tail.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (heap:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G LA lb) m)
 (mu:munch [(hb,hb+80);(ac_s1 F+64,ac_s1 F+96)] m mx) (mono:wmono psegsAUS m mx).
Lemma heap_after : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G LA lb) mx.
Proof.
 pose proof ctx as (_ & floor & depth & height & ceil & _). unfold SAU_DS_FRAME,ARM_STACK_A in *.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame;[exact heap|exact mu|exact mono|]. constructor.
 - right;left;exists (to_ablock b);split.
   + apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold LA;apply in_or_app;right;now left.
   + cbn;lia.
 - constructor;[left;left;cbn;lia|constructor].
Qed.
Lemma except_head q : In q (ac_lb G++pre++tail++lb) ->
 ab3_addr q+ab3_size q<=hb-16 \/ hb+80<=ab3_addr q.
Proof.
 intros member. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.focus G R s m p hb pre tail lb heap) as hp.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ hp) as nd.
 set (others:=pre++tail++lb) in *. change (In q (ac_lb G++others)) in member.
 assert (other: In (to_ablock q) (map to_ablock (ac_lb G) ++ map to_ablock others)) by
   (rewrite <-map_app;apply in_map;exact member).
 unfold LBa in nd. rewrite map_app in nd. cbn [app map] in nd. rewrite <-app_assoc in nd.
 assert (ne:to_ablock b<>to_ablock q).
 { intros E. apply (List.NoDup_remove_2 (map to_ablock (ac_lb G)) (map to_ablock others++ac_fk G) (to_ablock b));[exact nd|].
   rewrite E,app_assoc;apply in_or_app;now left. }
 assert (i:In (to_ablock b) (LBa G [b] others)) by (apply In_LBa_l,in_or_app;right;now left).
 assert (j:In (to_ablock q) (LBa G [b] others)).
 { apply In_LBa_l. apply in_app_or in member as [x|x];apply in_or_app;[now left|right;now right]. }
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ hp i j ne) as D.
 destruct q as [[px x] sz];change (hb-16+96<=x \/ x+sz<=hb-16) in D. change (x+sz<=hb-16 \/ hb+80<=x);lia.
Qed.
Lemma raw q a : In q (ac_lb G++pre++tail++lb) -> ab3_addr q<=a<ab3_addr q+ab3_size q -> DriverAstrInflateHeaderRetainAU.raw m mx a.
Proof.
 intros member inside. pose proof (except_head _ member) as diff.
 assert (live:In q (ac_lb G++LA++lb)).
 { apply in_app_or in member as [i|i];apply in_or_app;[now left|right].
   apply in_app_or in i as [i|i];[apply in_or_app;left;unfold LA;apply in_or_app;now left|].
   apply in_app_or in i as [i|i];apply in_or_app;[left;unfold LA;apply in_or_app;right;now right|now right]. }
 pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap live) as (range & nn & bound).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ range) as (_ & nn' & _). pose proof ctx as (_ & floor & depth & _).
 pose proof (@ATOP_hi rc);unfold SAU_DS_FRAME,ARM_STACK_A in *.
 split;[apply mu;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia|apply mono].
Qed.
Lemma buffers : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderScopeA.cleared m pre -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderScopeA.cleared mx pre.
Proof.
 intros old x a sz inside. pose proof (old _ _ _ inside) as bytes.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact bytes|]. intros z range.
 assert (member:In (x,a,sz) (ac_lb G++pre++tail++lb)) by (apply in_or_app;right;apply in_or_app;now left).
 assert (within:a<=z<a+sz).
 {
 cbn [cells_size csize] in range. destruct (Z_lt_ge_dec sz 16);[replace (Z.to_nat(sz-16)) with 0%nat in range by lia;cbn in range;lia|lia]. }
 destruct (raw (x,a,sz) z member within) as [same next];split;[unfold mrd;now rewrite same|exact next].
Qed.
Lemma baseline (d:DS) ps :
 LR m d ps tail lb -> arena_blocks_ofA d tail -> LR mx d ps tail lb.
Proof.
 intros old mapped. assert (tail_sub:incl tail LA) by (intros x i;unfold LA;apply in_or_app;right;now right).
 eapply (DriverAstrInflateHeaderRetainAU.library G R s LA lb m mx heap d ps tail R _ _);[| |exact tail_sub|exact old|exact mapped|exact heap_after|exact (fun _ i=>i)].
 - intros q a member range. apply (raw q);[|exact range]. apply in_app_or in member as [i|i];apply in_or_app;[now left|right;apply in_or_app;now right].
 - intros a range. assert (live:In (to_ablock b) (LBa G LA lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold LA;apply in_or_app;right;now left).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live) as (img & _).
   change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=hb-16) in img. pose proof ctx as (_ & floor & depth & _). pose proof (@ATOP_lo rc).
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,A_DSLC_LO,A_DSLC_HI,ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *.
   split;[apply mu;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia|apply mono].
Qed.
End Store.
