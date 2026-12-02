(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderEditRegionA HeaderFieldsA HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireCloseA LibRepAP LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (s:PStateA) (m mx:mem) (p:aptrA) (hb:Z) (pre tail lb:list(aptrA*Z*Z)).
Let G:=arm_ctxA F FB.
Local Notation b:=(p,hb-16,96).
Let LA:=pre++b::tail.
Definition bare (_:mem) (_:DS) (_:list Z) (_ _:list(aptrA*Z*Z)) := True.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=ac_s1 F+SAU_DS_FRAME)(site:actx_siteA G)
 (mu:munch [(hb,hb+80);(ac_s1 F+64,ac_s1 F+96)] m mx)(mono:wmono psegsAUS m mx)(valid:mem_inv psegsAUS mx).
Lemma reopen (d:DS) c er : MemInvAo LR HP AI G R d s m c LA lb er -> (4<=length tail)%nat ->
 MemInvAo bare HP AI G R d s mx c LA lb er.
Proof.
 intros inv l4. pose proof inv as (vat & rel & wf & ch & sc & heap & _ & ef & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _ & rt & _).
 pose proof (DefHeaderEditRegionA.heap_after F FB R s m mx p hb pre tail lb ctx top heap mu mono) as hx.
 pose proof ctx as (_ & floor & depth & height & ceil & _). unfold SAU_DS_FRAME,ARM_STACK_A in *.
 assert (img:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=hb-16).
 { assert (live:In (to_ablock b) (LBa G LA lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold LA;apply in_or_app;right;now left).
   exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap live)). }
 assert (ef':aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mx d).
 { destruct ef as (q1 & q2 & q3 & rest & lh & q4);split;[|split;[|split;[|exists rest;split;[exact lh|]]]].
   all: eapply rw_cells_transport;first [exact q1|exact q2|exact q3|exact q4|exact mu|exact mono|
     (unfold PAEF_BLOCK,PAEF_EXT,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;cbn [disjoint_from cells_size csize];repeat split;first [left;lia|right;lia|exact I])]. }
 assert (stk':Frame.stk psegsAUS mx (ac_lo G) (ac_s1 F+96)).
 { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact (proj1 (Frame.stk_split psegsAUS m (ac_lo F) (ac_s1 F+96) (ac_sp F) stack ltac:(lia)))|change (AddrAUS.img_hi<=ac_lo F);pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia|exact mono]. }
 set (X:=fun a=>hb<=a<hb+80).
 eapply (AcquireCloseA.close LR bare G R R d d s s m mx c LA lb [] er (ac_s1 F+96) X site inv).
 - change (ac_lo F<=ac_s1 F+96);lia.
 - change (ac_s1 F+96<=ac_sp F);lia.
 - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl.
 - intros a bounds client outside0. pose proof (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ heap client) as above.
   unfold X in *. split;[apply mu;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia|apply mono].
 - intros x inside. left;exists b;split;[|change (hb-16+16<=x<hb-16+96);unfold X in *;lia].
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub. unfold LA. replace (pre++b::tail) with ((pre++[b])++tail) by (rewrite <-app_assoc;reflexivity).
   apply HeaderRangesA.in_pre_pay_arenaA;[apply in_or_app;right;now left|exact l4].
 - exact hx.
 - reflexivity.
 - exact ef'.
 - exact valid.
 - exact (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ mx heap hx rt).
 - exact stk'.
 - exact rel.
 - exact wf.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.
Qed.
End Store.
