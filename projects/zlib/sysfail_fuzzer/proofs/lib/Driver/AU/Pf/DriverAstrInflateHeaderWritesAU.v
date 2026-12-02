(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderRetainAU DriverAstrInflateHeaderScopeAU GzipPrintfPreservationAU HeaderWritesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU DriverAstrInflateHeaderRetainAU DriverAstrInflateHeaderFieldsAU DefHeaderEditRegionA.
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
 (mu:munch (DriverAstrInflateHeaderFieldsAU.writes F hb) m mx) (mono:wmono psegsAUS m mx).
Lemma broad : munch [(hb,hb+80);(ac_s1 F+72,ac_s1 F+80)] m mx.
Proof. eapply munch_weaken;[|exact mu]. intros x outside0;cbn [DriverAstrInflateHeaderFieldsAU.writes outside] in *;intuition lia. Qed.
Lemma edit : munch [(hb,hb+80);(ac_s1 F+64,ac_s1 F+96)] m mx.
Proof. eapply munch_weaken;[|exact broad]. intros x apart;cbn [outside] in *;intuition lia. Qed.
Lemma heap_after : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L G) R (psa_m s) (LBa G LA lb) mx.
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEditRegionA.heap_after F FB R s m mx p hb pre tail lb ctx top heap edit mono). Qed.
Lemma except_head q : In q (ac_lb G++pre++tail++lb) ->
 ab3_addr q+ab3_size q<=hb-16 \/ hb+80<=ab3_addr q.
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEditRegionA.except_head F FB R s m p hb pre tail lb heap q). Qed.
Lemma raw q a : In q (ac_lb G++pre++tail++lb) -> ab3_addr q<=a<ab3_addr q+ab3_size q -> DriverAstrInflateHeaderRetainAU.raw m mx a.
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEditRegionA.raw F FB R s m mx p hb pre tail lb ctx top heap edit mono q a). Qed.
Lemma buffers : DriverAstrInflateHeaderScopeAU.cleared m pre -> DriverAstrInflateHeaderScopeAU.cleared mx pre.
Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEditRegionA.buffers F FB R s m mx p hb pre tail lb ctx top heap edit mono). Qed.
Lemma baseline (d:DS) ps :
 LR m d ps tail lb -> arena_blocks_ofA d tail -> LR mx d ps tail lb.
Proof.
 intros [ordinary buffer] arena. split.
 - exact (HeaderWritesA.baseline F FB R s m mx p hb pre tail lb ctx top heap mu mono d ps ordinary arena).
 - assert (member:In (to_ablock b) (LBa G LA lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold LA;apply in_or_app;right;now left).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap member) as (base & _).
   change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=hb-16) in base. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in base.
   pose proof (GzipPrintfPreservationAU.stack_bound F ctx top).
   assert (image:GzipPrintfPreservationAU.end_address<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
   eapply GzipPrintfPreservationAU.outside_writes;[exact broad|exact mono| |exact buffer].
   cbn [disjoint_from fst snd]. fold GzipPrintfPreservationAU.end_address. repeat split;first [exact I|left;lia|right;lia].
Qed.
End Store.
