(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionaryCallPreA DeflateParamsBufferA PushMarginA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdLiftKit4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflKitA6a CalleeF6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A10_topDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module ZD:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.
Module Foot:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcDeflStmtA.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6a.
Module Call:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.
Module Frame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.
Section Scratch.
Context {rc:runConstT} (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z)) (er:word).
Let LB:=Heap.LBa F LA LBL.
Hypothesis opened:Heap.MemInvAo LR HP AI F R d s m c LA LBL er.
Lemma window p b n total len : In (p,b,n) (ac_lb F++LA++LBL) -> 0<=b+16 -> 0<total -> total+16<=n -> 0<=len<=total ->
 ZD.slice_okA R m (b+16) len /\ Native.rwin m (b+16) len /\ Call.win_shad_rng R (b+16) len /\ rng R (b+16) len.
Proof.
 intros live positive cap fits size. pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (DeflateDictionaryCallPreA.slc_blkDS AI F R (psa_m s) LA LBL m (p,b,n) heap live) as block.
 cbn [ab3_addr ab3_size fst snd] in block.
 destruct (block (b+16) total ltac:(lia) ltac:(lia) cap) as (_ & win & data & shadow).
 split;[intros a k lo hi pos;apply block;lia|].
 split;[eapply ZdLiftKit4A.rwin_of_winA;[exact win|exact cap|exact size]|].
 split;[eapply A10_topDA.wsr_sub10;[exact shadow|exact positive|exact size]|eapply ExecF.rng_sub;[exact data|lia|lia]].
Qed.
Lemma fake_apart p b n : In (p,b,n) (ac_lb F++LA++LBL) -> forall a,b<=a<b+n -> ~MemRel.in_franges (Frame.fake_out (ac_L F)) a.
Proof.
 intros live a range. pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (Heap.blkA_range AI _ _ _ F LA LBL m _ heap live) as (address & _ & limit).
 change (Base.ablk b (b+n)) in address. change (b+n<=ATOP) in limit.
 pose proof heap as concrete;rewrite AInstanceFSAU.AI_SA_E in concrete.
 pose proof (AInstanceFSAU.AHI_hb_fake _ _ _ _ m p b n concrete (Heap.In_LBa_l _ _ _ _ live)) as apart.
 pose proof (AInstanceFSAU.AHI_fake_geo _ _ _ _ _ concrete) as (_ & fake & top & _).
 unfold Frame.fake_out;cbn [MemRel.in_franges]. intros [over|[over|[]]];[lia|].
 unfold shadow_of,SHB in over;rewrite Z.shiftr_div_pow2 in over by lia;change (2^3) with 8 in over.
 pose proof (@ATOP_hi rc) as hi. unfold Base.ablk,Base.KLS,Base.AIMG_HI,HIGHMEM_LO,AFake_iface.FAKESZ,ATOP_MAX in *.
 clear -over range address fake limit top hi. Z.div_mod_to_equations;lia.
Qed.
End Scratch.
