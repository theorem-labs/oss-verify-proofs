(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Cells Frame RunConst Walk Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzAheapFakeApartInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA GlobShzTopSAU KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module FK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.
Module Facts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.
Module G := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GlobShzTopSAU.
Module D := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Access.
Context {rc:runConstT}.
Definition slice R m (L:B.alayout) (blocks:list B.ablock) p n :=
 shz psegsAUS m p n /\ A.asan_win m p n /\ amem_rng p n /\ D.img_hi<=p /\
 I.in_heap_listA blocks p n /\ rng R p n /\ rng R (shadow_of p) (Z.of_nat (nshz p n)) /\ I.win_shA R p n /\
 (p+n<=B.al_fake L \/ B.al_fake L+FK.FAKESZ<=p).
Lemma access L R st blocks m b base k p n :
 H.AHEAP AI L R st blocks m -> In (B.mkABlock (B.ABHeap b) base k) blocks ->
 base<=p -> p+n<=base+k -> 0<n -> slice R m L blocks p n /\ base mod 16=0 /\ base+k<=ATOP.
Proof.
 intros heap member lo hi pos.
 destruct (Facts.blk_factsK AI L R st blocks m b base k p n heap member lo hi pos) as (shadow & area & data & rounding).
 pose proof (H.AI_block AI L R st blocks m b base k heap member) as (_ & (space & _ & top & align) & _ & srng & _).
 pose proof (B.ablk_lin _ _ space) as (ih & blo & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzAheapFakeApartInstSA.gza_aheap_fake_apart_AI_SA L R st blocks m b base k heap member) as apart.
 split;[|exact (conj align top)]. unfold slice.
 split;[exact shadow|]. split;[exact area|]. split;[pose proof (proj1 area) as large;unfold amem_rng in *;intuition lia|]. split;[unfold B.AIMG_HI in ih;lia|].
 split;[exists (B.mkABlock (B.ABHeap b) base k);split;[exact member|cbn;lia]|]. split;[exact data|]. split.
 - eapply rng_sub';[exact srng|].
   rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shad_shadow_of,!shadow_of_div.
   rewrite nshz_val by lia. unfold AsanEmbed.shlen;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
 - split;[|intuition lia]. unfold I.win_shA.
   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in rounding.
   rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.shad_shadow_of in rounding;exact rounding.
Qed.

Definition tables m :=
 shz0 psegsAUS m I.IB_LENFIX_A 2048 /\ shz0 psegsAUS m I.IB_DISTFIX_A 128 /\
 shz psegsAUS m I.IB_ORDER_A 38 /\ shz psegsAUS m D.d_inflate_table__lbase 62 /\
 shz psegsAUS m D.d_inflate_table__lext 62 /\ shz0 psegsAUS m D.d_inflate_table__dbase 64 /\
 shz0 psegsAUS m D.d_inflate_table__dext 64.
Lemma image m : glob_shzSAU m -> tables m.
Proof.
 intro h. apply K.gs_tabTopSAU in h. unfold tables,I.IB_LENFIX_A,I.IB_DISTFIX_A,I.IB_ORDER_A.
 repeat match goal with |- _ /\ _ => split end;first
 [ eapply G.glob_shz0A;[exact h|G.row_in|unfold G.relro_globA;lia|reflexivity]
 | match goal with |- shz _ m ?a ?n => exact (proj1 (G.glob_okA m a n h ltac:(G.row_in) ltac:(unfold G.relro_globA;lia))) end ].
Qed.
End Access.
