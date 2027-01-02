(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SerializerRangesA SerializerOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Module D:=SerializerRangesA.
Record geometry (F:actxA)(loc sp:Z) : Prop := {
 output_aligned:G.slot F mod 8=0;
 slot_end:G.slot F+20<=2^47;
 slot_shadow:0<=shadow_of(G.slot F) /\ shadow_of(G.slot F)+3<=sp-16;
 record_above:AddrAS.img_hi<=loc;
 record_end:loc+192<=ac_sp F-160;
 shadow_limit:AddrAS.img_hi<=shadow_of loc /\ shadow_of loc+24<=sp-16;
 shadow_apart:shadow_of loc+24<=loc \/ loc+192<=shadow_of loc;
 shadow_separated:shadow_of loc+24<=shadow_of(G.slot F);
 base_apart:loc+192<=ac_lo F \/ sp<=loc;
 stack_limits:AddrAS.img_hi<=ac_lo F /\ ac_lo F+8192<=sp /\ sp<=ac_sp F-160;
 slot_bounds:ac_sp F<=G.slot F /\ 0<=G.slot F;
 dictionary:AddrAS.d_ser_win+32768<=AddrAS.img_hi
}.
Lemma locate {rc:runConstT} F K SPE LB live fk loc sp : spctx_okSA F K SPE ->
 G.placement F LB fk loc sp live -> geometry F loc sp.
Proof.
 intros CTX PL. pose proof (proj1 CTX) as (AL & LO & ROOM & AB & HI & _).
 pose proof (ASpKitFSA.spctx_speSA F K SPE CTX) as (_ & _ & SEHI).
 pose proof (ASpKitFSA.spctx_s1SA F K SPE CTX) as (SE & _).
 pose proof (@ATOP_lo rc) as TL;pose proof (@ATOP_hi rc) as TH.
 destruct PL as [(-> & -> & -> & ->)|(-> & POS & M64 & BL & _ & _ & -> & ->)].
 all: constructor;repeat split;unfold G.slot,SA_TR_SER,ARM_STACK_A,ABase.ablk,ABase.AIMG_HI,ABase.KLS in *;
 rewrite ?ShzArithA.shadow_of_div in *;unfold SHB in *;Z.div_mod_to_equations;lia.
Qed.
Ltac numeric H := let Q:=fresh "layout" in pose proof H as Q;destruct Q as [? ? [? ?] ? ? [? ?] ? ? ? [? [? ?]] [? ?] ?];try unfold G.slot,SA_TR_SER in *;lia.
