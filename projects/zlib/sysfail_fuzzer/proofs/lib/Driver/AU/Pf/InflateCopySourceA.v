(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA SAU_A23_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=InflateCopyBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireHeadA LibRepA LibRepAP A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflateCopyTables.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_icL2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Section Source.
Context {rc:runConstT}.
Variables (F:actxA)(R:footprint)(before d:DS)(s:PStateA)(m:mem)(c:vmc)(p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(HA:Z->option Z)
 (idx:N)(hn:Z)(z:zstrm)(st:inflate_state)(pv:Z).
#[local] Abbreviation lm:=(LibRepA.bmapA (d_blocks d) LBL).
#[local] Abbreviation head:=((p,A,128)::LA).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation obj:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.hput_eA DslZlib.K_INF (ZO_inf z st) hn).
Theorem get : AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F head LBL) m ->
 LibRepFullA.librepFullAH HA m before (pws c) LA LBL -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 C.src23 d c idx hn z st pv (wz hn) ->
 LibRepA.zt_slot_okA (d_t d) obj /\ A_icL2A.srep_infTA m lm HA pv z st /\
 (forall x,q<=x<q+112 -> ~LibRepA.fp_strmA pv x /\ ~LibRepA.fp_blksA lm (LibRepA.inf_blksA st) x).
Proof.
 intros heap lib handles target blocks (pr & _ & small & hr & slot & ptr).
 pose proof lib as (_ & (_ & slots) & _ & _ & _ & _ & hlen & _ & _ & zin & _).
 rewrite handles in slot. pose proof (slots (N.to_nat idx) ltac:(lia)) as old.
 rewrite <-!nthN_nth,slot,ptr in old. destruct old as (_ & _ & (b & member & addr & size) & srep).
 assert (listed:In obj (d_h before)) by (change (In {|h_kind:=DslZlib.K_INF;h_p:=Some(ZO_inf z st);h_n:=hn|} (d_h before));
   rewrite <-slot,nthN_nth;apply nth_In;lia).
 pose proof (InflateCopyTables.filed before obj z st zin listed eq_refl) as tabs.
 pose proof zin as (_ & _ & _ & _ & _ & fit & _ & (_ & view) & cars & _).
 split.
 - rewrite target. split;[|exact (cars obj z st listed eq_refl)]. destruct (Z.eq_dec (is_head st) 0) as [none|nonzero];[now left|right].
   split;[destruct (view obj z st listed eq_refl);tauto|exact (fit obj z st listed eq_refl nonzero)].
 - split;[rewrite blocks;exact (conj srep tabs)|].
   assert (newest:In (to_ablock (p,A,128)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
   assert (apart:forall b',In b' (LA++LBL)->A+128<=ab3_addr b' \/ ab3_addr b'+ab3_size b'<=A).
   { intros b' oldb. assert (inside:In (to_ablock b') (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now right).
     pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as unique.
     pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap newest inside (AcquireHeadA.different F (p,A,128) LA LBL b' unique oldb)) as disjoint.
     destruct b' as [[??]?];exact disjoint. }
   pose proof (apart b (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ (LibRepAP.pay_arenaA_sub _ _ member))))) as sb.
   intros x ix. split;[unfold LibRepA.fp_strmA;lia|].
   intros (id & blk & inside & look & hit). pose proof (apart blk (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ look))));lia.
Qed.
End Source.
