(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerRegionA SA_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_serKeptA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module G:=SerializerRegionA.
Section Payload.
Context {rc:runConstT}.
Lemma model F R d st m c LA LBL errv i k n o stream :
 MemInvAo LR HP AI F R d st m c LA LBL errv -> dinv d -> (i<16)%N ->
 nthN i (d_h d) h_empty={|h_kind:=k;h_p:=Some o;h_n:=n|} -> SA_ser_callS.ser_bytes_streamfSA d o n=Some stream ->
 let p:=nthN i (pws c) 0 in
 map bv_unsigned (to_bytes stream)=stream /\ Z.of_nat(length stream)=n /\ Z.of_nat(length(to_bytes stream))=n /\
 bytes_at psegsAS m p (to_bytes stream) /\ exists q a t, In (ABase.mkABlock (ABase.ABHeap q) a t) (LBa F LA LBL) /\ p=a+16 /\ 16+n<=t.
Proof.
 intros (_ & _ & WF & _ & _ & _ & LR0 & _) DI HI SL SF p. unfold SA_ser_callS.ser_bytes_streamfSA in SF.
 assert (OB:o=ZO_raw stream \/ o=ZO_zbuf stream) by (destruct o;cbn in SF;try discriminate;injection SF as <-;tauto).
 assert (HO:h_p(nthN i (d_h d) h_empty)=Some o) by (rewrite SL;reflexivity).
 destruct (LibRepA.ll_bytesA _ _ LibRepFullA.lib_lawsA_full _ _ _ _ _ i o stream LR0 HI HO OB) as (HN & BY & q & a & t & IN & EA & SZ).
 rewrite SL in HN;cbn [h_n] in HN. assert (BS:Forall (fun b=>0<=b<256) stream).
 { pose proof (di_bytes _ DI) as H. rewrite Forall_forall in H. apply (H (nthN i (d_h d) h_empty)).
   - rewrite KitFacts.nthN_nth;apply nth_In;rewrite (vw_h_len _ WF);lia.
   - rewrite HO. destruct OB as [->| ->];[left|right];reflexivity. }
 split.
 - clear -BS. unfold to_bytes;rewrite map_map. induction BS as [|x xs X _ IH];cbn;[reflexivity|]. f_equal;[exact(Stdio_pure.unsigned_lit8 _ X)|].
   clear -IH. assumption.
 - split;[symmetry;exact HN|]. split;[unfold to_bytes;rewrite length_map;exact(eq_sym HN)|]. split;[exact BY|].
   exists q,a,t. split;[|split;[exact EA|lia]]. unfold LBa;apply in_or_app;left. change (ABase.mkABlock (ABase.ABHeap q) a t) with (to_ablock (q,a,t)).
   apply in_map;apply in_or_app;right;apply in_or_app;left. unfold lib_arenaA in IN.
   rewrite <-(firstn_skipn (length LA-3) LA);apply in_or_app;left;exact IN.
Qed.
Lemma at_dispatch F R st LB live fk loc sp W m0 m p n bs q a t :
 G.placement F LB fk loc sp live -> AMalloc_iface.AHEAP AI (ac_L F) R st live m ->
 A_serKeptA.ser_keepA LB W m0 m -> In (ABase.mkABlock (ABase.ABHeap q) a t) LB ->
 p=a+16 -> 16+n<=t -> Z.of_nat(length bs)=n -> bytes_at psegsAS m0 p bs ->
 0<p /\ p+n<=ATOP /\ bytes_at psegsAS m p bs /\ (0<n -> shz psegsAS m p n) /\ rng R p n /\ rng R (shadow_of p) (Z.of_nat(nshz p n)).
Proof.
 intros PL HA KP B EQ SZ LEN BY.
 assert (IN:In (ABase.mkABlock (ABase.ABHeap q) a t) live) by (destruct PL as [(_ & _ & _ & ->)|(_ & _ & _ & _ & _ & _ & _ & ->)];[exact B|right;exact B]).
 destruct (AMalloc_iface.AI_block AI _ _ _ _ _ q a t HA IN) as (_ & (AB & _ & TOP & AL) & RB & RS & _).
 assert (A0:0<=a) by (unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in AB;lia).
 split;[lia|]. split;[lia|]. split.
 - eapply A_serKeptA.ser_keep_bytesA;[exact BY|exact KP|]. intros j J. eapply A_serKeptA.ser_kept_blk;[exact B|]. cbn;lia.
 - split;[intro N;eapply A_serKeptA.ser_heap_shzA;[exact HA|exact IN|lia|lia|lia]|]. split;[eapply rng_sub;[exact RB|lia|lia]|].
   unfold nshz. rewrite Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
   rewrite ShzArithA.shadow_of_div. unfold AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF in RS.
   eapply rng_sub;[exact RS| |];unfold SHB;rewrite ?Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
Qed.
End Payload.
