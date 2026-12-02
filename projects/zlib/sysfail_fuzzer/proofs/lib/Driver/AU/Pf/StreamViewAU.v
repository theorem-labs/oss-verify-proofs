(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamSourceAU StreamMessageAU SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_serKeptA A_minvA A_hsiteS A_zallocA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslBytes DslState DState DslZlib DslZlibS.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Section View.
Context {rc:runConstT}.
Variable AI:AMalloc_iface.AMallocIface.
Definition obj_block (LB:list ABase.ablock) pv :=
 exists id a n, In (ABase.mkABlock (ABase.ABHeap id) a n) LB /\ a<=pv /\ pv+112<=a+n.
Lemma arena F LA LBL pv : LibRepA.in_lib_arenaA LA pv 112 -> obj_block (A_minvA.LBa F LA LBL) pv.
Proof.
 intros ([[id a] n] & H & E & SIZE). change (pv=a+16) in E. change (128<=n) in SIZE.
 exists id,a,n. split;[|lia]. apply (A_minvA.In_LBa_l F LA LBL (id,a,n)).
 apply in_or_app;right;apply in_or_app;left. unfold A_hsiteS.pay_arenaA in H.
 rewrite <-(firstn_skipn (length LA-4) LA). apply in_or_app;left;exact H.
Qed.
Lemma from_deflate F m d ps LA LBL i z ds hn : LibRepFullA.librepFullA m d ps LA LBL ->
 (i<16)%N -> nthN i (d_h d) h_empty = {|h_kind:=K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
 let pv:=nthN i ps 0 in exists mp HA, obj_block (A_minvA.LBa F LA LBL) pv /\
 ZdRepA.srep_defA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ds /\
 StreamMessageAU.message (ZIface.zs_msg z) mp /\ StreamSourceAU.fields m pv z mp /\ 0<pv /\ pv mod 8=0.
Proof.
 intros (HA & _ & (_ & slots) & _) HI NTH. pose proof (slots (N.to_nat i) ltac:(lia)) as X.
 rewrite <- !nthN_nth,NTH in X. destruct X as (_ & _ & B & REP).
 destruct (StreamSourceAU.from_deflate _ _ _ _ _ _ REP) as (mp & MSG & V & POS & AL & _).
 exists mp,HA. split;[apply arena,B|]. exact (conj REP (conj MSG (conj V (conj POS AL)))).
Qed.
Lemma from_inflate F m d ps LA LBL i z ist hn : LibRepFullA.librepFullA m d ps LA LBL ->
 (i<16)%N -> nthN i (d_h d) h_empty = {|h_kind:=K_INF;h_p:=Some (ZO_inf z ist);h_n:=hn|} ->
 let pv:=nthN i ps 0 in exists mp HA, obj_block (A_minvA.LBa F LA LBL) pv /\
 ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist /\
 StreamMessageAU.message (ZIface.zs_msg z) mp /\ StreamSourceAU.fields m pv z mp /\ 0<pv /\ pv mod 8=0.
Proof.
 intros (HA & _ & (_ & slots) & _) HI NTH. pose proof (slots (N.to_nat i) ltac:(lia)) as X.
 rewrite <- !nthN_nth,NTH in X. destruct X as (_ & _ & B & REP).
 destruct (StreamSourceAU.from_inflate _ _ _ _ _ _ REP) as (mp & MSG & V & POS & AL & _).
 exists mp,HA. split;[apply arena,B|]. exact (conj REP (conj MSG (conj V (conj POS AL)))).
Qed.
Lemma access L R st LB m pv : AMalloc_iface.AHEAP AI L R st LB m -> obj_block LB pv -> pv mod 8=0 ->
 pv+112<=2^47 /\ rng R pv 112 /\ rng R (shadow_of pv) 14 /\ shz0 psegsAUS m pv 112.
Proof.
 intros HA (id & a & n & HB & LO & HI) AL.
 pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA HB) as (_ & (AB & AN & AT & A8) & RG & _ & SH & _).
 pose proof (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ _ _ _ pv 112 HA HB LO HI ltac:(lia)) as WS.
 pose proof (@ATOP_hi rc) as TL. unfold ABase.ablk,ABase.AIMG_HI,ABase.KLS in AB.
 assert (A0:0<=a) by lia. assert (MAX:a+n<=2^47) by lia. split;[lia|]. split;[eapply rng_sub;[exact RG|lia|lia]|]. split.
 - unfold CalleeF6a.win_shad_rng in WS. eapply rng_sub;[exact WS| |];unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,SHB;
     rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
 - destruct (ShzHeapA.shz_of_ablock_any psegsAUS m a n pv 112 SH A0 ltac:(lia) ltac:(Z.div_mod_to_equations;lia) LO HI ltac:(lia))
     as (r & [E|BAD] & B);[subst r|unfold shz_last_ok in BAD;Z.div_mod_to_equations;lia].
   rewrite shz_bytes_zero in B by lia. exact B.
Qed.
Lemma current L R st LB f m m' writes pv z mp :
 AMalloc_iface.AHEAP AI L R st (fb f::LB) m' -> obj_block LB pv -> pv mod 8=0 ->
 StreamSourceAU.fields m pv z mp -> A_serKeptA.ser_keepA LB writes m m' ->
 shz0 psegsAUS m' pv 112 /\ StreamSourceAU.fields m' pv z mp.
Proof.
 intros HA (id & a & n & HB & LO & HI) AL SRC K. split.
 - assert (B : obj_block (fb f::LB) pv) by (exists id,a,n;split;[right;exact HB|lia]).
   exact (proj2(proj2(proj2(access _ _ _ _ _ pv HA B AL)))).
 - eapply StreamSourceAU.keep_fields;[exact SRC|exact K|]. intros x X.
   eapply (A_serKeptA.ser_kept_blk _ _ (ABase.mkABlock (ABase.ABHeap id) a n));[exact HB|cbn;lia].
Qed.
End View.
