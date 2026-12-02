(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Rep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Memory := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Section Stream.
Context {rc : runConstT}.
Variables (F : actxA) (R : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
          (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z).
Lemma stream :
  MemInvAc LR HP AI F R d s m c ->
  (slot<16)%N -> nthN slot (d_h d) h_empty = {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0 = pv ->
  exists LA LBL err ha p a k,
    Memory.MemInvAo LR HP AI F R d s m c LA LBL err /\ LibRepFullA.librepFullAH ha m d (pws c) LA LBL /\
    Native.srep_defA m (Rep.bmapA (d_blocks d) LBL) ha pv z ds /\
    In (p,a,k) LA /\ pv = a+16 /\ 128<=k /\ Base.ablock_range a k /\ rng R a k /\
    rng R (AsanEmbed.shad a) (AsanEmbed.shlen (k+7)) /\ Base.ablock_shadow m a k.
Proof.
  intros inv small held ptr. destruct (proj1 (Memory.MemInvAc_iff LR HP AI F R d s m c) inv) as (la & lb & err & open0).
  pose proof open0 as (_ & _ & _ & _ & _ & heap & (ha & lib) & _).
  pose proof lib as (_ & (_ & slots) & _). pose proof (slots (N.to_nat slot) ltac:(lia)) as sr.
  rewrite <-!KitFacts.nthN_nth,held,ptr in sr.
  cbn [Rep.slot_repA Rep.kind_ofA h_p h_n h_kind] in sr.
  destruct sr as (_ & _ & ([[p a] k] & member & base & size) & native).
  assert (inla:In (p,a,k) la) by (apply Memory.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact member).
  assert (live:In (to_ablock (p,a,k)) (Memory.LBa F la lb)) by
    (apply Memory.In_LBa_l,in_or_app;right;apply in_or_app;left;exact inla).
  destruct (Heap.AI_block AI _ _ _ _ _ p a k heap live) as (_ & range & ar & shr & sh & _).
  change (pv=a+16) in base. change (128<=k) in size.
  exists la,lb,err,ha,p,a,k.
  exact (conj open0 (conj lib (conj native (conj inla (conj base (conj size (conj range (conj ar (conj shr sh))))))))).
Qed.

Lemma guards lvl stg oc :
  MemInvAc LR HP AI F R d s m c -> BlkDef.dblk d ->
  (slot<16)%N -> nthN slot (d_h d) h_empty = {|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  nthN slot (pws c) 0 = pv ->
  ZArmsD.dslp_params_d2 ds lvl stg=false /\ ZArmsD.dslp_params_c1 ds lvl stg=false /\
  ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds 0 oc Z_BLOCK=false.
Proof.
  intros inv blocks small held ptr.
  destruct (stream inv small held ptr) as (la & lb & err & ha & p & a & k & _ & _ & rep & _).
  pose proof (BlkDef.dblk_slot d slot z ds blocks ltac:(rewrite held;reflexivity)) as block.
  split;[exact (ZdRdiBlkDefU.blk_d2_false ds lvl stg block)|].
  split;[exact (ZdRdiBlkDefU.blk_c1_false ds lvl stg block)|].
  destruct rep as (other & _ & _ & _ & _ & _ & rdi).
  exact (ZdNoGuardU.rdi_deflate_bad_false _ ds z 0 oc Z_BLOCK rdi).
Qed.
End Stream.
