(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA A_zallocA ShadowKitA StreamAreaA AcquireHeadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamLawsAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferNativeCopyAU.
Definition fixed {rc:runConstT} := DriverAstrStreamLawsAU.fixed.
Definition source {rc:runConstT} (arena:list (aptrA*Z*Z)) src (bs:list Z) (m:mem) :=
  bytes_at psegsAUS m src (to_bytes bs) /\
  exists p base capacity, In (p,base,capacity) arena /\ src=base+16 /\ 16+zlength bs<=capacity.

Lemma selected {rc:runConstT} tab m d ps la lb i e bit pv bs k :
  fixed tab m d ps la lb -> dinv d -> (i<16)%N -> e=nthN i (d_h d) h_empty ->
  h_kind e=MutateModel.kind bit -> pv=nthN i ps 0 -> (exists o,h_p e=Some o /\ DslZlibS.zobj_bytes o=bs) ->
  0<=k<=zlength bs -> source la pv (firstn (Z.to_nat k) bs) m.
Proof.
  intros original valid small index tag -> (o & obj & val) size.
  pose proof (proj1 original : LibRepFullA.librepFullAH tab m d ps la lb) as ordinary.
  assert (member:In e (d_h d)). { rewrite index,KitFacts.nthN_nth. apply nth_In. pose proof (vw_h_len _ (di_wf _ valid));lia. }
  destruct (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full tab) _ _ _ _ _ e ordinary member) as (_ & _ & _ & _ & raw & compressed & _).
  assert (kind:o=ZO_raw bs \/ o=ZO_zbuf bs).
  { destruct bit;cbn [MutateModel.kind] in tag.
    - destruct (proj1 compressed tag) as (xs & some). rewrite obj in some. injection some as ->. cbn in val. now right;subst.
    - destruct (proj1 raw tag) as (xs & some). rewrite obj in some. injection some as ->. cbn in val. now left;subst. }
  destruct (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full tab) _ _ _ _ _ i o bs ordinary small ltac:(now rewrite <-index) kind)
    as (_ & data & p & base & cap & inside & at_base & fits).
  split.
  - rewrite <-(firstn_skipn (Z.to_nat k) bs) in data. unfold to_bytes in *. rewrite map_app in data. apply Mem.bytes_at_app in data;tauto.
  - exists p,base,cap. split;[now apply In_lib_arenaA|]. split;[exact at_base|]. unfold zlength in *. rewrite firstn_length;lia.
Qed.

Section Copy.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (tab:Z->option Z).
Variables (p:aptrA) (A sp src:Z) (LA LBL:list (aptrA*Z*Z)) (er:word) (bs:list Z) (junk:list BvBase.byte).
Variables (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
  (FR:bvmap 5 word) (fc:bv 32).
Local Notation n := (zlength bs).
Local Notation q := (A+16).
Local Notation head := ((p,A,16+n)::LA).
Theorem call : actx_siteA F -> fpA F R -> ac_lo F+4096<=sp<=ac_sp F-32 -> ac_sp F-ARM_STACK_A+4096<=sp -> 0<n ->
  MemInvAo (fixed tab) HP AI F R d s m c head LBL er -> source LA src bs m -> rw_cells psegsAUS m q [CB (length bs) junk] ->
  ExecF.evtF psegsAUS R (Native.result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc m (ac_lo F) sp q (length bs) (to_bytes bs))
  (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz q) (wz src) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom psegsAUS)).
Proof.
  intros site fp sp_ok band positive inv (data & p0 & base & cap & inside & -> & fits) old.
  pose proof site as (_ & low & depth & height & ceiling & _ & _ & atop & _). pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as limit.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & shadow & _).
  assert (member:In (to_ablock (p,A,16+n)) (LBa F head LBL)) by (apply In_LBa_l;apply in_or_app;right;now left).
  assert (in_tail:In (p0,base,cap) (LA++LBL)) by (apply in_or_app;now left).
  assert (old_block:In (p0,base,cap) (ac_lb F++head++LBL)) by (apply in_or_app;right;now right).
  pose proof (In_LBa_l _ _ _ _ old_block) as source_block.
  pose proof (BlkFactsKA.blk_factsK AI _ _ _ _ _ p0 base cap (base+16) n heap source_block ltac:(lia) ltac:(lia) ltac:(lia)) as (szs & aws & rs & ws).
  pose proof (BlkFactsKA.blk_factsK AI _ _ _ _ _ p A (16+n) q n heap member ltac:(lia) ltac:(lia) ltac:(lia)) as (szd & awd & rd & wd).
  pose proof (StreamAreaA.payload_geometry F R s m p A LA LBL n positive heap) as (_ & qp & _ & _ & img & below & _).
  pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap old_block) as (blk & _ & ceiling0).
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk base (base+cap)) in blk. change (base+cap<=ATOP) in ceiling0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ blk) as (_ & floor0 & _ & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as nd.
  pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ heap member source_block (AcquireHeadA.different _ _ _ _ _ nd in_tail)) as distance.
  change (A+(16+n)<=base \/ base+cap<=A) in distance.
  pose proof fp as (rstk & _ & rimg & _). unfold zlength in *.
  assert (sh:stk_shz0 psegsAUS m sp 4096).
  { unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A);[| | | | |exact shadow];unfold ARM_STACK_A in *;lia. }
  eapply Native.copy;first [exact data|exact szs|exact szd|exact aws|exact awd|exact rs|exact rd|exact ws|exact wd|exact rt|exact mi|exact sh|exact rimg|exact old|apply length_map|reflexivity|idtac].
  - eapply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold HIGHMEM_LO;lia.
  - lia.
  - eapply A_zallocA.stk_mapped;[exact stack|lia|lia|lia].
  - left;lia.
  - left;lia.
  - eapply ExecF.rng_sub';[exact rstk|lia].
Qed.
End Copy.
