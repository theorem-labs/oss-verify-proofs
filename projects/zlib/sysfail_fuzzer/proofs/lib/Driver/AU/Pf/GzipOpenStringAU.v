(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU ArmStmtSAU GzOpenSAU GzBufAsanKeepInstAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Keep := GzBufAsanKeepInstAU.
Section String.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma listed D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B bk :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  In bk (GzCallAU.gz_blocksA lb lbl fk) ->
  DrvAgree.magree psegsAUS (fun x=>ABase.ab_addr bk<=x<ABase.ab_addr bk+ABase.ab_size bk) m m1.
Proof.
  intros [(heap & _) (thread & _)] [(_ & _ & _ & _ & _ & _ & pres & _) _] member.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap member) as (low & pos & high).
  intros x range hit. eapply (C.gzc_apres_clientA AI _ _ _ m m1 x pres); [exact range| |].
  - right;right;left. exists bk. exact (conj member hit).
  - intros [impossible|system]; [contradiction|]. rewrite thread in system. pose proof (C.gzc_xsys_imgA x system);lia.
Qed.

Lemma bytes D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B a bs bk :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  In bk (GzCallAU.gz_blocksA lb lbl fk) -> ABase.ab_addr bk<=a ->
  a+Z.of_nat (length bs)<=ABase.ab_addr bk+ABase.ab_size bk ->
  bytes_at psegsAUS m a bs -> bytes_at psegsAUS m1 a bs.
Proof.
  intros entry cp live start limit before. eapply (DrvAgree.bytes_at_magree psegsAUS (fun x=>ABase.ab_addr bk<=x<ABase.ab_addr bk+ABase.ab_size bk)); [exact (listed D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B bk entry cp live)|exact before|].
  intros x range;cbv beta;lia.
Qed.

Lemma cells D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B a cs bk :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  In bk (GzCallAU.gz_blocksA lb lbl fk) -> ABase.ab_addr bk<=a ->
  a+Z.of_nat (cells_size cs)<=ABase.ab_addr bk+ABase.ab_size bk ->
  rw_cells psegsAUS m a cs -> rw_cells psegsAUS m1 a cs.
Proof.
  intros entry cp live start limit before. eapply (DrvAgree.rw_cells_magree psegsAUS (fun x=>ABase.ab_addr bk<=x<ABase.ab_addr bk+ABase.ab_size bk)); [exact (listed D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B bk entry cp live)|exact before|].
  intros x range;cbv beta;lia.
Qed.

Lemma fake D T L R R1 m m1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc1 lo B c base size a n :
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc1 B R1 ->
  In (ABase.mkABlock (ABase.ABFake c) base size) fk -> (base+size) mod 8=0 ->
  base<=a -> a+n<=base+size -> 0<n ->
  GzOpenSAU.str_shA R m a n n -> GzOpenSAU.str_shA R1 m1 a n n.
Proof.
  intros [(heap & _) (thread & _)] [(fp & _ & _ & _ & _ & _ & pres & _) _]
    inside aligned start finish count (clean & legal & data & shade).
  assert (live : In (ABase.mkABlock (ABase.ABFake c) base size) (GzCallAU.gz_blocksA lb lbl fk))
    by (apply in_or_app;right;exact inside).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (low & _ & high).
  cbn [ABase.ab_addr ABase.ab_size] in low,high.
  destruct (H.AI_zone AI _ _ _ _ _ heap) as (_ & zones).
  destruct (zones c base size live) as (zone_start & zone_end & _).
  pose proof (@ATOP_hi rc) as top. pose proof (proj1 data) as positive.
  assert (shadow_range : forall x, a<=x<a+n -> 0<=shadow_of x<2^64).
  { intros x range. unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia. }
  assert (same : forall x, a<=x<a+n -> m1 (wa (shadow_of x))=m (wa (shadow_of x))).
  { intros x range. refine (proj1 (C.gzc_apres_clientA AI _ _ _ m m1 (shadow_of x) pres (shadow_range x range) _ _)).
    - right;right;right. exists x. split; [right;right;exists c,base,size;split;[exact live|lia]|apply C.gzc_shadow_of_shad].
    - intros [impossible|system]; [contradiction|]. rewrite thread in system.
      pose proof (C.gzc_xsys_imgA _ system) as statics.
      assert (ABase.AIMG_HI<=SHB) by (apply Z.leb_le;reflexivity).
      unfold shadow_of in statics;rewrite Z.shiftr_div_pow2 in statics by lia;change (2^3) with 8 in statics;Z.div_mod_to_equations;lia. }
  split.
  - destruct clean as (last & valid & content). exists last. split;[exact valid|].
    eapply Keep.gzk_u8ro_same; [exact content|]. intros i k.
    assert (ix : (i<nshz a n)%nat).
    { unfold shz_bytes in k. rewrite length_app,repeat_length in k. cbn in k.
      pose proof (nshz_pos a n positive count);lia. }
    destruct (Keep.gzk_shadow_byte a n i positive count ix) as (x & range & eq). now rewrite <-eq;apply same.
  - split;[exact legal|]. split.
    + eapply AFpZone.rng_fpk; [exact fp|exact data|apply Keep.gzk_zapart_amem;[exact legal|lia]].
    + eapply AFpZone.rng_fpk; [exact fp|exact shade|]. apply AFpZone.zapart_fake.
      all: rewrite <- !C.gzc_shadow_of_shad;unfold shadow_of,nshz;rewrite !Z.shiftr_div_pow2 by lia;
        change (2^3) with 8;Z.div_mod_to_equations;lia.
Qed.

Lemma apart D T L R R1 m m1 st st1 d d1 lb lbl fk ra sp tp fc fc1 lo B c base size fresh a n :
  0<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 (fresh::lbl) fc1 B R1 ->
  In (ABase.mkABlock (ABase.ABFake c) base size) fk -> base<=a -> a+n<=base+size ->
  a+n<=lo /\ (a+n<=LibBlkMapA.ab3_addr fresh \/ LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=a).
Proof.
  intros depth [(heap0 & _ & _ & _ & _ & sys & _ & _ & floor & _) _] [(_ & _ & _ & _ & heap1 & _) _] member start finish.
  assert (live : In (ABase.mkABlock (ABase.ABFake c) base size) (GzCallAU.gz_blocksA lb (fresh::lbl) fk))
    by (apply in_or_app;right;exact member).
  assert (new : In (GzCallAU.to_ablockS fresh) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 live) as (_ & _ & high).
  pose proof (H.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap1 live new ltac:(discriminate)) as sep.
  cbn [ABase.ab_addr ABase.ab_size] in high.
  change (base+size<=LibBlkMapA.ab3_addr fresh \/ LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=base) in sep.
  unfold GzCallAU.GZA_PAGE in floor;lia.
Qed.
End String.
