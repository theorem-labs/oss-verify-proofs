(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit2A ZdStmtA ZdEndA2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA.
Local Open Scope Z_scope.

Lemma window {rc : runConstT} (AI : AMalloc_iface.AMallocIface) L RNG st blocks m
    (k : AsanCtrl.aptr * Z * Z) pv :
  AMalloc_iface.AHEAP AI L RNG st blocks m -> In (ArmStmtSAU.to_ablock k) blocks ->
  LibBlkMapA.ab3_addr k <= pv -> pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
  0 < pv -> pv mod 8 = 0 ->
  AddrAUS.img_hi <= pv /\ pv + 112 <= ATOP /\ amem_rng pv 112 /\
  shz0 psegsAUS m pv 112 /\ ExecF.rng RNG pv 112 /\ ExecF.rng RNG (shadow_of pv) (Z.of_nat (nshz pv 112)) /\
  ZdStmtA.slice_okA RNG m pv 112.
Proof.
  intros heap listed low high pos aligned.
  assert (whole : ZdStmtA.slice_okA RNG m (snd (fst k)) (snd k)).
  { intros addr n low' high' pos'.
    exact (BlkFactsKA.blk_factsK AI L RNG st blocks m (fst (fst k)) (snd (fst k)) (snd k)
             addr n heap listed low' high' pos'). }
  pose proof (ZdLiftKit2A.slice_subA _ _ _ _ pv 112 whole low high) as slice.
  destruct (slice pv 112 (Z.le_refl _) (Z.le_refl _) ltac:(lia)) as ((r & last & bytes) & _ & data & _).
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AI L RNG st blocks m _ heap listed) as img.
  destruct (GzCallInstSAU.gzc_aheap_fp_lawA AI L RNG st blocks m k heap listed) as (_ & shadow).
  destruct (ZdEndA2S.ablk3_factsA AI L RNG st blocks m k heap listed) as (band & size & top & align & _).
  destruct k as [[p a] n]. change (a <= pv) in low; change (pv + 112 <= a + n) in high.
  change (AddrAUS.img_hi <= a) in img; change (a + n <= ATOP) in top.
  change (ABase.ablk a (a+n)) in band. change (a mod 16 = 0) in align.
  split; [lia|]. split; [lia|]. split.
  - pose proof (@ATOP_range rc) as ceiling. unfold amem_rng. unfold ABase.ablk in band. destruct band as [[start finish]|[start finish]].
    + left. assert (ABase.KLS <= SHB) by (apply Z.leb_le; reflexivity). lia.
    + right. split; [etransitivity; [|exact (Z.le_trans _ _ _ start low)]; apply Z.leb_le; reflexivity|unfold ATOP_MAX in ceiling; lia].
  - unfold shz_last_ok in last. assert (r = 0) by (destruct last; [assumption|Z.div_mod_to_equations; lia]). subst r.
    unfold shz0; rewrite shz_bytes_zero in bytes by lia.
    split; [exact bytes|]. split; [exact data|]. split; [|exact slice].
    change (ExecF.rng RNG (shadow_of a) (Z.of_nat (nshz a n))) in shadow.
    eapply ExecF.rng_sub; [exact shadow| |]; unfold shadow_of, nshz;
      rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
Qed.
