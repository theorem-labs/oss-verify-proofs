(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzOpenSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma gzf6_xwin_fpA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z),
  GzStateBlkA.gz_apartA L g p -> GzStateBlkA.blk_isA L (gz_self g) p 248 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzOpenSAU.gz_error_xA L p g a -> GzStateBlkA.gzfpA L p g a.
Proof.
  intros L p g a Hap Hs [H | [H | (b & Hb & (b0 & k & Hin & Lk & Hka))]].
  - left. lia.
  - left. lia.
  - right. destruct Hin as [-> | []].
    assert (HO : In b0 (GzStateBlkA.gz_ownedA g)).
    { unfold gz_msg_freed in Hb. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Hb as <-.
      exact (GzStateP.in_owned_msg g bm sm EM). }
    exists b0, k.
    split; [unfold GzStateBlkA.gz_ownedA in HO; destruct (gz_blks g) as [|h t]; [cbn in HO; contradiction | right; exact HO] |].
    split; [exact (GzLeafStateAU.owned_not_selfA L g p b0 Hap Hs HO) |]. split; [exact Lk | exact Hka].
Qed.

 
Lemma gzf6_bmap_lookupA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (k : ablk3),
  LibBlkMapA.bmapA bl LBL b = Some k -> LibBlkMapA.lbl_relA bl LBL ->
  ZHooksD.blk_lookup b bl = Some (fst (fst k), LibBlkMapA.ab3_size k).
Proof.
  induction bl as [|[b' [pt n]] bl IH]; intros [|blk LBL] b k H R; cbn in H, R |- *; try discriminate H; try contradiction.
  destruct (b' =? b)%N.
  - injection H as <-. destruct R as (E1 & E2 & _). subst pt n. reflexivity.
  - exact (IH LBL b k H (proj2 (proj2 R))).
Qed.

Section FwPf6U.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
   
  Hypothesis A_IDEQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.

   
  Lemma gzf6_bmap_keepA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL LBL2 : list ablk3)
      (FK : list ablock) (m2 : mem) (bl bl2 : list (N * (aptrA * Z))) (b : N) (k : ablk3),
    AHEAPS L RNG s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA LB LBL2 FK) m2 ->
    LibBlkMapA.lbl_relA bl LBL -> LibBlkMapA.lbl_relA bl2 LBL2 ->
    LibBlkMapA.bmapA bl LBL b = Some k ->
    ZHooksD.blk_lookup b bl2 = ZHooksD.blk_lookup b bl ->
    In k LBL2 ->
    (exists k', LibBlkMapA.bmapA bl2 LBL2 b = Some k') ->
    LibBlkMapA.bmapA bl2 LBL2 b = Some k.
  Proof.
    intros L RNG s LB LBL LBL2 FK m2 bl bl2 b k HA R1 R2 Hk LK IN (k' & Hk').
    pose proof (gzf6_bmap_lookupA bl LBL b k Hk R1) as E1.
    pose proof (gzf6_bmap_lookupA bl2 LBL2 b k' Hk' R2) as E2.
    rewrite LK, E1 in E2. injection E2 as Ep _.
    assert (IN' : In k' LBL2) by exact (LibBlkMapA.bmapA_In bl2 LBL2 b k' Hk').
    assert (Ek : k = k').
    { apply (A_IDEQ L RNG s _ m2 k k' HA); [| | exact Ep].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map.
        apply in_or_app. right. exact IN.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map.
        apply in_or_app. right. exact IN'. }
    rewrite Hk'. rewrite Ek. reflexivity.
  Qed.
End FwPf6U.
