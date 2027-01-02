(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiBackStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwhookA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPtop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Lemma inlist_of_placeZ : forall (LB3 : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 P n \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  exists b, In b (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b.
Proof.
  intros LB3 FK P n [(b & Hb & B1 & B2) | (c & A & k & Hin & B1 & B2)].
  - exists (to_ablock b). split; [apply in_or_app; left; apply in_map; exact Hb|].
    unfold to_ablock, ab3_addr, ab3_size in *. cbn [ABase.ab_addr ABase.ab_size]. lia.
  - exists (ABase.mkABlock (ABase.ABFake c) A k). split; [apply in_or_app; right; exact Hin|].
    cbn [ABase.ab_addr ABase.ab_size]. lia.
Qed.

Lemma in_block_of_placeZ : forall (LB3 : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 P n \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  forall a, P <= a < P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) a.
Proof.
  intros LB3 FK P n H a Ha. destruct (inlist_of_placeZ LB3 FK P n H) as (b & Hb & B1 & B2).
  exists b. split; [exact Hb | lia].
Qed.

Lemma inblk_of_placeZ : forall (LB LBL : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) F P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) P n \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.inblkA (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) P n.
Proof.
  intros LB LBL FK F P n H. destruct (inlist_of_placeZ (LB ++ LBL) FK P n H) as (b & Hb & B1 & B2).
  exists b. split; [right; exact Hb | lia].
Qed.



Lemma sh_keep_fkZ : forall (L0 FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep L0 m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a).
Proof.
  intros L0 FK m m' P n HFK KP (c & A & k & Hin & B1 & B2) HP Hn HE a Ha.
  rewrite A_infwHPtop.nshz_eqI in Ha by lia. rewrite ShadowSym.shadow_of_div in Ha. change (2 ^ 3) with 8 in Ha.
  apply KP; [Z.to_euclidean_division_equations; lia|]. right.
  destruct (Z_le_gt_dec (8 * (a - 2147450880)) P) as [Hle|Hgt].
  - exists P. split.
    + exists c, A, k. split; [exact (HFK _ Hin)| lia].
    + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
  - exists (8 * (a - 2147450880)). split.
    + exists c, A, k. split; [exact (HFK _ Hin)|]. Z.to_euclidean_division_equations; lia.
    + rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
Qed.

Lemma shz0_keep_fkZ : forall (L0 FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep L0 m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P n.
Proof.
  intros L0 FK m m' P n HFK KP HF HP Hn HE H. unfold shz0, u8ro in *.
  apply (A_uwhookA.bytes_at_eqonU m m' _ _ H). rewrite repeat_length. intros a Ha.
  exact (sh_keep_fkZ L0 FK m m' P n HFK KP HF HP Hn HE a Ha).
Qed.

Lemma shz_keep_fkZ : forall (L0 FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep L0 m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P n.
Proof.
  intros L0 FK m m' P n HFK KP HF HP Hn HE (r & LR & H). exists r. split; [exact LR|]. unfold u8ro in *.
  apply (A_uwhookA.bytes_at_eqonU m m' _ _ H). intros a Ha.
  apply (sh_keep_fkZ L0 FK m m' P n HFK KP HF HP Hn HE a).
  unfold shz_bytes in Ha. rewrite length_app, repeat_length in Ha. cbn [length] in Ha.
  assert (N1 : (1 <= nshz P n)%nat).
  { pose proof (A_infwHPtop.nshz_eqI P n HP Hn) as E. Z.to_euclidean_division_equations; lia. }
  lia.
Qed.

Section FkKit.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma frame_apart_placeZ : forall L RNG st (LB3 : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (M : mem) F P n,
    AHEAPa L RNG st (FKBo0 F :: map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LB3 ++ FK) M ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LB3 P n \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n -> 0 <= n ->
    P + n <= F \/ F + 64 <= P.
  Proof using.
    intros L RNG st LB3 FK M F P n HM H Hn.
    destruct (inlist_of_placeZ LB3 FK P n H) as (b & Hb & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI L RNG st _ M HM) as ND.
    apply NoDup_cons_iff in ND. destruct ND as (NIN & _).
    assert (NE : FKBo0 F <> b) by (intros E; apply NIN; rewrite E; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ M
                  (FKBo0 F) b HM (or_introl eq_refl) (or_intror Hb) NE) as D.
    cbn [ABase.ab_addr ABase.ab_size] in D. change (AFake_iface.fk_fsize 0) with 64 in D. lia.
  Qed.

   
  Lemma place_atopZ : forall L RNG st (LBk : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m : mem) P n,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock LBk ++ FK) m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA LBk P n \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK P n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP.
  Proof using.
    intros L RNG st LBk FK m P n HH H. destruct (inlist_of_placeZ LBk FK P n H) as (b & Hb & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m b HH Hb)
      as (_ & _ & B). lia.
  Qed.
End FkKit.
