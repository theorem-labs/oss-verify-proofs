(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcFkKitA.v (replay 0) by           's relabel_a1 + repath_a1, then two hand lines (                 ):       one settings line, #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         );      one settings line, #[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false), the value its imports read (      zf1). Names and statements are kept otherwise. *)
(*                    (zc item 6, piece Z1, the fake-frame forms): small facts about an object of inflate_zcA (the
   z_stream, the output) whose place is `in_blocksA (LB ++ LBL) P n \/ ZiBackStmtA.in_fake_listA FK P n`, a block of
   the caller's list or a live fake frame of FK (uncompress2's class-2 frame), for the zc entry / exit / composition
   proofs:
   - its bytes are in a block of the list (in_block, inblkA, the APB form), and below ATOP;
   - the hbuf frame F that __asan_stack_malloc_0 gives lies apart from it (AI_blocks_nodup + AI_blocks_disjoint);
   - for a fake frame, its shadow is kept across a write that keeps the live fake frames' shadow (FrameA.fk_keep), as
     the heap case reads it from AI_block.
   NEW; DEV. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt ZiBackStmtA A_infwX5 A_infwX6 A_uwhookA A_infwHPtop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                the value its imports read (      zf1), stated text-locally *)
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).
Local Notation aptrA := AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** the object's bytes lie in a block of the list *)
Lemma inlist_of_placeZ : forall (LB3 : list ablk3) (FK : list ABase.ablock) P n,
  A_infwStmt.in_blocksA LB3 P n \/ ZiBackStmtA.in_fake_listA FK P n ->
  exists b, In b (map to_ablock LB3 ++ FK) /\ ABase.ab_addr b <= P /\ P + n <= ABase.ab_addr b + ABase.ab_size b.
Proof.
  intros LB3 FK P n [(b & Hb & B1 & B2) | (c & A & k & Hin & B1 & B2)].
  - exists (to_ablock b). split; [apply in_or_app; left; apply in_map; exact Hb|].
    unfold to_ablock, ab3_addr, ab3_size in *. cbn [ABase.ab_addr ABase.ab_size]. lia.
  - exists (ABase.mkABlock (ABase.ABFake c) A k). split; [apply in_or_app; right; exact Hin|].
    cbn [ABase.ab_addr ABase.ab_size]. lia.
Qed.

Lemma in_block_of_placeZ : forall (LB3 : list ablk3) (FK : list ABase.ablock) P n,
  A_infwStmt.in_blocksA LB3 P n \/ ZiBackStmtA.in_fake_listA FK P n ->
  forall a, P <= a < P + n -> ABase.in_block (map to_ablock LB3 ++ FK) a.
Proof.
  intros LB3 FK P n H a Ha. destruct (inlist_of_placeZ LB3 FK P n H) as (b & Hb & B1 & B2).
  exists b. split; [exact Hb | lia].
Qed.

Lemma inblk_of_placeZ : forall (LB LBL : list ablk3) (FK : list ABase.ablock) F P n,
  A_infwStmt.in_blocksA (LB ++ LBL) P n \/ ZiBackStmtA.in_fake_listA FK P n ->
  A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) P n.
Proof.
  intros LB LBL FK F P n H. destruct (inlist_of_placeZ (LB ++ LBL) FK P n H) as (b & Hb & B1 & B2).
  exists b. split; [right; exact Hb | lia].
Qed.

(** a shadow byte of a range inside a fake block of FK is the shadow of a byte of that range, so a write that keeps
    the live fake frames' shadow keeps it (unit-d's ZcHpEntA.fkin_sh_of_listZ, at a list) *)
Lemma sh_keep_fkZ : forall (L0 FK : list ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> FrameA.fk_keep L0 m m' -> ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  forall a, shadow_of P <= a < shadow_of P + Z.of_nat (nshz P n) -> m' (Mem.wa a) = m (Mem.wa a).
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

Lemma shz0_keep_fkZ : forall (L0 FK : list ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> FrameA.fk_keep L0 m m' -> ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> shz0 psegs m P n -> shz0 psegs m' P n.
Proof.
  intros L0 FK m m' P n HFK KP HF HP Hn HE H. unfold shz0, u8ro in *.
  apply (A_uwhookA.bytes_at_eqonU m m' _ _ H). rewrite repeat_length. intros a Ha.
  exact (sh_keep_fkZ L0 FK m m' P n HFK KP HF HP Hn HE a Ha).
Qed.

Lemma shz_keep_fkZ : forall (L0 FK : list ABase.ablock) (m m' : mem) P n,
  (forall b, In b FK -> In b L0) -> FrameA.fk_keep L0 m m' -> ZiBackStmtA.in_fake_listA FK P n ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> shz psegs m P n -> shz psegs m' P n.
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
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the hbuf frame F apart from the object (the heap case is A_iwentP's frame_apartP) *)
  Lemma frame_apart_placeZ : forall L RNG st (LB3 : list ablk3) (FK : list ABase.ablock) (M : mem) F P n,
    AHEAPa L RNG st (FKBo0 F :: map to_ablock LB3 ++ FK) M ->
    A_infwStmt.in_blocksA LB3 P n \/ ZiBackStmtA.in_fake_listA FK P n -> 0 <= n ->
    P + n <= F \/ F + 64 <= P.
  Proof.
    intros L RNG st LB3 FK M F P n HM H Hn.
    destruct (inlist_of_placeZ LB3 FK P n H) as (b & Hb & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI L RNG st _ M HM) as ND.
    apply NoDup_cons_iff in ND. destruct ND as (NIN & _).
    assert (NE : FKBo0 F <> b) by (intros E; apply NIN; rewrite E; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG st _ M
                  (FKBo0 F) b HM (or_introl eq_refl) (or_intror Hb) NE) as D.
    cbn [ABase.ab_addr ABase.ab_size] in D. change (AFake_iface.fk_fsize 0) with 64 in D. lia.
  Qed.

  (** the object below ATOP (the heap case is A_infwJRp's in_blocks_atop) *)
  Lemma place_atopZ : forall L RNG st (LBk : list ablk3) (FK : list ABase.ablock) (m : mem) P n,
    AHEAPa L RNG st (map to_ablock LBk ++ FK) m ->
    A_infwStmt.in_blocksA LBk P n \/ ZiBackStmtA.in_fake_listA FK P n -> P + n <= ATOP.
  Proof.
    intros L RNG st LBk FK m P n HH H. destruct (inlist_of_placeZ LBk FK P n H) as (b & Hb & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m b HH Hb)
      as (_ & _ & B). lia.
  Qed.
End FkKit.
