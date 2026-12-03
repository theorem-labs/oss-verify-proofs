(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition lbkeep (LB : list ABase.ablock) (x : Z) : Prop :=
  ABase.in_block LB x \/ exists a', ABase.in_fake LB a' /\ x = shadow_of a'.
Definition lb_ablk (LB : list ABase.ablock) : Prop :=
  forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b).

Local Ltac wfacts :=
  pose proof (@ATOP_range rc) as HAT; unfold ATOP_MIN, ATOP_MAX in HAT;
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, shadow_of, SHB in *;
  rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *.

Lemma in_fake_block : forall LB a, ABase.in_fake LB a -> ABase.in_block LB a.
Proof using. intros LB a (c & A & n & Hin & H). exists (ABase.mkABlock (ABase.ABFake c) A n). split; [exact Hin|]. cbn. exact H. Qed.

 
Lemma not_lbkeep_hi : forall LB x, lb_ablk LB -> ATOP <= x -> ~ lbkeep LB x.
Proof using.
  intros LB x LK Hx [(b & Hb & H1)|(a' & Ha & ->)].
  - specialize (LK b Hb). wfacts. lia.
  - apply in_fake_block in Ha. destruct Ha as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_shadow_hi : forall LB a, lb_ablk LB -> ATOP + 8 <= a < 2 ^ 47 -> ~ lbkeep LB (shadow_of a).
Proof using.
  intros LB a LK Ha [(b & Hb & H1)|(a' & Ha' & E)].
  - specialize (LK b Hb). wfacts. Z.to_euclidean_division_equations. lia.
  - apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_stk_sh : forall LB x b0, lb_ablk LB -> ATOP + 8 <= b0 -> b0 mod 8 = 0 ->
  b0 / 8 + 2147450880 <= x < 2 ^ 44 + 2147450880 -> ~ lbkeep LB x.
Proof using.
  intros LB x b0 LK H1 H8 Hx.
  replace x with (shadow_of (8 * (x - 2147450880))).
  - apply not_lbkeep_shadow_hi; [exact LK | Z.to_euclidean_division_equations; lia].
  - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.to_euclidean_division_equations; lia.
Qed.

 
Lemma not_lbkeep_win : forall LB lo hi x, lb_ablk LB -> ABase.ablk lo hi -> lo <= x < hi -> ~ ABase.in_block LB x ->
  ~ lbkeep LB x.
Proof using.
  intros LB lo hi x LK HW Hx NB [K|(a' & Ha' & ->)]; [exact (NB K)|].
  apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
  Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma not_lbkeep_win_shadow : forall LB F n x, lb_ablk LB -> ABase.ablk F (F + n) -> F mod 8 = 0 -> 0 <= n ->
  (forall a, F <= a < F + n -> ~ ABase.in_block LB a) ->
  shadow_of F <= x < shadow_of F + n / 8 -> ~ lbkeep LB x.
Proof using.
  intros LB F n x LK HW F8 Hn NB Hx [(b & Hb & H1)|(a' & Ha' & ->)].
  - specialize (LK b Hb). wfacts. Z.to_euclidean_division_equations. lia.
  - apply (NB a'); [| apply in_fake_block; exact Ha'].
    apply in_fake_block in Ha'. destruct Ha' as (b & Hb & H1). specialize (LK b Hb). wfacts.
    Z.to_euclidean_division_equations. lia.
Qed.

 
Lemma fk_out_agree : forall W LB F m m', agree_out F m m' ->
  (forall x, 0 <= x < 2 ^ 64 -> in_franges F x -> ~ in_franges W x -> ~ lbkeep LB x) -> FrameA.fk_keep_out W LB m m'.
Proof using.
  intros W LB F m m' AG H a Ha NW K. apply AG. change (Z_to_bv 64 a) with (Mem.wa a). rewrite Mem.wa_unsigned by lia.
  intro Hin. exact (H a Ha Hin NW K).
Qed.

Lemma fk_out_of_agree : forall W LB m m', agree_out W m m' -> FrameA.fk_keep_out W LB m m'.
Proof using. intros W LB m m' AG. apply (fk_out_agree W LB W m m' AG). intros x _ Hin NW. exfalso. exact (NW Hin). Qed.

Lemma fk_out_trans : forall W LB m1 m2 m3,
  FrameA.fk_keep_out W LB m1 m2 -> FrameA.fk_keep_out W LB m2 m3 -> FrameA.fk_keep_out W LB m1 m3.
Proof using. intros W LB m1 m2 m3 H1 H2 a Ha NW K. rewrite (H2 a Ha NW K). exact (H1 a Ha NW K). Qed.

Lemma fk_out_keep : forall W LB m m', FrameA.fk_keep LB m m' -> FrameA.fk_keep_out W LB m m'.
Proof using. intros W LB m m' H a Ha _ K. exact (H a Ha K). Qed.

Lemma fk_out_weaken : forall W W' LB m m', FrameA.fk_keep_out W LB m m' ->
  (forall x, in_franges W x -> in_franges W' x) -> FrameA.fk_keep_out W' LB m m'.
Proof using. intros W W' LB m m' H HW a Ha NW K. apply (H a Ha); [intro Hin; exact (NW (HW _ Hin)) | exact K]. Qed.

 
Lemma fk_out_shrink : forall W W' LB m m', FrameA.fk_keep_out W LB m m' ->
  (forall x, 0 <= x < 2 ^ 64 -> in_franges W x -> ~ in_franges W' x -> ~ lbkeep LB x) -> FrameA.fk_keep_out W' LB m m'.
Proof using.
  intros W W' LB m m' H HW a Ha NW K. apply (H a Ha); [|exact K].
  intro Hin. exact (HW a Ha Hin NW K).
Qed.

 
Definition rng_out (a n : Z) : franges := [(0, a); (a + n, 2 ^ 64 - (a + n))].

Lemma fk_out_rng : forall W LB m m' a n, FrameA.fk_keep_out W LB m m' -> 0 <= a -> a + n <= 2 ^ 64 ->
  (forall x, a <= x < a + n -> ~ in_franges W x /\ lbkeep LB x) -> agree_out (rng_out a n) m m'.
Proof using.
  intros W LB m m' a n H H0 H1 Hx x Ho. pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
  cbn [Z.of_N] in Rx. unfold rng_out in Ho. cbn [in_franges] in Ho.
  assert (Hs : a <= bv_unsigned x < a + n) by lia.
  rewrite <- (zw_u x). change (zw (bv_unsigned x)) with (Z_to_bv 64 (bv_unsigned x)).
  destruct (Hx _ Hs) as (NW & K). exact (H (bv_unsigned x) ltac:(lia) NW K).
Qed.

Lemma rng_out_disj : forall a n, disj_franges (rng_out a n) a n.
Proof using. intros a n x Hx Hin. unfold rng_out in Hin. cbn [in_franges] in Hin. lia. Qed.

End FXG.
