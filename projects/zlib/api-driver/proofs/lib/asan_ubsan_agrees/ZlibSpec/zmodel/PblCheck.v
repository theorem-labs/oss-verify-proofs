(*         (lane B of PBL_SMALL, P6's per-code half): a boolean checker for PblShare.P6_codes and its soundness. Each
   family is affine in the frequency f once (l, g) are fixed (aff_ok), so the checker evaluates every (code, l, g) at
   f = 1 and f = cap l only; the gap and length ranges are enumerated in full. The Fibonacci cap is HuffFib's
   (fibZ (l + 1) w + fibZ l <= n). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HuffBuild HuffFib PblShare.
Import ListNotations.
Local Open Scope Z_scope.

(** the largest weight a leaf at depth l can carry in a tree of total weight n (HuffFib.hbuild_fib) *)
Definition pbl_cap (n l : Z) : Z := (n - fibZ l) / fibZ (l + 1).

Lemma ziota_in : forall k a x, a <= x < a + Z.of_nat k -> In x (ziota a k).
Proof.
  induction k as [|k IH]; intros a x H; cbn [ziota]; [lia|].
  destruct (Z.eq_dec x a) as [->|NE]; [left; reflexivity| right; apply IH; lia].
Qed.

(** an affine function of f, at most 0 at both ends of [1, c], is at most 0 inside *)
Lemma aff_ok : forall (D : Z -> Z) c f, (forall x, D x = D 0 + x * (D 1 - D 0)) -> 1 <= f <= c -> D 1 <= 0 -> D c <= 0 ->
  D f <= 0.
Proof.
  intros D c f E Hf H1 Hc. pose proof (E f) as Ef. pose proof (E c) as Ec.
  destruct (Z_le_gt_dec 0 (D 1 - D 0)); nia.
Qed.

Definition chk_lit (n : Z) (cap : Z -> Z) (P : pbl_prices) : bool :=
  forallb (fun l => (cap l <? 1) || forallb (fun g =>
      (pbl_share_lit n l 1 g <=? pbl_price_lit P l 1 g) && (pbl_share_lit n l (cap l) g <=? pbl_price_lit P l (cap l) g))
    (ziota 0 256)) (ziota 1 15).
Definition chk_eob (n : Z) (cap : Z -> Z) (P : pbl_prices) : bool :=
  forallb (fun l => (cap l <? 1) || forallb (fun g => pbl_share_eob n l g <=? pbl_price_eob P l g) (ziota 0 257))
    (ziota 1 15).
Definition chk_len (n : Z) (cap : Z -> Z) (P : pbl_prices) : bool :=
  forallb (fun k => forallb (fun l => (cap l <? 1) || forallb (fun g =>
      (pbl_share_len n P k l 1 g <=? pbl_price_len P k l 1 g)
      && (pbl_share_len n P k l (cap l) g <=? pbl_price_len P k l (cap l) g)) (ziota 0 29)) (ziota 1 15)) (ziota 257 29).
Definition chk_dist (n : Z) (cap : Z -> Z) (P : pbl_prices) : bool :=
  forallb (fun d => forallb (fun l => (cap l <? 1) || forallb (fun g =>
      (pbl_share_dist n P d l 1 g <=? pbl_price_dist P d l 1 g)
      && (pbl_share_dist n P d l (cap l) g <=? pbl_price_dist P d l (cap l) g)) (ziota 0 30)) (ziota 1 15)) (ziota 0 30).
Definition chk_pad (n : Z) (P : pbl_prices) : bool := forallb (fun g => pbl_share_pad n g <=? pbl_price_pad P g) (ziota 0 3).
Definition chk_uv (H : Z) (P : pbl_prices) : bool :=
  forallb (fun a => forallb (fun b => 1024 * zpos (a + b - 24) <=? pu P a + pv P b) (ziota 0 (Z.to_nat (H + 14))))
    (ziota 0 (Z.to_nat (H + 6))).
Definition chk_all (n : Z) (cap : Z -> Z) (H : Z) (P : pbl_prices) : bool :=
  chk_lit n cap P && chk_eob n cap P && chk_len n cap P && chk_dist n cap P && chk_pad n P && chk_uv H P
  && (pbl_total n P <=? (8 * n - 12) * PBL_K).

Ltac fb H x := rewrite forallb_forall in H; specialize (H x ltac:(apply ziota_in; lia)).
Ltac capcase H := apply orb_true_iff in H; destruct H as [H|H]; [apply Z.ltb_lt in H; lia|].
Ltac ends H := apply andb_true_iff in H; destruct H as [H1 H2]; apply Z.leb_le in H1, H2.

Lemma chk_all_ok : forall n cap H P, chk_all n cap H P = true -> P6_codes n cap H P.
Proof.
  intros n cap H P C. unfold chk_all in C.
  repeat rewrite andb_true_iff in C. destruct C as ((((((CL & CE) & CN) & CD) & CP) & CU) & CT).
  unfold P6_codes. split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros l f g Hl Hf Hg. unfold chk_lit in CL. fb CL l. capcase CL. fb CL g. ends CL.
    set (D := fun x => pbl_share_lit n l x g - pbl_price_lit P l x g).
    assert (DE : forall x, D x = D 0 + x * (D 1 - D 0))
      by (intros x; subst D; cbv beta; unfold pbl_share_lit, pbl_price_lit; ring).
    pose proof (aff_ok D (cap l) f DE Hf ltac:(subst D; cbv beta; lia) ltac:(subst D; cbv beta; lia)) as X.
    subst D; cbv beta in X. lia.
  - intros l g Hl Hc Hg. unfold chk_eob in CE. fb CE l. capcase CE. fb CE g. apply Z.leb_le in CE. exact CE.
  - intros k l f g Hk Hl Hf Hg. unfold chk_len in CN. fb CN k. fb CN l. capcase CN. fb CN g. ends CN.
    set (D := fun x => pbl_share_len n P k l x g - pbl_price_len P k l x g).
    assert (DE : forall x, D x = D 0 + x * (D 1 - D 0))
      by (intros x; subst D; cbv beta; unfold pbl_share_len, pbl_price_len; ring).
    pose proof (aff_ok D (cap l) f DE Hf ltac:(subst D; cbv beta; lia) ltac:(subst D; cbv beta; lia)) as X.
    subst D; cbv beta in X. lia.
  - intros d l f g Hd Hl Hf Hg. unfold chk_dist in CD. fb CD d. fb CD l. capcase CD. fb CD g. ends CD.
    set (D := fun x => pbl_share_dist n P d l x g - pbl_price_dist P d l x g).
    assert (DE : forall x, D x = D 0 + x * (D 1 - D 0))
      by (intros x; subst D; cbv beta; unfold pbl_share_dist, pbl_price_dist; ring).
    pose proof (aff_ok D (cap l) f DE Hf ltac:(subst D; cbv beta; lia) ltac:(subst D; cbv beta; lia)) as X.
    subst D; cbv beta in X. lia.
  - intros g Hg. unfold chk_pad in CP. fb CP g. apply Z.leb_le in CP. exact CP.
  - intros a b Ha Hb. unfold chk_uv in CU. fb CU a. fb CU b. apply Z.leb_le in CU. exact CU.
  - apply Z.leb_le in CT. exact CT.
Qed.
