(*         (lane B of PBL_SMALL, P5): the excess X over the matches splits as u (length half) + v (distance half). A
   literal costs its code length, at most 24, so it has no excess; a match costs a + b (OverlayCmp.cost_of_match),
   a = the length symbol's length + its extra bits <= H + 5, b = the distance code's length + its extra bits
   <= H + 13 (TreesTab's table bounds). *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreesTab OverlayRace OverlayCmp
     OverlayDyn PblShare.
Local Open Scope Z_scope.

Theorem P5_ok : forall syms fXh, P5_xsplit syms fXh.
Proof.
  intros syms fXh D H U V D0 HR HLIT HM UV. unfold excess.
  induction syms as [|[dist lc] r IH]; cbn [csum]; [lia|].
  enough (E : D * Z.max 0 (dyncost fXh (dist, lc) - 24) <= msplit fXh U V (dist, lc)).
  { rewrite Z.mul_add_distr_l.
    assert (D * csum (fun x => Z.max 0 (dyncost fXh x - 24)) r <= csum (msplit fXh U V) r).
    { apply IH; intros x Hx; [apply HLIT| apply HM]; right; exact Hx. }
    lia. }
  unfold dyncost, msplit. destruct (Z.eqb_spec dist 0) as [->|NZ].
  - rewrite cost_of_lit, dl_projL, Len_proj. pose proof (HLIT (0, lc) (or_introl eq_refl) eq_refl) as L0. cbn [snd] in L0.
    rewrite Z.max_l by lia. lia.
  - rewrite (cost_of_match _ _ _ _ dist lc NZ), dl_projL, dl_projD, !Len_proj.
    replace (arr_get length_code_a lc + LITERALS + 1) with (arr_get length_code_a lc + 257) by (unfold LITERALS; lia).
    pose proof (extra_lbits_bound (arr_get length_code_a lc)) as XL.
    pose proof (extra_dbits_bound (d_code (dist - 1))) as XD.
    destruct (HM (dist, lc) (or_introl eq_refl) NZ) as (L1 & L2). cbn [fst snd] in L1, L2.
    set (a := Len fXh TL (arr_get length_code_a lc + 257) + arr_get extra_lbits_a (arr_get length_code_a lc)).
    set (b := Len fXh TD (d_code (dist - 1)) + arr_get extra_dbits_a (d_code (dist - 1))).
    pose proof (UV a b ltac:(subst a; lia) ltac:(subst b; lia)) as X. unfold zpos in X.
    assert (E : a + Len fXh TD (d_code (dist - 1)) + arr_get extra_dbits_a (d_code (dist - 1)) - 24 = a + b - 24)
      by (subst b; ring).
    rewrite E. exact X.
Qed.
