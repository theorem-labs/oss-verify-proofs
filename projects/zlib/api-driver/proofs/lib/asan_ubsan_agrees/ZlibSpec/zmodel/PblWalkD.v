(*         (lane B of PBL_SMALL, P6's resource half, the distance tree): walk_L's twin. A used distance code has
   frequency 1 .. cap, or is one of zlib's pads (frequency 0, length 1, index <= 2), whose share is the certificate's
   pad family; prices: positions (<= 30), Kraft, the matches (pM, cancelling the length codes'), the r_d. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HuffTree HuffBuild PblShare PblCheck PblWalk PblWalkL.
Import ListNotations.
Local Open Scope Z_scope.

Section WalkD.
  Variables (n Hd : Z) (P : pbl_prices).
  Hypothesis P6 : P6_codes n (pbl_cap n) Hd P.
  Hypothesis PPOS : 0 <= pP3 P /\ 0 <= pK2 P.
  Hypothesis PRN : forall d, 0 <= pr P d.
  Variables (L F : Z -> Z) (mx : Z).
  Hypothesis MX : 0 <= mx <= 29.
  Hypothesis USED : forall c, 0 <= c <= mx -> L c <> 0 ->
    1 <= L c <= 15 /\ (1 <= F c <= pbl_cap n (L c) \/ (F c = 0 /\ L c = 1 /\ c <= 2)).
  Hypothesis UNUSED : forall c, 0 <= c <= mx -> L c = 0 -> F c = 0.
  Hypothesis BEYOND : forall c, mx < c < 30 -> F c = 0.
  Hypothesis KRAFT : zsum (map (fun c => if L c =? 0 then 0 else 2 ^ (15 - L c)) (ziota 0 (Z.to_nat (mx + 1)))) <= 2 ^ 15.

  Local Notation mun := (pbl_mun n).
  Local Notation R := (pbl_R n).

  Definition shareD (c g : Z) : Z :=
    (20 - mun) * 1024 * (Rp3 R (L c) + 3 * zgap R g) * PBL_KR
    + mun * 3072 * (F c * (5 - L c)) * PBL_KR + 60 * (F c * pv P (L c + dextra c)) * PBL_KR.
  Definition priceD (c g : Z) : Z :=
    60 * (pP3 P * (g + 1)) * PBL_KR + 60 * pK2 P * 2 ^ (15 - L c) + 60 * (- pM P * F c + pr P c) * PBL_KR.

  Lemma shareD_le_priceD : forall c g, 0 <= c <= mx -> L c <> 0 -> 0 <= g <= c -> shareD c g <= priceD c g.
  Proof.
    intros c g Hc Hl Hg. destruct (USED c Hc Hl) as (LR & [FR|(F0 & L1 & C2)]).
    - destruct P6 as (_ & _ & _ & PD & _). pose proof (PD c (L c) (F c) g ltac:(lia) LR FR ltac:(lia)) as X.
      unfold pbl_share_dist, pbl_price_dist, pbl_hshare in X. unfold shareD, priceD. lia.
    - destruct P6 as (_ & _ & _ & _ & PP & _). pose proof (PP g ltac:(lia)) as X.
      unfold pbl_share_pad, pbl_price_pad, pbl_hshare in X. unfold shareD, priceD. rewrite F0, L1.
      pose proof (PRN c). unfold PBL_KR in *. lia.
  Qed.

  Theorem walk_D :
    (20 - mun) * 1024 * hsplit3 R L mx * PBL_KR
    + mun * 3072 * zsum (map (fun c => F c * (5 - L c)) (ziota 0 30)) * PBL_KR
    + 60 * zsum (map (fun c => F c * pv P (L c + dextra c)) (ziota 0 30)) * PBL_KR
    <= 60 * (30 * pP3 P + zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 30))) * PBL_KR
       + 60 * pK2 P * 2 ^ 15.
  Proof.
    destruct PPOS as (PP3 & PK2).
    assert (Z30 : (30 = Z.to_nat (mx + 1) + Z.to_nat (29 - mx))%nat) by lia.
    assert (EXT : forall (h : Z -> Z), (forall c, mx < c < 30 -> h c = 0) ->
              zsum (map h (ziota 0 30)) = zsum (map h (ziota 0 (Z.to_nat (mx + 1))))).
    { intros h H0. rewrite Z30, ziota_app11, map_app, zsum_app.
      rewrite (zsum_ext_ziota h (fun _ => 0) (0 + Z.of_nat (Z.to_nat (mx + 1))) (Z.to_nat (29 - mx)))
        by (intros c Hc; apply H0; lia).
      assert (Z0 : forall l, zsum (map (fun _ : Z => 0) l) = 0) by (intros l; induction l; cbn; lia). rewrite Z0. lia. }
    set (W := ugo L shareD (Z.to_nat (mx + 1)) 0 (-1)).
    assert (LW : (20 - mun) * 1024 * hsplit3 R L mx * PBL_KR
                 + mun * 3072 * zsum (map (fun c => F c * (5 - L c)) (ziota 0 30)) * PBL_KR
                 + 60 * zsum (map (fun c => F c * pv P (L c + dextra c)) (ziota 0 30)) * PBL_KR = W).
    { subst W. unfold shareD. rewrite !ugo_add.
      rewrite (ugo_ext L (fun c g => (20 - mun) * 1024 * (Rp3 R (L c) + 3 * zgap R g) * PBL_KR)
                 (fun c g => ((20 - mun) * 1024 * PBL_KR) * (Rp3 R (L c) + 3 * zgap R g)))
        by (intros; ring).
      rewrite (ugo_ext L (fun c _ => mun * 3072 * (F c * (5 - L c)) * PBL_KR)
                 (fun c _ => (mun * 3072 * PBL_KR) * (F c * (5 - L c)))) by (intros; ring).
      rewrite (ugo_ext L (fun c _ => 60 * (F c * pv P (L c + dextra c)) * PBL_KR)
                 (fun c _ => (60 * PBL_KR) * (F c * pv P (L c + dextra c)))) by (intros; ring).
      rewrite !ugo_scale, <- hsplit3_ugo. fold (hsplit3 R L mx).
      rewrite !(ugo_nogap L).
      rewrite (EXT (fun c => F c * (5 - L c))) by (intros c Hc; rewrite BEYOND by lia; lia).
      rewrite (EXT (fun c => F c * pv P (L c + dextra c))) by (intros c Hc; rewrite BEYOND by lia; lia).
      rewrite (zsum_ext_ziota (fun c => F c * (5 - L c)) (fun c' => if L c' =? 0 then 0 else F c' * (5 - L c')))
        by (intros c Hc; destruct (Z.eqb_spec (L c) 0) as [E|E]; [rewrite (UNUSED c ltac:(lia) E); lia| reflexivity]).
      rewrite (zsum_ext_ziota (fun c => F c * pv P (L c + dextra c))
                 (fun c' => if L c' =? 0 then 0 else F c' * pv P (L c' + dextra c')))
        by (intros c Hc; destruct (Z.eqb_spec (L c) 0) as [E|E]; [rewrite (UNUSED c ltac:(lia) E); lia| reflexivity]).
      ring. }
    assert (WP : W <= ugo L priceD (Z.to_nat (mx + 1)) 0 (-1)).
    { subst W. apply ugo_le; [lia|]. intros c g Hc Hl Hg. apply shareD_le_priceD; [lia| exact Hl| lia]. }
    assert (PE : ugo L priceD (Z.to_nat (mx + 1)) 0 (-1)
                 <= 60 * (30 * pP3 P + zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 30))) * PBL_KR
                    + 60 * pK2 P * 2 ^ 15).
    { unfold priceD. rewrite !ugo_add.
      assert (POS : ugo L (fun _ g => 60 * (pP3 P * (g + 1)) * PBL_KR) (Z.to_nat (mx + 1)) 0 (-1)
                    <= 60 * (30 * pP3 P) * PBL_KR).
      { rewrite (ugo_ext L _ (fun _ g => (60 * pP3 P * PBL_KR) * (g + 1))) by (intros; ring).
        rewrite ugo_scale. pose proof (ugo_pos L (Z.to_nat (mx + 1)) 0 (-1) ltac:(lia)) as Q.
        unfold PBL_KR. nia. }
      assert (KR : ugo L (fun c _ => 60 * pK2 P * 2 ^ (15 - L c)) (Z.to_nat (mx + 1)) 0 (-1) <= 60 * pK2 P * 2 ^ 15).
      { rewrite (ugo_scale L (fun c _ => 2 ^ (15 - L c)) (60 * pK2 P)), ugo_nogap. nia. }
      assert (FS : ugo L (fun c _ => 60 * (- pM P * F c + pr P c) * PBL_KR) (Z.to_nat (mx + 1)) 0 (-1)
                   <= 60 * zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 30)) * PBL_KR).
      { rewrite (ugo_ext L _ (fun c _ => (60 * PBL_KR) * (- pM P * F c + pr P c))) by (intros; ring).
        rewrite ugo_scale, ugo_nogap.
        assert (E2 : zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 30))
                     = zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 (Z.to_nat (mx + 1))))
                       + zsum (map (fun c => - pM P * F c + zpos (pr P c))
                                   (ziota (0 + Z.of_nat (Z.to_nat (mx + 1))) (Z.to_nat (29 - mx))))).
        { rewrite Z30, ziota_app11, map_app, zsum_app. reflexivity. }
        assert (QN : 0 <= zsum (map (fun c => - pM P * F c + zpos (pr P c))
                                    (ziota (0 + Z.of_nat (Z.to_nat (mx + 1))) (Z.to_nat (29 - mx)))))
          by (apply zsum_nonneg_ziota; intros c Hc; rewrite BEYOND by lia; unfold zpos; lia).
        assert (LE : zsum (map (fun c' => if L c' =? 0 then 0 else - pM P * F c' + pr P c') (ziota 0 (Z.to_nat (mx + 1))))
                     <= zsum (map (fun c => - pM P * F c + zpos (pr P c)) (ziota 0 (Z.to_nat (mx + 1))))).
        { apply zsum_le_ziota. intros c Hc. destruct (Z.eqb_spec (L c) 0) as [E|NE].
          - rewrite (UNUSED c ltac:(lia) E). unfold zpos. lia.
          - unfold zpos. lia. }
        rewrite E2. unfold PBL_KR. nia. }
      lia. }
    lia.
  Qed.
End WalkD.
