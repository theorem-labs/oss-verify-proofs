(*         (lane B of PBL_SMALL, P6's resource half, the literal / length tree): for a tree whose used codes carry the
   certificate's hypotheses (lengths 1 .. 15, frequencies 1 .. cap, the EOB used with frequency 1, unused codes at
   frequency 0, Kraft <= 1), the header share at R plus the S and u parts of its codes is at most the prices of its
   resources: positions (<= 257 below the EOB, <= 29 above), Kraft, the symbols, the matches, the EOB, the q_k. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HuffTree HuffBuild PblShare PblCheck PblWalk.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zsum_ext_ziota : forall (f g : Z -> Z) a k, (forall c, a <= c < a + Z.of_nat k -> f c = g c) ->
  zsum (map f (ziota a k)) = zsum (map g (ziota a k)).
Proof. intros f g a k H. apply zsum_map_ext. intros c Hc. apply in_ziota in Hc. apply H. exact Hc. Qed.

Lemma zsum_le_ziota : forall (f g : Z -> Z) a k, (forall c, a <= c < a + Z.of_nat k -> f c <= g c) ->
  zsum (map f (ziota a k)) <= zsum (map g (ziota a k)).
Proof. intros f g a k H. apply zsum_map_le. intros c Hc. apply in_ziota in Hc. apply H. exact Hc. Qed.

Lemma zsum_nonneg_ziota : forall (f : Z -> Z) a k, (forall c, a <= c < a + Z.of_nat k -> 0 <= f c) ->
  0 <= zsum (map f (ziota a k)).
Proof.
  intros f a k H. apply zsum_nonneg. intros x Hx. apply in_map_iff in Hx. destruct Hx as (c & <- & Hc).
  apply in_ziota in Hc. apply H. exact Hc.
Qed.

Section WalkL.
  Variables (n Hd : Z) (P : pbl_prices).
  Hypothesis P6 : P6_codes n (pbl_cap n) Hd P.
  Hypothesis PPOS : 0 <= pP1 P /\ 0 <= pP2 P /\ 0 <= pK1 P /\ 0 <= pN P.
  Variables (L F : Z -> Z) (mx : Z).
  Hypothesis MX : 256 <= mx <= 285.
  Hypothesis L256 : L 256 <> 0.
  Hypothesis F256 : F 256 = 1.
  Hypothesis USED : forall c, 0 <= c <= mx -> L c <> 0 -> 1 <= L c <= 15 /\ 1 <= F c <= pbl_cap n (L c).
  Hypothesis UNUSED : forall c, 0 <= c <= mx -> L c = 0 -> F c = 0.
  Hypothesis BEYOND : forall c, mx < c < 286 -> F c = 0.
  Hypothesis FNN : forall c, 0 <= c < 286 -> 0 <= F c.
  Hypothesis KRAFT : zsum (map (fun c => if L c =? 0 then 0 else 2 ^ (15 - L c)) (ziota 0 (Z.to_nat (mx + 1)))) <= 2 ^ 15.

  Local Notation mun := (pbl_mun n).
  Local Notation R := (pbl_R n).

  (** a code's S and u terms (the S of a literal at 9 >= its static length) *)
  Definition SLterm (c : Z) : Z := if c <? 256 then F c * (9 - L c) else if c =? 256 then 7 - L c else F c * (stat_lenL c - L c).
  Definition XLterm (c : Z) : Z := if 257 <=? c then F c * pu P (L c + lextra c) else 0.
  Definition shareL (c g : Z) : Z :=
    (20 - mun) * 1024 * (Rp3 R (L c) + 3 * zgap R g) * PBL_KR + mun * 3072 * SLterm c * PBL_KR + 60 * XLterm c * PBL_KR.
  Definition FLterm (c : Z) : Z := if c <? 256 then pN P * F c else if c =? 256 then pE P else (pN P + pM P) * F c + pq P c.
  Definition priceL (c g : Z) : Z :=
    60 * (if c <=? 256 then pP1 P * (g + 1) else pP2 P * (g + 1)) * PBL_KR + 60 * pK1 P * 2 ^ (15 - L c)
    + 60 * FLterm c * PBL_KR.

  Lemma shareL_le_priceL_lo : forall c g, 0 <= c <= 256 -> L c <> 0 -> 0 <= g <= c -> shareL c g <= priceL c g.
  Proof.
    intros c g Hc Hl Hg. destruct (USED c ltac:(lia) Hl) as (LR & FR).
    destruct P6 as (PL & PE & _). unfold shareL, priceL, SLterm, XLterm, FLterm.
    destruct (Z.ltb_spec c 256).
    - destruct (Z.leb_spec 257 c); [lia|]. destruct (Z.leb_spec c 256); [| lia].
      pose proof (PL (L c) (F c) g LR FR ltac:(lia)) as X. unfold pbl_share_lit, pbl_price_lit, pbl_hshare in X. lia.
    - destruct (Z.eqb_spec c 256); [| lia]. destruct (Z.leb_spec 257 c); [lia|]. destruct (Z.leb_spec c 256); [| lia].
      subst c. rewrite F256 in FR.
      pose proof (PE (L 256) g LR ltac:(lia) ltac:(lia)) as X. unfold pbl_share_eob, pbl_price_eob, pbl_hshare in X. lia.
  Qed.

  Lemma shareL_le_priceL_hi : forall c g, 257 <= c <= mx -> L c <> 0 -> 0 <= g <= c - 257 -> shareL c g <= priceL c g.
  Proof.
    intros c g Hc Hl Hg. destruct (USED c ltac:(lia) Hl) as (LR & FR).
    destruct P6 as (_ & _ & PN & _). unfold shareL, priceL, SLterm, XLterm, FLterm.
    destruct (Z.ltb_spec c 256); [lia|]. destruct (Z.eqb_spec c 256); [lia|].
    destruct (Z.leb_spec 257 c); [| lia]. destruct (Z.leb_spec c 256); [lia|].
    pose proof (PN c (L c) (F c) g ltac:(lia) LR FR ltac:(lia)) as X.
    unfold pbl_share_len, pbl_price_len, pbl_hshare in X. lia.
  Qed.

  Theorem walk_L :
    (20 - mun) * 1024 * hsplit3 R L mx * PBL_KR
    + mun * 3072 * zsum (map (fun c => F c * (stat_lenL c - L c)) (ziota 0 286)) * PBL_KR
    + 60 * zsum (map (fun c => F c * (if 257 <=? c then pu P (L c + lextra c) else 0)) (ziota 0 286)) * PBL_KR
    <= 60 * (257 * pP1 P + 29 * pP2 P
             + zsum (map (fun c => if c =? 256 then pE P else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                     (ziota 0 286))) * PBL_KR
       + 60 * pK1 P * 2 ^ 15.
  Proof.
    destruct PPOS as (PP1 & PP2 & PK1 & PN).
    assert (KS : Z.to_nat (mx + 1) = (257 + Z.to_nat (mx - 256))%nat) by lia.
    assert (Z286 : (286 = Z.to_nat (mx + 1) + Z.to_nat (285 - mx))%nat) by lia.
    (* the three ziota-286 sums as sums over the walk's range [0, mx] *)
    assert (EXT : forall (h : Z -> Z), (forall c, mx < c < 286 -> h c = 0) ->
              zsum (map h (ziota 0 286)) = zsum (map h (ziota 0 (Z.to_nat (mx + 1))))).
    { intros h H0. rewrite Z286, ziota_app11, map_app, zsum_app.
      rewrite (zsum_ext_ziota h (fun _ => 0) (0 + Z.of_nat (Z.to_nat (mx + 1))) (Z.to_nat (285 - mx)))
        by (intros c Hc; apply H0; lia).
      assert (Z0 : forall l, zsum (map (fun _ : Z => 0) l) = 0) by (intros l; induction l; cbn; lia). rewrite Z0. lia. }
    (* the share sum dominates the left side *)
    set (W := ugo L shareL (Z.to_nat (mx + 1)) 0 (-1)).
    assert (LW : (20 - mun) * 1024 * hsplit3 R L mx * PBL_KR
                 + mun * 3072 * zsum (map (fun c => F c * (stat_lenL c - L c)) (ziota 0 286)) * PBL_KR
                 + 60 * zsum (map (fun c => F c * (if 257 <=? c then pu P (L c + lextra c) else 0)) (ziota 0 286)) * PBL_KR
                 <= W).
    { subst W. unfold shareL. rewrite !ugo_add.
      rewrite (ugo_ext L (fun c g => (20 - mun) * 1024 * (Rp3 R (L c) + 3 * zgap R g) * PBL_KR)
                 (fun c g => ((20 - mun) * 1024 * PBL_KR) * (Rp3 R (L c) + 3 * zgap R g)))
        by (intros; ring).
      rewrite (ugo_ext L (fun c _ => mun * 3072 * SLterm c * PBL_KR) (fun c _ => (mun * 3072 * PBL_KR) * SLterm c))
        by (intros; ring).
      rewrite (ugo_ext L (fun c _ => 60 * XLterm c * PBL_KR) (fun c _ => (60 * PBL_KR) * XLterm c)) by (intros; ring).
      rewrite !ugo_scale, <- hsplit3_ugo. fold (hsplit3 R L mx).
      rewrite !(ugo_nogap L).
      assert (MU : 0 <= mun <= 9) by (unfold pbl_mun; destruct (n =? 128); lia).
      assert (S1 : zsum (map (fun c => F c * (stat_lenL c - L c)) (ziota 0 286))
                   <= zsum (map (fun c' => if L c' =? 0 then 0 else SLterm c') (ziota 0 (Z.to_nat (mx + 1))))).
      { rewrite EXT by (intros c Hc; rewrite BEYOND by lia; lia).
        apply zsum_le_ziota. intros c Hc. destruct (Z.eqb_spec (L c) 0) as [E|NE].
        - rewrite (UNUSED c ltac:(lia) E). lia.
        - unfold SLterm, stat_lenL. pose proof (FNN c ltac:(lia)).
          destruct (Z.ltb_spec c 256); [destruct (Z.leb_spec c 143); destruct (Z.leb_spec c 255); nia|].
          destruct (Z.eqb_spec c 256); [subst c; rewrite F256; cbn; lia| reflexivity]. }
      assert (X1 : zsum (map (fun c => F c * (if 257 <=? c then pu P (L c + lextra c) else 0)) (ziota 0 286))
                   = zsum (map (fun c' => if L c' =? 0 then 0 else XLterm c') (ziota 0 (Z.to_nat (mx + 1))))).
      { rewrite EXT by (intros c Hc; rewrite BEYOND by lia; lia).
        apply zsum_ext_ziota. intros c Hc. destruct (Z.eqb_spec (L c) 0) as [E|NE].
        - rewrite (UNUSED c ltac:(lia) E). lia.
        - unfold XLterm. destruct (Z.leb_spec 257 c); lia. }
      rewrite X1. unfold PBL_KR. nia. }
    (* each used code: share <= price, the walk split at the EOB *)
    assert (WP : W <= ugo L priceL (Z.to_nat (mx + 1)) 0 (-1)).
    { subst W. rewrite KS, !ugo_split.
      replace (lastu L 257 0 (-1)) with 256 by (symmetry; exact (lastu_last L 256 0 (-1) L256)).
      apply Z.add_le_mono.
      - apply ugo_le; [lia|]. intros c g Hc Hl Hg. apply shareL_le_priceL_lo; [cbn in Hc; lia| exact Hl| lia].
      - apply ugo_le; [lia|]. intros c g Hc Hl Hg. apply shareL_le_priceL_hi; [lia| exact Hl| lia]. }
    (* the price sum against the resources *)
    assert (PE : ugo L priceL (Z.to_nat (mx + 1)) 0 (-1)
                 <= 60 * (257 * pP1 P + 29 * pP2 P
                          + zsum (map (fun c => if c =? 256 then pE P
                                                 else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                                      (ziota 0 286))) * PBL_KR
                    + 60 * pK1 P * 2 ^ 15).
    { unfold priceL. rewrite !ugo_add.
      (* positions *)
      assert (POS : ugo L (fun c g => 60 * (if c <=? 256 then pP1 P * (g + 1) else pP2 P * (g + 1)) * PBL_KR)
                      (Z.to_nat (mx + 1)) 0 (-1) <= 60 * (257 * pP1 P + 29 * pP2 P) * PBL_KR).
      { rewrite KS, ugo_split. replace (lastu L 257 0 (-1)) with 256 by (symmetry; exact (lastu_last L 256 0 (-1) L256)).
        rewrite (ugo_ext L _ (fun _ g => (60 * pP1 P * PBL_KR) * (g + 1)) 257 0 (-1))
          by (intros c g Hc; cbn in Hc; destruct (Z.leb_spec c 256); [ring| lia]).
        rewrite (ugo_ext L _ (fun _ g => (60 * pP2 P * PBL_KR) * (g + 1)) (Z.to_nat (mx - 256)) (0 + Z.of_nat 257) 256)
          by (intros c g Hc; destruct (Z.leb_spec c 256); [lia| ring]).
        rewrite !ugo_scale.
        pose proof (ugo_pos L 257 0 (-1) ltac:(lia)) as Q1. pose proof (ugo_pos L (Z.to_nat (mx - 256)) (0 + Z.of_nat 257) 256 ltac:(lia)) as Q2.
        unfold PBL_KR. nia. }
      (* Kraft *)
      assert (KR : ugo L (fun c _ => 60 * pK1 P * 2 ^ (15 - L c)) (Z.to_nat (mx + 1)) 0 (-1) <= 60 * pK1 P * 2 ^ 15).
      { rewrite (ugo_scale L (fun c _ => 2 ^ (15 - L c)) (60 * pK1 P)), ugo_nogap. nia. }
      (* symbols, matches, EOB, q_k *)
      assert (FS : ugo L (fun c _ => 60 * FLterm c * PBL_KR) (Z.to_nat (mx + 1)) 0 (-1)
                   <= 60 * zsum (map (fun c => if c =? 256 then pE P
                                               else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                                     (ziota 0 286)) * PBL_KR).
      { rewrite (ugo_ext L _ (fun c _ => (60 * PBL_KR) * FLterm c)) by (intros; ring).
        rewrite ugo_scale, ugo_nogap.
        assert (E2 : zsum (map (fun c => if c =? 256 then pE P
                                          else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                                (ziota 0 286))
                     = zsum (map (fun c => if c =? 256 then pE P
                                          else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                                (ziota 0 (Z.to_nat (mx + 1))))
                       + zsum (map (fun c => if 257 <=? c then zpos (pq P c) else 0) (ziota (Z.of_nat (Z.to_nat (mx + 1)))
                                                                                         (Z.to_nat (285 - mx))))).
        { rewrite Z286, ziota_app11, map_app, zsum_app. f_equal.
          apply zsum_ext_ziota. intros c Hc. rewrite BEYOND by lia.
          destruct (Z.eqb_spec c 256); [lia|]. destruct (Z.leb_spec 257 c); lia. }
        assert (QN : 0 <= zsum (map (fun c => if 257 <=? c then zpos (pq P c) else 0)
                                    (ziota (Z.of_nat (Z.to_nat (mx + 1))) (Z.to_nat (285 - mx)))))
          by (apply zsum_nonneg_ziota; intros c Hc; destruct (257 <=? c); unfold zpos; lia).
        assert (LE : zsum (map (fun c' => if L c' =? 0 then 0 else FLterm c') (ziota 0 (Z.to_nat (mx + 1))))
                     <= zsum (map (fun c => if c =? 256 then pE P
                                            else pN P * F c + (if 257 <=? c then pM P * F c + zpos (pq P c) else 0))
                                  (ziota 0 (Z.to_nat (mx + 1))))).
        { apply zsum_le_ziota. intros c Hc. unfold FLterm.
          destruct (Z.eqb_spec (L c) 0) as [E|NE].
          - rewrite (UNUSED c ltac:(lia) E). destruct (Z.eqb_spec c 256); [subst c; contradiction|].
            destruct (Z.leb_spec 257 c); unfold zpos; lia.
          - destruct (Z.ltb_spec c 256).
            + destruct (Z.eqb_spec c 256); [lia|]. destruct (Z.leb_spec 257 c); lia.
            + destruct (Z.eqb_spec c 256); [lia|]. destruct (Z.leb_spec 257 c); [unfold zpos; lia| lia]. }
        rewrite E2. unfold PBL_KR. nia. }
      lia. }
    lia.
  Qed.
End WalkL.
