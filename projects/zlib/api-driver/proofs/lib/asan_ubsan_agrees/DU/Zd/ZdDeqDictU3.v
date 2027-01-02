(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 3 of 5: setdict's two insert loops
   over the twin relation. setdict_inner inserts past strstart, so the hash clause's bound grows with each insert
   (sdi_rel); setdict_outer steps strstart over the inserted bytes and refills (sdo_rel). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sdi_step_eq : forall f s str n, setdict_inner (S f) s str n =
  if negb (n - 1 =? 0) then setdict_inner f (hash_ins s str) (str + 1) (n - 1) else (hash_ins s str, str + 1).
Proof. reflexivity. Qed.

(** ** setdict_inner: n inserts from str on, the hash clause's bound growing to cover them *)
Lemma sdi_rel : forall f (Q : Prop) ws hs s1 s2 str n X,
  DRELx s1 s2 -> WAG s1 s2 -> SDI ws hs s1 ->
  (Q -> exists Ins, hc_inv Ins X ws (ds_head s1) (ds_prev s1) hs /\ prev_agree Ins X ws (ds_prev s1) (ds_prev s2)) ->
  0 <= str -> str <= X -> 1 <= n -> Z.of_nat f = n ->
  str + n + 2 <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1) -> str + n <= 65536 ->
  let r1 := setdict_inner f s1 str n in let r2 := setdict_inner f s2 str n in
  snd r2 = snd r1 /\ snd r1 = str + n /\ DRELx (fst r1) (fst r2) /\ WAG (fst r1) (fst r2) /\ SDI ws hs (fst r1)
  /\ (Q -> exists Ins, hc_inv Ins (Z.max X (str + n)) ws (ds_head (fst r1)) (ds_prev (fst r1)) hs
                       /\ prev_agree Ins (Z.max X (str + n)) ws (ds_prev (fst r1)) (ds_prev (fst r2)))
  /\ sdf (fst r1) = sdf s1 /\ ds_strstart (fst r1) = ds_strstart s1 /\ ds_lookahead (fst r1) = ds_lookahead s1
  /\ ds_high_water (fst r1) = ds_high_water s1 /\ ds_insert (fst r1) = ds_insert s1.
Proof.
  induction f as [| f IH]; intros Q ws hs s1 s2 str n X DX WG SD HC S0 SX N1 Nf Wn Wc r1 r2; subst r1 r2.
  - exfalso. cbn in Nf. lia.
  - rewrite !sdi_step_eq.
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    assert (WG3 : WAG (hash_ins s1 str) (hash_ins s2 str)) by exact WG.
    assert (SD3 : SDI ws hs (hash_ins s1 str)) by (apply SDI_hash_ins; [exact SD | lia]).
    assert (HC3 : Q -> exists Ins, hc_inv Ins (Z.max X (str + 1)) ws (ds_head (hash_ins s1 str)) (ds_prev (hash_ins s1 str)) hs
                                 /\ prev_agree Ins (Z.max X (str + 1)) ws (ds_prev (hash_ins s1 str)) (ds_prev (hash_ins s2 str))).
    { intros q. destruct (HC q) as (Ins & HCi & PA).
      exists (fun q => Ins q \/ q = str).
      exact (hash_ins_hcw ws hs s1 s2 str Ins X (Z.max X (str + 1)) DX (sd_hcf _ _ _ SD) EW ltac:(lia) ltac:(lia) ltac:(lia) HCi PA). }
    assert (Sh : ds_strstart (hash_ins s1 str) = ds_strstart s1) by reflexivity.
    assert (Lh : ds_lookahead (hash_ins s1 str) = ds_lookahead s1) by reflexivity.
    assert (Hh : ds_high_water (hash_ins s1 str) = ds_high_water s1) by reflexivity.
    assert (Ih : ds_insert (hash_ins s1 str) = ds_insert s1) by reflexivity.
    assert (Fh : sdf (hash_ins s1 str) = sdf s1) by reflexivity.
    destruct (Z.eqb_spec (n - 1) 0) as [E0 | E0]; cbn [negb].
    + cbv beta iota. cbn [fst snd]. replace (Z.max X (str + n)) with (Z.max X (str + 1)) by lia.
      refine (conj eq_refl (conj _ (conj DX3 (conj WG3 (conj SD3 (conj HC3 (conj Fh (conj Sh (conj Lh (conj Hh Ih)))))))))).
      lia.
    + cbv beta iota.
      destruct (IH Q ws hs _ _ (str + 1) (n - 1) (Z.max X (str + 1)) DX3 WG3 SD3 HC3 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(rewrite Hh, Sh, Lh; lia) ltac:(lia))
        as (Er & Sr & DXr & WGr & SDr & HCr & Fr & Ssr & Lr & Hr & Ir).
      replace (Z.max (Z.max X (str + 1)) (str + 1 + (n - 1))) with (Z.max X (str + n)) in HCr by lia.
      refine (conj Er (conj _ (conj DXr (conj WGr (conj SDr (conj HCr (conj _ (conj _ (conj _ (conj _ _))))))))));
        first [lia | congruence].
Qed.

Lemma SDI_set_ss_la : forall ws hs s ss la, SDI ws hs s -> 0 <= ss -> 0 <= la -> ss + la <= 2 * ws -> ds_insert s <= ss ->
  SDI ws hs (set_lookahead (set_strstart s ss) la).
Proof.
  intros ws hs s ss la [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13] H1 H2 H3 H4.
  constructor; pj; try assumption; try lia.
  apply (HCF_by ws hs s); [exact HF | ..]; reflexivity.
Qed.

Lemma sdo_step_eq : forall f s, setdict_outer (S f) s =
  if MIN_MATCH <=? ds_lookahead s then
    setdict_outer f (fill_window (set_lookahead
      (set_strstart (fst (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1))))
                    (snd (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1)))))
      (MIN_MATCH - 1)))
  else s.
Proof.
  intros f s. cbn [setdict_outer]. destruct (_ <=? _); [| reflexivity]. cbv zeta.
  destruct (setdict_inner _ _ _ _). reflexivity.
Qed.

(** ** setdict_outer: insert the window's lookahead, step strstart over it, refill *)
Lemma sdo_rel : forall f (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B <= ws ->
  (ds_level s1 <> 0 -> Q /\ B = 0) -> ds_strstart s1 + ds_lookahead s1 <= ds_high_water s1 ->
  let r1 := setdict_outer f s1 in let r2 := setdict_outer f s2 in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ SDI ws hs r1 /\ sdf r1 = sdf s1
  /\ ds_strstart r1 + ds_lookahead r1 <= ds_high_water r1.
Proof.
  induction f as [| f IH]; intros Q B ws hs s1 s2 DX HC WG SD B0 LQ SH r1 r2; subst r1 r2.
  - cbn [setdict_outer]. exact (conj DX (conj HC (conj WG (conj SD (conj eq_refl SH))))).
  - rewrite !sdo_step_eq.
    destruct (DRELx_eqs _ _ DX) as (_ & Q2 & Q3 & _). rewrite Q2, Q3. clear Q2 Q3.
    destruct (MIN_MATCH <=? ds_lookahead s1) eqn:LA; [| exact (conj DX (conj HC (conj WG (conj SD (conj eq_refl SH)))))].
    apply Z.leb_le in LA.
    pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
    pose proof (hc_ws _ _ _ HF) as Hws. pose proof (hc_hs _ _ _ HF) as Hhs.
    set (n := ds_lookahead s1 - (MIN_MATCH - 1)) in *.
    assert (Nv : n = ds_lookahead s1 - 2) by (unfold n, MIN_MATCH; lia).
    assert (HC0 : Q -> exists Ins, hc_inv Ins (ds_strstart s1 + B) ws (ds_head s1) (ds_prev s1) hs
                                  /\ prev_agree Ins (ds_strstart s1 + B) ws (ds_prev s1) (ds_prev s2)).
    { intros q. destruct (HC q) as (Ins & HCi & PA). exists Ins. rewrite <- Hws, <- Hhs. exact (conj HCi PA). }
    unfold MIN_MATCH in LA.
    destruct (sdi_rel (Z.to_nat n) Q ws hs s1 s2 (ds_strstart s1) n (ds_strstart s1 + B) DX WG SD HC0
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia) ltac:(lia) ltac:(lia))
      as (Er & Sr & DXi & WGi & SDi & HCi & Fi & Ssi & Li & Hi & Ii).
    cbv zeta in Er, Sr, DXi, WGi, SDi, HCi, Fi, Ssi, Li, Hi, Ii.
    set (i1 := setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n) in *.
    set (i2 := setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n) in *.
    rewrite Er, Sr.
    set (u1 := set_lookahead (set_strstart (fst i1) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    set (u2 := set_lookahead (set_strstart (fst i2) (ds_strstart s1 + n)) (MIN_MATCH - 1)).
    assert (DXu : DRELx u1 u2) by (apply DRELx_set_lookahead, DRELx_set_strstart; exact DXi).
    assert (HCu : Q -> HCB B u1 u2).
    { intros q. destruct (HCi q) as (Ins & HCx & PAx). exists Ins. unfold u1, u2. pj.
      rewrite (hc_ws _ _ _ (sd_hcf _ _ _ SDi)), (hc_hs _ _ _ (sd_hcf _ _ _ SDi)). split.
      - apply (hc_inv_str_le _ _ _ _ _ _ _ HCx). lia.
      - apply (prev_agree_mono _ _ _ _ _ _ PAx). lia. }
    assert (WGu : WAG u1 u2).
    { unfold WAG in *. unfold u1, u2. pj. rewrite Hi, Ssi, Li in WGi.
      replace (ds_strstart s1 + n + (MIN_MATCH - 1)) with (ds_strstart s1 + ds_lookahead s1) by (unfold MIN_MATCH; lia).
      rewrite Hi. exact WGi. }
    assert (SDu : SDI ws hs u1) by (apply SDI_set_ss_la; [exact SDi | lia | unfold MIN_MATCH; lia | unfold MIN_MATCH; lia | lia]).
    assert (LQu : ds_level u1 <> 0 -> Q /\ B = 0).
    { intros N. apply LQ. rewrite <- (sdf_level _ _ Fi). exact N. }
    destruct (fw_rel Q B ws hs u1 u2 DXu HCu WGu SDu B0 LQu) as (DXf & HCf & WGf & SDf & SFf & SLf).
    assert (LQf : ds_level (fill_window u1) <> 0 -> Q /\ B = 0) by (rewrite (sdf_level _ _ SFf); exact LQu).
    destruct (IH Q B ws hs _ _ DXf HCf WGf SDf B0 LQf SLf) as (DXr & HCr & WGr & SDr & SFr & SLr).
    refine (conj DXr (conj HCr (conj WGr (conj SDr (conj _ SLr))))).
    rewrite SFr, SFf. exact Fi.
Qed.
