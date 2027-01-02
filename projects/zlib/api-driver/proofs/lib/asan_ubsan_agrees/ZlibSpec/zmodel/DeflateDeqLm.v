(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits DeflateDeqLz DeflateDeqLz2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

#[global] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lm_cmpk_rel : forall k w1 w2 scan mtch K,
  agree 0 K w1 w2 -> 0 <= mtch -> 0 <= scan -> scan + Z.of_nat k < K -> mtch + Z.of_nat k < K ->
  lm_cmpk k w2 scan mtch = lm_cmpk k w1 scan mtch
  /\ (let '(scan', mtch', ok) := lm_cmpk k w1 scan mtch in
      scan <= scan' <= scan + Z.of_nat k /\ mtch' - mtch = scan' - scan /\ (ok = true -> scan' = scan + Z.of_nat k)).
Proof.
  induction k as [|k IH]; intros w1 w2 scan mtch K A Hm Hs HKs HKm; cbn [lm_cmpk].
  - split; [reflexivity|]. lia.
  - rewrite Nat2Z.inj_succ in HKs, HKm.
    rewrite (A (scan + 1)), (A (mtch + 1)) by lia.
    destruct (arr_get w1 (scan + 1) =? arr_get w1 (mtch + 1)).
    + assert (B1 : 0 <= mtch + 1) by lia. assert (B2 : 0 <= scan + 1) by lia.
      assert (B3 : scan + 1 + Z.of_nat k < K) by lia. assert (B4 : mtch + 1 + Z.of_nat k < K) by lia.
      destruct (IH w1 w2 (scan + 1) (mtch + 1) K A B1 B2 B3 B4) as [E P].
      split; [exact E|]. destruct (lm_cmpk k w1 (scan + 1) (mtch + 1)) as [[sc mt] ok]. rewrite Nat2Z.inj_succ.
      destruct P as (P1 & P2 & P3). split; [lia|]. split; [lia|]. intros Hok. specialize (P3 Hok). lia.
    + split; [reflexivity|]. rewrite Nat2Z.inj_succ. split; [lia|]. split; [lia|]. intros; discriminate.
Qed.

Lemma lm_cmp_loop_rel : forall f w1 w2 scan mtch strend K,
  agree 0 K w1 w2 -> 0 <= mtch <= scan -> (exists m, 1 <= m /\ strend - scan = 8 * m) -> strend < K ->
  lm_cmp_loop f w2 scan mtch strend = lm_cmp_loop f w1 scan mtch strend
  /\ scan <= lm_cmp_loop f w1 scan mtch strend <= strend.
Proof.
  induction f as [|f IH]; intros w1 w2 scan mtch strend K A Hm [m [Hm0 Hmm]] HK; cbn [lm_cmp_loop].
  - split; [reflexivity | lia].
  - assert (B1 : 0 <= mtch) by lia. assert (B2 : 0 <= scan) by lia.
    assert (B3 : scan + Z.of_nat 8 < K) by (cbn; lia). assert (B4 : mtch + Z.of_nat 8 < K) by (cbn; lia).
    destruct (lm_cmpk_rel 8 w1 w2 scan mtch K A B1 B2 B3 B4) as [E P].
    rewrite E. destruct (lm_cmpk 8 w1 scan mtch) as [[sc mt] ok]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in P.
    destruct ok; cbn [andb].
    + destruct P as (P1 & P2 & P3). specialize (P3 eq_refl).
      destruct (Z.ltb_spec sc strend).
      * assert (B5 : 0 <= mt <= sc) by lia. assert (B6 : exists m', 1 <= m' /\ strend - sc = 8 * m') by (exists (m - 1); lia).
        destruct (IH w1 w2 sc mt strend K A B5 B6 HK) as [E' R']. split; [exact E' | lia].
      * split; [reflexivity | lia].
    + split; [reflexivity | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition wms (s : deflate_state) (o : option Z) : deflate_state :=
  match o with None => s | Some m => set_match_start s m end.

Lemma wms_fields : forall s o,
  ds_window (wms s o) = ds_window s /\ ds_prev (wms s o) = ds_prev s /\ ds_strstart (wms s o) = ds_strstart s
  /\ ds_w_mask (wms s o) = ds_w_mask s /\ ds_lookahead (wms s o) = ds_lookahead s
  /\ (forall m, set_match_start (wms s o) m = wms s (Some m)).
Proof. intros s [m|]; destruct s; cbn; repeat split; reflexivity. Qed.

Lemma set_match_start_relh : forall hb s1 s2 m, DRELh hb s1 s2 -> DRELh hb (set_match_start s1 m) (set_match_start s2 m).
Proof. intros hb s1 s2 m DR. ddst1 s1. ddst2 s2. drel_openS DR. dwred. drel_close. all: intros _; reflexivity. Qed.

Lemma wms_relh : forall hb s1 s2 o, DRELh hb s1 s2 -> DRELh hb (wms s1 o) (wms s2 o).
Proof. intros hb s1 s2 [m|] DR; cbn; [apply set_match_start_relh; exact DR | exact DR]. Qed.

Section LM.
  Variables (s1 s2 : deflate_state) (Ins : Z -> Prop) (ws hb K lim : Z).
  Hypothesis AW : agree 0 K (ds_window s1) (ds_window s2).
  Hypothesis HK : ds_strstart s1 + MAX_MATCH < K.
  Hypothesis Hstr : 0 <= ds_strstart s1.
  Hypothesis PA : prev_agree Ins (ds_strstart s1 + hb) ws (ds_prev s1) (ds_prev s2).
  Hypothesis HC : hc_inv Ins (ds_strstart s1 + hb) ws (ds_head s1) (ds_prev s1) (ds_hash_size s1).
  Hypothesis Hhb : hb <= 1.
  Hypothesis Hwm : ds_w_mask s1 = ws - 1.
  Hypothesis POW : exists k, 0 <= k /\ ws = 2 ^ k.
  Hypothesis Hlim0 : 0 <= lim.
  Hypothesis Hlim : ds_strstart s1 + hb - ws <= lim.
  (* [comment removed for export] *)
  Hypothesis Es : ds_strstart s2 = ds_strstart s1.
  Hypothesis Ewm : ds_w_mask s2 = ds_w_mask s1.

  Lemma land_cur : forall c, Z.land c (ws - 1) = c mod ws.
  Proof. intros c. destruct POW as (k & Hk & ->). apply land_mask_mod. exact Hk. Qed.

  Lemma lm_body_rel : forall o cur cl bl nm se1 se,
    Ins cur -> 1 <= cur /\ ds_strstart s1 + hb - ws < cur -> 0 <= bl <= MAX_MATCH ->
    let '(t1, bl1, a1, b1, c1, l1, k1) := longest_match_body (wms s1 o) cur cl bl nm lim se1 se in
    let '(t2, bl2, a2, b2, c2, l2, k2) := longest_match_body (wms s2 o) cur cl bl nm lim se1 se in
    exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ bl2 = bl1 /\ a2 = a1 /\ b2 = b1 /\ c2 = c1 /\ l2 = l1 /\ k2 = k1
      /\ 0 <= bl1 <= MAX_MATCH /\ ((o' = o /\ bl1 = bl) \/ (o' = Some cur /\ bl < bl1))
      /\ (k1 = true -> Ins c1 /\ lim < c1).
  Proof.
    intros o cur cl bl nm se1 se Hcur Hlc Hbl.
    pose proof (wms_fields s1 o) as (W1 & P1 & S1 & M1 & L1 & U1). pose proof (wms_fields s2 o) as (W2 & P2 & S2 & M2 & L2 & U2).
    pose proof (proj1 HC cur Hcur) as Rcur. unfold MAX_MATCH in *.
    unfold longest_match_body. unfold MAX_MATCH. cbv zeta. rewrite !W1, !S1, !W2, !S2, !Es.
    rewrite !(AW (cur + bl)), !(AW (cur + bl - 1)), !(AW cur), !(AW (ds_strstart s1)), !(AW (cur + 1)), !(AW (ds_strstart s1 + 1)) by lia.
    (* [comment removed for export] *)
    assert (CHAIN : forall (o2 : option Z) (bl2 a2 b2 : Z), 0 <= bl2 <= 258 -> ((o2 = o /\ bl2 = bl) \/ (o2 = Some cur /\ bl < bl2)) ->
      let '(t1, bl1, a1, b1, c1, l1, k1) :=
        (let cur_match := arr_get (ds_prev (wms s1 o2)) (Z.land cur (ds_w_mask (wms s1 o2))) in
         if lim <? cur_match
         then let chain_length := wrap32 (cl - 1) in
              if negb (chain_length =? 0) then (wms s1 o2, bl2, a2, b2, cur_match, chain_length, true)
              else (wms s1 o2, bl2, a2, b2, cur_match, chain_length, false)
         else (wms s1 o2, bl2, a2, b2, cur_match, cl, false)) in
      let '(t2, bl2', a2', b2', c2, l2, k2) :=
        (let cur_match := arr_get (ds_prev (wms s2 o2)) (Z.land cur (ds_w_mask (wms s2 o2))) in
         if lim <? cur_match
         then let chain_length := wrap32 (cl - 1) in
              if negb (chain_length =? 0) then (wms s2 o2, bl2, a2, b2, cur_match, chain_length, true)
              else (wms s2 o2, bl2, a2, b2, cur_match, chain_length, false)
         else (wms s2 o2, bl2, a2, b2, cur_match, cl, false)) in
      exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ bl2' = bl1 /\ a2' = a1 /\ b2' = b1 /\ c2 = c1 /\ l2 = l1 /\ k2 = k1
        /\ 0 <= bl1 <= 258 /\ ((o' = o /\ bl1 = bl) \/ (o' = Some cur /\ bl < bl1))
        /\ (k1 = true -> Ins c1 /\ lim < c1)).
    { intros o2 bl2 a2 b2 Hbl2 Ho2.
      pose proof (wms_fields s1 o2) as (_ & Q1 & _ & N1 & _). pose proof (wms_fields s2 o2) as (_ & Q2 & _ & N2 & _).
      cbv zeta. rewrite Q1, Q2, N1, N2, Ewm, Hwm. rewrite land_cur. rewrite (PA cur Hcur) by lia.
      set (cur' := arr_get (ds_prev s1) (cur mod ws)).
      assert (Hc' : cur' = 0 \/ Ins cur') by (subst cur'; apply (proj2 (proj2 HC)); [exact Hcur | lia]).
      destruct (Z.ltb_spec lim cur') as [LT|GE].
      - destruct (negb (wrap32 (cl - 1) =? 0)); exists o2; repeat (split; [reflexivity|]); (split; [exact Hbl2|]); (split; [exact Ho2|]);
          intros _; (split; [destruct Hc' as [Z0|I]; [exfalso; lia | exact I] | exact LT]).
      - exists o2; repeat (split; [reflexivity|]); split; [exact Hbl2|]; split; [exact Ho2 | intros; discriminate]. }
    destruct (negb (arr_get (ds_window s1) (cur + bl) =? se) || negb (arr_get (ds_window s1) (cur + bl - 1) =? se1)
              || negb (arr_get (ds_window s1) cur =? arr_get (ds_window s1) (ds_strstart s1))
              || negb (arr_get (ds_window s1) (cur + 1) =? arr_get (ds_window s1) (ds_strstart s1 + 1))) eqn:C4.
    - cbv beta iota zeta. apply CHAIN; [lia | left; split; reflexivity].
    - destruct (lm_cmp_loop_rel 33 (ds_window s1) (ds_window s2) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258) K AW
                  ltac:(lia) ltac:(exists 32; lia) ltac:(lia)) as [EL RL].
      rewrite EL. set (sc := lm_cmp_loop 33 (ds_window s1) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)) in *.
      destruct (Z.ltb_spec bl (258 - (ds_strstart s1 + 258 - sc))) as [Better|NotBetter].
      + rewrite !U1, !U2.
        destruct (Z.leb_spec nm (258 - (ds_strstart s1 + 258 - sc))) as [Nice|NotNice].
        * cbv beta iota zeta. exists (Some cur). repeat (split; [reflexivity|]). split; [lia|]. split; [right; split; [reflexivity | lia] | intros; discriminate].
        * rewrite !(AW (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - sc)) - 1)), !(AW (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - sc)))) by lia.
          cbv beta iota zeta. apply CHAIN; [lia | right; split; [reflexivity | lia]].
      + cbv beta iota zeta. apply CHAIN; [lia | left; split; reflexivity].
  Qed.

  Lemma lm_loop_rel : forall f o cur cl bl nm se1 se,
    Ins cur -> 1 <= cur /\ ds_strstart s1 + hb - ws < cur -> 0 <= bl <= MAX_MATCH ->
    let '(t1, b1) := longest_match_loop f (wms s1 o) cur cl bl nm lim se1 se in
    let '(t2, b2) := longest_match_loop f (wms s2 o) cur cl bl nm lim se1 se in
    exists o', t1 = wms s1 o' /\ t2 = wms s2 o' /\ b2 = b1 /\ 0 <= b1 <= MAX_MATCH
      /\ ((o' = o /\ b1 = bl) \/ (exists c, o' = Some c /\ bl < b1)).
  Proof.
    induction f as [|f IH]; intros o cur cl bl nm se1 se Hcur Hlc Hbl; cbn [longest_match_loop].
    - exists o. repeat (split; [reflexivity|]). split; [exact Hbl|]. left; split; reflexivity.
    - pose proof (lm_body_rel o cur cl bl nm se1 se Hcur Hlc Hbl) as B.
      destruct (longest_match_body (wms s1 o) cur cl bl nm lim se1 se) as [[[[[[t1 bl1] a1] b1] c1] l1] k1].
      destruct (longest_match_body (wms s2 o) cur cl bl nm lim se1 se) as [[[[[[t2 bl2] a2] b2] c2] l2] k2].
      destruct B as (o1 & -> & -> & -> & -> & -> & -> & -> & -> & Hbl1 & Ho1 & Hk).
      destruct k1.
      + destruct (Hk eq_refl) as [I1 L1].
        pose proof (IH o1 c1 l1 bl1 nm a1 b1 I1 ltac:(lia) Hbl1) as R.
        destruct (longest_match_loop f (wms s1 o1) c1 l1 bl1 nm lim a1 b1) as [u1 r1].
        destruct (longest_match_loop f (wms s2 o1) c1 l1 bl1 nm lim a1 b1) as [u2 r2].
        destruct R as (o' & E1 & E2 & E3 & R1 & R2). exists o'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact R1|].
        destruct R2 as [[-> ->]|[c [-> Hlt]]].
        * destruct Ho1 as [[-> ->]|[-> Hlt]]; [left; split; reflexivity | right; exists cur; split; [reflexivity | exact Hlt]].
        * right. exists c. split; [reflexivity|]. destruct Ho1 as [[_ ->]|[_ Hlt']]; lia.
      + exists o1. repeat (split; [reflexivity|]). split; [exact Hbl1|].
        destruct Ho1 as [[-> ->]|[-> Hlt]]; [left; split; reflexivity | right; exists cur; split; [reflexivity | exact Hlt]].
  Qed.
End LM.

Lemma DRELh_wmask : forall hb s1 s2, DRELh hb s1 s2 -> ds_w_mask s2 = ds_w_mask s1.
Proof. intros hb s1 s2 [C _]. unfold dcoreq in C. congruence. Qed.

Theorem longest_match_rel : forall ws hs hb s1 s2 cur Ins,
  DRELh hb s1 s2 -> HCF ws hs s1 -> hb <= 1 ->
  ds_strstart s1 + MAX_MATCH < ds_high_water s1 -> 0 <= ds_strstart s1 -> 0 <= ds_lookahead s1 -> 0 <= ds_prev_length s1 <= MAX_MATCH ->
  cur <> 0 -> ds_strstart s1 - cur <= ds_w_size s1 - MIN_LOOKAHEAD ->
  hc_inv Ins (ds_strstart s1 + hb) ws (ds_head s1) (ds_prev s1) hs -> prev_agree Ins (ds_strstart s1 + hb) ws (ds_prev s1) (ds_prev s2) -> Ins cur ->
  let r1 := longest_match s1 cur in let r2 := longest_match s2 cur in
  snd r2 = snd r1 /\ DRELh hb (fst r1) (fst r2)
  /\ (MIN_MATCH <= snd r1 -> ds_match_start (fst r2) = ds_match_start (fst r1))
  /\ (exists o, fst r1 = wms s1 o /\ fst r2 = wms s2 o) /\ 0 <= snd r1 <= MAX_MATCH
  /\ Z.min (ds_prev_length s1) (ds_lookahead s1) <= snd r1 <= ds_lookahead s1.
Proof.
  intros ws hs hb s1 s2 cur Ins DR CF Hhb HK Hstr Hlook Hpl Hc0 Hdist HC PA Icur.
  destruct CF as [Cws POW Cwm Cpl Chs Chsr Chm Chl].
  pose proof DR as (_ & MS & _ & _ & _ & WIN & _ & _ & _ & _ & _ & PRV). rewrite <- Chs in HC.
  pose proof (proj1 HC cur Icur) as Rcur.
  cbv zeta. unfold longest_match. dreq DR. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  rewrite !(WIN (ds_strstart s1 + ds_prev_length s1 - 1)), !(WIN (ds_strstart s1 + ds_prev_length s1)) by lia.
  rewrite Cws in Hdist |- *.
  set (lim := if ws - (258 + 3 + 1) <? ds_strstart s1 then ds_strstart s1 - (ws - (258 + 3 + 1)) else NIL).
  assert (Hlim : 0 <= lim /\ ds_strstart s1 + hb - ws <= lim) by (subst lim; unfold NIL; destruct (Z.ltb_spec (ws - (258 + 3 + 1)) (ds_strstart s1)); lia).
  clearbody lim.
  set (cl := if ds_good_match s1 <=? ds_prev_length s1 then Z.shiftr (ds_max_chain_length s1) 2 else ds_max_chain_length s1).
  set (nm := if ds_lookahead s1 <? ds_nice_match s1 then ds_lookahead s1 else ds_nice_match s1).
  pose proof (lm_loop_rel s1 s2 Ins ws hb (ds_high_water s1) lim WIN ltac:(unfold MAX_MATCH; lia) Hstr PA HC Hhb Cwm POW (proj1 Hlim) (proj2 Hlim) (proj1 (DRELh_eq _ _ _ DR)) (DRELh_wmask _ _ _ DR)
                (lm_fuel cl) None cur cl (ds_prev_length s1) nm
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1 - 1)) (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1))
                Icur ltac:(lia) ltac:(unfold MAX_MATCH; lia)) as R.
  cbn [wms] in R.
  rewrite !lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel cl) s1 cur cl (ds_prev_length s1) nm lim _ _) as [t1 b1].
  destruct (longest_match_loop (lm_fuel cl) s2 cur cl (ds_prev_length s1) nm lim _ _) as [t2 b2].
  destruct R as (o & -> & -> & -> & Rb & Ro). unfold MAX_MATCH in Rb.
  pose proof (wms_fields s1 o) as (_ & _ & _ & _ & L1 & _). pose proof (wms_fields s2 o) as (_ & _ & _ & _ & L2 & _). rewrite L1, L2.
  replace (ds_lookahead s2) with (ds_lookahead s1) by (symmetry; apply (DRELh_eq _ _ _ DR)).
  assert (MSo : 3 <= (if b1 <=? ds_lookahead s1 then b1 else ds_lookahead s1) -> ds_match_start (wms s2 o) = ds_match_start (wms s1 o)).
  { intros H3. destruct Ro as [[-> ->]|[c [-> _]]]; cbn; [| destruct s1, s2; reflexivity].
    apply MS. right. destruct (Z.leb_spec (ds_prev_length s1) (ds_lookahead s1)); lia. }
  destruct (Z.leb_spec b1 (ds_lookahead s1)); cbn [fst snd].
  - split; [reflexivity|]. split; [apply wms_relh; exact DR|]. split; [exact MSo|]. split; [exists o; split; reflexivity |].
    split; [lia|]. destruct Ro as [[_ ->]|[c [_ Hlt]]]; lia.
  - split; [reflexivity|]. split; [apply wms_relh; exact DR|]. split; [exact MSo|]. split; [exists o; split; reflexivity |].
    split; [lia|]. lia.
Qed.

