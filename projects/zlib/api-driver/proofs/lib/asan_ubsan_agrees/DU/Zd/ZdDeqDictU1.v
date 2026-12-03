(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 1 of 5 (model level, no machine walks).
   setdict runs fill_window and its own insert loops at ANY level, while DREL relates the hash chains only at level <> 0
   and HZ keeps them at level 0 with a pending slide (offset matches * w_size). So these files carry the twin relation
   without its level-conditional hash clause (DRELx) and the hash clause at an explicit offset B (HCB), carried when the
   DEQs at entry gives it.
   Part 1: DRELx / HCB, fill_window's slide (fwb_slide_rel), hash_ins over DRELx (hash_ins_x) and over the hash clause
   with NO 65536 cap on its bound (hash_ins_hcw: with a pending slide the bound is strstart + w_size, which passes 65536
   when w_size = 32768), fill_window_insert (fwi_rel_q). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(*                (      G12,     speed fix; statements unchanged): a tuple equation after injection, component by
   component (f_equal2 pair), each leaf closed by an injected equation or reflexivity, congruence only as a fallback
   (was: congruence over the 45 components of dcoreq with the whole context, up to 12.7 s) *)
Local Ltac tuple_close :=
  repeat (match goal with |- (_, _) = (_, _) => apply (f_equal2 (@pair _ _)) end);
  first [reflexivity | assumption | (symmetry; assumption) | congruence].

(** DRELh without its hash clause *)
Definition DRELx (s1 s2 : deflate_state) : Prop :=
  dcoreq s2 = dcoreq s1
  /\ (MIN_MATCH <= ds_match_length s1 \/ MIN_MATCH <= ds_prev_length s1 -> ds_match_start s2 = ds_match_start s1)
  /\ (MIN_MATCH <= ds_prev_length s1 -> ds_prev_match s2 = ds_prev_match s1)
  /\ (arr_len (ds_window s2) = arr_len (ds_window s1) /\ arr_len (ds_prev s2) = arr_len (ds_prev s1)
      /\ arr_len (ds_head s2) = arr_len (ds_head s1) /\ arr_len (ds_pending_buf s2) = arr_len (ds_pending_buf s1)
      /\ arr_len (ds_dyn_ltree_fc s2) = arr_len (ds_dyn_ltree_fc s1) /\ arr_len (ds_dyn_ltree_dl s2) = arr_len (ds_dyn_ltree_dl s1)
      /\ arr_len (ds_dyn_dtree_fc s2) = arr_len (ds_dyn_dtree_fc s1) /\ arr_len (ds_dyn_dtree_dl s2) = arr_len (ds_dyn_dtree_dl s1)
      /\ arr_len (ds_bl_tree_fc s2) = arr_len (ds_bl_tree_fc s1) /\ arr_len (ds_bl_tree_dl s2) = arr_len (ds_bl_tree_dl s1)
      /\ arr_len (ds_bl_count s2) = arr_len (ds_bl_count s1) /\ arr_len (ds_heap s2) = arr_len (ds_heap s1)
      /\ arr_len (ds_depth s2) = arr_len (ds_depth s1))
  /\ agree 0 (ds_hash_size s1) (ds_head s1) (ds_head s2)
  /\ agree 0 (ds_high_water s1) (ds_window s1) (ds_window s2)
  /\ agree (ds_pending_out s1) (ds_pending_out s1 + ds_pending s1) (ds_pending_buf s1) (ds_pending_buf s2)
  /\ agree (ds_lit_bufsize s1) (ds_lit_bufsize s1 + ds_sym_next s1) (ds_pending_buf s1) (ds_pending_buf s2)
  /\ agree 0 L_CODES (ds_dyn_ltree_fc s1) (ds_dyn_ltree_fc s2)
  /\ agree 0 D_CODES (ds_dyn_dtree_fc s1) (ds_dyn_dtree_fc s2)
  /\ agree 0 BL_CODES (ds_bl_tree_fc s1) (ds_bl_tree_fc s2).

(** the hash clause at offset B, at any level *)
Definition HCB (B : Z) (s1 s2 : deflate_state) : Prop :=
  exists Ins, hc_inv Ins (ds_strstart s1 + B) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
              /\ prev_agree Ins (ds_strstart s1 + B) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

Lemma DRELx_of : forall hb s1 s2, DRELh hb s1 s2 -> DRELx s1 s2.
Proof.
  intros hb s1 s2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB & _).
  exact (conj C (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
Qed.

Lemma DRELh_of_x : forall hb s1 s2, DRELx s1 s2 -> (ds_level s1 <> 0 -> HCB hb s1 s2) -> DRELh hb s1 s2.
Proof.
  intros hb s1 s2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) H.
  exact (conj C (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD (conj FB H))))))))))).
Qed.

Lemma HCB_of_DRELh : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s1 <> 0 -> HCB hb s1 s2.
Proof. intros hb s1 s2 DR N. destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR). exact (PR N). Qed.

(** the slide's window copy: the source [ws, ws + n) lies under the WAG bound *)
Lemma agree_slide_win : forall (w1 w2 : arr) Kw K' ws n, agree 0 Kw w1 w2 -> arr_len w2 = arr_len w1 -> 0 <= ws ->
  ws + n <= Kw -> K' <= Kw -> agree 0 K' (arr_blit w1 0 w1 ws n) (arr_blit w2 0 w2 ws n).
Proof.
  intros w1 w2 Kw K' ws n AG Lw Hws Hn HK i Hi. rewrite !arr_get_blit. unfold arr_inb. rewrite Lw.
  destruct ((0 <=? i) && (i <? 0 + Z.max 0 n) && ((0 <=? i) && (i <? arr_len w1))) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 _]. apply andb_true_iff in E1. destruct E1 as [_ E1]. apply Z.ltb_lt in E1.
    apply AG. lia.
  - apply AG. lia.
Qed.

(** ** fill_window_body, cut at the slide *)
Definition fwb_slide (s : deflate_state) (wsize more : Z) : deflate_state :=
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
  let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
  let s := set_strstart s (ds_strstart s - wsize) in
  let s := set_block_start s (ds_block_start s - wsize) in
  let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
  slide_hash s.

Definition fwb_read (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    let s := set_lookahead s (ds_lookahead s + n) in
    let s :=
      if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str
      else s in
    (s, false).

Lemma fwb_eq : forall s w, fill_window_body s w =
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  if Z.leb (w + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then fwb_read (fwb_slide s w more) (wrap32 (more + w))
  else fwb_read s more.
Proof.
  intros s w. unfold fill_window_body, fwb_read, fwb_slide. cbv zeta.
  destruct (Z.leb (w + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)); reflexivity.
Qed.

(** the slide keeps DRELx and WAG; it moves the hash clause down with strstart *)
Lemma fwb_slide_rel : forall B s1 s2 w,
  DRELx s1 s2 -> WAG s1 s2 -> w = ds_w_size s1 -> 512 <= w <= 32768 ->
  ds_window_size s1 = 2 * w -> 0 <= ds_lookahead s1 -> ds_strstart s1 + ds_lookahead s1 <= 2 * w ->
  w + (w - MIN_LOOKAHEAD) <= ds_strstart s1 -> 0 <= ds_hash_size s1 <= arr_len (ds_head s1) ->
  arr_len (ds_prev s1) = w ->
  let more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1) in
  DRELx (fwb_slide s1 w more) (fwb_slide s2 w more) /\ WAG (fwb_slide s1 w more) (fwb_slide s2 w more)
  /\ (HCB B s1 s2 -> 0 <= B -> ds_strstart s1 + B <= 65536 + w -> HCB B (fwb_slide s1 w more) (fwb_slide s2 w more)).
Proof.
  intros B s1 s2 w DX WG Ew Hw Wsz La Sl Ss Hs Lp more. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss.
  pose proof DX as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  destruct L as (Lw & Lpp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  assert (Emore : more = 2 * w - ds_lookahead s1 - ds_strstart s1)
    by (unfold more; rewrite Wsz; apply wrap32_id; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss; lia).
  assert (En : wrap32 (w - more) = ds_strstart s1 + ds_lookahead s1 - w)
    by (rewrite Emore, wrap32_id by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss; lia); lia).
  unfold fwb_slide. cbv zeta. rewrite !slide_hash_eq. pj.
  replace (ds_strstart s2) with (ds_strstart s1) by congruence.
  replace (ds_insert s2) with (ds_insert s1) by congruence.
  replace (ds_w_size s2) with (ds_w_size s1) by congruence.
  replace (ds_hash_size s2) with (ds_hash_size s1) by congruence.
  replace (ds_block_start s2) with (ds_block_start s1) by congruence.
  rewrite En. try rewrite <- Ew.
  assert (Kw : ds_strstart s1 + ds_lookahead s1 <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) by lia.
  destruct (ds_strstart s1 - w <? ds_insert s1) eqn:EI; pj.
  all: try replace (ds_w_size s2) with (ds_w_size s1) by congruence;
       try replace (ds_hash_size s2) with (ds_hash_size s1) by congruence;
       try replace (ds_strstart s2) with (ds_strstart s1) by congruence;
       try replace (ds_insert s2) with (ds_insert s1) by congruence.
  all: split; [| split].
  (* DRELx *)
  1, 4: unfold DRELx, dcoreq; pj;
        refine (conj _ (conj _ (conj PM (conj _ (conj _ (conj _ (conj PB (conj SB (conj FL (conj FD FB))))))))));
        [ injection C; intros; tuple_close
        | intros X; rewrite (MS X); reflexivity
        | rewrite !slide_hash_loop_len, !arr_len_blit2;
          exact (conj Lw (conj Lpp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf (conj Lbd (conj Lbc (conj Lhp Ldp))))))))))))
        | apply slide_hash_loop_agree; [rewrite Z2Nat.id; lia | lia | exact Lh | exact HD]
        | eapply agree_slide_win; [exact WG | exact Lw | lia | lia | lia] ].
  (* WAG *)
  1, 3: unfold WAG; pj; eapply agree_slide_win; [exact WG | exact Lw | lia | lia | lia].
  (* HCB *)
  all: intros (Ins & HC & PA) B0 Bnd; unfold HCB; pj; try rewrite <- Ew; exists (fun p => Ins (p + w) /\ 0 < p);
       rewrite <- Ew in HC, PA; split;
       [ replace (ds_strstart s1 - w + B) with (ds_strstart s1 + B - w) by lia;
         apply hc_inv_slide'; [exact HC | lia | lia | lia | lia | lia]
       | replace (ds_strstart s1 - w + B) with (ds_strstart s1 + B - w) by lia;
         apply slide_hash_loop_prev_agree; [rewrite Z2Nat.id; lia | lia | exact Lp | lia | exact PA] ].
Qed.

(** ** hash_ins and fill_window_insert over DRELx and the hash clause at offset B *)

(** ** hash_ins without DRELh: the relation part (DRELx) and the hash clause at explicit bounds, with no 65536 cap on
    the bound (only on the position): deflate_stored's pending slide (matches 1 at level 0) keeps the clause at
    strstart + w_size, which passes 65536 when w_size = 32768 and strstart > w_size *)
Lemma hash_ins_x : forall s1 s2 p, DRELx s1 s2 ->
  arr_get (ds_window s2) (p + (MIN_MATCH - 1)) = arr_get (ds_window s1) (p + (MIN_MATCH - 1)) ->
  update_hash s2 (ds_ins_h s2) (arr_get (ds_window s2) (p + (MIN_MATCH - 1)))
    = update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))
  /\ DRELx (hash_ins s1 p) (hash_ins s2 p).
Proof.
  intros s1 s2 p DX EW.
  pose proof DX as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  assert (Eh : update_hash s2 (ds_ins_h s2) (arr_get (ds_window s2) (p + (MIN_MATCH - 1)))
             = update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))).
  { unfold update_hash. rewrite EW.
    replace (ds_ins_h s2) with (ds_ins_h s1) by congruence.
    replace (ds_hash_shift s2) with (ds_hash_shift s1) by congruence.
    replace (ds_hash_mask s2) with (ds_hash_mask s1) by congruence. reflexivity. }
  split; [exact Eh|].
  unfold hash_ins. cbv zeta. rewrite Eh.
  destruct L as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  unfold DRELx. unfold dcoreq in C |- *. pj.
  refine (conj _ (conj MS (conj PM (conj _ (conj _ (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
  - injection C; intros; tuple_close.
  - rewrite !arr_len_set.
    exact (conj Lw (conj Lp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))).
  - apply agree_set; [exact HD | exact Lh].
Qed.

Lemma DRELx_set_insert : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_insert s1 v) (set_insert s2 v).
Proof.
  intros s1 s2 v (C & R). unfold DRELx, dcoreq in *. pj.
  split; [injection C; intros; tuple_close | exact R].
Qed.

Lemma HCF_hash_ins : forall ws hs s p, HCF ws hs s -> HCF ws hs (hash_ins s p).
Proof.
  intros ws hs s p [A1 A2 A3 A4 A5 A6 A7 A8]. unfold hash_ins. cbv zeta.
  constructor; pj; rewrite ?arr_len_set; assumption.
Qed.

Lemma land_wmask_mod : forall p ws, 0 <= p -> (exists k, 0 <= k /\ ws = 2 ^ k) -> Z.land p (ws - 1) = p mod ws.
Proof.
  intros p ws Hp (k & Hk & ->).
  replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
  apply Z.land_ones. exact Hk.
Qed.

Lemma hash_ins_hcw : forall ws hs s1 s2 p Ins X X',
  DRELx s1 s2 -> HCF ws hs s1 ->
  arr_get (ds_window s2) (p + (MIN_MATCH - 1)) = arr_get (ds_window s1) (p + (MIN_MATCH - 1)) ->
  0 <= p < 65536 -> p < X' -> X <= X' ->
  hc_inv Ins X ws (ds_head s1) (ds_prev s1) hs -> prev_agree Ins X ws (ds_prev s1) (ds_prev s2) ->
  hc_inv (fun q => Ins q \/ q = p) X' ws (ds_head (hash_ins s1 p)) (ds_prev (hash_ins s1 p)) hs
  /\ prev_agree (fun q => Ins q \/ q = p) X' ws (ds_prev (hash_ins s1 p)) (ds_prev (hash_ins s2 p)).
Proof.
  intros ws hs s1 s2 p Ins X X' DX HF EW Hp HpX HX HC PA.
  destruct (hash_ins_x s1 s2 p DX EW) as (Eh & _).
  pose proof DX as (C & _ & _ & L & HD & _).
  destruct L as (_ & Lp & Lh & _).
  pose proof C as C'. unfold dcoreq in C'. injection C'; intros.
  destruct HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  assert (Hws0 : 0 < ws) by (destruct Hpow as (k & Hk & ->); apply Z.pow_pos_nonneg; lia).
  assert (Ewm2 : ds_w_mask s2 = ds_w_mask s1) by congruence.
  unfold hash_ins. cbv zeta. pj. rewrite Eh, Ewm2, Hwm, (land_wmask_mod p ws ltac:(lia) Hpow).
  set (h := update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (p + (MIN_MATCH - 1)))) in *.
  assert (Hh : 0 <= h < hs) by (apply update_hash_lt; [exact Hhm | exact Hhsr]).
  pose proof (Z.mod_pos_bound p ws Hws0) as Pm.
  split.
  - apply (hc_inv_insert Ins X X' ws (ds_head s1) (ds_prev s1) hs h p HC HX ltac:(lia) Hh
             (wrap16_id_small p Hp) ltac:(lia) ltac:(lia)).
  - intros q Iq Hq. rewrite !arr_get_set.
    assert (I1 : arr_inb (ds_prev s1) (p mod ws) = true)
      by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    assert (I2 : arr_inb (ds_prev s2) (p mod ws) = true)
      by (unfold arr_inb; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    rewrite I1, I2, !andb_true_r.
    destruct (p mod ws =? q mod ws) eqn:E.
    + apply HD. lia.
    + destruct Iq as [Iq | Eq]; [| subst q; rewrite Z.eqb_refl in E; discriminate].
      apply PA; [exact Iq | lia].
Qed.

(** fill_window_insert keeps DRELx, WAG, and the hash clause at offset B whenever it is carried (Q) *)
Lemma fwi_rel_q : forall f (Q : Prop) B ws hs s1 s2 str,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> HCF ws hs s1 -> 0 <= B -> ds_strstart s1 <= 65536 ->
  0 <= ds_insert s1 <= ds_strstart s1 -> str = ds_strstart s1 - ds_insert s1 ->
  (ds_insert s1 <> 0 -> 3 <= ds_lookahead s1 + ds_insert s1) ->
  let r1 := fill_window_insert f s1 str in let r2 := fill_window_insert f s2 str in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ HCF ws hs r1
  /\ ds_strstart r1 = ds_strstart s1 /\ ds_lookahead r1 = ds_lookahead s1
  /\ ds_high_water r1 = ds_high_water s1 /\ ds_window r1 = ds_window s1 /\ 0 <= ds_insert r1 <= ds_insert s1.
Proof.
  induction f as [| f IH]; intros Q B ws hs s1 s2 str DX HC WG HF B0 SB IR Estr IL r1 r2.
  - subst r1 r2. cbn [fill_window_insert]. refine (conj DX (conj HC (conj WG (conj HF _)))).
    split; [lia | split; [lia | split; [lia | split; [reflexivity | lia]]]].
  - subst r1 r2. rewrite !fwi_step_eq.
    pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
    replace (ds_insert s2) with (ds_insert s1) by congruence.
    destruct (negb (ds_insert s1 =? 0)) eqn:NZ.
    2:{ refine (conj DX (conj HC (conj WG (conj HF _)))).
        split; [lia | split; [lia | split; [lia | split; [reflexivity | lia]]]]. }
    apply negb_true_iff, Z.eqb_neq in NZ. specialize (IL NZ).
    assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1)))
      by (apply WG; unfold MIN_MATCH; lia).
    destruct (hash_ins_x s1 s2 str DX EW) as (_ & DX3).
    cbv zeta.
    set (s3 := hash_ins s1 str) in *. set (t3 := hash_ins s2 str) in *.
    assert (HC3 : Q -> HCB B s3 t3).
    { intros q. destruct (HC q) as (Ins & HCi & PA).
      pose proof HF as [Hws _ _ _ Hhs _ _ _]. rewrite Hws, Hhs in HCi. rewrite Hws in PA.
      destruct (hash_ins_hcw ws hs s1 s2 str Ins (ds_strstart s1 + B) (ds_strstart s1 + B) DX HF EW
                  ltac:(lia) ltac:(lia) ltac:(lia) HCi PA) as (HCi' & PA').
      exists (fun q => Ins q \/ q = str). unfold s3, t3.
      change (ds_strstart (hash_ins s1 str)) with (ds_strstart s1).
      change (ds_w_size (hash_ins s1 str)) with (ds_w_size s1).
      change (ds_hash_size (hash_ins s1 str)) with (ds_hash_size s1).
      rewrite Hws, Hhs. split; assumption. }
    assert (WG3 : WAG s3 t3) by exact WG.
    assert (HF3 : HCF ws hs s3) by exact (HCF_hash_ins ws hs s1 str HF).
    set (s4 := set_insert s3 (ds_insert s3 - 1)). set (t4 := set_insert t3 (ds_insert t3 - 1)).
    pose proof (proj1 DX3) as C3. unfold dcoreq in C3. injection C3; intros.
    assert (EI : ds_insert t3 = ds_insert s3) by congruence.
    assert (DX4 : DRELx s4 t4) by (unfold s4, t4; rewrite EI; apply DRELx_set_insert; exact DX3).
    pose proof (proj1 DX4) as C4. unfold dcoreq in C4. injection C4; intros.
    assert (HC4 : Q -> HCB B s4 t4) by exact HC3.
    assert (WG4 : WAG s4 t4) by exact WG3.
    assert (HF4 : HCF ws hs s4) by exact (HCF_set_insert _ _ _ _ HF3).
    assert (Sx4 : ds_strstart s4 = ds_strstart s1) by reflexivity.
    assert (Lx4 : ds_lookahead s4 = ds_lookahead s1) by reflexivity.
    assert (Hx4 : ds_high_water s4 = ds_high_water s1) by reflexivity.
    assert (Wx4 : ds_window s4 = ds_window s1) by reflexivity.
    assert (Ix4 : ds_insert s4 = ds_insert s1 - 1) by reflexivity.
    replace (ds_lookahead t4) with (ds_lookahead s4) by congruence.
    replace (ds_insert t4) with (ds_insert s4) by congruence.
    destruct (ds_lookahead s4 + ds_insert s4 <? MIN_MATCH) eqn:ST.
    + refine (conj DX4 (conj HC4 (conj WG4 (conj HF4 _)))).
      split; [lia | split; [lia | split; [lia | split; [congruence | lia]]]].
    + apply Z.ltb_ge in ST. unfold MIN_MATCH in ST.
      destruct (IH Q B ws hs s4 t4 (str + 1) DX4 HC4 WG4 HF4 B0 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(intros _; lia)) as (DXr & HCr & WGr & HFr & Sr & Lr & Hr & Wr & Ir).
      refine (conj DXr (conj HCr (conj WGr (conj HFr _)))).
      split; [lia | split; [lia | split; [lia | split; [congruence | lia]]]].
Qed.
