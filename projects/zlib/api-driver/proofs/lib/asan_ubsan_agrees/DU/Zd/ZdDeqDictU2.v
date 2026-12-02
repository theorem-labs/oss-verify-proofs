(*         (Part D unit E, cell E17,           ): DEQ_deflateSetDictionary, part 2 of 5. fill_window over DRELx, the
   hash clause at offset B (when carried) and WAG, with the single-state facts setdict keeps (SDI: sizes, ranges, the
   cell ranges, the input stream). No HWI and no fw_wf at entry: fw_rel needs only SDI and, at level <> 0, B = 0.
   Pieces: the read (fwb_read_rel), the slide's SDI, the body (fwb_body_rel), the loop (fwl_rel), the zero-fill
   (fwh_rel), fill_window (fw_rel). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1.
Import ListNotations.
Local Open Scope Z_scope.

(** ** read_buf into the window *)
Lemma arr_slice_0 : forall (a : arr) o, arr_slice a o 0 = [].
Proof. intros a o. unfold arr_slice. reflexivity. Qed.

Lemma arr_upd_nil : forall (a : arr) o, arr_upd a o [] = a.
Proof. intros a o. reflexivity. Qed.

Lemma read_buf_win : forall s off size, 0 <= size -> 0 <= cs_avail_in (ds_strm s) ->
  let n := Z.min size (cs_avail_in (ds_strm s)) in
  let r := read_buf s (RB_window off) size in
  snd r = n
  /\ ds_window (fst r) = arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
  /\ cs_input (ds_strm (fst r)) = cs_input (ds_strm s)
  /\ cs_next_in (ds_strm (fst r)) = cs_next_in (ds_strm s) + n
  /\ cs_avail_in (ds_strm (fst r)) = cs_avail_in (ds_strm s) - n
  /\ exists W st, fst r = set_strm (set_window s W) st.
Proof.
  intros s off size Hs Ha n r. subst r. unfold read_buf. cbv zeta.
  replace (if size <? cs_avail_in (ds_strm s) then size else cs_avail_in (ds_strm s)) with n
    by (unfold n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm s))); lia).
  destruct (Z.eqb_spec n 0) as [N0 | N0].
  - cbn [fst snd]. rewrite N0, arr_slice_0, arr_upd_nil.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    exists (ds_window s), (ds_strm s). destruct s; reflexivity.
  - cbv beta iota. cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      cbn [cs_input cs_next_in cs_avail_in cset_total_in cset_next_in cset_adler cset_avail_in];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); eexists; eexists; reflexivity.
Qed.

(** ** the single-state facts setdict keeps on its first state (with the stream setdict reads the dictionary from) *)
Record SDI (ws hs : Z) (s : deflate_state) : Prop := MkSDI {
  sd_hcf : HCF ws hs s;
  sd_ws : 512 <= ws <= 32768;
  sd_wsz : ds_window_size s = 2 * ws;
  sd_wl : arr_len (ds_window s) = 2 * ws;
  sd_ss : 0 <= ds_strstart s;
  sd_la : 0 <= ds_lookahead s;
  sd_sl : ds_strstart s + ds_lookahead s <= 2 * ws;
  sd_ins : 0 <= ds_insert s <= ds_strstart s;
  sd_hw : 0 <= ds_high_water s <= 2 * ws;
  sd_dc : dcells s;
  sd_ni : 0 <= cs_next_in (ds_strm s);
  sd_ai : 0 <= cs_avail_in (ds_strm s);
  sd_inl : cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) <= arr_len (cs_input (ds_strm s));
  sd_ib : forall i, 0 <= i < arr_len (cs_input (ds_strm s)) -> 0 <= arr_get (cs_input (ds_strm s)) i < 256 }.

(** the window cells after a read: the input's bytes *)
Lemma upd_slice_cells : forall (w inp : arr) off ni n, 0 <= off -> 0 <= ni -> 0 <= n ->
  (forall i, 0 <= i < arr_len w -> 0 <= arr_get w i < 256) ->
  (forall i, 0 <= i < arr_len inp -> 0 <= arr_get inp i < 256) -> ni + n <= arr_len inp ->
  forall i, 0 <= i < arr_len w -> 0 <= arr_get (arr_upd w off (arr_slice inp ni n)) i < 256.
Proof.
  intros w inp off ni n Ho Hni Hn WB IB Hl i Hi. rewrite (arr_get_upd _ _ _ _ 0).
  rewrite arr_slice_length, Z.max_r by lia.
  destruct ((off <=? i) && (i <? off + n) && arr_inb w i) eqn:E; [| exact (WB i Hi)].
  apply andb_true_iff in E. destruct E as [E _]. apply andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. apply IB. rewrite Z2Nat.id by lia. lia.
Qed.

(** ** SDI / HCF across setters that leave their fields alone *)
Definition sdi_key (s : deflate_state) :=
  (ds_w_size s, ds_w_mask s, ds_prev s, ds_hash_size s, ds_hash_mask s, ds_head s, ds_window_size s, ds_window s,
   ds_strstart s, ds_lookahead s, ds_insert s, ds_high_water s, ds_strm s).

Lemma SDI_by : forall ws hs s t, SDI ws hs s -> sdi_key t = sdi_key s -> SDI ws hs t.
Proof.
  intros ws hs s t [[A1 A2 A3 A4 A5 A6 A7 A8] B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13] E.
  unfold sdi_key in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13.
  unfold dcells in B9. constructor; [constructor| ..]; unfold dcells;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13; assumption.
Qed.

Lemma HCF_by : forall ws hs s t, HCF ws hs s -> ds_w_size t = ds_w_size s -> ds_w_mask t = ds_w_mask s ->
  arr_len (ds_prev t) = arr_len (ds_prev s) -> ds_hash_size t = ds_hash_size s -> ds_hash_mask t = ds_hash_mask s ->
  arr_len (ds_head t) = arr_len (ds_head s) -> HCF ws hs t.
Proof. intros ws hs s t [A1 A2 A3 A4 A5 A6 A7 A8] E1 E2 E3 E4 E5 E6. constructor; congruence. Qed.

(** the DRELx part of the core-only setters (the arrays and the scalars DRELx's ranges read stay) *)
Definition drdx (s : deflate_state) :=
  (ds_match_length s, ds_prev_length s, ds_hash_size s, ds_high_water s, ds_pending_out s, ds_pending s,
   ds_lit_bufsize s, ds_sym_next s).

Lemma DRELx_frame : forall s1 s2 t1 t2, DRELx s1 s2 ->
  dcoreq t2 = dcoreq t1 -> dside t1 = dside s1 -> dside t2 = dside s2 -> drdx t1 = drdx s1 -> DRELx t1 t2.
Proof.
  intros s1 s2 t1 t2 (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB) C' S1 S2 R1.
  unfold dside, drdx in *.
  injection S1 as a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15.
  injection S2 as b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15.
  injection R1 as r1 r2 r3 r4 r5 r6 r7 r8.
  unfold DRELx.
  rewrite ?a1, ?a2, ?a3, ?a4, ?a5, ?a6, ?a7, ?a8, ?a9, ?a10, ?a11, ?a12, ?a13, ?a14, ?a15,
    ?b1, ?b2, ?b3, ?b4, ?b5, ?b6, ?b7, ?b8, ?b9, ?b10, ?b11, ?b12, ?b13, ?b14, ?b15,
    ?r1, ?r2, ?r3, ?r4, ?r5, ?r6, ?r7, ?r8.
  exact (conj C' (conj MS (conj PM (conj L (conj HD (conj W (conj PB (conj SB (conj FL (conj FD FB)))))))))).
Qed.

(*                (      G12,     speed fix; statements unchanged): a tuple equation after injection, component by
   component (f_equal2 pair), each leaf closed by an injected equation or reflexivity, congruence only as a fallback
   (was: congruence over the 45 components of dcoreq with the whole context, up to 4 s per use) *)
Ltac dx2_tuple_close :=
  repeat (match goal with |- (_, _) = (_, _) => apply (f_equal2 (@pair _ _)) end);
  first [reflexivity | assumption | (symmetry; assumption) | congruence].

Ltac dx_core :=
  let s1 := fresh "s1" in let s2 := fresh "s2" in let v := fresh "v" in let DX := fresh "DX" in
  intros s1 s2 v DX;
  apply (DRELx_frame s1 s2); [exact DX | | reflexivity | reflexivity | reflexivity];
  pose proof (proj1 DX) as C; unfold dcoreq in C |- *; pj; injection C; intros; dx2_tuple_close.

Lemma DRELx_set_ins_h : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_ins_h s1 v) (set_ins_h s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_lookahead : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_lookahead s1 v) (set_lookahead s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_strstart : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_strstart s1 v) (set_strstart s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_block_start : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_block_start s1 v) (set_block_start s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_strm : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_strm s1 v) (set_strm s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_wrap : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_wrap s1 v) (set_wrap s2 v).
Proof. dx_core. Qed.
Lemma DRELx_set_matchav : forall s1 s2 v, DRELx s1 s2 -> DRELx (set_match_available s1 v) (set_match_available s2 v).
Proof. dx_core. Qed.

(** ** hash_ins keeps the cell ranges and SDI *)
Lemma hash_ins_dcells : forall ws hs s p, dcells s -> HCF ws hs s -> 0 <= p < 65536 -> dcells (hash_ins s p).
Proof.
  intros ws hs s p (DW & DP & DH) [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl] Hp.
  set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (p + (MIN_MATCH - 1)))).
  assert (Hh : 0 <= h < hs) by (apply update_hash_lt; [exact Hhm | exact Hhsr]).
  unfold hash_ins. cbv zeta. fold h. unfold dcells. pj.
  split; [exact DW | split].
  - intros i Hi. rewrite arr_get_set. destruct (_ && _); [| exact (DP i Hi)]. apply DH. lia.
  - intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact (wrap16_range _) | exact (DH i Hi)].
Qed.

Lemma SDI_hash_ins : forall ws hs s p, SDI ws hs s -> 0 <= p < 65536 -> SDI ws hs (hash_ins s p).
Proof.
  intros ws hs s p SD Hp. pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  constructor; try exact (HCF_hash_ins ws hs s p HF); try exact (hash_ins_dcells ws hs s p B9 HF Hp);
    unfold hash_ins; cbv zeta; pj; assumption.
Qed.

Lemma SDI_set_insert : forall ws hs s v, SDI ws hs s -> 0 <= v <= ds_strstart s -> SDI ws hs (set_insert s v).
Proof.
  intros ws hs s v [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13] Hv.
  constructor; try (pj; assumption); try exact B9.
  apply (HCF_by ws hs s); [exact HF | ..]; reflexivity.
Qed.

Lemma SDI_set_ins_h : forall ws hs s v, SDI ws hs s -> SDI ws hs (set_ins_h s v).
Proof. intros ws hs s v SD. apply (SDI_by ws hs s); [exact SD | reflexivity]. Qed.

(** the frame fields fill_window_insert leaves alone *)
Definition sdf (s : deflate_state) :=
  (ds_level s, ds_matches s, ds_w_size s, ds_hash_size s, ds_pending s, ds_pending_out s, ds_window_size s,
   ds_status s, ds_wrap s, ds_match_length s, ds_prev_length s).

Lemma fwi_sdi : forall f ws hs s str, SDI ws hs s -> str = ds_strstart s - ds_insert s ->
  SDI ws hs (fill_window_insert f s str) /\ sdf (fill_window_insert f s str) = sdf s.
Proof.
  induction f as [| f IH]; intros ws hs s str SD Estr.
  - cbn [fill_window_insert]. split; [exact SD | reflexivity].
  - rewrite fwi_step_eq. destruct (negb (ds_insert s =? 0)) eqn:NZ; [| split; [exact SD | reflexivity]].
    apply negb_true_iff, Z.eqb_neq in NZ.
    pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
    cbv zeta.
    assert (SD3 : SDI ws hs (hash_ins s str)) by (apply SDI_hash_ins; [exact SD | lia]).
    assert (SD4 : SDI ws hs (set_insert (hash_ins s str) (ds_insert (hash_ins s str) - 1)))
      by (apply SDI_set_insert; [exact SD3 | change (ds_insert (hash_ins s str)) with (ds_insert s);
                                               change (ds_strstart (hash_ins s str)) with (ds_strstart s); lia]).
    destruct (_ <? MIN_MATCH).
    + split; [exact SD4 | reflexivity].
    + destruct (IH ws hs _ (str + 1) SD4 ltac:(cbn; pj; lia)) as [SDr Er].
      split; [exact SDr | rewrite Er; reflexivity].
Qed.

(** ** fill_window's read step, cut at the insert's start *)
Definition fwb_ins (s : deflate_state) : deflate_state :=
  let str := ds_strstart s - ds_insert s in
  let s := set_ins_h s (arr_get (ds_window s) str) in
  let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
  fill_window_insert (Z.to_nat (ds_insert s)) s str.

Lemma fwb_read_eq : forall s more, fwb_read s more =
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else let u := set_lookahead (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more))
                  (ds_lookahead (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more))
                   + snd (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)) in
       (if Z.leb MIN_MATCH (ds_lookahead u + ds_insert u) then fwb_ins u else u, false).
Proof.
  intros s more. unfold fwb_read, fwb_ins. destruct (_ =? 0); [reflexivity|].
  destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) as [u n]. cbn [fst snd]. reflexivity.
Qed.

(** the read itself on one state: SDI, the frame, n in [0, more] *)
Lemma SDI_read : forall ws hs s more, SDI ws hs s -> 0 <= more -> ds_strstart s + ds_lookahead s + more <= 2 * ws ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  SDI ws hs (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) /\ sdf (fst r) = sdf s
  /\ ds_strstart (fst r) = ds_strstart s /\ ds_lookahead (fst r) = ds_lookahead s /\ ds_insert (fst r) = ds_insert s
  /\ ds_high_water (fst r) = ds_high_water s /\ 0 <= snd r <= more.
Proof.
  intros ws hs s more SD M0 SM r.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  destruct (read_buf_win s (ds_strstart s + ds_lookahead s) more M0 B11) as (Rn & RW & RI & RN & RA & (W & st & ES)).
  fold r in Rn, RW, RI, RN, RA, ES.
  assert (Rn' : 0 <= snd r <= more) by (rewrite Rn; lia).
  rewrite ES in RW, RI, RN, RA |- *. cbn [ds_window ds_strm set_strm set_window] in RW, RI, RN, RA. subst W.
  split; [| split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | exact Rn']]]]]].
  destruct B9 as (DW & DP & DH). pose proof (hc_ws _ _ _ HF) as Hws.
  constructor; pj.
  - apply (HCF_by ws hs s); [exact HF | ..]; reflexivity.
  - exact B1.
  - exact B2.
  - rewrite arr_len_upd. exact B3.
  - exact B4.
  - lia.
  - lia.
  - exact B7.
  - exact B8.
  - unfold dcells. pj. split; [| split; [exact DP | exact DH]].
    intros i Hi. apply upd_slice_cells; try lia; try exact B13.
    intros j Hj. apply DW. lia.
  - rewrite RN. lia.
  - rewrite RA. lia.
  - rewrite RI, RN, RA. lia.
  - rewrite RI. exact B13.
Qed.

(** the insert's start on twins: two equal ins_h stores, then fill_window_insert (fwi_rel_q / fwi_sdi) *)
Lemma fwb_ins_rel : forall (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B ->
  MIN_MATCH <= ds_lookahead s1 + ds_insert s1 ->
  DRELx (fwb_ins s1) (fwb_ins s2) /\ (Q -> HCB B (fwb_ins s1) (fwb_ins s2)) /\ WAG (fwb_ins s1) (fwb_ins s2)
  /\ SDI ws hs (fwb_ins s1) /\ sdf (fwb_ins s1) = sdf s1
  /\ ds_strstart (fwb_ins s1) = ds_strstart s1 /\ ds_high_water (fwb_ins s1) = ds_high_water s1.
Proof.
  intros Q B ws hs s1 s2 DX HC WG SD B0 IC.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof (hc_ws _ _ _ HF) as Hws.
  pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
  unfold MIN_MATCH in IC.
  unfold fwb_ins. cbv zeta.
  replace (ds_strstart s2 - ds_insert s2) with (ds_strstart s1 - ds_insert s1) by congruence.
  set (str := ds_strstart s1 - ds_insert s1) in *.
  assert (E0 : arr_get (ds_window s2) str = arr_get (ds_window s1) str) by (apply WG; lia).
  rewrite E0. set (a := arr_get (ds_window s1) str) in *.
  assert (E1 : update_hash (set_ins_h s2 a) (ds_ins_h (set_ins_h s2 a)) (arr_get (ds_window (set_ins_h s2 a)) (str + 1))
             = update_hash (set_ins_h s1 a) (ds_ins_h (set_ins_h s1 a)) (arr_get (ds_window (set_ins_h s1 a)) (str + 1))).
  { unfold update_hash. pj. rewrite (WG (str + 1) ltac:(lia)).
    replace (ds_hash_shift s2) with (ds_hash_shift s1) by congruence.
    replace (ds_hash_mask s2) with (ds_hash_mask s1) by congruence. reflexivity. }
  rewrite E1.
  set (b := update_hash (set_ins_h s1 a) (ds_ins_h (set_ins_h s1 a)) (arr_get (ds_window (set_ins_h s1 a)) (str + 1))) in *.
  assert (Ei : ds_insert (set_ins_h (set_ins_h s2 a) b) = ds_insert (set_ins_h (set_ins_h s1 a) b)) by (pj; congruence).
  rewrite Ei.
  set (v1 := set_ins_h (set_ins_h s1 a) b). set (v2 := set_ins_h (set_ins_h s2 a) b).
  assert (DXv : DRELx v1 v2) by (apply DRELx_set_ins_h, DRELx_set_ins_h; exact DX).
  assert (SDv : SDI ws hs v1) by (apply SDI_set_ins_h, SDI_set_ins_h; exact SD).
  assert (HFv : HCF ws hs v1) by exact (sd_hcf _ _ _ SDv).
  assert (Sv : ds_strstart v1 = ds_strstart s1) by reflexivity.
  assert (Iv : ds_insert v1 = ds_insert s1) by reflexivity.
  assert (Lv : ds_lookahead v1 = ds_lookahead s1) by reflexivity.
  assert (Hv : ds_high_water v1 = ds_high_water s1) by reflexivity.
  destruct (fwi_rel_q (Z.to_nat (ds_insert v1)) Q B ws hs v1 v2 str DXv HC WG HFv B0 ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros _; lia)) as (DXr & HCr & WGr & HFr & Sr & Lr & Hr & Wr & Ir).
  destruct (fwi_sdi (Z.to_nat (ds_insert v1)) ws hs v1 str SDv ltac:(lia)) as [SDr Er].
  refine (conj DXr (conj HCr (conj WGr (conj SDr (conj _ (conj _ _)))))).
  - rewrite Er. reflexivity.
  - rewrite Sr. exact Sv.
  - rewrite Hr. exact Hv.
Qed.

(** fill_window's read step on twins *)
Lemma fwb_read_rel : forall (Q : Prop) B ws hs s1 s2 more,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B ->
  (ds_level s1 <> 0 -> Q /\ B = 0) ->
  0 <= more -> ds_strstart s1 + ds_lookahead s1 + more <= 2 * ws ->
  let r1 := fwb_read s1 more in let r2 := fwb_read s2 more in
  snd r2 = snd r1 /\ DRELx (fst r1) (fst r2) /\ (Q -> HCB B (fst r1) (fst r2)) /\ WAG (fst r1) (fst r2)
  /\ SDI ws hs (fst r1) /\ sdf (fst r1) = sdf s1
  /\ ds_strstart (fst r1) = ds_strstart s1 /\ ds_high_water (fst r1) = ds_high_water s1.
Proof.
  intros Q B ws hs s1 s2 more DX HC WG SD B0 LQ M0 SM r1 r2. subst r1 r2. rewrite !fwb_read_eq.
  pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  replace (cs_avail_in (ds_strm s2)) with (cs_avail_in (ds_strm s1)) by congruence.
  destruct (cs_avail_in (ds_strm s1) =? 0) eqn:A0.
  { cbn [fst snd]. exact (conj eq_refl (conj DX (conj HC (conj WG (conj SD (conj eq_refl (conj eq_refl eq_refl))))))). }
  cbv zeta. cbn [fst snd].
  assert (DR : DREL s1 s2) by (apply DRELh_of_x; [exact DX | intros N; destruct (LQ N) as [q Bz]; subst B; exact (HC q)]).
  destruct (read_buf_window_rel s1 s2 more DR WG M0 ltac:(lia) ltac:(lia) B11) as (Esn & DR1 & WG1 & Rn).
  destruct (SDI_read ws hs s1 more SD M0 SM) as (SD1 & SF1 & S1 & L1 & I1 & HW1 & Rn').
  assert (Hai2 : 0 <= cs_avail_in (ds_strm s2)) by (replace (ds_strm s2) with (ds_strm s1) by congruence; exact B11).
  destruct (read_buf_win s1 (ds_strstart s1 + ds_lookahead s1) more M0 B11) as (_ & _ & _ & _ & _ & (W1 & st1 & ES1)).
  destruct (read_buf_win s2 (ds_strstart s2 + ds_lookahead s2) more M0 Hai2) as (_ & _ & _ & _ & _ & (W2 & st2 & ES2)).
  cbv zeta in Esn, DR1, WG1, Rn, SD1, SF1, S1, L1, I1, HW1, Rn', ES1, ES2.
  set (rb1 := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) in *.
  set (rb2 := read_buf s2 (RB_window (ds_strstart s2 + ds_lookahead s2)) more) in *.
  set (u1 := set_lookahead (fst rb1) (ds_lookahead (fst rb1) + snd rb1)) in *.
  set (u2 := set_lookahead (fst rb2) (ds_lookahead (fst rb2) + snd rb2)) in *.
  pose proof (proj1 DR1) as C1. unfold dcoreq in C1. injection C1; intros.
  assert (EC : ds_lookahead u2 + ds_insert u2 = ds_lookahead u1 + ds_insert u1) by congruence.
  rewrite EC.
  assert (HCu : Q -> HCB B u1 u2) by (intros q; unfold u1, u2; rewrite ES1, ES2; exact (HC q)).
  assert (DXu : DRELx u1 u2) by exact (DRELx_of _ _ _ DR1).
  destruct (MIN_MATCH <=? ds_lookahead u1 + ds_insert u1) eqn:IC.
  - apply Z.leb_le in IC.
    destruct (fwb_ins_rel Q B ws hs u1 u2 DXu HCu WG1 SD1 B0 IC) as (DXr & HCr & WGr & SDr & SFr & Sr & Hr).
    refine (conj eq_refl (conj DXr (conj HCr (conj WGr (conj SDr (conj _ (conj _ _))))))).
    + rewrite SFr. exact SF1.
    + rewrite Sr. exact S1.
    + rewrite Hr. exact HW1.
  - exact (conj eq_refl (conj DXu (conj HCu (conj WG1 (conj SD1 (conj SF1 (conj S1 HW1))))))).
Qed.

(** ** the slide on one state: SDI, the frame *)
Lemma SDI_slide : forall ws hs s, SDI ws hs s -> ds_w_size s = ws -> ws + (ws - MIN_LOOKAHEAD) <= ds_strstart s ->
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  SDI ws hs (fwb_slide s ws more) /\ sdf (fwb_slide s ws more) = sdf s
  /\ ds_high_water (fwb_slide s ws more) = ds_high_water s /\ ds_strstart (fwb_slide s ws more) = ds_strstart s - ws
  /\ ds_lookahead (fwb_slide s ws more) = ds_lookahead s /\ more = 2 * ws - ds_lookahead s - ds_strstart s.
Proof.
  intros ws hs s SD Ew Ss more.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Ss.
  assert (Emore : more = 2 * ws - ds_lookahead s - ds_strstart s) by (unfold more; rewrite B2; apply wrap32_id; lia).
  assert (En : wrap32 (ws - more) = ds_strstart s + ds_lookahead s - ws) by (rewrite Emore, wrap32_id by lia; lia).
  destruct B9 as (DW & DP & DH).
  unfold fwb_slide. cbv zeta. rewrite En. pj.
  set (wb := arr_blit (ds_window s) 0 (ds_window s) ws (ds_strstart s + ds_lookahead s - ws)).
  assert (WBL : arr_len wb = 2 * ws) by (unfold wb; rewrite arr_len_blit2; exact B3).
  assert (WBC : forall i, 0 <= i < 2 * ws -> 0 <= arr_get wb i < 256).
  { intros i Hi. unfold wb. rewrite arr_get_blit.
    destruct ((0 <=? i) && (i <? 0 + Z.max 0 (ds_strstart s + ds_lookahead s - ws)) && arr_inb (ds_window s) i) eqn:E.
    - apply andb_true_iff in E. destruct E as [E _]. apply andb_true_iff in E. destruct E as [_ E]. apply Z.ltb_lt in E.
      apply DW. lia.
    - apply DW. lia. }
  set (s3 := set_block_start (set_strstart (set_match_start (set_window s wb) (wrap32 (ds_match_start s - ws)))
                (ds_strstart s - ws)) (ds_block_start s - ws)).
  assert (SD3 : forall v, 0 <= v <= ds_strstart s - ws ->
            SDI ws hs (set_insert s3 v) /\ 0 <= ds_hash_size s <= arr_len (ds_head s) /\ 0 <= ds_w_size s <= arr_len (ds_prev s)).
  { intros v Hv. split; [| lia].
    constructor; unfold s3; pj; try lia; try assumption.
    - apply (HCF_by ws hs s); [exact HF | ..]; reflexivity.
    - unfold dcells; pj. split; [rewrite Hws; exact WBC | split; [exact DP | exact DH]]. }
  destruct (Z.ltb_spec (ds_strstart s - ws) (ds_insert s)) as [LT | GE];
    [ destruct (SD3 (ds_strstart s - ws) ltac:(lia)) as (SD4 & HS & WS)
    | assert (SD4 : SDI ws hs s3) by
        (pose proof (SD3 (ds_insert s) ltac:(lia)) as (X & _);
         apply (SDI_by ws hs (set_insert s3 (ds_insert s))); [exact X | reflexivity]);
      assert (HS : 0 <= ds_hash_size s <= arr_len (ds_head s)) by lia;
      assert (WS : 0 <= ds_w_size s <= arr_len (ds_prev s)) by lia ].
  all: rewrite slide_hash_eq.
  all: split; [| split; [unfold sdf, s3; pj; reflexivity | split; [unfold s3; pj; reflexivity | split; [unfold s3; pj; reflexivity
                        | split; [unfold s3; pj; reflexivity | exact Emore]]]]].
  all: pose proof (slide_hash_dcells _ (sd_dc _ _ _ SD4) ltac:(unfold s3; pj; lia) ltac:(unfold s3; pj; lia)) as DC5;
       rewrite slide_hash_eq in DC5.
  (* (C) setter-chain cure, proof only (s5,           ): the state under the slide (`s3`, or `set_insert s3 _`)
     is a setter chain the kernel kept unfolding in the closing steps; the two facts over it are reverted and
     the state is generalized, so the closing steps run over a variable *)
  all: revert SD4 DC5.
  all: match goal with |- SDI _ _ ?st -> _ => generalize st end.
  all: intros st SD4 DC5.
  all: pose proof SD4 as [HF4 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13].
  all: constructor; pj; try assumption.
  all: try (apply (HCF_by ws hs _ _ HF4); pj; rewrite ?slide_hash_loop_len; reflexivity).
Qed.

(** the core scalars the loop reads, equal on twins (a small context for lia) *)
Lemma DRELx_eqs : forall s1 s2, DRELx s1 s2 ->
  ds_window_size s2 = ds_window_size s1 /\ ds_lookahead s2 = ds_lookahead s1 /\ ds_strstart s2 = ds_strstart s1
  /\ ds_w_size s2 = ds_w_size s1 /\ ds_strm s2 = ds_strm s1 /\ ds_insert s2 = ds_insert s1 /\ ds_level s2 = ds_level s1
  /\ ds_high_water s2 = ds_high_water s1.
Proof. intros s1 s2 DX. pose proof (proj1 DX) as C. unfold dcoreq in C. injection C; intros. repeat split; congruence. Qed.

Lemma sdf_level : forall s t, sdf t = sdf s -> ds_level t = ds_level s.
Proof. intros s t E. unfold sdf in E. injection E; intros; assumption. Qed.

(** ** fill_window_body on twins *)
Lemma fwb_body_rel : forall (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B <= ws ->
  (ds_level s1 <> 0 -> Q /\ B = 0) ->
  let r1 := fill_window_body s1 ws in let r2 := fill_window_body s2 ws in
  snd r2 = snd r1 /\ DRELx (fst r1) (fst r2) /\ (Q -> HCB B (fst r1) (fst r2)) /\ WAG (fst r1) (fst r2)
  /\ SDI ws hs (fst r1) /\ sdf (fst r1) = sdf s1 /\ ds_high_water (fst r1) = ds_high_water s1.
Proof.
  intros Q B ws hs s1 s2 DX HC WG SD B0 LQ r1 r2. subst r1 r2. rewrite !fwb_eq.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  destruct (DRELx_eqs _ _ DX) as (Q1 & Q2 & Q3 & Q4 & _).
  rewrite Q1, Q2, Q3, Q4. clear Q1 Q2 Q3 Q4.
  cbv zeta.
  destruct (ws + (ds_w_size s1 - MIN_LOOKAHEAD) <=? ds_strstart s1) eqn:SL.
  - apply Z.leb_le in SL. rewrite Hws in SL.
    pose proof SL as SL'. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in SL'.
    destruct (fwb_slide_rel B s1 s2 ws DX WG (eq_sym Hws) B1 B2 B5 ltac:(lia) SL ltac:(lia) ltac:(lia))
      as (DXs & WGs & HCs).
    destruct (SDI_slide ws hs s1 SD Hws SL) as (SDs & SFs & HWs & Ss & Ls & Emore).
    cbv zeta in DXs, WGs, HCs, SDs, SFs, HWs, Ss, Ls, Emore.
    set (more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1)) in *.
    assert (Em2 : wrap32 (more + ws) = 2 * ws - ds_lookahead s1 - (ds_strstart s1 - ws))
      by (rewrite Emore, wrap32_id by lia; lia).
    assert (LQs : ds_level (fwb_slide s1 ws more) <> 0 -> Q /\ B = 0) by (rewrite (sdf_level _ _ SFs); exact LQ).
    destruct (fwb_read_rel Q B ws hs _ _ (wrap32 (more + ws)) DXs ltac:(intros q; apply HCs; [exact (HC q) | lia | lia])
                WGs SDs ltac:(lia) LQs ltac:(lia) ltac:(rewrite Ss, Ls, Em2; lia))
      as (Er & DXr & HCr & WGr & SDr & SFr & Sr & Hr).
    refine (conj Er (conj DXr (conj HCr (conj WGr (conj SDr (conj _ _)))))).
    + rewrite SFr. exact SFs.
    + rewrite Hr. exact HWs.
  - set (more := wrap32 (ds_window_size s1 - ds_lookahead s1 - ds_strstart s1)).
    assert (Emore : more = 2 * ws - ds_lookahead s1 - ds_strstart s1) by (unfold more; rewrite B2; apply wrap32_id; lia).
    destruct (fwb_read_rel Q B ws hs s1 s2 more DX HC WG SD ltac:(lia) LQ ltac:(lia) ltac:(lia))
      as (Er & DXr & HCr & WGr & SDr & SFr & Sr & Hr).
    exact (conj Er (conj DXr (conj HCr (conj WGr (conj SDr (conj SFr Hr)))))).
Qed.

(** ** fill_window_loop on twins *)
Lemma fwl_rel : forall f (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B <= ws ->
  (ds_level s1 <> 0 -> Q /\ B = 0) ->
  let r1 := fill_window_loop f s1 ws in let r2 := fill_window_loop f s2 ws in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ SDI ws hs r1 /\ sdf r1 = sdf s1 /\ ds_high_water r1 = ds_high_water s1.
Proof.
  induction f as [| f IH]; intros Q B ws hs s1 s2 DX HC WG SD B0 LQ r1 r2; subst r1 r2.
  - cbn [fill_window_loop]. exact (conj DX (conj HC (conj WG (conj SD (conj eq_refl eq_refl))))).
  - cbn [fill_window_loop].
    pose proof (fwb_body_rel Q B ws hs s1 s2 DX HC WG SD B0 LQ) as X. cbv zeta in X.
    destruct (fill_window_body s1 ws) as [t1 b1] eqn:E1, (fill_window_body s2 ws) as [t2 b2] eqn:E2.
    cbn [fst snd] in X. destruct X as (Eb & DXb & HCb & WGb & SDb & SFb & Hb). subst b2.
    destruct b1; [exact (conj DXb (conj HCb (conj WGb (conj SDb (conj SFb Hb)))))|].
    destruct (DRELx_eqs _ _ DXb) as (_ & Q2 & _ & _ & Q5 & _).
    rewrite Q2, Q5. clear Q2 Q5.
    destruct (_ && _); [| exact (conj DXb (conj HCb (conj WGb (conj SDb (conj SFb Hb)))))].
    assert (LQb : ds_level t1 <> 0 -> Q /\ B = 0) by (rewrite (sdf_level _ _ SFb); exact LQ).
    destruct (IH Q B ws hs t1 t2 DXb HCb WGb SDb B0 LQb) as (DXr & HCr & WGr & SDr & SFr & Hr).
    refine (conj DXr (conj HCr (conj WGr (conj SDr (conj _ _))))); congruence.
Qed.

(** ** fill_window_high: one zero-fill of the window and the new high_water *)
Lemma fwh_fill : forall (Q : Prop) B ws hs s1 s2 o n,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 ->
  0 <= o <= Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1) -> 0 <= n -> o + n <= 2 * ws ->
  ds_strstart s1 + ds_lookahead s1 <= o + n ->
  let t1 := set_high_water (set_window s1 (arr_fill (ds_window s1) o n 0)) (o + n) in
  let t2 := set_high_water (set_window s2 (arr_fill (ds_window s2) o n 0)) (o + n) in
  DRELx t1 t2 /\ (Q -> HCB B t1 t2) /\ WAG t1 t2 /\ SDI ws hs t1 /\ sdf t1 = sdf s1
  /\ ds_strstart t1 = ds_strstart s1 /\ ds_lookahead t1 = ds_lookahead s1 /\ ds_strstart t1 + ds_lookahead t1 <= ds_high_water t1.
Proof.
  intros Q B ws hs s1 s2 o n DX HC WG SD Ho Hn Hon Hcur t1 t2.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  pose proof HF as [Hws Hpow Hwm Hpl Hhs Hhsr Hhm Hhl].
  pose proof DX as (C & MS & PM & L & HD & W & PB & SB & FL & FD & FB).
  destruct L as (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp).
  pose proof (agree_fill_max _ _ _ o n 0 WG Lw ltac:(lia) Hn ltac:(lia)) as AF.
  assert (AF' : agree 0 (o + n) (arr_fill (ds_window s1) o n 0) (arr_fill (ds_window s2) o n 0))
    by (eapply agree_mono; [exact AF | lia | lia]).
  destruct B9 as (DW & DP & DH).
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - unfold DRELx, dcoreq in *. subst t1 t2. pj.
    refine (conj _ (conj MS (conj PM (conj _ (conj HD (conj AF' (conj PB (conj SB (conj FL (conj FD FB)))))))))).
    + injection C; intros; dx2_tuple_close.
    + rewrite !arr_len_fill2.
      exact (conj Lw (conj Lp (conj Lh (conj Lb (conj Llf (conj Lld (conj Ldf (conj Ldd (conj Lbf (conj Lbd (conj Lbc (conj Lhp Ldp)))))))))))).
  - intros q. exact (HC q).
  - unfold WAG. subst t1 t2. pj. eapply agree_mono; [exact AF | lia | lia].
  - subst t1. constructor; pj; try assumption; try lia.
    + apply (HCF_by ws hs s1); [exact HF | ..]; reflexivity.
    + rewrite arr_len_fill2. exact B3.
    + unfold dcells. pj. split; [| split; [exact DP | exact DH]].
      intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | apply DW; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - subst t1. pj. lia.
Qed.

Lemma fwh_rel : forall (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 ->
  let r1 := fill_window_high s1 in let r2 := fill_window_high s2 in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ SDI ws hs r1 /\ sdf r1 = sdf s1
  /\ ds_strstart r1 = ds_strstart s1 /\ ds_lookahead r1 = ds_lookahead s1 /\ ds_strstart r1 + ds_lookahead r1 <= ds_high_water r1.
Proof.
  intros Q B ws hs s1 s2 DX HC WG SD r1 r2. subst r1 r2.
  pose proof SD as [HF B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13].
  destruct (DRELx_eqs _ _ DX) as (Q1 & Q2 & Q3 & _ & _ & _ & _ & Q8).
  unfold fill_window_high. cbv zeta. pj. rewrite Q1, Q2, Q3, Q8. clear Q1 Q2 Q3 Q8.
  unfold WIN_INIT, MAX_MATCH.
  set (curr := ds_strstart s1 + ds_lookahead s1).
  destruct (Z.ltb_spec (ds_high_water s1) (ds_window_size s1)) as [H1 | H1]; cbv beta iota.
  2:{ refine (conj DX (conj HC (conj WG (conj SD (conj eq_refl (conj eq_refl (conj eq_refl _))))))). unfold curr in *; lia. }
  destruct (Z.ltb_spec (ds_high_water s1) curr) as [H2 | H2]; cbv beta iota.
  - replace (if 258 <? ds_window_size s1 - curr then 258 else ds_window_size s1 - curr)
      with (Z.min 258 (ds_window_size s1 - curr)) by (destruct (Z.ltb_spec 258 (ds_window_size s1 - curr)); lia).
    rewrite (wrap32_id (Z.min 258 (ds_window_size s1 - curr))) by (unfold curr in *; lia).
    apply fwh_fill; try assumption; unfold curr in *; lia.
  - destruct (Z.ltb_spec (ds_high_water s1) (curr + 258)) as [H3 | H3]; cbv beta iota.
    + replace (if ds_window_size s1 - ds_high_water s1 <? curr + 258 - ds_high_water s1
               then ds_window_size s1 - ds_high_water s1 else curr + 258 - ds_high_water s1)
        with (Z.min (ds_window_size s1 - ds_high_water s1) (curr + 258 - ds_high_water s1))
        by (destruct (Z.ltb_spec (ds_window_size s1 - ds_high_water s1) (curr + 258 - ds_high_water s1)); lia).
      rewrite (wrap32_id (Z.min (ds_window_size s1 - ds_high_water s1) (curr + 258 - ds_high_water s1))) by (unfold curr in *; lia).
      apply fwh_fill; try assumption; unfold curr in *; lia.
    + refine (conj DX (conj HC (conj WG (conj SD (conj eq_refl (conj eq_refl (conj eq_refl _))))))). unfold curr in *; lia.
Qed.

(** ** fill_window on twins *)
Lemma fw_rel : forall (Q : Prop) B ws hs s1 s2,
  DRELx s1 s2 -> (Q -> HCB B s1 s2) -> WAG s1 s2 -> SDI ws hs s1 -> 0 <= B <= ws ->
  (ds_level s1 <> 0 -> Q /\ B = 0) ->
  let r1 := fill_window s1 in let r2 := fill_window s2 in
  DRELx r1 r2 /\ (Q -> HCB B r1 r2) /\ WAG r1 r2 /\ SDI ws hs r1 /\ sdf r1 = sdf s1
  /\ ds_strstart r1 + ds_lookahead r1 <= ds_high_water r1.
Proof.
  intros Q B ws hs s1 s2 DX HC WG SD B0 LQ r1 r2. subst r1 r2. unfold fill_window. cbv zeta.
  pose proof (hc_ws _ _ _ (sd_hcf _ _ _ SD)) as Hws.
  destruct (DRELx_eqs _ _ DX) as (_ & _ & _ & Q4 & _). rewrite Q4, Hws. clear Q4.
  destruct (fwl_rel 263 Q B ws hs s1 s2 DX HC WG SD B0 LQ) as (DXl & HCl & WGl & SDl & SFl & Hl).
  destruct (fwh_rel Q B ws hs _ _ DXl HCl WGl SDl) as (DXh & HCh & WGh & SDh & SFh & Sh & Lh & SLh).
  refine (conj DXh (conj HCh (conj WGh (conj SDh (conj _ SLh))))). congruence.
Qed.
