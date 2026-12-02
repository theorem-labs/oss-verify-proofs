(*              (Part D, RDI partial un-hold:           /       ,                    's shape rule), DRAFT until srep_def
   r16 is cut: deflateSetDictionary's rdi_core corollary over        's named groups (DU/Zd/ZdRdiU.v), the last of the
   five (Tune, SetHeader, Copy and Prime are in ZdRdiCoreU).
   - rdi_keep / rdi_tune / rdi_blk / rdi_bits: the call writes none of their fields, so they go through ZdRdiDictU's
     frame (dict_rest), over an abstract state;
   - rdi_win / rdi_cty: one invariant on the run (FillWinModel.fw_wf, ins_h below 2^16, high_water at most 2 * w_size,
     and the hash chains when the level is not 0) holds on the loaded state, is kept by fill_window
     (DeflInvFw.fw_loop_facts / fw_high_facts, at any status and level) and by each insert loop (hc_inv_insert_str),
     and gives the fields the call writes;
   - rdi_init: status, pending and sym_next by the frame, wrap restored.
   Premises beyond the call's own refusal checks: the dictionary's elements are bytes (the call reads them from memory)
   and the stream's total_in is a 64-bit value. Model-level, image free. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep DeflateSetters OverlayFBS FillWinModel DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiU ZdRdiDictU.
Local Open Scope Z_scope.

(** a field a key function keeps *)
Lemma dd_key : forall {A} (k : deflate_state -> deflate_state) (f : deflate_state -> A) s s',
  (forall x, f (k x) = f x) -> k s' = k s -> f s' = f s.
Proof. intros A k f s s' H E. rewrite <- (H s'), <- (H s), E. reflexivity. Qed.

(* ===================================================================== *)
(** ** the run, cut into named pieces *)
(* ===================================================================== *)

Definition dd_pre (s : deflate_state) (dictionary : list Z) : deflate_state :=
  set_wrap (if Z.eqb (ds_wrap s) 1
            then set_strm s (cset_adler (ds_strm s) (adler32_upd (cs_adler (ds_strm s)) dictionary))
            else s) 0.

Definition dd_cut (s : deflate_state) (wrap : Z) (dictionary : list Z) : deflate_state * list Z :=
  let dictLength := zlength dictionary in
  if Z.leb (ds_w_size s) dictLength then
    let s := if Z.eqb wrap 0 then
               let s := clear_hash s in
               let s := set_strstart s 0 in
               let s := set_block_start s 0 in
               set_insert s 0
             else s in
    (s, zskipn (dictLength - ds_w_size s) dictionary)
  else (s, dictionary).

Definition dd_load (s : deflate_state) (dict : list Z) : deflate_state :=
  set_strm s (cset_avail_in (cset_next_in (cset_input (ds_strm s) (arr_of_list dict)) 0) (zlength dict)).

Definition dd_fin (o : deflate_state) (saved : cstrm) (wrap : Z) : deflate_state :=
  let s := set_strstart o (ds_strstart o + ds_lookahead o) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  let st := ds_strm s in
  let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
  let s := set_strm s st in
  set_wrap s wrap.

Lemma dd_run_eq : forall s d, dict_run s d =
  dd_fin (setdict_outer (Z.to_nat (zlength (snd (dd_cut (dd_pre s d) (ds_wrap s) d)) + 2))
            (fill_window (dd_load (fst (dd_cut (dd_pre s d) (ds_wrap s) d)) (snd (dd_cut (dd_pre s d) (ds_wrap s) d)))))
         (ds_strm (fst (dd_cut (dd_pre s d) (ds_wrap s) d))) (ds_wrap s).
Proof.
  intros s d. unfold dict_run, dd_cut, dd_pre, dd_load, dd_fin. cbv zeta.
  destruct (ds_w_size _ <=? zlength d); reflexivity.
Qed.

(* ===================================================================== *)
(** ** the groups the call does not write, through the frame *)
(* ===================================================================== *)

Local Ltac keep_group H := destruct H; constructor; assumption.

Lemma dd_rest_keep : forall s s', dict_rest s' = dict_rest s -> rdi_keep s -> rdi_keep s'.
Proof. intros s s' E K. assert (K0 : rdi_keep (dict_rest s)) by keep_group K. rewrite <- E in K0. keep_group K0. Qed.
Lemma dd_rest_tune : forall s s', dict_rest s' = dict_rest s -> rdi_tune s -> rdi_tune s'.
Proof. intros s s' E T. assert (T0 : rdi_tune (dict_rest s)) by keep_group T. rewrite <- E in T0. keep_group T0. Qed.
Lemma dd_rest_blk : forall s s', dict_rest s' = dict_rest s -> rdi_blk s -> rdi_blk s'.
Proof. intros s s' E B. assert (B0 : rdi_blk (dict_rest s)) by keep_group B. rewrite <- E in B0. keep_group B0. Qed.
Lemma dd_rest_bits : forall s s', dict_rest s' = dict_rest s -> rdi_bits s -> rdi_bits s'.
Proof. intros s s' E B. assert (B0 : rdi_bits (dict_rest s)) by keep_group B. rewrite <- E in B0. keep_group B0. Qed.

(* ===================================================================== *)
(** ** one insert, and the insert loop *)
(* ===================================================================== *)

(** the state without the three fields an insert writes *)
Definition dd_ikey (s : deflate_state) : deflate_state := set_head (set_prev (set_ins_h s 0) arr0) arr0.

Lemma dd_fwz_ikey : forall x, DeflInvFw.fwzap (dd_ikey x) = DeflInvFw.fwzap x.
Proof. intros []; reflexivity. Qed.

Lemma dd_inner_S : forall f s str n, setdict_inner (S f) s str n =
  if negb (n - 1 =? 0) then setdict_inner f (fst (insert_string s str)) (str + 1) (n - 1)
  else (fst (insert_string s str), str + 1).
Proof. reflexivity. Qed.

Lemma dd_ins_fields : forall s str,
  let s' := fst (insert_string s str) in
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  ds_ins_h s' = h /\ ds_prev s' = arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)
  /\ ds_head s' = arr_set (ds_head s) h (wrap16 str) /\ dd_ikey s' = dd_ikey s.
Proof. intros s str. cbv zeta. destruct s. repeat split; reflexivity. Qed.

Lemma dd_wf_ikey : forall ws hs s s', fw_wf ws hs s -> dd_ikey s' = dd_ikey s ->
  arr_len (ds_prev s') = ws -> arr_len (ds_head s') = hs -> u16a (ds_prev s') -> u16a (ds_head s') ->
  0 <= ds_ins_h s' < 2 ^ 32 -> fw_wf ws hs s'.
Proof.
  intros ws hs s s' HW K Lp Lh Up Uh Ih. unfold u16a in Up, Uh.
  pose proof (dd_key dd_ikey ds_w_size s s' (fun _ => eq_refl) K) as E1.
  pose proof (dd_key dd_ikey ds_window s s' (fun _ => eq_refl) K) as E2.
  pose proof (dd_key dd_ikey ds_window_size s s' (fun _ => eq_refl) K) as E3.
  pose proof (dd_key dd_ikey ds_w_mask s s' (fun _ => eq_refl) K) as E4.
  pose proof (dd_key dd_ikey ds_hash_size s s' (fun _ => eq_refl) K) as E5.
  pose proof (dd_key dd_ikey ds_hash_mask s s' (fun _ => eq_refl) K) as E6.
  pose proof (dd_key dd_ikey ds_hash_shift s s' (fun _ => eq_refl) K) as E7.
  pose proof (dd_key dd_ikey ds_insert s s' (fun _ => eq_refl) K) as E8.
  pose proof (dd_key dd_ikey ds_strstart s s' (fun _ => eq_refl) K) as E9.
  pose proof (dd_key dd_ikey ds_lookahead s s' (fun _ => eq_refl) K) as E10.
  pose proof (dd_key dd_ikey ds_match_start s s' (fun _ => eq_refl) K) as E11.
  pose proof (dd_key dd_ikey ds_high_water s s' (fun _ => eq_refl) K) as E12.
  pose proof (dd_key dd_ikey ds_strm s s' (fun _ => eq_refl) K) as E13.
  pose proof (dd_key dd_ikey ds_wrap s s' (fun _ => eq_refl) K) as E14.
  destruct HW; constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14;
    try assumption.
  - intros i Hi. apply Up. lia.
  - intros i Hi. apply Uh. lia.
Qed.

Lemma dd_ins_step : forall ws hs s str, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  0 <= str -> str + 2 < 2 * ws ->
  let s' := fst (insert_string s str) in
  fw_wf ws hs s' /\ 0 <= ds_ins_h s' < 2 ^ 16 /\ dd_ikey s' = dd_ikey s
  /\ (forall Ins, hc_inv Ins str ws (ds_head s) (ds_prev s) hs ->
      hc_inv (fun q => Ins q \/ q = str) (str + 1) ws (ds_head s') (ds_prev s') hs).
Proof.
  intros ws hs s str HW Ih POW H0 Hb s'. subst s'.
  pose proof (wf_hl _ _ _ HW) as Lh. pose proof (wf_pl _ _ _ HW) as Lp. pose proof (wf_hmask _ _ _ HW) as Hm.
  pose proof (wf_hsr _ _ _ HW) as Hsr. pose proof (wf_wsr _ _ _ HW) as Wsr. pose proof (wf_wmask _ _ _ HW) as Wm.
  assert (P16 : 2 ^ 16 = 65536) by reflexivity.
  assert (Hh : 0 <= update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) < hs).
  { rewrite <- Lh. apply update_hash_lt. rewrite Hm, Lh. lia. }
  assert (Hland : Z.land str (ds_w_mask s) = str mod ws).
  { destruct POW as (k & Hk & Ek). rewrite Wm, Ek. apply land_mask_mod. exact Hk. }
  destruct (dd_ins_fields s str) as (E1 & E2 & E3 & K).
  set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) in *.
  assert (Ih' : 0 <= ds_ins_h (fst (insert_string s str)) < 2 ^ 16).
  { rewrite E1. apply DeflInvFw.update_hash_range16. rewrite Hm. lia. }
  refine (conj _ (conj Ih' (conj K _))).
  - apply (dd_wf_ikey ws hs s _ HW K).
    + rewrite E2, arr_len_set. exact Lp.
    + rewrite E3, arr_len_set. exact Lh.
    + rewrite E2. apply u16a_set; [unfold u16a; rewrite Lp; exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW h Hh)].
    + rewrite E3. apply u16a_setw. unfold u16a. rewrite Lh. exact (wf_hb _ _ _ HW).
    + assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. lia.
  - intros Ins HC. rewrite E2, E3, Hland.
    apply (hc_inv_insert_str Ins str ws (ds_head s) (ds_prev s) hs h HC Hh H0).
    + apply wrap16_id. lia.
    + rewrite Lp. apply Z.mod_pos_bound. lia.
    + rewrite Lh. lia.
Qed.

(** the insert loop: n inserts from str on, the hash chains' bound growing to str + n *)
Lemma dd_inner : forall f ws hs s str n, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  Z.of_nat f = n -> 0 <= str -> str + n + 2 <= 2 * ws ->
  let r := setdict_inner f s str n in
  snd r = str + n /\ fw_wf ws hs (fst r) /\ 0 <= ds_ins_h (fst r) < 2 ^ 16 /\ dd_ikey (fst r) = dd_ikey s
  /\ ((exists Ins, hc_inv Ins str ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (str + n) ws (ds_head (fst r)) (ds_prev (fst r)) hs).
Proof.
  induction f as [|f IH]; intros ws hs s str n HW Ih POW Ef Hs Hb r; subst r.
  - cbn in Ef. subst n. cbn [setdict_inner fst snd]. rewrite Z.add_0_r.
    split; [reflexivity|]. split; [exact HW|]. split; [exact Ih|]. split; [reflexivity|]. intros H; exact H.
  - rewrite dd_inner_S. rewrite Nat2Z.inj_succ in Ef.
    destruct (dd_ins_step ws hs s str HW Ih POW Hs ltac:(lia)) as (HW1 & Ih1 & K1 & HC1).
    destruct (Z.eqb_spec (n - 1) 0) as [Z0|Z0]; cbn [negb fst snd].
    + split; [lia|]. split; [exact HW1|]. split; [exact Ih1|]. split; [exact K1|].
      intros [Ins HC]. exists (fun q => Ins q \/ q = str). replace (str + n) with (str + 1) by lia. exact (HC1 Ins HC).
    + destruct (IH ws hs (fst (insert_string s str)) (str + 1) (n - 1) HW1 Ih1 POW ltac:(lia) ltac:(lia) ltac:(lia))
        as (S2 & HW2 & Ih2 & K2 & HC2).
      split; [rewrite S2; lia|]. split; [exact HW2|]. split; [exact Ih2|]. split; [congruence|].
      intros [Ins HC]. replace (str + n) with (str + 1 + (n - 1)) by lia. apply HC2.
      exists (fun q => Ins q \/ q = str). exact (HC1 Ins HC).
Qed.

(* ===================================================================== *)
(** ** fill_window and the outer loop *)
(* ===================================================================== *)

Lemma dd_fw : forall ws hs s, fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  let r := fill_window s in
  fw_wf ws hs r /\ 0 <= ds_ins_h r < 2 ^ 16 /\ DeflInvFw.fwzap r = DeflInvFw.fwzap s
  /\ ds_high_water r <= Z.max (ds_high_water s) (2 * ws)
  /\ ((exists Ins, hc_inv Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (ds_strstart r) ws (ds_head r) (ds_prev r) hs).
Proof.
  intros ws hs s HW L Ih POW r. subst r.
  assert (Hm : 0 <= ds_hash_mask s < 2 ^ 16).
  { rewrite (wf_hmask _ _ _ HW). pose proof (wf_hsr _ _ _ HW). assert (P16 : 2 ^ 16 = 65536) by reflexivity. lia. }
  pose proof (wf_look _ _ _ HW) as L0.
  pose proof (DeflInvFw.fw_loop_facts ws hs 263 s HW L Hm Ih POW
    ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; change (Z.of_nat 263) with 263; lia)) as LF.
  cbv zeta in LF. destruct LF as (HW1 & T1 & _ & Ih1 & _ & _).
  pose proof (DeflInvFw.fw_high_facts ws hs _ HW1) as HF. cbv zeta in HF.
  destruct HF as (HW2 & Z2 & HWM2 & S2 & L2 & B2 & M2 & IH2 & IN2 & HD2 & PV2 & SM2 & W2 & WS2 & HS2).
  unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  split; [exact HW2|]. split; [rewrite IH2; exact Ih1|].
  split; [rewrite Z2; exact (DeflInvFw.t_z _ _ T1)|].
  split; [rewrite (DeflInvFw.t_hw _ _ T1) in HWM2; lia|].
  intros HC.
  assert (HC0 : exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s))
    by (rewrite (wf_ws _ _ _ HW), (wf_hs _ _ _ HW); exact HC).
  destruct (DeflInvFw.t_hash _ _ T1 HC0) as [Ins HC1].
  exists Ins. rewrite S2, HD2, PV2. rewrite (wf_ws _ _ _ HW1), (wf_hs _ _ _ HW1) in HC1. exact HC1.
Qed.

Lemma dd_wf_ss_la : forall ws hs s ss la, fw_wf ws hs s -> 0 <= la -> ss + la <= 2 * ws -> ds_insert s <= ss ->
  fw_wf ws hs (set_lookahead (set_strstart s ss) la).
Proof.
  intros ws hs s ss la HW H1 H2 H3. pose proof (wf_ins _ _ _ HW) as H4.
  destruct HW; constructor; cbn; try assumption; lia.
Qed.

Lemma dd_outer_S : forall f s, setdict_outer (S f) s =
  if MIN_MATCH <=? ds_lookahead s then
    setdict_outer f (fill_window (set_lookahead
      (set_strstart (fst (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s)
                                        (ds_lookahead s - (MIN_MATCH - 1))))
                    (snd (setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s)
                                        (ds_lookahead s - (MIN_MATCH - 1)))))
      (MIN_MATCH - 1)))
  else s.
Proof.
  intros f s. cbn [setdict_outer]. destruct (_ <=? _); [| reflexivity]. cbv zeta.
  destruct (setdict_inner _ _ _ _). reflexivity.
Qed.

Lemma dd_outer : forall f ws hs s, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  ds_high_water s <= 2 * ws ->
  let r := setdict_outer f s in
  fw_wf ws hs r /\ 0 <= ds_ins_h r < 2 ^ 16 /\ ds_high_water r <= 2 * ws /\ DeflInvFw.fwzap r = DeflInvFw.fwzap s
  /\ ((exists Ins, hc_inv Ins (ds_strstart s) ws (ds_head s) (ds_prev s) hs) ->
      exists Ins, hc_inv Ins (ds_strstart r) ws (ds_head r) (ds_prev r) hs).
Proof.
  induction f as [|f IH]; intros ws hs s HW Ih POW Hhw r; subst r.
  - cbn [setdict_outer].
    split; [exact HW|]. split; [exact Ih|]. split; [exact Hhw|]. split; [reflexivity|]. intros H; exact H.
  - rewrite dd_outer_S. destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [LA|LA]; cbv iota;
      [| split; [exact HW|]; split; [exact Ih|]; split; [exact Hhw|]; split; [reflexivity|]; intros H; exact H].
    assert (M : MIN_MATCH = 3) by reflexivity.
    set (n := ds_lookahead s - (MIN_MATCH - 1)) in *.
    pose proof (wf_ins _ _ _ HW) as Ins0. pose proof (wf_sl _ _ _ HW) as Sl0.
    destruct (dd_inner (Z.to_nat n) ws hs s (ds_strstart s) n HW Ih POW ltac:(unfold n; lia) ltac:(lia)
                ltac:(unfold n; lia)) as (S1 & HW1 & Ih1 & K1 & HC1).
    set (s1 := fst (setdict_inner (Z.to_nat n) s (ds_strstart s) n)) in *.
    rewrite S1.
    assert (Ei : ds_insert s1 = ds_insert s) by exact (dd_key dd_ikey ds_insert s s1 (fun _ => eq_refl) K1).
    assert (Eh : ds_high_water s1 = ds_high_water s) by exact (dd_key dd_ikey ds_high_water s s1 (fun _ => eq_refl) K1).
    assert (HW2 : fw_wf ws hs (set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1))).
    { apply dd_wf_ss_la; [exact HW1 | lia | unfold n; lia | rewrite Ei; lia]. }
    set (s2 := set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1)) in *.
    assert (L2 : ds_lookahead s2 < MIN_LOOKAHEAD).
    { change (ds_lookahead s2) with (MIN_MATCH - 1). unfold MIN_LOOKAHEAD, MAX_MATCH. lia. }
    assert (Ih2 : 0 <= ds_ins_h s2 < 2 ^ 16) by exact Ih1.
    assert (Hw2 : ds_high_water s2 = ds_high_water s) by exact Eh.
    destruct (dd_fw ws hs s2 HW2 L2 Ih2 POW) as (HW3 & Ih3 & Z3 & Hw3 & HC3).
    destruct (IH ws hs (fill_window s2) HW3 Ih3 POW ltac:(lia)) as (HW4 & Ih4 & Hw4 & Z4 & HC4).
    split; [exact HW4|]. split; [exact Ih4|]. split; [exact Hw4|].
    split.
    { rewrite Z4, Z3. unfold s2. rewrite DeflInvFw.fwz_set_lookahead, DeflInvFw.fwz_set_strstart.
      rewrite <- (dd_fwz_ikey s1), K1, dd_fwz_ikey. reflexivity. }
    intros HC0. apply HC4. apply HC3. exact (HC1 HC0).
Qed.

(* ===================================================================== *)
(** ** the loaded state *)
(* ===================================================================== *)

(** the state without the fields the refusal-free prefix of the run writes (head, strstart, block_start, insert, wrap,
    the stream) *)
(*                         (slid      , for       ): 1.4's CLEAR_HASH in that prefix also writes slid, so it is
   zeroed here too *)
Definition dd_wkey (s : deflate_state) : deflate_state :=
  set_slid (set_strm (set_wrap (set_insert (set_block_start (set_strstart (set_head s arr0) 0) 0) 0) 0) cs0) 0.

Local Ltac wk := intros [] *; reflexivity.
Lemma dd_wkey_strm : forall s v, dd_wkey (set_strm s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_wrap : forall s v, dd_wkey (set_wrap s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_head : forall s v, dd_wkey (set_head s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_ss : forall s v, dd_wkey (set_strstart s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_bs : forall s v, dd_wkey (set_block_start s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_ins : forall s v, dd_wkey (set_insert s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_slid : forall s v, dd_wkey (set_slid s v) = dd_wkey s. Proof. wk. Qed.
Lemma dd_wkey_clear_hash : forall s, dd_wkey (clear_hash s) = dd_wkey s.
Proof. intros s. unfold clear_hash. cbv zeta. rewrite dd_wkey_slid, !dd_wkey_head. reflexivity. Qed.

Lemma dd_cells : forall l, (forall x, In x l -> 0 <= x < 256) ->
  forall i, 0 <= i < arr_len (arr_of_list l) -> 0 <= arr_get (arr_of_list l) i < 256.
Proof.
  intros l B i Hi. rewrite arr_len_of_list in Hi. unfold arr_of_list, parr_of_list.
  rewrite (arr_get_upd _ _ _ _ 0).
  destruct ((0 <=? i) && (i <? 0 + zlength l) && arr_inb (arr_make (zlength l) 0) i).
  - apply B. apply nth_In. unfold zlength in Hi. lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma dd_in_zskipn : forall (l : list Z) k x, In x (zskipn k l) -> In x l.
Proof.
  intros l k x H. unfold zskipn in H. revert l H. induction (Z.to_nat k) as [| n IH]; intros l H; [exact H|].
  destruct l as [| a l]; [exact H|]. cbn in H. right. exact (IH l H).
Qed.

Lemma dd_zlength_zskipn : forall (l : list Z) k, 0 <= k <= zlength l -> zlength (zskipn k l) = zlength l - k.
Proof. intros l k Hk. unfold zlength, zskipn in *. rewrite length_skipn. lia. Qed.

Lemma dd_clear_zero : forall s h, arr_len (ds_head s) = ds_hash_size s -> 0 <= h < ds_hash_size s ->
  arr_get (ds_head (clear_hash s)) h = 0.
Proof.
  intros s h L Hh. unfold clear_hash. cbn [ds_head ds_hash_size set_head set_slid]. rewrite arr_get_fill. unfold arr_inb.
  rewrite arr_len_set, L.
  destruct (Z.eq_dec h (ds_hash_size s - 1)) as [E|E].
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with false
      by (symmetry; rewrite !Bool.andb_false_iff, Z.ltb_ge; left; right; lia).
    rewrite E. unfold NIL. apply arr_get_set_same. rewrite L. lia.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (ds_hash_size s - 1)) && ((0 <=? h) && (h <? ds_hash_size s))) with true
      by (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
    reflexivity.
Qed.

Lemma dd_pre_facts : forall s d, let P := dd_pre s d in
  dd_wkey P = dd_wkey s /\ ds_wrap P = 0 /\ ds_head P = ds_head s /\ ds_strstart P = ds_strstart s
  /\ ds_insert P = ds_insert s /\ ds_w_size P = ds_w_size s /\ ds_hash_size P = ds_hash_size s
  /\ cs_input (ds_strm P) = cs_input (ds_strm s) /\ cs_total_in (ds_strm P) = cs_total_in (ds_strm s).
Proof.
  intros s d P. subst P. unfold dd_pre.
  destruct (ds_wrap s =? 1); (split; [rewrite dd_wkey_wrap, ?dd_wkey_strm; reflexivity|]); repeat split; reflexivity.
Qed.

Lemma dd_cut_facts : forall P w d, 0 <= ds_w_size P -> arr_len (ds_head P) = ds_hash_size P ->
  let x := fst (dd_cut P w d) in let d' := snd (dd_cut P w d) in
  dd_wkey x = dd_wkey P /\ ds_strm x = ds_strm P /\ ds_wrap x = ds_wrap P /\ arr_len (ds_head x) = arr_len (ds_head P)
  /\ (forall y, In y d' -> In y d) /\ zlength d' <= ds_w_size P
  /\ ((ds_head x = ds_head P /\ ds_strstart x = ds_strstart P /\ ds_insert x = ds_insert P)
      \/ ((forall h, 0 <= h < ds_hash_size P -> arr_get (ds_head x) h = 0) /\ ds_strstart x = 0 /\ ds_insert x = 0)).
Proof.
  intros P w d Hws Lh x d'. subst x d'. unfold dd_cut. cbv zeta.
  destruct (Z.leb_spec (ds_w_size P) (zlength d)) as [LE|GT].
  - destruct (Z.eqb_spec w 0) as [W0|W0]; cbn [fst snd].
    + assert (Ews : ds_w_size (set_insert (set_block_start (set_strstart (clear_hash P) 0) 0) 0) = ds_w_size P)
        by reflexivity.
      rewrite Ews.
      refine (conj _ (conj eq_refl (conj eq_refl (conj _ (conj (dd_in_zskipn d _) (conj _ _)))))).
      * rewrite dd_wkey_ins, dd_wkey_bs, dd_wkey_ss, dd_wkey_clear_hash. reflexivity.
      * unfold clear_hash. cbn [ds_head set_insert set_block_start set_strstart set_head set_slid].
        rewrite arr_len_fill, arr_len_set. reflexivity.
      * rewrite dd_zlength_zskipn; lia.
      * right. split; [| split; reflexivity]. intros h Hh. exact (dd_clear_zero P h Lh Hh).
    + refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj (dd_in_zskipn d _)
                (conj _ (or_introl (conj eq_refl (conj eq_refl eq_refl))))))))).
      rewrite dd_zlength_zskipn; lia.
  - cbn [fst snd].
    refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun y H => H)
              (conj _ (or_introl (conj eq_refl (conj eq_refl eq_refl))))))))).
    lia.
Qed.

(** the window invariant on a loaded state whose fields outside dd_wkey are the call state's *)
Lemma dd_wf_build : forall s x d', rdi_core s -> ds_lookahead s = 0 -> dd_wkey x = dd_wkey s ->
  u16a (ds_head x) -> arr_len (ds_head x) = ds_hash_size s -> 0 <= ds_insert x <= ds_strstart x ->
  ds_strstart x <= ds_strstart s -> ds_wrap x = 0 -> 0 <= cs_total_in (ds_strm x) < 2 ^ 64 ->
  (forall y, In y d' -> 0 <= y < 256) -> zlength d' <= ds_w_size s ->
  fw_wf (ds_w_size s) (ds_hash_size s) (dd_load x d').
Proof.
  intros s x d' (K & _ & _ & _ & [C] & W & _) L0 KW Uh Lh Hins Hss Wr Ti DB Ld.
  set (L := dd_load x d').
  assert (KL : dd_wkey L = dd_wkey s) by (unfold L, dd_load; rewrite dd_wkey_strm; exact KW).
  pose proof (dd_key dd_wkey ds_w_size s L (fun _ => eq_refl) KL) as Fws.
  pose proof (dd_key dd_wkey ds_window s L (fun _ => eq_refl) KL) as Fwin.
  pose proof (dd_key dd_wkey ds_window_size s L (fun _ => eq_refl) KL) as Fwsz.
  pose proof (dd_key dd_wkey ds_prev s L (fun _ => eq_refl) KL) as Fprev.
  pose proof (dd_key dd_wkey ds_w_mask s L (fun _ => eq_refl) KL) as Fwm.
  pose proof (dd_key dd_wkey ds_hash_size s L (fun _ => eq_refl) KL) as Fhs.
  pose proof (dd_key dd_wkey ds_hash_mask s L (fun _ => eq_refl) KL) as Fhm.
  pose proof (dd_key dd_wkey ds_hash_shift s L (fun _ => eq_refl) KL) as Fhsh.
  pose proof (dd_key dd_wkey ds_lookahead s L (fun _ => eq_refl) KL) as Flook.
  pose proof (dd_key dd_wkey ds_match_start s L (fun _ => eq_refl) KL) as Fms.
  pose proof (dd_key dd_wkey ds_ins_h s L (fun _ => eq_refl) KL) as Fih.
  pose proof (dd_key dd_wkey ds_high_water s L (fun _ => eq_refl) KL) as Fhw.
  assert (Ni : cs_next_in (ds_strm L) = 0) by reflexivity.
  assert (Ai : cs_avail_in (ds_strm L) = zlength d') by reflexivity.
  assert (Inp : cs_input (ds_strm L) = arr_of_list d') by reflexivity.
  assert (TiL : cs_total_in (ds_strm L) = cs_total_in (ds_strm x)) by reflexivity.
  assert (HdL : ds_head L = ds_head x) by reflexivity.
  assert (InsL : ds_insert L = ds_insert x) by reflexivity.
  assert (SsL : ds_strstart L = ds_strstart x) by reflexivity.
  assert (WrL : ds_wrap L = ds_wrap x) by reflexivity.
  assert (P16 : 2 ^ 16 = 65536) by reflexivity. assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  assert (P64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (WSR : 512 <= ds_w_size s <= 32768).
  { rewrite (rk_wsize _ K). pose proof (rk_wbits _ K).
    split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  assert (HSR : 256 <= ds_hash_size s <= 65536).
  { rewrite (rk_hsize _ K). pose proof (rk_hbits _ K).
    split; [change 256 with (2 ^ 8) | change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia. }
  assert (HSH : 0 <= ds_hash_shift s < 32).
  { rewrite (rk_hshift _ K). unfold MIN_MATCH. pose proof (rk_hbits _ K).
    split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
  assert (Zd : 0 <= zlength d') by (unfold zlength; lia).
  pose proof (ct_win _ C) as UW. pose proof (ct_prev _ C) as UP. unfold u8a, u16a in UW, UP, Uh.
  pose proof (rw_wl _ W) as Wl. pose proof (rw_pl_len _ W) as Pl.
  clearbody L.
  constructor.
  - exact Fws.
  - exact WSR.
  - rewrite Fwin. exact Wl.
  - rewrite Fwsz. exact (rk_wsz _ K).
  - rewrite Fprev. exact Pl.
  - rewrite Fwm. exact (rk_wmask _ K).
  - exact Fhs.
  - lia.
  - rewrite HdL. exact Lh.
  - rewrite Fhm. exact (rk_hmask _ K).
  - rewrite Fhsh. exact HSH.
  - rewrite InsL, SsL. exact Hins.
  - rewrite Flook. lia.
  - rewrite Flook, L0, SsL. pose proof (rw_sl _ W). lia.
  - rewrite Fms. exact (rw_ms _ W).
  - rewrite Fih. pose proof (rw_ih _ W). lia.
  - rewrite Fhw. pose proof (rw_hw _ W). lia.
  - rewrite Ni. lia.
  - rewrite Ai. lia.
  - rewrite Ni, Ai, Inp, arr_len_of_list. lia.
  - rewrite TiL. exact Ti.
  - rewrite WrL, Wr. lia.
  - rewrite WrL, Wr. intros X. discriminate X.
  - rewrite WrL, Wr. intros X. discriminate X.
  - rewrite Fwin. intros i Hi. apply UW. lia.
  - rewrite Fprev. intros i Hi. apply UP. lia.
  - rewrite HdL. intros i Hi. apply Uh. lia.
  - rewrite Inp. exact (dd_cells d' DB).
Qed.

Lemma dd_load_facts : forall s d, rdi_core s -> ds_lookahead s = 0 -> 0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  (forall x, In x d -> 0 <= x < 256) ->
  let c := dd_cut (dd_pre s d) (ds_wrap s) d in
  let L := dd_load (fst c) (snd c) in
  fw_wf (ds_w_size s) (ds_hash_size s) L /\ 0 <= ds_ins_h L < 2 ^ 16 /\ ds_high_water L <= 2 * ds_w_size s
  /\ ds_lookahead L = 0
  /\ (ds_level s <> 0 -> exists Ins, hc_inv Ins (ds_strstart L) (ds_w_size s) (ds_head L) (ds_prev L) (ds_hash_size s))
  /\ cs_input (ds_strm (fst c)) = cs_input (ds_strm s).
Proof.
  intros s d R L0 Ti DB c L. subst c L.
  pose proof R as (K & _ & _ & _ & [C] & W & _).
  destruct (dd_pre_facts s d) as (PK & PW & PH & PS & PI & PWS & PHS & PIN & PTI).
  set (P := dd_pre s d) in *.
  assert (Hws0 : 0 <= ds_w_size P) by (rewrite PWS, (rk_wsize _ K); apply Z.pow_nonneg; lia).
  assert (Lh0 : arr_len (ds_head P) = ds_hash_size P) by (rewrite PH, PHS; exact (rw_hl _ W)).
  destruct (dd_cut_facts P (ds_wrap s) d Hws0 Lh0) as (CK & CS & CW & CL & CIN & CLEN & CASE).
  set (x := fst (dd_cut P (ds_wrap s) d)) in *.
  set (d' := snd (dd_cut P (ds_wrap s) d)) in *.
  rewrite PH, PS, PI, PHS in CASE. rewrite PH, (rw_hl _ W) in CL. rewrite PWS in CLEN.
  assert (KX : dd_wkey x = dd_wkey s) by (rewrite CK; exact PK).
  assert (KL : dd_wkey (dd_load x d') = dd_wkey s) by (unfold dd_load; rewrite dd_wkey_strm; exact KX).
  assert (Uh : u16a (ds_head x)).
  { destruct CASE as [(H1 & _ & _) | (H1 & _ & _)].
    - rewrite H1. exact (ct_head _ C).
    - intros i Hi. rewrite CL in Hi. rewrite (H1 i Hi). lia. }
  assert (Hins : 0 <= ds_insert x <= ds_strstart x /\ ds_strstart x <= ds_strstart s).
  { pose proof (rw_ins _ W). pose proof (rw_str _ W).
    destruct CASE as [(_ & H2 & H3) | (_ & H2 & H3)]; rewrite H2, H3; lia. }
  assert (Tx : 0 <= cs_total_in (ds_strm x) < 2 ^ 64) by (rewrite CS, PTI; exact Ti).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply (dd_wf_build s x d' R L0 KX Uh CL (proj1 Hins) (proj2 Hins) ltac:(rewrite CW; exact PW) Tx
             (fun y H => DB y (CIN y H)) CLEN).
  - rewrite (dd_key dd_wkey ds_ins_h s _ (fun _ => eq_refl) KL). pose proof (rw_ih _ W). lia.
  - rewrite (dd_key dd_wkey ds_high_water s _ (fun _ => eq_refl) KL). pose proof (rw_hw _ W). lia.
  - rewrite (dd_key dd_wkey ds_lookahead s _ (fun _ => eq_refl) KL). exact L0.
  - intros Lv.
    rewrite (dd_key dd_wkey ds_prev s _ (fun _ => eq_refl) KL).
    change (ds_strstart (dd_load x d')) with (ds_strstart x). change (ds_head (dd_load x d')) with (ds_head x).
    destruct CASE as [(H1 & H2 & _) | (H1 & H2 & _)].
    + rewrite H1, H2. destruct (rw_hash _ W Lv) as [Ins HC]. exists Ins. rewrite Z.add_0_r in HC. exact HC.
    + exists (fun _ => False). apply hc_inv_empty. exact H1.
  - rewrite CS. exact PIN.
Qed.

(* ===================================================================== *)
(** ** the written fields, over an abstract outer-loop result *)
(* ===================================================================== *)

Lemma dd_fin_win : forall s o sv r, rdi_win s -> fw_wf (ds_w_size s) (ds_hash_size s) o -> 0 <= ds_ins_h o < 2 ^ 16 ->
  ds_high_water o <= 2 * ds_w_size s ->
  (ds_level s <> 0 -> exists Ins, hc_inv Ins (ds_strstart o) (ds_w_size s) (ds_head o) (ds_prev o) (ds_hash_size s)) ->
  r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s -> rdi_win r.
Proof.
  intros s o sv r W HW Ih Hw HC Er E.
  pose proof (dd_key dict_rest ds_status s r (fun _ => eq_refl) E) as Fst.
  pose proof (dd_key dict_rest ds_level s r (fun _ => eq_refl) E) as Flv.
  pose proof (dd_key dict_rest ds_sym_next s r (fun _ => eq_refl) E) as Fsn.
  pose proof (dd_key dict_rest ds_w_size s r (fun _ => eq_refl) E) as Fws.
  pose proof (dd_key dict_rest ds_hash_size s r (fun _ => eq_refl) E) as Fhs.
  assert (R1 : ds_strstart r = ds_strstart o + ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R2 : ds_lookahead r = 0) by (rewrite Er; reflexivity).
  assert (R3 : ds_insert r = ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R4 : ds_block_start r = ds_strstart o + ds_lookahead o) by (rewrite Er; reflexivity).
  assert (R5 : ds_high_water r = ds_high_water o) by (rewrite Er; reflexivity).
  assert (R6 : ds_ins_h r = ds_ins_h o) by (rewrite Er; reflexivity).
  assert (R7 : ds_match_start r = ds_match_start o) by (rewrite Er; reflexivity).
  assert (R8 : ds_match_length r = MIN_MATCH - 1) by (rewrite Er; reflexivity).
  assert (R9 : ds_prev_length r = MIN_MATCH - 1) by (rewrite Er; reflexivity).
  assert (R10 : ds_match_available r = 0) by (rewrite Er; reflexivity).
  assert (R11 : ds_wrap r = ds_wrap s) by (rewrite Er; reflexivity).
  assert (R12 : ds_window r = ds_window o) by (rewrite Er; reflexivity).
  assert (R13 : ds_prev r = ds_prev o) by (rewrite Er; reflexivity).
  assert (R14 : ds_head r = ds_head o) by (rewrite Er; reflexivity).
  pose proof (wf_ins _ _ _ HW) as Oins. pose proof (wf_look _ _ _ HW) as Olook. pose proof (wf_sl _ _ _ HW) as Osl.
  pose proof (wf_ms _ _ _ HW) as Oms. pose proof (wf_wl _ _ _ HW) as Owl. pose proof (wf_pl _ _ _ HW) as Opl.
  pose proof (wf_hl _ _ _ HW) as Ohl. pose proof (wf_hw _ _ _ HW) as Ohw.
  assert (M : MIN_MATCH = 3) by reflexivity. assert (MX : MAX_MATCH = 258) by reflexivity.
  clear Er.
  constructor.
  - rewrite R1. lia.
  - rewrite R2. lia.
  - rewrite R1, R2, Fws. lia.
  - rewrite R3, R1. lia.
  - rewrite R4, R1. lia.
  - rewrite R5, Fws. lia.
  - rewrite R6. exact Ih.
  - rewrite R7. exact Oms.
  - rewrite R8. lia.
  - rewrite R9. lia.
  - left. exact R10.
  - rewrite R10. intros X. discriminate X.
  - intros _ _. rewrite R8. lia.
  - intros _ _. right. exact R9.
  - intros _ _ X. rewrite R8 in X. lia.
  - intros _ _. rewrite R8. lia.
  - intros Lv. rewrite Flv in Lv. destruct (HC Lv) as [Ins H]. unfold dhashb. exists Ins.
    rewrite R1, R14, R13, Fws, Fhs. apply (hc_inv_str_le Ins (ds_strstart o)); [exact H | lia].
  - intros _. exact R2.
  - rewrite R10. intros X. exfalso. apply X. reflexivity.
  - rewrite Fst, R11. exact (rw_gz _ W).
  - rewrite Fst, R11, R2. intros X. split; [exact (proj1 (rw_negwrap _ W X)) | reflexivity].
  - rewrite Fst, R11. exact (rw_initw _ W).
  - rewrite Fst, R2, Fsn. intros X. split; [reflexivity | exact (proj2 (rw_finlook _ W X))].
  - rewrite R12, Fws. exact Owl.
  - rewrite R13, Fws. exact Opl.
  - rewrite R14, Fhs. exact Ohl.
  - rewrite R11. exact (rw_wrap _ W).
Qed.

Lemma dd_fin_cty : forall s o sv r, cty s -> fw_wf (ds_w_size s) (ds_hash_size s) o ->
  r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s -> cs_input sv = cs_input (ds_strm s) -> cty r.
Proof.
  intros s o sv r C HW Er E Ein.
  pose proof (dd_key dict_rest ds_dyn_ltree_fc s r (fun _ => eq_refl) E) as F1.
  pose proof (dd_key dict_rest ds_dyn_ltree_dl s r (fun _ => eq_refl) E) as F2.
  pose proof (dd_key dict_rest ds_dyn_dtree_fc s r (fun _ => eq_refl) E) as F3.
  pose proof (dd_key dict_rest ds_dyn_dtree_dl s r (fun _ => eq_refl) E) as F4.
  pose proof (dd_key dict_rest ds_bl_tree_fc s r (fun _ => eq_refl) E) as F5.
  pose proof (dd_key dict_rest ds_bl_tree_dl s r (fun _ => eq_refl) E) as F6.
  pose proof (dd_key dict_rest ds_bl_count s r (fun _ => eq_refl) E) as F7.
  pose proof (dd_key dict_rest ds_depth s r (fun _ => eq_refl) E) as F8.
  pose proof (dd_key dict_rest ds_pending_buf s r (fun _ => eq_refl) E) as F9.
  assert (Rw : ds_window r = ds_window o) by (rewrite Er; reflexivity).
  assert (Rp : ds_prev r = ds_prev o) by (rewrite Er; reflexivity).
  assert (Rh : ds_head r = ds_head o) by (rewrite Er; reflexivity).
  assert (Ri : cs_input (ds_strm r) = cs_input sv) by (rewrite Er; reflexivity).
  assert (UW : u8a (ds_window o)) by (unfold u8a; rewrite (wf_wl _ _ _ HW); exact (wf_wb _ _ _ HW)).
  assert (UP : u16a (ds_prev o)) by (unfold u16a; rewrite (wf_pl _ _ _ HW); exact (wf_pb _ _ _ HW)).
  assert (UH : u16a (ds_head o)) by (unfold u16a; rewrite (wf_hl _ _ _ HW); exact (wf_hb _ _ _ HW)).
  clear Er.
  destruct C; constructor; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?Rw, ?Rp, ?Rh, ?Ri, ?Ein; assumption.
Qed.

Lemma dd_fin_init : forall s o sv r, rdi_init s -> r = dd_fin o sv (ds_wrap s) -> dict_rest r = dict_rest s ->
  rdi_init r.
Proof.
  intros s o sv r [I] Er E. constructor. unfold init_ok in *.
  rewrite (dd_key dict_rest ds_status s r (fun _ => eq_refl) E), (dd_key dict_rest ds_pending s r (fun _ => eq_refl) E),
    (dd_key dict_rest ds_sym_next s r (fun _ => eq_refl) E).
  assert (Rw : ds_wrap r = ds_wrap s) by (rewrite Er; reflexivity). rewrite Rw. exact I.
Qed.

(* ===================================================================== *)
(** ** deflateSetDictionary *)
(* ===================================================================== *)

(** the run on the call state (its stream the call's) *)
Theorem rdi_core_dict : forall s d, rdi_core s -> ds_lookahead s = 0 -> 0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  (forall x, In x d -> 0 <= x < 256) -> rdi_core (dict_run s d).
Proof.
  intros s d R L0 Ti DB.
  pose proof R as (K & T & B & BI & [C] & W & I).
  pose proof (dict_rest_run s d) as E.
  destruct (dd_load_facts s d R L0 Ti DB) as (HW0 & Ih0 & Hw0 & La0 & HC0 & In0).
  assert (POW : exists k, 0 <= k /\ ds_w_size s = 2 ^ k)
    by (exists (ds_w_bits s); split; [pose proof (rk_wbits _ K); lia | exact (rk_wsize _ K)]).
  set (c := dd_cut (dd_pre s d) (ds_wrap s) d) in *.
  set (L := dd_load (fst c) (snd c)) in *.
  destruct (dd_fw (ds_w_size s) (ds_hash_size s) L HW0 ltac:(rewrite La0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              Ih0 POW) as (HW1 & Ih1 & _ & Hw1 & HC1).
  set (F := fill_window L) in *.
  destruct (dd_outer (Z.to_nat (zlength (snd c) + 2)) (ds_w_size s) (ds_hash_size s) F HW1 Ih1 POW ltac:(lia))
    as (HW2 & Ih2 & Hw2 & _ & HC2).
  set (o := setdict_outer (Z.to_nat (zlength (snd c) + 2)) F) in *.
  assert (Er : dict_run s d = dd_fin o (ds_strm (fst c)) (ds_wrap s)) by exact (dd_run_eq s d).
  assert (HCo : ds_level s <> 0 ->
                exists Ins, hc_inv Ins (ds_strstart o) (ds_w_size s) (ds_head o) (ds_prev o) (ds_hash_size s))
    by (intros Lv; exact (HC2 (HC1 (HC0 Lv)))).
  set (r := dict_run s d) in *.
  unfold rdi_core. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - exact (dd_rest_keep s r E K).
  - exact (dd_rest_tune s r E T).
  - exact (dd_rest_blk s r E B).
  - exact (dd_rest_bits s r E BI).
  - constructor. exact (dd_fin_cty s o (ds_strm (fst c)) r C HW2 Er E In0).
  - exact (dd_fin_win s o (ds_strm (fst c)) r W HW2 Ih2 Hw2 HCo Er E).
  - exact (dd_fin_init s o (ds_strm (fst c)) r I Er E).
Qed.

(** the call state from the driver's: the stream replaced by the call's *)
Lemma rdi_core_strm : forall s st, rdi_core s -> u8a (cs_input st) -> rdi_core (set_strm s st).
Proof.
  intros s st (K & T & B & BI & [C] & W & I) U.
  unfold rdi_core. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - keep_group K.
  - keep_group T.
  - keep_group B.
  - keep_group BI.
  - constructor. destruct C; constructor; assumption.
  - keep_group W.
  - keep_group I.
Qed.

Corollary rdi_core_dict_m : forall s zc dictionary, rdi_core (set_strm s (cstrm_of_call zc)) ->
  (forall x, In x dictionary -> 0 <= x < 256) -> 0 <= zs_total_in (zc_strm zc) < 2 ^ 64 ->
  rdi_core (fst (deflateSetDictionary_m s zc dictionary)).
Proof.
  intros s zc dictionary R DB Ti. destruct (deflateSetDictionary_m s zc dictionary) as [s' zr] eqn:E. cbn [fst].
  destruct (dict_cases s zc dictionary s' zr E) as [(-> & _) | (_ & _ & _ & L0 & -> & _)]; [exact R|].
  exact (rdi_core_dict _ dictionary R L0 Ti DB).
Qed.
