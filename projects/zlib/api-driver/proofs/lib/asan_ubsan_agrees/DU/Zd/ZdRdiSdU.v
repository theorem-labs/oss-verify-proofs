(*         (the RDI post of deflateSetDictionary,           ,           item 1): THE PROOF of ZdRdiSdStmtU.RDI_SETDICT.
   The call refuses (the state with the call's stream:        's ZdRdiStrmU.rdi_set_strm) or runs ZdRdiDictU.dict_run on
   the call state. For the run, dsk_rdi's conjuncts come from:
   - DI (no header record):             's group corollary ZdRdiDict2U.rdi_core_dict on the call state, plus the groups
     the call does not write (the frame dict_rest: the bits, the symbol buffer, the header facts), the level-0
     block_start (block_start = strstart after the call) and di_syms' coverage (the call leaves strstart = block_start
     and no pending match), reassembled by DI_groups (the groups are exactly dcfg's and dinv's fields);
   - dwf: DeflInvCore.DI_dwf;
   - with a header record the call runs only at wrap -2, i.e. at FINISH (dsk_rdi's header conjunct). DI of the header
     normalization r_hn: the groups of r_hn's input through the frame (r_hn keeps FINISH and only clears gzhead and,
     maybe, the bits, which no written group reads), the written groups of the run from rdi_wci_dict (rdi_core_dict's
     run over the six groups the run reads, without the bits: a header state's raw bits need not meet rdi_bits);
   - HWI: fill_window's high-water step leaves strstart + lookahead <= high_water, and the run ends in a fill_window;
   - DADLER2: fill_window keeps the adler at wrap 0 (DeflInvFw's fwt); the call's own adler32 update at wrap 1 is
     canonical (AdlerModel.adler32_model_canon);
   - LZ0s: the call leaves match_length = prev_length = MIN_MATCH - 1, no pending match and lookahead 0.
   dd_wf_build6 / dd_load_facts6 / rdi_wci_dict are ZdRdiDict2U's dd_wf_build / dd_load_facts / rdi_core_dict over the
   groups they read (keep, cty, win, init), word for word otherwise. Model-level, image free; U and P share it. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep DeflateSetters OverlayFBS FillWinModel DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateDeqLz DeflInvFw DeflInvCore DeflInvTally
  AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiU ZdRdiDictU ZdRdiDict2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdRdiStrmU ZdRdiSdStmtU.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** small facts *)
(* ===================================================================== *)

(** dsk_rdi reads its stream argument only through the adler *)
Lemma dsk_rdi_adler : forall ds z z', zs_adler z' = zs_adler z -> ZdRdiDefU.dsk_rdi ds z -> ZdRdiDefU.dsk_rdi ds z'.
Proof.
  intros ds z z' E (A & B & C & D & F & G). unfold ZdRdiDefU.dsk_rdi. rewrite E.
  exact (conj A (conj B (conj C (conj D (conj F G))))).
Qed.

(** the call's result stream is the result state's *)
Lemma sd_zr_adler : forall s zc d s' zr, Deflate.deflateSetDictionary_m s zc d = (s', zr) ->
  zs_adler (zr_strm zr) = cs_adler (ds_strm s').
Proof.
  intros s zc d s' zr E. unfold Deflate.deflateSetDictionary_m in E. cbv zeta in E.
  destruct (deflateStateCheck _); [injection E as <- <-; reflexivity|].
  destruct (_ || _ || _); [injection E as <- <-; reflexivity|].
  match type of E with context [match ?e with (_, _) => _ end] => destruct e end.
  injection E as <- <-. reflexivity.
Qed.

Lemma u8a_nil : u8a (arr_of_list (@nil Z)).
Proof. intros i Hi. exact (dd_cells [] (fun x H => match H with end) i Hi). Qed.

Lemma set_strm_eta : forall s, set_strm (zin s) (ds_strm s) = s.
Proof. intros []; reflexivity. Qed.
Lemma set_status_eta : forall s, set_status s (ds_status s) = s.
Proof. intros []; reflexivity. Qed.

Lemma cty_strm : forall s st, cty s -> u8a (cs_input st) -> cty (set_strm s st).
Proof. intros s st C U. destruct C; constructor; assumption. Qed.

(** the frame commutes with the header normalization's setters *)
Lemma dr_gzhead : forall x g, dict_rest (set_gzhead x g) = set_gzhead (dict_rest x) g.
Proof. intros [] g; reflexivity. Qed.
Lemma dr_zb : forall x, dict_rest (ZdRdiDefU.r_zb x) = ZdRdiDefU.r_zb (dict_rest x).
Proof. intros []; reflexivity. Qed.

Lemma dsyms_rest : forall syms s s', dict_rest s' = dict_rest s -> dsyms syms s -> dsyms syms s'.
Proof.
  intros syms s s' E D. assert (D0 : dsyms syms (dict_rest s)) by (destruct D; constructor; assumption).
  rewrite <- E in D0. destruct D0; constructor; assumption.
Qed.

Lemma hdr_rest : forall s s', dict_rest s' = dict_rest s -> rdi_hdr s -> rdi_hdr s'.
Proof.
  intros s s' E H. assert (H0 : rdi_hdr (dict_rest s)) by (destruct H; constructor; assumption).
  rewrite <- E in H0. destruct H0; constructor; assumption.
Qed.

(* ===================================================================== *)
(** ** the groups give DI back *)
(* ===================================================================== *)

Lemma DI_groups : forall s, rdi_core s -> rdi_bs0 s -> rdi_hdr s ->
  (exists syms, dsyms syms s /\ (ds_level s <> 0 -> ds_strstart s - ds_block_start s <= zcovS syms + ds_match_available s)) ->
  dcfg s /\ dinvR 3 0 true s.
Proof.
  intros s (K & T & B & BI & C & W & I) BS H COV.
  destruct K, T, B, BI, C, W, I, BS, H.
  split; constructor; try assumption; intros; auto.
Qed.

(** DI of the target from its groups, through zin *)
Lemma DI_of_zin_groups : forall s, rdi_core (zin s) -> rdi_bs0 (zin s) -> rdi_hdr (zin s) ->
  (exists syms, dsyms syms (zin s)
     /\ (ds_level s <> 0 -> ds_strstart s - ds_block_start s <= zcovS syms + ds_match_available s)) ->
  DI s.
Proof.
  intros s R BS H COV. destruct (DI_groups (zin s) R BS H COV) as (C & I).
  split; [| exact I]. rewrite <- (set_strm_eta s). exact (ZdRdiStrmU.dcfg_set_strm_r _ _ C).
Qed.

(** the groups of a DI state with the call's stream installed *)
Lemma core_call : forall ds c, DI ds -> u8a (cs_input c) -> rdi_core (set_strm ds c).
Proof.
  intros ds c (C & I) U. rewrite <- set_strm_zin. apply rdi_core_strm; [| exact U].
  apply rdi_core_of; [exact I | exact (ZdRdiStrmU.dcfg_set_strm_r ds _ C)].
Qed.

(* ===================================================================== *)
(** ** ZdRdiDict2U's run over the groups it reads *)
(* ===================================================================== *)

Lemma dd_wf_build6 : forall s x d', rdi_keep s -> rdi_cty s -> rdi_win s -> ds_lookahead s = 0 -> dd_wkey x = dd_wkey s ->
  u16a (ds_head x) -> arr_len (ds_head x) = ds_hash_size s -> 0 <= ds_insert x <= ds_strstart x ->
  ds_strstart x <= ds_strstart s -> ds_wrap x = 0 -> 0 <= cs_total_in (ds_strm x) < 2 ^ 64 ->
  (forall y, In y d' -> 0 <= y < 256) -> zlength d' <= ds_w_size s ->
  fw_wf (ds_w_size s) (ds_hash_size s) (dd_load x d').
Proof.
  intros s x d' K [C] W L0 KW Uh Lh Hins Hss Wr Ti DB Ld.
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

Lemma dd_load_facts6 : forall s d, rdi_keep s -> rdi_cty s -> rdi_win s -> ds_lookahead s = 0 ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> (forall x, In x d -> 0 <= x < 256) ->
  let c := dd_cut (dd_pre s d) (ds_wrap s) d in
  let L := dd_load (fst c) (snd c) in
  fw_wf (ds_w_size s) (ds_hash_size s) L /\ 0 <= ds_ins_h L < 2 ^ 16 /\ ds_high_water L <= 2 * ds_w_size s
  /\ ds_lookahead L = 0
  /\ (ds_level s <> 0 -> exists Ins, hc_inv Ins (ds_strstart L) (ds_w_size s) (ds_head L) (ds_prev L) (ds_hash_size s))
  /\ cs_input (ds_strm (fst c)) = cs_input (ds_strm s).
Proof.
  intros s d K CT W L0 Ti DB c L. subst c L.
  pose proof CT as [C].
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
  - apply (dd_wf_build6 s x d' K CT W L0 KX Uh CL (proj1 Hins) (proj2 Hins) ltac:(rewrite CW; exact PW) Tx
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

(** the written groups of the run, from the groups it reads (no bits) *)
Theorem rdi_wci_dict : forall s d, rdi_keep s -> rdi_cty s -> rdi_win s -> rdi_init s -> ds_lookahead s = 0 ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> (forall x, In x d -> 0 <= x < 256) ->
  rdi_cty (dict_run s d) /\ rdi_win (dict_run s d) /\ rdi_init (dict_run s d).
Proof.
  intros s d K CT W I L0 Ti DB.
  pose proof CT as [C].
  pose proof (dict_rest_run s d) as E.
  destruct (dd_load_facts6 s d K CT W L0 Ti DB) as (HW0 & Ih0 & Hw0 & La0 & HC0 & In0).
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
  refine (conj _ (conj _ _)).
  - constructor. exact (dd_fin_cty s o (ds_strm (fst c)) r C HW2 Er E In0).
  - exact (dd_fin_win s o (ds_strm (fst c)) r W HW2 Ih2 Hw2 HCo Er E).
  - exact (dd_fin_init s o (ds_strm (fst c)) r I Er E).
Qed.

(* ===================================================================== *)
(** ** HWI and the adler through the run *)
(* ===================================================================== *)

(** HWI's first half; its second needs lookahead >= MIN_LOOKAHEAD, and the call leaves lookahead 0 *)
Definition HW1 (s : deflate_state) : Prop := ds_strstart s + ds_lookahead s <= ds_high_water s.

(** fill_window's high-water step *)
Lemma fwh_hw1 : forall s, ds_strstart s + ds_lookahead s <= ds_window_size s -> HW1 (fill_window_high s).
Proof.
  intros s H. unfold HW1, fill_window_high. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [L1|L1]; cbv beta iota; [|lia].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2]; cbv beta iota.
  - destruct (Z.ltb_spec WIN_INIT (ds_window_size s - (ds_strstart s + ds_lookahead s))) as [L3|L3]; cbv beta iota;
      cbn [ds_strstart ds_lookahead ds_high_water set_high_water set_window]; unfold WIN_INIT, MAX_MATCH in *; lia.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + WIN_INIT)) as [L4|L4]; cbv beta iota;
      [|lia].
    destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s))
      as [L5|L5]; cbv beta iota; cbn [ds_strstart ds_lookahead ds_high_water set_high_water set_window];
      unfold WIN_INIT, MAX_MATCH in *; lia.
Qed.

(** fill_window: HW1 after it; wrap kept; at wrap 0 the adler kept (DeflInvFw's fwt) *)
Lemma fw_hw_adler : forall ws hs s, fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  HW1 (fill_window s) /\ ds_wrap (fill_window s) = ds_wrap s
  /\ (ds_wrap s = 0 -> cs_adler (ds_strm (fill_window s)) = cs_adler (ds_strm s)).
Proof.
  intros ws hs s HW L Ih POW.
  assert (Hm : 0 <= ds_hash_mask s < 2 ^ 16).
  { rewrite (wf_hmask _ _ _ HW). pose proof (wf_hsr _ _ _ HW). assert (P16 : 2 ^ 16 = 65536) by reflexivity. lia. }
  pose proof (wf_look _ _ _ HW) as L0.
  pose proof (DeflInvFw.fw_loop_facts ws hs 263 s HW L Hm Ih POW
    ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; change (Z.of_nat 263) with 263; lia)) as LF.
  cbv zeta in LF. destruct LF as (HW1' & T1 & WR1 & _).
  pose proof (DeflInvFw.fw_high_facts ws hs _ HW1') as HF. cbv zeta in HF.
  destruct HF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SM2 & W2 & _ & _).
  unfold fill_window. cbv zeta. rewrite (wf_ws _ _ _ HW).
  split; [apply fwh_hw1; rewrite (wf_wsz _ _ _ HW1'); exact (wf_sl _ _ _ HW1')|].
  split; [rewrite W2; exact WR1|].
  intros W0. rewrite SM2. exact (DeflInvFw.t_ad0 _ _ T1 W0).
Qed.

(** the outer insert loop: dd_outer's induction, carrying HW1, the wrap and (at wrap 0) the adler *)
Lemma dd_outer_hw : forall f ws hs s, fw_wf ws hs s -> 0 <= ds_ins_h s < 2 ^ 16 -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  ds_high_water s <= 2 * ws -> HW1 s ->
  let r := setdict_outer f s in
  HW1 r /\ ds_wrap r = ds_wrap s /\ (ds_wrap s = 0 -> cs_adler (ds_strm r) = cs_adler (ds_strm s)).
Proof.
  induction f as [|f IH]; intros ws hs s HW Ih POW Hhw H1 r; subst r.
  - cbn [setdict_outer]. split; [exact H1|]. split; [reflexivity | intros _; reflexivity].
  - rewrite dd_outer_S. destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [LA|LA]; cbv iota;
      [| split; [exact H1|]; split; [reflexivity | intros _; reflexivity]].
    assert (M : MIN_MATCH = 3) by reflexivity.
    set (n := ds_lookahead s - (MIN_MATCH - 1)) in *.
    pose proof (wf_ins _ _ _ HW) as Ins0. pose proof (wf_sl _ _ _ HW) as Sl0.
    destruct (dd_inner (Z.to_nat n) ws hs s (ds_strstart s) n HW Ih POW ltac:(unfold n; lia) ltac:(lia)
                ltac:(unfold n; lia)) as (S1 & HW1' & Ih1 & K1 & _).
    set (s1 := fst (setdict_inner (Z.to_nat n) s (ds_strstart s) n)) in *.
    rewrite S1.
    assert (Ei : ds_insert s1 = ds_insert s) by exact (dd_key dd_ikey ds_insert s s1 (fun _ => eq_refl) K1).
    assert (Eh : ds_high_water s1 = ds_high_water s) by exact (dd_key dd_ikey ds_high_water s s1 (fun _ => eq_refl) K1).
    assert (Ew : ds_wrap s1 = ds_wrap s) by exact (dd_key dd_ikey ds_wrap s s1 (fun _ => eq_refl) K1).
    assert (Es : ds_strm s1 = ds_strm s) by exact (dd_key dd_ikey ds_strm s s1 (fun _ => eq_refl) K1).
    assert (HW2 : fw_wf ws hs (set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1))).
    { apply dd_wf_ss_la; [exact HW1' | lia | unfold n; lia | rewrite Ei; lia]. }
    set (s2 := set_lookahead (set_strstart s1 (ds_strstart s + n)) (MIN_MATCH - 1)) in *.
    assert (L2 : ds_lookahead s2 < MIN_LOOKAHEAD).
    { change (ds_lookahead s2) with (MIN_MATCH - 1). unfold MIN_LOOKAHEAD, MAX_MATCH. lia. }
    assert (Ih2 : 0 <= ds_ins_h s2 < 2 ^ 16) by exact Ih1.
    assert (Hw2 : ds_high_water s2 = ds_high_water s) by exact Eh.
    assert (Ew2 : ds_wrap s2 = ds_wrap s) by exact Ew.
    assert (Es2 : ds_strm s2 = ds_strm s) by exact Es.
    destruct (dd_fw ws hs s2 HW2 L2 Ih2 POW) as (HW3 & Ih3 & _ & Hw3 & _).
    destruct (fw_hw_adler ws hs s2 HW2 L2 Ih2 POW) as (H13 & W3 & A3).
    destruct (IH ws hs (fill_window s2) HW3 Ih3 POW ltac:(lia) H13) as (H14 & W4 & A4).
    split; [exact H14|].
    split; [rewrite W4, W3; exact Ew2|].
    intros W0. rewrite A4 by (rewrite W3, Ew2; exact W0). rewrite A3 by (rewrite Ew2; exact W0). rewrite Es2.
    reflexivity.
Qed.

(** the run: HWI of its result, and its adler (the call's own update at wrap 1, kept otherwise) *)
Lemma run_hwi_adler : forall s d, rdi_keep s -> rdi_cty s -> rdi_win s -> ds_lookahead s = 0 ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> (forall x, In x d -> 0 <= x < 256) ->
  DeflateDeqLz.HWI (dict_run s d)
  /\ cs_adler (ds_strm (dict_run s d))
     = (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) d else cs_adler (ds_strm s)).
Proof.
  intros s d K CT W L0 Ti DB.
  destruct (dd_load_facts6 s d K CT W L0 Ti DB) as (HW0 & Ih0 & Hw0 & La0 & _ & _).
  assert (POW : exists k, 0 <= k /\ ds_w_size s = 2 ^ k)
    by (exists (ds_w_bits s); split; [pose proof (rk_wbits _ K); lia | exact (rk_wsize _ K)]).
  (* the loaded state's wrap and adler *)
  destruct (dd_pre_facts s d) as (_ & PW & PH & _ & _ & PWS & PHS & _ & _).
  assert (Hws0 : 0 <= ds_w_size (dd_pre s d)) by (rewrite PWS, (rk_wsize _ K); apply Z.pow_nonneg; lia).
  assert (Lh0 : arr_len (ds_head (dd_pre s d)) = ds_hash_size (dd_pre s d)) by (rewrite PH, PHS; exact (rw_hl _ W)).
  destruct (dd_cut_facts (dd_pre s d) (ds_wrap s) d Hws0 Lh0) as (_ & CS & CW & _).
  assert (AP : cs_adler (ds_strm (dd_pre s d))
               = (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) d else cs_adler (ds_strm s)))
    by (unfold dd_pre; destruct (ds_wrap s =? 1); reflexivity).
  rewrite (dd_run_eq s d).
  set (c := dd_cut (dd_pre s d) (ds_wrap s) d) in *.
  set (L := dd_load (fst c) (snd c)) in *.
  assert (WL : ds_wrap L = 0) by (change (ds_wrap L) with (ds_wrap (fst c)); rewrite CW; exact PW).
  assert (AL : cs_adler (ds_strm L) = cs_adler (ds_strm (dd_pre s d)))
    by (change (cs_adler (ds_strm L)) with (cs_adler (ds_strm (fst c))); rewrite CS; reflexivity).
  assert (LL : ds_lookahead L < MIN_LOOKAHEAD) by (rewrite La0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
  destruct (dd_fw (ds_w_size s) (ds_hash_size s) L HW0 LL Ih0 POW) as (HW1' & Ih1 & _ & Hw1 & _).
  destruct (fw_hw_adler (ds_w_size s) (ds_hash_size s) L HW0 LL Ih0 POW) as (H1 & WF & AF).
  set (F := fill_window L) in *.
  destruct (dd_outer_hw (Z.to_nat (zlength (snd c) + 2)) (ds_w_size s) (ds_hash_size s) F HW1' Ih1 POW ltac:(lia) H1)
    as (HO & WO & AO).
  set (o := setdict_outer (Z.to_nat (zlength (snd c) + 2)) F) in *.
  assert (E1 : ds_strstart (dd_fin o (ds_strm (fst c)) (ds_wrap s)) = ds_strstart o + ds_lookahead o) by reflexivity.
  assert (E2 : ds_lookahead (dd_fin o (ds_strm (fst c)) (ds_wrap s)) = 0) by reflexivity.
  assert (E3 : ds_high_water (dd_fin o (ds_strm (fst c)) (ds_wrap s)) = ds_high_water o) by reflexivity.
  assert (E4 : cs_adler (ds_strm (dd_fin o (ds_strm (fst c)) (ds_wrap s))) = cs_adler (ds_strm o)) by reflexivity.
  split.
  - unfold DeflateDeqLz.HWI. rewrite E1, E2, E3. unfold HW1 in HO.
    split; [lia | intros _ X; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X; lia].
  - rewrite E4, AO by (rewrite WF; exact WL). rewrite AF by exact WL. rewrite AL. exact AP.
Qed.

(* ===================================================================== *)
(** ** the result's DADLER2 and LZ0s *)
(* ===================================================================== *)

Lemma dadler_upd : forall w a d, ZdRdiDefU.r_dadler2 w a ->
  ZdRdiDefU.r_dadler2 w (if w =? 1 then adler32_upd a d else a).
Proof.
  intros w a d H. destruct (Z.eqb_spec w 1) as [E1|E1]; [| exact H].
  pose proof (AdlerModel.adler32_model_canon a d) as C. split; [exact (proj1 C) | intros _; exact C].
Qed.

Lemma lz0s_reset : forall s, ds_match_length s = MIN_MATCH - 1 -> ds_prev_length s = MIN_MATCH - 1 ->
  ds_match_available s = 0 -> ds_lookahead s = 0 -> ZdRdiDefU.r_lz0s s.
Proof.
  intros s ML PL MA LA. unfold ZdRdiDefU.r_lz0s. rewrite ML, PL, MA, LA. unfold MIN_MATCH.
  split; [right; lia|]. split; [right; lia|]. split; [intros _; lia|].
  split; [intros X; exfalso; exact (X eq_refl) | intros X; lia].
Qed.

(* ===================================================================== *)
(** ** the header normalization at FINISH *)
(* ===================================================================== *)

(** r_hn of a FINISH state: gzhead cleared, and the bits when r_hz says so (the status is kept) *)
Definition hnf (b : bool) (s : deflate_state) : deflate_state :=
  if b then ZdRdiDefU.r_zb (set_gzhead s 0) else set_gzhead s 0.

Lemma r_hn_finish : forall s, ds_status s = FINISH_STATE -> ZdRdiDefU.r_hn s = hnf (ZdRdiDefU.r_hz s) s.
Proof.
  intros s F. unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg, hnf. rewrite F.
  change (ZdRdiDefU.r_hst FINISH_STATE) with FINISH_STATE. rewrite <- F, set_status_eta. reflexivity.
Qed.

Lemma hnf_strm : forall b x c, hnf b (set_strm x c) = set_strm (hnf b x) c.
Proof. intros [] [] c; reflexivity. Qed.
Lemma dr_hnf : forall b x, dict_rest (hnf b x) = hnf b (dict_rest x).
Proof. intros [] x; unfold hnf; [rewrite dr_zb, dr_gzhead | rewrite dr_gzhead]; reflexivity. Qed.
Lemma hnf_ss : forall b x, ds_strstart (hnf b x) = ds_strstart x. Proof. intros [] x; reflexivity. Qed.
Lemma hnf_bs : forall b x, ds_block_start (hnf b x) = ds_block_start x. Proof. intros [] x; reflexivity. Qed.
Lemma hnf_ma : forall b x, ds_match_available (hnf b x) = ds_match_available x. Proof. intros [] x; reflexivity. Qed.

Local Ltac grp H := destruct H; constructor; assumption.
Lemma keep_hnf_back : forall b x, rdi_keep (hnf b x) -> rdi_keep x. Proof. intros [] x H; grp H. Qed.
Lemma cty_hnf_back : forall b x, rdi_cty (hnf b x) -> rdi_cty x.
Proof. intros [] x [H]; constructor; destruct H; constructor; assumption. Qed.
Lemma win_hnf_back : forall b x, rdi_win (hnf b x) -> rdi_win x. Proof. intros [] x H; grp H. Qed.
Lemma init_hnf_back : forall b x, rdi_init (hnf b x) -> rdi_init x. Proof. intros [] x H; grp H. Qed.
Lemma cty_hnf : forall b x, cty x -> cty (hnf b x). Proof. intros [] x H; grp H. Qed.
Lemma win_hnf : forall b x, rdi_win x -> rdi_win (hnf b x). Proof. intros [] x H; grp H. Qed.
Lemma init_hnf : forall b x, rdi_init x -> rdi_init (hnf b x). Proof. intros [] x H; grp H. Qed.
Lemma win_strm : forall x c, rdi_win x -> rdi_win (set_strm x c). Proof. intros x c H; grp H. Qed.
Lemma init_strm : forall x c, rdi_init x -> rdi_init (set_strm x c). Proof. intros x c H; grp H. Qed.

(* ===================================================================== *)
(** ** RDI_SETDICT *)
(* ===================================================================== *)

Theorem rdi_setdict : ZdRdiSdStmtU.RDI_SETDICT.
Proof.
  unfold ZdRdiSdStmtU.RDI_SETDICT. intros ds z d R4 RD DBf Ti. cbv zeta.
  assert (DB : forall x, In x d -> 0 <= x < 256) by (rewrite Forall_forall in DBf; exact DBf).
  set (zc := mkZCall [] 0 z).
  destruct (Deflate.deflateSetDictionary_m ds zc d) as [s' zr] eqn:E. cbn [fst snd].
  pose proof (sd_zr_adler ds zc d s' zr E) as EZ.
  pose proof RD as (DW & D0 & DG & HW & AD & LZ).
  destruct (dict_cases ds zc d s' zr E) as [(-> & _) | (_ & W2 & _ & L0 & -> & _)].
  { apply (dsk_rdi_adler _ z); [rewrite EZ; reflexivity | exact (ZdRdiStrmU.rdi_set_strm ds z _ RD)]. }
  set (s0 := set_strm ds (cstrm_of_call zc)) in *.
  set (r := dict_run s0 d) in *.
  assert (Ti0 : 0 <= cs_total_in (ds_strm s0) < 2 ^ 64) by exact Ti.
  assert (L00 : ds_lookahead s0 = 0) by exact L0.
  assert (U0 : u8a (cs_input (cstrm_of_call zc))) by exact u8a_nil.
  assert (ER0 : dict_rest r = dict_rest ds) by (unfold r; rewrite dict_rest_run; apply dict_rest_strm).
  destruct (dict_written s0 d) as (WW & WL & WPL & WML & WMA & WBS). fold r in WW, WL, WPL, WML, WMA, WBS.
  assert (EG : ds_gzhead r = ds_gzhead ds) by exact (dd_key dict_rest ds_gzhead ds r (fun _ => eq_refl) ER0).
  assert (EST : ds_status r = ds_status ds) by exact (dd_key dict_rest ds_status ds r (fun _ => eq_refl) ER0).
  assert (EW : ds_wrap r = ds_wrap ds) by exact WW.
  assert (LZr : ZdRdiDefU.r_lz0s r) by exact (lz0s_reset r WML WPL WMA WL).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G0].
  - (* no header record: the groups of the call state, the run's corollary, the frame *)
    pose proof (D0 G0) as DIds.
    pose proof (core_call ds (cstrm_of_call zc) DIds U0) as R0. fold s0 in R0.
    pose proof R0 as (K0 & _ & _ & _ & C0 & W0 & _).
    destruct (run_hwi_adler s0 d K0 C0 W0 L00 Ti0 DB) as (HWr & ADr). fold r in HWr, ADr.
    pose proof (rdi_core_dict s0 d R0 L00 Ti0 DB) as Rr. fold r in Rr.
    pose proof Rr as (_ & _ & _ & _ & _ & Wr & _).
    pose proof (rdi_opt_of (zin ds) (proj2 DIds) (ZdRdiStrmU.dcfg_set_strm_r ds _ (proj1 DIds))) as (_ & _ & HD0).
    destruct (di_syms _ _ _ _ (proj2 DIds)) as (syms & DS & _).
    assert (E2 : dict_rest (zin r) = dict_rest (zin ds)) by (unfold zin; rewrite !dict_rest_strm; exact ER0).
    assert (DIr : DI r).
    { apply DI_of_zin_groups.
      - apply rdi_core_strm; [exact Rr | exact u8a_arr0].
      - constructor. intros _. change (0 <= ds_block_start r). rewrite WBS. exact (rw_str _ Wr).
      - exact (hdr_rest _ _ E2 HD0).
      - exists syms. split; [exact (dsyms_rest syms _ _ E2 DS)|].
        intros _. rewrite WBS, WMA. pose proof (DeflInvTally.zcovS_nonneg syms (sy_valid _ _ DS)). lia. }
    unfold ZdRdiDefU.dsk_rdi. rewrite EG, EW.
    split; [intros _; exact (DeflInvCore.DI_dwf r DIr)|].
    split; [intros _; exact DIr|].
    split; [intros G; exfalso; exact (G G0)|].
    split; [exact HWr|].
    split; [rewrite EZ, ADr; exact (dadler_upd _ _ d AD) | exact LZr].
  - (* a header record: wrap -2 at FINISH; DI of the header normalization *)
    destruct (DG G0) as ((DIh & BV & BB & H4 & GZ) & STW & WR).
    assert (FIN : ds_status ds = FINISH_STATE).
    { destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [F|F]; [exact F|]. exfalso. exact (W2 (STW F)). }
    set (b := ZdRdiDefU.r_hz ds) in *.
    rewrite (r_hn_finish ds FIN) in DIh. fold b in DIh.
    pose proof (core_call (hnf b ds) (cstrm_of_call zc) DIh U0) as RH0. rewrite <- hnf_strm in RH0. fold s0 in RH0.
    pose proof RH0 as (KH & _ & _ & _ & CH & WH & IH).
    pose proof (keep_hnf_back b s0 KH) as K0. pose proof (cty_hnf_back b s0 CH) as C0.
    pose proof (win_hnf_back b s0 WH) as W0. pose proof (init_hnf_back b s0 IH) as I0.
    destruct (run_hwi_adler s0 d K0 C0 W0 L00 Ti0 DB) as (HWr & ADr). fold r in HWr, ADr.
    destruct (rdi_wci_dict s0 d K0 C0 W0 I0 L00 Ti0 DB) as ([Cr] & Wr & Ir). fold r in Cr, Wr, Ir.
    (* the groups the call does not write, from the normalized input through the frame *)
    pose proof (rdi_core_of (zin (hnf b ds)) (proj2 DIh) (ZdRdiStrmU.dcfg_set_strm_r _ _ (proj1 DIh))) as RH.
    pose proof RH as (KD & TD & BD & BID & _ & _ & _).
    pose proof (rdi_opt_of (zin (hnf b ds)) (proj2 DIh) (ZdRdiStrmU.dcfg_set_strm_r _ _ (proj1 DIh))) as (_ & _ & HD0).
    destruct (di_syms _ _ _ _ (proj2 DIh)) as (syms & DS & _).
    set (Y := hnf b r).
    assert (E2 : dict_rest (zin Y) = dict_rest (zin (hnf b ds))).
    { unfold zin, Y. rewrite !dict_rest_strm, !dr_hnf, ER0. reflexivity. }
    assert (DIY : DI Y).
    { apply DI_of_zin_groups.
      - unfold rdi_core. refine (conj (dd_rest_keep _ _ E2 KD) (conj (dd_rest_tune _ _ E2 TD)
          (conj (dd_rest_blk _ _ E2 BD) (conj (dd_rest_bits _ _ E2 BID) (conj _ (conj _ _)))))).
        + constructor. apply cty_strm; [exact (cty_hnf b r Cr) | exact u8a_arr0].
        + exact (win_strm _ _ (win_hnf b r Wr)).
        + exact (init_strm _ _ (init_hnf b r Ir)).
      - constructor. intros _. change (0 <= ds_block_start Y). unfold Y. rewrite hnf_bs, WBS. exact (rw_str _ Wr).
      - exact (hdr_rest _ _ E2 HD0).
      - exists syms. split; [exact (dsyms_rest syms _ _ E2 DS)|].
        intros _. unfold Y. rewrite hnf_ss, hnf_bs, hnf_ma, WBS, WMA.
        pose proof (DeflInvTally.zcovS_nonneg syms (sy_valid _ _ DS)). lia. }
    assert (Ehz : ZdRdiDefU.r_hz r = b) by exact (dd_key dict_rest ZdRdiDefU.r_hz ds r (fun _ => eq_refl) ER0).
    assert (FINr : ds_status r = FINISH_STATE) by (rewrite EST; exact FIN).
    assert (DIG : ZdRdiDefU.r_DIG r).
    { split; [rewrite (r_hn_finish r FINr), Ehz; exact DIY|].
      rewrite (dd_key dict_rest ds_bi_valid ds r (fun _ => eq_refl) ER0),
              (dd_key dict_rest ds_bi_buf ds r (fun _ => eq_refl) ER0).
      split; [exact BV|]. split; [exact BB|]. rewrite FINr.
      split; intros X; cbv in X; discriminate X. }
    unfold ZdRdiDefU.dsk_rdi. rewrite EG, EW.
    split; [intros G; exfalso; exact (G0 G)|].
    split; [intros G; exfalso; exact (G0 G)|].
    split; [intros _; split; [exact DIG | split; [intros NF; exfalso; exact (NF FINr) | exact WR]]|].
    split; [exact HWr|].
    split; [rewrite EZ, ADr; exact (dadler_upd _ _ d AD) | exact LZr].
Qed.
