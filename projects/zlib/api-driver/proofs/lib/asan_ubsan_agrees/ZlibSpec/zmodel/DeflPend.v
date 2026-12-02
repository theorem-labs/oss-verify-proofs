(*                         (the amended P1 of the deflateCopy plan;          's              ): zlib 1.4's deflateCopy
   takes only [Api14.dcopy14_prev_n] entries of [prev]; the rest of the copy's [prev] is the new block's bytes, and the
   model's copy and the twin's copy hold different bytes there.  This text shows, at the model level and with no
   walk, that the partial copy keeps the hash-chain facts, from ONE boundary fact about the source:

     PH s : at level <> 0 there is an inserted set Ins with [hc_inv] at bound strstart and
            [forall p, Ins p -> p < strstart - insert]      (no inserted position among the pending ones).

   - [hc_inv_inter]: two witnesses of hc_inv over the same arrays intersect.  So the twin relation's own witness
     (DRELh's last clause) and PH's give one set with hc_inv, the sharp bound and the agreement on prev: nothing in
     DRELh, dcoreq or hc_inv changes, and the twin's slid plays no part.
   - [dcpy14]: the state Api14.deflateCopy14_m returns on success, its let-chain word for word.
   - [PH_dcpy14], [dhashb_dcpy14]: the copy keeps PH, hence dinvR's hash clause (the model-invariant row's part that
     the partial copy touches).
   - [DREL_dcpy14]: DREL of the two copies (model's oracles gw gp gb, twin's gw' gp' gb'), at EVERY level: at level 0
     DRELh's hash clause is vacuous.
   - [HZn], [HZn_dcpy14]: the level-0 clause in a NEW form (over the arrays after the pending slide, current
     coordinates, with the sharp bound) is kept by the copy.  HZn is THIS text's statement of that form, used here as
     a premise; the layer's form is       's to state (DU/Zd/ZdDeqU.HZ as it stands is NOT kept by the copy at
     level 0 with a pending slide).
   NOT here: that PH and HZn are kept by the other deflate rows (deflate() through the fill, fast and slow loops,
   deflateSetDictionary, deflateParams' level switch): that is the plan's P2. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate DeflateInvHash
  DeflateInv DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** the boundary fact *)
Definition PH (s : deflate_state) : Prop :=
  ds_level s <> 0 ->
  exists Ins, hc_inv Ins (ds_strstart s) (ds_w_size s) (ds_head s) (ds_prev s) (ds_hash_size s)
              /\ (forall p, Ins p -> p < ds_strstart s - ds_insert s)
              /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s + ds_lookahead s).
(*            (      's finding, ruled       ): the THIRD bound. An inserted position has its three hashed bytes
   inside the window's valid data. Without it PH is not kept by deflate() at a level <> 0 (INSERT_STRING reads
   window[p + 2]); with it PH is ZdPhFwU.PH3 under `ds_level s <> 0 ->`. The same bound is in HZn below. *)

(** two witnesses over the same arrays intersect *)
Lemma hc_inv_inter : forall (I1 I2 : Z -> Prop) str ws head prev hs,
  hc_inv I1 str ws head prev hs -> hc_inv I2 str ws head prev hs ->
  hc_inv (fun p => I1 p /\ I2 p) str ws head prev hs.
Proof.
  intros I1 I2 str ws head prev hs H1 H2. unfold hc_inv in *.
  destruct H1 as (A1 & A2 & A3). destruct H2 as (B1 & B2 & B3).
  refine (conj _ (conj _ _)).
  - intros p (P1 & _). exact (A1 p P1).
  - intros h Hh. destruct (A2 h Hh) as [E|E]; [left; exact E|].
    destruct (B2 h Hh) as [F|F]; [left; exact F| right; split; assumption].
  - intros p (P1 & P2) Hp. destruct (A3 p P1 Hp) as [E|E]; [left; exact E|].
    destruct (B3 p P2 Hp) as [F|F]; [left; exact F| right; split; assumption].
Qed.

(** ** arrays that agree below a count that covers every live index *)
Lemma hc_inv_lo : forall (Ins : Z -> Prop) str ws head prev prev' hs n,
  0 < ws -> hc_inv Ins str ws head prev hs ->
  (forall p, Ins p -> p mod ws < n) ->
  (forall i, 0 <= i < n -> i < ws -> arr_get prev' i = arr_get prev i) ->
  hc_inv Ins str ws head prev' hs.
Proof.
  intros Ins str ws head prev prev' hs n Hws H Hn Hg. unfold hc_inv in *. destruct H as (A1 & A2 & A3).
  refine (conj A1 (conj A2 _)).
  intros p Hp Hlt. pose proof (Z.mod_pos_bound p ws Hws) as M.
  rewrite (Hg (p mod ws) (conj (proj1 M) (Hn p Hp)) (proj2 M)). exact (A3 p Hp Hlt).
Qed.

Lemma prev_agree_lo : forall (Ins : Z -> Prop) str ws p1 p2 q1 q2 n1 n2,
  0 < ws -> prev_agree Ins str ws p1 p2 ->
  (forall p, Ins p -> p mod ws < n1) -> (forall p, Ins p -> p mod ws < n2) ->
  (forall i, 0 <= i < n1 -> i < ws -> arr_get q1 i = arr_get p1 i) ->
  (forall i, 0 <= i < n2 -> i < ws -> arr_get q2 i = arr_get p2 i) ->
  prev_agree Ins str ws q1 q2.
Proof.
  intros Ins str ws p1 p2 q1 q2 n1 n2 Hws PA H1 H2 G1 G2. unfold prev_agree in *. intros p Hp Hlt.
  pose proof (Z.mod_pos_bound p ws Hws) as M.
  rewrite (G1 (p mod ws) (conj (proj1 M) (H1 p Hp)) (proj2 M)).
  rewrite (G2 (p mod ws) (conj (proj1 M) (H2 p Hp)) (proj2 M)).
  exact (PA p Hp Hlt).
Qed.

(** every live index is below the copy's count: the count is w_size, or the sharp bound itself and <= w_size *)
Lemma live_lt_count : forall (Ins : Z -> Prop) str ws B n,
  0 < ws -> (forall p, Ins p -> 0 <= p < str) -> (forall p, Ins p -> p < B) ->
  (n = ws \/ (n = B /\ B <= ws)) ->
  forall p, Ins p -> p mod ws < n.
Proof.
  intros Ins str ws B n Hws H0 HB [E|(E & Hle)] p Hp; subst n.
  - exact (proj2 (Z.mod_pos_bound p ws Hws)).
  - pose proof (H0 p Hp) as P0. pose proof (HB p Hp) as PB.
    rewrite Z.mod_small by lia. exact PB.
Qed.

(** ** the model's partial copies, entry by entry *)
Lemma blit_get_lo : forall (junk src : arr) n i, 0 <= i < n -> i < arr_len junk ->
  arr_get (arr_blit junk 0 src 0 n) i = arr_get src i.
Proof.
  intros junk src n i Hi Hl. rewrite arr_get_blit.
  assert (E : (0 <=? i) && (i <? 0 + Z.max 0 n) && arr_inb junk i = true).
  { rewrite !Bool.andb_true_iff. split; [split; [apply Z.leb_le; lia| apply Z.ltb_lt; lia]| apply arr_inb_spec; lia]. }
  rewrite E. f_equal. lia.
Qed.

(* pending_buf: the pending run, then the symbol run, over the new block *)
Lemma blit2_get_run1 : forall (J pb : arr) po pend lb sn i,
  po <= i < po + pend -> 0 <= i < arr_len J ->
  arr_get (arr_blit (arr_blit J po pb po pend) lb pb lb sn) i = arr_get pb i.
Proof.
  intros J pb po pend lb sn i Hi Hl. rewrite arr_get_blit.
  destruct ((lb <=? i) && (i <? lb + Z.max 0 sn) && arr_inb (arr_blit J po pb po pend) i).
  - f_equal. lia.
  - rewrite arr_get_blit.
    assert (E : (po <=? i) && (i <? po + Z.max 0 pend) && arr_inb J i = true).
    { rewrite !Bool.andb_true_iff. split; [split; [apply Z.leb_le; lia| apply Z.ltb_lt; lia]| apply arr_inb_spec; lia]. }
    rewrite E. f_equal. lia.
Qed.

Lemma blit2_get_run2 : forall (J pb : arr) po pend lb sn i,
  lb <= i < lb + sn -> 0 <= i < arr_len J ->
  arr_get (arr_blit (arr_blit J po pb po pend) lb pb lb sn) i = arr_get pb i.
Proof.
  intros J pb po pend lb sn i Hi Hl. rewrite arr_get_blit.
  assert (E : (lb <=? i) && (i <? lb + Z.max 0 sn) && arr_inb (arr_blit J po pb po pend) i = true).
  { rewrite !Bool.andb_true_iff.
    split; [split; [apply Z.leb_le; lia| apply Z.ltb_lt; lia]| apply arr_inb_spec; rewrite arr_len_blit; lia]. }
  rewrite E. f_equal. lia.
Qed.

(** the copy's count of prev entries: all of them, or the sharp bound when that is at most w_size (whatever the
    slid test says, so this holds for the model state and for its twin alike) *)
Lemma dcopy14_prev_n_cases : forall s, 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  Api14.dcopy14_prev_n s = ds_w_size s
  \/ (Api14.dcopy14_prev_n s = ds_strstart s - ds_insert s /\ ds_strstart s - ds_insert s <= ds_w_size s).
Proof.
  intros s R. unfold Api14.dcopy14_prev_n. cbv zeta. rewrite (wrap32_id _ R).
  match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; [left; reflexivity|].
  right. apply Bool.orb_false_iff in E. destruct E as (_ & E). apply Z.ltb_ge in E.
  split; [reflexivity| exact E].
Qed.

(** ** the copy state of Api14.deflateCopy14_m (its let-chain, word for word) *)
Definition dcpy14 (s : deflate_state) (b0 bw bp bh bb : blk) (gw gp gb : Z -> Z) : deflate_state :=
  let d := set_self_blk s b0 in
  let d := set_window_blk
             (set_window d (arr_blit (blk_bytes gw (2 * ds_w_size s)) 0 (ds_window s) 0 (ds_high_water s)))
             (Some bw) in
  let d := set_prev_blk
             (set_prev d (arr_blit (blk_ush gp (ds_w_size s)) 0 (ds_prev s) 0 (Api14.dcopy14_prev_n s)))
             (Some bp) in
  let d := set_head_blk d (Some bh) in
  let pb := arr_blit (blk_bytes gb (ds_lit_bufsize s * 4)) (ds_pending_out s) (ds_pending_buf s)
              (ds_pending_out s) (ds_pending s) in
  let pb := arr_blit pb (ds_lit_bufsize s) (ds_pending_buf s) (ds_lit_bufsize s) (ds_sym_next s) in
  set_pending_buf_blk (set_pending_buf d pb) (Some bb).

(* the projections of a copy, through its eight setters *)
Ltac dcpy14_cbn := unfold dcpy14; cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap
  ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head
  ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
  ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match
  ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl
  ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max
  ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid
  ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid
  set_self_blk set_window_blk set_window set_prev_blk set_prev set_head_blk set_pending_buf_blk set_pending_buf].

Lemma dcpy14_prev : forall s b0 bw bp bh bb gw gp gb,
  ds_prev (dcpy14 s b0 bw bp bh bb gw gp gb)
  = arr_blit (blk_ush gp (ds_w_size s)) 0 (ds_prev s) 0 (Api14.dcopy14_prev_n s).
Proof. reflexivity. Qed.

(** ** the copy keeps the boundary fact, hence the model invariant's hash clause *)
Theorem PH_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  PH s -> 0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  PH (dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb P Hws R. unfold PH in *. dcpy14_cbn.
  intros L. destruct (P L) as (Ins & HI & HB & HL). exists Ins. split; [| split; [exact HB | exact HL]].
  apply (hc_inv_lo Ins _ _ _ (ds_prev s) _ _ (Api14.dcopy14_prev_n s) Hws HI).
  - apply (live_lt_count Ins (ds_strstart s) (ds_w_size s) (ds_strstart s - ds_insert s));
      [exact Hws| exact (proj1 HI)| exact HB| exact (dcopy14_prev_n_cases s R)].
  - intros i Hi Hlt. apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt].
Qed.

Corollary dhashb_dcpy14 : forall s b0 bw bp bh bb gw gp gb,
  PH s -> 0 < ds_w_size s -> 0 <= ds_strstart s - ds_insert s < 2 ^ 32 ->
  ds_level s <> 0 -> dhashb 0 (dcpy14 s b0 bw bp bh bb gw gp gb).
Proof.
  intros s b0 bw bp bh bb gw gp gb P Hws R L.
  destruct (PH_dcpy14 s b0 bw bp bh bb gw gp gb P Hws R L) as (Ins & HI & _).
  unfold dhashb. exists Ins. rewrite Z.add_0_r. exact HI.
Qed.

(** ** the twin relation of the two copies, at every level *)
Theorem DREL_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  DREL s1 s2 -> PH s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
  0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
  0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
  DREL (dcpy14 s1 b0 bw bp bh bb gw gp gb) (dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' D P Hws R HW PO PP LB SY.
  unfold DREL, DRELh in D. destruct D as (C & MS & PM & LEN & AH & AW & AP & ASY & AL & AD & AB & HC).
  pose proof C as C0. unfold dcoreq in C0.
  assert (Ews : ds_w_size s2 = ds_w_size s1) by (injection C0; intros; congruence).
  assert (Ehw : ds_high_water s2 = ds_high_water s1) by (injection C0; intros; congruence).
  assert (Epo : ds_pending_out s2 = ds_pending_out s1) by (injection C0; intros; congruence).
  assert (Epe : ds_pending s2 = ds_pending s1) by (injection C0; intros; congruence).
  assert (Elb : ds_lit_bufsize s2 = ds_lit_bufsize s1) by (injection C0; intros; congruence).
  assert (Esn : ds_sym_next s2 = ds_sym_next s1) by (injection C0; intros; congruence).
  assert (Ess : ds_strstart s2 = ds_strstart s1) by (injection C0; intros; congruence).
  assert (Ein : ds_insert s2 = ds_insert s1) by (injection C0; intros; congruence).
  assert (R2 : 0 <= ds_strstart s2 - ds_insert s2 < 2 ^ 32) by (rewrite Ess, Ein; exact R).
  pose proof (dcopy14_prev_n_cases s1 R) as K1.
  pose proof (dcopy14_prev_n_cases s2 R2) as K2. rewrite Ews, Ess, Ein in K2.
  destruct LEN as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13).
  unfold DREL, DRELh, dcoreq. dcpy14_cbn. rewrite ?Ews, ?Ehw, ?Epo, ?Epe, ?Elb, ?Esn.
  refine (conj _ (conj MS (conj PM (conj _ (conj AH (conj _ (conj _ (conj _ (conj AL (conj AD (conj AB _))))))))))).
  - (* the tuple: the five block ids are the same, the rest is the sources' *)
    (*                      (BASE speed,    ): the 45 field equations rewritten into the goal, then reflexivity;
       congruence over the 45-tuple took 22.4 s cold *)
    clear - C0. injection C0; intros.
    repeat match goal with H : _ = _ |- _ => rewrite H; clear H end.
    reflexivity.
  - (* lengths *)
    refine (conj _ (conj _ (conj L3 (conj _ (conj L5 (conj L6 (conj L7 (conj L8 (conj L9 (conj L10 (conj L11
              (conj L12 L13)))))))))))).
    + rewrite !arr_len_blit. unfold blk_bytes. rewrite !arr_len_init. reflexivity.
    + rewrite !arr_len_blit. unfold blk_ush. rewrite !arr_len_init. reflexivity.
    + rewrite !arr_len_blit. unfold blk_bytes. rewrite !arr_len_init. reflexivity.
  - (* the window's first high_water bytes *)
    unfold agree in *. intros i Hi.
    rewrite !blit_get_lo by (first [exact Hi | unfold blk_bytes; rewrite arr_len_init; lia]).
    exact (AW i Hi).
  - (* the pending run *)
    unfold agree in *. intros i Hi.
    rewrite !blit2_get_run1 by (first [exact Hi | unfold blk_bytes; rewrite arr_len_init; lia]).
    exact (AP i Hi).
  - (* the symbol run *)
    unfold agree in *. intros i Hi.
    rewrite !blit2_get_run2 by (first [exact Hi | unfold blk_bytes; rewrite arr_len_init; lia]).
    exact (ASY i Hi).
  - (* the hash chains: PH's witness and the relation's own, intersected *)
    intros L. destruct (HC L) as (Id & HId & PAd). destruct (P L) as (Is & HIs & HB & _).
    rewrite Z.add_0_r in *.
    pose proof (hc_inv_inter Is Id _ _ _ _ _ HIs HId) as HI.
    assert (HBi : forall p, Is p /\ Id p -> p < ds_strstart s1 - ds_insert s1)
      by (intros p (Hp & _); exact (HB p Hp)).
    pose proof (live_lt_count (fun p => Is p /\ Id p) (ds_strstart s1) (ds_w_size s1)
                  (ds_strstart s1 - ds_insert s1) _ Hws (proj1 HI) HBi K1) as N1.
    pose proof (live_lt_count (fun p => Is p /\ Id p) (ds_strstart s1) (ds_w_size s1)
                  (ds_strstart s1 - ds_insert s1) _ Hws (proj1 HI) HBi K2) as N2.
    exists (fun p => Is p /\ Id p). split.
    + apply (hc_inv_lo _ _ _ _ (ds_prev s1) _ _ (Api14.dcopy14_prev_n s1) Hws HI N1).
      intros i Hi Hlt. apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt].
    + apply (prev_agree_lo _ _ _ (ds_prev s1) (ds_prev s2) _ _ (Api14.dcopy14_prev_n s1) (Api14.dcopy14_prev_n s2)
               Hws).
      * unfold prev_agree in *. intros p (_ & Hp) Hlt. exact (PAd p Hp Hlt).
      * exact N1.
      * exact N2.
      * intros i Hi Hlt. apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt].
      * intros i Hi Hlt. apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt].
Qed.

(** ** the level-0 clause in a form the copy keeps (a PREMISE here; the layer's form is       's to state) *)
(* the array after the slide that level 0 leaves pending (matches = 1): entries below w_size are dead (NIL), the
   others move down by w_size; with no slide pending the array itself *)
Definition pend_view (m ws n : Z) (a : arr) : arr :=
  if m =? 1 then arr_init n (fun i => if ws <=? arr_get a i then arr_get a i - ws else 0) else a.

Definition HZn (s1 s2 : deflate_state) : Prop :=
  ds_level s1 = 0 -> 0 <= ds_matches s1 < 2 ->
  exists Ins,
    hc_inv Ins (ds_strstart s1) (ds_w_size s1)
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_hash_size s1) (ds_head s1))
      (pend_view (ds_matches s1) (ds_w_size s1) (ds_w_size s1) (ds_prev s1)) (ds_hash_size s1)
    /\ (forall p, Ins p -> p < ds_strstart s1 - ds_insert s1)
    /\ (forall p, Ins p -> p + MIN_MATCH <= ds_strstart s1 + ds_lookahead s1)
    /\ prev_agree Ins (ds_strstart s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

(*            (      's question of       ): the agreement clause is on the RAW prev arrays, not on their views.
   With a slide pending the view is not injective on dead entries, so the view form is not kept by the u16 twin
   (ZdNormT). The raw form is stronger: it gives the view form by pend_view_lo. *)
Lemma HZn_view_agree : forall (Ins : Z -> Prop) str ws m (p1 p2 : arr),
  0 < ws -> prev_agree Ins str ws p1 p2 ->
  prev_agree Ins str ws (pend_view m ws ws p1) (pend_view m ws ws p2).
Proof.
  intros Ins str ws m p1 p2 Hws PA. unfold prev_agree in *. intros p Hp Hlt.
  pose proof (Z.mod_pos_bound p ws Hws) as M.
  unfold pend_view. destruct (m =? 1).
  - rewrite !arr_get_init. rewrite (PA p Hp Hlt). reflexivity.
  - exact (PA p Hp Hlt).
Qed.

Lemma pend_view_lo : forall m ws n (a a' : arr) c,
  (forall i, 0 <= i < c -> i < n -> arr_get a' i = arr_get a i) ->
  forall i, 0 <= i < c -> i < n -> arr_get (pend_view m ws n a') i = arr_get (pend_view m ws n a) i.
Proof.
  intros m ws n a a' c H i Hi Hn. unfold pend_view. destruct (m =? 1).
  - rewrite !arr_get_init. rewrite (H i Hi Hn). reflexivity.
  - exact (H i Hi Hn).
Qed.

Theorem HZn_dcpy14 : forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb',
  HZn s1 s2 -> dcoreq s2 = dcoreq s1 ->
  0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 ->
  HZn (dcpy14 s1 b0 bw bp bh bb gw gp gb) (dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Proof.
  intros s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb' HZ C Hws R.
  pose proof C as C0. unfold dcoreq in C0.
  assert (Ews : ds_w_size s2 = ds_w_size s1) by (injection C0; intros; congruence).
  assert (Ess : ds_strstart s2 = ds_strstart s1) by (injection C0; intros; congruence).
  assert (Ein : ds_insert s2 = ds_insert s1) by (injection C0; intros; congruence).
  assert (R2 : 0 <= ds_strstart s2 - ds_insert s2 < 2 ^ 32) by (rewrite Ess, Ein; exact R).
  pose proof (dcopy14_prev_n_cases s1 R) as K1.
  pose proof (dcopy14_prev_n_cases s2 R2) as K2. rewrite Ews, Ess, Ein in K2.
  unfold HZn in *. dcpy14_cbn. rewrite ?Ews.
  intros L M. destruct (HZ L M) as (Ins & HI & HB & HL & PA).
  pose proof (live_lt_count Ins (ds_strstart s1) (ds_w_size s1) (ds_strstart s1 - ds_insert s1) _ Hws
                (proj1 HI) HB K1) as N1.
  pose proof (live_lt_count Ins (ds_strstart s1) (ds_w_size s1) (ds_strstart s1 - ds_insert s1) _ Hws
                (proj1 HI) HB K2) as N2.
  assert (G1 : forall i, 0 <= i < Api14.dcopy14_prev_n s1 -> i < ds_w_size s1 ->
            arr_get (arr_blit (blk_ush gp (ds_w_size s1)) 0 (ds_prev s1) 0 (Api14.dcopy14_prev_n s1)) i
            = arr_get (ds_prev s1) i)
    by (intros i Hi Hlt; apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt]).
  assert (G2 : forall i, 0 <= i < Api14.dcopy14_prev_n s2 -> i < ds_w_size s1 ->
            arr_get (arr_blit (blk_ush gp' (ds_w_size s1)) 0 (ds_prev s2) 0 (Api14.dcopy14_prev_n s2)) i
            = arr_get (ds_prev s2) i)
    by (intros i Hi Hlt; apply blit_get_lo; [exact Hi| unfold blk_ush; rewrite arr_len_init; exact Hlt]).
  exists Ins. split; [| split; [exact HB| split; [exact HL|]]].
  - apply (hc_inv_lo Ins _ _ _ _ _ _ (Api14.dcopy14_prev_n s1) Hws HI N1).
    exact (pend_view_lo _ _ _ _ _ _ G1).
  - apply (prev_agree_lo Ins _ _ _ _ _ _ (Api14.dcopy14_prev_n s1) (Api14.dcopy14_prev_n s2) Hws PA N1 N2).
    + exact G1.
    + exact G2.
Qed.
