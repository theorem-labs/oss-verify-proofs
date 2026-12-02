(* SPDX-License-Identifier: MIT *)
(** * GzDA.Br_dpq: deflateParams keeps [Br_qz.dinvq] (G, the DP_DINV fix)

    [GzDP.DP_Bridge] takes DP_DINV, "deflateParams keeps the instance's invariant", for an abstract
    [dinv].  At [Br_pat.dinv] it is false when deflateParams switches the compression function; at
    [dinvq := dinv /\ QZ] it holds, with the kit's DX widened by K1 / K2 (patches 530-541):
    - deflateParams switches the function only after its own deflate(Z_BLOCK) left no lookahead and
      strstart = block_start, or on a stream never deflated (last_flush = -2, [Br_qz.PRI]).  There [QZ] bounds
      prev_length and match_length below MIN_MATCH in every mode and [PQ] leaves no pending symbol ([SWQ]); every
      target mode's DX facts follow ([dp_set_sw]);
    - with the function and the strategy unchanged the mode is the same, only the configuration row changes
      ([dp_set_same]);
    - a level-0 state with matches gets its hash slid or cleared first; the new mode's chain fact comes from
      [qz_st] ([dpre_chain]), as in the source's [Z.DeflateParamsZ1] (stored <-> slow only).
    [dparams_dinvq] is DP_DINV at [dinvq], in [DA_ParamsBr.Params]' shape. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeL1 RefDeflSafeI3 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Stmt Br_pat DA_PathBr Br_qz DA_ParamsBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** [dparams_set_level]'s first step: a level-0 state with matches gets its hash slid (matches = 1) or cleared *)
Definition dpre (s : deflate_state) : deflate_state :=
  if Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0) then
    set_matches (if Z.eqb (ds_matches s) 1 then slide_hash s else clear_hash s) 0
  else s.

(** the level change's other steps with configuration row [(g, lz, n, c)], then the strategy *)
Definition dq_cfg (s : deflate_state) (L strategy g lz n c : Z) : deflate_state :=
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level s L) lz) g) n) c)
    strategy.

(** deflateParams' state after its flush (or none), as [DP_Model.deflateParams_core_eq] writes it *)
Definition dp_set (s : deflate_state) (L strategy : Z) : deflate_state :=
  set_strategy (if negb (Z.eqb (ds_level s) L) then dparams_set_level s L else s) strategy.

(** ** The level change, case by case *)

Lemma dp_set_cfg : forall s L strategy g lz n c, DX s -> configuration_table L = (g, lz, n, c) ->
  ds_level s <> 0 \/ ds_level s = L -> dp_set s L strategy = dq_cfg s L strategy g lz n c.
Proof.
  intros s L strategy g lz n c X E H. unfold dp_set, dq_cfg.
  destruct (Z.eqb_spec (ds_level s) L) as [EL|NL]; cbn [negb].
  - pose proof (dx_cfg _ X) as C. rewrite EL, E in C. injection C as C1 C2 C3 C4. subst.
    destruct s; reflexivity.
  - unfold dparams_set_level. rewrite E. cbv beta iota zeta.
    destruct H as [H|H]; [|contradiction].
    replace (ds_level s =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). reflexivity.
Qed.

Lemma dp_set_pre : forall s L strategy g lz n c, configuration_table L = (g, lz, n, c) -> ds_level s <> L ->
  dp_set s L strategy = dq_cfg (dpre s) L strategy g lz n c.
Proof.
  intros s L strategy g lz n c E NL. unfold dp_set, dq_cfg, dparams_set_level, dpre.
  replace (ds_level s =? L) with false by (symmetry; apply Z.eqb_neq; exact NL). cbn [negb].
  rewrite E. reflexivity.
Qed.

Lemma dmode0_iff : forall s, dmode s = 0 <-> ds_level s = 0.
Proof.
  intros s. unfold dmode. destruct (Z.eqb_spec (ds_level s) 0) as [E|E].
  - split; intros _; [exact E | reflexivity].
  - split; [|intros F; contradiction].
    destruct (ds_strategy s =? Z_HUFFMAN_ONLY), (ds_strategy s =? Z_RLE), (ds_level s <=? 3);
      intros F; cbv beta iota in F; discriminate F.
Qed.

(** same strategy and same [configuration_table[level].func]: the same mode *)
Lemma dmode_same_func : forall a b, ds_strategy a = ds_strategy b -> cfunc_id (ds_level a) = cfunc_id (ds_level b) ->
  dmode a = dmode b.
Proof.
  intros a b Hs Hc. unfold dmode, cfunc_id in *. rewrite Hs.
  destruct (ds_level a =? 0), (ds_level b =? 0), (ds_level a <=? 3), (ds_level b <=? 3);
    cbv beta iota in Hc |- *; first [reflexivity | discriminate Hc].
Qed.

(** ** The level-0 hash fix-up *)

Lemma dpre_shape : forall s, dwf s ->
  exists hd pv,
    dpre s = (if Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0) then set_matches (set_prev (set_head s hd) pv) 0
              else s)
    /\ arr_len hd = ds_hash_size s /\ arr_len pv = ds_w_size s
    /\ (forall i, 0 <= i < ds_hash_size s -> 0 <= arr_get hd i < 65536)
    /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get pv i < 65536).
Proof.
  intros s D. pose proof (df_hl _ D) as Lh. pose proof (df_pl _ D) as Lp. pose proof (df_hb _ D) as Bh.
  pose proof (df_pb _ D) as Bp. pose proof (dwf_sizes s D) as (Sw & Sh & _).
  unfold dpre. destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0)).
  - destruct (Z.eqb (ds_matches s) 1).
    + exists (slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) (ds_w_size s)),
             (slide_hash_loop (Z.to_nat (ds_w_size s)) (ds_prev s) (ds_w_size s) (ds_w_size s)).
      split; [rewrite slide_hash_eq; reflexivity|].
      split; [rewrite slide_hash_loop_len; exact Lh|]. split; [rewrite slide_hash_loop_len; exact Lp|].
      split; intros i Hi; (apply slide_hash_loop_wf16; [rewrite Z2Nat.id; lia | lia | intros j Hj | lia]);
        [apply Bh | apply Bp]; lia.
    + exists (arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0), (ds_prev s).
      split; [rewrite clear_hash_eq; destruct s; reflexivity|].
      split; [rewrite arr_len_fill, arr_len_set; exact Lh|]. split; [exact Lp|].
      split; [|exact Bp]. intros i Hi. rewrite (cleared_get _ _ i Lh Hi). lia.
  - exists (ds_head s), (ds_prev s). split; [reflexivity|].
    split; [exact Lh|]. split; [exact Lp|]. split; [exact Bh | exact Bp].
Qed.

Lemma dpre_fields : forall s, dwf s ->
  ds_status (dpre s) = ds_status s /\ ds_wrap (dpre s) = ds_wrap s /\ ds_w_size (dpre s) = ds_w_size s
  /\ ds_hash_size (dpre s) = ds_hash_size s /\ ds_lit_bufsize (dpre s) = ds_lit_bufsize s /\ ds_strm (dpre s) = ds_strm s
  /\ ds_last_flush (dpre s) = ds_last_flush s /\ ds_lookahead (dpre s) = ds_lookahead s
  /\ ds_strstart (dpre s) = ds_strstart s /\ ds_block_start (dpre s) = ds_block_start s
  /\ ds_sym_next (dpre s) = ds_sym_next s /\ ds_match_available (dpre s) = ds_match_available s
  /\ ds_prev_length (dpre s) = ds_prev_length s /\ ds_match_length (dpre s) = ds_match_length s.
Proof.
  intros s D. destruct (dpre_shape s D) as (hd & pv & E & _). rewrite E.
  destruct (_ && _); dsred; repeat split; reflexivity.
Qed.

Lemma dpre_DD : forall s, DD s -> DD (dpre s).
Proof.
  intros s [D X]. destruct (dpre_shape s D) as (hd & pv & E & Lh & Lp & Bh & Bp). rewrite E.
  destruct (Z.eq_dec (ds_level s) 0) as [L0|L0].
  2:{ replace (ds_level s =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0). split; assumption. }
  destruct (_ && _); [|split; assumption].
  pose proof (dx_st0 _ X) as ST0. pose proof (dx_nsym _ X) as NS.
  assert (M0 : dmode s = 0) by (apply dmode0_iff; exact L0).
  split.
  - destruct D; constructor; dsred; assumption.
  - destruct X; constructor; try assumption.
    all: try (match goal with |- 0 <= ds_matches _ <= _ => idtac end; unfold nsym in *; dsred; clear - NS; lia).
    all: try (intros _; destruct (ST0 M0) as (A & B & C & _); dsred; split; [exact A|]; split; [exact B|];
              split; [exact C | lia]).
    all: intros M; exfalso; apply M; apply dmode0_iff; exact L0.
Qed.

(** the fix-up's chain: [qz_st]'s facts, slid or cleared *)
Lemma dpre_chain : forall s, dwf s -> QZ s -> ds_level s = 0 ->
  CHAIN (dpre s) (ds_strstart s - 1) (ds_strstart s - 1).
Proof.
  intros s D Q Hl0. pose proof (dwf_sizes s D) as (Sw & Sh & _).
  assert (Hm0 : dmode s = 0) by (apply dmode0_iff; exact Hl0).
  destruct (qz_st _ Q Hm0) as (_ & _ & C0 & C1).
  unfold dpre. rewrite Hl0. change (0 =? 0) with true. cbn [andb].
  destruct (Z.eqb_spec (ds_matches s) 0) as [M0|M0]; cbn [negb]; [exact (C0 M0)|].
  apply (CHAIN_same (if ds_matches s =? 1 then slide_hash s else clear_hash s)); try reflexivity.
  destruct (Z.eqb_spec (ds_matches s) 1) as [M1|M1].
  - replace (ds_strstart s - 1) with (ds_strstart s + ds_w_size s - 1 - ds_w_size s) by lia.
    apply (CHAIN_slide_hash s _ _ (ds_w_bits s) (C1 M1)).
    + exact (df_wsize _ D).
    + pose proof (df_wbits _ D). lia.
    + exact (df_wmask _ D).
    + exact (df_pl _ D).
    + exact (df_hl _ D).
    + lia.
    + exact (df_hb _ D).
    + exact (df_pb _ D).
  - apply CHAIN_heads0. rewrite clear_hash_eq. dsred. intros h Hh. exact (cleared_get _ _ h (df_hl _ D) Hh).
Qed.

(** ** The state after the level change, from facts about the state before it *)

Lemma cfg_dwf : forall s L strategy g lz n c, dwf s -> 0 <= L <= 9 -> 0 <= strategy <= Z_FIXED ->
  dwf (dq_cfg s L strategy g lz n c).
Proof. intros s L strategy g lz n c D HL HS. unfold dq_cfg. destruct D; constructor; dsred; assumption. Qed.

Lemma cfg_DX : forall s L strategy g lz n c, DX s -> configuration_table L = (g, lz, n, c) ->
  (dmode (dq_cfg s L strategy g lz n c) = 3 -> 0 <= ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH) ->
  (dmode (dq_cfg s L strategy g lz n c) <> 4 -> ds_match_available s = 0) ->
  (dmode (dq_cfg s L strategy g lz n c) = 4 -> 0 <= ds_match_length s
     /\ (ds_match_available s = 1 -> 1 <= ds_strstart s)
     /\ (MIN_MATCH <= ds_match_length s -> ds_match_length s <= ds_lookahead s + 1 /\ 1 <= ds_strstart s
           /\ 2 <= wrap32 (ds_strstart s - ds_match_start s) <= ds_w_size s - MIN_LOOKAHEAD + 1)) ->
  (dmode (dq_cfg s L strategy g lz n c) = 0 ->
     ds_lookahead s = 0 /\ 0 <= ds_block_start s <= ds_strstart s /\ ds_sym_next s = 0 /\ ds_matches s <= 2) ->
  (dmode (dq_cfg s L strategy g lz n c) <> 0 -> 0 <= ds_strstart s - ds_block_start s <= 258 * nsym s + ds_match_available s) ->
  (dmode (dq_cfg s L strategy g lz n c) <> 0 -> CHAIN s (ds_strstart s - 1) (ds_strstart s - 1)) ->
  DX (dq_cfg s L strategy g lz n c).
Proof.
  intros s L strategy g lz n c X E H1 H2 H3 H4 H5 H6.
  destruct X; constructor; try assumption.
  unfold dq_cfg. dsred. symmetry. exact E.
Qed.

Lemma cfg_QZ : forall s L strategy g lz n c,
  (dmode (dq_cfg s L strategy g lz n c) = 0 -> ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH
     /\ (ds_matches s = 0 -> CHAIN s (ds_strstart s - 1) (ds_strstart s - 1))
     /\ (ds_matches s = 1 -> CHAIN s (ds_strstart s + ds_w_size s - 1) (ds_strstart s + ds_w_size s - 1))) ->
  (dmode (dq_cfg s L strategy g lz n c) = 1 \/ dmode (dq_cfg s L strategy g lz n c) = 2 ->
     ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH) ->
  (dmode (dq_cfg s L strategy g lz n c) = 4 -> ds_lookahead s = 0 ->
     ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH) ->
  PQ s -> (ds_last_flush s = -2 -> PRI s) -> QZ (dq_cfg s L strategy g lz n c).
Proof.
  intros s L strategy g lz n c H1 H2 H3 H4 H5. constructor.
  - intros M. destruct (H1 M) as (A & B & C0 & C1). split; [exact A|]. split; [exact B|].
    split; intros EM.
    + apply (CHAIN_same s); try reflexivity. exact (C0 EM).
    + apply (CHAIN_same s); try reflexivity. exact (C1 EM).
  - exact H2.
  - exact H3.
  - exact H4.
  - exact H5.
Qed.

(** the rest of [dinv] is carried by fields the level change keeps *)
Lemma dinvq_cfg : forall s P L strategy g lz n c, dinv s ->
  ds_status P = ds_status s -> ds_wrap P = ds_wrap s -> ds_w_size P = ds_w_size s -> ds_hash_size P = ds_hash_size s ->
  ds_lit_bufsize P = ds_lit_bufsize s -> ds_strm P = ds_strm s ->
  DD (dq_cfg P L strategy g lz n c) /\ QZ (dq_cfg P L strategy g lz n c) -> dinvq (dq_cfg P L strategy g lz n c).
Proof.
  intros s P L strategy g lz n c (_ & [P1 P2] & WS & HS & LBS & ZK) E1 E2 E3 E4 E5 E6 [DD' Q'].
  assert (G1 : ds_status (dq_cfg P L strategy g lz n c) = ds_status s) by exact E1.
  assert (G2 : ds_wrap (dq_cfg P L strategy g lz n c) = ds_wrap s) by exact E2.
  assert (G3 : ds_w_size (dq_cfg P L strategy g lz n c) = ds_w_size s) by exact E3.
  assert (G4 : ds_hash_size (dq_cfg P L strategy g lz n c) = ds_hash_size s) by exact E4.
  assert (G5 : ds_lit_bufsize (dq_cfg P L strategy g lz n c) = ds_lit_bufsize s) by exact E5.
  assert (G6 : ds_strm (dq_cfg P L strategy g lz n c) = ds_strm s) by exact E6.
  split; [|exact Q']. split; [exact DD'|].
  split; [constructor; rewrite ?G1, ?G2; assumption|].
  rewrite G3, G4, G5, G6. split; [exact WS|]. split; [exact HS|]. split; [exact LBS | exact ZK].
Qed.

(** ** A switch: no lookahead, strstart = block_start, no pending symbol, short prev / match lengths *)

Definition SWQ (s : deflate_state) : Prop :=
  ds_lookahead s = 0 /\ ds_strstart s = ds_block_start s /\ ds_sym_next s = 0 /\ ds_match_available s = 0
  /\ ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH.

(** with no lookahead, every mode's prev_length and match_length are below MIN_MATCH *)
Lemma QZ_pm : forall s, DD s -> QZ s -> ds_lookahead s = 0 ->
  ds_prev_length s < MIN_MATCH /\ ds_match_length s < MIN_MATCH.
Proof.
  intros s [_ X] Q L0. pose proof (dmode_range s) as R.
  assert (M : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
  destruct M as [M|[M|[M|[M|M]]]].
  - destruct (qz_st _ Q M) as (A & B & _). split; assumption.
  - exact (qz_hr _ Q (or_introl M)).
  - exact (qz_hr _ Q (or_intror M)).
  - destruct (dx_fast _ X M) as ((_ & A) & B). split; assumption.
  - exact (qz_sl _ Q M L0).
Qed.

(** after deflateParams' own deflate(Z_BLOCK) with nothing left *)
Lemma SWQ_flush : forall s, DD s -> QZ s -> ds_strstart s - ds_block_start s + ds_lookahead s = 0 -> SWQ s.
Proof.
  intros s DDs Q E. pose proof DDs as [D X]. pose proof (df_look _ D) as Lk.
  assert (L0 : ds_lookahead s = 0 /\ ds_strstart s = ds_block_start s).
  { destruct (Z.eq_dec (dmode s) 0) as [M|M].
    - pose proof (dx_st0 _ X M) as (A & B & _). lia.
    - pose proof (dx_ext _ X M) as B. lia. }
  destruct L0 as [L0 SB].
  destruct (qz_pq _ Q) as [[MA SN]|P]; [|lia].
  destruct (QZ_pm s DDs Q L0) as [P1 P2].
  split; [exact L0|]. split; [exact SB|]. split; [exact SN|]. split; [exact MA|]. split; assumption.
Qed.

(** on a stream never deflated *)
Lemma SWQ_fresh : forall s, DD s -> QZ s -> ds_last_flush s = -2 -> SWQ s.
Proof.
  intros s DDs Q E. destruct (qz_pri _ Q E) as (L0 & S0 & B0 & SN & MA & _).
  destruct (QZ_pm s DDs Q L0) as [P1 P2].
  split; [exact L0|]. split; [lia|]. split; [exact SN|]. split; [exact MA|]. split; assumption.
Qed.

(** any target mode from a switch state *)
Lemma cfg_sw : forall P L strategy g lz n c,
  DD P -> SWQ P -> 0 <= L <= 9 -> 0 <= strategy <= Z_FIXED -> configuration_table L = (g, lz, n, c) ->
  (ds_last_flush P = -2 -> PRI P) ->
  (dmode (dq_cfg P L strategy g lz n c) <> 0 -> CHAIN P (ds_strstart P - 1) (ds_strstart P - 1)) ->
  (dmode (dq_cfg P L strategy g lz n c) = 0 ->
     (ds_matches P = 0 -> CHAIN P (ds_strstart P - 1) (ds_strstart P - 1))
     /\ (ds_matches P = 1 -> CHAIN P (ds_strstart P + ds_w_size P - 1) (ds_strstart P + ds_w_size P - 1))) ->
  DD (dq_cfg P L strategy g lz n c) /\ QZ (dq_cfg P L strategy g lz n c).
Proof.
  intros P L strategy g lz n c [D X] (L0 & SB & SN & MA & PL & ML) HL HS E HP HC1 HC0.
  pose proof (dx_pl _ X) as RPL. pose proof (dx_ml _ X) as RML.
  pose proof (dx_matches _ X) as RMT. pose proof (df_strstart _ D) as RSS.
  assert (NS0 : nsym P = 0) by (unfold nsym; rewrite SN; reflexivity).
  split; [split|].
  - apply cfg_dwf; assumption.
  - apply cfg_DX; [exact X | exact E | | | | | | exact HC1].
    + intros _. split; [lia | exact ML].
    + intros _. exact MA.
    + intros _. split; [lia|]. split; [intros F; lia | intros F; exfalso; lia].
    + intros _. split; [exact L0|]. split; [lia|]. split; [exact SN | lia].
    + intros _. lia.
  - apply cfg_QZ.
    + intros M. destruct (HC0 M) as [C0 C1]. split; [exact PL|]. split; [exact ML|]. split; assumption.
    + intros _. split; assumption.
    + intros _ _. split; assumption.
    + left. split; assumption.
    + exact HP.
Qed.

(** ** deflateParams' level change keeps [dinvq] *)

(** after a switch (deflateParams' flush, or a fresh stream) *)
Lemma dp_set_sw : forall s L strategy, dinvq s -> SWQ s -> 0 <= L <= 9 -> 0 <= strategy <= Z_FIXED ->
  dinvq (dp_set s L strategy).
Proof.
  intros s L strategy [HI Q] SW HL HS. pose proof HI as (DDs & _). pose proof DDs as [D X].
  pose proof (dwf_sizes s D) as (Sw & _).
  destruct (configuration_table L) as [[[g lz] n] c] eqn:E.
  destruct (Z.eq_dec (ds_level s) 0) as [O0|O0].
  - destruct (Z.eq_dec L 0) as [N0|N0].
    + (* stored stays stored: only the strategy changes *)
      rewrite (dp_set_cfg s L strategy g lz n c X E (or_intror (eq_trans O0 (eq_sym N0)))).
      refine (dinvq_cfg s s L strategy g lz n c HI eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
      refine (cfg_sw s L strategy g lz n c DDs SW HL HS E (qz_pri _ Q) _ _).
      * intros M. exfalso. apply M. apply dmode0_iff. exact N0.
      * intros _. assert (M0 : dmode s = 0) by (apply dmode0_iff; exact O0).
        destruct (qz_st _ Q M0) as (_ & _ & C0 & C1). split; assumption.
    + (* stored -> another function: the hash fix-up first *)
      rewrite (dp_set_pre s L strategy g lz n c E ltac:(lia)).
      pose proof (dpre_fields s D) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14).
      pose proof (dpre_chain s D Q O0) as CH.
      refine (dinvq_cfg s (dpre s) L strategy g lz n c HI F1 F2 F3 F4 F5 F6 _).
      assert (SWP : SWQ (dpre s)) by (unfold SWQ; rewrite F8, F9, F10, F11, F12, F13, F14; exact SW).
      refine (cfg_sw (dpre s) L strategy g lz n c (dpre_DD s DDs) SWP HL HS E _ _ _).
      * rewrite F7. unfold PRI. rewrite F8, F9, F10, F11, F12, F14. exact (qz_pri _ Q).
      * intros _. rewrite F9. exact CH.
      * intros M. exfalso. apply N0. exact (proj1 (dmode0_iff _) M).
  - (* from a non-stored mode *)
    rewrite (dp_set_cfg s L strategy g lz n c X E (or_introl O0)).
    refine (dinvq_cfg s s L strategy g lz n c HI eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
    assert (CH : CHAIN s (ds_strstart s - 1) (ds_strstart s - 1)).
    { apply (dx_chain _ X). intros M. apply O0. exact (proj1 (dmode0_iff s) M). }
    refine (cfg_sw s L strategy g lz n c DDs SW HL HS E (qz_pri _ Q) (fun _ => CH) _).
    intros _. split; intros _; [exact CH|].
    apply (CHAIN_mono s (ds_strstart s - 1) (ds_strstart s - 1)); [lia | lia | exact CH].
Qed.

(** with the same strategy and function: the same mode, a new configuration row *)
Lemma dp_set_same : forall s L strategy, dinvq s -> 0 <= L <= 9 -> strategy = ds_strategy s ->
  cfunc_id (ds_level s) = cfunc_id L -> dinvq (dp_set s L strategy).
Proof.
  intros s L strategy [HI Q] HL HS HC. pose proof HI as (DDs & _). pose proof DDs as [D X].
  destruct (configuration_table L) as [[[g lz] n] c] eqn:E.
  assert (HO : ds_level s <> 0 \/ ds_level s = L).
  { destruct (Z.eq_dec (ds_level s) 0) as [O0|O0]; [right | left; exact O0].
    rewrite O0, cfunc_id_0 in HC. unfold cfunc_id in HC.
    destruct (Z.eqb_spec L 0) as [N0|N0]; [lia|]. destruct (L <=? 3); discriminate HC. }
  rewrite (dp_set_cfg s L strategy g lz n c X E HO).
  assert (EM : dmode (dq_cfg s L strategy g lz n c) = dmode s).
  { apply dmode_same_func; [exact HS | exact (eq_sym HC)]. }
  refine (dinvq_cfg s s L strategy g lz n c HI eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
  split; [split|].
  - apply cfg_dwf; [exact D | exact HL | rewrite HS; exact (df_strategy _ D)].
  - apply cfg_DX; [exact X | exact E | ..]; rewrite EM;
      [exact (dx_fast _ X) | exact (dx_notslow _ X) | exact (dx_slow _ X) | exact (dx_st0 _ X)
      | exact (dx_ext _ X) | exact (dx_chain _ X)].
  - apply cfg_QZ; rewrite ?EM; [exact (qz_st _ Q) | exact (qz_hr _ Q) | exact (qz_sl _ Q) | exact (qz_pq _ Q)
                               | exact (qz_pri _ Q)].
Qed.

(** ** DP_DINV at [dinvq] *)

Section ParamsQ.
  Variables (x : deflate_state) (level strategy ao : Z).
  Hypothesis HINV : dinvq x.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.

  Let zc := mkZCall [] ao (zstrm_of_cs (ds_strm x)).

  Lemma dpq_zc : dcall_wf zc.
  Proof.
    destruct HINV as ((_ & _ & _ & _ & _ & ZK) & _).
    unfold dcall_wf. change (zc_strm zc) with (zstrm_of_cs (ds_strm x)). change (zc_avail_out zc) with ao.
    change (zc_input zc) with (@nil Z).
    split; [exact ZK|]. split; [lia|]. split; [exact eq_refl | constructor].
  Qed.

  (** the state deflateParams sees *)
  Lemma dpq_x0 : dinvq (dp_x0 x ao).
  Proof.
    destruct HINV as ((DDs & P & WS & HS & LBS & ZK) & Q). split.
    - split; [exact (DD_set_strm _ _ DDs)|]. split; [exact (PATG4_set_strm _ _ P)|].
      split; [exact WS|]. split; [exact HS|]. split; [exact LBS | exact ZK].
    - destruct Q; constructor; assumption.
  Qed.

  (** DP_DINV: deflateParams keeps [dinvq]; [GzDP.DP_Bridge]'s hypothesis at [dinv := dinvq]. *)
  Theorem dparams_dinvq : dinvq (fst (deflateParams_core (dp_x0 x ao) level strategy)).
  Proof.
    pose proof dpq_x0 as Q0. pose proof Q0 as ((DD0 & _) & _). pose proof DD0 as [D0 X0].
    destruct (dp_valid_dec level strategy) as [[HL HS4]|HV].
    2:{ rewrite (deflateParams_core_bad _ level strategy (df_status _ D0) HV). exact Q0. }
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4).
    destruct (dparams_flushes (dp_x0 x ao) (dp_level level) strategy) eqn:EF.
    - pose proof (deflate_core_dinvq x zc 5) as H.
      repeat match type of H with
             | ?A -> _ => let A' := fresh "A" in
                          assert (A' : A) by first [ exact (proj1 HINV) | exact (proj2 HINV) | exact dpq_zc
                                                   | (unfold Z_BLOCK; lia) | exact (proj2 HAO) | exact eq_refl ];
                          specialize (H A'); clear A'
             end.
      change (dinvq (fst (deflate_core (dp_x0 x ao) Z_BLOCK))) in H.
      revert H. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err] H1. cbn [fst snd] in H1 |- *.
      destruct (err =? Z_STREAM_ERROR); cbn [fst]; [exact H1|].
      destruct (_ || _) eqn:EB; cbn [fst]; [exact H1|].
      apply orb_false_iff in EB. destruct EB as [_ EB2]. apply negb_false_iff, Z.eqb_eq in EB2.
      change (dinvq (dp_set s1 (dp_level level) strategy)).
      destruct H1 as [HI1 Q1]. pose proof HI1 as (DD1 & _).
      apply dp_set_sw; [split; assumption | exact (SWQ_flush s1 DD1 Q1 EB2) | exact HL | exact HS4].
    - cbn [fst]. change (dinvq (dp_set (dp_x0 x ao) (dp_level level) strategy)).
      unfold dparams_flushes in EF. apply andb_false_iff in EF. destruct EF as [EF|EF].
      + apply orb_false_iff in EF. destruct EF as [A B].
        apply negb_false_iff, Z.eqb_eq in A. apply negb_false_iff, Z.eqb_eq in B.
        exact (dp_set_same (dp_x0 x ao) (dp_level level) strategy Q0 HL A B).
      + apply negb_false_iff, Z.eqb_eq in EF.
        exact (dp_set_sw (dp_x0 x ao) (dp_level level) strategy Q0 (SWQ_fresh _ DD0 (proj2 Q0) EF) HL HS4).
  Qed.
End ParamsQ.

(** ** The instance's other facts at [dinvq], in [GzW.DSpecsI]'s shapes (its [dinv_st] .. [dinv_core], and
    [DA_PathBr.dinv_reset]), so that its switch from [dinv] to [dinvq] changes names only *)

Lemma dinvq_st : forall x, dinvq x -> ds_status x = 57 \/ ds_status x = 113 \/ ds_status x = 666.
Proof. intros x ((_ & P & _) & _). exact (PATG4_st x P). Qed.

Lemma dinvq_ok : forall x, dinvq x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Proof.
  intros x (((W & _) & _ & WS & HS & _) & _).
  split; [exact (df_status _ W)|]. split; [exact (df_wrap _ W)|]. split; [exact (df_level _ W)|]. split; assumption.
Qed.

Lemma dinvq_zok : forall x, dinvq x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & _ & _ & _ & Z) & _). exact Z. Qed.

Lemma dinvq_path : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  defl_pathg4 (zc_input zc) flush (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)
              (DeflateState.set_strm ds (cstrm_of_call zc)).
Proof. intros ds zc flush HI HZ HF HL HA. exact (defl_pathg4_intro ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_core : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinvq x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros ds zc flush [HI HQ] HZ HF HL HA. cbv zeta.
  pose proof (deflate_core_dinvq ds zc flush HI HQ HZ HF HL HA) as DQ.
  destruct (deflate_core_dinv ds zc flush HI HZ HF HL HA) as (_ & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact DQ|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1 | exact RC].
Qed.

Lemma dinvq_reset_q : forall ds, dinvq ds -> dinvq (fst (deflateReset ds)).
Proof. intros ds [HI _]. exact (dinvq_reset ds HI). Qed.
