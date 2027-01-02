(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Z.DeflateTaintRelG — the junk (taint) relation at EVERY deflateInit2 geometry (              ,           , r0;
               , mmap-port        names: INVG, cvG, chainG, HWI4G, and the G lemmas).

    Z/DeflateTaintRel pins the 15 / 8 geometry in four places: the INV record (w_bits 15, hash_bits 15, the sizes
    32768 / 65536 / 16384 / 49149 and the array lengths), cv / chain (head and prev index bound 32768, mask 32767),
    HWI4 (window_size 65536) and the lemmas over them.  Here every bound comes from the state:
    - [INVG] = Z.GeoZ.geoZ plus zlib's geometry equations on the state's own fields (w_mask, window_size, hash_mask,
      hash_shift, pending_buf_size, sym_end, the array lengths) and INV's unchanged non-size fields, with
      strstart + lookahead and high_water bounded by window_size;
    - [cvG] / [chainG]: head indices below hash_size, prev indices below w_size, the mask w_mask (the u16 bound
      65536 stays); [RELG] is REL over chainG; [HWI4G] takes the window size.
    aeq, clean and their lemmas are geometry-free and are used from Z/DeflateTaintRel as they are.
    The 15 / 8 instances are lemmas (INV_INVG, chain_chainG, REL_RELG), so files move one at a time.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Z.GeoZ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** 1. The definitions *)

Definition HWI4G (lvl look ss hw wsz : Z) : Prop := lvl = 0 \/ look = 0 \/ Z.min (ss + look + 258) wsz <= hw.
Definition HWIG (s : deflate_state) : Prop :=
  HWI4G (ds_level s) (ds_lookahead s) (ds_strstart s) (ds_high_water s) (ds_window_size s).

Record INVG (s : deflate_state) : Prop := {
  ig_geo : geoZ s;
  ig_wmask : ds_w_mask s = ds_w_size s - 1;
  ig_wsz : ds_window_size s = 2 * ds_w_size s;
  ig_hmask : ds_hash_mask s = ds_hash_size s - 1;
  ig_hshift : ds_hash_shift s = (ds_hash_bits s + MIN_MATCH - 1) / MIN_MATCH;
  ig_pbs : ds_pending_buf_size s = ds_lit_bufsize s * 4;
  ig_symend : ds_sym_end s = (ds_lit_bufsize s - 1) * 3;
  ig_wl : arr_len (ds_window s) = ds_window_size s;
  ig_pl : arr_len (ds_prev s) = ds_w_size s;
  ig_hl : arr_len (ds_head s) = ds_hash_size s;
  ig_bl : arr_len (ds_pending_buf s) = ds_pending_buf_size s;
  ig_tl : arr_len (ds_dyn_ltree_fc s) = 573 /\ arr_len (ds_dyn_ltree_dl s) = 573
          /\ arr_len (ds_dyn_dtree_fc s) = 61 /\ arr_len (ds_dyn_dtree_dl s) = 61
          /\ arr_len (ds_bl_tree_fc s) = 39 /\ arr_len (ds_bl_tree_dl s) = 39
          /\ arr_len (ds_bl_count s) = 16 /\ arr_len (ds_heap s) = 573 /\ arr_len (ds_depth s) = 573;
  ig_ss : 0 <= ds_strstart s;
  ig_look : 0 <= ds_lookahead s;
  ig_ins : 0 <= ds_insert s <= ds_strstart s;
  ig_sl : ds_strstart s + ds_lookahead s <= ds_window_size s;
  ig_hw : 0 <= ds_high_water s <= ds_window_size s;
  ig_ain : 0 <= cs_avail_in (ds_strm s);
  ig_ol : 0 <= ds_opt_len s < 2 ^ 64;
  ig_stl : 0 <= ds_static_len s < 2 ^ 64;
  ig_ml : 0 <= ds_match_length s <= 258;
  ig_pvl : 0 <= ds_prev_length s <= 258;
  ig_strat : 0 <= ds_strategy s <= Z_FIXED;
  ig_pend : 0 <= ds_pending s;
  ig_po : ds_pending s = 0 -> ds_pending_out s = 0;
  ig_aout : 0 <= cs_avail_out (ds_strm s)
}.

(** r1: a stored position is also below the window (v <= 2 wm + 1 = window_size - 1); at 15 / 8 that is the u16 bound
    itself, so cv_cvG is an equivalence, and the slide (v - w_size) keeps it *)
Definition cvG (C : Z -> Prop) (bnd wm v : Z) : Prop :=
  0 <= v < 65536 /\ (v = 0 \/ (v <= bnd /\ v <= 2 * wm + 1 /\ C (Z.land v wm))).
Definition chainG (C : Z -> Prop) (bnd : Z) (s : deflate_state) : Prop :=
  (forall h, 0 <= h < ds_hash_size s -> cvG C bnd (ds_w_mask s) (arr_get (ds_head s) h))
  /\ (forall p, C p -> 0 <= p < ds_w_size s /\ cvG C bnd (ds_w_mask s) (arr_get (ds_prev s) p)).

Record RELG (W C B : Z -> Prop) (bnd : Z) (ms pm : bool) (s1 s2 : deflate_state) : Prop := {
  rg_clean : clean s1 = clean s2;
  rg_win : aeq W (ds_window s1) (ds_window s2);
  rg_head : aeq (fun _ => True) (ds_head s1) (ds_head s2);
  rg_prev : aeq C (ds_prev s1) (ds_prev s2);
  rg_chain : chainG C bnd s1;
  rg_pb : aeq B (ds_pending_buf s1) (ds_pending_buf s2);
  rg_lfc : aeq (fun i => i < L_CODES) (ds_dyn_ltree_fc s1) (ds_dyn_ltree_fc s2);
  rg_dfc : aeq (fun i => i < D_CODES) (ds_dyn_dtree_fc s1) (ds_dyn_dtree_fc s2);
  rg_bfc : aeq (fun i => i < BL_CODES) (ds_bl_tree_fc s1) (ds_bl_tree_fc s2);
  rg_ms : ms = true -> ds_match_start s1 = ds_match_start s2;
  rg_pm : pm = true -> ds_prev_match s1 = ds_prev_match s2;
  rg_g1 : MIN_MATCH <= ds_match_length s1 -> ms = true;
  rg_g2 : MIN_MATCH <= ds_prev_length s1 -> pm = true;
  rg_g3 : pm = true -> ms = true
}.

Ltac dsrG := cbv delta [HWIG chainG] in *; dsr.

(** r2: REL's rel_fields over RELG (the clean fields of s2 rewritten to s1's) *)
Ltac relg_fields R :=
  let E := fresh "EQC" in
  pose proof (rg_clean _ _ _ _ _ _ _ _ R) as E; eqc_fields E; clear E.

(** ** 2. The 15 / 8 instances *)

Lemma INV_INVG : forall s, INV s <-> INVG s /\ ds_w_bits s = 15 /\ ds_hash_bits s = 15.
Proof.
  intros s. split.
  - intros I.
    pose proof (iv_wbits _ I) as Wb. pose proof (iv_hbits _ I) as Hb. pose proof (iv_hshift _ I) as Hs.
    pose proof (iv_wsize _ I) as Ew. pose proof (iv_hsize _ I) as Eh. pose proof (iv_lbs _ I) as El.
    split; [|split; assumption].
    destruct I. constructor; try assumption; try lia.
    + apply (proj2 (geoZ_15_15 s Wb Hb)). split; [exact Ew | split; [exact Eh | exact El]].
    + rewrite Hs, Hb. reflexivity.
  - intros (I & Wb & Hb).
    destruct (proj1 (geoZ_15_15 s Wb Hb) (ig_geo _ I)) as (Ew & Eh & El).
    pose proof (ig_hshift _ I) as Hs.
    destruct I. constructor; try assumption; try lia.
    rewrite Hs, Hb. reflexivity.
Qed.

Lemma cv_cvG : forall C bnd v, cv C bnd v <-> cvG C bnd 32767 v.
Proof.
  intros C bnd v. unfold cv, cvG. split; intros [A B]; split; try exact A.
  - destruct B as [B|[B1 B2]]; [left; exact B | right; split; [exact B1 | split; [lia | exact B2]]].
  - destruct B as [B|[B1 [_ B3]]]; [left; exact B | right; split; [exact B1 | exact B3]].
Qed.

Lemma chain_chainG : forall C bnd s, ds_hash_size s = 32768 -> ds_w_size s = 32768 -> ds_w_mask s = 32767 ->
  chain C bnd s <-> chainG C bnd s.
Proof.
  intros C bnd s Eh Ew Em. unfold chain, chainG. rewrite Eh, Ew, Em.
  split; intros [H1 H2]; split.
  - intros h Hh. apply cv_cvG. apply H1. exact Hh.
  - intros p Cp. destruct (H2 p Cp) as [A X]. split; [exact A | apply cv_cvG; exact X].
  - intros h Hh. apply cv_cvG. apply H1. exact Hh.
  - intros p Cp. destruct (H2 p Cp) as [A X]. split; [exact A | apply cv_cvG; exact X].
Qed.

Lemma REL_RELG : forall W C B bnd ms pm s1 s2,
  ds_hash_size s1 = 32768 -> ds_w_size s1 = 32768 -> ds_w_mask s1 = 32767 ->
  REL W C B bnd ms pm s1 s2 <-> RELG W C B bnd ms pm s1 s2.
Proof.
  intros W C B bnd ms pm s1 s2 Eh Ew Em. split.
  - intros R. destruct R. constructor; try assumption. apply (proj1 (chain_chainG C bnd s1 Eh Ew Em)). assumption.
  - intros R. destruct R. constructor; try assumption. apply (proj2 (chain_chainG C bnd s1 Eh Ew Em)). assumption.
Qed.

Lemma HWI4_HWI4G : forall lvl look ss hw, HWI4 lvl look ss hw <-> HWI4G lvl look ss hw 65536.
Proof. intros. unfold HWI4, HWI4G. tauto. Qed.

(** ** 3. RELG under the setters (REL's proofs, over chainG) *)

Ltac relg_set_tac cl :=
  let EC := fresh "EC" in
  match goal with R : RELG _ _ _ _ _ _ _ _ |- _ =>
    pose proof (rg_clean _ _ _ _ _ _ _ _ R) as EC; destruct R; constructor;
    [rewrite !cl, EC; reflexivity | dsrG; assumption ..]
  end.

Lemma relg_set_status W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_status s1 v) (set_status s2 v).
Proof. intros R. relg_set_tac clean_set_status. Qed.
Lemma relg_set_pending_out W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_pending_out s1 v) (set_pending_out s2 v).
Proof. intros R. relg_set_tac clean_set_pending_out. Qed.
Lemma relg_set_pending W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_pending s1 v) (set_pending s2 v).
Proof. intros R. relg_set_tac clean_set_pending. Qed.
Lemma relg_set_wrap W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_wrap s1 v) (set_wrap s2 v).
Proof. intros R. relg_set_tac clean_set_wrap. Qed.
Lemma relg_set_last_flush W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_last_flush s1 v) (set_last_flush s2 v).
Proof. intros R. relg_set_tac clean_set_last_flush. Qed.
Lemma relg_set_ins_h W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_ins_h s1 v) (set_ins_h s2 v).
Proof. intros R. relg_set_tac clean_set_ins_h. Qed.
Lemma relg_set_block_start W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_block_start s1 v) (set_block_start s2 v).
Proof. intros R. relg_set_tac clean_set_block_start. Qed.
Lemma relg_set_match_length W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> (MIN_MATCH <= v -> ms = true) ->
  RELG W C B bnd ms pm (set_match_length s1 v) (set_match_length s2 v).
Proof. intros R G. relg_set_tac clean_set_match_length. Qed.
Lemma relg_set_match_available W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_match_available s1 v) (set_match_available s2 v).
Proof. intros R. relg_set_tac clean_set_match_available. Qed.
Lemma relg_set_strstart W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_strstart s1 v) (set_strstart s2 v).
Proof. intros R. relg_set_tac clean_set_strstart. Qed.
Lemma relg_set_lookahead W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_lookahead s1 v) (set_lookahead s2 v).
Proof. intros R. relg_set_tac clean_set_lookahead. Qed.
Lemma relg_set_prev_length W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> (MIN_MATCH <= v -> pm = true) ->
  RELG W C B bnd ms pm (set_prev_length s1 v) (set_prev_length s2 v).
Proof. intros R G. relg_set_tac clean_set_prev_length. Qed.
Lemma relg_set_l_max_code W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_l_max_code s1 v) (set_l_max_code s2 v).
Proof. intros R. relg_set_tac clean_set_l_max_code. Qed.
Lemma relg_set_d_max_code W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_d_max_code s1 v) (set_d_max_code s2 v).
Proof. intros R. relg_set_tac clean_set_d_max_code. Qed.
Lemma relg_set_bl_max_code W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_bl_max_code s1 v) (set_bl_max_code s2 v).
Proof. intros R. relg_set_tac clean_set_bl_max_code. Qed.
Lemma relg_set_heap_len W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_heap_len s1 v) (set_heap_len s2 v).
Proof. intros R. relg_set_tac clean_set_heap_len. Qed.
Lemma relg_set_heap_max W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_heap_max s1 v) (set_heap_max s2 v).
Proof. intros R. relg_set_tac clean_set_heap_max. Qed.
Lemma relg_set_sym_next W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_sym_next s1 v) (set_sym_next s2 v).
Proof. intros R. relg_set_tac clean_set_sym_next. Qed.
Lemma relg_set_opt_len W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_opt_len s1 v) (set_opt_len s2 v).
Proof. intros R. relg_set_tac clean_set_opt_len. Qed.
Lemma relg_set_static_len W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_static_len s1 v) (set_static_len s2 v).
Proof. intros R. relg_set_tac clean_set_static_len. Qed.
Lemma relg_set_matches W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_matches s1 v) (set_matches s2 v).
Proof. intros R. relg_set_tac clean_set_matches. Qed.
Lemma relg_set_insert W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_insert s1 v) (set_insert s2 v).
Proof. intros R. relg_set_tac clean_set_insert. Qed.
Lemma relg_set_bi_buf W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_bi_buf s1 v) (set_bi_buf s2 v).
Proof. intros R. relg_set_tac clean_set_bi_buf. Qed.
Lemma relg_set_bi_valid W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_bi_valid s1 v) (set_bi_valid s2 v).
Proof. intros R. relg_set_tac clean_set_bi_valid. Qed.
Lemma relg_set_high_water W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_high_water s1 v) (set_high_water s2 v).
Proof. intros R. relg_set_tac clean_set_high_water. Qed.
Lemma relg_set_strm W C B bnd ms pm s1 s2 v : RELG W C B bnd ms pm s1 s2 -> RELG W C B bnd ms pm (set_strm s1 v) (set_strm s2 v).
Proof. intros R. relg_set_tac clean_set_strm. Qed.

Lemma relg_set_match_start W C B bnd ms pm s1 s2 v1 v2 :
  RELG W C B bnd ms pm s1 s2 -> (ms = true -> v1 = v2) ->
  RELG W C B bnd ms pm (set_match_start s1 v1) (set_match_start s2 v2).
Proof. intros R E. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_prev_match W C B bnd ms pm pm' s1 s2 v1 v2 :
  RELG W C B bnd ms pm s1 s2 -> (pm' = true -> v1 = v2) ->
  (MIN_MATCH <= ds_prev_length s1 -> pm' = true) -> (pm' = true -> ms = true) ->
  RELG W C B bnd ms pm' (set_prev_match s1 v1) (set_prev_match s2 v2).
Proof. intros R E G2 G3. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_window W W' C B bnd ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq W' a1 a2 -> RELG W' C B bnd ms pm (set_window s1 a1) (set_window s2 a2).
Proof. intros R A. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_pending_buf W C B B' bnd ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq B' a1 a2 -> RELG W C B' bnd ms pm (set_pending_buf s1 a1) (set_pending_buf s2 a2).
Proof. intros R A. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_prev W C C' B bnd bnd' ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq C' a1 a2 -> chainG C' bnd' (set_prev s1 a1) ->
  RELG W C' B bnd' ms pm (set_prev s1 a1) (set_prev s2 a2).
Proof. intros R A CH. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_head W C C' B bnd bnd' ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq (fun _ => True) a1 a2 -> aeq C' (ds_prev s1) (ds_prev s2) ->
  chainG C' bnd' (set_head s1 a1) ->
  RELG W C' B bnd' ms pm (set_head s1 a1) (set_head s2 a2).
Proof. intros R A AP CH. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_dyn_ltree_fc W C B bnd ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq (fun i => i < L_CODES) a1 a2 ->
  RELG W C B bnd ms pm (set_dyn_ltree_fc s1 a1) (set_dyn_ltree_fc s2 a2).
Proof. intros R A. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_dyn_dtree_fc W C B bnd ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq (fun i => i < D_CODES) a1 a2 ->
  RELG W C B bnd ms pm (set_dyn_dtree_fc s1 a1) (set_dyn_dtree_fc s2 a2).
Proof. intros R A. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_bl_tree_fc W C B bnd ms pm s1 s2 a1 a2 :
  RELG W C B bnd ms pm s1 s2 -> aeq (fun i => i < BL_CODES) a1 a2 ->
  RELG W C B bnd ms pm (set_bl_tree_fc s1 a1) (set_bl_tree_fc s2 a2).
Proof. intros R A. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_dyn_ltree_dl W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_dyn_ltree_dl s1 a1) (set_dyn_ltree_dl s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_dyn_dtree_dl W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_dyn_dtree_dl s1 a1) (set_dyn_dtree_dl s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_bl_tree_dl W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_bl_tree_dl s1 a1) (set_bl_tree_dl s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_bl_count W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_bl_count s1 a1) (set_bl_count s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_heap W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_heap s1 a1) (set_heap s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.
Lemma relg_set_depth W C B bnd ms pm s1 s2 a1 a2 : RELG W C B bnd ms pm s1 s2 ->
  RELG W C B bnd ms pm (set_depth s1 a1) (set_depth s2 a2).
Proof. intros R. destruct R; constructor; dsrG; assumption. Qed.

Lemma relg_rebnd W C B bnd bnd' ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 -> chainG C bnd' s1 -> RELG W C B bnd' ms pm s1 s2.
Proof. intros R CH. destruct R; constructor; assumption. Qed.

Lemma relg_flags W C B bnd ms ms' pm pm' s1 s2 :
  RELG W C B bnd ms pm s1 s2 ->
  (ms' = true -> ds_match_start s1 = ds_match_start s2) ->
  (pm' = true -> ds_prev_match s1 = ds_prev_match s2) ->
  (MIN_MATCH <= ds_match_length s1 -> ms' = true) ->
  (MIN_MATCH <= ds_prev_length s1 -> pm' = true) ->
  (pm' = true -> ms' = true) ->
  RELG W C B bnd ms' pm' s1 s2.
Proof. intros R ? ? ? ? ?. destruct R; constructor; assumption. Qed.

Lemma relg_weaken W W' C B B' bnd bnd' ms pm s1 s2 :
  RELG W C B bnd ms pm s1 s2 ->
  (forall i, W' i -> W i) -> (forall i, B' i -> B i) -> bnd <= bnd' ->
  RELG W' C B' bnd' ms pm s1 s2.
Proof.
  intros R HW HB Hb. destruct R as [RC RW RH RP [CH CP] RB RL RD RBL RMS RPM RG1 RG2 RG3]. constructor; auto.
  - eapply aeq_mono; eauto.
  - split.
    + intros h Hh. destruct (CH h Hh) as [A Bq]. split; [exact A|].
      destruct Bq as [Bq|[B1 B2]]; [left; exact Bq|right; split; [lia|exact B2]].
    + intros p Cp. destruct (CP p Cp) as [A [A' Bq]]. split; [exact A|]. split; [exact A'|].
      destruct Bq as [Bq|[B1 B2]]; [left; exact Bq|right; split; [lia|exact B2]].
  - eapply aeq_mono; eauto.
Qed.

(** ** 4. INVG under the setters *)

Ltac invg_tac := intros; match goal with I : INVG _ |- _ => destruct I end; constructor; dsrG; solve [assumption | lia].

Lemma INVG_set_status s v : INVG s -> INVG (set_status s v).
Proof. invg_tac. Qed.
Lemma INVG_set_wrap s v : INVG s -> INVG (set_wrap s v).
Proof. invg_tac. Qed.
Lemma INVG_set_last_flush s v : INVG s -> INVG (set_last_flush s v).
Proof. invg_tac. Qed.
Lemma INVG_set_ins_h s v : INVG s -> INVG (set_ins_h s v).
Proof. invg_tac. Qed.
Lemma INVG_set_block_start s v : INVG s -> INVG (set_block_start s v).
Proof. invg_tac. Qed.
Lemma INVG_set_match_length s v : 0 <= v <= 258 -> INVG s -> INVG (set_match_length s v).
Proof. invg_tac. Qed.
Lemma INVG_set_match_available s v : INVG s -> INVG (set_match_available s v).
Proof. invg_tac. Qed.
Lemma INVG_set_prev_length s v : 0 <= v <= 258 -> INVG s -> INVG (set_prev_length s v).
Proof. invg_tac. Qed.
Lemma INVG_set_bi_buf s v : INVG s -> INVG (set_bi_buf s v).
Proof. invg_tac. Qed.
Lemma INVG_set_bi_valid s v : INVG s -> INVG (set_bi_valid s v).
Proof. invg_tac. Qed.
Lemma INVG_set_pending s v : 0 <= v -> (v = 0 -> ds_pending_out s = 0) -> INVG s -> INVG (set_pending s v).
Proof. invg_tac. Qed.
Lemma INVG_set_match_start s v : INVG s -> INVG (set_match_start s v).
Proof. invg_tac. Qed.
Lemma INVG_set_prev_match s v : INVG s -> INVG (set_prev_match s v).
Proof. invg_tac. Qed.
Lemma INVG_set_strstart s v : 0 <= v -> ds_insert s <= v -> v + ds_lookahead s <= ds_window_size s -> INVG s ->
  INVG (set_strstart s v).
Proof. invg_tac. Qed.
Lemma INVG_set_lookahead s v : 0 <= v -> ds_strstart s + v <= ds_window_size s -> INVG s -> INVG (set_lookahead s v).
Proof. invg_tac. Qed.
Lemma INVG_set_insert s v : 0 <= v <= ds_strstart s -> INVG s -> INVG (set_insert s v).
Proof. invg_tac. Qed.
Lemma INVG_set_high_water s v : 0 <= v <= ds_window_size s -> INVG s -> INVG (set_high_water s v).
Proof. invg_tac. Qed.
Lemma INVG_set_strm s v : 0 <= cs_avail_in v -> 0 <= cs_avail_out v -> INVG s -> INVG (set_strm s v).
Proof. invg_tac. Qed.

(** ** 5. HWI4G *)

Lemma HWI4G_lvl0 look ss hw wsz : HWI4G 0 look ss hw wsz.
Proof. left. reflexivity. Qed.
Lemma HWI4G_look0 lvl ss hw wsz : HWI4G lvl 0 ss hw wsz.
Proof. right. left. reflexivity. Qed.
Lemma HWI4G_hw lvl look ss hw wsz : Z.min (ss + look + 258) wsz <= hw -> HWI4G lvl look ss hw wsz.
Proof. intros H. right. right. exact H. Qed.

Lemma HWI4G_shift lvl look ss hw look' ss' hw' wsz :
  HWI4G lvl look ss hw wsz -> 0 <= look' -> (look' = 0 \/ (0 < look /\ ss' + look' <= ss + look)) -> hw <= hw' ->
  HWI4G lvl look' ss' hw' wsz.
Proof.
  unfold HWI4G. intros [H|[H|H]] Hl [X|[X1 X2]] Hh; try (left; exact H); try (right; left; exact X).
  - lia.
  - right. right. lia.
Qed.

Lemma HWI4G_use lvl look ss hw i wsz : HWI4G lvl look ss hw wsz -> lvl <> 0 -> 0 < look -> i <= ss + 258 -> i < wsz ->
  i < Z.max hw (ss + look).
Proof. unfold HWI4G. intros [H|[H|H]] L K Hi Hi'; lia. Qed.
