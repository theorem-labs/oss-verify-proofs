(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateReset14 () := "I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z>DeflateReset149lm_init_cC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z9DeflateLzCconfiguration_tableC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState8ds_level".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* the agreement proofs compare records field by field; arr_fill / arr_set at the trees' concrete lengths (L_CODES
   ...) would otherwise be unrolled by conversion before their (convertible) arguments are compared *)
Local Opaque arr_fill arr_set.

(** ** The 1.4 text *)

(** the lines 1.3.1 and 1.4 share, through [last_flush = -2] *)
Definition rk_prefix (s : deflate_state) : deflate_state :=
  let st := ds_strm s in
  let st := cset_total_in st 0 in
  let st := cset_total_out st 0 in
  let st := cset_msg st MSG_NULL in
  let st := cset_data_type st Z_UNKNOWN in
  let s := set_strm s st in
  let s := set_pending s 0 in
  let s := set_pending_out s 0 in
  let s := if Z.ltb (ds_wrap s) 0 then set_wrap s (- ds_wrap s) else s in
  let s := set_status s (if Z.eqb (ds_wrap s) 2 then GZIP_STATE else INIT_STATE) in
  let s := set_strm s (cset_adler (ds_strm s) (if Z.eqb (ds_wrap s) 2 then crc32_init else adler32_init)) in
  set_last_flush s (-2).

Definition deflateResetKeep14 (s : deflate_state) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := rk_prefix s in
    let s := set_gzhead s 0 in
    let matches := if Z.eqb (ds_level s) 0 then ds_matches s else 0 in
    let s := tr_init s in
    let s := set_matches s matches in
    (* the binary loads strstart as an unsigned word (lwu 172(s) at 0x8dddc) and stores it as the long block_start *)
    let s := set_block_start s (ds_strstart s mod 2 ^ 32) in
    let s := set_lookahead s 0 in
    let s := set_match_length s (MIN_MATCH - 1) in
    let s := set_prev_length s (MIN_MATCH - 1) in
    let s := set_match_available s 0 in
    (s, Z_OK).

(** lm_init's body at a given configuration row (the 1.3.1 one, and 1.4's with [matches = 0]) *)
Definition lm_init_c (cfg : Z * Z * Z * Z) (s : deflate_state) : deflate_state :=
  let s := set_window_size s (2 * ds_w_size s) in
  let s := clear_hash s in
  let '(good, lazy, nice, chain) := cfg in
  let s := set_max_lazy_match s lazy in
  let s := set_good_match s good in
  let s := set_nice_match s nice in
  let s := set_max_chain_length s chain in
  let s := set_strstart s 0 in
  let s := set_block_start s 0 in
  let s := set_lookahead s 0 in
  let s := set_insert s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  set_ins_h s 0.

Definition lm_init14_c (cfg : Z * Z * Z * Z) (s : deflate_state) : deflate_state :=
  let s := set_window_size s (2 * ds_w_size s) in
  let s := clear_hash s in
  let s := set_matches s 0 in
  let '(good, lazy, nice, chain) := cfg in
  let s := set_max_lazy_match s lazy in
  let s := set_good_match s good in
  let s := set_nice_match s nice in
  let s := set_max_chain_length s chain in
  let s := set_strstart s 0 in
  let s := set_block_start s 0 in
  let s := set_lookahead s 0 in
  let s := set_insert s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  set_ins_h s 0.

Definition lm_init14 (s : deflate_state) : deflate_state := lm_init14_c (configuration_table (ds_level s)) s.

Definition deflateReset14 (s : deflate_state) : deflate_state * Z :=
  let '(s, ret) := deflateResetKeep14 s in
  if Z.eqb ret Z_OK then (lm_init14 s, ret) else (s, ret).

(** ** Agreement with the 1.3.1 row *)

Lemma lm_init_cfg : forall s, lm_init s = lm_init_c (configuration_table (ds_level s)) s.
Proof. ltac2:(KReplay.run1 (kr_t_DeflateReset14 ()) [] "p%1p'2g0000S10g001dQ10g002>g003ng005cf0O1O1f0O2O2i201spB0120o").
Qed.

Lemma deflateResetKeep_prefix : forall s, deflateStateCheck s = false ->
  deflateResetKeep s = (tr_init (rk_prefix s), Z_OK).
Proof. intros s H. unfold deflateResetKeep, rk_prefix. rewrite H. reflexivity. Qed.

Lemma rk_prefix_keeps : forall s,
  ds_level (rk_prefix s) = ds_level s /\ ds_matches (rk_prefix s) = ds_matches s
  /\ ds_strstart (rk_prefix s) = ds_strstart s.
Proof. intros s. unfold rk_prefix. cbv zeta. destruct (_ <? 0); repeat split; reflexivity. Qed.

Lemma deflateResetKeep14_eq : forall s,
  deflateResetKeep14 s
  = let '(s', ret) := deflateResetKeep s in
    if Z.eqb ret Z_OK
    then (set_match_available
            (set_prev_length
               (set_match_length
                  (set_lookahead
                     (set_block_start
                        (set_matches (set_gzhead s' 0) (if Z.eqb (ds_level s) 0 then ds_matches s else 0))
                        (ds_strstart s mod 2 ^ 32))
                     0)
                  (MIN_MATCH - 1))
               (MIN_MATCH - 1))
            0, ret)
    else (s', ret).
Proof.
  intros s. unfold deflateResetKeep14. destruct (deflateStateCheck s) eqn:H.
  - unfold deflateResetKeep. rewrite H. reflexivity.
  - rewrite (deflateResetKeep_prefix s H).
    destruct (rk_prefix_keeps s) as (E1 & E2 & E3). rewrite <- E1, <- E2, <- E3. clear E1 E2 E3.
    generalize (rk_prefix s) as p. intros p.
    (* full reduction except the arrays' fill / set first: unification on the unreduced records unrolls them; and
       except Z.modulo: unfolded at the concrete 2^32 it expands Z.pos_sub over the stuck strstart exponentially *)
    cbv beta iota zeta delta -[arr_fill arr_set Z.modulo]. reflexivity.
Qed.

(* the level is untouched by the reset's stores (by full reduction: [change] here unrolls the arrays) *)
Lemma reset_level_keep : forall p m b,
  ds_level (set_match_available (set_prev_length (set_match_length (set_lookahead
    (set_block_start (set_matches (set_gzhead (tr_init p) 0) m) b) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0)
  = ds_level p.
Proof. intros p m b. cbv beta iota zeta delta -[arr_fill arr_set]. reflexivity. Qed.

Lemma tr_init_level : forall p, ds_level (tr_init p) = ds_level p.
Proof. intros p. cbv beta iota zeta delta -[arr_fill arr_set]. reflexivity. Qed.

Lemma lm_init14_reset_agree : forall p m b,
  lm_init14 (set_match_available (set_prev_length (set_match_length (set_lookahead
    (set_block_start (set_matches (set_gzhead (tr_init p) 0) m) b) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0)
  = set_gzhead (lm_init (tr_init p)) 0.
Proof.
  intros p m b. unfold lm_init14. rewrite lm_init_cfg.
  rewrite (reset_level_keep p m b), (tr_init_level p).
  destruct (configuration_table (ds_level p)) as [[[g l] n] c].
  (* full reduction except the arrays' fill / set, then syntactic equality (unification on the unreduced records
     unrolls them; measured: > 300 s vs about 4 s) *)
  cbv beta iota zeta delta -[arr_fill arr_set]. reflexivity.
Qed.

Lemma deflateReset14_eq : forall s,
  deflateReset14 s
  = let '(s', ret) := deflateReset s in
    if Z.eqb ret Z_OK then (set_gzhead s' 0, ret) else (s', ret).
Proof.
  intros s. unfold deflateReset14, deflateReset. rewrite deflateResetKeep14_eq.
  destruct (deflateStateCheck s) eqn:H.
  - unfold deflateResetKeep. rewrite H. reflexivity.
  - rewrite (deflateResetKeep_prefix s H). generalize (rk_prefix s) as p. intros p.
    rewrite !Z.eqb_refl. cbv beta iota.
    f_equal. apply lm_init14_reset_agree.
Qed.

(** ** What a 1.4 reset leaves (for the walks' posts) *)

Lemma deflateReset14_ret : forall s,
  snd (deflateReset14 s) = if deflateStateCheck s then Z_STREAM_ERROR else Z_OK.
Proof.
  intros s. rewrite deflateReset14_eq. unfold deflateReset, deflateResetKeep.
  destruct (deflateStateCheck s); reflexivity.
Qed.

Lemma deflateResetKeep14_ret : forall s,
  snd (deflateResetKeep14 s) = if deflateStateCheck s then Z_STREAM_ERROR else Z_OK.
Proof. intros s. unfold deflateResetKeep14. destruct (deflateStateCheck s); reflexivity. Qed.

Lemma deflateReset14_gzhead : forall s,
  deflateStateCheck s = false -> ds_gzhead (fst (deflateReset14 s)) = 0.
Proof.
  intros s H. rewrite deflateReset14_eq. unfold deflateReset. rewrite (deflateResetKeep_prefix s H).
  reflexivity.
Qed.

Lemma deflateResetKeep14_gzhead : forall s,
  deflateStateCheck s = false -> ds_gzhead (fst (deflateResetKeep14 s)) = 0.
Proof. intros s H. unfold deflateResetKeep14. rewrite H. reflexivity. Qed.


Definition rk_wrap14 (s : deflate_state) : deflate_state :=
  if ds_wrap s <? 0 then set_wrap s (- ds_wrap s) else s.

Definition rk14 (s : deflate_state) : deflate_state :=
  let t := tr_init (set_gzhead (RK0 s) 0) in
  set_matches (set_prev_length (set_lookahead (set_match_available (set_match_length
    (set_block_start t (ds_strstart t mod 2 ^ 32)) 2) 0) 0) 2)
    (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0).

Lemma ds_wrap_pp : forall s st a b, ds_wrap (set_pending_out (set_pending (set_strm s st) a) b) = ds_wrap s.
Proof. reflexivity. Qed.

Lemma rk_prefix_RK0 : forall s, rk_prefix s = RK0 (rk_wrap14 s).
Proof.
  intros s. unfold rk_prefix, RK0, rk_wrap14. cbv beta zeta. rewrite ds_wrap_pp.
  destruct (ds_wrap s <? 0); cbv beta iota zeta delta -[arr_fill arr_set]; reflexivity.
Qed.

Lemma deflateResetKeep14_eq_any : forall s, deflateStateCheck s = false ->
  deflateResetKeep14 s = (rk14 (rk_wrap14 s), Z_OK).
Proof.
  intros s H. unfold deflateResetKeep14. rewrite H. rewrite rk_prefix_RK0. unfold rk14.
  generalize (RK0 (rk_wrap14 s)) as p. intros p.
  cbv beta iota zeta delta -[arr_fill arr_set Z.modulo]. reflexivity.
Qed.

(** 1.4's lm_init = 1.3.1's, then matches := 0 (at any configuration row first, so no table lookup is reduced) *)
Lemma lm_init14_c_eq : forall cfg s, lm_init14_c cfg s = set_matches (lm_init_c cfg s) 0.
Proof. intros [[[g l] n] c] s. cbv beta iota zeta delta -[arr_fill arr_set]. reflexivity. Qed.

Lemma lm_init14_lm_init : forall s, lm_init14 s = set_matches (lm_init s) 0.
Proof. intros s. unfold lm_init14. rewrite lm_init14_c_eq, (lm_init_cfg s). reflexivity. Qed.

Lemma lm_init14_LM : forall s, lm_init14 s = set_matches (LM s) 0.
Proof. intros s. rewrite lm_init14_lm_init, lm_init_LM. reflexivity. Qed.

Lemma deflateReset14_eq_any : forall s, deflateStateCheck s = false ->
  deflateReset14 s = (set_matches (LM (rk14 (rk_wrap14 s))) 0, Z_OK).
Proof.
  intros s H. unfold deflateReset14. rewrite (deflateResetKeep14_eq_any s H).
  cbv beta iota zeta. rewrite Z.eqb_refl. cbv beta iota. rewrite lm_init14_LM. reflexivity.
Qed.

(** the fields the walks' posts read *)
Lemma rk14_fields : forall s,
  ds_gzhead (rk14 s) = 0 /\ ds_matches (rk14 s) = (if ds_level s =? 0 then ds_matches s else 0)
  /\ ds_block_start (rk14 s) = ds_strstart s mod 2 ^ 32 /\ ds_lookahead (rk14 s) = 0
  /\ ds_match_length (rk14 s) = 2 /\ ds_prev_length (rk14 s) = 2 /\ ds_match_available (rk14 s) = 0
  /\ ds_strstart (rk14 s) = ds_strstart s /\ ds_level (rk14 s) = ds_level s /\ ds_last_flush (rk14 s) = -2.
Proof. intros s. repeat split; reflexivity. Qed.

Lemma deflateReset14_fields : forall s, deflateStateCheck s = false ->
  let x := fst (deflateReset14 s) in
  ds_gzhead x = 0 /\ ds_matches x = 0 /\ ds_strstart x = 0 /\ ds_block_start x = 0 /\ ds_lookahead x = 0
  /\ ds_insert x = 0 /\ ds_match_length x = 2 /\ ds_prev_length x = 2 /\ ds_match_available x = 0
  /\ ds_ins_h x = 0 /\ ds_last_flush x = -2 /\ ds_pending x = 0 /\ ds_pending_out x = 0
  /\ ds_level x = ds_level s /\ ds_window_size x = 2 * ds_w_size s
  /\ cs_total_in (ds_strm x) = 0 /\ cs_total_out (ds_strm x) = 0 /\ cs_msg (ds_strm x) = MSG_NULL
  /\ cs_data_type (ds_strm x) = Z_UNKNOWN.
Proof.
  intros s H. cbv zeta. rewrite (deflateReset14_eq_any s H). cbn [fst].
  (* level and w_size are read through [rk_wrap14 s], which is stuck on the wrap's sign *)
  unfold rk_wrap14. destruct (ds_wrap s <? 0); repeat split; reflexivity.
Qed.
