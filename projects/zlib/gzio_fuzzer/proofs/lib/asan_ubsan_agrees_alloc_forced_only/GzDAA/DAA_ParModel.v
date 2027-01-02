(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Z/DeflateParams.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 29 of its 96 lines of code are new or changed and 15 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParModel.v of this fuzz target, with its module paths changed. *)
(** * GzDAA.DAA_ParModel: deflateParams (deflate.c, zlib 1.3.1), the model, for gzio's ASan proofs

    The plain [GzDP.DP_Model] word for word (it only reads the reference model), so that in a tree holding both
    overlays each constant here is equal to its plain twin by [reflexivity]: the source's [Z.DeflateParams],
    the invalid-parameter case [deflateParams_core_bad] and the deflateStateCheck facts gzio's states need
    ([dsc_ok]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** [configuration_table[level].func] up to equality: deflate_stored (0), deflate_fast (1..3), deflate_slow
    (4..9) *)
Definition cfunc_id (level : Z) : Z :=
  if Z.eqb level 0 then 0 else if Z.leb level 3 then 1 else 2.

(** The level change: a level-0 state with matches gets its hash slid (matches = 1) or cleared first *)
Definition dparams_set_level (s : deflate_state) (level : Z) : deflate_state :=
  let s :=
    if Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0) then
      let s := if Z.eqb (ds_matches s) 1 then slide_hash s else clear_hash s in
      set_matches s 0
    else s in
  let s := set_level s level in
  let '(good, lazy, nice, chain) := configuration_table level in
  let s := set_max_lazy_match s lazy in
  let s := set_good_match s good in
  let s := set_nice_match s nice in
  set_max_chain_length s chain.

(** deflateParams(strm, level, strategy) *)
Definition deflateParams_core (s : deflate_state) (level strategy : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let level := if Z.eqb level Z_DEFAULT_COMPRESSION then 6 else level in
    if (level <? 0) || (9 <? level) || (strategy <? 0) || (Z_FIXED <? strategy) then (s, Z_STREAM_ERROR)
    else
      let '(s, r) :=
        if (negb (Z.eqb strategy (ds_strategy s)) || negb (Z.eqb (cfunc_id (ds_level s)) (cfunc_id level)))
           && negb (Z.eqb (ds_last_flush s) (-2))
        then
          let '(s, err) := deflate_core s Z_BLOCK in
          if Z.eqb err Z_STREAM_ERROR then (s, Some err)
          else if negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
                  || negb (Z.eqb ((ds_strstart s - ds_block_start s) + ds_lookahead s) 0)
          then (s, Some Z_BUF_ERROR)
          else (s, None)
        else (s, None) in
      match r with
      | Some rc => (s, rc)
      | None =>
          let s := if negb (Z.eqb (ds_level s) level) then dparams_set_level s level else s in
          (set_strategy s strategy, Z_OK)
      end.

Lemma cfunc_id_0 : cfunc_id 0 = 0. Proof. reflexivity. Qed.

(** Whether deflateParams runs its own deflate(Z_BLOCK) first *)
Definition dparams_flushes (s : deflate_state) (level strategy : Z) : bool :=
  (negb (Z.eqb strategy (ds_strategy s)) || negb (Z.eqb (cfunc_id (ds_level s)) (cfunc_id level)))
  && negb (Z.eqb (ds_last_flush s) (-2)).

Lemma deflateParams_core_eq : forall s level strategy,
  deflateStateCheck s = false ->
  0 <= level <= 9 -> 0 <= strategy <= Z_FIXED ->
  deflateParams_core s level strategy =
    (let '(s1, r) :=
       if dparams_flushes s level strategy then
         let '(s1, err) := deflate_core s Z_BLOCK in
         if Z.eqb err Z_STREAM_ERROR then (s1, Some err)
         else if negb (Z.eqb (cs_avail_in (ds_strm s1)) 0) || negb (Z.eqb ((ds_strstart s1 - ds_block_start s1) + ds_lookahead s1) 0)
              then (s1, Some Z_BUF_ERROR) else (s1, None)
       else (s, None) in
     match r with
     | Some rc => (s1, rc)
     | None => (set_strategy (if negb (Z.eqb (ds_level s1) level) then dparams_set_level s1 level else s1) strategy, Z_OK)
     end).
Proof.
  intros s level strategy HC HL HS. unfold deflateParams_core, dparams_flushes. rewrite HC.
  replace (Z.eqb level Z_DEFAULT_COMPRESSION) with false.
  2:{ symmetry. apply Z.eqb_neq. unfold Z_DEFAULT_COMPRESSION. intros E. rewrite E in HL. destruct HL as [HL _]. apply HL. reflexivity. }
  replace ((level <? 0) || (9 <? level) || (strategy <? 0) || (Z_FIXED <? strategy)) with false.
  2:{ symmetry. rewrite !Bool.orb_false_iff. unfold Z_FIXED in *. repeat split; apply Z.ltb_ge; lia. }
  reflexivity.
Qed.

(** The level deflateParams uses: Z_DEFAULT_COMPRESSION (-1) is 6 *)
Definition dp_level (level : Z) : Z := if Z.eqb level Z_DEFAULT_COMPRESSION then 6 else level.

(** Valid parameters, after the -1 -> 6 mapping *)
Definition dp_valid (level strategy : Z) : Prop := 0 <= dp_level level <= 9 /\ 0 <= strategy <= Z_FIXED.

Lemma dp_valid_dec : forall level strategy, {dp_valid level strategy} + {~ dp_valid level strategy}.
Proof.
  intros level strategy. unfold dp_valid.
  destruct (Z_le_dec 0 (dp_level level)); [| right; lia].
  destruct (Z_le_dec (dp_level level) 9); [| right; lia].
  destruct (Z_le_dec 0 strategy); [| right; lia].
  destruct (Z_le_dec strategy Z_FIXED); [| right; lia].
  left; lia.
Qed.

Lemma deflateParams_core_bad : forall s level strategy,
  deflateStateCheck s = false -> ~ dp_valid level strategy -> deflateParams_core s level strategy = (s, Z_STREAM_ERROR).
Proof.
  intros s level strategy HC HV. unfold deflateParams_core. rewrite HC. cbv zeta.
  unfold dp_valid, dp_level in HV. destruct (level =? Z_DEFAULT_COMPRESSION) eqn:ED.
  - destruct ((6 <? 0) || (9 <? 6) || (strategy <? 0) || (Z_FIXED <? strategy)) eqn:E; [reflexivity|].
    exfalso. apply HV. rewrite !Bool.orb_false_iff, !Z.ltb_ge in E. unfold Z_FIXED in *. lia.
  - destruct ((level <? 0) || (9 <? level) || (strategy <? 0) || (Z_FIXED <? strategy)) eqn:E; [reflexivity|].
    exfalso. apply HV. rewrite !Bool.orb_false_iff, !Z.ltb_ge in E. unfold Z_FIXED in *. lia.
Qed.

Lemma deflateParams_core_dflt : forall s strategy,
  deflateParams_core s Z_DEFAULT_COMPRESSION strategy = deflateParams_core s 6 strategy.
Proof. reflexivity. Qed.

(** The four states gzio's streams take (no gzip header of its own: EXTRA/NAME/COMMENT/HCRC are unreachable) *)
Lemma dsc_ok : forall s, ds_status s = 42 \/ ds_status s = 57 \/ ds_status s = 113 \/ ds_status s = 666 ->
  deflateStateCheck s = false.
Proof. intros s H. unfold deflateStateCheck. destruct H as [E|[E|[E|E]]]; rewrite E; reflexivity. Qed.
