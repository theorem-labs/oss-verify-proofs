(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_stored.v, SHA-256
   5eff8bc999b8086a81d04021866fa672f3aae605d86e46446c4f3ecdc3719dd3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_table.v, SHA-256
   cc4212aaa853a221a3ebed7da56baedd280f7e4a8bd400bdd2ff259765a1f606; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_tableAndInfPure_stored.v,
   SHA-256 0149fffd477945ca4ce6830745b82f963137dbb1cd7c5d26cae808c2d6f32a67; one module of it, as a file of its own; one
   lemma that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_stored.v, SHA-256
   d902c98b2d06afd43a31360d605764d1d2681f0e236d72513b0aeed48deab034; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  InfPure_entryAnd3More
  InfPure_type.
Import InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma land24 : forall b, 0 <= b < 32 -> Z.land b 24 = b - b mod 8.
Proof.
  intros b Hb. rewrite <- landm8 by lia.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
  destruct (Z_lt_le_dec i 5) as [L|L].
  - f_equal. destruct (Z.eq_dec i 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec i 1) as [->|]; [reflexivity|].
    destruct (Z.eq_dec i 2) as [->|]; [reflexivity|]. destruct (Z.eq_dec i 3) as [->|]; [reflexivity|].
    replace i with 4 by lia. reflexivity.
  - replace (Z.testbit b i) with false; [reflexivity|]. symmetry. apply Z.bits_above_log2; [lia|].
    destruct (Z.eq_dec b 0) as [->|]; [cbn; lia|].
    apply Z.lt_le_trans with 5; [| lia]. apply Z.log2_lt_pow2; [lia|]. change (2 ^ 5) with 32. lia.
Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition set_st (st : ist) (m cin cout hold bits len : Z) : ist :=
  IST m (t_last st) (t_flags st) cin cout hold bits (t_out st) (t_ret st)
      len (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma flags_not_m1 : forall cx st lf cf, sinv cx st lf cf -> t_mode st <> HEAD -> t_mode st <> BAD -> t_flags st <> -1.
Proof. intros cx st lf cf (_ & _ & _ & Mo) H1 H2 Hf. destruct (proj1 (proj2 Mo) Hf) as [[E|E] _]; congruence. Qed.

Lemma sinv_set : forall cx st lf cf m cin cout hold bits len,
  sinv cx st lf cf -> t_flags st <> -1 -> (t_mode st <? CHECK) = true ->
  (m = TYPE \/ m = STORED \/ m = COPY_ \/ m = COPY \/ m = BAD) ->
  ((m = COPY_ \/ m = COPY) -> len < 65536) ->
  t_cin st <= cin <= c_n cx -> t_cout st <= cout <= c_osz cx ->
  0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> bits <= 8 * cin -> 0 <= len < 4294967296 ->
  8 * (c_n cx - cin) + bits + (c_osz cx - cout) + (cout - t_cout st) <= Wm cx st ->
  sinv cx (set_st st m cin cout hold bits len) lf cf.
Proof.
  intros cx st lf cf m cin cout hold bits len (R & W & P & Mo) Hfl Hlt Hm Hlen Hc Ho Hb Hh Hbc Hl HW. apply Z.ltb_lt in Hlt.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin' cout' hold' bits' out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_cin t_cout t_flags] in *. icx_cbn. unfold Wm in HW. icx_cbn.
  unfold RNG in R. icx_cbn. destr_conj R.
  split; [| split; [exact W | split]].
  - unfold RNG, set_st; icx_cbn. split_conj; try assumption; try lia_std.
  - unfold PROG, set_st, Wm in *; icx_cbn. cbn [t_mode] in Hlt. mode_consts. lia_std.
  - pose proof (proj1 (proj2 Mo)) as Mf. clear Mo W P. unfold MODE, set_st; icx_cbn. mode_consts.
    mode_solve Mf ltac:(intros X; split_conj; lia_std).
Qed.

Lemma meas_set : forall cx st m cin cout hold bits len,
  8 * (c_n cx - cin) + bits + (c_osz cx - cout) < Wm cx st \/
  (8 * (c_n cx - cin) + bits + (c_osz cx - cout) <= Wm cx st /\ rank m < rank (t_mode st)) ->
  meas cx (set_st st m cin cout hold bits len) < meas cx st.
Proof.
  intros cx st m cin cout hold bits len H.
  destruct H as [H | [H1 H2]].
  - apply meas_dec_W. unfold Wm, set_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
  - apply meas_dec_rank; [| unfold set_st; cbn; exact H2]. unfold Wm, set_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
Qed.

Lemma copy_len_bound : forall cx st lf cf, sinv cx st lf cf -> (t_mode st = COPY_ \/ t_mode st = COPY) -> t_length st < 65536.
Proof.
  intros cx st lf cf (_ & _ & _ & Mo) Hm. unfold MODE in Mo. destr_conj Mo.
  match goal with H : t_mode st = COPY_ \/ t_mode st = COPY -> _ |- _ => exact (H Hm) end.
Qed.
