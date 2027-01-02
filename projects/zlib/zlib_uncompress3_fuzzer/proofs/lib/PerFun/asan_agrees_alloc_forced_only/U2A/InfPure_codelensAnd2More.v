(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_codelens.v, SHA-256
   17cdb3f34b272fe7dcd1fc68957ff2bbc110c230526146cc6919ee6a174b4a1a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_codelens2.v, SHA-256
   889cfcb21e18cd3f0f697fe037f930475d4afad34e6f9a09ac05204baead8e4e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_lenlens.v, SHA-256
   439a799c3ea62762e4cfb44b72954b893802c35655144b806d1f41e3a3f7d598; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_codelensAnd2More.v,
   SHA-256 bad45daddb7caef31b95b13fe0853a9ff84a4c43ae01937a31097f83ca572cf4; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them InfPure_codelensAnd2More.<module>:
   InfPure_codelens, InfPure_codelens2, InfPure_lenlens. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateFastAnd2More ItCovIface InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More
  InfPure_entryAnd3More InfPure_w7 ItAPureAndItBridgeA InfPure_table.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.

Module InfPure_codelens.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InftreesCoverage ItCovIface InflateInvTabAndInflateInv.InflateInv
  InflateInvTabAndInflateInv.InflateInvTab.
Import IDefs.
Import U2AArrAnd3More.U2AArr InfPure_entryAnd3More.InfPure InfPure_w7 ItAPureAndItBridgeA.ItAPure
  ItAPureAndItBridgeA.ItBridgeA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition st_cl (st : ist) (ci H B j : Z) : ist :=
  IST (t_mode st) (t_last st) (t_flags st) ci (t_cout st) H B (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) j (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_cl : forall cx st lf cf ci H B j lf',
  sinv cx st lf cf -> t_mode st = CODELENS ->
  t_cin st <= ci -> ci <= c_n cx -> 0 <= B -> B <= 40 -> 0 <= H -> H < 2 ^ B -> B <= 8 * ci ->
  8 * (c_n cx - ci) + B <= 8 * (c_n cx - t_cin st) + t_bits st ->
  0 <= j -> j <= t_nlen st + t_ndist st ->
  (forall i, 0 <= i < 320 -> 0 <= lf' i < 65536) -> (forall i, 0 <= i < j -> lf' i <= 15) ->
  sinv cx (st_cl st ci H B j) lf' cf /\ meas cx (st_cl st ci H B j) <= meas cx st.
Proof.
  intros cx st lf cf ci H B j lf' (R & W & P & Mo) Hm H1 H2 H3 H4 H5 H6 H7 H8 Hj0 Hj1 Rlf' Hlf'.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  unfold sinv, st_cl, meas, Wm in *. icx_cbn. subst mode.
  unfold RNG in R. icx_cbn. cbv [N_LENS N_CODES] in R. destr_conj R.
  unfold PROG, Wm in P. icx_cbn. destruct P as (P1 & P2 & P3).
  assert (Mf : flags = -1 -> (CODELENS = HEAD \/ CODELENS = BAD) /\ cout = 0) by mode_get Mo.
  assert (MC : CODELENS = CODELENS -> 257 <= nlen /\ nlen <= 286 /\ 1 <= ndist /\ ndist <= 30 /\ shave <= nlen + ndist /\
            (forall i, 0 <= i < shave -> lf i <= 15) /\
            ctable_live (IST CODELENS last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cf) by mode_get Mo.
  specialize (MC eq_refl). destruct MC as (A1 & A2 & A3 & A4 & _ & _ & CT). clear Mo.
  unfold ctable_live in CT. cbn [t_lc t_lb t_nx] in CT.
  split; [split; [| split; [exact W | split]] |].
  - clear W P1 P2 P3 Mf CT. unfold RNG. icx_cbn. cbv [N_LENS N_CODES]. split_conj; try assumption; try lia_std.
  - clear - P1 P2 P3 H1 H8. unfold PROG, Wm. icx_cbn. split; [lia_std | split; [lia_std |]].
    destruct P3 as [E | [E C]]; [left; exact E | exfalso; clear - C; modes_cbv; lia_std].
  - clear W P1 P2 P3. unfold MODE. icx_cbn.
    split; [clear; unfold reach; modes_cbv; lia_std |].
    split; [intros E; destruct (Mf E) as [HM _]; exfalso; clear - HM; modes_cbv; lia_std |].
    split; [mode_vacuous |].
    split; [intros _; split_conj; try assumption; unfold ctable_live; cbn [t_lc t_lb t_nx]; exact CT |].
    split_conj; mode_vacuous.
  - clear - H8. lia_std.
Qed.

Lemma cl_facts : forall cx st lf cf, sinv cx st lf cf -> t_mode st = CODELENS ->
  257 <= t_nlen st /\ t_nlen st <= 286 /\ 1 <= t_ndist st /\ t_ndist st <= 30 /\ 0 <= t_shave st /\ t_shave st <= t_nlen st + t_ndist st
  /\ (forall i, 0 <= i < t_shave st -> lf i <= 15)
  /\ t_lc st = CDyn 0 /\ 1 <= t_lb st /\ t_lb st <= 15 /\ 0 <= t_nx st /\ t_nx st <= 1444
  /\ tab_ok CODES (rdc cf (CDyn 0)) (t_lb st) (t_nx st) = true
  /\ (forall i, 0 <= i < 320 -> 0 <= lf i < 65536) /\ (forall i, 0 <= i < 1444 -> 0 <= cf i < 4294967296).
Proof.
  intros cx st lf cf (R & _ & _ & Mo) Hm.
  assert (MC : t_mode st = CODELENS -> 257 <= t_nlen st /\ t_nlen st <= 286 /\ 1 <= t_ndist st /\ t_ndist st <= 30 /\ t_shave st <= t_nlen st + t_ndist st /\
            (forall i, 0 <= i < t_shave st -> lf i <= 15) /\ ctable_live st cf) by (unfold MODE in Mo; tauto).
  destruct (MC Hm) as (A1 & A2 & A3 & A4 & A5 & A6 & (C1 & C2 & C3 & C4 & C5)).
  unfold IDefs.RNG in R. cbv zeta in R. cbv [N_LENS N_CODES] in *. destr_conj R.
  split_conj; try assumption; try lia.
Qed.

Lemma ctab_bits : forall cf lb nx i,
  tab_ok CODES (rdc cf (CDyn 0)) lb nx = true -> 0 <= i < 2 ^ lb -> 1 <= code_bits (cf i) <= lb /\ 2 ^ lb <= nx.
Proof.
  intros cf lb nx i T Hi. pose proof (tab_root_entry CODES (rdc cf (CDyn 0)) lb nx i T Hi) as (X & _ & Y & _).
  unfold rdc in X. rewrite Z.add_0_l in X. split; [exact X | exact Y].
Qed.

Lemma lens15_upd : forall (lf : Z -> Z) j v, (forall i, 0 <= i < j -> lf i <= 15) -> v <= 15 ->
  forall i, 0 <= i < j + 1 -> fupd lf j v i <= 15.
Proof. intros lf j v H Hv i Hi. unfold fupd. destruct (Z.eqb_spec i j); [exact Hv| apply H; lia]. Qed.

Definition buf_ok (cx : ictx) (st : ist) (ci H B : Z) : Prop :=
  t_cin st <= ci /\ ci <= c_n cx /\ 0 <= B /\ B <= 40 /\ 0 <= H /\ H < 2 ^ B /\ B <= 8 * ci
  /\ 8 * (c_n cx - ci) + B <= 8 * (c_n cx - t_cin st) + t_bits st.

Lemma buf_ok_pulled : forall cx st lf cf ci H B, sinv cx st lf cf ->
  t_cin st <= ci <= c_n cx -> B = t_bits st + 8 * (ci - t_cin st) -> 0 <= H < 2 ^ B -> B <= 40 -> buf_ok cx st ci H B.
Proof.
  intros cx st lf cf ci H B (R & _) HC HB HH H40. unfold IDefs.RNG in R. cbv zeta in R.
  destruct R as (R1 & R2 & _ & _ & _ & R6 & R7 & R8 & R9 & R10 & _). unfold buf_ok. lia.
Qed.

Lemma buf_ok_drop : forall cx st ci H B k, buf_ok cx st ci H B -> 0 <= k <= B -> buf_ok cx st ci (H / 2 ^ k) (B - k).
Proof.
  intros cx st ci H B k (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8) Hk. unfold buf_ok.
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (E : 2 ^ B = 2 ^ k * 2 ^ (B - k)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (0 <= H / 2 ^ k) by (apply Z.div_pos; lia).
  assert (H / 2 ^ k < 2 ^ (B - k)) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

Lemma sinv_clb : forall cx st lf cf ci H B j lf',
  sinv cx st lf cf -> t_mode st = CODELENS -> buf_ok cx st ci H B ->
  0 <= j -> j <= t_nlen st + t_ndist st ->
  (forall i, 0 <= i < 320 -> 0 <= lf' i < 65536) -> (forall i, 0 <= i < j -> lf' i <= 15) ->
  sinv cx (st_cl st ci H B j) lf' cf /\ meas cx (st_cl st ci H B j) <= meas cx st.
Proof.
  intros cx st lf cf ci H B j lf' SI Hm (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8) Hj0 Hj1 R L.
  exact (sinv_cl cx st lf cf ci H B j lf' SI Hm A1 A2 A3 A4 A5 A6 A7 A8 Hj0 Hj1 R L).
Qed.
End InfPure_codelens.

Module InfPure_codelens2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InftreesCoverage ItCovIface InflateInvTabAndInflateInv.InflateInv
  InflateInvTabAndInflateInv.InflateInvTab.
Import IDefs.
Import U2AArrAnd3More.U2AArr InfPure_entryAnd3More.InfPure InfPure_w7 ItAPureAndItBridgeA.ItAPure
  ItAPureAndItBridgeA.ItBridgeA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
    InfPure_codelens.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma sinv_cl_bad : forall cx st lf cf ci H B,
  sinv cx st lf cf -> t_mode st = CODELENS -> buf_ok cx st ci H B ->
  sinv cx (bad_ofP (st_cl st ci H B (t_shave st))) lf cf /\ meas cx (bad_ofP (st_cl st ci H B (t_shave st))) < meas cx st.
Proof.
  intros cx st lf cf ci H B SI Hm BUF.
  destruct (cl_facts _ _ _ _ SI Hm) as (_ & _ & _ & _ & SH0 & SH1 & L15 & _ & _ & _ & _ & _ & _ & RLF & _).
  destruct (sinv_clb cx st lf cf ci H B (t_shave st) lf SI Hm BUF SH0 SH1 RLF L15) as (SI1 & ME1).
  split; [apply sinv_bad_ofP; exact SI1|].
  pose proof (meas_bad_ofP cx (st_cl st ci H B (t_shave st))) as E.
  replace (t_mode (st_cl st ci H B (t_shave st))) with CODELENS in E by (unfold st_cl; cbn [t_mode]; symmetry; exact Hm).
  change (rank CODELENS) with 20 in E. lia.
Qed.
End InfPure_codelens2.

Module InfPure_lenlens.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateFastAnd2More.InftreesCoverage ItCovIface InflateInvTabAndInflateInv.InflateInv
  InflateInvTabAndInflateInv.InflateInvTab.
Import IDefs.
Import U2AArrAnd3More.U2AArr InfPure_entryAnd3More.InfPure InfPure_w7 ItAPureAndItBridgeA.ItAPure
  ItAPureAndItBridgeA.ItBridgeA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma ll_mode_facts : forall cx st lf cf, sinv cx st lf cf -> t_mode st = LENLENS ->
  4 <= t_ncode st /\ t_ncode st <= 19 /\ 0 <= t_shave st /\ t_shave st <= 19 /\ (forall j, 0 <= j < t_shave st -> lf (order_f j) <= 7)
  /\ (forall i, 0 <= i < 320 -> 0 <= lf i < 65536).
Proof.
  intros cx st lf cf (R & _ & _ & Mo) Hm.
  assert (ML : t_mode st = LENLENS -> 4 <= t_ncode st /\ t_ncode st <= 19 /\ t_shave st <= 19 /\
            257 <= t_nlen st /\ t_nlen st <= 286 /\ 1 <= t_ndist st /\ t_ndist st <= 30 /\
            (forall j0, 0 <= j0 < t_shave st -> lf (arr_get order_a j0) <= 7)) by (unfold MODE in Mo; tauto).
  destruct (ML Hm) as (A1 & A2 & A3 & _ & _ & _ & _ & A8).
  unfold IDefs.RNG in R. cbv zeta in R. destr_conj R.
  match goal with H : forall i, _ -> 0 <= lf i < 65536 |- _ => rename H into Rlf end.
  split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [exact A3|]. split; [exact A8| exact Rlf].
Qed.

Lemma lens7_upd : forall (lf : Z -> Z) j v, (forall i, 0 <= i < j -> lf (order_f i) <= 7) -> v <= 7 ->
  forall i, 0 <= i < j + 1 -> fupd lf (order_f j) v (order_f i) <= 7.
Proof.
  intros lf j v H Hv i Hi. unfold fupd. destruct (Z.eqb_spec (order_f i) (order_f j)) as [E|NE]; [exact Hv|].
  apply H. assert (i <> j) by (intros ->; apply NE; reflexivity). lia.
Qed.
Lemma lens_rng_upd : forall (lf : Z -> Z) k v, (forall i, 0 <= i < 320 -> 0 <= lf i < 65536) -> 0 <= v < 65536 ->
  forall i, 0 <= i < 320 -> 0 <= fupd lf k v i < 65536.
Proof. intros lf k v H Hv i Hi. unfold fupd. destruct (i =? k); [exact Hv| apply H; exact Hi]. Qed.

Lemma sinv_have : forall cx st lf cf j lf',
  sinv cx st lf cf -> t_mode st = LENLENS -> 0 <= j -> j <= 19 ->
  (forall i, 0 <= i < 320 -> 0 <= lf' i < 65536) -> (forall i, 0 <= i < j -> lf' (order_f i) <= 7) ->
  sinv cx (st_sh st j) lf' cf /\ meas cx (st_sh st j) <= meas cx st.
Proof.
  intros cx st lf cf j lf' SI Hm Hj0 Hj1 Rlf' L7. pose proof SI as (R & _).
  unfold IDefs.RNG in R. cbv zeta in R. destr_conj R.
  exact (sinv_ll cx st lf cf (t_cin st) (t_hold st) (t_bits st) j lf' SI Hm ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
           ltac:(lia) Hj0 Hj1 Rlf' L7).
Qed.
End InfPure_lenlens.
