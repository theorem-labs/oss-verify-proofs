(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/S_HeadA.v, SHA-256
   f9c534d2b3ca1e3dd3359d74fef809c14b633c5a0a408b41e9df7031071740f2; stated over the image's own segments in place of
   one run's; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/S_HeadA.v, SHA-256
   f4a840451e930d8b4150f49cff2ce1824ac35f9056db8c6bcb6d867cd35d5846; with the module paths of this target. *)

Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Require
OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInvTabAndInflateInv.
Import InflateInvTabAndInflateInv.InflateInv.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.SBase.
Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.S_TypeAndS_StoredA.
Import S_TypeAndS_StoredA.S_Type.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Ltac mode_consts :=
  cbv [reach codes_liveP HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma hold_u64 : forall h b, 0 <= b <= 40 -> 0 <= h < 2 ^ b -> 0 <= h < 18446744073709551616.
Proof.
  intros h b Hb Hh. assert (2 ^ b <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 40) with 1099511627776 in *. lia.
Qed.
Lemma shiftr_lt_pow2 : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.
Lemma pullbyte_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 ->
  0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Lemma smod64_nz : forall x, -9223372036854775808 <= x < 9223372036854775808 -> x <> 0 ->
  x mod 18446744073709551616 <> 0.
Proof. intros x Hx Hnz. lia. Qed.
Lemma swrap32_big : forall x, 2147483648 <= x < 4294967296 -> bv_swrap 32 x = x - 4294967296.
Proof.
  intros x Hx. rewrite <- (swrap32_mod32 x).
  replace (x mod 4294967296) with ((x - 4294967296) mod 4294967296) by lia.
  rewrite swrap32_mod32. apply swrap32_small. lia.
Qed.
Lemma swrap32_nz : forall x, 0 <= x < 4294967296 -> x <> 0 -> bv_swrap 32 x mod 18446744073709551616 <> 0.
Proof.
  intros x Hx Hnz. destruct (Z_lt_dec x 2147483648).
  - rewrite swrap32_small by lia. lia.
  - rewrite swrap32_big by lia. lia.
Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition hd_st (st : ist) (m flags cin hold bits : Z) : ist :=
  IST m (t_last st) flags cin (t_cout st) hold bits (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_hd : forall cx st lf cf m flags cin hold bits,
  sinv cx st lf cf -> (t_mode st <? CHECK) = true ->
  (m = HEAD \/ m = DICTID \/ m = DICT \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD) ->
  (flags = t_flags st \/ flags = 0) -> (flags = -1 -> m = HEAD \/ m = BAD) ->
  t_cin st <= cin <= c_n cx -> 0 <= bits <= 40 -> 0 <= hold < 2 ^ bits -> bits <= 8 * cin ->
  8 * (c_n cx - cin) + bits <= 8 * (c_n cx - t_cin st) + t_bits st ->
  sinv cx (hd_st st m flags cin hold bits) lf cf.
Proof.
  intros cx st lf cf m flags cin hold bits (R & W & P & Mo) Hlt Hm Hfl Hfm Hc Hb Hh Hbc HW. apply Z.ltb_lt in Hlt.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags' cin' cout hold' bits' out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode t_cin t_bits t_flags] in *. icx_cbn.
  unfold RNG in R. icx_cbn. destr_conj R.
  split; [| split; [exact W | split]].
  - unfold RNG, hd_st; icx_cbn. split_conj; try assumption; try lia_std.
  - unfold PROG, hd_st, Wm in *; icx_cbn. mode_consts. lia_std.
  - pose proof (proj1 (proj2 Mo)) as Mf. clear W P. unfold MODE in Mo. unfold MODE, hd_st; icx_cbn.
    assert (Hco : flags' = -1 -> cout = 0) by (intros E; exact (proj2 (Mf E))). clear Mo Mf. mode_consts.
    destruct Hm as [Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|[Hm|Hm]]]]]]]]]; subst m;
    (split_conj;
      first [ right; lia_std | left; lia_std | intros X; exfalso; lia_std
            | intros X; split; [ destruct (Hfm X); [left | right]; lia_std | apply Hco; lia_std ] ]).
Qed.

Lemma meas_hd : forall cx st m flags cin hold bits,
  8 * (c_n cx - cin) + bits < 8 * (c_n cx - t_cin st) + t_bits st \/
  (8 * (c_n cx - cin) + bits <= 8 * (c_n cx - t_cin st) + t_bits st /\ rank m < rank (t_mode st)) ->
  meas cx (hd_st st m flags cin hold bits) < meas cx st.
Proof.
  intros cx st m flags cin hold bits H.
  destruct H as [H | [H1 H2]].
  - apply meas_dec_W. unfold Wm, hd_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
  - apply meas_dec_rank; [| unfold hd_st; cbn; exact H2]. unfold Wm, hd_st in *. destruct cx, st; icx_cbn. cbn in *. lia_std.
Qed.

Lemma flags_not_m1 : forall cx st lf cf, sinv cx st lf cf -> t_mode st <> HEAD -> t_mode st <> BAD -> t_flags st <> -1.
Proof. intros cx st lf cf (_ & _ & _ & Mo) H1 H2 Hf. destruct (proj1 (proj2 Mo) Hf) as [[E|E] _]; congruence. Qed.

