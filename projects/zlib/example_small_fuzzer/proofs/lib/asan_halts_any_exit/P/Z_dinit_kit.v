(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Tac Image Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Cells.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Tac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Image OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Arr OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Cells.Bytes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Startup_glue Zh_kit Z_kit Z_dview.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_dinit_kit () := "C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit6Recast:recast_lenI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit6Recast;recast_lenZI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Image5psegsK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell05K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit7cb_subZC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltI46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P6Zh_kit?rw_cells_recastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit7dsD_rawC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit2jwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_of_oracleC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit3orcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit2jpK47Corelib4Init5Logic3and01I47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit:sub_lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init5Peano2le00C47Corelib4Init3Nat3addC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells8cells_wfK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell02C45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_insertK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=ds_high_waterC47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8init_u32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8init_u64C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Mem3le2C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8init_u16C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7swrap32C47Corelib5Lists7ListDef6repeatC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit6Recast9sub_zeroZC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit;concat_subsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib3Tac7sum_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit>concat_subs_eqC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit7le2_orcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit7le4_orcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit9le4_orc_sC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1P;Z_dinit_kit7le8_orcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells;cells_bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).




Definition orc (junk : list byte) (i : Z) : Z := bv_unsigned (nth (Z.to_nat i) junk b0).

Lemma orc_range : forall junk i, 0 <= orc junk i < 256.
Proof. intros junk i. unfold orc. pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R. Qed.

Definition sub (junk : list byte) (off n : nat) : list byte := firstn n (skipn off junk).

Lemma sub_length : forall junk off n, (off + n <= length junk)%nat -> length (sub junk off n) = n.
Proof. intros junk off n H. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sub_S : forall junk off n, (off < length junk)%nat -> sub junk off (S n) = nth off junk b0 :: sub junk (S off) n.
Proof.
  intros junk off n H. unfold sub.
  assert (E : skipn off junk = nth off junk b0 :: skipn (S off) junk).
  { revert off H. induction junk as [|x junk IH]; intros off H; cbn [length] in H; [lia|].
    destruct off as [|off]; [reflexivity|]. cbn [skipn nth]. apply IH. lia. }
  rewrite E. reflexivity.
Qed.

Lemma sub_app : forall junk off n k, sub junk off n ++ sub junk (off + n) k = sub junk off (n + k).
Proof.
  intros junk off n k. unfold sub. replace (off + n)%nat with (n + off)%nat by lia. rewrite <- (skipn_skipn n off junk).
  generalize (skipn off junk) as l. intros l. revert l. induction n as [|n IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn firstn Nat.add app].
  - rewrite !firstn_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sub_all : forall junk, sub junk 0 (length junk) = junk.
Proof. intros junk. unfold sub. cbn [skipn]. apply firstn_all. Qed.


Fixpoint concat_subs (junk : list byte) (off : Z) (sizes : list nat) : list byte :=
  match sizes with [] => [] | n :: r => sub junk (Z.to_nat off) n ++ concat_subs junk (off + Z.of_nat n) r end.

Lemma concat_subs_eq : forall junk sizes off, 0 <= off -> concat_subs junk off sizes = sub junk (Z.to_nat off) (sum_nat sizes).
Proof.
  intros junk sizes. induction sizes as [|n r IH]; intros off H0; cbn [concat_subs sum_nat].
  - unfold sub. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (off + Z.of_nat n)) with (Z.to_nat off + n)%nat by lia. apply sub_app.
Qed.




Fixpoint ole (g : Z -> Z) (b : Z) (n : nat) : Z :=
  match n with O => 0 | S n' => g b + 256 * ole g (b + 1) n' end.

Lemma ole_nonneg : forall g, (forall i, 0 <= g i < 256) -> forall n b, 0 <= ole g b n.
Proof. intros g Hg n. induction n as [|n IH]; intros b; cbn [ole]; [lia|]. specialize (IH (b + 1)). specialize (Hg b). lia. Qed.

Lemma ole_app : forall g n k b, ole g b (n + k) = ole g b n + 256 ^ Z.of_nat n * ole g (b + Z.of_nat n) k.
Proof.
  intros g n. induction n as [|n IH]; intros k b.
  - cbn [Nat.add ole]. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. cbn. lia.
  - cbn [Nat.add ole]. rewrite IH. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (b + 1 + Z.of_nat n) with (b + Z.succ (Z.of_nat n)) by lia. ring.
Qed.

Lemma bytes_orc : forall junk n off, (off + n <= length junk)%nat ->
  bytes_le_to_Z (sub junk off n) = ole (orc junk) (Z.of_nat off) n.
Proof.
  intros junk n. induction n as [|n IH]; intros off H.
  - reflexivity.
  - rewrite sub_S by lia. cbn [bytes_le_to_Z ole]. rewrite IH by lia.
    rewrite lor_shiftl8_add.
    + change (orc junk (Z.of_nat off)) with (bv_unsigned (nth (Z.to_nat (Z.of_nat off)) junk b0)).
      rewrite Nat2Z.id. replace (Z.of_nat off + 1) with (Z.of_nat (S off)) by lia. reflexivity.
    + pose proof (bv_unsigned_in_range 8 (nth off junk b0)) as R. change (bv_modulus 8) with 256 in R. exact R.
    + apply ole_nonneg. apply orc_range.
Qed.

Lemma le_ole : forall junk n off, 0 <= off -> off + Z.of_nat n <= Z.of_nat (length junk) ->
  Z_to_le_bytes n (ole (orc junk) off n) = sub junk (Z.to_nat off) n.
Proof.
  intros junk n off H0 H. rewrite <- (Z2Nat.id off) at 1 by lia. rewrite <- bytes_orc by lia.
  rewrite <- (sub_length junk (Z.to_nat off) n) at 1 by lia. apply Z_to_le_bytes_inv.
Qed.

Section Init.
Variable g : Z -> Z.
Hypothesis Hg : forall i, 0 <= g i < 256.

Lemma wrap8_g : forall i, wrap8 (g i) = g i.
Proof. intros i. rewrite wrap8_mod. change (2^8) with 256. apply Z.mod_small. apply Hg. Qed.

Lemma init_u8_ole : forall b i, init_u8 g b i = ole g (b + i) 1.
Proof. intros b i. unfold init_u8. cbn [ole]. rewrite wrap8_g. lia. Qed.

Lemma init_u16_ole : forall b i, init_u16 g b i = ole g (b + 2 * i) 2.
Proof. intros b i. unfold init_u16. cbn [ole]. rewrite !wrap8_g. lia. Qed.

Lemma init_u32_ole : forall b i, init_u32 g b i = ole g (b + 4 * i) 4.
Proof.
  intros b i. unfold init_u32. rewrite !init_u16_ole. change 4%nat with (2 + 2)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 2) with 65536. change (Z.of_nat 2) with 2.
  replace (b + 2 * (2 * i)) with (b + 4 * i) by lia. replace (b + 2 * (2 * i + 1)) with (b + 4 * i + 2) by lia. reflexivity.
Qed.

Lemma init_u64_ole : forall b i, init_u64 g b i = ole g (b + 8 * i) 8.
Proof.
  intros b i. unfold init_u64. rewrite !init_u32_ole. change 8%nat with (4 + 4)%nat. rewrite ole_app.
  change (256 ^ Z.of_nat 4) with 4294967296. change (Z.of_nat 4) with 4.
  replace (b + 4 * (2 * i)) with (b + 8 * i) by lia. replace (b + 4 * (2 * i + 1)) with (b + 8 * i + 4) by lia. reflexivity.
Qed.
End Init.


Lemma le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le2_Z : forall v, le2 (wz v) = Z_to_le_bytes 2 v.
Proof. intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma le1_Z : forall v, [Z_to_bv 8 v] = Z_to_le_bytes 1 v.
Proof. reflexivity. Qed.

Lemma swrap32_le : forall v, Z_to_le_bytes 4 (swrap32 v) = Z_to_le_bytes 4 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 4 (swrap32 v) 32), <- (Z_to_le_bytes_mod 4 v 32) by (cbn; lia). f_equal.
  unfold swrap32, two31. rewrite wrap32_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.
Lemma swrap64_le : forall v, Z_to_le_bytes 8 (swrap64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- (Z_to_le_bytes_mod 8 (swrap64 v) 64), <- (Z_to_le_bytes_mod 8 v 64) by (cbn; lia). f_equal.
  unfold swrap64, two63. rewrite wrap64_mod.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Local Transparent zseq.
Section Cells.
Variable junk : list byte.
Local Notation g := (orc junk).
Local Notation LEN := (Z.of_nat (length junk)).

Lemma le1_orc : forall off, 0 <= off -> off + 1 <= LEN -> [Z_to_bv 8 (init_u8 g off 0)] = sub junk (Z.to_nat off) 1.
Proof. intros off H0 H. rewrite le1_Z, (init_u8_ole g (orc_range junk)), Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le2_orc : forall off, 0 <= off -> off + 2 <= LEN -> le2 (wz (init_u16 g off 0)) = sub junk (Z.to_nat off) 2.
Proof. intros off H0 H. rewrite le2_Z, (init_u16_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (init_u32 g off 0)) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, (init_u32_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le4_orc_s : forall off, 0 <= off -> off + 4 <= LEN -> le4 (wz (swrap32 (init_u32 g off 0))) = sub junk (Z.to_nat off) 4.
Proof. intros off H0 H. rewrite le4_Z, swrap32_le, <- le4_Z. apply le4_orc; assumption. Qed.
Lemma le8_orc : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (init_u64 g off 0)) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, (init_u64_ole g (orc_range junk)), Z.mul_0_r, Z.add_0_r. apply le_ole; [exact H0| exact H]. Qed.
Lemma le8_orc_s : forall off, 0 <= off -> off + 8 <= LEN -> le8 (wz (swrap64 (init_u64 g off 0))) = sub junk (Z.to_nat off) 8.
Proof. intros off H0 H. rewrite le8_Z, swrap64_le, <- le8_Z. apply le8_orc; assumption. Qed.


Definition jw (off : Z) : word := wz (init_u64 g off 0).
Definition jp (off : Z) (n : nat) : list byte := sub junk (Z.to_nat off) n.
Lemma le8_jw : forall off, 0 <= off -> off + 8 <= LEN -> le8 (jw off) = sub junk (Z.to_nat off) 8.
Proof. exact le8_orc. Qed.




Lemma u8_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = g (off + i)) ->
  map (fun i => Z_to_bv 8 (f i)) (map Z.of_nat (seq s n)) = sub junk (Z.to_nat off + s) n.
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map]. rewrite sub_S by lia. f_equal.
  - rewrite Hf by lia. unfold orc. replace (Z.to_nat (off + Z.of_nat s)) with (Z.to_nat off + s)%nat by lia.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
  - replace (S (Z.to_nat off + s)) with (Z.to_nat off + S s)%nat by lia. apply IH; [exact H0| lia|]. intros i Hi. apply Hf. lia.
Qed.

Lemma av8_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = g (off + i)) ->
  av8 a n = sub junk (Z.to_nat off) (Z.to_nat n).
Proof.
  intros a off n H0 Hn H Hf. unfold av8, zseq.
  rewrite (u8_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma u16_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 2 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = ole g (off + 2 * i) 2) ->
  u16s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 2 * s) (2 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite le2_Z, le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 2 * Z.of_nat s)) with (Z.to_nat off + 2 * s)%nat by lia.
  replace (Z.to_nat off + 2 * S s)%nat with (Z.to_nat off + 2 * s + 2)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av16_orc : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 2 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = ole g (off + 2 * i) 2) ->
  u16s (av16 a n) = sub junk (Z.to_nat off) (Z.to_nat (2 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av16, zseq.
  rewrite (u16_map_seq (arr_get a) off (Z.to_nat n) 0) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  f_equal; lia.
Qed.


Lemma avct_orc : forall (fc dl : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get fc i = ole g (off + 4 * i) 2) ->
  (forall i, 0 <= i < n -> arr_get dl i = ole g (off + 4 * i + 2) 2) ->
  u16s (avct fc dl n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros fc dl off n H0 Hn H Hfc Hdl. unfold avct, zseq.
  change (map (ctw fc dl) (map Z.of_nat (seq 0 (Z.to_nat (2 * n)))))
    with (map (fun k => wz ((fun k => if Z.even k then arr_get fc (k / 2) else arr_get dl (k / 2)) k)) (map Z.of_nat (seq 0 (Z.to_nat (2 * n))))).
  rewrite (u16_map_seq _ off (Z.to_nat (2 * n)) 0); [f_equal; lia| exact H0| lia|].
  intros k Hk. cbv beta. destruct (even_div2_cases k ltac:(lia)) as [[E D]|[E D]]; rewrite E.
  - rewrite Hfc by lia. f_equal. lia.
  - rewrite Hdl by lia. f_equal. lia.
Qed.

Lemma u32_map_seq : forall (f : Z -> Z) off n s, 0 <= off -> off + 4 * Z.of_nat (s + n) <= LEN ->
  (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> Z_to_le_bytes 4 (f i) = Z_to_le_bytes 4 (ole g (off + 4 * i) 4)) ->
  u32s (map (fun i => wz (f i)) (map Z.of_nat (seq s n))) = sub junk (Z.to_nat off + 4 * s) (4 * n).
Proof.
  intros f off n. induction n as [|n IH]; intros s H0 H Hf; [reflexivity|].
  cbn [seq map u32s]. rewrite le4_Z, Hf by lia. rewrite le_ole by lia.
  rewrite (IH (S s)) by (try exact H0; try lia; intros i Hi; apply Hf; lia).
  replace (Z.to_nat (off + 4 * Z.of_nat s)) with (Z.to_nat off + 4 * s)%nat by lia.
  replace (Z.to_nat off + 4 * S s)%nat with (Z.to_nat off + 4 * s + 4)%nat by lia.
  rewrite sub_app. f_equal. lia.
Qed.

Lemma av32_orc_s : forall (a : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= LEN ->
  (forall i, 0 <= i < n -> arr_get a i = swrap32 (ole g (off + 4 * i) 4)) ->
  u32s (av32 a n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof.
  intros a off n H0 Hn H Hf. unfold av32, zseq.
  rewrite (u32_map_seq (arr_get a) off (Z.to_nat n) 0); [f_equal; lia| exact H0| lia|].
  intros i Hi. rewrite Hf by lia. apply swrap32_le.
Qed.
End Cells.


Lemma arr_u8_of_get : forall junk off n i, arr_get (arr_u8_of (orc junk) off 1 n) i = orc junk (off + i).
Proof. intros. unfold arr_u8_of. rewrite arr_get_init. unfold init_u8. rewrite wrap8_g by apply orc_range. f_equal. lia. Qed.
Lemma arr_u16_of_get : forall junk off stride n i, arr_get (arr_u16_of (orc junk) off stride n) i = ole (orc junk) (off + stride * i) 2.
Proof. intros. unfold arr_u16_of. rewrite arr_get_init, (init_u16_ole _ (orc_range junk)). f_equal. lia. Qed.
Lemma arr_s32_of_get : forall junk off stride n i, arr_get (arr_s32_of (orc junk) off stride n) i = swrap32 (ole (orc junk) (off + stride * i) 4).
Proof. intros. unfold arr_s32_of. rewrite arr_get_init, (init_u32_ole _ (orc_range junk)). f_equal. f_equal. lia. Qed.




Lemma cb_sub : forall m A (junk : list byte) (off n : nat), rw_cells psegs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells psegs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB psegs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as S.
  cbn [app mk_CB_cells] in S.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in S.
  apply rw_cells_app in S. destruct S as [_ S]. apply rw_cells_app in S. destruct S as [S _].
  cbn [cells_size csize] in S. rewrite Nat.add_0_r in S. exact S.
Qed.

Lemma cb_subZ : forall m A (junk : list byte) (off n : Z), rw_cells psegs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells psegs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.


Lemma ole_zero : forall g n b, (forall k, b <= k < b + Z.of_nat n -> g k = 0) -> ole g b n = 0.
Proof.
  intros g n. induction n as [|n IH]; intros b H; cbn [ole]; [reflexivity|].
  rewrite H by lia. rewrite IH by (intros k Hk; apply H; lia). lia.
Qed.

Lemma jw_zero : forall junk off, 0 <= off -> (forall k, off <= Z.of_nat k < off + 8 -> nth k junk b0 = b0) -> jw junk off = wz 0.
Proof.
  intros junk off H0 HZ. unfold jw. f_equal.
  rewrite (init_u64_ole (orc junk) (orc_range junk)). rewrite Z.add_0_r.
  apply ole_zero. intros k Hk. unfold orc. rewrite HZ by lia. reflexivity.
Qed.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZProg DeflateLz Deflate RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require FillWinModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZProg OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.DeflateLz OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Deflate OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflateInitLib OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeI5b OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition dsA_raw (pS pPB pPO pGZ pW pP pH : word) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 pS;
   C4 (wz (ds_status s)); CB 4 h1;
   C8 pPB;
   C8 (wz (ds_pending_buf_size s));
   C8 pPO;
   C8 (wz (ds_pending s));
   C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ;
   C8 (wz (ds_gzindex s));
   C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s));
   C4 (wz (ds_w_bits s));
   C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 pW;
   C8 (wz (ds_window_size s));
   C8 pP;
   C8 pH;
   C4 (wz (ds_ins_h s));
   C4 (wz (ds_hash_size s));
   C4 (wz (ds_hash_bits s));
   C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s));
   C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s));
   C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s));
   C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s));
   C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s));
   C4 (wz (ds_level s));
   C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

Lemma dsA_raw_eq : forall L s h1 h2 h3 h4 h5,
  dsA_cells L s h1 h2 h3 h4 h5
  = dsA_raw (wz (dl_S L)) (wz (dl_Ab L)) (wz (dl_Ab L + ds_pending_out s)) (wz (ds_gzhead s)) (wz (dl_Aw L)) (wz (dl_Ap L)) (wz (dl_Ah L)) s h1 h2 h3 h4 h5.
Proof. reflexivity. Qed.


Definition dsD_raw (pSB : word) (s : deflate_state) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0;
   C8 pSB;
   C4 (wz (ds_lit_bufsize s));
   C4 (wz (ds_sym_next s));
   C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s));
   C8 (wz (ds_static_len s));
   C4 (wz (ds_matches s));
   C4 (wz (ds_insert s));
   C2 (wz (ds_bi_buf s)); CB 2 h2;
   C4 (wz (ds_bi_valid s));
   CB 4 h3; C4 (wz 0);
   C8 (wz (ds_high_water s));
   CB 4 h4; C4 (wz 0)].

Lemma dsD_raw_eq : forall L s h0 h1 h2 h3 h4,
  dsD_cells L s h0 h1 h2 h3 h4 = dsD_raw (wz (dl_Ab L + ds_lit_bufsize s)) s h0 h1 h2 h3 h4.
Proof. reflexivity. Qed.


Lemma le1_orc_cons : forall junk off (l : list byte), 0 <= off -> off + 1 <= Z.of_nat (length junk) ->
  Z_to_bv 8 (init_u8 (orc junk) off 0) :: l = sub junk (Z.to_nat off) 1 ++ l.
Proof. intros junk off l H0 H. rewrite <- (le1_orc junk off H0 H). reflexivity. Qed.


Section Recast.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells psegs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells psegs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  prep GA 0 212. rewrite Z.add_0_r in GA.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsA_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match].
    rewrite ?le1_orc by lia.
    rewrite ?le8_orc_s, ?le8_orc, ?le4_orc_s, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 212))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 212)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_Bi :
  rw_cells psegs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells psegs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recast; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.


Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells psegs m (As + 5881)
    (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_dinit_kit ()) [] "p%1p%2p%3p%4p%5p'2g0000g001US10g001oS11g002NS12g002ng003QS13g003oS14Q14Q14g004TS15O1O1S16O1S17O1S18O1S19p,4junkO2S1:g0059S1;g005YS1<Q14Q14Q14Q14g0067S1=Q14Q1=Q14Q1=Q1=Q1=Q14Q15O1O1S1>O1S1?O1O1S1@O1O1S1AO1O1O1O1O1O1S1BO1S1CO3S1Dg006\Q10g008BS1Eg008`S1FQ1:O1S1GQ1BO3p,1Hg009@S1Hg00:WS1Ip,1mp,2Asg00;lS1Jg00<LS1Kg00=bS1LQ1Cp,4junkO2g00?8S1MQ1KO1O3O4g00?XS1NQ11Q1CQ11Q1HQ1Ip,1mp,2AsQ1JQ1KQ1Lf0p,4junkO2Q1MQ1KO1O3O4i201npB0120f0Q1:f2O6Q1HQ1Ip,1mp,2AsQ1JQ1KQ1LQ1:p,4junkO2Q1MQ1KO1O3O4g00@6p,1mp,2Asp,4junkQ1<Q1=Q14Q14Q1=Q1=Q1=Q1=Q1=Q14Q1?O1O1O1O1O1O1O1O1O1O1S1OQ1<Q1=Q1=Q1=Q14Q1>O1O1O1O1O1S1Pf0g00AQQ1DQ10Q1EQ1Gg00B8S1Qg00BUS1RQ1BO2S1SO3S1Tg00C3S1UQ11Q1EQ10Q11O1Q1FQ10Q1EO1Q11Q11g00CXQ10Q1EQ1Ff1O1Q1Ff0O1O3Q10Q11f1f0O3g00D5f1f0O2O3i211ypB0121i221xpB0122Q1:Q1Gg00DXS1VQ1EQ1GO2S1WQ1CQ1EQ1QQ1Rf0O2pB0122S1XQ1BO1g00E2S1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1Xg00EWS1ZQ1BQ1BQ1VQ1EQ1BO2S1[O<O<f3O4S1\Q1Tg00FDQ1:O1S1]g00FiS1^Q1RQ1GO2S1_g00GES1`Q1RQ1BO2S1ag00GgS1bg00HAS1cg00H\S1dQ1RQ1BO2S1eQ10Q1EQ1SQ1BO3O2Q1cQ1^Q1BQ1RO2S1fQ10Q1EQ1SQ1RO3O2O2S1gQ1SQ1EQ1Mg00I8S1hO1g00IdS1iQ1hO1g00JDS1jQ1EO1g00JbS1kQ1EO1g00K@S1lg00KdS1mQ1EO1g00LOS1ng00LnS1oQ1og00MNS1pg00MnS1qQ1Eg00NYS1rQ1EQ1RO2S1sg00O<S1tQ1rQ1EQ1OO2S1uO4g00OcS1vO7g00PCQ1mQ1EO1Q1pO2S1wg00Pef0f2Q1Vg00QWS1xg00R7S1yO2Q10Q1xg00RWf0f2O2Q1yO3dg00SCQ1EQ1Rf1O3O4S1zi234__ffpB2123i248__varmappB2124i255__witpB2125Q1^Q1RQ1OO2f0i267__arithpB2126S1{i272z0pB2127i282H0pB2128i294cstrpB2129i2:4LEN0pB212:Q1\Q1TQ1]Q1_Q1aQ1gQ1SQ1EQ1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ1PO2S1|O4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ1PO2f0pB2126pB2127pB2128pB2129pB212:Q1\Q1TQ1]Q1_Q1aQ1gQ1SQ1Ep-0p-0Q1EQ1EQ1JQ1hg00SbS1}g00TNS1~Q1Eg00U7S20Q1Eg00U`Q1Eg00VAQ15O1O2S21g00V_S22Q1Eg00WHS23Q23g00WgS24O1O1S25O2S26O3Q1~Q1EQ20Q1EQ21Q22Q1EQ23Q24O1O2O3Q22Q1EQ24O2O3S27O3g00XFS28O2Q1MQ1hO1O3Q1iQ1hO1g00Y2Q1Eg00YPS29Q1Ef2O2f1Q1jQ1EO1O4S2:Q1kQ1EO1g00YnS2;Q1mQ1EO1Q1nQ1oQ1oQ1pg00ZRS2<Q1mQ1EO1Q1nQ1oQ1oQ1pg00[6S2=Q1mQ1EO1Q1nQ1oQ1oQ1pg00[ZS2>Q1mQ1EO1Q1nQ1oQ1oQ1pf4O6S2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1Eg00\>S2@Q1EQ14Q15O1O2S2Ag00\aS2BQ1rQ1EQ1BO2S2CO4Q1vO7S2DO7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2CQ1tQ1sO4Q1vO7Q2>Q1mQ1EO1Q1nQ1oQ1oQ1pf5O6S2EO7O7g00]HS2FQ1oO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2@Q1EQ15O2S2GQ2BQ2AO4Q1vO7Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1Eg00]jS2HQ1EQ1uQ1|O3Q1tQ2GO4Q1vO7O8O8Q1wQ1zpB2123pB2124pB2125i2;4__x1pB012;i2<4__x2pB012<i2=4__p1pB012=i2>4__p2pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef1Q1BO3O2Q1cQ1ff3O2O2Q10Q1Ef1f2O3Q1^g00^MS2IQ1OQ1PO2f2O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q10Q1Ef1Q1RO3S2JQ1ef1Q1Gf2f4O6pB2126pB2127pB2128pB2129pB212:O9Q1HQ1Ip,1mQ2Ip,2AsQ1OO2S2KQ1JQ1KQ1LQ1;Q1PO1S2Lg00^jS2Mp,4junkQ1;Q1OO1S2NQ2LO3S2OO2Q1MQ1KO1O3S2PO4g00`Ap,1mQ2KQ2Pg00a_g00c:p,4junkQ1<Q14Q14Q14Q14Q14Q14Q14Q1@O1S2QO1S2RO1S2SO1O1O1O1O1S2TO2S2Ug00dPg00f1S2Vp,4junkO1p,1bp,2csO3S2Wg00gHS2Xp,4junkQ1OQ23Q23Q23Q23Q23Q25O1O1S2YO1O1O1S2ZO3Q2Xp,4junkQ1<Q14Q14Q1=Q14Q1=Q2RO1S2[O1S2\O1O1O1O1S2]Q2YO3Q2Xp,4junkQ1<Q14Q1=Q14Q14Q1=Q1=Q2QO1S2^O1S2_O1S2`O1S2aO1O1O1S2bQ25O3Q2Xp,4junkQ1<Q14Q14Q14Q1=Q2_O1S2cO1O1O1O1S2dQ2YO3Q2Xp,4junkQ1<Q14Q14Q14Q1=Q14Q1AO1S2eO1S2fO1O1O1O1S2gQ2YO3O7S2hf0g00h^S2iQ10Q11Q12Q19Q2Mp,4junkQ2NQ2ZO3S2jO2Q2ZO3Q1cg00i9S2kQ1cQ2kQ1cQ2kQ1cQ2kQ1cQ10Q11Q12Q19Q2Mp,4junkQ1;Q2]O1S2lQ2YO3S2mO2Q2YO3S2nQ1cQ2kQ1cQ2kQ1cQ2kQ1cQ2kQ1cQ2kQ1cQ10Q11Q12Q19Q2Mp,4junkQ1;Q2bO1S2oQ25O3S2pO2Q25O3S2qQ1cQ2kQ1cQ10Q11Q12Q19Q2Mp,4junkQ1;Q2dO1S2rQ2YO3S2sO2Q2YO3S2tQ1cQ2kQ1cQ2kQ1cQ10Q11Q12Q19Q2Mp,4junkQ1;Q2gO1S2uQ2YO3S2vO2Q2YO3S2wQ1cQ2kQ2kO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2g00iUS39p,4junkQ2NQ2Zg00k3S3:g00k^S3;g00l8S3<Q2NQ2ZO2S3=Q1:O2Q1^Q2IQ1QQ1RQ1OO2S3>Q1<Q1=Q1=Q15O1O1O1S3?O2S3@Q1GO2Q1UQ11Q1EQ3;Q1FQ1^g00lOS3AQ3=Q3@g00m1S3BQ11Q11Q11Q1EQ1EQ1Eg00mWS3CQ1FQ1FQ1FQ2Ig00n7S3DQ2NQ3>Q1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1XQ1ZQ1OQ1OQ1VQ1EQ1OO2O<Q2ZQ3?Q1VQ1EQ3?O2OBQ1:Q1GQ1WO<Q1]Q1_Q1`Q1RQ1OO2Q1bQ1cQ1dQ1RQ1OO2S3EQ10Q1EQ3>Q1OO3O2Q1cQ1^Q1OQ1RO2S3FQ10Q1EQ3>Q1RO3O2O2Q3>Q1Ep-0p-0Q1EQ1EQ1JQ1hQ1}Q1~Q1EQ26Q27O3Q28O2Q1MQ1hO1O3S3GQ1iQ1hO1Q2:Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2<Q1mQ1EO1Q1nQ1oQ1oQ1pQ2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ1uO4Q1vO7O7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1uQ1tQ1sO4Q1vO7Q2EO7O7Q2FQ1oO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2DQ2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ2GQ1rQ1EQ3?O2O3Q1tQ2AO4Q1vO7O8O8Q1wQ1zpB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef0Q1OO3O2Q1cQ3Ff3O2O2Q10Q1Ef2Q1BO3S3HQ1^Q2If2Q3?O2f3O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q2JQ3EQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2iQ2kQ38g00nZS3IQ2iQ2kQ37Q3IQ2iQ2kQ36Q3IQ2iQ2kQ35Q3IQ2iQ2nQ34Q39p,4junkQ2lQ2YQ3:Q3;Q3<Q2lQ2YO2S3JQ1:O2Q1^Q2IQ1QQ1RQ2]O2S3KQ1<Q16O1S3LO2S3MQ1GO2Q1UQ11Q1EQ3;Q1FQ1^Q3AQ3JQ3MQ3BQ11Q11Q11Q1EQ1EQ1EQ3CQ1FQ1FQ1FQ2IQ3DQ2lQ3KQ1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1XQ1ZQ2]Q2]Q1VQ1EQ2]O2O<Q2YQ3LQ1VQ1EQ3LO2S3NOBQ1:Q1GQ1WO<Q1]Q1_Q1`Q1RQ2]O2Q1bQ1cQ1dQ1RQ2]O2S3OQ10Q1EQ3KQ2]O3O2Q1cQ1^Q2]Q1RO2S3PQ10Q1EQ3KQ1RO3O2O2Q3KQ1Ep-0p-0Q1EQ1EQ3GQ1iQ1hO1Q2:Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2<Q1mQ1EO1Q1nQ1oQ1oQ1pQ2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ1rQ1EQ2]O2S3QO4Q1vO7O7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ3QQ1tQ1sO4Q1vO7Q2EO7O7Q2FQ1oO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2DQ2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ2GQ1rQ1EQ3LO2S3RO3Q1tQ2AO4Q1vO7O8S3SO8Q1wQ1zpB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef0Q2]O3O2Q1cQ3Pf3O2O2Q3HQ1^Q2If2Q3LO2f3O2pB1000S3TpB1000pB112;pB112<pB112=pB112>f0Q2JQ3OQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2iQ2kQ33Q3IQ2iQ2kQ32Q3IQ2iQ2kQ31Q3IQ2iQ2kQ30Q3IQ2iQ2kQ2~Q3IQ2iQ2qQ2}Q39p,4junkQ2oQ25Q3:Q3;Q3<Q2oQ25O2S3UQ1:O2Q1^Q2IQ1QQ1RQ2bO2S3VQ1<Q14Q15O1O1S3WO2S3XQ1GO2Q1UQ11Q1EQ3;Q1FQ1^Q3AQ3UQ3XQ3BQ11Q11Q11Q1EQ1EQ1EQ3CQ1FQ1FQ1FQ2IQ3DQ2oQ3VQ1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1XQ1ZQ2bQ2bQ1VQ1EQ2bO2O<Q25Q3WQ1VQ1EQ3WO2OBQ1:Q1GQ1WO<Q1]Q1_Q1`Q1RQ2bO2Q1bQ1cQ1dQ1RQ2bO2S3YQ10Q1EQ3VQ2bO3O2Q1cQ1^Q2bQ1RO2S3ZQ10Q1EQ3VQ1RO3O2O2Q3VQ1Ep-0p-0Q1EQ1EQ3GQ1iQ1hO1Q2:Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2<Q1mQ1EO1Q1nQ1oQ1oQ1pQ2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ1rQ1EQ2bO2S3[O4Q1vO7O7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ3[Q1tQ1sO4Q1vO7Q2EO7O7Q2FQ1oO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2DQ2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ2GQ1rQ1EQ3WO2S3\O3Q1tQ2AO4Q1vO7O8O8Q1wQ1zpB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef0Q2bO3O2Q1cQ3Zf3O2O2Q3HQ1^Q2If2Q3WO2f3O2pB1000pB1000pB112;pB112<pB112=pB112>f0Q2JQ3YQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2iQ2kQ2|Q3IQ2iQ2tQ2{Q39p,4junkQ2rQ2YQ3:Q3;Q3<Q2rQ2YO2S3]Q1:O2Q1^Q2IQ1QQ1RQ2dO2S3^Q3LO2S3_Q1GO2Q1UQ11Q1EQ3;Q1FQ1^Q3AQ3]Q3_Q3BQ11Q11Q11Q1EQ1EQ1EQ3CQ1FQ1FQ1FQ2IQ3DQ2rQ3^Q1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1XQ1ZQ2dQ2dQ1VQ1EQ2dO2S3`O<Q2YQ3LQ3NOBQ1:Q1GQ1WO<Q1]Q1_Q1`Q1RQ2dO2Q1bQ1cQ1dQ1RQ2dO2S3aQ10Q1EQ3^Q2dO3O2Q1cQ1^Q2dQ1RO2S3bQ10Q1EQ3^Q1RO3O2O2Q3^Q1Ep-0p-0Q1EQ1EQ3GQ1iQ1hO1Q2:Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2<Q1mQ1EO1Q1nQ1oQ1oQ1pQ2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ1rQ1EQ2dO2S3cO4Q1vO7O7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ3cQ1tQ1sO4Q1vO7Q2EO7O7Q2FQ1oO1Q3SO8Q1wQ1zpB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef0Q2dO3O2Q1cQ3bf3O2O2Q3TpB1000pB112;pB112<pB112=pB112>f0Q2JQ3aQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2iQ2kQ2zQ3IQ2iQ2kQ2yQ3IQ2iQ2wQ2xQ39p,4junkQ2uQ2YQ3:Q3;Q3<Q2uQ2YO2S3dQ1:O2Q1^Q2IQ1QQ1RQ2gO2S3eQ3LO2S3fQ1GO2Q1UQ11Q1EQ3;Q1FQ1^Q3AQ3dQ3fQ3BQ11Q11Q11Q1EQ1EQ1EQ3CQ1FQ1FQ1FQ2IQ3DQ2uQ3eQ1YQ1EQ11Q1EQ1EQ1;Q1Ef0pB0122Q1FQ1XQ1ZQ2gQ2gQ1VQ1EQ2gO2O<Q2YQ3LQ3NOBQ1:Q1GQ1WO<Q1]Q1_Q1`Q1RQ2gO2Q1bQ1cQ1dQ1RQ2gO2S3gQ10Q1EQ3eQ2gO3O2Q1cQ1^Q2gQ1RO2S3hQ10Q1EQ3eQ1RO3O2O2Q3eQ1Ep-0p-0Q1EQ1EQ3GQ1iQ1hO1Q2:Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ2<Q1mQ1EO1Q1nQ1oQ1oQ1pQ2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ2?Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ1rQ1EQ2gO2S3iO4Q1vO7O7Q2=Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ3iQ1tQ1sO4Q1vO7Q2EO7O7Q2FQ1oO1Q3SO8Q1wQ1zpB2123pB2124pB2125pB012;pB012<pB012=pB012>p-0p-0Q1EQ1EQ1bQ1cf2Q10Q1Ef0Q2gO3O2Q1cQ3hf3O2O2Q3TpB1000pB112;pB112<pB112=pB112>f0Q2JQ3gQ1Gf1f2f7O6pB2126pB2127pB2128pB2129O4O4Q2iQ2kQ2kQ3IQ3IO4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4O4g00o6S3jQ1JQ1KQ1LQ2ZQ2jO2S3kQ1JQ1Kg010NS3lQ2UO1Q1JQ1Kg011dS3mg013:S3nQ13Q14Q14Q14Q17O1O1O1O1S3og013`Q2WO1O2O1Q1JQ1KQ3mQ3nQ3og015CQ2WO1O2O1Q1JQ1KQ3mQ3nQ3og016cQ2WO1O2O1Q1JQ1KQ1LQ2YQ2mO2Q1JQ1KQ3lQ3nQ3og018BQ2WO1O2O1Q1JQ1KQ3lQ3nQ3og019aQ2WO1O2O1Q1JQ1KQ3mQ3nQ3og01;CQ2WO1O2O1Q1JQ1KQ3mQ3nQ3og01<bQ2WO1O2O1Q1JQ1Kg01>@Q3nQ3og01?VQ2WO1O2O1Q1JQ1KQ1LQ25Q2pO2Q1JQ1KQ3mQ3nQ3og01A4Q2WO1O2O1Q1JQ1KQ1LQ2YQ2sO2Q1JQ1KQ3mQ3nQ3oQ1RO2S3pO1S3qQ1JQ1KQ3lQ3nQ3og01BTQ2WO1O2O1Q1JQ1KQ1LQ2YQ2vO2Q1JQ1KQ3qQ1MQ1KO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3rO3O3O1eQ3jQ2hO1eQ1NQ1iQ19O1S3sQ2Mp,4junkQ1;Q2TO1Q23Q2ZO1S3tO3S3uQ3sQ10Q3sg01D6S3vQ19Q2jQ3vQ19f0Q3vQ19g01DSS3wQ3nQ3og01EdS3xQ2Vp,4junkO1Q1<Q14Q14Q14Q1=Q2SO1S3yO1O1O1O1S3zQ1RO3O2O1S3{Q3vQ19Q3wQ3nQ3oQ3xQ2Vp,4junkO1Q1<Q14Q14Q1=Q3yO1O1O1O1S3|Q1RO3O2O1S3}Q3vQ19Q3wQ3nQ3oQ3xQ2Vp,4junkO1Q1<Q14Q14Q14Q2\O1O1O1O1S3~Q1RO3O2O1S40Q3vQ19Q2mQ3vQ19g01G;S41Q3nQ3og01HLS42Q2Vp,4junkO1Q1<Q14Q14Q14Q1=Q2[O1O1O1O1O1S43Q1RO3O2O1S44Q3vQ19Q41Q3nQ3oQ42Q2Vp,4junkO1Q1<Q14Q14Q14Q14Q14Q2^O1S45O1O1O1O1O1S46Q1RO3O2O1S47Q3vQ19Q3wQ3nQ3oQ3xQ2Vp,4junkO1Q1<Q14Q14Q14Q1=Q45O1S48O1O1O1O1S49Q1RO3O2O1S4:Q3vQ19Q3wQ3nQ3oQ3xQ2Vp,4junkO1Q1<Q14Q14Q1=Q48O1O1O1O1S4;Q1RO3O2O1S4<Q3vQ19g01IcQ3nQ3og01K4Q2Vp,4junkO1Q1<Q14Q14Q2aO1O1O1S4=Q1RO3O2O1S4>Q3vQ19Q2pQ3vQ19Q3wQ3nQ3og01LKQ3xQ2Vp,4junkO1Q1<Q14Q14Q1=Q2`O1O1O1O1S4?Q1RO3O1O2O1S4@Q3vQ19Q2sQ3vQ19Q3wQ3pO1S4AQ3vQ19Q41Q3nQ3oQ42Q2Vp,4junkO1Q2dQ1RO3O2O1S4BQ3vQ19Q2vQ3vQ19Q4AQ1MQ19O1S4CO3O3S4DO3O3O3O3O3O3O3O3S4EO3S4FO3O3O3O3O3O3O3Q3vQ19Q2OQ4CO3S4GO3i2?1lpB012?Q1NQ3sQ2Mp,4junkQ1;Q43O1Q3tO3S4HQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q3{Q3vQ19Q3}Q3vQ19Q40Q3vQ19Q2mQ3vQ19f0Q4FO3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q46O1Q3tO3S4IQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q3{Q3vQ19Q3}Q3vQ19Q40Q3vQ19Q2mQ3vQ19Q4HQ3vQ19f0Q4EO3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ2rQ3tO3S4JQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q3{Q3vQ19Q3}Q3vQ19Q40Q3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4:Q3vQ19Q4<Q3vQ19Q4>Q3vQ19Q2pQ3vQ19Q4@Q3vQ19Q2sQ3vQ19Q4AQ3vQ19f0Q4DO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q4?O1Q2YO3S4KQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q3{Q3vQ19Q3}Q3vQ19Q40Q3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4:Q3vQ19Q4<Q3vQ19Q4>Q3vQ19Q2pQ3vQ19f0Q3vQ19Q2sQ3vQ19Q4AQ3vQ19Q4JQ4DO3S4LO3S4MO3S4NO3O3O3O3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q3zO1Q2YO3S4OQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19f0Q3vQ19Q3}Q3vQ19Q40Q3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4:Q3vQ19Q4<Q3vQ19Q4>Q3vQ19Q2pQ3vQ19Q4KQ4NO3S4PO3S4QO3S4RO3S4SO3O3O3O3S4TO3S4UO3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q3|O1Q2YO3S4VQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19f0Q4UO3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q3~O1Q2YO3S4WQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19f0Q4TO3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q49O1Q2YO3S4XQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19f0Q4SO3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q4;O1Q2YO3S4YQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19f0Q4RO3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2Mp,4junkQ1;Q4=O1Q25O3S4ZQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19f0Q4QO3O3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sg01MaS4[Q19Q3nQ18Q1RO2S4\Q2YO3S4]Q3sQ10Q3sQ4Af0O3pB012?S4^Q1VQ3sQ4]O2S4_Q2Mp,4junkQ1;Q1<Q14Q14Q1=Q2cO1O1O1O1S4`O1Q2YO3S4ag01N@S4bQ4`Q2YQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1rQ1EQ1<Q17O1S4cO2S4dQ1tQ1rQ1EQ4`O2S4eO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q4cQ4`O2f0pB2126pB2129Q3:Q1^Q2IQ4`Q1FQ2YO1S4fO2S4gQ1BO2Q1^Q2IQ4`Q3LO2S4hQ1BO2S4iQ1UQ1EQ1EQ1^Q1Ef0pB0122Q1^Q1EQ1Eg01OdQ1^f1f0O2O1pB0121pB0122S4jQ4gQ4hQ3BQ1EQ1EQ1EQ1EQ1EQ1EQ2IQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2IQ1EQ1EQ1VQ1Eg01PBQ1EQ1Eg01PeQ2If1f0O2O4O2i2@1mpB012@pB0120S4kQ4`Q4`Q1VQ1EQ4`O2Q4fQ3LQ1YQ11Q1EQ1EQ1EQ1FQ1FQ1Ef0pB0122Q1Ef0pB0122Q11Q1VQ1EQ1Ff0O1O2pB0122S4lQ2YQ3LQ3NO<S4mOBQ1BQ1BQ1[O<Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ4eQ3RO3Q1tQ2CO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q4if0pB2126pB2129O4O4O6Q10Q3sQ4AQ4aO3S4nQ1NQ3sQ4]Q4^Q4_Q2Mp,4junkQ1;Q1<Q14Q14Q1=Q2fO1O1O1O1S4oO1Q2YO3S4pQ4bQ4oQ2YQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ4dQ1tQ1rQ1EQ4oO2S4qO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q4cQ4oO2f0pB2126pB2129Q3:Q1^Q2IQ4oQ4fO2S4rQ1BO2Q1^Q2IQ4oQ3LO2S4sQ1BO2S4tQ1UQ1EQ1EQ1^Q1Ef0pB0122Q1^Q4jQ4rQ4sQ3BQ1EQ1EQ1EQ1EQ1EQ1EQ2IQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2IQ4kQ4oQ4oQ1VQ1EQ4oO2Q4fQ3LQ4mOBQ1BQ1BQ1[O<Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ4qQ3RO3Q1tQ2CO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q4tf0pB2126pB2129O4O4O6Q10Q3sQ4AQ4pO3Q1NQ3sQ4[Q19Q4\Q3tO3S4uQ3sQ10Q3sf0Q2Mp,4junkQ1;Q1<Q14Q14Q14Q14Q2eO1O1O1O1O1S4vO1Q3tO3S4wO3pB012?Q1NQ3sQ4uQ3sQ10Q3sQ4uf0O3pB012?Q1VQ3sQ4uO2Q4wQ4bQ4vQ3tQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ4dQ1tQ1rQ1EQ4vO2S4xO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q4cQ4vO2f0pB2126pB2129Q3:Q1^Q2IQ4vQ1FQ3tO1S4yO2S4zQ1BO2Q1^Q2IQ4vQ4cO2S4{Q1BO2S4|Q1UQ1EQ1EQ1^Q1Ef0pB0122Q1^Q4jQ4zQ4{Q3BQ1EQ1EQ1EQ1EQ1EQ1EQ2IQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2IQ4kQ4vQ4vQ1VQ1EQ4vO2Q4yQ4cQ1YQ11Q1EQ1EQ1EQ1FQ1FQ1Ef0pB0122Q1Ef0pB0122Q4lQ3tQ4cQ1VQ1EQ4cO2O<S4}OBQ1BQ1BQ1[O<Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ4xQ4dO3Q1tQ2CO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q4|f0pB2126pB2129O4O4O6Q4JQ4bQ2dQ3tQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ4dQ1tQ3cO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q4cQ2dO2f0pB2126pB2129Q3:Q1^Q2IQ2dQ4yO2S4~Q1BO2Q1^Q2IQ2dQ4cO2S50Q1BO2S51Q1UQ1EQ1EQ1^Q1Ef0pB0122Q1^Q4jQ4~Q50Q3BQ1EQ1EQ1EQ1EQ1EQ1EQ2IQ1Ef0pB0122Q1Ef0pB0122Q1Ef0pB0122Q2IQ4kQ2dQ2dQ3`Q4yQ4cQ4}OBQ1BQ1BQ1[O<Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ3cQ4dO3S52Q1tQ2CO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q51f0pB2126pB2129O4O4O6Q10Q3sQ4JQ4wO3Q4ng01QIQ3sQ10Q3sO1S53g01RCQ3sO1Q3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19Q4ZQ4QO3S54O3S55O3S56O3S57O3S58O3S59O3S5:O3S5;O3S5<O3S5=O3Q3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19Q4ZQ3vQ19Q2pQ3vQ19Q4KQ3vQ19Q2sQ3vQ19Q4aQ4LO3S5>O3S5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5KO3g01S3S5LQ3sQ3sQ3spB1000S5MQ53g01SnS5NQ3sQ3sQ53Q53O4S5OQ3vQ19O1S5Pg01TUS5QQ3sQ5MpB1000S5RQ5NQ3sQ5MQ53Q5OO4S5Sg01UBQ5RQ5Sg01V8S5TQ3sQ5MQ5OQ5TQ3sQ3sQ53g01VoQ3sO1O4O4O3S5UQ5PO4S5VQ2jg01W^S5WQ3sQ2jO2Q5=Q5KQ5LQ3sQ5MQ53Q5OQ5PQ5VQ3uQ5WQ3sQ3uO2Q5<Q5JQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4OQ5WQ3sQ4OO2Q5;Q5IQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4VQ5WQ3sQ4VO2Q5:Q5HQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4WQ5WQ3sQ4WO2Q59Q5GQ5LQ3sQ5MQ53Q5OQ5PQ5VQ2mQ5WQ3sQ2mO2Q58Q5FQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4HQ5WQ3sQ4HO2Q57Q5EQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4IQ5WQ3sQ4IO2Q56Q5DQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4XQ5WQ3sQ4XO2Q55Q5CQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4YQ5WQ3sQ4YO2Q54Q5BQ5LQ3sQ5MQ53Q5OQ5PQ5VQ4ZQ5WQ3sQ4ZO2Q4QQ5AQ5LQ3sQ5MQ53Q5OQ5PQ5VQ2pQ5WQ3sQ2pO2Q4PQ5@Q5LQ3sQ5MQ53Q5OQ5PQ5VQ4KQ5WQ3sQ4KO2Q4NQ5?Q5LQ3sQ5MQ53Q5OQ5PQ5VQ2sQ5WQ3sQ2sO2Q4MQ5>Q5QQ5RQ5SQ5UQ5PQ4AQ4af0Q4LQ4LQ5WQ3sQ4LO2O:O;O;O;O;O;O;O;O;O;O;O;O;O;O;Q4GQ4GQ5WQ3sQ4GO2O9i2A5lemmapB012Af2Q1NQ3sQ4pQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19Q4ZQ3vQ19Q2pQ3vQ19Q4KQ3vQ19Q2sQ3vQ19Q4aQ3vQ19Q4JQ3vQ19Q2vQ3vQ19f0Q4CO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ4wQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19Q4ZQ3vQ19Q2pQ3vQ19Q4KQ3vQ19Q2sQ3vQ19Q4aQ3vQ19f0Q3vQ19Q2vQ3vQ19Q4pQ4CO3O3S5XO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q4GO3pB012?Q1NQ3sQ2OQ3sQ10Q3sQ3vQ19Q2jQ3vQ19Q3uQ3vQ19Q4OQ3vQ19Q4VQ3vQ19Q4WQ3vQ19Q2mQ3vQ19Q4HQ3vQ19Q4IQ3vQ19Q4XQ3vQ19Q4YQ3vQ19Q4ZQ3vQ19Q2pQ3vQ19Q4KQ3vQ19Q2sQ3vQ19Q4aQ3vQ19Q4wQ5XO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3f0O3pB012?S5Yg01XJQ3sg01Xfp,4junkQ1OQ1JQ11Q2ZQ1JQ11Q3tQ1JQ11Q2YQ1JQ11Q2YQ1JQ11Q2YQ1JQ11Q2YQ1JQ11Q3tQ1JQ11Q3tQ1JQ11Q2YQ1JQ11Q2YQ1JQ11Q25Q1JQ11Q25Q1JQ11Q2YQ1JQ11Q2YQ1JQ11Q2YQ1JQ11Q3tQ1JQ11Q2YQ1JQ11Q2YQ1MQ11O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S5ZO3S5[Q5YQ1VQ3sQ5[O2Q2Mp,4junkQ2Ng01ZEQ5ZO1O3g01[Zp,4junkQ5ZQ1OQ1]Q1_Q1{pB2129O4O6Q4Gg01]<Q19Q2OO2O6Q4Jf0O6Q4Af1O6O2i2B2ZHpB212Bi2C2ZBpB212Ci2D2ZApB212DQ4>g01]Zp,4junkQ4=Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ4=O2S5\O4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ4=O2f0pB2126pB2129Q1]Q1_Q1EQ1JQ1hQ1}Q27Q28O2Q1MQ1hO1O3S5]Q1iQ1hO1Q29Q1Ef1O2S5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2GQ2BQ2CO4Q1vO7S5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5\Q3\O3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ10Q1Ef0Q1BO3S5`Q1^Q2IQ4=Q3WO2f1O2pB1000pB112;f0Q1Gf5O2S5apB2126pB2129O4O6Q4<g01_5S5bp,4junkQ4;Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ4;O2S5cO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ4;O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5cQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ4;Q3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q4:Q5bp,4junkQ49Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ49O2S5dO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ49O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5dQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ49Q3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q40Q5bp,4junkQ3~Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ3~O2S5eO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ3~O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5eQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ3~Q3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q3}Q5bp,4junkQ3|Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ3|O2S5fO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ3|O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5fQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ3|Q3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q3{Q5bp,4junkQ3zQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ3zO2S5gO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ3zO2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5gQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ3zQ3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q4@g01`Pp,4junkQ4?Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ4?O2S5hO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ4?O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5hQ3RO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ4?Q3LO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q4Bg01amS5ip,4junkQ2dQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ3cO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ2dO2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ52Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q50f1O2pB1000pB112;Q5apB2126pB2129O4O6Q47Q5ip,4junkQ46Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ46O2S5jO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ46O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5jQ4dO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ46Q4cO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q44Q5ip,4junkQ43Q1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ43O2S5kO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ43O2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5kQ4dO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ43Q4cO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q41Q3nQ3oQ42Q2Vp,4junkO1Q2TQ1RO3O2S5lO1Q5ip,4junkQ2TQ1]Q1_Q1MQ1hO1Q1iQ1hO1Q1jQ1EO1Q1kQ1EO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ1sQ1tQ1rQ1EQ2TO2S5mO4Q1vO7Q1wQ1zpB2123pB2124pB2125Q1^Q1RQ2TO2f0pB2126pB2129Q1]Q1_Q1EQ5]Q1iQ1hO1Q5^Q1kQ1EO1Q2;Q1mQ1EO1Q1nQ1oQ1oQ1pQ5_Q2FQ1oO1Q1lQ1mQ1EO1Q1nQ1oQ1oQ1pQ1qQ1EQ2HQ1EQ5mQ4dO3Q1tQ2GO4Q1vO7O8Q1wQ1zpB2123pB2124pB2125pB012;Q1EQ5`Q1^Q2IQ2TQ4cO2f1O2pB1000pB112;Q5apB2126pB2129O4O6Q10Q3sg01cHS5nQ1JQ1KQ3kQ1JQ1KQ3lQ5lO1Q3rO3O3O1Q5nQ2PO1S5oO3eQ10Q3sQ5nQ2hO1Q5oO3eO7i2E2GApB212Ei2F2H'pB212FpB212Fi2G4LENZpB212Gi2H3LENpB212Ho").
Qed.


Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep m (mkDL 0 As 0 0 0 0 0 0) s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.


Lemma recast_bytes : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat n) junk] -> 0 <= n ->
  u8arr psegs m A (av8 (blk_bytes (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat n) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  rewrite (av8_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_bytes; rewrite arr_get_init; unfold init_u8; rewrite wrap8_g by apply orc_range; reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.

Lemma recast_ush : forall m A (junk : list byte) n, rw_cells psegs m A [CB (Z.to_nat (2 * n)) junk] -> 0 <= n ->
  u16arr psegs m A (av16 (blk_ush (orc junk) n) n).
Proof.
  intros m A junk n H Hn. assert (LEN : length junk = Z.to_nat (2 * n)) by exact (proj1 (proj1 (proj1 H))). apply u8arr_of_rw_cells in H.
  unfold u16arr.
  rewrite (av16_orc junk _ 0 n) by (try lia; intros i Hi; unfold blk_ush; rewrite arr_get_init, (init_u16_ole _ (orc_range junk)); reflexivity).
  change (Z.to_nat 0) with 0%nat. rewrite <- LEN, sub_all. exact H.
Qed.



From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Str_memset.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Zlib_iface.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation wq := (Z_to_bv 64).


Lemma relro_clean_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m (N1 & N2 & _) a Ha. unfold RELRO_LO, RELRO_HI in Ha. unfold ZL_RELRO_LO, ZL_RELRO_HI in N1. unfold ZL_GOT_LO, ZL_GOT_HI in N2.
  destruct (Z_lt_le_dec (bv_unsigned a) 0x29078); [apply N1| apply N2]; lia.
Qed.


Lemma config6_relro : forall m, relro_clean m ->
  rw_cells psegs m 0x28f78 [C2 (wq 8); C2 (wq 16); C2 (wq 128); C2 (wq 128); C8 (wq 0x194dc)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C2 (wq 8); C2 (wq 16); C2 (wq 128); C2 (wq 128); C8 (wq 0x194dc)]).
  apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_recast psegs m 0x28f78 [CB 16 (cells_bytes cs)] cs).
  - apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_image0 psegs m 0x28f78 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 16 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 16. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.



Lemma got_zalloc_relro : forall m, relro_clean m ->
  rw_cells psegs m 0x290d0 [C8 (wq 0x28fb8)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x28fb8)]).
  apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_recast psegs m 0x290d0 [CB 8 (cells_bytes cs)] cs).
  - apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_image0 psegs m 0x290d0 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.


Lemma cells_merge44 : forall m A pre (a b : word) post, rw_cells psegs m A (pre ++ C4 a :: C4 b :: post) ->
  rw_cells psegs m A (pre ++ CB 8 (le4 a ++ le4 b) :: post).
Proof.
  intros m A pre a b post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. split; [rewrite length_app, !length_le4; reflexivity| tauto].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma cells_split8_0 : forall m A pre post, rw_cells psegs m A (pre ++ C8 (wq 0) :: post) ->
  rw_cells psegs m A (pre ++ C4 (wq 0) :: C4 (wq 0) :: post).
Proof.
  intros m A pre post H. eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf] in *. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. change (le8 (wq 0)) with (le4 (wq 0) ++ le4 (wq 0)). rewrite <- !app_assoc. reflexivity.
Qed.


Lemma u16s_zero_seq : forall (f : Z -> Z) n s, (forall i, Z.of_nat s <= i < Z.of_nat (s + n) -> f i = 0) ->
  u16s (map (fun i => wq (f i)) (map Z.of_nat (seq s n))) = repeat b0 (2 * n).
Proof.
  intros f n. induction n as [|n IH]; intros s Hf; [reflexivity|].
  cbn [seq map u16s]. rewrite Hf by lia. rewrite (IH (S s)) by (intros i Hi; apply Hf; lia).
  replace (2 * S n)%nat with (2 + 2 * n)%nat by lia. rewrite repeat_app. reflexivity.
Qed.

Lemma av16_zero : forall (a : arr) n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) ->
  u16s (av16 a n) = repeat b0 (Z.to_nat (2 * n)).
Proof.
  intros a n Hn Hf. unfold av16, zseq. rewrite (u16s_zero_seq (arr_get a) (Z.to_nat n) 0) by (intros i Hi; apply Hf; lia).
  f_equal. lia.
Qed.


Lemma c2_u8arr : forall m A (w : word), rw_cells psegs m A [C2 w] -> u8arr psegs m A (le2 w).
Proof.
  intros m A w [[_ Hb] Hw]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. cbn [cells_size csize] in Hw.
  split; [exact Hb| rewrite length_le2; exact Hw].
Qed.

Lemma head_cleared : forall m A (a : arr),
  rw_cells psegs m A [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (A + 65534) [C2 (wq 0)] -> arr_len a = 32768 ->
  u16arr psegs m A (av16 (arr_fill (arr_set a (32768 - 1) DeflateState.NIL) 0 (32768 - 1) 0) 32768).
Proof.
  intros m A a H1 H2 LEN. apply u8arr_of_rw_cells in H1. apply c2_u8arr in H2.
  unfold u16arr. rewrite (av16_zero _ 32768) by (first [lia | intros i Hi; apply OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefDeflSafeI6.RefDeflSafeI5b.cleared_get; [exact LEN| exact Hi]]).
  replace (repeat b0 (Z.to_nat (2 * 32768))) with (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534) ++ le2 (wq 0)).
  - apply u8arr_app. split; [exact H1|]. rewrite repeat_length. replace (A + Z.of_nat (Z.to_nat 65534)) with (A + 65534) by lia. exact H2.
  - change (le2 (wq 0)) with (repeat b0 2). change (Z_to_bv 8 (0 mod 256)) with b0. rewrite <- repeat_app.
    replace (Z.to_nat (2 * 32768)) with (Z.to_nat 65534 + 2)%nat by lia. reflexivity.
Qed.


Lemma dhead_LM_cleared : forall m L X, ds_hash_size X = 32768 -> dlens X ->
  rw_cells psegs m (dl_Ah L) [CB (Z.to_nat 65534) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 65534))] ->
  rw_cells psegs m (dl_Ah L + 65534) [C2 (wq 0)] -> dhead m L (RefDeflateInitLib.LM X).
Proof.
  intros m L X EHX LENS POST H2.
  unfold dhead, RefDeflateInitLib.LM, DeflateLz.clear_hash. FillWinModel.dsred. rewrite EHX.
  apply head_cleared; [exact POST| exact H2| exact (ln_head _ LENS)].
Qed.





Lemma errmsg6_relro : forall m, relro_clean m -> rw_cells psegs m 0x28fe8 [C8 (wq 0x104c9)].
Proof.
  intros m RC. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  pose (cs := [C8 (wq 0x104c9)]).
  apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_recast psegs m 0x28fe8 [CB 8 (cells_bytes cs)] cs).
  - apply (OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P.Str_memset.InitMem.rw_cells_image0 psegs m 0x28fe8 (cells_bytes cs)).
    + intros a Ha. apply RC. change (Z.of_nat (length (cells_bytes cs))) with 8 in Ha. lia.
    + vm_compute. reflexivity.
    + lia.
    + change (Z.of_nat (length (cells_bytes cs))) with 8. lia.
  - cbn. repeat split; exact I.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.


Lemma zs_tail_recast : forall m A pre (jrest : list byte), rw_cells psegs m A (pre ++ [CB 24 jrest]) ->
  exists (dt : word) (p3 : list byte) (adl resv : word), rw_cells psegs m A (pre ++ [C4 dt; CB 4 p3; C8 adl; C8 resv]).
Proof.
  intros m A pre jrest H.
  assert (LEN : length jrest = 24%nat).
  { destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [_ [W _]]. exact W. }
  destruct (Zh_kit.le4_of_bytes (firstn 4 jrest)) as (zd & _ & Ed); [rewrite length_firstn; lia|].
  destruct (Zh_kit.le8_of_bytes (firstn 8 (skipn 8 jrest))) as (za & _ & Ea); [rewrite length_firstn, length_skipn; lia|].
  destruct (Zh_kit.le8_of_bytes (skipn 16 jrest)) as (zr & _ & Er); [rewrite length_skipn; lia|].
  exists (wq zd), (firstn 4 (skipn 4 jrest)), (wq za), (wq zr).
  eapply Zh_kit.rw_cells_recast; [exact H| |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. destruct Hwf as [W1 _]. apply cells_wf_app. split; [exact W1|].
    cbn [cells_wf cell_wf]. repeat split. rewrite length_firstn, length_skipn. lia.
  - rewrite !cells_bytes_app. f_equal. cbn [cells_bytes cbytes]. rewrite Ed, Ea, Er, !app_nil_r.
    transitivity (firstn 4 jrest ++ skipn 4 jrest); [f_equal| apply firstn_skipn].
    transitivity (firstn 4 (skipn 4 jrest) ++ skipn 4 (skipn 4 jrest)); [f_equal| apply firstn_skipn].
    rewrite skipn_skipn. change (4 + 4)%nat with 8%nat.
    transitivity (firstn 8 (skipn 8 jrest) ++ skipn 8 (skipn 8 jrest)); [f_equal; rewrite skipn_skipn; reflexivity| apply firstn_skipn].
Qed.

Lemma agree_on_trans : forall lo hi m1 m2 m3, agree_on lo hi m1 m2 -> agree_on lo hi m2 m3 -> agree_on lo hi m1 m3.
Proof.
  intros lo hi m1 m2 m3 H1 H2 a Ha. destruct (H1 a Ha) as [E1 W1]. destruct (H2 a Ha) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma agree_on_refl : forall lo hi m, agree_on lo hi m m.
Proof. intros lo hi m a _. auto. Qed.


Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.
