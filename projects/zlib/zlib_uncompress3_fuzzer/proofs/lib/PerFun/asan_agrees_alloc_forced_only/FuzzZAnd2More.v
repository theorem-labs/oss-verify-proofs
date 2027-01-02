(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma; its
   top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local; 1 Local redefinition of a
   tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its top-level ::= of Zify.zify_convert_to_euclidean_division_equations_flag is #[export]. *)
(* Modified by Theorem Labs, 2026-12: its #[export] redefinition of
   Zify.zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzZ.v, SHA-256
   763ac860b1a3c036d945c4e6cc35df6433c9fc6abd0ea52c51af7e97435e8ae6 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzCk.v, SHA-256
   9a733bda72170169f5c2d0b39fa3ba7570a06aa325b45a21c6ebf870251f8762; 2 files joined in one, each a module with its old
   name; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzZAndFuzzCk.v, SHA-256
   5e1f55b29c8b455330cd80511c744aaa6cf14ecf9049fa00316bfadbee948fdc,
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzLibAndFuzzAdlerLib.v, SHA-256
   0a23f4eb13cb88facf8498bd3b1056fa9481b0e158738d40cb05cddf3dc42518, and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/FuzzLib_generalAndFuzzAdlerLib_general.v, SHA-256
   70e7e1e1ea219ff03de5400e4ccbdcad2be7aef8feaf17cf856e34422dc8c797; 3 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/FuzzZAnd2More.v, SHA-256
   7471d080e8ea0ce1a11bbc03790b873257a2ce344db9b35b2dfd36a93e938fcd; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them FuzzZAnd2More.<module>: FuzzZ,
   FuzzAdlerLib, FuzzLib. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require PropExec
  WalkBasicsAndTraceLemmas_SeqExec WalkBasicsAndTraceLemmas_StepTac StoreOkAnd2More WalkBasicsAndChecksumLemmas
  WalkBasics TraceLemmas_Files FuzzMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmas_Writes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables CkModel
  CkMathCrc CkMathAdler CkWalk.

Module FuzzZ.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. 
Import AsanTraceLemmas_Writes.CatSim. 
Import WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  StoreOkAnd2More.Hoare
    WalkBasicsAndChecksumLemmas.WalkTac
  StoreOkAnd2More.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Abbreviation two32 := 4294967296%Z.
Abbreviation two64 := 18446744073709551616%Z.
Definition ONES64 : Z := 18446744073709551615.

Lemma two64_pow : two64 = 2 ^ 64. Proof. reflexivity. Qed.

Lemma u64_of_Z : forall z, bv_unsigned (Z_to_bv 64 z) = z mod two64.
Proof. intros z. rewrite Z_to_bv_unsigned. reflexivity. Qed.

Lemma zv_mod : forall a, Z_to_bv 64 (a mod two64) = Z_to_bv 64 a.
Proof. intros a. symmetry. rewrite two64_pow. apply Z_to_bv_64_mod. Qed.

Lemma zv_eq : forall a b, a mod two64 = b mod two64 -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof. intros a b H. rewrite <- (zv_mod a), <- (zv_mod b), H. reflexivity. Qed.

Lemma word_zv : forall x : word, x = Z_to_bv 64 (bv_unsigned x).
Proof. intros x. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Lemma mod64_land : forall a, a mod two64 = Z.land a ONES64.
Proof. intros a. unfold ONES64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma mod32_range : forall a, 0 <= a mod two32 < two32.
Proof. intros a. apply Z.mod_pos_bound. lia. Qed.

Lemma mod_small_64 : forall a, 0 <= a < two64 -> a mod two64 = a.
Proof. intros. apply Z.mod_small. lia. Qed.


Ltac bits_ext :=
  apply Z.bits_inj'; intros ?n ?Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lor_spec | rewrite Z.lxor_spec
               | rewrite Z.lnot_spec by lia | rewrite Z.bits_0 ];
  repeat match goal with |- context [Z.testbit ?x n] => let b := fresh "b" in set (b := Z.testbit x n) in *; clearbody b end;
  repeat match goal with b : bool |- _ => destruct b end; reflexivity.

Lemma land_mod64 : forall a b, Z.land (a mod two64) (b mod two64) = (Z.land a b) mod two64.
Proof. intros a b. rewrite !mod64_land. bits_ext. Qed.

Lemma lor_mod64 : forall a b, Z.lor (a mod two64) (b mod two64) = (Z.lor a b) mod two64.
Proof. intros a b. rewrite !mod64_land. bits_ext. Qed.

Lemma lxor_mod64 : forall a b, Z.lxor (a mod two64) (b mod two64) = (Z.lxor a b) mod two64.
Proof. intros a b. rewrite !mod64_land. bits_ext. Qed.

Lemma mod32_mod64 : forall a, (a mod two64) mod two32 = a mod two32.
Proof.
  intros a. change two64 with (two32 * two32).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma zv_add : forall a b, v_add (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a + b).
Proof. intros. unfold v_add. rewrite !u64_of_Z. apply zv_eq. rewrite <- Z.add_mod by lia. reflexivity. Qed.

Lemma zv_addi : forall a i, v_addi (Z_to_bv 64 a) i = Z_to_bv 64 (a + i).
Proof. intros. unfold v_addi. rewrite u64_of_Z. apply zv_eq. rewrite Z.add_mod_idemp_l by lia. reflexivity. Qed.

Lemma zv_addi_sub : forall a i k, (i + k = 0)%Z -> v_addi (Z_to_bv 64 a) i = Z_to_bv 64 (a - k).
Proof. intros a i k H. rewrite zv_addi. f_equal. lia. Qed.

Lemma zv_sub : forall a b, v_sub (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a - b).
Proof.
  intros. unfold v_sub. rewrite !u64_of_Z. apply zv_eq.
  rewrite <- Zminus_mod. reflexivity.
Qed.

Lemma zv_mul : forall a b, v_mul (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a * b).
Proof. intros. unfold v_mul. rewrite !u64_of_Z. apply zv_eq. rewrite <- Z.mul_mod by lia. reflexivity. Qed.

Lemma zv_and : forall a b, v_and (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (Z.land a b).
Proof. intros. unfold v_and. rewrite !u64_of_Z, land_mod64. apply zv_mod. Qed.

Lemma zv_or : forall a b, v_or (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (Z.lor a b).
Proof. intros. unfold v_or. rewrite !u64_of_Z, lor_mod64. apply zv_mod. Qed.

Lemma zv_xor : forall a b, v_xor (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (Z.lxor a b).
Proof. intros. unfold v_xor. rewrite !u64_of_Z, lxor_mod64. apply zv_mod. Qed.

Lemma bv_wrap64_is_mod : forall i, bv_wrap 64 i = i mod two64.
Proof. intros. reflexivity. Qed.

Lemma zv_andi : forall a i, v_andi (Z_to_bv 64 a) i = Z_to_bv 64 (Z.land a i).
Proof. intros. unfold v_andi. rewrite u64_of_Z, bv_wrap64_is_mod, land_mod64. apply zv_mod. Qed.

Lemma zv_ori : forall a i, v_ori (Z_to_bv 64 a) i = Z_to_bv 64 (Z.lor a i).
Proof. intros. unfold v_ori. rewrite u64_of_Z, bv_wrap64_is_mod, lor_mod64. apply zv_mod. Qed.

Lemma zv_xori : forall a i, v_xori (Z_to_bv 64 a) i = Z_to_bv 64 (Z.lxor a i).
Proof. intros. unfold v_xori. rewrite u64_of_Z, bv_wrap64_is_mod, lxor_mod64. apply zv_mod. Qed.

Lemma zv_slli : forall a s, 0 <= s -> v_slli (Z_to_bv 64 a) s = Z_to_bv 64 (a * 2 ^ s).
Proof.
  intros a s Hs. unfold v_slli. rewrite u64_of_Z, Z.shiftl_mul_pow2 by lia. apply zv_eq.
  rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.

Lemma zv_srli : forall a s, 0 <= a < two64 -> v_srli (Z_to_bv 64 a) s = Z_to_bv 64 (Z.shiftr a s).
Proof. intros a s Ha. unfold v_srli. rewrite u64_of_Z, mod_small_64 by lia. reflexivity. Qed.

Lemma zv_srli_mod : forall a s, v_srli (Z_to_bv 64 a) s = Z_to_bv 64 (Z.shiftr (a mod two64) s).
Proof. intros a s. unfold v_srli. rewrite u64_of_Z. reflexivity. Qed.

Lemma zv_zext32 : forall a, v_srli (Z_to_bv 64 (a * 2 ^ 32)) 32 = Z_to_bv 64 (a mod two32).
Proof.
  intros a. rewrite zv_srli_mod. f_equal. rewrite Z.shiftr_div_pow2 by lia.
  change two64 with (two32 * 2 ^ 32). rewrite Z.mul_mod_distr_r by lia. apply Z.div_mul. lia.
Qed.

Lemma zv_lui : forall i, v_lui i = Z_to_bv 64 (i mod two64).
Proof. intros. unfold v_lui. symmetry. apply zv_mod. Qed.

Definition sx32 (x : Z) : Z := if x <? 2147483648 then x else x + 18446744069414584320.

Lemma swrap32_sx32 : forall z, Z_to_bv 64 (bv_swrap 32 z) = Z_to_bv 64 (sx32 (z mod two32)).
Proof.
  intros z. apply zv_eq. unfold bv_swrap, bv_wrap, sx32.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with two32.
  pose proof (mod32_range z) as Hr.
  rewrite <- (Z.add_mod_idemp_l z) by lia.
  destruct (Z.ltb_spec (z mod two32) 2147483648).
  - rewrite (Z.mod_small (z mod two32 + 2147483648)) by lia. f_equal. lia.
  - replace (z mod two32 + 2147483648) with ((z mod two32 - 2147483648) + 1 * two32) by lia.
    rewrite Z.mod_add by lia. rewrite (Z.mod_small (z mod two32 - 2147483648)) by lia.
    replace (z mod two32 + 18446744069414584320) with ((z mod two32 - 2147483648 - 2147483648) + 1 * two64) by lia.
    rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma zv_addiw : forall a i, v_addiw (Z_to_bv 64 a) i = Z_to_bv 64 (sx32 ((a + i) mod two32)).
Proof.
  intros. unfold v_addiw. rewrite u64_of_Z, swrap32_sx32. do 2 f_equal.
  rewrite <- mod32_mod64, Z.add_mod_idemp_l, mod32_mod64 by lia. rewrite <- (mod32_mod64 (a + i)). reflexivity.
Qed.

Lemma zv_addiw_sub : forall a i k, i + k = 0 -> v_addiw (Z_to_bv 64 a) i = Z_to_bv 64 (sx32 ((a - k) mod two32)).
Proof. intros a i k H. rewrite zv_addiw. replace (a + i) with (a - k) by lia. reflexivity. Qed.

Lemma zv_sextw : forall a, v_addiw (Z_to_bv 64 a) 0 = Z_to_bv 64 (sx32 (a mod two32)).
Proof. intros. rewrite zv_addiw, Z.add_0_r. reflexivity. Qed.

Lemma zv_addw : forall a b, v_addw (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (sx32 ((a + b) mod two32)).
Proof.
  intros. unfold v_addw. rewrite !u64_of_Z, swrap32_sx32. do 2 f_equal.
  rewrite <- mod32_mod64, <- Z.add_mod, mod32_mod64 by lia. reflexivity.
Qed.

Lemma zv_subw : forall a b, v_subw (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (sx32 ((a - b) mod two32)).
Proof.
  intros. unfold v_subw. rewrite !u64_of_Z, swrap32_sx32. do 2 f_equal.
  rewrite <- mod32_mod64, <- Zminus_mod, mod32_mod64. reflexivity.
Qed.

Lemma zv_srliw : forall a s, 0 < s -> v_srliw (Z_to_bv 64 a) s = Z_to_bv 64 (Z.shiftr (a mod two32) s).
Proof.
  intros a s Hs. unfold v_srliw. rewrite u64_of_Z.
  change (bv_wrap 32 (a mod two64)) with ((a mod two64) mod two32). rewrite mod32_mod64.
  pose proof (mod32_range a) as Hr.
  assert (Hq : 0 <= Z.shiftr (a mod two32) s < 2147483648).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) ltac:(lia)).
    assert (2 ^ 1 <= 2 ^ s) by (apply Z.pow_le_mono_r; lia).
    split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 1) with 2 in *. nia. }
  f_equal. unfold bv_swrap. change (bv_half_modulus 32) with 2147483648.
  rewrite bv_wrap_small; [lia|]. change (bv_modulus 32) with two32. lia.
Qed.

Lemma mod2_mod64 : forall a, (a mod two64) mod 2 = a mod 2.
Proof.
  intros a. change two64 with (2 * 9223372036854775808).
  rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma mul63_mod64 : forall x, (x * 2 ^ 63) mod two64 = (x mod 2) * 2 ^ 63.
Proof.
  intros x. change two64 with (2 * 2 ^ 63). rewrite Z.mul_mod_distr_r by lia. reflexivity.
Qed.

Lemma zv_srai63_slli63 : forall a,
  v_srai (v_slli (Z_to_bv 64 a) 63) 63 = Z_to_bv 64 (if Z.odd a then ONES64 else 0).
Proof.
  intros a. unfold v_srai, v_slli. rewrite u64_of_Z, Z_to_bv_signed, Z.shiftl_mul_pow2 by lia.
  unfold bv_swrap, bv_wrap. change (bv_modulus 64) with two64. change (bv_half_modulus 64) with (2 ^ 63).
  rewrite <- Z.add_mod_idemp_l by lia. rewrite mul63_mod64, mod2_mod64, Zmod_odd.
  destruct (Z.odd a).
  - replace (1 * 2 ^ 63 + 2 ^ 63) with (0 + 1 * two64) by reflexivity.
    rewrite Z.mod_add by lia. apply zv_eq. reflexivity.
  - reflexivity.
Qed.

Lemma zv_mulhu : forall a b, 0 <= a < two64 -> 0 <= b < two64 ->
  v_mulhu (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a * b / two64).
Proof.
  intros a b Ha Hb. unfold v_mulhu. rewrite !u64_of_Z, !mod_small_64 by lia.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma zv_sltu : forall a b, 0 <= a < two64 -> 0 <= b < two64 ->
  v_sltu (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (if a <? b then 1 else 0).
Proof.
  intros a b Ha Hb. unfold v_sltu, c_ltu, bv_ltu. rewrite !u64_of_Z, !mod_small_64 by lia.
  destruct (a <? b); reflexivity.
Qed.

Lemma zc_eq_mod : forall a b, c_eq (Z_to_bv 64 a) (Z_to_bv 64 b) = (a mod two64 =? b mod two64).
Proof. intros. unfold c_eq, bv_eqb. rewrite !u64_of_Z. reflexivity. Qed.

Lemma zc_ltu_mod : forall a b, c_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a mod two64 <? b mod two64).
Proof. intros. unfold c_ltu, bv_ltu. rewrite !u64_of_Z. reflexivity. Qed.

Ltac rwR :=
  repeat match goal with
         | H : getr ?rg ?i = _ |- context [getr ?rg ?i] => rewrite !H
         end.

Ltac znf1 :=
  match goal with
  | |- context [regupd _ _ ?v] =>
      lazymatch v with
      | Z_to_bv 64 _ => fail
      | v_add (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_add a b)
      | v_addi (Z_to_bv 64 ?a) (Zneg ?p) => let k := constr:(Zpos p) in rewrite (zv_addi_sub a (Zneg p) k eq_refl)
      | v_addi (Z_to_bv 64 ?a) ?i => rewrite (zv_addi a i)
      | v_sub (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_sub a b)
      | v_mul (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_mul a b)
      | v_and (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_and a b)
      | v_or (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_or a b)
      | v_xor (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_xor a b)
      | v_andi (Z_to_bv 64 ?a) ?i => rewrite (zv_andi a i)
      | v_ori (Z_to_bv 64 ?a) ?i => rewrite (zv_ori a i)
      | v_xori (Z_to_bv 64 ?a) ?i => rewrite (zv_xori a i)
      | v_slli (Z_to_bv 64 ?a) ?s => rewrite (zv_slli a s) by lia
      | v_addiw (Z_to_bv 64 ?a) 0 => rewrite (zv_sextw a)
      | v_addiw (Z_to_bv 64 ?a) (Zneg ?p) => let k := constr:(Zpos p) in rewrite (zv_addiw_sub a (Zneg p) k eq_refl)
      | v_addiw (Z_to_bv 64 ?a) ?i => rewrite (zv_addiw a i)
      | v_addw (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_addw a b)
      | v_subw (Z_to_bv 64 ?a) (Z_to_bv 64 ?b) => rewrite (zv_subw a b)
      | v_srliw (Z_to_bv 64 ?a) ?s => rewrite (zv_srliw a s) by lia
      | v_srli (Z_to_bv 64 (?a * 2 ^ 32)) 32 => rewrite (zv_zext32 a)
      | v_srai (Z_to_bv 64 (?a * 2 ^ 63)) 63 => rewrite <- (zv_slli a 63) by lia; rewrite (zv_srai63_slli63 a)
      | v_lui ?i => rewrite (zv_lui i)
      | v_auipc ?p ?i => let e := constr:(v_auipc p i) in wlit_closed e; rewrite (word_zv (v_auipc p i))
      end
  end.

Ltac zfold :=
  match goal with
  | |- context [regupd _ _ (Z_to_bv 64 ?e)] =>
      first [ is_Z_lit e
            | tryif check_closed_term e then (let v := eval cbv in e in change (Z_to_bv 64 e) with (Z_to_bv 64 v)) else idtac ]
  | _ => idtac
  end
 with is_Z_lit e := WalkBasicsAndChecksumLemmas.WalkTac.is_Z_lit e.

Ltac znorm := gres; imm_norm; rwR;
  match goal with |- context [v_addi _ Z0] => rewrite ?v_addi_0 | _ => idtac end;
  match goal with |- context [getr _ 0] => rewrite ?getr_zero | _ => idtac end;
  repeat znf1; zfold.

Ltac stepz F D :=
  lazymatch type of D with
  | decode_any _ = Some (Jal _ _, _) => stepj F D; znorm
  | _ => stepi F D; znorm
  end.

Ltac condZ :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  rewrite ?mod_small_64 by lia;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.
End FuzzZ.

Module FuzzAdlerLib.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.SeqExec FuzzZ FuzzMem.
Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Lemma lo16_machine : forall a, 0 <= a -> Z.shiftr ((a * 2 ^ 48) mod two64) 48 = lo16 a.
Proof.
  intros a Ha. rewrite lo16_mod. rewrite Z.shiftr_div_pow2 by lia.
  change two64 with (2 ^ 16 * 2 ^ 48).
  rewrite Z.mul_mod_distr_r by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma hi16_machine : forall a, 0 <= a -> Z.shiftr (a mod two32) 16 = hi16 a.
Proof.
  intros a Ha. rewrite hi16_div_mod. rewrite Z.shiftr_div_pow2 by lia.
  change two32 with (65536 * 2 ^ 16). change (2 ^ 16) with 65536.
  rewrite Z.rem_mul_r by lia.
  rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
  rewrite (Z.div_small (a mod 65536)) by (apply Z.mod_pos_bound; lia). lia.
Qed.

Lemma land_negflag : forall (c : bool) K, Z.land (0 - (if c then 1 else 0)) K = (if c then K else 0).
Proof. intros [|] K; [apply Z.land_m1_l | apply Z.land_0_l]. Qed.

Lemma csub_machine : forall x K, 0 <= x -> K mod two64 = two64 - 65521 ->
  Z_to_bv 64 (x + (if 65520 <? x then K else 0)) = Z_to_bv 64 (csub x).
Proof.
  intros x K Hx HK. rewrite csub_sltu. apply zv_eq.
  destruct (65520 <? x).
  - rewrite <- Z.add_mod_idemp_r, HK by lia.
    replace (x + (two64 - 65521)) with ((x - 65521) + 1 * two64) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.

Lemma csub16_machine : forall s K, 0 <= s -> K mod two64 = two64 - 65521 * 2 ^ 16 ->
  Z_to_bv 64 (s * 2 ^ 16 + (if 65520 <? s then K else 0)) = Z_to_bv 64 (csub s * 2 ^ 16).
Proof.
  intros s K Hs HK. rewrite csub_sltu_shift16. apply zv_eq.
  destruct (65520 <? s).
  - rewrite <- Z.add_mod_idemp_r, HK by lia.
    replace (s * 2 ^ 16 + (two64 - 65521 * 2 ^ 16)) with ((s * 2 ^ 16 - 65521 * 2 ^ 16) + 1 * two64) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.

Lemma csub_nonneg : forall x, 0 <= x -> 0 <= csub x <= x.
Proof. intros x Hx. unfold csub, BASE. destruct (Z.leb_spec 65521 x); lia. Qed.


Definition amag_t (x : Z) : Z := x * AMAGIC / two64.
Definition amag_q (x : Z) : Z := Z.shiftr (Z.shiftr (x - amag_t x) 1 + amag_t x) 15.

Lemma amag_q_div : forall x, 0 <= x < two64 -> amag_q x = x / BASE.
Proof. intros x Hx. unfold amag_q, amag_t. change two64 with (2 ^ 64). apply adler_magic_div. lia. Qed.

Lemma amag_t_range : forall x, 0 <= x < two64 -> 0 <= amag_t x <= x.
Proof. intros x Hx. unfold amag_t. change two64 with (2 ^ 64). apply adler_magic_t_le. lia. Qed.

Lemma amag_u_range : forall x, 0 <= x < two64 -> 0 <= x - amag_t x < two64.
Proof. intros x Hx. pose proof (amag_t_range x Hx). lia. Qed.

Lemma amag_v_range : forall x, 0 <= x < two64 -> 0 <= Z.shiftr (x - amag_t x) 1 + amag_t x < two64.
Proof.
  intros x Hx. pose proof (amag_t_range x Hx). rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
  assert (0 <= (x - amag_t x) / 2) by (apply Z.div_pos; lia).
  assert ((x - amag_t x) / 2 <= x - amag_t x) by (apply Z.div_le_upper_bound; lia). lia.
Qed.

Lemma amag_q_range : forall x, 0 <= x < two64 -> 0 <= amag_q x <= x /\ 0 <= amag_q x * 65521 <= x.
Proof.
  intros x Hx. rewrite amag_q_div by exact Hx. unfold BASE.
  pose proof (Z.div_mod x 65521 ltac:(lia)). pose proof (Z.mod_pos_bound x 65521 ltac:(lia)).
  assert (0 <= x / 65521) by (apply Z.div_pos; lia). lia.
Qed.

Lemma amag_mod : forall x, 0 <= x < two64 -> x - amag_q x * 65521 = x mod BASE.
Proof. intros x Hx. rewrite amag_q_div by exact Hx. apply mod_BASE_sub. Qed.

Section MEM.
  Variable segs : list Segment.
  #[local] Notation "'BA' m" := (byte_at segs m) (at level 10, m at level 9).

  Lemma adler_fold_bytes_S : forall m ab a n,
    adler_fold ab (bytes_at segs m a (S n))
    = (fst (adler_fold ab (bytes_at segs m a n)) + BA m (a + Z.of_nat n),
       snd (adler_fold ab (bytes_at segs m a n)) + (fst (adler_fold ab (bytes_at segs m a n)) + BA m (a + Z.of_nat n))).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. rewrite bytes_at_snoc. apply adler_fold_snoc. Qed.

  Lemma adler_fold_bytes_add : forall m ab a n k,
    adler_fold ab (bytes_at segs m a (n + k))
    = adler_fold (adler_fold ab (bytes_at segs m a n)) (bytes_at segs m (a + Z.of_nat n) k).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. rewrite bytes_at_app. apply adler_fold_app. Qed.

  Lemma bytes_at_bytes : forall m a n, bytes (bytes_at segs m a n).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. apply bytes_at_range. Qed.

  Lemma Zlen_bytes_at : forall m a n, Zlen (bytes_at segs m a n) = Z.of_nat n.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. unfold Zlen. rewrite bytes_at_length. reflexivity. Qed.
End MEM.


Lemma sums_range64 : forall a b bs,
  0 <= a <= 65535 -> 0 <= b <= 65535 -> bytes bs -> Zlen bs <= NMAX ->
  0 <= fst (adler_fold (a, b) bs) < two64 /\ 0 <= snd (adler_fold (a, b) bs) < two64.
Proof.
  intros a b bs Ha Hb Hbs Hn.
  pose proof (adler_fold_bound_nmax bs a b ltac:(lia) ltac:(lia) Hbs Hn). lia.
Qed.

Lemma sums_range64' : forall ab bs,
  0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> bytes bs -> Zlen bs <= NMAX ->
  0 <= fst (adler_fold ab bs) < two64 /\ 0 <= snd (adler_fold ab bs) < two64.
Proof. intros [a b] bs; cbn [fst snd]. apply sums_range64. Qed.

Lemma short_a_range : forall a b bs,
  0 <= a <= 65535 -> bytes bs -> Zlen bs < 16 ->
  0 <= fst (adler_fold (a, b) bs) < 65536 + 16 * 255.
Proof.
  intros a b bs Ha Hbs Hn. pose proof (adler_fold_fst_bound bs a b ltac:(lia) Hbs). lia.
Qed.

Lemma adler_fold_4 : forall A B c0 c1 c2 c3,
  adler_fold (A, B) [c0; c1; c2; c3]
  = (A + c0 + c1 + c2 + c3,
     B + (A + c0) + (A + c0 + c1) + (A + c0 + c1 + c2) + (A + c0 + c1 + c2 + c3)).
Proof. intros. reflexivity. Qed.

Lemma adler_fold_pair_eta : forall ab l, adler_fold ab l = adler_fold (fst ab, snd ab) l.
Proof. intros [a b] l. reflexivity. Qed.

Lemma adler_fold_16_groups : forall ab b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
  adler_fold ab [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15]
  = adler_fold (adler_fold (adler_fold (adler_fold ab
      [b0; b1; b2; b3]) [b4; b5; b6; b7]) [b8; b9; b10; b11]) [b12; b13; b14; b15].
Proof.
  intros.
  change [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15]
    with ([b0; b1; b2; b3] ++ ([b4; b5; b6; b7] ++ ([b8; b9; b10; b11] ++ [b12; b13; b14; b15]))).
  rewrite !adler_fold_app. reflexivity.
Qed.

Section MEM16B.
  Variable segs : list Segment.
  Lemma bytes_at_16_list : forall m a,
    bytes_at segs m a 16
    = [byte_at segs m a; byte_at segs m (a + 1); byte_at segs m (a + 2); byte_at segs m (a + 3);
       byte_at segs m (a + 4); byte_at segs m (a + 5); byte_at segs m (a + 6); byte_at segs m (a + 7);
       byte_at segs m (a + 8); byte_at segs m (a + 9); byte_at segs m (a + 10); byte_at segs m (a + 11);
       byte_at segs m (a + 12); byte_at segs m (a + 13); byte_at segs m (a + 14); byte_at segs m (a + 15)].
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m a. cbn [bytes_at].
    replace (a + 1 + 1) with (a + 2) by lia. replace (a + 2 + 1) with (a + 3) by lia.
    replace (a + 3 + 1) with (a + 4) by lia. replace (a + 4 + 1) with (a + 5) by lia.
    replace (a + 5 + 1) with (a + 6) by lia. replace (a + 6 + 1) with (a + 7) by lia.
    replace (a + 7 + 1) with (a + 8) by lia. replace (a + 8 + 1) with (a + 9) by lia.
    replace (a + 9 + 1) with (a + 10) by lia. replace (a + 10 + 1) with (a + 11) by lia.
    replace (a + 11 + 1) with (a + 12) by lia. replace (a + 12 + 1) with (a + 13) by lia.
    replace (a + 13 + 1) with (a + 14) by lia. replace (a + 14 + 1) with (a + 15) by lia.
    reflexivity.
  Qed.
End MEM16B.


Section SLICE.
  Variable segs : list Segment.
  #[local] Notation "'BS' m" := (bytes_at segs m) (at level 10, m at level 9).

  Lemma adler_fold_bytes_0 : forall m ab a, adler_fold ab (bytes_at segs m a 0) = ab.
  Proof using segs. intros m [x y] a. reflexivity. Qed.

  Lemma bytes_at_skipn : forall m a n j, (j <= n)%nat ->
    skipn j (BS m a n) = BS m (a + Z.of_nat j) (n - j).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m a n j Hj. replace n with (j + (n - j))%nat at 1 by lia.
    rewrite bytes_at_app, skipn_app, bytes_at_length, Nat.sub_diag, skipn_all2 by (rewrite bytes_at_length; lia).
    reflexivity.
  Qed.

  Lemma bytes_at_firstn : forall m a n k, (k <= n)%nat -> firstn k (BS m a n) = BS m a k.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m a n k Hk. replace n with (k + (n - k))%nat by lia.
    rewrite bytes_at_app, firstn_app, bytes_at_length, Nat.sub_diag, firstn_O, app_nil_r.
    rewrite firstn_all2 by (rewrite bytes_at_length; lia). reflexivity.
  Qed.

  Lemma bytes_at_slice : forall m a n j k, (j + k <= n)%nat ->
    firstn k (skipn j (BS m a n)) = BS m (a + Z.of_nat j) k.
  Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros. rewrite bytes_at_skipn by lia. apply bytes_at_firstn. lia.
    Qed.

  Lemma adler_blocks_bytes_S : forall m i ab a n, 5552 * Z.of_nat (S i) <= Z.of_nat n ->
    adler_blocks (S i) ab (BS m a n)
    = (fst (adler_fold (adler_blocks i ab (BS m a n)) (BS m (a + 5552 * Z.of_nat i) (Z.to_nat NMAX))) mod BASE,
       snd (adler_fold (adler_blocks i ab (BS m a n)) (BS m (a + 5552 * Z.of_nat i) (Z.to_nat NMAX))) mod BASE).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m i ab a n Hn. rewrite adler_blocks_S. cbv zeta.
    rewrite bytes_at_slice by (unfold NMAX in *; lia).
    replace (a + Z.of_nat (i * Z.to_nat NMAX)) with (a + 5552 * Z.of_nat i) by (unfold NMAX; lia). reflexivity.
  Qed.

  Lemma adler_rest_bytes : forall m a n (nb : nat), 5552 * Z.of_nat nb <= Z.of_nat n ->
    skipn (Z.to_nat (NMAX * Z.of_nat nb)) (BS m a n) = BS m (a + 5552 * Z.of_nat nb) (n - nb * Z.to_nat NMAX).
  Proof using segs. ltac2:(PinC.pin_clear [@segs]).
    intros m a n nb H. replace (Z.to_nat (NMAX * Z.of_nat nb)) with (nb * Z.to_nat NMAX)%nat by (unfold NMAX; lia).
    rewrite bytes_at_skipn by (unfold NMAX in *; lia). f_equal. unfold NMAX; lia.
  Qed.
End SLICE.


Lemma adler_short_exit : forall adler bs, Zlen bs <> 1 -> Zlen bs < 16 ->
  let ab := adler_fold (lo16 adler, hi16 adler) bs in
  Z.lor ((snd ab mod BASE) * 2 ^ 16) (csub (fst ab)) = adler32_z_model adler bs.
Proof.
  intros adler bs H1 H16. cbv zeta. rewrite <- adler_short_path by assumption.
  rewrite csub_sltu, mod_BASE_sub. reflexivity.
Qed.

Lemma adler_long_exit_nil : forall adler bs, 16 <= Zlen bs ->
  let nblk := Zlen bs / NMAX in
  let ab1 := adler_blocks (Z.to_nat nblk) (lo16 adler, hi16 adler) bs in
  skipn (Z.to_nat (NMAX * nblk)) bs = [] ->
  Z.lor (snd ab1 * 2 ^ 16) (fst ab1) = adler32_z_model adler bs.
Proof.
  intros adler bs H16 nblk ab1 Hrest. rewrite (adler_long_path adler bs H16). cbv zeta.
  fold nblk. rewrite Hrest. reflexivity.
Qed.

Lemma adler_long_exit_cons : forall adler bs rest, 16 <= Zlen bs ->
  let nblk := Zlen bs / NMAX in
  let ab1 := adler_blocks (Z.to_nat nblk) (lo16 adler, hi16 adler) bs in
  skipn (Z.to_nat (NMAX * nblk)) bs = rest -> rest <> [] ->
  let ab2 := adler_fold ab1 rest in
  Z.lor ((snd ab2 mod BASE) * 2 ^ 16) (fst ab2 mod BASE) = adler32_z_model adler bs.
Proof.
  intros adler bs rest H16 nblk ab1 Hrest Hne ab2. rewrite (adler_long_path adler bs H16). cbv zeta.
  fold nblk. rewrite Hrest. destruct rest as [|x r]; [congruence|].
  subst ab2. rewrite !mod_BASE_sub. reflexivity.
Qed.
End FuzzAdlerLib.

Module FuzzLib.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec
  WalkBasicsAndTraceLemmas_SeqExec.CatExec. 
Import AsanTraceLemmas_Writes.CatSim. 
Import WalkBasicsAndTraceLemmas_SeqExec.SeqExec WalkBasicsAndTraceLemmas_StepTac.StepTac
  StoreOkAnd2More.Hoare
    WalkBasicsAndChecksumLemmas.WalkTac
  StoreOkAnd2More.StoreOk WalkBasics.Frame
  WalkBasics.RefMemcpyLib TraceLemmas_Files.AgentLib WalkBasicsAndChecksumLemmas.SumWalkTac.
Local Ltac Lia.nia ::= nia_of_propexec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
Definition lkeeps (l : list reg) (regs regs' : bvmap 5 word) : Prop :=
  forall r : reg, In r l -> getr regs' r = getr regs r.

Lemma lkeeps_incl : forall k l r1 r2, lkeeps l r1 r2 -> incl k l -> lkeeps k r1 r2.
Proof. intros k l r1 r2 H Hi x Hx. apply H, Hi, Hx. Qed.

Lemma lkeeps_refl : forall l regs, lkeeps l regs regs.
Proof. intros l regs r _. reflexivity. Qed.

Lemma lkeeps_trans : forall l r1 r2 r3, lkeeps l r1 r2 -> lkeeps l r2 r3 -> lkeeps l r1 r3.
Proof. intros l r1 r2 r3 A B r Hr. rewrite (B r Hr). apply A, Hr. Qed.

Lemma lkeeps_upd : forall l regs regs' (rd : reg) v,
  lkeeps l regs regs' -> ~ In rd l -> lkeeps l regs (regupd regs' rd v).
Proof.
  intros l regs regs' rd v K Hn r Hr.
  rewrite getr_other; [apply K, Hr|]. intros ->. exact (Hn Hr).
Qed.

Lemma keeps_cs_lkeeps : forall regs regs', keeps_cs regs regs' <-> lkeeps callee_saved regs regs'.
Proof. intros; split; intros K r Hr; apply K, Hr. Qed.

Ltac not_inl := first [ apply WalkBasics.RefMemcpyLib.not_in_regs_dec; reflexivity | cbv; intuition discriminate ].
Ltac solve_lkeeps :=
  repeat (apply lkeeps_upd; [| not_inl]); first [apply lkeeps_refl | assumption].

Lemma incl_regs_dec : forall (l' l : list reg),
  forallb (fun x => existsb (fun y => bv_eqb y x) l) l' = true -> incl l' l.
Proof.
  intros l' l H r Hr. apply in_regs_dec.
  exact (proj1 (forallb_forall _ _) H r Hr).
Qed.
Ltac incl_dec := apply incl_regs_dec; reflexivity.

Lemma rdn1_grows : forall segs m m' (a : word) b,
  mem_grows m m' -> rdn segs m a 1 = Some [b] -> exists b', rdn segs m' a 1 = Some [b'].
Proof.
  intros segs m m' a b Hg H. cbn [rdn] in *.
  destruct (m a) as [b0|] eqn:Hm.
  - assert (Hm' : m' a <> None) by (apply Hg; congruence).
    destruct (m' a) as [b1|]; [exists b1; reflexivity | congruence].
  - destruct (m' a) as [b1|]; [exists b1; reflexivity|].
    destruct (seg_rom segs a) as [b2|]; [exists b2; reflexivity | discriminate].
Qed.

Lemma rdn1_wbytes : forall segs m (a wa : word) bs b,
  rdn segs m a 1 = Some [b] -> exists b', rdn segs (wbytes m wa bs) a 1 = Some [b'].
Proof. intros segs m a wa bs b H. eapply rdn1_grows; [apply wbytes_grows | exact H]. Qed.

Lemma lenW8 : forall v : word, length (word_to_le_bytes 8 v) = 8%nat.
Proof. intros v. apply length_N_to_le_bytes. Qed.
End FuzzLib.
