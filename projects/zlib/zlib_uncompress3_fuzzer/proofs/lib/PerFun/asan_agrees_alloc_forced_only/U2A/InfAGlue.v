(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue.v, SHA-256
   147b3ff2043497299070f64551710fe95a941de92322d35621bca84490b15c3b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7f.v, SHA-256
   5300536eb22427b6a69213090c883a7452d089ce77801862e1c5d685e939c51b; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfPure_w7fAndInfAGlue.v, SHA-256
   f47c6a464a7be4a0a2c00a7e1f9793c1984a95e58fbabc7db5c24a92cc669c11; one module of it, as a file of its own; loads and
   names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfAGlue.v, SHA-256
   481d7a9e74bffac2470e9ad10c3f765cc796d7654397f90d01a971a6531e11a3; with the module paths of this target. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma land_m8_64 : forall b, 0 <= b < 18446744073709551616 -> Z.land b 18446744073709551608 = b - b mod 8.
Proof.
  intros b Hb. change 18446744073709551608 with (Z.land (Z.ones 64) (-8)).
  rewrite Z.land_assoc, Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. rewrite Z.mod_small by lia.
  change (-8) with (Z.lnot 7). rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Import AsanMemset_code_generalAndC8_2_general2.AsanMemset_code_general.InfAGlue.
Lemma srl_land7 : forall h b, 0 <= h < 18446744073709551616 -> 0 <= b ->
  Z.shiftr (h mod 18446744073709551616) (Z.land b 7 mod 64) = Z.shiftr h (b mod 8).
Proof.
  intros h b Hh Hb. rewrite land7 by lia. rewrite (Z.mod_small h) by lia.
  f_equal. Z.div_mod_to_equations. lia.
Qed.
Lemma srl_land7' : forall h b, 0 <= b -> Z.shiftr h (Z.land b 7 mod 64) = Z.shiftr h (b mod 8).
Proof. intros h b Hb. rewrite land7 by lia. f_equal. Z.div_mod_to_equations. lia. Qed.
Lemma pull_hold : forall h c b, 0 <= b < 64 -> Z.shiftl c (b mod 64) + h = h + c * 2 ^ b.
Proof. intros h c b Hb. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.
Lemma pow2_le_40 : forall b, 0 <= b <= 40 -> 2 ^ b <= 1099511627776.
Proof. intros. change 1099511627776 with (2 ^ 40). apply Z.pow_le_mono_r; lia. Qed.
