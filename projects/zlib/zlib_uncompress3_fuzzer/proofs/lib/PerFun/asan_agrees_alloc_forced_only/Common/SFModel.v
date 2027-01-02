(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lor_disjoint_add, land_even_mask, land_1 and land_W64 moved to
   lib/asan_agrees_alloc_forced_only/Common/SoftFloat.v; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: its 6 redefinitions of zs_wrap, zs_wrap_in, zs_idioms and
   zs_idioms_in made Local; 3 Local redefinitions of tactics from Stdlib's Zify and PreOmega, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFModel.v, SHA-256
   822f46bbd99ac0047913ad556c2211c72344de11d790bf6b070539b58e248861; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFModel.v, SHA-256
   14775a9f631b505200ddd66d2634c0504caf9535fc1229e166ef55f103ffb38c; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Export WalkAndLiaTier0U.Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
Export FmtFpAnd2More.SoftFloat.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zs_idioms ::= zs_idioms_land.
Local Ltac zs_idioms_in H ::= zs_idioms_land_in H.


Import SFModel_generalAndF_memset_general.SFModel_general.SFModel.
Tactic Notation "model_hyp" ident(HR) constr(t) :=
  assert (HR : t = t) by reflexivity;
  let h := get_head t in unfold h in HR at 2;
  norm_model HR.

Notation W64 := 18446744073709551615%Z.

Tactic Notation "model_end" constr(X) constr(t) :=
  replace (Z_to_bv 64 X) with (Z_to_bv 64 t) by (f_equal; model_eval; reflexivity).


Lemma round_even_idiom : forall x, (0 <= x)%Z ->
  Z_to_bv 64 (Z.land (x + 1) 18446744073709551614) = Z_to_bv 64 (x + Z.land x 1).
Proof.
  intros x Hx. apply Z_to_bv_eqm. rewrite land_even_mask, land_W64, !land_1.
  Z.div_mod_to_equations. lia.
Qed.


Ltac ms_eq := SFModel_generalAndF_memset_general.SFModel_general.SFModel.ms_eq_with round_even_idiom.
Ltac sf_finish := SFModel_generalAndF_memset_general.SFModel_general.SFModel.sf_finish_with round_even_idiom.


Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
