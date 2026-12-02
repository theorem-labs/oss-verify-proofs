
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_adler32 Zg_adler32_loops Zg_adler32.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Z_adler32 Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_adler32_kitA () := "C47Corelib7Program6Basics4flipC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions8bv_swrapK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oppK46Stdlib9micromega7EnvRing5PExpr06c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B?Zg_adler32_kitA=bv_swrap32_idC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC47Corelib7Classes?RelationClasses=eq_TransitiveC46Stdlib;setoid_ring>Algebra_syntax8equalityC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7mod_mulC56Stdlib6ZArith6BinInt1Z9mul_opp_lC47Corelib4Init5Logic6eq_indc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B?Zg_adler32_kitA>bv_swrap32_eqmC46Stdlib;setoid_ring6Ncring;eq_notationC46Stdlib;setoid_ring6Ncring=ring_sub_compC46Stdlib;setoid_ring6Ncring=ring_opp_compC46Stdlib;setoid_ring>Ncring_initial4ZopsC46Stdlib;setoid_ring>Ncring_initial2Zr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof.
   intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].
Ltac br_cases K := if_cases K; br_norm K.

Ltac zs := zstep; try (fix_lit_store; mem_after_store_opt).
Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac zs_to p := repeat (tryif at_pc p then fail else zs).

Ltac with_regs tac :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
  lazymatch R with
  | TNode
      (TNode (TNode (TNode (TNode (TNode TEmpty (Some ?x31) TEmpty) (Some ?x15) TEmpty) (Some ?x7) (TNode TEmpty (Some ?x23) TEmpty)) (Some ?x3)
                (TNode (TNode TEmpty (Some ?x19) TEmpty) (Some ?x11) (TNode TEmpty (Some ?x27) TEmpty)))
         (Some ?x1) (TNode (TNode (TNode TEmpty (Some ?x17) TEmpty) (Some ?x9) (TNode TEmpty (Some ?x25) TEmpty)) (Some ?x5)
                       (TNode (TNode TEmpty (Some ?x21) TEmpty) (Some ?x13) (TNode TEmpty (Some ?x29) TEmpty))))
      None
      (TNode (TNode (TNode (TNode TEmpty (Some ?x16) TEmpty) (Some ?x8) (TNode TEmpty (Some ?x24) TEmpty)) (Some ?x4)
                    (TNode (TNode TEmpty (Some ?x20) TEmpty) (Some ?x12) (TNode TEmpty (Some ?x28) TEmpty))) (Some ?x2)
         (TNode (TNode (TNode TEmpty (Some ?x18) TEmpty) (Some ?x10) (TNode TEmpty (Some ?x26) TEmpty)) (Some ?x6)
                (TNode (TNode TEmpty (Some ?x22) TEmpty) (Some ?x14) (TNode TEmpty (Some ?x30) TEmpty))))
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
  | mkR ?x1 ?x2 ?x3 ?x4 ?x5 ?x6 ?x7 ?x8 ?x9 ?x10 ?x11 ?x12 ?x13 ?x14 ?x15 ?x16 ?x17 ?x18 ?x19 ?x20 ?x21 ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 ?x28 ?x29 ?x30 ?x31
    => tac x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
  end end.

Ltac mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 :=
  lazymatch n with
  | 1 => constr:(fun y : word => mkR y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 2 => constr:(fun y : word => mkR x1 y x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 3 => constr:(fun y : word => mkR x1 x2 y x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 4 => constr:(fun y : word => mkR x1 x2 x3 y x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 5 => constr:(fun y : word => mkR x1 x2 x3 x4 y x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 6 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 y x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 7 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 y x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 8 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 y x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 9 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 y x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 10 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 11 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 12 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 13 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 14 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 15 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 16 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 17 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 18 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 y x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 19 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 y x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 20 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 y x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 21 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 y x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 22 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y x23 x24 x25 x26 x27 x28 x29 x30 x31)
  | 23 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 y x24 x25 x26 x27 x28 x29 x30 x31)
  | 24 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y x25 x26 x27 x28 x29 x30 x31)
  | 25 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 y x26 x27 x28 x29 x30 x31)
  | 26 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 y x27 x28 x29 x30 x31)
  | 27 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 y x28 x29 x30 x31)
  | 28 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y x29 x30 x31)
  | 29 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y x30 x31)
  | 30 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y x31)
  | 31 => constr:(fun y : word => mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y)
  end.

Ltac join n PC :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let f := mkR_lam n x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 in
      let R := fresh "REST" in
      enough (R : forall y : word, evt sg Q (MS (f y) F (Z_to_bv 64 PC) fc rv mm ro)); [ | intros ?; cbv beta ] end).

Ltac use_rest := lazymatch goal with R : forall y : word, evt _ _ _ |- _ => apply R end.
Ltac sh_cases OK :=
  let G0 := fresh "G" in let G1 := fresh "G" in let G2 := fresh "G" in
  destruct OK as [G0 | [G1 G2]]; [ ifF; use_rest | ifT; zs; zs; rewrite land7 by lia; ifT_s; use_rest ].

Ltac az_sh ACC a g RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC g ltac:(lia)) as (b & SB & OK);
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr (a + g) 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS;
  clear SB; unfold SHB in RS.

Ltac az_sh0 ACC a RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC 0 ltac:(lia)) as (b & SB & OK); rewrite Z.add_0_r in SB, OK;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (SHB + a / 8)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; lia)) as RS;
  clear SB; unfold SHB in RS.

Ltac az_sh1 ACC a RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in
  destruct (ACC 0 ltac:(lia)) as (b & SB & OK); rewrite Z.add_0_r in SB, OK;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK as [?H|?H]; lia);
  pose proof (u8ro_read bsegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr a 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia)) as RS;
  clear SB; unfold SHB in RS.

Ltac az_rd BY p i RD :=
  let j := eval vm_compute in (i : Z) in
  pose proof (u8ro_read bsegs _ p _ j _ (wa (p + j)) BY eq_refl ltac:(lia) eq_refl) as RD;
  try (replace (p + 0) with p in RD by lia).

Ltac az_grp BY ACC a g n PC :=
  let RD := fresh "RD" in let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
  az_rd BY a (g - 1) RD; az_sh ACC a g RS OK BB;
  zs; zs; zs; zs; clear RS; rewrite (sxb_small _) by lia; zs; clear RD; join n PC; [zs; sh_cases OK; clear OK BB|clear OK BB].

Ltac zreg_eq :=
  lazymatch goal with
  | |- ?x = ?y =>
      first [ constr_eq x y; reflexivity
            | is_evar x; reflexivity
            | is_evar y; reflexivity
            | lazymatch goal with
              | |- MS _ _ _ _ _ _ _ = MS _ _ _ _ _ _ _ => apply P.Zg_adler32_loops.MS_eq2; zreg_eq
              | |- TNode _ _ _ = TNode _ _ _ => apply P.Zg_adler32_loops.TNode_eq3; zreg_eq
              | |- Some _ = Some _ => apply P.Zg_adler32_loops.Some_eq1; zreg_eq
              | |- Z_to_bv _ _ = Z_to_bv _ ?v =>
                   tryif is_evar v then reflexivity else
                   apply P.Zg_adler32_loops.wz_eq1; cbv delta [SHB];
                   first [ lia
                         | lazymatch goal with |- ?u = ?v => is_Zlit u; first [is_Zlit v | unfold v] end; reflexivity
                         | cbn [fst snd adl_raw map bZ app length]; rewrite ?Nat2Z.inj_succ; lia ]
              | |- mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ => unfold mkR; zreg_eq
              | |- _ = mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold mkR; zreg_eq
              end ]
  end.

Ltac set_acc A B :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    replace x17 with (wz A) by (cbn [bZ map adl_raw fst snd]; f_equal; lia);
    replace x15 with (wz B) by (cbn [bZ map adl_raw fst snd]; f_equal; lia)).

Lemma bv_swrap32_eqm : forall a b, (a - b) mod 2^32 = 0 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  
  intros a b H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 32) with 4294967296 in H. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in Hz. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma swrap32_cnt : forall c, - 2^31 <= c < 2^31 - 1 -> bv_swrap 32 (c mod 18446744073709551616 + 1) = c + 1.
Proof.
  
  intros c Hc. rewrite (bv_swrap32_eqm _ (c + 1)); [apply bv_swrap32_id; lia|].
  replace (c mod 18446744073709551616 + 1 - (c + 1)) with (- (c - c mod 18446744073709551616)) by lia.
  rewrite (Z_div_mod_eq_full c 18446744073709551616) at 1.
  replace (18446744073709551616 * (c / 18446744073709551616) + c mod 18446744073709551616 - c mod 18446744073709551616)
    with ((c / 18446744073709551616) * 4294967296 * 4294967296) by lia.
  rewrite <- Z.mul_opp_l. change (2 ^ 32) with 4294967296. apply Z.mod_mul.
  lia.
Qed.

