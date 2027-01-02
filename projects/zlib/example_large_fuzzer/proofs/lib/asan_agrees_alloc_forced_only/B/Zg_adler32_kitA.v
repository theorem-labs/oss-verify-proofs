(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_adler32 Zg_adler32_loops Zg_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Z_adler32 Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_adler32_kitA () := "C47Corelib7Program6Basics4flipC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z6moduloI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z9mod_smallC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z4landK46Stdlib9micromega6VarMap1t01C56Stdlib6ZArith6BinInt1Z9land_onesC47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof03K47Corelib4Init9Datatypes4list02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z4of_NC45stdpp9bitvector;definitions8bv_swrapK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oppK46Stdlib9micromega7EnvRing5PExpr06c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zg_adler32_kitA=bv_swrap32_idC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC47Corelib7Classes?RelationClasses=eq_TransitiveC46Stdlib;setoid_ring>Algebra_syntax8equalityC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7mod_mulC56Stdlib6ZArith6BinInt1Z9mul_opp_lC47Corelib4Init5Logic6eq_indc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zg_adler32_kitA>bv_swrap32_eqmC46Stdlib;setoid_ring6Ncring;eq_notationC46Stdlib;setoid_ring6Ncring=ring_sub_compC46Stdlib;setoid_ring6Ncring=ring_opp_compC46Stdlib;setoid_ring>Ncring_initial4ZopsC46Stdlib;setoid_ring>Ncring_initial2Zr".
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
ltac2:(KReplay.run1 (kr_t_Zg_adler32_kitA ()) [] "h02Hah17__arithh24__ffh36__sat0h46__sat1h58__varmaph65__with74__x1h81Hh91xh:1zp;2p;1p;3p;4p;7p;8p;6p-1R0p10000R1p4p710p9P0P1p4p7210p9P0P1p4p73110p9g000Nj21Tg000jj10Tg001Oj17Tg001mj2<Tg002Jj22Tg002fj28Tg003Aj2DTg003aj36Tg004;j2>Tg004cj3=Tg005Gj1;Tg005gj1:Tg006Gj29Tg006ej1STg007Cj1RTg007nj25Tg008Qj2QTg0094j43Tg009_j1CTg00:=j3BTg00:`j7ATg00;Dj1@Tg00;fj8?Tg00<Jj2ETg00<lj2FTg00=Fj2GTg00>2j3HTg00>Qj4ITg00?Cj3JTg00?fj1KTg00@Dj2LTg00@bj1MTg00A@j3NTg00Acj6OTg00BAj7PTf1R1g00BeR0g00CDR2P2g00CdR3f0R4g00DDFPp=4g00DdR5g00EBR6/14g00E`R7#0R8#7R9%08#0#0#0#0R8#7R:'<R;,24'8R<P51D1;f2R=9654X:51>9:R>1269116:R?126;[[R@1169RAg00FERBA=9:1UW0RC116;\B^0ARAg00FaRB#;RD%:BRB1951%S5RE%R5RFP0P2P2P3PFP0P2P2P3P51556R0g00GMRG1Q57R7C3,4FP5P7g00H41559%C85B5C3,4FFAR8%@2P8G?1EF3R3P4P=g00H[R8g00I;R2'F1G4==682dAH561CIR2b2b5b6X751161121;'8\<^75P4f4f3O2b1b3b49J1;%K:,L1P>P@PCPAPDPB%M5PEP5P0PG155:C3,4FP3P2b2b5b6P?P4b1b3b49N1:EOW8W9o"). Qed.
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
ltac2:(KReplay.run1 (kr_t_Zg_adler32_kitA ()) [] "h02Hah14__x1h24__x2h34__x3h44__x4h54__x5h64__x6h74__x7h84__x8h94__x9h:1Hh;2H0h<2H1h=3H10h>3H11h?3H12h@3H13hA3H14hB3H15hC3H16hD3H17hE3H18hF3H19hG2H2hH2H3hI2H4hJ2H5hK2H6hL2H7hM2H8hN2H9hO7__arithhP4__ffhQ7__sat20hR7__sat21hS8__varmaphT5__withU1ahV1bhW1qhX2q0hY2q1hZ2q2h[1rh\2r0h]2r1h^2r2p;2p;1p;3p;4p;7p;6p;8g00I[j24Tg000jj15Tg001Oj1OTg001mj2`Tg003Aj21Tg00J8j2HTg00JYj1PTg00K2j27Tg00KOj2CTg00Klj20Tg00LIj2NTg002Jj22Tg002fj2:Tg00M0j2KTg000Nj2ETg00MWj2MTg00N=j2ITg004;j2jTg004cj3hTg00Ncj1gTg00OAj2fTg00Obj1<Tg00PAj2ZTg00Pjj2eTg00QSj3dTg00R<j2XTg00Rhj2WTg005Gj1cTg00STj3VTg005gj1bTg006Gj2GTg00@bj1aTg006ej1zTg007Cj1yTg007nj2UTg00;Dj1xTg00T4j1LTg00TYj3TTg00U<j3STg00U_j3FTg009_j1rTg00:=j3qTg0094j4JTg008Qj2\Tg00<Jj2pTg00<lj2oTg00=Fj2nTg003aj3QTg00>2j3kTg00>Qj4lTg00VBj1mTg00V`j2[Tg00WGj3iTg00X0j3_Tg00XYj4sTg00BAj7tTg00Y7j6uTg00;fj8vTg00:`j7wTf0R0#5#5p=Yg00DdR1g00EBR27Q0p=;f1R3=Q10p=31E20p=>%50#5#5#5p=D1Z10p==Ai130p=@f2R4A_1305_1p=9P1P4P3P0Csp=BP1P3g00Y[P0CJp=AP3g00BeR5g00CDR6P6g00CdR7P0g00DDFtp=6P3P5P6P6P7P0Eup=^1\10p=?f3R8P5P6P6P7P4P3P0Gvp=8P1P3g00H4P0CJp=RP4P5P6P6P7P3P0Fwp=]1430g00E`R5#5R9#OR:%59R;#5R<#YR=#OR>'`R?'1#;1H?:%;:R@#P17?:RA,C:11?:RB'0,3?[1N?:122:RC%>B12B:':[1K?:12:212:B1EB2':[1M?:%;A\@1I?:13B?\@PAP1PBP1f9RB/03/H?%;?RA#PR@f:RD/04RE17E?,C?11E?'0'3[1NE?122?REf;RF/08RG/1?RH#>12H?':[1KG?12?2RGf<RHf4RI'0RJ/1?RK,2?1EK2':[1MJ?f=RJf5RK'0RL/7?#;\A1IL?f>RLf6RM'0RN/1?/3N\A17N?P1f?RNf7RO'0/1?P1f8RP,0N/H?f@RQ/0BRR17R?,C?11R?'0'3\@1NR?fARR/0DR@/1?RS#>12S?':\E1K@?fBR@/0FRS/1?RT,2?1ET2':\G1MS?fC/0HRH/7?#;\A1IH?fD/0JRJ/1?/3J\A17J?P1fE/0L/1?P1fGRLfFRJ'4%5=#Y#D#D#D#D#D#D#ORH'H%;HRS#PfHRG/4LRT17TH,CH11TH'0'3[1NTH122HfIRT/4GRG/1HRU#>12UH':[1KGH12H2fJRG/4TRU/1HRV,2H1EV2':[1MUHfKRU/4GRG/7H#;\S1IGHfLRG/4URU/1H/3U\S17UHP1fM/4G/1HP11j:>%>>PE[\C%>:RCg00FERGAh:>3UW0%>?\G^0Cg00FaRC%g5,f1RGg00ZBR>#<RU#<RV#<RW#<RX#<RY#<RZ#<R[#<R\#=R]'@%=YRY,@G%=VRV%=URU,@G1Z1>R>39391e1H=d1>R^%<\#=R\%=[%=ZRZ%=WRW,@G=9YV3939g00ZaR['X'W1@GVRV?9U>99]Y1@G\1@GZ%=X?9WV59]59^/X['W%cC5VC3V%bC1G1O%a1RC7BI1G1B?BKC7B41G1P?BBC1G1M7B87B3%z1%y1RCPC1U1HR[1U12R^'A,6C,^C%x6R6%L5R]#5#?RV%?<R<5T1%L9#5#?9S1[%?;R[5F1'A,6CC8P6PCPC1U1:%r=R=5q1RW,R^,6CRXP6P1P^g00GMRZ%?]RGCJ,6C1RGW,6C5]CC8P6PCPC1AW^,6C,^CR\P6%?9R99F1<%L;#?9S1W=F1G'A,6CC8P6PCPCPXP6P1P^PZ1\15R5CJ,6C1R5W,6C5]CC8P6PCPCP\P6AF1V9%L]#?9S1W=F15'A,6CC8P6PC1A[^,6CP6AT159AT1G9'A,6CC8C8C8C8C8C81pC7P0P4g00H[RCg00I;R7'o1n04=QC7dAk123ClbPbSbTX11X21X31X41X51X61X71X81X91g00[MR2\S14KO1CHB/0I'3[%>I12I?':\EREP2\ARA10BI1C?D/0KRK'3[10BM/3K\A%;P14MO14PO'3[[\E[[[^11^21^31^41^51^61^71^81^91P0PIPFfPP@fQP8PDPTPRPBPNPQPJPLfOO?bObQbRb^bZbFbEbDbCbBb]bYbAb@b?b>b=b\bXbNbMbLbKbJb[bWbIbHbGb<b;%m=,`:RL/7:R:,04/1L/4:103:/1L/4:'3e1[=41[=3'3eW:XV1XU1o"). Qed.
Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_adler32_kitA ()) [] "h02Hah14__x1h24__x2h34__x3h44__x4h54__x5h61Hh72H0h82H1h92H2h:2H3h;2H4h<2H5h=2H6h>2H7h?2H8h@2HzhA7__arithhB4__ffhC7__sat10hD6__sat9hE8__varmaphF5__withG1qhH2q0hI1rhJ2r0hK1zp;1p;2p;3p;4p;7p;8p;6g000jj14Tg001Oj1<Tg00T4j1CTg001mj2GTg00[jj1bTg000Nj2>Tg002Jj23Tg002fj28Tg00J8j2WTg00JYj1STg00K2j2?Tg00KOj2FTg003Aj2;Tg00Klj21Tg00LIj2`Tg00M0j2^Tg00MWj2\Tg00N=j2]Tg004;j2iTg004cj3fTg00Ncj1aTg00OAj2XTg00Obj17Tg00WGj3JTg00PAj2VTg00Pjj2ITg00QSj3ETg00R<j2TTg00Rhj2HTg005Gj1dTg00STj3RTg005gj1cTg006Gj2UTg00@bj1zTg00XYj4QTg006ej1yTg007Cj1xTg007nj2PTg009_j1wTg00:=j3uTg00;Dj1qTg008Qj2BTg00U_j3KTg00U<j3ZTg00\Gj2pTg00TYj3oTg00<Jj2nTg00<lj2lTg00=Fj2kTg003aj3LTg00>2j3jTg00>Qj4mTg00I[j2[Tg00VBj1hTg00V`j2gTg00X0j3rTg0094j4OTg00BAj7sTg00:`j7tTg00;fj8eTg00Y7j6vTf0R0#4#4p=Yg00DdR1g00EBR27L0p=Df1R3=L10p=51>20p=:1V10p=9Ar130p=2%40#4#4#4p==P1P3g00H4P0COp=AP3g00BeR4g00CDR5P5g00CdR6P0g00DDFsp=0P1P3g00GMP0COp=Nf2R7P4P5P5P6P3P0Ftp=Mf3R8P4P5P5P6P7P3P0Gep=6P1P3g00Y[P0COp=@P3P4P5P5P6P0Evp=_g00E`R4#4R9#<R:%C4R;#C#C#C#<'GR<#b/>0130<'8%49R<#4#YR=#<R>,G:R?/W:%D:R@#S1??:RA,F:1;?:RB'1,5?[1`?:132:RC%:B13B:'8[1^?:13:213:B1>B2'8[1\?:%DA\@1]?:15B?\@PAP1PBP1f8RB/13/W?%D?RA#Sf9RD/17RE1?E?,F?1;E?'1'5[1`E?132?REf:RF/18RG/;?RH#:13H?'8[1^G?13?2f;RGf4RH'1RI/;?RJ,3?1>J2'8[1\I?f<f5RI'1RJ/??#D\A1]J?f=f6RJ'1RK/;?/5K\A1?K?P1f>f7RK'1/;?P11i:>%:>PE[\C%::RLg00FERMAf:>3UW0%:?\M^0Lg00FaRL%a4,X1RMg00ZBR>#7RN#7RO#7#7RP#7RQ#7RR#9RS5J11V1>R>'2%9Q%9PRP'2%Y=#=#=#=#=#=#=RQ#4RT#<,I1%9N5E1%7RRR#7RN#7#9RU%9N/2P'2,2>'2g00ZaRN'T'H'H12S>%4T#<,I1=E1>1I1:R>=E1U%a9,X1%9R5J1AJ1MP%9O9E1>'2,2S'2'2'2/TN'H%dL5RL3R%cLP1P11U1HP7%z1RLCQP3P11U1IP8PLCQCQ%y1%x1RLPL1P12RN1P1:RS%w=R=5u1R>'A,0L%q5R51B14R4,NN,0L1A4>,0L5MLC6P5PLPL1@>N,0L,_LP51B1;R;1B19RO5K1%C9,B19Z1>=K14'@,0LC6P5PLPL1ANS,0LP51B1<R<,NN,0L1A<S,0L5MLC6P5PLPL1@SN,0L,_LP5AZ1SO=K1<,@>,0LC6P5PL%<QRQ,P1R>,p1/N;,0L1A;>,0L5MLP5Ao14O/@;,0LC6C6C6C6C61nL6P0P7g00H[RLg00I;R6'l1k07=LL6dAj123CmbBbEbFX11X21X31X41X51%:3133?'8\Eg00[MRE\A11H81F?J/17'5[%:J13J:'8\CPE\@1F:I/1K,5?[%bQ/>J13JQ'81[IJ/5K[[[[[^11^21^31^41^51P0PHPFfBPGP8PBPDf?f@fAO:bAbDbCbJbHb?b>b=b<b;bIbGb:b9b8b7b6%h=,G:RD/?:R:,13/;D/[:/53e1g=3/53eW@XK1o"). Qed.
Lemma swrap32_cnt : forall c, - 2^31 <= c < 2^31 - 1 -> bv_swrap 32 (c mod 18446744073709551616 + 1) = c + 1.
Proof.
ltac2:(KReplay.run1 (kr_t_Zg_adler32_kitA ()) [] "h04__x1h17__arithh24__ffh36__sat0h46__sat1h58__varmaph65__with74__x2h81zh91Hh:2Hah;6__sat2h<2Hch=6__sat3h>1ah?1bh@1chA5lemmahB1mhC1np;1p;2p;3p;4p;8p;:p;9p;6p;7p;@p;=g000jj10Tg001Oj19Tg00T4j1@Tg001mj2JTg00[jR0j16Tg000Nj2FTg00I[j21Tg002Jj2?Tg002fj2MTg009_j1KTg00KlR1j25Tg00V`j2ITg004;j2{Tg004cj3vTg005Gj1pTg005gj1hTg006Gj2NTg006ej1cTg007Cj1bTg007nj2<Tg00:=j3_Tg00\Gj2QTg008Qj2RTg0094j4;Tg00TYj3=Tg00;Dj1[Tg00U_j3GTg00;fj8ZTg00<Jj2YTg00<lj2XTg00=Fj2WTg003aj3Aj1uTg00>2j3VTg00>Qj4UTg00\jj2TTg003AR2j23Tg00^Yj2STg00@bj1zTg00XYj4yTg00K2j2>Tg00KOR3j22Tg00_Jj1tTg00`:j2nTg00`gj4PTg00aNj1gTg00b=j4OTg00c4j3fTg00cjj2ETg00dVl:iTg00eCl9jTg00f=j2kTg00fdj2lTg00U<j3DTg00Y7j6mTg00gUj3aTg00h6j2`Tg00hYj6CTg00i5j3qTg00Acj6rTg00BAj7sTg00:`j7^Tg00jel9wTg00kMl@xTg00l7l=]Tf0R4#0#0#0#0p=\g00DdR5f1R6;A4p=:g00EBR7/F4p=4P6g00BeR8g00CDR9P9g00CdR:P4g00DDFsp=7f2R;P8P9P9P:P6P4F^p=L%04#0p=|%04#0#0#0#0#0#0#0p=8P5P6g00Y[P4C;p=HAA547p=BP5P7P;P1P3P6P0P4g00laR<M9wp=oP5P7P4P1P3P6P0P;P<g00mJR=f3R>f4R?f5R@f6f7RAf8M@xp=eP5P7P@P1P3P?P0P>P<P=P;P6P4M=]p=dg00E`R=#0R<#9R0%@=#@#@#@R3#9R1'JRB#6RC/F4%9=RD,1B,?4'MREP5%\<RF#KRG156DRH'I15;DRI,:4X851{01RJ1?70%411?7B[[RK%40RLg00FERMAv016UW:R1%4B\M^:LRLg00FaRM#pRN%hMRM1N56%c5RO%b5RPP8P9P9P:P51<50%K35_5R3,Q5RQg00GMRR1R5=R=C;,7PP5P=g00H4RS1<5DRT9=53C;,7P5LP%[9P5PQPRAG5=TRRC;,7PP5PRPSP3C;,7P5LPGZ1YP:R3P4P;g00H[RSg00I;RQ'X1W4;=ASQdAV576CURQb2b5b6X051FCH1?HB'M\E^05P4P?P>O2b1b3b4,TH%0F#|#8#8#8RE#8#8#8#8#9RB,36RC/5DRS,IG1S6B%46%4BRG13>BRU#4[[PJPKP1PLPNPMP51N5;P6%z5RVCyRWPO1R5<R<9=5=,Q5AG5<T==5R'H,7PP3PQb2b5b6X05X751146#6154D,1H':^05^75P413@BP@O2b1b3b4b;116C#611SH':P513;BRC,1;#6%9F,J0R0,34#BX85RF1>;BRR,2B/5CRT,:;P5%u5RX%t511>URY#6RZ/301>>BR[,2B/5UR\/1UR]#6R^/30P5^?5R_^>5R`P5P_%64Ra,56XC5XB5Rb=oDX,n5P5P5PXPXCPRcCPRdP5P_PcP5P5PX%g5COCO9f`dP2PZP^PDPbPXPYP]PDPbPXP>P\P4PUPU1E5UM9eEdP0P01E50M:iP7P71E57M9jWA1k;B1S;B%4;13?B#4\G[1l>B%4>1>@B#4\G[PJPKP1PLPNPMPWPO%9ERE,<5RW9D5==D5W1<5B=D5==G5<==5<'H,7PP3PQb2b5b6X05X75124E/2E12B4/56/16':^05^75P413AB1>ABO2b1b3b4b;b=12RE/2E11TC':P512[ER[/2ERT13a0#BX85P5%6[Ra/2EPFPJPKP1PLPNPMPVPOPPP8P9P9P:1<57,HW,7PEmP3PQb2b5b6%BEg00[M[P4b1b3b49aaE%6T1`[EECP]P4ECb9O215CD/1IP4ECb99qSHErW<X@5o"). Qed.

