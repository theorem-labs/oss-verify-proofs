(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_X_atx () := "C46Stdlib5Lists4List2InK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx7atx_tabc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx9atx_latchC45stdpp9bitvector;definitions7Z_to_bvK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell04K47Corelib4Init9Datatypes4list01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx8atx_slotI47Corelib4Init5Logic2eq00I47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes4prod00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kit8agree_onC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5D_kitArw_cells_agree_nwK47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic2or00K47Corelib4Init5Logic2or01C47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init5Logic2or02K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8X_atexit<atexit_cellsK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01K47Corelib4Init9Datatypes4prod01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkrelI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6D_defs8TR_LATCHc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx7BUILTINK47Corelib7Numbers7BinNums1Z01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6E_CALLc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx3ATXi99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx9atx_phase00k99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx9atx_phase02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6ATX_F1c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6ATX_A1I47Corelib7Numbers7BinNums1Z00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes3nat00K47Corelib7Numbers7BinNums8positive03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx7E_GUARDc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6ATX_FPI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic5False00C46Stdlib9micromega8ZifyInst7Inj_Z_Zc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx6atx_phc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A5X_atx=atx_tab_agree".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ATX : Z := 0x6189a8.
Definition BUILTIN : Z := 0x6189c0.
Definition ATX_F1 : Z := 0x6189d0.
Definition ATX_A0 : Z := 0x618ac8.
Definition ATX_A1 : Z := 0x618ad0.
Definition E_CALL : Z := 0xac0f8.
Definition E_GUARD : Z := 0x84c88.
Definition HND : Z := 0x742c0.

Inductive atx_phase := AXP1 | AXP2.
Definition atx_latch (k : atx_phase) : Z := match k with AXP1 => 0 | AXP2 => 1 end.
Definition atx_slot (k : atx_phase) : Z := match k with AXP1 => 1 | AXP2 => 2 end.

Definition atx_tab (k : atx_phase) (m : mem) (fin : byte) (p1 p2 : list byte) : Prop :=
  rw_cells asegs m TR_LATCH [C1 (Z_to_bv 8 (atx_latch k))]
  /\ rw_cells asegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL)
  /\ (exists f1 a1 : word, rw_cells asegs m ATX_F1 [C8 f1] /\ rw_cells asegs m ATX_A1 [C8 a1]
        /\ (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ a1 = Z_to_bv 64 E_GUARD))
  /\ fin = Z_to_bv 8 0.

Definition atx_ph (m : mem) (fin : byte) (p1 p2 : list byte) : Prop := exists k, atx_tab k m fin p1 p2.

Definition ATX_FP : list (Z * Z) := [(0x5f7f90, 0x5f7f91); (0x6189a8, 0x6189d0); (0x6189d0, 0x6189d8); (0x618ad0, 0x618ad8)].

Lemma atx_tab_agree : forall k m m' fin p1 p2, atx_tab k m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_tab k m' fin p1 p2.
Proof.
  intros k m m' fin p1 p2 (HL & HT & (f1 & a1 & HF & HA & HK) & HFIN) AG.
  assert (R : forall lo hi cs A, In (lo, hi) ATX_FP -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells asegs m A cs -> rw_cells asegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw asegs m m' _ _ H). intros a Ha. apply (AG lo hi a Hin). lia. }
  unfold ATX_FP in R. unfold atx_tab. unfold TR_LATCH, ATX, ATX_F1, ATX_A1 in *.
  split; [apply (R 0x5f7f90 0x5f7f91); [cbn; tauto| lia| cbn; lia| exact HL]|].
  split; [apply (R 0x6189a8 0x6189d0); [cbn; tauto| lia| cbn [cells_size csize atexit_cells Nat.add]; lia| exact HT]|].
  split; [| exact HFIN].
  exists f1, a1. split; [apply (R 0x6189d0 0x6189d8); [cbn; tauto| lia| cbn; lia| exact HF]|].
  split; [apply (R 0x618ad0 0x618ad8); [cbn; tauto| lia| cbn; lia| exact HA]| exact HK].
Qed.

Lemma atx_ph_agree : forall m m' fin p1 p2, atx_ph m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_ph m' fin p1 p2.
Proof. intros m m' fin p1 p2 (k & H) AG. exists k. exact (atx_tab_agree k m m' fin p1 p2 H AG). Qed.

