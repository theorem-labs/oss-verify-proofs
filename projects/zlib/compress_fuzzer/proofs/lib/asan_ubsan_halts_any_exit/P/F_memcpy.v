(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_memcpy.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_memcpy () := "I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image5psegsC45stdpp9bitvector;definitions;bv_unsignedK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflI47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3ArrAu8arr_of_rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun8copied_0C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes6lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3maxK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFunBrw_cells_CB_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun6copiedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC45stdpp9bitvector;definitions9bv_signedK47Corelib7Numbers7BinNums8positive01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z4landC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop0:C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8F_memcpy;memcpy_postC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:zr_mod_anyC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C47Corelib4Init9Datatypes4negbC47Corelib4Init5Logic5proj1C46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8F_memcpy6Proofs6mc_71cK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideK46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z7sub_0_rC46Stdlib4Bool4Bool>negb_false_iffC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8F_memcpy6Proofs6mc_7ecC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun6land_3C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8F_memcpy6Proofs6mc_714C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P8F_memcpy6Proofs6mc_6e4C35stdpp7tactics<f_equal_helpK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00K46Stdlib9micromega7EnvRing5PExpr03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Definition memcpy_entry := 0x27998%Z.

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at psegs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (src : list byte).
  Notation S := (bv_unsigned a1).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Notation W := [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis AB : (0 <= S /\ S + n <= 2^64 /\ 0 <= D /\ D + n <= 2^64 /\ 0 <= n < 2^64)%Z.
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.

  Notation POST := (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m).

  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 a0 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at psegs m1 S src /\ u8arr psegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv psegs m1 /\ munch W m m1 /\ wmono psegs m m1.

  Ltac open_inv H := destruct H as (SRC & DST & CP & MI & MU & WM).
  Ltac inv_tac :=
    lazymatch goal with
    | |- INV _ _ _ => split; [eassumption | split; [eassumption | split; [ | repeat split; eassumption ]]];
        lazymatch goal with CP : copied _ _ (Z.to_nat ?P) |- copied _ _ (Z.to_nat ?P') =>
          first [ exact CP | replace (Z.to_nat P') with (Z.to_nat P) by lia; exact CP ] end
    end.

  Ltac fin :=
    lazymatch goal with
    | DST : u8arr _ ?m1 _ ?bs, CP : copied _ ?bs (Z.to_nat ?P) |- _ =>
        let E := fresh "E" in
        pose proof (copied_all _ _ _ CP ltac:(lia)) as E; rewrite E in DST; clear E CP;
        apply rw_cells_of_u8arr in DST; rewrite LEN in DST
    end;
    finish2.

  Tactic Notation "use" uconstr(L) :=
    eapply L; first [ inv_tac | idtac ]; try (f_equal; lia); try lia;
    try (rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia);
    try (rewrite ?Z.add_0_r, ?Z.sub_0_r; symmetry; apply Z_to_bv_bv_unsigned).

  Lemma mc_a8c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27d58 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_2 by lia.
    zstep. if_cases K2; zify_cond K2.
    -
      destruct (Z.ltb_spec0 (bv_unsigned r mod 4) 2) as [Hl4|Hl4]; [exfalso; cbn in K2; lia|]; apply (proj1 (Z.nlt_ge _ _)) in Hl4.
      window P 2%nat HW.
      ld1 HW 0%nat. ld1 HW 1%nat. zstep. zstep.
      st1 HW 0%nat. st1 HW 1%nat.
      zstep. zstep. rewrite land_1.
      zstep. if_cases K1; zify_cond K1.
      + zstep. fin.
      + window (P + 2)%Z 1%nat HW1.
        ld1 HW1 0%nat. st1 HW1 0%nat. zstep. fin.
    - destruct (Z.ltb_spec0 (bv_unsigned r mod 4) 2) as [Hl4|Hl4]; [|exfalso; cbn in K2; lia].
      zstep. rewrite land_1.
      zstep. if_cases K1; zify_cond K1.
      + window P 1%nat HW. ld1 HW 0%nat. st1 HW 0%nat. zstep. fin.
      + zstep. fin.
  Qed.

  Lemma mc_a60 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 4 + bv_unsigned r mod 4 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27d2c m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 4%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. zstep. zstep.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat. zstep.
    use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  Lemma mc_a58 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27d24 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - use (mc_a60 m1 bs P).
  Qed.

  Lemma mc_a0c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 8 + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27cd8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 8%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. ld1 HW 4%nat. ld1 HW 5%nat. ld1 HW 6%nat. ld1 HW 7%nat.
    zstep.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat. zstep.
    st1 HW 4%nat. st1 HW 5%nat. st1 HW 6%nat. st1 HW 7%nat. zstep.
    use (mc_a58 _ _ (P + 8)%Z).
  Qed.

  Lemma mc_734 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a00 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a60 m1 bs P).
    - zstep. use (mc_a8c m1 bs P).
  Qed.

  Lemma mc_a04 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27cd0 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_734 m1 bs P).
    - use (mc_a0c m1 bs P).
  Qed.

  Lemma mc_72c : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279f8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_8 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 16) 8) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a0c m1 bs P).
    - use (mc_734 m1 bs P).
  Qed.

  Lemma mc_978 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + 16 + bv_unsigned r mod 16 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27c44 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    window P 16%nat HW.
    ld1 HW 0%nat. ld1 HW 1%nat. ld1 HW 2%nat. ld1 HW 3%nat. ld1 HW 4%nat. ld1 HW 5%nat. ld1 HW 6%nat. ld1 HW 7%nat.
    st1 HW 0%nat. st1 HW 1%nat. st1 HW 2%nat. st1 HW 3%nat.
    ld1 HW 8%nat. ld1 HW 9%nat. ld1 HW 10%nat. ld1 HW 11%nat.
    st1 HW 4%nat. st1 HW 5%nat. st1 HW 6%nat. st1 HW 7%nat.
    ld1 HW 12%nat. ld1 HW 13%nat. ld1 HW 14%nat. ld1 HW 15%nat.
    zstep.
    st1 HW 8%nat. st1 HW 9%nat. st1 HW 10%nat. st1 HW 11%nat.
    zstep.
    st1 HW 12%nat. st1 HW 13%nat. st1 HW 14%nat. st1 HW 15%nat.
    zstep.
    use (mc_a04 _ _ (P + 16)%Z).
  Qed.

  Lemma mc_848 : forall m1 bs (P : Z) (r : word) xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + bv_unsigned r mod 8 = n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27b14 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> ->; open_inv I.
    pose proof (bv_unsigned_in_range 64 r) as Rr. unfold bv_modulus in Rr. cbn in Rr.
    zstep. rewrite land_bit_4 by lia.
    zstep. if_cases K; zify_cond K; destruct (Z.ltb_spec0 (bv_unsigned r mod 8) 4) as [Hl|Hl]; try (exfalso; cbn in K; lia); try (lazymatch type of Hl with not _ => apply (proj1 (Z.nlt_ge _ _)) in Hl end).
    - use (mc_a8c m1 bs P).
    - window P 4%nat HW. ld4 HW 0%nat q0. zstep. st4 HW 0%nat. zstep. zstep.
      use (mc_a8c _ _ (P + 4)%Z).
  Qed.

  Lemma mc_828 : forall m1 bs (P r : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (P + r = n)%Z -> (0 <= r < 16)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 r -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27af4 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P r xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr Rr -> -> ->; open_inv I.
    zstep. zstep. if_cases K8; zify_cond K8.
    - use (mc_848 m1 bs P (Z_to_bv 64 r)).
    - window P 8%nat HW. ld4 HW 0%nat q0. ld4 HW 4%nat q1. st4 HW 0%nat. st4 HW 4%nat. zstep. zstep.
      use (mc_848 _ _ (P + 8)%Z (Z_to_bv 64 r)).
  Qed.

  Lemma mc_7f8 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P)%Z -> (16 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27ac4 m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 HK I HP Hr -> -> ->; open_inv I.
    window P 16%nat HW.
    ld4 HW 0%nat q0. ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3.
    zstep. zstep.
    st4 HW 0%nat. st4 HW 4%nat. st4 HW 8%nat. st4 HW 12%nat.
    zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z).
    - use (mc_828 _ _ (P + 16)%Z (n - (P + 16))%Z).
  Qed.

  Lemma mc_7ec : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27ab8 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K16; zify_cond K16.
    - use (mc_828 m1 bs P (n - P)%Z).
    - zstep. use (mc_7f8 (Z.to_nat (n - P)) m1 bs P).
  Qed.

  Notation LW w := (sext 64 (bv_extract 0 32 (le_bytes_to_word w))).

  Lemma mc_770 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (2 <= P)%Z -> (18 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 2)) src) ->
    xa1 = Z_to_bv 64 (S + P + 14) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a3c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 2)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 2)%Z 20 0 4 (P - 2)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 2%nat 4%nat ltac:(by_le 16%Z). st HW 6%nat 4%nat ltac:(by_le 16%Z).
    st HW 10%nat 4%nat ltac:(by_le 16%Z). st HW 14%nat 4%nat ltac:(by_le 16%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + zstep. use (mc_978 _ _ (P + 16)%Z).
  Qed.

  Lemma mc_754 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a20 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep. zstep.
    st HW 0%nat 1%nat ltac:(by_le 0%Z). st HW 1%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep.
    use (mc_770 (Z.to_nat (n - (P + 2))) _ _ (P + 2)%Z w). by_win HW 0%nat.
  Qed.

  Lemma mc_878 : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (1 <= P)%Z -> (19 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 1)) src) ->
    xa1 = Z_to_bv 64 (S + P + 15) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27b44 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 1)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 1)%Z 20 0 4 (P - 1)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 1%nat 4%nat ltac:(by_le 24%Z). st HW 5%nat 4%nat ltac:(by_le 24%Z).
    st HW 9%nat 4%nat ltac:(by_le 24%Z). st HW 13%nat 4%nat ltac:(by_le 24%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + zstep. use (mc_978 _ _ (P + 16)%Z).
  Qed.

  Lemma mc_864 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27b30 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    st HW 0%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep. zstep.
    use (mc_878 (Z.to_nat (n - (P + 1))) _ _ (P + 1)%Z w). by_win HW 0%nat.
  Qed.

  Lemma mc_90c : forall (K : nat) m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (3 <= P)%Z -> (17 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat (P - 3)) src) ->
    xa1 = Z_to_bv 64 (S + P + 13) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27bd8 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x16 x17 x28 HK I HP Hr Hw -> -> ->; open_inv I.
    window (P - 3)%Z 20%nat HW.
    pose proof (window_sub src _ (P - 3)%Z 20 0 4 (P - 3)%Z HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep.
    ld4 HW 4%nat q1. ld4 HW 8%nat q2. ld4 HW 12%nat q3. ld4 HW 16%nat q4.
    do 11 zstep. zstep.
    st HW 3%nat 4%nat ltac:(by_le 8%Z). st HW 7%nat 4%nat ltac:(by_le 8%Z).
    st HW 11%nat 4%nat ltac:(by_le 8%Z). st HW 15%nat 4%nat ltac:(by_le 8%Z).
    zstep. zstep. zstep. if_cases Kl; zify_cond Kl.
    - use (IH (Z.to_nat (n - (P + 16))) ltac:(lia) _ _ (P + 16)%Z q4). by_win HW 16%nat.
    - zstep. zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_72c _ _ (P + 16)%Z).
      + use (mc_978 _ _ (P + 16)%Z).
  Qed.

  Lemma mc_8e8 : forall m1 bs (P : Z) (w : list byte) xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    w = firstn 4 (skipn (Z.to_nat P) src) ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27bb4 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P w xa1 xa2 xa3 x5 x6 x7 x15 x16 x17 x28 I HP Hr Hw -> -> ->; open_inv I.
    window P 4%nat HW.
    pose proof (window_sub src _ P 4 0 4 P HW ltac:(lia) ltac:(lia) ltac:(lia)) as Ew.
    cbn [firstn skipn] in Ew. rewrite <- Hw in Ew. clear Hw.
    assert (Lw : length w = 4%nat) by (rewrite Ew; reflexivity).
    zstep. zstep. zstep.
    st HW 0%nat 1%nat ltac:(by_le 0%Z). st HW 1%nat 1%nat ltac:(by_le 0%Z). st HW 2%nat 1%nat ltac:(by_le 0%Z).
    zstep. zstep. zstep.
    use (mc_90c (Z.to_nat (n - (P + 3))) _ _ (P + 3)%Z w). by_win HW 0%nat.
  Qed.

  Lemma mc_740 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P)%Z -> (32 <= n - P)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x27a0c m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP Hr -> -> ->; open_inv I.
    window P 4%nat HW. ld4 HW 0%nat q0.
    zstep. zstep. if_cases K3; zify_cond K3.
    - use (mc_864 m1 bs P q0). by_win HW 0%nat.
    - zstep. zstep. if_cases K2; zify_cond K2.
      + use (mc_8e8 m1 bs P q0). by_win HW 0%nat.
      + use (mc_754 m1 bs P q0). by_win HW 0%nat.
  Qed.

  Lemma mc_71c : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279e8 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases K32; zify_cond K32.
    - use (mc_740 m1 bs P).
    - zstep. zstep. if_cases K16; zify_cond K16.
      + use (mc_978 m1 bs P).
      + use (mc_72c m1 bs P).
  Qed.

  Lemma mc_714 : forall m1 bs (P : Z) xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28,
    INV m1 bs P -> (0 <= P <= n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    evt psegs POST (ST 0x279e0 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
  Proof using AB LEN SEP.
    intros m1 bs P xa1 xa2 xa3 x5 x6 x7 x14 x15 x16 x17 x28 I HP -> -> ->; open_inv I.
    zstep. zstep. if_cases Kal; zify_cond Kal.
    - use (mc_7ec m1 bs P).
    - use (mc_71c m1 bs P).
  Qed.

  Lemma mc_6e4 : forall (K : nat) m1 bs (P : Z) xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28,
    Z.to_nat (n - P) = K -> INV m1 bs P -> (0 <= P < n)%Z ->
    xa1 = Z_to_bv 64 (S + P) -> xa2 = Z_to_bv 64 (n - P) -> xa3 = Z_to_bv 64 (D + P) ->
    xa4 = Z_to_bv 64 (S + P + 1) ->
    evt psegs POST (ST 0x279b0 m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
  Proof using AB LEN SEP.
    induction K as [K IH] using lt_wf_ind;
      intros m1 bs P xa1 xa2 xa3 xa4 x5 x6 x7 x16 x17 x28 HK I HP -> -> -> ->; open_inv I.
    window P 1%nat HW.
    ld1 HW 0%nat. zstep. zstep. zstep. rewrite land_3.
    st1 HW 0%nat. zstep. zstep. zstep. if_cases Kal; zify_cond Kal.
    - use (mc_714 _ _ (P + 1)%Z).
    - zstep. zstep. if_cases K1; zify_cond K1.
      + use (IH (Z.to_nat (n - (P + 1))) ltac:(lia) _ _ (P + 1)%Z).
      + zstep. use (mc_714 _ _ (P + 1)%Z).
  Qed.

  Lemma memcpy_body : forall junk,
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> bytes_at psegs m S src -> mem_inv psegs m ->
    evt psegs POST (ST 0x27998 m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1 (kr_t_F_memcpy ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q13Q13g0026S14O1O1S15O1S16O1O1S17O1g002[g0043S18p,1mg005IS19Q12Q13Q13Q13Q16O1O1S1:O1S1;O1S1<p,2a0O2S1=g0063S1>g006SS1?g007jg009AS1@Q19Q1<p,2a2O2S1AO1S1Bf0O2g009aS1CQ1?O1O3O4g00:AQ18p,1mQ19Q1<p,2a1O2S1Dp,3srcO4S1Eg00;XQ18p,1mO2S1Fg00<nQ1>g00>IS1Gg00>iS1HQ1HO2S1Ig00?GS1JQ1HQ1HQ1=g00?gS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1Mp,1mO2g00@DQ1Mp,1mp,1mO3S1Ng00AZQ18p,1mO2g00C5Q18p,1mp,1mO3S1Og00DKQ18p,1mQ1=Q1Bf5f4O6g00EkS1PQ18p,1mQ1=f5O4g00G?p,3srcf6g00HZS1Qg00I8S1RQ1BQ1Rg00IWS1SQ1Rf0g00J1S1TQ17p,3srcO2S1UO3i201npB0120g00JQQ1SQ1RQ1BQ1UO3Q1SQ1Hg00K<S1Vg00KYS1WQ1AO2S1Xg00L7S1YQ1UO1S1ZO3g00LWS1[Q1RQ1HQ1SQ1RO1Q1YQ1SQ1HO1Q1RQ1Rg00M<Q1SQ1HQ1Yf1O1Q1Yf0O1O3Q1SQ1Rf1f0O3g00MYf1f0O2O3i211ypB0121i221xpB0122S1\Q1BQ1Xg00N<Q1HQ1RQ1HQ1HQ1@Q1Hf0pB0122Q1YQ1HQ1VQ1Wf0O2pB0122S1]g00NaQ1AQ1Ag00ONS1^Q1HQ1AO2O<S1_Q1UQ1ZQ1^Q1HQ1ZO2S1`O<g00OhQ1SQ1RQ1UQ1BO3Q1SQ1HQ1ZQ1XO3S1aQ1[Q1RQ1HQ1SQ1RO1Q1YQ1SQ1HO1Q1\Q1UQ1ZQ1`Q1BQ1]Q1AO1Q1_O<p,3LENO4S1bQ1ag00POQ1UO1S1cg00Q4S1dQ1WQ1ZO2S1eg00QPQ1WQ1AO2S1fg00R2g00RLS1gg00RgS1hQ1WQ1AO2S1iQ1SQ1HQ1XQ1AO3O2Q1gQ1dQ1AQ1WO2Q1SQ1HQ1XQ1WO3O2O2S1jQ1XQ1Hg00SCg00SkS1kQ13Q14O1O1S1lQ1kQ1;O1S1mO2S1nQ1hQ1WQ1lO2Q1dQ1WQ1mO2Q1hQ1Wg00TIQ1lQ1mO2S1oO2pB1000pB1000S1pQ1dQ1WQ1lO2S1qg00TfS1rg00UBQ1lQ1mf1O3pB0000i232HapB0123S1sQ1qQ1rQ1dQ1WQ1oO2pB1000pB1123S1tQ1HQ1HQ1>g00UfS1ug00VRg00W>Q1Hg00WgQ1Hg00XPQ1Hg00Y1Q14O1O2g00YOS1vQ1Hg00Z8g00ZWS1wO1O2O3Q1vQ1HQ1wO2O3g00[6O2Q1CQ1uO1O3Q10Q1uO1g00[bQ1Hg00\@S1xQ1Hf2O2f1g00\^S1yQ1HO1O4g00]<S1zQ1HO1g00]ZS1{g00^>S1|Q1HO1g00^iS1}g00_HS1~Q1~g00_hS20g00`HS21Q1|Q1HO1Q1}Q1~Q1~Q20g00`lS22Q1Hg00aWS23Q1HQ13Q14O1O2S24g00b:S25Q23Q1HQ14O2S26O4g00baS27O7g00cAS28Q1~O1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ26Q25Q24O4Q27O7O8g00ccQ1|Q1HO1Q20O2S29g00dEf0f2Q1^g00e7S2:g00eWS2;O2Q1SQ2:g00f7f0f2O2Q2;O3dg00fcQ1HQ1Wf1O3O4S2<i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128Q1HQ1HQ1SQ1Hf1f0O3S2=Q1SQ1Hf1f2O3pB1000pB1127pB1128f0Q1Zf3f6O3i297__arithpB2129i2:7__sat13pB212:i2;7__sat14pB212;i2<3z12pB212<i2=3H12pB212=i2>4cstrpB212>i2?4LEN0pB212?O4Q1TQ17f6O2g00gBQ18p,1mQ1=Q1Bf6f5O6O6O3g00hgS2>p,3srcf6Q1wO3Q1QQ11Q1<O1S2?g00j@S2@p,2a1g00k]S2AQ12Q13Q13g00lES2BQ14O1O1S2CO1S2DO1S2Eg00ljS2FQ2EQ1kQ2BQ14O1O1S2Gg00mMS2HQ2EQ2GO2O3S2IO2S2JO2Q2?Q1SQ2?f0g00n@S2KQ1<g00nfS2LQ1DQ2GO2S2MO2S2NO3i2@1bpB012@Q1^Q2?Q2NO2Q1SQ2?Q2NQ2NO3eg00oDS2Og00olS2Pp,2a1g010XS2QQ2EQ1<Q2IO3S2RO3S2Sg011CS2Tp,2a1Q2EQ2IO3O6Q1SQ2?Q2SQ2NQ2?eO3g012bS2UQ18g014Ap,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3srcp,1mOGS2Vg015^p,2rap,2spp,2gpp,2tpp,2t0p,2t1p,2t2p,2s0p,2s1p,2a0p,2a1p,2a2p,2a3p,2a4p,2a5p,2a6p,2a7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ2KQ1<Q1kQ13Q13Q13Q2BQ2BQ13Q13Q2BQ2BQ13Q13Q2BQ2BQ2BQ2BQ15O1O1O1O1O1S2WO1O1O1S2XO1S2YO1O1O1S2ZO1O1O1O1O2S2[p,2fcQ28Q2?O1S2\p,1mg0172S2]Q18O1Q2FQ12Q1:O1S2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ13Q2BQ2BQ13Q2BQ2BQ2BQ2BQ2BQ13Q2BQ2CO1S2_O1O1S2`O1S2aO1O1O1O1O1O1O1O1S2bO1O1O1O1O1O1O1O1S2cQ2HQ2^Q2cO2O3S2dg018PS2eQ2PQ2FQ12Q2BQ13Q14O1O1S2fO1S2gQ1kQ2_O1S2hQ2HQ2gQ1kQ2bO1O2O3Q2FQ2gQ1kQ2BQ2fO1O1S2iQ2HQ2gQ1kQ2aO1O2O3Q2IO4S2jQ1kQ15O1S2kg019<S2lg01:PS2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?g01;=Q2?O1S2ng01;jS2oQ2?p,2t6O2Q2nO4S2pQ2oQ2?p,2a5O2Q2nO4Q2oQ2?p,2t2O2S2qQ2mQ2?Q2nQ2oQ2?p,2s7O2Q2nO4S2rO4Q2oQ2?p,2gpO2S2sQ2mQ2?Q2mQ2?Q2nQ2oQ2?p,2s3O2Q2nO4Q2oQ2?p,2a1O2Q2mQ2?Q2nQ2oQ2?p,3s11O2Q2nO4O4S2tO4S2uQ2oQ2?p,2raO2S2vQ2mQ2?Q2mQ2?Q2mQ2?Q2nQ2oQ2?p,2a7O2Q2nO4Q2oQ2?p,2s1O2Q2mQ2?Q2nQ2oQ2?p,2s9O2Q2nO4O4S2wQ2oQ2?p,2t0O2S2xQ2mQ2?Q2mQ2?Q2nQ2oQ2?p,2s5O2Q2nO4S2yQ2oQ2?Q2NO2Q2mQ2?Q2nQ2oQ2?p,2t4O2Q2nO4S2zO4O4O4Q2\Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2nQ2oQ2?p,2a6O2Q2nO4Q2oQ2?p,2s0O2Q2mQ2?Q2nQ2oQ2?p,2s8O2Q2nO4O4Q2oQ2?p,2tpO2Q2mQ2?Q2mQ2?Q2nQ2oQ2?p,2s4O2Q2nO4Q2oQ2?p,2a2O2Q2mQ2?Q2nQ2oQ2?p,2t3O2Q2nO4O4O4S2{Q2oQ2?p,2spO2S2|Q2mQ2?Q2mQ2?Q2mQ2?Q2nQ2oQ2?p,2s2O2Q2nO4Q2oQ2?p,2a0O2S2}Q2mQ2?Q2nQ2oQ2?p,3s10O2Q2nO4O4S2~Q2oQ2?p,2t1O2S30Q2mQ2?Q2mQ2?Q2nQ2oQ2?p,2s6O2Q2nO4S31Q2oQ2?p,2a4O2Q2mQ2?Q2nQ2oQ2?p,2t5O2Q2nO4S32O4O4O4S33O4p,1FQ2KQ1<Q1kQ13Q13Q2BQ2ZO1O1O1O1S34O2S35p,2fcQ2\p,1mQ2]Q18O1O7Q1^g01<LS36Q11Q2^O1S37O1S38Q2oQ37Q2dO2S39O2Q1SQ38g01<nS3:Q18Q2[O2Q39O3dQ1^Q2:g01>0S3;O2S3<Q1SQ2:g01>PS3=Q2dO1Q3;O3dQ1^Q36Q1Gg01?PS3>Q1HO2S3?O1S3@Q2oQ3?Q1JQ3>Q1HQ2jQ2kO4O2S3AO2Q1SQ3@g01@<S3BQ2dO1Q3AO3dg01@mS3CQ2?Q2?g01BIS3Dg01CQS3EQ2lQ2mQ2?Q2mQ2?Q2uQ2vQ2mQ2?Q2wQ2xQ2mQ2?Q2yQ2oQ2?f0O2S3FQ2zO4O4S3GO4Q2\Q33O4S3Hp,1FQ35p,2fcQ2\p,1mQ2]Q18O1O7O2i2A1tpB012AQ2SQ2Nf0O5Q1QQ1Hg01DXS3IQ1DQ2kO2S3JQ1Hg01E8S3KQ18Q2VQ2lQ2mQ2?Q2mQ2?Q2uQ2vQ2mQ2?Q2wQ2xQ2mQ2?Q2yQ2oQ2?Q2KQ1<f0O2S3LO2S3MQ2zO4O4O4Q2\Q33O4p,1FQ35p,2fcQ2\p,1mQ2]Q18O1O7O3i2B1zpB012BQ2UQ18Q2VQ2mQ2?Q2mQ2?Q2uQ2vQ2mQ2?Q2wQ2xQ2mQ2?Q2yQ2oQ2?Q2KQ1<Q3JO2S3NO2Q2zO4O4S3OO4S3PQ2\Q33O4S3Qp,1FQ35p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ13Q13Q13Q13Q2BQ13Q13Q13Q2BQ13Q2BQ2BQ13Q13Q13Q1;O1O1S3RO1O1O1S3SO1O1S3TO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3UQ2HQ2^Q3UO2O3S3Vg01FKS3Wg01G7S3XQ2FQ2gQ2hQ2HQ2gQ1kQ3TO1O2O3Q2FQ2gQ1WQ2HQ2gQ1kQ3RO1O2O3Q2FQ12Q2_O1S3YQ1kQ13Q13Q13Q13Q2BQ16O1O1O1O1O1O1S3ZQ2HQ3YQ3ZO2O3S3[O4S3\Q2kQ2lQ3Qp,1FQ2:Q2?g01GiS3]Q1<Q3NQ2KQ1<Q1WO2S3^O3S3_Q2KQ1<Q1kQ13Q13Q2BQ2BQ13Q2BQ13Q2BQ13Q2BQ2WO1O1O1O1O1S3`O1O1O1O1O1O1S3aO2S3bQ2KQ1<Q1kQ13Q13Q13Q13Q13Q2BQ2YO1S3cO1S3dO1S3eO1O1O1O1S3fO2S3gn0100000020000S3hp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q3VO2S3iO2Q1SQ38Q3:Q18Q35O2Q3iO3dQ3<Q1SQ2:Q3=Q3VO1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ3\Q2kO4O2S3jO2Q1SQ3@Q3BQ3VO1Q3jO3dg01HVS3kQ2?Q3DQ3EQ2lQ3Qp,1Ff0p,2fcQ2\p,1mQ2]Q18O1O7O2pB0121S3lQ2:Q2?Q3]Q1<Q3Ng01J2S3mO3g01JWS3nQ1<Q35Q2QQ3YQ1<Q3[O3O3Q3nQ1<Q35Q2KQ1<Q2kO2S3oO3n0100000020101Q3hg01K<S3pQ3_Q34Q3aQ3fQ2kQ3YQ3[Q1^Q1HQ3aO2Q1^Q1HQ3fO2O9O4Q3_Q2:Q1^Q2:f0O2S3qQ1SQ2:Q3_f0O3S3rQ2:Q3rQ3KQ18Q2VQ2lQ3Qp,1FQ2:Q2?f1Q3bQ3gn0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2C4KsalpB112Cf1Q1SQ2:Q3_Q2;O3Q1^Q1HQ1WO2Q1SQ1HQ1WQ19Q1<Q3^O2S3sO3S3tdS3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:g01L\S3vQ19Q1<Q3NO2S3wf0O2S3xQ2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q3vQ3wQ1WO2S3yQ2;O3g01M9S3zQ1HQ3wQ1HQ1SQ2:Q3vf0Q1WO2S3{Q2;O3pB012Bf0Q3Jg01MUS3|Q3Jg01O:S3}Q1DQ2kQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1Hg01PWS3~Q1DQ2kO2S40Q1dQ1WQ1DO2S41Q1dQ1WQ2kO2S42Q1dQ1WQ3JO2S43pB1000pB1000S44Q1nQ1pQ1sQ1tQ1CQ1uO1Q10Q1uO1Q1yQ1HO1Q1zQ1HO1g01QHS45Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg01QlS46Q1HQ1WO2S47g01ROS48Q46Q1HQ2kO2S49O4Q27O7Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ49g01S6S4:g01S]Q1HQ46Q1HQ1lO2Q1<O3O4Q27O7O7Q29Q2<pB2124pB2125pB2126Q1gQ1hQ1WQ2kO2S4;Q1dQ2kQ1oO2O2f0pB2129pB212:pB212;i2D7__sat15pB212DS4<pB212<pB212=pB212>pB212?O3O2S4=O6Q1SQ2:Q3vQ3JQ1WO2S4>Q2;O3Q1HQ1HQ1gQ1SQ2:Q3vf1f0O2S4?Q2;O3Q1SQ1Hf2f1O3S4@pB1000S4AQ2=Q1SQ2:Q3vf2f1O2S4BQ2;O3S4CpB1000Q4CQ1SQ1Hf3f2O3S4DpB1000g01T@f1f0O2f1n2001000000120000000i2E1mpB012EpB0120S4EQ1HQ1HQ4ApB112EpB1120S4Ff0Q3JQ1Wf1O3S4GQ1SQ1HQ3JQ1WO3S4HQ1QQ2?g01T`S4Ip,2a0Q2AQ2EQ2FQ2EQ1WQ2HQ2EQ1WO2O3S4JO2O2Q2?Q1SQ2?f0p,2a0O3pB012@S4KQ1QQ1HQ1=Q1HQ1SQ2?Q3Lp,2a0O3pB012BQ1QQ2?p,2a0Q4KQ1^Q2?p,2a0O2Q1SQ2?p,2a0p,2a0O3eQ2KQ1<Q1=O2S4Lg01V=p,2a0O1O6Q1KQ1=Q1WO2S4Mg01W]S4NQ1=O1S4OO6Q2Og01X>S4Pp,2a0Q2QQ2EQ1<Q4JO3O3S4Qg01XjS4Rp,2a0Q2EQ4JO3O6S4SQ1SQ2?Q4Qp,2a0Q2?eO3S4TQ2UQ18Q2VQ3Qp,1FQ3bp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ13Q2BQ2BQ13Q13Q13Q13Q13Q2fO1S4UO1O1O1O1O1O1O1O1S4VO1O1O1O1O1O1O1O1S4WQ2HQ2^Q4WO2O3S4XQ2eQ4PQ2FQ2gQ2hQ2HQ2gQ1kQ4VO1O2O3Q2FQ2gQ1kQ4UO1S4YQ2HQ2gQ4YO2O3Q4JO4S4ZQ2kQ2lQ2mQ2?Q2mQ2?Q2uQ2vQ2mQ2?Q2wQ2xQ2mQ2?Q2yQ2}Q2zO4O4S4[O4Q2\Q33O4S4\p,1FQ2KQ1<Q1kQ13Q13Q13Q13Q2BQ3`O1S4]O1S4^O1O1O1O1O2S4_p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q4XO2S4`O2S4aQ1SQ38Q3:Q18Q3bO2Q4`O3dQ3<Q1SQ2:Q3=Q4XO1Q3;O3dS4bQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ4ZQ2kO4O2S4cO2Q1SQ3@Q3BQ4XO1Q4cO3dS4dQ3CQ2?Q2?Q3DQ3EQ2lQ3Hp,1FQ4_p,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Qp,2a0f0O5Q1QQ2?Q2@p,2a0Q2JO2Q2?Q1SQ2?f0Q2KQ1<Q2LQ1=Q2GO2S4eO2S4fO3pB012@Q1^Q2?Q4fO2Q1SQ2?Q4fQ4fO3eQ2OQ2Pp,2a0Q2RO3S4gQ2Tp,2a0Q2EQ2IO3O6Q1SQ2?Q4gQ4fQ2?eO3Q2UQ18Q2VQ4\p,1FQ4_p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ2BQ2BQ2BQ13Q2BQ2BQ2BQ13Q2`O1S4hO1O1O1O1O1O1O1O1S4iO1O1O1O1O1O1O1O1S4jQ2HQ2^Q4jO2O3S4kQ2eQ2PQ2FQ2gQ1kQ2BQ2BQ2BQ14O1O1S4lO1S4mO1S4nQ2HQ2gQ1kQ4iO1O2O3Q2FQ2gQ4YQ2HQ2gQ1kQ4hO1O2O3Q2IO4S4oQ2kQ2lQ2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2pQ2oQ2?Q4fO2Q2nO4Q2qQ2rO4Q2sQ2tO4Q2vQ4[O4Q2\Q33O4p,1FQ2KQ1<Q1kQ13Q13Q2BQ4^O1O1O1O1S4pO2S4qp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q4kO2S4rO2Q1SQ38Q3:Q18Q4_O2Q4rO3dQ3<Q1SQ2:Q3=Q4kO1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ4oQ2kO4O2S4sO2Q1SQ3@Q3BQ4kO1Q4sO3dQ3CQ2?Q2?Q3DQ3EQ2lQ2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2pQ3FQ2nO4Q2qQ2rO4Q2sQ2tO4S4tQ2vQ4[O4Q2\Q33O4p,1FQ4qp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4gQ4ff0O5Q1QQ1HQ3IQ1=Q2kO2S4uQ1HQ3KQ18Q2VQ2lQ2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2pQ3MQ2nO4Q2qQ2rO4Q2sQ2tO4Q2vQ4[O4Q2\Q33O4p,1FQ4qp,2fcQ2\p,1mQ2]Q18O1O7O3pB012BQ2UQ18Q2VQ2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2pQ2oQ2?Q2KQ1<Q4uO2S4vO2Q2nO4Q2qQ2rO4Q2sQ2tO4Q2vQ4[O4Q2\Q33O4S4wp,1FQ4qp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ2BQ13Q2BQ13Q2BQ2BQ13Q13Q2BQ2BQ2BQ2BQ13Q13Q13Q13Q13Q13Q2BQ13Q13Q4mO1O1S4xO1O1O1O1O1O1S4yO1O1O1O1O1S4zO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4{Q2HQ2^Q4{O2O3S4|Q3Wg01ZIQ2FQ2gQ4nQ2HQ2gQ1kQ4zO1O2O3Q2FQ2gQ1WQ2HQ2gQ1kQ4yO1O2O3Q2FQ3YQ1kQ13Q13Q2BQ13Q2BQ2BQ13Q13Q2BQ4mO1O1O1O1O1O1O1O1O1O1S4}Q2HQ3YQ4}O2O3S4~O4S50Q2kQ2lQ4wp,1FQ2:Q2?g01[;S51Q3]Q1<Q4vQ3^O3O1S52Q2KQ1<Q1kQ13Q13Q13Q2BQ13Q2BQ2BQ2XO1S53O1O1S54O1O1O1O1O1S55O2S56Q2KQ1<Q1kQ13Q13Q13Q2BQ4]O1O1O1O1O1S57O2S58n0100000020000S59p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q4|O2S5:O2Q1SQ38Q3:Q18Q4qO2Q5:O3dQ3<Q1SQ2:Q3=Q4|O1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ50Q2kO4O2S5;O2Q1SQ3@Q3BQ4|O1Q5;O3dQ3kQ2?Q3DQ3EQ2lQ4wp,1Ff0p,2fcQ2\p,1mQ2]Q18O1O7O2pB0121Q2:Q2?Q51Q3]Q1<Q4vQ3mO3O1Q3nQ1<Q4qQ2QQ3YQ1<Q4~O3O3Q3nQ1<Q4qQ3oO3n0100000020101Q59Q3pQ52Q4pQ55Q57Q2kQ3YQ4~Q1^Q1HQ55O2Q1^Q1HQ57O2O9O4Q52Q2:Q3qQ1SQ2:Q52f0O3S5<Q2:Q5<Q3KQ18Q2VQ2lQ4wp,1FQ2:Q2?f1Q56Q58n0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2F4KdalpB112Ff1Q1SQ2:Q52Q2;O3Q3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:Q51Q3vQ19Q1<Q4vO2S5=f0O2O1S5>Q2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q51Q3vQ5=Q1WO2O1S5?Q2;O3Q3zQ1HQ5=Q1HQ1SQ2:Q51Q3{O1S5@Q2;O3pB012Bf0Q4uQ3|Q4uQ3}Q1=Q2kQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ3~Q1=Q2kO2S5AQ1dQ1WQ1=O2S5BQ42Q1dQ1WQ4uO2pB1000pB1000S5CQ4<i2G7__sat16pB212GpB212<pB212=pB212>pB212?O3O2S5DO6Q1SQ2:Q51Q3vQ4uQ1WO2S5EO1S5FQ2;O3S5Gg01[YS5HQ5GQ1SQ2:Q5EQ3;O3S5IpB1000Q5IQ5GpB1000g01\4Q5EO1f0O4Q5IQ1HQ1HQ1gQ1SQ2:Q4?Q3;O3g01\US5JQ4@O1pB1000S5KQ5JQ2=O1Q1SQ2:Q4BQ3;O3S5LpB1000Q5LQ5JQ4DO1pB1000g01\nf1f0O2f1n2001000000120000000pB0121pB0122S5MQ1HQ1HQ5KpB1121pB1122S5Nf0Q4uQ1Wf1O3S5OQ5JQ1SQ1HQ4uQ1WO3S5PO1g01]Op,1mfKQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4Q4vp,2a6p,2a7p,2t3g01^nS5QQ1EQ1gQ1PQ18p,1mQ1=fKO4S5RQ1gQ2>p,3srcfKQ1@Q1WO1O3S5SQ1gQ1FQ1gQ1NQ1OO2S5TO2S5UO2S5VO2fIQ5QQ5RQ5VfEQ5QQ5SQ5UfDQ5QQ1FQ5TfHQ5QQ1NQ1OQ2?g01_IQ1MQ19Q1<f0O2O2Q1^Q36Q17O1p,1mf1O1O2pB0000pB0122S5WfFO4O4O4O4O4S5XQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ40Q44Q1nQ1pQ1sQ1tp-0p-0p-0p-0p-0Q1HQ1CQ1uO1Q10Q1uO1Q1xQ1Hf1O2S5YQ1zQ1HO1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20Q45Q1|Q1HO1Q1}Q1~Q1~Q20g01`aS5ZQ1|Q1HO1Q1}Q1~Q1~Q20f3O6Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q5ZQ1|Q1HO1Q1}Q1~Q1~Q20f4O6Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q5ZQ1|Q1HO1Q1}Q1~Q1~Q20f5O6Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q5ZQ1|Q1HO1Q1}Q1~Q1~Q20f6O6Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ47Q4:Q26O4Q27O7S5[Q5ZQ1|Q1HO1Q1}Q1~Q1~Q20f7O6O7O7O7O7O7S5\Q28Q1~O1Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ47Q4:Q47O4Q27O7S5]Q5[O7O8Q29Q2<pB2124pB2125pB2126pB0127i2H4__p1pB012Hi2I4__p2pB012Ii2J4__p3pB012Ji2K4__p4pB012Ki2L4__p5pB012Lp-0p-0p-0p-0p-0Q1HQ1gf1Q1gf2Q1gf3Q1gf4Q1gQ1dQ1Wf0O2f5O2O2O2O2O2Q1gQ1dQ1WQ1WO2S5^Q1dQ1Wf1O2S5_O2pB1000pB1127pB112HpB112IpB112JpB112KpB112Lf0Q1hQ1AQ1oO2S5`Q1dQ1LQ1oO2S5aQ5BQ1dQ1KQ1DQ1AO2Q1oO2S5bQ41Q1Ap,2ABO7pB2129pB212:pB212;S5cpB212DS5dpB212<pB212=pB212>pB212?Q1QQ1HQ1DQ1HQ1SQ2?p,2a1Q3LO3pB012Bg01aES5eQ2?Q2KQ1<Q1DO2p,2a1g01aaS5fp,2a1O1O4Q1KQ1DQ1WO2S5gQ4NQ1DO1O6S5hQ1QQ1HQ1AQ1HQ1SQ2?p,2a2Q3LO3pB012BQ5eQ2?Q2KQ1<Q1AO2p,2a2Q5fp,2a2O1O4g01cFS5iQ1AQ1WO2S5jg01ccQ1AO1O6S5kQ1QQ1HQ1=Q1HQ1SQ2?p,2a0Q3LO3pB012BQ5eQ2?Q4Lp,2a0Q5fp,2a0O1O4Q4MQ4OO6S5lOCpB212Fi2M1HpB212MpB212FpB212FpB212FpB212MpB012FQ1SQ2:Q52Q3;O3Q3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:Q5>Q3;O3pB012Bf1Q1Wf0O6Q1SQ2:Q5?Q3;O3Q3zQ1HQ5=Q1HQ1SQ2:Q5@Q3;O3pB012Bf0Q4uQ5DO6Q1SQ2:Q5FQ3;O3S5mQ5HQ5mQ1SQ2:Q5EQ2;O3S5npB1000Q5nQ5mpB1000g01dDQ5EO1f0O4Q5nQ4EQ4FQ5OQ5Pg01dfp,1mfKQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4Q4vp,2a6p,2a7p,2t3Q5XQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ5AQ5CQ5dpB212GpB212<pB212=pB212>pB212?Q5hQ5kQ5lOCpB212FpB212MpB212FpB212FpB212FpB212MpB012Fn0112@01020101f0O1pB212FpB212@OBQ4eg01fES5oQ1=O1O6OBi2N3sfEpB212NOBpB212NpB212CpB212MpB212CpB212CpB212MpB012CQ1SQ2:Q3_Q3;O3Q3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:Q3xQ3;O3pB012Bf1Q1Wf0O6Q1SQ2:Q3yQ3;O3Q3zQ1HQ3wQ1HQ1SQ2:Q3{Q3;O3pB012Bf0Q3JQ4=O6Q1SQ2:Q4>Q3;O3Q5MQ5NQ4GQ5JQ4HO1Q2UQ18Q2VQ3Qp,1FQ3gp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ13Q13Q2BQ2BQ2BQ13Q13Q13Q13Q13Q2BQ2BQ1;O1O1O1O1S5pO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5qQ2HQ2^Q5qO2O3S5rQ3WQ3XQ2FQ2gQ1kQ2DO1Q2HQ2gQ1kQ5pO1O2O3Q2FQ2gQ1WQ2HQ2gQ1kQ1:O1O2O3S5sQ2FQ3YQ1kQ4xO1S5tQ2HQ3YQ5tO2O3S5uO4S5vQ2kQ2lQ3Qp,1FQ2:Q2?Q3]Q1<p,2a2Q3^O3S5wQ2KQ1<Q1kQ13Q13Q2BQ2BQ2BQ13Q53O1O1O1O1O1O1O1S5xO2S5yQ2KQ1<Q1kQ13Q13Q2BQ3eO1O1O1O1S5zO2S5{n0100000020000S5|p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q5rO2S5}O2Q1SQ38Q3:Q18Q3gO2Q5}O3dQ3<Q1SQ2:Q3=Q5rO1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ5vQ2kO4O2S5~O2Q1SQ3@Q3BQ5rO1Q5~O3dQ3kQ3lQ2:Q2?Q3]Q1<p,2a2Q3mO3Q3nQ1<Q3gQ2QQ3YQ1<Q5uO3O3Q3nQ1<Q3gQ3oO3n0100000020101Q5|Q3pQ5wQ3fQ5xQ5zQ2kQ3YQ5uQ1^Q1HQ5xO2Q1^Q1HQ5zO2O9O4Q5wQ2:Q3qQ1SQ2:Q5wf0O3S60Q2:Q60Q3KQ18Q2VQ2lQ3Qp,1FQ2:Q2?f1Q5yQ5{n0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2O2K0pB112Of1Q1SQ2:Q5wQ2;O3Q3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:Q3vQ1Af0O2S61Q2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q3vQ1AQ1WO2S62Q2;O3Q4EQ4Ff0Q1AQ1Wf1O3S63Q1SQ1HQ1AQ1WO3S64Q4SQ4TQ2UQ18Q2VQ3Qp,1FQ5yp,2fcQ2\p,1mQ2]Q18O1Q4XQ4ZQ2kQ2lQ4\p,1FQ2KQ1<Q1kQ13Q13Q13Q13Q54O1O1O1O1O1O2S65p,2fcQ2\p,1mQ2]Q18O1O7Q4aQ1SQ38Q3:Q18Q5yO2Q4`O3dQ4bQ4dQ3CQ2?Q2?Q3DQ3EQ2lQ3Hp,1FQ65p,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Qp,2a0f0O5g01g^p,1mfHQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4p,2a5p,2a6p,2a7p,2t3Q5QQ1EQ1gQ1PQ18p,1mQ1=fHO4S66Q1gQ2>p,3srcfHQ1@Q1WO1O3S67Q5UO2S68O2fFQ5QQ66Q68fBQ5QQ67Q5UfAQ5QQ1FQ5TfEQ5QQ1NQ1OQ5WfCO4O4O4O4O4Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ5cpB212<pB212=pB212>pB212?Q5hQ5kQ5lOCOBpB212NpB212OpB212MpB212OpB212MpB012OQ1SQ2:Q5wQ3;O3Q3uQ3tQ1QQ1HQ3sQ1HQ1SQ2:Q61Q3;O3pB012Bf1Q1Wf0O6Q1SQ2:Q62Q3;O3Q5MQ5NQ63Q5JQ64O1Q1QQ2?Q4Ip,2a1Q2AQ2EQ2FQ2EQ1kQ14O1Q2HQ2EQ1kQ14O1O2O3S69O2S6:O2Q2?Q1SQ2?f0Q2KQ1<Q1KQ1DQ1kQ14O1O2S6;O2S6<O3pB012@Q1^Q2?Q6<O2Q1SQ2?Q6<Q6<O3eQ2OQ4Pp,2a1Q2QQ2EQ1<Q69O3S6=O3S6>Q4Rp,2a1Q2EQ69O3O6Q1SQ2?Q6>Q6<Q2?eO3Q2UQ18Q2VQ3Qp,1FQ5{p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q13Q2BQ2BQ2BQ13Q13Q13Q13Q2BQ2BQ4UO1O1S6?O1O1O1O1O1O1O1O1S6@O1O1O1O1O1O1O1O1S6AQ2HQ2^Q6AO2O3S6BQ2eQ4PQ2FQ2gQ1kQ13Q4lO1O1Q2HQ2gQ1kQ6@O1O2O3Q2FQ2gQ2iQ2HQ2gQ1kQ6?O1O2O3Q69O4S6CQ2kQ2lQ2mQ2?Q3PQ2\Q2mQ2?Q2{Q2|Q2mQ2?Q2~Q30Q2mQ2?Q31Q2oQ2?Q6<O2Q32O4O4O4S6DO4S6Ep,1FQ2KQ1<Q1kQ13Q13Q13Q2BQ3dO1S6FO1O1O1O1O2S6Gp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q6BO2S6HO2Q1SQ38Q3:Q18Q5{O2Q6HO3dQ3<Q1SQ2:Q3=Q6BO1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ6CQ2kO4O2S6IO2Q1SQ3@Q3BQ6BO1Q6IO3dQ3CQ2?Q2?Q3DQ3EQ2lQ2mQ2?Q3PQ2\Q2mQ2?Q2{Q2|Q2mQ2?Q2~Q30Q2mQ2?Q31Q3FQ32O4O4O4O4p,1FQ6Gp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ6>Q6<f0O5Q1QQ2?Q4IQ3mQ6:O2Q2?Q1SQ2?f0Q2KQ1<Q1kQ14O1O2S6JO3pB012@S6KQ1QQ2?Q2KQ1<Q1KQ1WQ6:O2O2Q6KQ1^Q2?Q6JO2Q1SQ2?Q6JQ6JO3eQ2KQ1<Q1KQ3sQ6:O2O2g01i=Q1WQ6:O2O6Q2OQ4PQ3mQ6=O3S6LQ4RQ3mQ2EQ69O3O6Q1SQ2?Q6LQ6JQ2?eO3Q2UQ18Q2VQ6Ep,1FQ6Gp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ2BQ3SO1O1S6MO1O1O1O1O1O1O1O1S6NQ2HQ2^Q6NO2O3S6OQ2eQ4PQ2FQ2gQ4nQ2HQ2gQ1kQ6MO1O2O3Q5sQ69O4S6PQ2kQ2lQ2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2mQ2?Q2pQ2oQ2?Q6JO2Q2nO4Q2qQ2rO4Q2sQ2tO4S6QQ2vQ3OO4Q2\Q6DO4S6Rp,1FQ2KQ1<Q1kQ13Q13Q2BQ6FO1O1O1O1O2S6Sp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q38Q2oQ37Q6OO2S6TO2Q1SQ38Q3:Q18Q6GO2Q6TO3dQ3<Q1SQ2:Q3=Q6OO1Q3;O3dQ1^Q3@Q2oQ3?Q1JQ3>Q1HQ6PQ2kO4O2S6UO2Q1SQ3@Q3BQ6OO1Q6UO3dQ3CQ2?Q2?Q3DQ3EQ2lQ2mQ2?Q2mQ2?Q4tQ2vQ3OO4Q2\Q6DO4p,1FQ6Sp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ6LQ6Jf0O5Q4SQ4TQ2UQ18Q2VQ6Rp,1FQ6Sp,2fcQ2\p,1mQ2]Q18O1Q4XQ4ZQ2kQ2lQ2mQ2?Q2mQ2?Q6QQ2vQ4[O4Q2\Q6DO4p,1FQ2KQ1<Q1kQ13Q13Q13Q13Q2BQ3cO1O1O1O1O1O1O2S6Vp,2fcQ2\p,1mQ2]Q18O1O7Q4aQ1SQ38Q3:Q18Q6SO2Q4`O3dQ4bQ4dQ3CQ2?Q2?Q3DQ3EQ2lQ2mQ2?Q2mQ2?Q6QQ2vQ3GO4Q2\Q6DO4p,1FQ6Vp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Qp,2a0f0O5g01jaQ1Bp,1mfJQ1Wp,2a1p,2a2p,2a0Q6<p,2t0p,2t1p,2t2p,2a6p,2a7p,2t3g01l@S6WQ1HQ1RQ1@Q1@Q5jQ1AQ1^Q1HQ1RpB1000Q1@O2Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ1nQ1pQ1sQ1tQ1HQ1CQ1uO1Q10Q1uO1Q5YQ1zQ1HO1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg01l]Q1HQ26Q47O3Q25Q26O4Q27O7Q29Q2<pB2124pB2125pB2126pB0127Q1HQ1SQ1HQ5if0Q1WO2f0O3pB1127f0Q1AO1pB2129pB212:pB212;pB212<pB212=pB212>pB212?O8Q5QQ1EQ1gQ1PQ18p,1mQ1=fJO4S6XQ1gQ2>p,3srcfJQ1@Q1WO1O3S6YQ5UO2S6ZO2fHQ5QQ6XQ6ZfDQ5QQ6YQ5UfCQ5QQ1FQ5TfGQ5QQ1NQ1OQ5WfEO4O4O4O4O4Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ40Q44Q1nQ1pQ1sQ1tg01m@Q1DQ2kO2Q5JQ1SQ1HQ2kQ1WO3O1Q1SQ1HQ1DQ1Kg01maQ2kg01n>Q1DQ2kO2O2Q3JO2O3pB1000g01n[Q1DQ2kQ1^g01oBg01ohO2Q4;eO3Q1gQ43Q1hQ3JQ2kO2O2g020Ng020jQ1DQ2kO2S6[eQ6[p-0p-0p-0p-0p-0Q1HQ1CQ1uO1Q10Q1uO1Q5YQ1zQ1HO1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20g022HQ1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ26Q25Q47O4Q27O7O6Q28Q1~O1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20Q5\Q28Q1~O1Q45Q1|Q1HO1Q1}Q1~Q1~Q20Q5]Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ47Q48Q26O4Q27O7O7O8O8Q29Q2<pB2124pB2125pB2126pB0127pB012HpB012IpB012JpB012KpB012Lp-0p-0p-0p-0p-0Q1HQ1SQ1Hf0Q1WO3g022lpB1000Q1gf2Q1gf3Q1gf4Q1gf5Q1gQ5_f6O2O2O2O2O2Q1gQ5^Q1hQ1Wf2O2O2pB1000pB1000pB1127pB112HpB112IpB112JpB112KpB112Lf0Q5`Q5aQ5BQ5bQ41Q1Af>p,2ABO8pB2129Q1gQ5^Q1iO2ei2P2H1pB212Pi2Q2H0pB212QpB212MpB212:pB212;pB212DpB212<pB212=pB212>pB212?Q5hQ5kQ5lQ6WQ1HQ2?Q2KQ1<O1S6\Q6\Q6;Q1KQ5gQ1kQ14O1O2Q1^Q1HQ2?pB1000Q6\O2Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ1nQ1pQ1sQ1tQ1HQ1CQ1uO1Q10Q1uO1Q5YQ1zQ1HO1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg023IS6]Q1HQ26Q46Q1HQ1kQ14O1O2S6^O3Q25Q6]Q1HQ6]Q1HQ26Q47O3Q6^O3O4Q27O7Q29Q2<pB2124pB2125pB2126pB0127Q1HQ1SQ1HQ1Kf0Q1kQ14O1O2Q1KQ1Kf0Q1WO2Q1kQ14O1O2O3pB1127f0Q1DO1pB2129pB212:pB212;pB212<pB212=pB212>pB212?O8OEOBpB212NOBpB212NOBpB212NpB212OpB212MpB212OpB212MpB012On0112@01020101f0O1pB212OpB212@OBpB212CpB212MpB212CpB212CpB212MpB012Cn0112@01020101f0O1pB212CpB212@OBQ2MQ5oQ1DO1O6OBpB212Ni2R2CPpB212Ri2S3DSTpB212Si2T2WMpB212Ti2U2MUpB212Ui2V2MIpB012Vi2W3SRCpB012Wi2X4DST0pB012Xi2Y4junkpB012Yo").
Qed.
End Proofs.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at psegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells psegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv psegs m ->
  evt psegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27998) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
