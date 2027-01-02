(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/B/F_memcpy.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_memcpy () := "I47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC45stdpp9bitvector;definitions;bv_unsignedK47Corelib4Init9Datatypes4list02I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05C56Stdlib6ZArith6BinInt1Z6to_natK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflI47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3ArrAu8arr_of_rw_cellsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun8copied_0C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes6lengthC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z3maxK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFunBrw_cells_CB_lengthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun6copiedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_andiC45stdpp9bitvector;definitions9bv_signedK47Corelib7Numbers7BinNums8positive01K45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1C45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z4landC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop0:C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_andiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memcpy;memcpy_postC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSK4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI4ELinuxProcessSemantics5Riscv5Instr5instr00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtK4ELinuxProcessSemantics5Riscv5Instr5instr05K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast<sf_branch_pcC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridgeBinr64_unsigned_litC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib7ZBridge:zr_mod_anyC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr07C56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5aluop01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr;branch_cond02C47Corelib4Init9Datatypes4negbC47Corelib4Init5Logic5proj1C46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memcpy6Proofs6mc_71cK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame7outsideK46Stdlib9micromega5Tauto8GFormula03C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MStateCZ_to_bv_bv_unsignedC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z7sub_0_rC46Stdlib4Bool4Bool>negb_false_iffC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memcpy6Proofs6mc_7ecC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec6StrFun6land_3C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memcpy6Proofs6mc_714C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1B8F_memcpy6Proofs6mc_6e4C35stdpp7tactics<f_equal_helpK46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib9LiaTuning9zify_doneK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00K46Stdlib9micromega7EnvRing5PExpr03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.

Definition memcpy_entry := 0xb74fc%Z.

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at bsegs m' (bv_unsigned a1) src.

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
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Definition INV (m1 : word -> option byte) (bs : list byte) (P : Z) : Prop :=
    bytes_at bsegs m1 S src /\ u8arr bsegs m1 D bs /\ copied src bs (Z.to_nat P) /\
    mem_inv bsegs m1 /\ munch W m m1 /\ wmono bsegs m m1.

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
    evt bsegs POST (ST 0xb78bc m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7890 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7888 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb783c m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7564 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7834 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb755c m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb77a8 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7678 m1 x5 x6 x7 xa1 r xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7658 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7628 m1 x5 x6 x7 xa1 xa2 xa3 (Z_to_bv 64 15) x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb761c m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb75a0 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 17) x16 x17 x28).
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
    evt bsegs POST (ST 0xb7584 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb76a8 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 18) x16 x17 x28).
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
    evt bsegs POST (ST 0xb7694 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb773c m1 x5 x6 x7 xa1 xa2 xa3 (LW w) (Z_to_bv 64 16) x16 x17 x28).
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
    evt bsegs POST (ST 0xb7718 m1 x5 x6 x7 xa1 xa2 xa3 (LW w) x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7570 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb754c m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7544 m1 x5 x6 x7 xa1 xa2 xa3 x14 x15 x16 x17 x28).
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
    evt bsegs POST (ST 0xb7514 m1 x5 x6 x7 xa1 xa2 xa3 xa4 (Z_to_bv 64 1) x16 x17 x28).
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
    rw_cells bsegs m D [CB (Z.to_nat n) junk] -> bytes_at bsegs m S src -> mem_inv bsegs m ->
    evt bsegs POST (ST 0xb74fc m t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3).
  Proof using AB LEN SEP.
    ltac2:(KReplay.run1 (kr_t_F_memcpy ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g000PS11g0013S12g001QS13Q13Q13g0026S14O1O1S15O1S16O1O1S17O1g002[g0043S18p,1mg005JS19Q12Q13Q13Q13Q16O1O1S1:O1S1;O1S1<p,2a0O2S1=g0064S1>g006TS1?g007kg009BS1@Q19Q1<p,2a2O2S1AO1S1Bf0O2g009bS1CQ1?O1O3O4g00:BQ18p,1mQ19Q1<p,2a1O2S1Dp,3srcO4S1Eg00;YQ18p,1mO2S1Fg00<oQ1>g00>JS1Gg00>jS1HQ1HO2S1Ig00?HS1JQ1HQ1HQ1=g00?hS1KQ1=Q1AO2S1LO4Q1CQ1IO1O3S1Mp,1mO2g00@EQ1Mp,1mp,1mO3S1Ng00A[Q18p,1mO2g00C6Q18p,1mp,1mO3S1Og00DLQ18p,1mQ1=Q1Bf5f4O6g00ElS1PQ18p,1mQ1=f5O4g00G@p,3srcf6g00H[S1Qg00I9S1RQ1BQ1Rg00IXS1SQ1Rf0g00J2S1TQ17p,3srcO2S1UO3i201npB0120g00JRQ1SQ1RQ1BQ1UO3Q1SQ1Hg00K=S1Vg00KZS1WQ1AO2S1Xg00L8S1YQ1UO1S1ZO3g00LXS1[Q1RQ1HQ1SQ1RO1Q1YQ1SQ1HO1Q1RQ1Rg00M=Q1SQ1HQ1Yf1O1Q1Yf0O1O3Q1SQ1Rf1f0O3g00MZf1f0O2O3i211ypB0121i221xpB0122S1\Q1BQ1Xg00N=Q1HQ1RQ1HQ1HQ1@Q1Hf0pB0122Q1YQ1HQ1VQ1Wf0O2pB0122S1]g00NbQ1AQ1Ag00OOS1^Q1HQ1AO2O<S1_Q1UQ1ZQ1^Q1HQ1ZO2S1`O<g00OiQ1SQ1RQ1UQ1BO3Q1SQ1HQ1ZQ1XO3S1aQ1[Q1RQ1HQ1SQ1RO1Q1YQ1SQ1HO1Q1\Q1UQ1ZQ1`Q1BQ1]Q1AO1Q1_O<p,3LENO4S1bQ1ag00PPQ1UO1S1cg00Q5S1dQ1WQ1ZO2S1eg00QQQ1WQ1AO2S1fg00R3g00RMS1gg00RhS1hQ1WQ1AO2S1iQ1SQ1HQ1XQ1AO3O2Q1gQ1dQ1AQ1WO2Q1SQ1HQ1XQ1WO3O2O2S1jQ1XQ1Hg00SDg00SlS1kQ13Q14O1O1S1lQ1kQ1;O1S1mO2S1nQ1hQ1WQ1lO2Q1dQ1WQ1mO2Q1hQ1Wg00TJQ1lQ1mO2S1oO2pB1000pB1000S1pQ1dQ1WQ1lO2S1qg00TgS1rg00UCQ1lQ1mf1O3pB0000i232HapB0123S1sQ1qQ1rQ1dQ1WQ1oO2pB1000pB1123S1tQ1HQ1HQ1>g00UgS1ug00VSg00W?Q1Hg00WhQ1Hg00XQQ1Hg00Y2Q14O1O2g00YPS1vQ1Hg00Z9g00ZXS1wO1O2O3Q1vQ1HQ1wO2O3g00[7O2Q1CQ1uO1O3Q10Q1uO1g00[cQ1Hg00\AS1xQ1Hf2O2f1g00\_S1yQ1HO1O4g00]=S1zQ1HO1g00][S1{g00^?S1|Q1HO1g00^jS1}g00_IS1~Q1~g00_iS20g00`IS21Q1|Q1HO1Q1}Q1~Q1~Q20g00`mS22Q1Hg00aXS23Q1HQ13Q14O1O2S24g00b;S25Q23Q1HQ14O2S26O4g00bbS27O7g00cBS28Q1~O1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ26Q25Q24O4Q27O7O8g00cdQ1|Q1HO1Q20O2S29g00dFf0f2Q1^g00e8S2:g00eXS2;O2Q1SQ2:g00f8f0f2O2Q2;O3dg00fdQ1HQ1Wf1O3O4S2<i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128Q1HQ1HQ1SQ1Hf1f0O3S2=Q1SQ1Hf1f2O3pB1000pB1127pB1128f0Q1Zf3f6O3i297__arithpB2129i2:7__sat13pB212:i2;7__sat14pB212;i2<3z12pB212<i2=3H12pB212=i2>4cstrpB212>i2?4LEN0pB212?O4Q1TQ17f6O2g00gCQ18p,1mQ1=Q1Bf6f5O6O6O3g00hhS2>p,3srcf6Q1wO3Q1QQ11Q1<O1S2?g00jAS2@p,2a1g00k^S2AQ12Q13Q13g00lFS2BQ14O1O1S2CO1S2DO1S2Eg00lkS2FQ2EQ1kQ2BQ14O1O1S2Gg00mNS2HQ2EQ2GO2O3S2IO2S2JO2Q2?Q1SQ2?f0g00nAS2KQ1<g00ngS2LQ1DQ2GO2S2MO2S2NO3i2@1bpB012@Q1^Q2?Q2NO2Q1SQ2?Q2NQ2NO3eg00oES2Og00omS2Pp,2a1g010YS2QQ2EQ1<Q2IO3S2RO3S2Sg011DS2Tp,2a1Q2EQ2IO3O6Q1SQ2?Q2SQ2NQ2?eO3g012cS2UQ18g014Bp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,1Fp,2fcp,2a0p,2a1p,2a2p,3srcp,1mOGS2Vg015_p,2rap,2spp,2gpp,2tpp,2t0p,2t1p,2t2p,2s0p,2s1p,2a0p,2a1p,2a2p,2a3p,2a4p,2a5p,2a6p,2a7p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10p,3s11p,2t3p,2t4p,2t5p,2t6OOp,1FQ2KQ1<Q1kQ13Q13Q2BQ2BQ2BQ2BQ2BQ2BQ13Q13Q2BQ13Q2BQ2BQ2BQ13Q2BQ2BQ13Q14O1O1S2WO1S2XO1O1O1O1O1O1S2YO1S2ZO1O1O1O1O1O1O1O1O1O1O2S2[p,2fcQ28Q2?O1S2\p,1mg0173S2]Q18O1Q2FQ12Q1:O1S2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ13Q2BQ2BQ13Q2BQ2BQ2BQ2BQ2BQ13Q2BQ2CO1S2_O1O1S2`O1S2aO1O1O1O1O1O1O1O1S2bO1O1O1O1O1O1O1O1S2cQ2HQ2^Q2cO2O3S2dg018QS2eQ2PQ2FQ12Q2WO1S2fQ1kQ2_O1S2gQ2HQ2fQ1kQ2bO1O2O3Q2FQ2fQ1kQ2XO1S2hQ2HQ2fQ1kQ2aO1O2O3Q2IO4S2iQ1kQ15O1S2jg019=S2kg01:QS2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?g01;>Q2?O1S2mg01;kS2nQ2?p,2t6O2Q2mO4S2oQ2nQ2?p,2a5O2Q2mO4Q2nQ2?p,2t2O2S2pQ2lQ2?Q2mQ2nQ2?p,2s7O2Q2mO4S2qO4Q2nQ2?p,2gpO2S2rQ2lQ2?Q2lQ2?Q2mQ2nQ2?p,2s3O2Q2mO4Q2nQ2?p,2a1O2Q2lQ2?Q2mQ2nQ2?p,3s11O2Q2mO4O4S2sO4S2tQ2nQ2?p,2raO2S2uQ2lQ2?Q2lQ2?Q2lQ2?Q2mQ2nQ2?p,2a7O2Q2mO4Q2nQ2?p,2s1O2Q2lQ2?Q2mQ2nQ2?p,2s9O2Q2mO4O4S2vQ2nQ2?p,2t0O2S2wQ2lQ2?Q2lQ2?Q2mQ2nQ2?p,2s5O2Q2mO4S2xQ2nQ2?Q2NO2Q2lQ2?Q2mQ2nQ2?p,2t4O2Q2mO4S2yO4O4O4Q2\Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2mQ2nQ2?p,2a6O2Q2mO4Q2nQ2?p,2s0O2Q2lQ2?Q2mQ2nQ2?p,2s8O2Q2mO4O4Q2nQ2?p,2tpO2Q2lQ2?Q2lQ2?Q2mQ2nQ2?p,2s4O2Q2mO4Q2nQ2?p,2a2O2Q2lQ2?Q2mQ2nQ2?p,2t3O2Q2mO4O4O4S2zQ2nQ2?p,2spO2S2{Q2lQ2?Q2lQ2?Q2lQ2?Q2mQ2nQ2?p,2s2O2Q2mO4Q2nQ2?p,2a0O2S2|Q2lQ2?Q2mQ2nQ2?p,3s10O2Q2mO4O4S2}Q2nQ2?p,2t1O2S2~Q2lQ2?Q2lQ2?Q2mQ2nQ2?p,2s6O2Q2mO4S30Q2nQ2?p,2a4O2Q2lQ2?Q2mQ2nQ2?p,2t5O2Q2mO4S31O4O4O4S32O4p,1FQ2KQ1<Q1kQ13Q13Q13Q13Q13Q13Q13Q13Q2BQ2ZO1O1S33O1O1S34O1S35O1S36O1O1O1O1S37O2S38p,2fcQ2\p,1mQ2]Q18O1O7Q1^g01<MS39Q11Q2^O1S3:O1S3;Q2nQ3:Q2dO2S3<O2Q1SQ3;g01<oS3=Q18Q2[O2Q3<O3dQ1^Q2:g01>1S3>O2S3?Q1SQ2:g01>QS3@Q2dO1Q3>O3dQ1^Q39Q1Gg01?QS3AQ1HO2S3BO1S3CQ2nQ3BQ1JQ3AQ1HQ2iQ2jO4O2S3DO2Q1SQ3Cg01@=S3EQ2dO1Q3DO3dg01@nS3FQ2?Q2?g01BJS3Gg01CRS3HQ2kQ2lQ2?Q2lQ2?Q2tQ2uQ2lQ2?Q2vQ2wQ2lQ2?Q2xQ2nQ2?f0O2S3IQ2yO4O4S3JO4Q2\Q32O4S3Kp,1FQ38p,2fcQ2\p,1mQ2]Q18O1O7O2i2A1tpB012AQ2SQ2Nf0O5Q1QQ1Hg01DYS3LQ1DQ2jO2S3MQ1Hg01E9S3NQ18Q2VQ2kQ2lQ2?Q2lQ2?Q2tQ2uQ2lQ2?Q2vQ2wQ2lQ2?Q2xQ2nQ2?Q2KQ1<f0O2S3OO2S3PQ2yO4O4O4Q2\Q32O4p,1FQ38p,2fcQ2\p,1mQ2]Q18O1O7O3i2B1zpB012BQ2UQ18Q2VQ2lQ2?Q2lQ2?Q2tQ2uQ2lQ2?Q2vQ2wQ2lQ2?Q2xQ2nQ2?Q2KQ1<Q3MO2S3QO2Q2yO4O4S3RO4S3SQ2\Q32O4S3Tp,1FQ38p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ13Q13Q13Q13Q2BQ13Q13Q13Q2BQ13Q2BQ2BQ13Q13Q13Q1;O1O1S3UO1O1O1S3VO1O1S3WO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3XQ2HQ2^Q3XO2O3S3Yg01FLS3Zg01G8S3[Q2FQ2fQ2gQ2HQ2fQ1kQ3WO1O2O3Q2FQ2fQ1WQ2HQ2fQ1kQ3UO1O2O3Q2FQ12Q2_O1S3\Q1kQ13Q13Q13Q13Q2BQ16O1O1O1O1O1O1S3]Q2HQ3\Q3]O2O3S3^O4S3_Q2jQ2kQ3Tp,1FQ2:Q2?g01GjS3`Q1<Q3QQ2KQ1<Q1WO2S3aO3S3bQ2KQ1<Q1kQ13Q13Q13Q13Q2BQ13Q13Q13Q13Q2BQ2YO1O1O1O1O1O1S3cO1S3dO1O1O1O1S3eO2S3fQ2KQ1<Q1kQ13Q13Q2BQ36O1O1O1O1S3gO2S3hn0100000020000S3ip,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q3YO2S3jO2Q1SQ3;Q3=Q18Q38O2Q3jO3dQ3?Q1SQ2:Q3@Q3YO1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ3_Q2jO4O2S3kO2Q1SQ3CQ3EQ3YO1Q3kO3dg01HWS3lQ2?Q3GQ3HQ2kQ3Tp,1Ff0p,2fcQ2\p,1mQ2]Q18O1O7O2pB0121S3mQ2:Q2?Q3`Q1<Q3Qg01J3S3nO3g01JXS3oQ1<Q38Q2QQ3\Q1<Q3^O3O3Q3oQ1<Q38Q2KQ1<Q2jO2S3pO3n0100000020101Q3ig01K=S3qQ3bQ37Q3eQ3gQ2jQ3\Q3^Q1^Q1HQ3eO2Q1^Q1HQ3gO2O9O4Q3bQ2:Q1^Q2:f0O2S3rQ1SQ2:Q3bf0O3S3sQ2:Q3sQ3NQ18Q2VQ2kQ3Tp,1FQ2:Q2?f1Q3fQ3hn0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2C4KsalpB112Cf1Q1SQ2:Q3bQ2;O3Q1^Q1HQ1WO2Q1SQ1HQ1WQ19Q1<Q3aO2S3tO3S3udS3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:g01L]S3wQ19Q1<Q3QO2S3xf0O2S3yQ2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q3wQ3xQ1WO2S3zQ2;O3g01M:S3{Q1HQ3xQ1HQ1SQ2:Q3wf0Q1WO2S3|Q2;O3pB012Bf0Q3Mg01MVS3}Q3Mg01O;S3~Q1DQ2jQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1Hg01PXS40Q1DQ2jO2S41Q1dQ1WQ1DO2S42Q1dQ1WQ2jO2S43Q1dQ1WQ3MO2S44pB1000pB1000S45Q1nQ1pQ1sQ1tQ1CQ1uO1Q10Q1uO1Q1yQ1HO1Q1zQ1HO1g01QIS46Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg01QmS47Q1HQ1WO2S48g01RPS49Q47Q1HQ2jO2S4:O4Q27O7Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ4:g01S7S4;g01S^Q1HQ47Q1HQ1lO2Q1<O3O4Q27O7O7Q29Q2<pB2124pB2125pB2126Q1gQ1hQ1WQ2jO2S4<Q1dQ2jQ1oO2O2f0pB2129pB212:pB212;i2D7__sat15pB212DS4=pB212<pB212=pB212>pB212?O3O2S4>O6Q1SQ2:Q3wQ3MQ1WO2S4?Q2;O3Q1HQ1HQ1gQ1SQ2:Q3wf1f0O2S4@Q2;O3Q1SQ1Hf2f1O3S4ApB1000S4BQ2=Q1SQ2:Q3wf2f1O2S4CQ2;O3S4DpB1000Q4DQ1SQ1Hf3f2O3S4EpB1000g01TAf1f0O2f1n2001000000120000000i2E1mpB012EpB0120S4FQ1HQ1HQ4BpB112EpB1120S4Gf0Q3MQ1Wf1O3S4HQ1SQ1HQ3MQ1WO3S4IQ1QQ2?g01TaS4Jp,2a0Q2AQ2EQ2FQ2EQ1WQ2HQ2EQ1WO2O3S4KO2O2Q2?Q1SQ2?f0p,2a0O3pB012@S4LQ1QQ1HQ1=Q1HQ1SQ2?Q3Op,2a0O3pB012BQ1QQ2?p,2a0Q4LQ1^Q2?p,2a0O2Q1SQ2?p,2a0p,2a0O3eQ2KQ1<Q1=O2S4Mg01V>p,2a0O1O6Q1KQ1=Q1WO2S4Ng01W^S4OQ1=O1S4PO6Q2Og01X?S4Qp,2a0Q2QQ2EQ1<Q4KO3O3S4Rg01XkS4Sp,2a0Q2EQ4KO3O6S4TQ1SQ2?Q4Rp,2a0Q2?eO3S4UQ2UQ18Q2VQ3Tp,1FQ3fp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ13Q2BQ2BQ13Q13Q13Q13Q13Q2WO1S4VO1O1O1O1O1O1O1O1S4WO1O1O1O1O1O1O1O1S4XQ2HQ2^Q4XO2O3S4YQ2eQ4QQ2FQ2fQ2gQ2HQ2fQ1kQ4WO1O2O3Q2FQ2fQ1kQ4VO1S4ZQ2HQ2fQ4ZO2O3Q4KO4S4[Q2jQ2kQ2lQ2?Q2lQ2?Q2tQ2uQ2lQ2?Q2vQ2wQ2lQ2?Q2xQ2|Q2yO4O4S4\O4Q2\Q32O4S4]p,1FQ2KQ1<Q1kQ13Q13Q2BQ3dO1O1O1O1O2S4^p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q4YO2S4_O2S4`Q1SQ3;Q3=Q18Q3fO2Q4_O3dQ3?Q1SQ2:Q3@Q4YO1Q3>O3dS4aQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ4[Q2jO4O2S4bO2Q1SQ3CQ3EQ4YO1Q4bO3dS4cQ3FQ2?Q2?Q3GQ3HQ2kQ3Kp,1FQ4^p,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Rp,2a0f0O5Q1QQ2?Q2@p,2a0Q2JO2Q2?Q1SQ2?f0Q2KQ1<Q2LQ1=Q2GO2S4dO2S4eO3pB012@Q1^Q2?Q4eO2Q1SQ2?Q4eQ4eO3eQ2OQ2Pp,2a0Q2RO3S4fQ2Tp,2a0Q2EQ2IO3O6Q1SQ2?Q4fQ4eQ2?eO3Q2UQ18Q2VQ4]p,1FQ4^p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ2BQ2BQ2BQ13Q2BQ2BQ2BQ13Q2`O1S4gO1O1O1O1O1O1O1O1S4hO1O1O1O1O1O1O1O1S4iQ2HQ2^Q4iO2O3S4jQ2eQ2PQ2FQ2fQ1kQ2BQ2BQ2BQ14O1O1S4kO1S4lO1S4mQ2HQ2fQ1kQ4hO1O2O3Q2FQ2fQ4ZQ2HQ2fQ1kQ4gO1O2O3Q2IO4S4nQ2jQ2kQ2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2oQ2nQ2?Q4eO2Q2mO4Q2pQ2qO4Q2rQ2sO4Q2uQ4\O4Q2\Q32O4p,1FQ2KQ1<Q1kQ13Q13Q13Q2BQ3cO1S4oO1O1O1O1S4pO2S4qp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q4jO2S4rO2Q1SQ3;Q3=Q18Q4^O2Q4rO3dQ3?Q1SQ2:Q3@Q4jO1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ4nQ2jO4O2S4sO2Q1SQ3CQ3EQ4jO1Q4sO3dQ3FQ2?Q2?Q3GQ3HQ2kQ2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2oQ3IQ2mO4Q2pQ2qO4Q2rQ2sO4S4tQ2uQ4\O4Q2\Q32O4p,1FQ4qp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4fQ4ef0O5Q1QQ1HQ3LQ1=Q2jO2S4uQ1HQ3NQ18Q2VQ2kQ2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2oQ3PQ2mO4Q2pQ2qO4Q2rQ2sO4Q2uQ4\O4Q2\Q32O4p,1FQ4qp,2fcQ2\p,1mQ2]Q18O1O7O3pB012BQ2UQ18Q2VQ2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2oQ2nQ2?Q2KQ1<Q4uO2S4vO2Q2mO4Q2pQ2qO4Q2rQ2sO4Q2uQ4\O4Q2\Q32O4S4wp,1FQ4qp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ2BQ13Q2BQ13Q2BQ2BQ13Q13Q2BQ2BQ2BQ2BQ13Q13Q13Q13Q13Q13Q2BQ13Q13Q4lO1O1S4xO1O1O1O1O1O1S4yO1O1O1O1O1S4zO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S4{Q2HQ2^Q4{O2O3S4|Q3Zg01ZJQ2FQ2fQ4mQ2HQ2fQ1kQ4zO1O2O3Q2FQ2fQ1WQ2HQ2fQ1kQ4yO1O2O3Q2FQ3\Q1kQ13Q13Q2BQ13Q2BQ2BQ13Q13Q2BQ4lO1O1O1O1O1O1O1O1O1O1S4}Q2HQ3\Q4}O2O3S4~O4S50Q2jQ2kQ4wp,1FQ2:Q2?g01[<S51Q3`Q1<Q4vQ3aO3O1S52Q2KQ1<Q1kQ13Q13Q2BQ2BQ13Q13Q2BQ33O1O1O1S53O1O1O1O1O1S54O2S55Q2KQ1<Q1kQ13Q13Q2BQ4oO1O1O1O1S56O2S57n0100000020000S58p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q4|O2S59O2Q1SQ3;Q3=Q18Q4qO2Q59O3dQ3?Q1SQ2:Q3@Q4|O1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ50Q2jO4O2S5:O2Q1SQ3CQ3EQ4|O1Q5:O3dQ3lQ2?Q3GQ3HQ2kQ4wp,1Ff0p,2fcQ2\p,1mQ2]Q18O1O7O2pB0121Q2:Q2?Q51Q3`Q1<Q4vQ3nO3O1Q3oQ1<Q4qQ2QQ3\Q1<Q4~O3O3Q3oQ1<Q4qQ3pO3n0100000020101Q58Q3qQ52Q4pQ54Q56Q2jQ3\Q4~Q1^Q1HQ54O2Q1^Q1HQ56O2O9O4Q52Q2:Q3rQ1SQ2:Q52f0O3S5;Q2:Q5;Q3NQ18Q2VQ2kQ4wp,1FQ2:Q2?f1Q55Q57n0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2F4KdalpB112Ff1Q1SQ2:Q52Q2;O3Q3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:Q51Q3wQ19Q1<Q4vO2S5<f0O2O1S5=Q2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q51Q3wQ5<Q1WO2O1S5>Q2;O3Q3{Q1HQ5<Q1HQ1SQ2:Q51Q3|O1S5?Q2;O3pB012Bf0Q4uQ3}Q4uQ3~Q1=Q2jQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ40Q1=Q2jO2S5@Q1dQ1WQ1=O2S5AQ43Q1dQ1WQ4uO2pB1000pB1000S5BQ4=i2G7__sat16pB212GpB212<pB212=pB212>pB212?O3O2S5CO6Q1SQ2:Q51Q3wQ4uQ1WO2S5DO1S5EQ2;O3S5Fg01[ZS5GQ5FQ1SQ2:Q5DQ3>O3S5HpB1000Q5HQ5FpB1000g01\5Q5DO1f0O4Q5HQ1HQ1HQ1gQ1SQ2:Q4@Q3>O3g01\VS5IQ4AO1pB1000S5JQ5IQ2=O1Q1SQ2:Q4CQ3>O3S5KpB1000Q5KQ5IQ4EO1pB1000g01\of1f0O2f1n2001000000120000000pB0121pB0122S5LQ1HQ1HQ5JpB1121pB1122S5Mf0Q4uQ1Wf1O3S5NQ5IQ1SQ1HQ4uQ1WO3S5OO1g01]Pp,1mfKQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4Q4vp,2a6p,2a7p,2t3g01^oS5PQ1EQ1gQ1PQ18p,1mQ1=fKO4S5QQ1gQ2>p,3srcfKQ1@Q1WO1O3S5RQ1gQ1FQ1gQ1NQ1OO2S5SO2S5TO2S5UO2fIQ5PQ5QQ5UfEQ5PQ5RQ5TfDQ5PQ1FQ5SfHQ5PQ1NQ1OQ2?g01_JQ1MQ19Q1<f0O2O2Q1^Q39Q17O1p,1mf1O1O2pB0000pB0122S5VfFO4O4O4O4O4S5WQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ41Q45Q1nQ1pQ1sQ1tp-0p-0p-0p-0p-0Q1HQ1CQ1uO1Q10Q1uO1Q1xQ1Hf1O2S5XQ1zQ1HO1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20Q46Q1|Q1HO1Q1}Q1~Q1~Q20g01`bS5YQ1|Q1HO1Q1}Q1~Q1~Q20f3O6Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q5YQ1|Q1HO1Q1}Q1~Q1~Q20f4O6Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q5YQ1|Q1HO1Q1}Q1~Q1~Q20f5O6Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q5YQ1|Q1HO1Q1}Q1~Q1~Q20f6O6Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ48Q4;Q26O4Q27O7S5ZQ5YQ1|Q1HO1Q1}Q1~Q1~Q20f7O6O7O7O7O7O7S5[Q28Q1~O1Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ48Q4;Q48O4Q27O7S5\Q5ZO7O8Q29Q2<pB2124pB2125pB2126pB0127i2H4__p1pB012Hi2I4__p2pB012Ii2J4__p3pB012Ji2K4__p4pB012Ki2L4__p5pB012Lp-0p-0p-0p-0p-0Q1HQ1gf1Q1gf2Q1gf3Q1gf4Q1gQ1dQ1Wf0O2f5O2O2O2O2O2Q1gQ1dQ1WQ1WO2S5]Q1dQ1Wf1O2S5^O2pB1000pB1127pB112HpB112IpB112JpB112KpB112Lf0Q1hQ1AQ1oO2S5_Q1dQ1LQ1oO2S5`Q5AQ1dQ1KQ1DQ1AO2Q1oO2S5aQ42Q1Ap,2ABO7pB2129pB212:pB212;S5bpB212DS5cpB212<pB212=pB212>pB212?Q1QQ1HQ1DQ1HQ1SQ2?p,2a1Q3OO3pB012Bg01aFS5dQ2?Q2KQ1<Q1DO2p,2a1g01abS5ep,2a1O1O4Q1KQ1DQ1WO2S5fQ4OQ1DO1O6S5gQ1QQ1HQ1AQ1HQ1SQ2?p,2a2Q3OO3pB012BQ5dQ2?Q2KQ1<Q1AO2p,2a2Q5ep,2a2O1O4g01cGS5hQ1AQ1WO2S5ig01cdQ1AO1O6S5jQ1QQ1HQ1=Q1HQ1SQ2?p,2a0Q3OO3pB012BQ5dQ2?Q4Mp,2a0Q5ep,2a0O1O4Q4NQ4PO6S5kOCpB212Fi2M1HpB212MpB212FpB212FpB212FpB212MpB012FQ1SQ2:Q52Q3>O3Q3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:Q5=Q3>O3pB012Bf1Q1Wf0O6Q1SQ2:Q5>Q3>O3Q3{Q1HQ5<Q1HQ1SQ2:Q5?Q3>O3pB012Bf0Q4uQ5CO6Q1SQ2:Q5EQ3>O3S5lQ5GQ5lQ1SQ2:Q5DQ2;O3S5mpB1000Q5mQ5lpB1000g01dEQ5DO1f0O4Q5mQ4FQ4GQ5NQ5Og01dgp,1mfKQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4Q4vp,2a6p,2a7p,2t3Q5WQ1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ5@Q5BQ5cpB212GpB212<pB212=pB212>pB212?Q5gQ5jQ5kOCpB212FpB212MpB212FpB212FpB212FpB212MpB012Fn0112@01020101f0O1pB212FpB212@OBQ4dg01fFS5nQ1=O1O6OBi2N3sfEpB212NOBpB212NpB212CpB212MpB212CpB212CpB212MpB012CQ1SQ2:Q3bQ3>O3Q3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:Q3yQ3>O3pB012Bf1Q1Wf0O6Q1SQ2:Q3zQ3>O3Q3{Q1HQ3xQ1HQ1SQ2:Q3|Q3>O3pB012Bf0Q3MQ4>O6Q1SQ2:Q4?Q3>O3Q5LQ5MQ4HQ5IQ4IO1Q2UQ18Q2VQ3Tp,1FQ3hp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q13Q2BQ2BQ13Q13Q2BQ2BQ2BQ13Q13Q13Q13Q13Q2BQ2BQ1;O1O1O1O1S5oO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S5pQ2HQ2^Q5pO2O3S5qQ3ZQ3[Q2FQ2fQ1kQ2DO1Q2HQ2fQ1kQ5oO1O2O3Q2FQ2fQ1WQ2HQ2fQ1kQ1:O1O2O3S5rQ2FQ3\Q1kQ4xO1S5sQ2HQ3\Q5sO2O3S5tO4S5uQ2jQ2kQ3Tp,1FQ2:Q2?Q3`Q1<p,2a2Q3aO3S5vQ2KQ1<Q1kQ13Q13Q13Q13Q53O1S5wO1O1O1O1S5xO2S5yQ2KQ1<Q1kQ13Q13Q13Q2BQ35O1S5zO1O1O1O1S5{O2S5|n0100000020000S5}p,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q5qO2S5~O2Q1SQ3;Q3=Q18Q3hO2Q5~O3dQ3?Q1SQ2:Q3@Q5qO1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ5uQ2jO4O2S60O2Q1SQ3CQ3EQ5qO1Q60O3dQ3lQ3mQ2:Q2?Q3`Q1<p,2a2Q3nO3Q3oQ1<Q3hQ2QQ3\Q1<Q5tO3O3Q3oQ1<Q3hQ3pO3n0100000020101Q5}Q3qQ5vQ3gQ5xQ5{Q2jQ3\Q5tQ1^Q1HQ5xO2Q1^Q1HQ5{O2O9O4Q5vQ2:Q3rQ1SQ2:Q5vf0O3S61Q2:Q61Q3NQ18Q2VQ2kQ3Tp,1FQ2:Q2?f1Q5yQ5|n0100000020000p,2fcQ2\p,1mQ2]Q18O1O7O3i2O2K0pB112Of1Q1SQ2:Q5vQ2;O3Q3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:Q3wQ1Af0O2S62Q2;O3pB012Bf1Q1Wf0O6Q1SQ2:Q3wQ1AQ1WO2S63Q2;O3Q4FQ4Gf0Q1AQ1Wf1O3S64Q1SQ1HQ1AQ1WO3S65Q4TQ4UQ2UQ18Q2VQ3Tp,1FQ5yp,2fcQ2\p,1mQ2]Q18O1Q4YQ4[Q2jQ2kQ4]p,1FQ2KQ1<Q1kQ13Q13Q2BQ5wO1O1O1O1O2S66p,2fcQ2\p,1mQ2]Q18O1O7Q4`Q1SQ3;Q3=Q18Q5yO2Q4_O3dQ4aQ4cQ3FQ2?Q2?Q3GQ3HQ2kQ3Kp,1FQ66p,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Rp,2a0f0O5g01g_p,1mfHQ1Wp,2a1p,2a2p,2a0p,2t0p,2t1p,2t2p,2a4p,2a5p,2a6p,2a7p,2t3Q5PQ1EQ1gQ1PQ18p,1mQ1=fHO4S67Q1gQ2>p,3srcfHQ1@Q1WO1O3S68Q5TO2S69O2fFQ5PQ67Q69fBQ5PQ68Q5TfAQ5PQ1FQ5SfEQ5PQ1NQ1OQ5VfCO4O4O4O4O4Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ5bpB212<pB212=pB212>pB212?Q5gQ5jQ5kOCOBpB212NpB212OpB212MpB212OpB212MpB012OQ1SQ2:Q5vQ3>O3Q3vQ3uQ1QQ1HQ3tQ1HQ1SQ2:Q62Q3>O3pB012Bf1Q1Wf0O6Q1SQ2:Q63Q3>O3Q5LQ5MQ64Q5IQ65O1Q1QQ2?Q4Jp,2a1Q2AQ2EQ2FQ2EQ1kQ14O1Q2HQ2EQ1kQ14O1O2O3S6:O2S6;O2Q2?Q1SQ2?f0Q2KQ1<Q1KQ1DQ1kQ14O1O2S6<O2S6=O3pB012@Q1^Q2?Q6=O2Q1SQ2?Q6=Q6=O3eQ2OQ4Qp,2a1Q2QQ2EQ1<Q6:O3S6>O3S6?Q4Sp,2a1Q2EQ6:O3O6Q1SQ2?Q6?Q6=Q2?eO3Q2UQ18Q2VQ3Tp,1FQ5|p,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q13Q2BQ2BQ2BQ13Q13Q13Q13Q2BQ2BQ4VO1O1S6@O1O1O1O1O1O1O1O1S6AO1O1O1O1O1O1O1O1S6BQ2HQ2^Q6BO2O3S6CQ2eQ4QQ2FQ2fQ1kQ13Q4kO1O1Q2HQ2fQ1kQ6AO1O2O3Q2FQ2fQ2hQ2HQ2fQ1kQ6@O1O2O3Q6:O4S6DQ2jQ2kQ2lQ2?Q3SQ2\Q2lQ2?Q2zQ2{Q2lQ2?Q2}Q2~Q2lQ2?Q30Q2nQ2?Q6=O2Q31O4O4O4S6EO4S6Fp,1FQ2KQ1<Q1kQ13Q13Q2BQ5zO1O1O1O1O2S6Gp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q6CO2S6HO2Q1SQ3;Q3=Q18Q5|O2Q6HO3dQ3?Q1SQ2:Q3@Q6CO1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ6DQ2jO4O2S6IO2Q1SQ3CQ3EQ6CO1Q6IO3dQ3FQ2?Q2?Q3GQ3HQ2kQ2lQ2?Q3SQ2\Q2lQ2?Q2zQ2{Q2lQ2?Q2}Q2~Q2lQ2?Q30Q3IQ31O4O4O4O4p,1FQ6Gp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ6?Q6=f0O5Q1QQ2?Q4JQ3nQ6;O2Q2?Q1SQ2?f0Q2KQ1<Q1kQ14O1O2S6JO3pB012@S6KQ1QQ2?Q2KQ1<Q1KQ1WQ6;O2O2Q6KQ1^Q2?Q6JO2Q1SQ2?Q6JQ6JO3eQ2KQ1<Q1KQ3tQ6;O2O2g01i>Q1WQ6;O2O6Q2OQ4QQ3nQ6>O3S6LQ4SQ3nQ2EQ6:O3O6Q1SQ2?Q6LQ6JQ2?eO3Q2UQ18Q2VQ6Fp,1FQ6Gp,2fcQ2\p,1mQ2]Q18O1Q2FQ2^Q1kQ2BQ2BQ13Q13Q2BQ13Q13Q2BQ2BQ3VO1O1S6MO1O1O1O1O1O1O1O1S6NQ2HQ2^Q6NO2O3S6OQ2eQ4QQ2FQ2fQ4mQ2HQ2fQ1kQ6MO1O2O3Q5rQ6:O4S6PQ2jQ2kQ2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2lQ2?Q2oQ2nQ2?Q6JO2Q2mO4Q2pQ2qO4Q2rQ2sO4S6QQ2uQ3RO4Q2\Q6EO4S6Rp,1FQ2KQ1<Q1kQ13Q13Q13Q13Q2BQ34O1O1S6SO1O1O1O1O2S6Tp,2fcQ2\p,1mQ2]Q18O1O7Q1^Q3;Q2nQ3:Q6OO2S6UO2Q1SQ3;Q3=Q18Q6GO2Q6UO3dQ3?Q1SQ2:Q3@Q6OO1Q3>O3dQ1^Q3CQ2nQ3BQ1JQ3AQ1HQ6PQ2jO4O2S6VO2Q1SQ3CQ3EQ6OO1Q6VO3dQ3FQ2?Q2?Q3GQ3HQ2kQ2lQ2?Q2lQ2?Q4tQ2uQ3RO4Q2\Q6EO4p,1FQ6Tp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ6LQ6Jf0O5Q4TQ4UQ2UQ18Q2VQ6Rp,1FQ6Tp,2fcQ2\p,1mQ2]Q18O1Q4YQ4[Q2jQ2kQ2lQ2?Q2lQ2?Q6QQ2uQ4\O4Q2\Q6EO4p,1FQ2KQ1<Q1kQ13Q13Q2BQ6SO1O1O1O1O2S6Wp,2fcQ2\p,1mQ2]Q18O1O7Q4`Q1SQ3;Q3=Q18Q6TO2Q4_O3dQ4aQ4cQ3FQ2?Q2?Q3GQ3HQ2kQ2lQ2?Q2lQ2?Q6QQ2uQ3JO4Q2\Q6EO4p,1FQ6Wp,2fcQ2\p,1mQ2]Q18O1O7O2pB012AQ4Rp,2a0f0O5g01jbQ1Bp,1mfJQ1Wp,2a1p,2a2p,2a0Q6=p,2t0p,2t1p,2t2p,2a6p,2a7p,2t3g01lAS6XQ1HQ1RQ1@Q1@Q5iQ1AQ1^Q1HQ1RpB1000Q1@O2Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ1nQ1pQ1sQ1tQ1HQ1CQ1uO1Q10Q1uO1Q5XQ1zQ1HO1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg01l^Q1HQ26Q48O3Q25Q26O4Q27O7Q29Q2<pB2124pB2125pB2126pB0127Q1HQ1SQ1HQ5hf0Q1WO2f0O3pB1127f0Q1AO1pB2129pB212:pB212;pB212<pB212=pB212>pB212?O8Q5PQ1EQ1gQ1PQ18p,1mQ1=fJO4S6YQ1gQ2>p,3srcfJQ1@Q1WO1O3S6ZQ5TO2S6[O2fHQ5PQ6YQ6[fDQ5PQ6ZQ5TfCQ5PQ1FQ5SfGQ5PQ1NQ1OQ5VfEO4O4O4O4O4Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ41Q45Q1nQ1pQ1sQ1tg01mAQ1DQ2jO2Q5IQ1SQ1HQ2jQ1WO3O1Q1SQ1HQ1DQ1Kg01mbQ2jg01n?Q1DQ2jO2O2Q3MO2O3pB1000g01n\Q1DQ2jQ1^g01oCg01oiO2Q4<eO3Q1gQ44Q1hQ3MQ2jO2O2g020Og020kQ1DQ2jO2S6\eQ6\p-0p-0p-0p-0p-0Q1HQ1CQ1uO1Q10Q1uO1Q5XQ1zQ1HO1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20g022IQ1|Q1HO1Q1}Q1~Q1~Q20Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ26Q25Q48O4Q27O7O6Q28Q1~O1Q1{Q1|Q1HO1Q1}Q1~Q1~Q20Q5[Q28Q1~O1Q46Q1|Q1HO1Q1}Q1~Q1~Q20Q5\Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1HQ48Q49Q26O4Q27O7O7O8O8Q29Q2<pB2124pB2125pB2126pB0127pB012HpB012IpB012JpB012KpB012Lp-0p-0p-0p-0p-0Q1HQ1SQ1Hf0Q1WO3g022mpB1000Q1gf2Q1gf3Q1gf4Q1gf5Q1gQ5^f6O2O2O2O2O2Q1gQ5]Q1hQ1Wf2O2O2pB1000pB1000pB1127pB112HpB112IpB112JpB112KpB112Lf0Q5_Q5`Q5AQ5aQ42Q1Af>p,2ABO8pB2129Q1gQ5]Q1iO2ei2P2H1pB212Pi2Q2H0pB212QpB212MpB212:pB212;pB212DpB212<pB212=pB212>pB212?Q5gQ5jQ5kQ6XQ1HQ2?Q2KQ1<O1S6]Q6]Q6<Q1KQ5fQ1kQ14O1O2Q1^Q1HQ2?pB1000Q6]O2Q1bQ1aQ1cQ1eQ1fQ1jQ1XQ1HQ1nQ1pQ1sQ1tQ1HQ1CQ1uO1Q10Q1uO1Q5XQ1zQ1HO1Q21Q1|Q1HO1Q1}Q1~Q1~Q20Q22Q1Hg023JS6^Q1HQ26Q47Q1HQ1kQ14O1O2S6_O3Q25Q6^Q1HQ6^Q1HQ26Q48O3Q6_O3O4Q27O7Q29Q2<pB2124pB2125pB2126pB0127Q1HQ1SQ1HQ1Kf0Q1kQ14O1O2Q1KQ1Kf0Q1WO2Q1kQ14O1O2O3pB1127f0Q1DO1pB2129pB212:pB212;pB212<pB212=pB212>pB212?O8OEOBpB212NOBpB212NOBpB212NpB212OpB212MpB212OpB212MpB012On0112@01020101f0O1pB212OpB212@OBpB212CpB212MpB212CpB212CpB212MpB012Cn0112@01020101f0O1pB212CpB212@OBQ2MQ5nQ1DO1O6OBpB212Ni2R2CPpB212Ri2S3DSTpB212Si2T2WMpB212Ti2U2MUpB212Ui2V2MIpB012Vi2W3SRCpB012Wi2X4DST0pB012Xi2Y4junkpB012Yo").
Qed.
End Proofs.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at bsegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells bsegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv bsegs m ->
  evt bsegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xb74fc) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  eapply memcpy_body; try eassumption.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R. cbn. lia.
Qed.
