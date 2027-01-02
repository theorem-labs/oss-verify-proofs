(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 f2134aa24325bdf701350e2d5521a5bc *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.PropExec
  ubsan_halts.GzW.S1.CatExec ubsan_halts.GzW.S1.CatSim ubsan_halts.GzW.S1.SeqExec ubsan_halts.GzW.S1.StepTac
  ubsan_halts.GzW.S1.Hoare ubsan_halts.GzW.S1.WalkTac ubsan_halts.GzW.S1.StoreOk ubsan_halts.GzW.S1.Frame
  ubsan_halts.GzW.S1.RefMemcpyLib ubsan_halts.GzW.S1.AgentLib ubsan_halts.GzW.S1.SumWalkTac ubsan_halts.GzW.S1.FuzzLib
  ubsan_halts.GzW.S1.FuzzZ ubsan_halts.GzW.S1.FuzzCk ubsan_halts.GzW.S1.FuzzMem Asan.GzW.S1.S0FuzzBase
  Asan.GzW.S1.S0Fuzz_code ubsan_halts.GzW.S1.FuzzCrcLib Asan.GzW.S1.S0Fuzz_crcA Asan.GzW.S1.S0Fuzz_crcB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.LiaFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.cks.CkTables
  ubsan_halts.GzW.S1.cks.CkModel ubsan_halts.GzW.S1.cks.CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.

Section CRCD.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.


  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].


  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition BK (regs r : bvmap 5 word) (c a n : Z) : Prop :=
    getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
    /\ getr r 6 = Z_to_bv 64 (n / 20) /\ getr r 13 = Z_to_bv 64 (n / 20 * -20) /\ getr r 16 = Z_to_bv 64 1
    /\ getr r 15 = Z_to_bv 64 (-20) /\ lkeeps KB regs r.


  (* [comment removed for export] *)

  (* [comment removed for export] *)
End CRCD.
End GFX.
