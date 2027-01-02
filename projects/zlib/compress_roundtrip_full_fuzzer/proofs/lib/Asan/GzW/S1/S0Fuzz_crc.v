(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 26ca3849313af90cdbad9f9f02370932 *)
                                                  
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
  Asan.GzW.S1.S0Fuzz_code Asan.GzW.S1.S0FuzzIface ubsan_halts.GzW.S1.FuzzCrcLib Asan.GzW.S1.S0Fuzz_crcA
  Asan.GzW.S1.S0Fuzz_crcB Asan.GzW.S1.S0Fuzz_crcC Asan.GzW.S1.S0Fuzz_crcD.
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section BODY.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.


  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  (* [comment removed for export] *)


  (* [comment removed for export] *)

End BODY.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

(* [comment removed for export] *)
Definition m9 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m
    (Z_to_bv 64 (usp - 8)) (W8 (getr regs 8)))
    (Z_to_bv 64 (usp - 16)) (W8 (getr regs 9)))
    (Z_to_bv 64 (usp - 24)) (W8 (getr regs 18)))
    (Z_to_bv 64 (usp - 32)) (W8 (getr regs 19)))
    (Z_to_bv 64 (usp - 40)) (W8 (getr regs 20)))
    (Z_to_bv 64 (usp - 48)) (W8 (getr regs 21)))
    (Z_to_bv 64 (usp - 56)) (W8 (getr regs 22)))
    (Z_to_bv 64 (usp - 64)) (W8 (getr regs 23)))
    (Z_to_bv 64 (usp - 72)) (W8 (getr regs 24)).

(* [comment removed for export] *)

Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).

Lemma m9_grows : forall m usp regs, mem_grows m (m9 m usp regs).
Proof. intros. unfold m9. grows. Qed.

Lemma m9_frame : forall m usp regs, 80 <= usp < two64 ->
  frame_mod m (m9 m usp regs) [(Z_to_bv 64 (usp - 80), 80%Z)].
Proof.
  intros m usp regs Husp. unfold m9.
  repeat (eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ]).
  apply frame_mod_refl.
Qed.


Section TOP.
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  (* [comment removed for export] *)
  Ltac sdz F D aa oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := aa);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; reflexivity
      | oktac ]
    | step_simpl ].

  (* [comment removed for export] *)
  Ltac ldz F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  Definition PK : list reg := [1; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.


  (* [comment removed for export] *)
  Definition EK : list reg := [1; 3; 4; 25; 26; 27]%bv.

End TOP.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.


(* [comment removed for export] *)

(* [comment removed for export] *)

End GFX.
