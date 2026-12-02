(*                      (claim AU_A23): the pure facts the AU arm-23 proof composes with (    local copies, each cited):
   the note's line "inf_copy rc=%d\n" (dsl.c fa6ddf48 op_inf_copy; ZArmsGen.op_inf_copy l.765 writes
   s"inf_copy rc=" ++ sdecZ rc ++ nl) against the pin's format at AddrAU.d___str__67 (this seat's U_A23_proof.v
   copy_line_lenO / copy_line_bytesO;          's AU_A21_lib l.89-117 for the shape), and the note's one int argument in
   a2 as dsl_note reads it (         's AU_A14_proof l.760 args3_staticA, one argument). The note's D-state step and the
   arm frames are AU_A21_lib's (vnote_dA_mf, vnote_dA_dinv, arm_frame_mfA1 / 2), Required by the proof, not copied. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

(** the note's format (the pin's 15 bytes + NUL at AddrAU.d___str__67) and line (ZArmsGen.op_inf_copy l.765) *)
Definition FMT_inf_copy_rcA : list Z := str "inf_copy rc=%d" ++ [10; 0].
Definition copy_line_r2A (rc : Z) : list Z := s"inf_copy rc=" ++ sdecZ rc ++ nl.

Lemma line_inf_copy_rcA : forall rc, -2^31 <= rc < 2^31 ->
  renders FMT_inf_copy_rcA [PA_i rc] (copy_line_r2A rc).
Proof. intros rc R. unfold FMT_inf_copy_rcA, copy_line_r2A, nl. pp_line. Qed.

(** U_A23_proof.v copy_line_lenO / copy_line_bytesO at the AU line *)
Lemma copy_line_r2A_len : forall rc, 1 <= zlength (copy_line_r2A rc) <= 239.
Proof.
  intros rc. unfold copy_line_r2A, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (AU_A21_lib.sdecZ_lengthA rc) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma copy_line_r2A_bytes : forall rc, Forall (fun ch => 0 <= ch < 256) (copy_line_r2A rc).
Proof.
  intros. unfold copy_line_r2A, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the format is PenvA's row at AddrAU.d___str__67 *)
Lemma fmt_static_inf_copyA :
  note_siteA_r2.fmt_staticA AddrAU.d___str__67 FMT_inf_copy_rcA = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp_calls_inf_copyA : forall rc, fp_calls (List.length FMT_inf_copy_rcA) FMT_inf_copy_rcA [PA_i rc] = [].
Proof. intros rc. vm_compute. reflexivity. Qed.

(** the note's one int argument in a2 as dsl_note reads it (AU_A14_proof args3_staticA, one argument) *)
Lemma args1_staticA : forall (a : Z) (x13 x14 x15 x16 x17 : word), -2^31 <= a < 2^31 ->
  note_siteA_r2.args_staticA ([wz a; x13; x14; x15; x16; x17] ++ []) [PA_i a].
Proof.
  intros a x13 x14 x15 x16 x17 Ha. cbn [note_siteA_r2.args_staticA app note_siteA_r2.arg_staticA].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  assert (M : forall x, (x mod 18446744073709551616) mod 2^32 = x mod 2^32) by (intros x; Z.div_mod_to_equations; lia).
  rewrite !M. repeat split; lia.
Qed.
