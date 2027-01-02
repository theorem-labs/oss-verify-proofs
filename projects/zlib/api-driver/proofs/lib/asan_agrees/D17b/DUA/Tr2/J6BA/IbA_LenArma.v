(* ZIB_A, arm group LEN (g-residue,           ): LEN's arm on the dsl ASan image with its distance half bound
   (       's IbA_Dista.dist_armA,             ): IbA_LenInva.len_arm_invA with DIST discharged, so the one Section
   hypothesis left is the fast case (len_fast_case_stmtA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbFp6a IbA_LenSa IbA_Dista IbA_LenInva.
(*          (lead's GLOBAL REDEFINITIONS ruling, class-B step): this text's own flag, the value it inherited *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis FAST : len_fast_case_stmtA v RNG.

  Theorem len_armA : len_arm_stmtA v RNG.
  Proof using C FP WN32 FAST. exact (len_arm_invA v RNG C FP WN32 FAST (dist_armA v C RNG FP)). Qed.
End Arm.
End FXG.
