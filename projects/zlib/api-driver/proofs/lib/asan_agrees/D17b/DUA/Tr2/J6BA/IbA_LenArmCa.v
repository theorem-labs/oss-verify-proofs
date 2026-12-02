(* ZIB_A, arm group LEN closed (g-residue,           ): LEN's whole arm on the dsl ASan image with no open statement:
   IbA_LenFastCasea.len_arm_ifbA with its IFB hypothesis discharged by        's proof of the back-mode inflate_fast
   contract (       , J6BA/Ifbspec.inflate_fast_bk_spec6a_ok, against IfBkSpec6a          as stated). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbFp6a IfBkSpec6a IbA_LenInva IbA_LenFastCasea.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Ifbspec.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis WN32 : bc_WN v = 32768.

  (** LEN's whole arm on the ASan image *)
  Theorem len_arm_closedA : len_arm_stmtA v RNG.
  Proof using C FP WN32. exact (len_arm_ifbA v C RNG FP WN32 (Ifbspec.inflate_fast_bk_spec6a_ok RNG)). Qed.
End Arm.
End FXG.
