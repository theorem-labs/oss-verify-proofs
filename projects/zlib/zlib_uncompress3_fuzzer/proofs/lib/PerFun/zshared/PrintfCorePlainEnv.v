(* SPDX-License-Identifier: MIT *)
(** What the plain and the UBSan build give the shared walk of printf_core (PrintfCoreWhole.v). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  MemAnd3More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes MemAnd3More.Exec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Printf_piecesAnd4More.
Import Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
Import StepFAndExecF.ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymPlainAnd3More
  AD_main_C_generalAnd6More.
Import SymPlainAnd3More.SymPlain AD_main_C_generalAnd6More.TreeEq.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require printf_core_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit_general
  BothRuntimeState_general2And3More.
Import ListNotations.
Import ITree.
Open Scope Z_scope.
Open Scope mspec_scope.

(** The record of the shared walk of printf_core for a build without shadow memory: the monadic goal [implM], which
    ignores the footprint, shadow facts that always hold, the lowest stack bound [klo] and the address [split] between
    the constant strings and the writable data. *)
Definition plain_env (segs : list Segment) (St : Type) (klo split : Z) : PrintfCoreKit_general.PCore_3.p2env segs St.
Proof.
  refine {|
    PrintfCoreKit_general.PCore_3.p2_implAM := fun (A : Type) (_ : footprint) (c : StdioAnd5More.Monad.M St A) s Q ms =>
      StdioAnd5More.Monad.implM
      segs c s Q
      ms;
    PrintfCoreKit_general.PCore_3.p2_rclean := fun _ _ => True;
    PrintfCoreKit_general.PCore_3.p2_shclean := fun _ _ _ _ _ => True;
    PrintfCoreKit_general.PCore_3.p2_khi := klo;
    PrintfCoreKit_general.PCore_3.p2_split := split |}.
  - intros A RNG a s Q ms H. apply implM_ret. eapply evtF_evt. exact H.
  - intros A RNG s Q ms. apply implM_unr.
Defined.

(** One region that holds every address; its shadow range is empty. *)
Definition big : region := mkRegion 0 (2^64) 0 0.
Lemma big_in : forall a n, 0 <= a -> a + n <= 2^64 ->
  BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.inreg big a n.
Proof. intros a n H1 H2. split; [exact H1 | exact H2]. Qed.
Lemma big_rrng : BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.rrng allF big.
Proof. apply rng_allF; unfold big; cbn [r_rlo r_rhi]; vm_compute; discriminate. Qed.
