(* SymRet2.v (shared walk): SymRet.ret_norm for any goal, not only an evtF one.  In a monadic walk
   (F_apopulate's implS) the return pc after a callee's lemma is [ret_pc (Z_to_bv 64 (base + k))] inside the
   machine state of an implS goal, where SymRet.ret_norm (evtF only) has no match.  [ret_norm2] rewrites that pc
   with [ret_pc_code]: [base] is even and its code is in range by its code hypothesis, k is a literal (even,
   inside the code).  Kept apart from SymRet.v, so that a file that needs only SymRet.ret_norm does not load it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymRet.
Import OffsetPairAnd3More.CodeAt SymRet.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma ret_pc_code : forall segs t bs k,
  code_at segs t bs -> 0 <= k <= Z.of_nat (length bs) -> k mod 2 = 0 ->
  ret_pc (Z_to_bv 64 (t + k)) = Z_to_bv 64 (t + k).
Proof.
  intros segs t bs k C Hk He. destruct C as (C0 & C1 & C2 & _).
  apply ret_pc_even; [Stdlib.micromega.Lia.lia | ].
  rewrite Z.add_mod by Stdlib.micromega.Lia.lia. rewrite C2, He. reflexivity.
Qed.

Ltac ret_norm2 :=
  first
  [ ret_norm
  | lazymatch goal with
    | |- context [ret_pc (Z_to_bv 64 (?t + ?k))] =>
      lazymatch goal with CA : code_at _ t _ |- _ =>
        rewrite (ret_pc_code _ t _ k CA);
        [ | split; vm_compute; let H := fresh in intro H; discriminate H
          | reflexivity ]
      end
    end ].
