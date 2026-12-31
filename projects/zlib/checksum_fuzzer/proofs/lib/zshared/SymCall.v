(* SymCall.v (shared walk): a call from a shared walk into another function with a shared walk.
   A shared lemma states its entry pc as [Z_to_bv 64 (a + 0x0)], since each code address in it is base + offset.  A
   caller's walk reaches the callee at [Z_to_bv 64 a], or, after a jalr through a pointer cell (PoisonShadow's call
   of REAL(memset)), at [ret_pc (Z_to_bv 64 a)]; the callee's code hypothesis gives that [a] is even and in range.
   [call_entry CA] turns either form into the lemma's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma evtF_pc0 : forall segs RNG (Q : machine_state -> Prop) R F t fc rv m ro,
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + 0)) fc rv m ro) -> evtF segs RNG Q (MS R F (Z_to_bv 64 t) fc rv m ro).
Proof. intros segs RNG Q R F t fc rv m ro H. rewrite Z.add_0_r in H. exact H. Qed.

Lemma evtF_call_entry : forall segs RNG (Q : machine_state -> Prop) R F t bs fc rv m ro,
  code_at segs t bs ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + 0)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (ret_pc (Z_to_bv 64 t)) fc rv m ro).
Proof.
  intros segs RNG Q R F t bs fc rv m ro C H. destruct C as (C0 & C1 & C2 & _).
  rewrite ret_pc_even by (pose proof (Zle_0_nat (length bs)); lia).
  rewrite Z.add_0_r in H. exact H.
Qed.

Ltac call_entry CA := first [ eapply evtF_call_entry; [exact CA |] | apply evtF_pc0 ].
