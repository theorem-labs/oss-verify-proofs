(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymRet.v, SHA-256
   a12e216fe52ab77ade4df6e547c8ea3c32fbaca42ee3efaf43ba96e06b8b76f0; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymRet.v,
   SHA-256 391214d695e9d013abca130aeebcc6b63a5bf53c96751c69f45014c8f27985d4; with the module paths of this target. *)
(* SymRet.v (shared walk): the return from a call in a shared walk of several functions.
   After a callee's lemma, callp turns the pc [ret_pc (Z_to_bv 64 n)] into [Z_to_bv 64 n] by ret_pc_even, with
   [n mod 2 = 0] by reflexivity; in a shared walk n is [base + k] and that fails, so the pc stays
   [ret_pc (Z_to_bv 64 (base + k))].  [ret_norm] removes ret_pc there: [base] is even by its code hypothesis, k is
   a literal (even, inside the code). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
Import OffsetPairAnd3More.CodeAt.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma evtF_ret_code : forall segs RNG (Q : machine_state -> Prop) R F t bs k fc rv m ro,
  code_at segs t bs -> 0 <= k <= Z.of_nat (length bs) -> k mod 2 = 0 ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + k)) fc rv m ro) ->
  evtF segs RNG Q (MS R F (ret_pc (Z_to_bv 64 (t + k))) fc rv m ro).
Proof.
  intros segs RNG Q R F t bs k fc rv m ro C Hk He H. destruct C as (C0 & C1 & C2 & _).
  rewrite ret_pc_even; [exact H | Stdlib.micromega.Lia.lia | ].
  rewrite Z.add_mod by Stdlib.micromega.Lia.lia. rewrite C2, He. reflexivity.
Qed.

(** A jalr to a function's base itself (a REAL(f) pointer that is the base of a function walked inline). *)
Lemma evtF_ret_code0 : forall segs RNG (Q : machine_state -> Prop) R F t bs fc rv m ro,
  code_at segs t bs ->
  evtF segs RNG Q (MS R F (Z_to_bv 64 t) fc rv m ro) ->
  evtF segs RNG Q (MS R F (ret_pc (Z_to_bv 64 t)) fc rv m ro).
Proof.
  intros segs RNG Q R F t bs fc rv m ro C H. destruct C as (C0 & C1 & C2 & _).
  rewrite ret_pc_even; [exact H | Stdlib.micromega.Lia.lia | exact C2].
Qed.

Ltac ret_norm :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 (?t + ?k))) _ _ _ _) =>
    lazymatch goal with CA : code_at _ t _ |- _ =>
      eapply (evtF_ret_code _ _ _ _ _ t _ k);
      [ exact CA
      | split; vm_compute; let H := fresh in intro H; discriminate H
      | reflexivity
      | ]
    end
  | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?t)) _ _ _ _) =>
    is_var t;
    lazymatch goal with CA : code_at _ t _ |- _ => apply (evtF_ret_code0 _ _ _ _ _ t _ _ _ _ _ CA) end
  end.

Lemma evtF_pc0' : forall segs RNG (Q : machine_state -> Prop) R F t fc rv m ro,
  evtF segs RNG Q (MS R F (Z_to_bv 64 (t + 0)) fc rv m ro) -> evtF segs RNG Q (MS R F (Z_to_bv 64 t) fc rv m ro).
Proof. intros segs RNG Q R F t fc rv m ro H. rewrite Z.add_0_r in H. exact H. Qed.

(** A shared walk of several functions: the pc as [base + k] (a return as above; a function's entry, reached by a
    jal to its base, as [base + 0]), then [k CA OK] with the code hypotheses of the function the pc is in. *)
Ltac mpc :=
  try ret_norm;
  try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?t) _ _ _ _) =>
    is_var t; lazymatch goal with _ : code_at _ t _ |- _ => apply evtF_pc0' end
  end.
Ltac with_code k :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 (?b + _)) _ _ _ _) =>
    lazymatch goal with CA : code_at _ b _, OK : items_okb b 0 _ = true |- _ => k CA OK end
  end.

(** An lr/sc pair on a byte (StaticSpinMutex) masks its address with -4 ([Z.land x (2^64 - 4)]); at an address
    known to be 4-aligned (an alignment fact of the walk's anchor) the mask goes. *)
Lemma land_m4 : forall x, 0 <= x < 2^64 -> x mod 4 = 0 -> Z.land x 18446744073709551612 = x.
Proof.
  intros x Hx H4.
  replace 18446744073709551612 with (Z.land (Z.ones 64) (Z.lnot (Z.ones 2))) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by Stdlib.micromega.Lia.lia.
  rewrite Z.mod_small by Stdlib.micromega.Lia.lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by Stdlib.micromega.Lia.lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by Stdlib.micromega.Lia.lia. change (2^2) with 4.
  Z.div_mod_to_equations. Stdlib.micromega.Lia.lia.
Qed.

Ltac land_align :=
  repeat match goal with |- context [Z.land ?x 18446744073709551612] =>
    rewrite (land_m4 x) by Stdlib.micromega.Lia.lia
  end.
