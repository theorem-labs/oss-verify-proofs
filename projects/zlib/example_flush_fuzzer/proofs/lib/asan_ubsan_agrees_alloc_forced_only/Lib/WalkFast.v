(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/ubsan_agrees/Lib/ZBridge.v, SHA-256
   8930725ff10f7fe01e80abaf73e3c2021028a91fb1804b1aab230c8b0a3b8448 and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/ubsan_agrees/Lib/Tac.v, SHA-256
   6007cff2cd2101ec6ba577c262c1afdf021d2132155ca96c4c6032f58c46f8b1 and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/ubsan_agrees/Lib/Step.v, SHA-256
   3de87e49762d51b5dd9619d805b461b4a3bc4a34259f143311f2aa834fcefdf5: new forms of flia, simpl_arr_sizes and
   vnorm_tail; each tactic of vnorm_tail looks for its term before it rewrites. *)
(* Modified by Theorem Labs, 2027-01: the comment on wf_fold_sums says why its last part ends. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/Core/Lib/WalkFast.v, SHA-256
   a7ac4ac92f044bcc6c500de0d6f1c389bc61cfa368599731c8d4e4eb2dcb3025: it loads the files of this folder; the comment on
   wf_fold_sums says with what option the other form never ends. *)
(** * WalkFast: faster forms of tactics that every step of a walk uses.

    A file that imports this one gets the forms below in place of those of [Lib/Step.v], [Lib/Tac.v], [Lib/ZBridge.v]
    and of [lia]; a file that only loads it keeps its own.  In nearly all walks a form leaves the goal that the old
    one leaves; a walk may see [sxv y] where the old [vnorm_tail] had unfolded it:
    - [lia], [Z.div_mod_to_equations]: see [WalkLia];
    - [vnorm_tail]: a literal inside a sum is folded where one stands, not searched for by [rewrite];
    - [simpl_arr_sizes]: only the hypotheses that name the length of an array are rewritten;
    - [flia]: no second [lia] on a goal that has not changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.PropExec
  asan_ubsan_agrees_alloc_forced_only.Lib.MState asan_ubsan_agrees_alloc_forced_only.Lib.Mem
  asan_ubsan_agrees_alloc_forced_only.Lib.Cells asan_ubsan_agrees_alloc_forced_only.Lib.Exec
  asan_ubsan_agrees_alloc_forced_only.Lib.Step asan_ubsan_agrees_alloc_forced_only.Lib.Arr
  asan_ubsan_agrees_alloc_forced_only.Lib.Tac asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Export WalkLia.
Import ListNotations.
Local Open Scope bv_scope.

(** Holds if [a] is a literal or the heads of [a] unfold to one, as in [sx16 w]. *)
Ltac wf_unfolds_to_lit a :=
  lazymatch a with
  | Z_to_bv 64 _ => idtac
  | _ => let a' := eval red in a in wf_unfolds_to_lit a'
  end.
(** The two loops replace the matched term itself.  [rewrite (unsigned_Z_to_bv_add e d)] compares by computing, so for
    [d = bv_signed 0] it would also find the literal alone, add one more summand, and with
    [Keyed Unification] never end.
    The last part is the old rewriting: whether it unfolds [sx16] or [Z.sub] depends on [Keyed Unification].  It names
    no [e] and no [d]: then a literal alone does not fit the lemma, and the rewriting ends, also for a goal with a sum
    such as [sx16 w + d] and a literal plus [bv_signed 0]. *)
Ltac wf_fold_sums :=
  repeat match goal with
  | |- context [Z_to_bv 64 (bv_unsigned (Z_to_bv 64 ?e) + ?d)%Z] =>
      pattern (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) + d)%Z);
      refine (eq_ind_r _ _ (unsigned_Z_to_bv_add e d)); cbv beta
  end;
  repeat match goal with
  | |- context [Z_to_bv 64 (?d + bv_unsigned (Z_to_bv 64 ?e))%Z] =>
      pattern (Z_to_bv 64 (d + bv_unsigned (Z_to_bv 64 e))%Z);
      refine (eq_ind_r _ _ (unsigned_Z_to_bv_add_r e d)); cbv beta
  end;
  match goal with
  | |- context [Z_to_bv 64 (bv_unsigned ?a + _)%Z] =>
      wf_unfolds_to_lit a; rewrite ?unsigned_Z_to_bv_add, ?unsigned_Z_to_bv_add_r
  | |- context [Z_to_bv 64 (bv_unsigned ?a - _)%Z] =>
      wf_unfolds_to_lit a; rewrite ?unsigned_Z_to_bv_add, ?unsigned_Z_to_bv_add_r
  | |- context [Z_to_bv 64 (_ + bv_unsigned ?a)%Z] =>
      wf_unfolds_to_lit a; rewrite ?unsigned_Z_to_bv_add, ?unsigned_Z_to_bv_add_r
  | _ => idtac
  end.

Ltac wf_fold_ret_pc :=
  repeat match goal with
  | |- context [@bv_and 64 ?x (@bv_not 64 (Z_to_bv 64 1))] =>
      change (@bv_and 64 x (@bv_not 64 (Z_to_bv 64 1))) with (ret_pc x)
  end;
  rewrite ?ret_pc_fold.

#[export] Ltac vnorm_tail ::=
  lit_add_lits;
  try match goal with |- context [w0] => change w0 with (Z_to_bv 64 0) end;
  try match goal with |- context [w1] => change w1 with (Z_to_bv 64 1) end;
  unfold_vdefs;
  try match goal with |- context [bv_unsigned (Z_to_bv 64 _)] => wf_fold_sums end;
  fold_closed_in_goal;
  try match goal with |- context [Z_to_bv 64 (bv_unsigned _)] => rewrite ?Z_to_bv_lit_self end;
  try match goal with |- context [bv_and _ (bv_not _)] => wf_fold_ret_pc end;
  ret_pc_lits.

#[export] Ltac simpl_arr_sizes ::=
  repeat match goal with
  | |- context [@length _ (u32s _)] => rewrite u32s_length
  | |- context [@length _ (u64s _)] => rewrite u64s_length
  | |- context [@length _ (upd _ _ _)] => rewrite upd_length
  | H : context [@length _ (u32s _)] |- _ => rewrite u32s_length in H
  | H : context [@length _ (u64s _)] |- _ => rewrite u64s_length in H
  | H : context [@length _ (upd _ _ _)] |- _ => rewrite upd_length in H
  end.

#[export] Ltac flia ::=
  first [ assumption
        | match goal with _ := _ : Z |- _ => idtac end; slim; lia
        | lia ].
