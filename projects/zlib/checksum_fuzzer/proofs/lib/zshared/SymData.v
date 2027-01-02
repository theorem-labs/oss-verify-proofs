(* SymData.v (shared walk): read-only data that a shared walk loads.
   A function's items name each address its code computes with auipc as a parameter [d_<offset>]. A walk of one build
   reads a constant there from the concrete image by computation; a shared walk has [d] symbolic, so it takes per
   constant the image fact [ro_bytes_b segs d (cbytes (C8 v)) = true] (the link proves it by vm_compute) and a range
   fact for [d], and before each step [sym_ro] puts in the context what the symbolic load (SymLd, through
   SymStep2.sstep8) reads: the cell [ro_cells segs m d [C8 v]] for the goal's memory [m], when [mem_inv segs m] is a
   hypothesis, and [rng R d 8] from a hypothesis [rng R lo len] that covers it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sym_ro_c8_of_cb : forall segs m A v,
  ro_cells segs m A [CB (length (cbytes (C8 v))) (cbytes (C8 v))] -> ro_cells segs m A [C8 v].
Proof. intros segs m A v [_ H]. split; [split; exact I | exact H]. Qed.

Lemma sym_ro_c8_image : forall segs m A v, mem_inv segs m ->
  ro_bytes_b segs A (cbytes (C8 v)) = true -> 0 <= A -> A + 8 <= 2^64 -> ro_cells segs m A [C8 v].
Proof.
  intros segs m A v MI B L H. apply sym_ro_c8_of_cb.
  apply ro_cells_image; [exact MI | exact B | exact L | cbn; lia].
Qed.

Ltac sym_ro d v RO :=
  lazymatch goal with |- evtF ?segs ?R _ (MS _ _ _ _ _ ?m _) =>
    lazymatch goal with
    | _ : ro_cells segs m d _ |- _ => idtac
    | MI : mem_inv segs m |- _ =>
        let H := fresh "ZROC" in
        assert (H : ro_cells segs m d [C8 (Z_to_bv 64 v)]) by (apply sym_ro_c8_image; [exact MI | exact RO | lia | lia])
    | _ => idtac
    end;
    lazymatch goal with
    | _ : rng R d 8 |- _ => idtac
    | _ => let H := fresh "ZRNG" in
           try (assert (H : rng R d 8) by
                  (match goal with HR : rng R _ _ |- _ => eapply rng_sub'; [exact HR | lia] end))
    end
  end.
