(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; poison_core, poison_shadow_spec proved from the shared walk
   zshared/PoisonQShared.v; the lemmas no other file uses removed; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 4 section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with
   offsets; 4 definitions and lemmas that only the ck/ copies used moved to ck/C8.v, and 1 that named them went. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto ABase F_memset.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt PoisonQShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition poison_cells (m : amem) : Prop :=
     rw_cells bsegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
       64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
       Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                 Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                 Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells bsegs m 0x998f8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memcpy);
    C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0);
    C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78 [C8 (Z_to_bv 64
    18446744073709551615)].



End CANSEC1.

Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.

Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.


Section CANSEC2. Context {rc : runConstT}.

End CANSEC2.
