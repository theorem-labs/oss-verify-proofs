(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ISLayout.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 1 of its 95 lines of code is new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/ISLayout.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record is_ptrs : Type := ISP { q_strm : Z; q_window : Z }.

Definition isl_SIZE : Z := 7160.
Definition isl_LENS : Z := 152.
Definition isl_WORK : Z := 792.
Definition isl_CODES : Z := 1368.

Definition codeptr_addr (LF DF S : Z) (c : codeptr) : Z :=
  match c with CDyn ofs => S + 1368 + 4 * ofs | CLenfix => LF | CDistfix => DF end.

Definition isl_layout : list (Z * nat) := [
  (0, 8%nat)  ;
  (8, 4%nat)  ;
  (12, 4%nat)  ;
  (16, 4%nat)  ;
  (20, 4%nat)  ;
  (24, 4%nat)  ;
  (28, 4%nat)  ;
  (32, 8%nat)  ;
  (40, 8%nat)  ;
  (48, 8%nat)  ;
  (56, 4%nat)  ;
  (60, 4%nat)  ;
  (64, 4%nat)  ;
  (68, 4%nat)  ;
  (72, 8%nat)  ;
  (80, 8%nat)  ;
  (88, 4%nat)  ;
  (92, 4%nat)  ;
  (96, 4%nat)  ;
  (100, 4%nat)  ;
  (104, 8%nat)  ;
  (112, 8%nat)  ;
  (120, 4%nat)  ;
  (124, 4%nat)  ;
  (128, 4%nat)  ;
  (132, 4%nat)  ;
  (136, 4%nat)  ;
  (140, 4%nat)  ;
  (144, 8%nat)  ;
  (7144, 4%nat)  ;
  (7148, 4%nat)  ;
  (7152, 4%nat)  ].

Definition isl_vals (LF DF : Z) (s : inflate_state) (p : is_ptrs) (S : Z) : list Z := [
  q_strm p  ;
  is_mode s  ;
  is_last s  ;
  is_wrap s  ;
  is_havedict s  ;
  is_flags s  ;
  is_dmax s  ;
  is_check s  ;
  is_total s  ;
  is_head s  ;
  is_wbits s  ;
  is_wsize s  ;
  is_whave s  ;
  is_wnext s  ;
  q_window p  ;
  is_hold s  ;
  is_bits s  ;
  is_length s  ;
  is_offset s  ;
  is_extra s  ;
  codeptr_addr LF DF S (is_lencode s)  ;
  codeptr_addr LF DF S (is_distcode s)  ;
  is_lenbits s  ;
  is_distbits s  ;
  is_ncode s  ;
  is_nlen s  ;
  is_ndist s  ;
  is_have s  ;
  S + 1368 + 4 * is_next s  ;
  is_sane s  ;
  is_back s  ;
  is_was s  ].

Section WithImage.
Variables LF DF : Z.

Fixpoint layout_gap (L : list (Z * nat)) (o : Z) (n : Z) : bool :=
  match L with
  | [] => true
  | (o', w') :: L' => ((o + n <=? o') || (o' + Z.of_nat w' <=? o)) && layout_gap L' o n
  end.

End WithImage.
