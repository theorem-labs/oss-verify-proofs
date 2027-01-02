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
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; stdio_write_spec proved from the shared walk
   zshared/StwPShared.v (__syscall_ret's code fact over the items of zshared/SysPShared.v); the lemmas no other file
   uses removed; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed its Require Export of ACanary; the files that use
   names of it now Require it themselves; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3 section
   lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_apoison.v, SHA-256
   23e2ef07bd32485aeed4e3cf9d5f3873c852e3c1f8d9a74a1400bd91cc994d33 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_write.v, SHA-256
   02c31baf4f2f2db69879d0e3ec5dfd4f03b29a66ed91c7661c264956c06c61ab and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/APoisonR_iface.v, SHA-256
   f8cd9bc63aa56ffc5776fb048b5b41cc7747d0ace5311ec7fb6358993dbc6d58; 3 files joined in one, each a module with its old
   name; addresses, sizes and names are this target's; without its lists of instruction words, which have a file of
   their own; one more argument where a lemma over the image's end is used. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_writeAnd2More.v,
   SHA-256 64ee13dff1ef72dd27a7db704b657020bf44dda0d4c6c26bc4b3c56d92e78495; one module of it, as a file of its own;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_write.v, SHA-256
   d07175111da898f91e55d3fbdbf3394b5bd02c5edec1dedbe518fda5c1b18968; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Stdio_pureAndMM_syscalls.
Import Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  F_syscalls StdioFiles Stdio_kitAndRtCells MonadF.
Import BImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  Stdio_kitAndRtCells.Stdio_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More StwPShared SysPShared.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.
Lemma __stdio_write_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs 0xc34cc
  (P3CodeAnd17More.StwPSharedCode.__stdio_write_items 0xd2388 0xbe314
    0xbdca8).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __syscall_ret_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs 0xbe314
  (P9CodeAnd13More.SysPSharedCode.__syscall_ret_items 0xbdcb0).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | Type => lazymatch goal with
          | |- forall _ : Type, _ => link_go t
          | _ => let r := lazymatch goal with H : Type |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.


Section CANSEC1. Context {rc : runConstT}.
Definition STDIO_WRITE_DEPTH : Z := 112.







Section StdioWrite.
  Context {St : Type}.

  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ rw_cells bsegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Lemma stdio_write_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells bsegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at bsegs m B (to_bytes buf) ->
      bytes_at bsegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv bsegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG B (zlength buf) -> rng RNG S (zlength s) -> rng_aimg RNG ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
      implAM RNG (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0xc34cc) fc None m (seg_rom bsegs)).
  Proof using St. ltac2:(PinC.pin_clear [@St; @F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.StwPShared.stdio_write_spec _ bsegs
    0xc34cc
    0xbe314
    0xbdca8 0xbdcb0 0xc3380 0xc34c4 0xd2388 0x67d0b8 (proj1 __stdio_write_code_AU) (proj2 __stdio_write_code_AU) (proj1
    __syscall_ret_code_AU) (proj2 __syscall_ret_code_AU)) as LT.
  link_fill LT.
Qed.
End StdioWrite.
End CANSEC1.
