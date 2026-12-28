(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 1-18, 28-29,
   47-60 and 419-447), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 10 section lemmas; the 6 lemmas before Section StdioWrite (zlength_to_bytes, length_to_bytes, zlength_skipn,
   to_bytes_skipn, iov_total_1, iov_total_2) and Section Body (3 definitions, 9 lemmas, 3 Ltacs) removed; lemma
   sret_code added (__syscall_ret's code in the UBSan build); stdio_write_spec's proof changed: it applies
   __stdio_write's closing theorem in zshared/P12t.v (walk in zshared/P12w.v) to the UBSan build's record; address
   numerals written as their Symbols.v names (parse-only abbreviations, so each term is today's); the unused Ltac
   showregsM and definition iovs_of removed. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Import F_syscalls StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import PImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import CodeAt SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P12t.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation mem := (word -> option byte).

Definition STDIO_WRITE : Z := Symbols.Ubsan.s___stdio_write.
Definition STDIO_WRITE_DEPTH : Z := 112.

Lemma sret_code : code_ok psegs (HeapS.s___syscall_ret Rec_Ubsan.rec)
  (SysPShared.__syscall_ret_items Symbols.Ubsan.s____errno_location).
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.

Section StdioWrite.
  Context {St : Type}.

  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp)
      /\ rw_cells psegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Lemma stdio_write_spec :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells psegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at psegs m B (to_bytes buf) ->
      bytes_at psegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv psegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      implM psegs (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 Symbols.Ubsan.s___stdio_write) fc None m (seg_rom psegs)).
  Proof using St.
    exact (P12t.p12_stdio_write_spec psegs Rec_Ubsan.rec Symbols.Ubsan.Seg.top
             ltac:(apply code_okb_sound; vm_compute; reflexivity)
             (SysPShared.sysret_ok_spec psegs _ _ (proj1 sret_code) (proj2 sret_code) allF)
             ltac:(vm_compute; reflexivity)).
  Qed.
End StdioWrite.
