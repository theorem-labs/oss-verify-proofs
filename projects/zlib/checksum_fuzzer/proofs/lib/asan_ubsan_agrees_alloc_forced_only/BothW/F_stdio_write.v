(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; stdio_write_spec proved from the shared walk
   zshared/StwPShared.v (__syscall_ret's code fact over the items of zshared/SysPShared.v); the lemmas no other file
   uses removed; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg F_syscalls StdioFiles Stdio_kit MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt StwPShared SysPShared.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).

Ltac showregsM :=
  lazymatch goal with
  | |- context [MS ?R _ _ _ _ _ _] =>
      let pr n := (let p := eval vm_compute in (bv_key (Z_to_bv 5 n)) in
                   let v := eval cbv beta iota delta [tget mkR] in (tget p R) in idtac n ":=" v) in
      pr 1%Z; pr 2%Z; pr 8%Z; pr 9%Z; pr 10%Z; pr 11%Z; pr 12%Z; pr 13%Z; pr 14%Z; pr 15%Z; pr 18%Z; pr 19%Z; pr 20%Z; pr 21%Z; pr 22%Z
  end.

Section CANSEC1. Context {rc : runConstT}.
Lemma __stdio_write_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x8e904 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.__stdio_write_items 0x9a560 0x8974c 0x890e0).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __syscall_ret_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x8974c
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.__syscall_ret_items 0x890e8).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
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

  Section Body.
    Variables (RNG : footprint) (ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
    Variables (m : mem) (st : St) (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
              (buf s : list Z) (S lo : Z) (canary : word).
    Local Notation q := (bv_unsigned sp + -112).
    Let POST := stdio_write_post ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                                 (zlength s) lo canary m st.
    Hypothesis FD : fd = 1 \/ fd = 2.
    Hypothesis LO : lo <= bv_unsigned sp - STDIO_WRITE_DEPTH.
    Hypothesis GLO : GLOBALS_TOP <= lo.
    Hypothesis Fp0 : 0 <= Fp. Hypothesis FPLO : Fp + 232 <= lo.
    Hypothesis FSEP1 : Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp.
    Hypothesis FSEP2 : Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp.
    Hypothesis B0 : 0 <= B. Hypothesis BS0 : 0 <= bufsize. Hypothesis BUFLE : zlength buf <= bufsize. Hypothesis BShi : B + bufsize < 2^64.
    Hypothesis S0 : 0 <= S < 2^64. Hypothesis Shi : S + zlength s <= 2^64.
    Hypothesis SP47 : bv_unsigned sp < 2^47. Hypothesis B47 : B + bufsize <= 2^47. Hypothesis S47 : S + zlength s <= 2^47.
    Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
    Hypothesis SEPB : buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B)).
    Hypothesis FC0 : rw_cells bsegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail).
    Hypothesis ST0 : stk bsegs m lo (bv_unsigned sp).
    Hypothesis SSP0 : ssp_cells m canary.
    Hypothesis MI0 : mem_inv bsegs m.
    Hypothesis BUFB : bytes_at bsegs m B (to_bytes buf).
    Hypothesis SRC : bytes_at bsegs m S (to_bytes s).
    Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
    Hypothesis RFP : rng RNG Fp 232.
    Hypothesis RB : rng RNG B (zlength buf).
    Hypothesis RS : rng RNG S (zlength s).
    Hypothesis RIMG : rng_aimg RNG.

    Definition frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
      [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

    Definition data_ok (p : Z) (l : list Z) : Prop :=
      bytes_at bsegs m p (to_bytes l)
      /\ p + zlength l <= 2^47
      /\ (l = [] \/ ((p + zlength l <= lo \/ bv_unsigned sp <= p) /\ (p + zlength l <= Fp + 32 \/ Fp + 64 <= p)))
      /\ rng RNG p (zlength l).





    Definition iov_rel (iov : list (list Z)) (iovp iovcnt : Z) (w1 w2 w3 w4 : word) : Prop :=
      match iov with
      | [b] => iovp = q + 24 /\ iovcnt = 1 /\ w4 = Z_to_bv 64 (zlength b) /\ data_ok (bv_unsigned w3) b
      | [a; b] => iovp = q + 8 /\ iovcnt = 2 /\ w2 = Z_to_bv 64 (zlength a) /\ w4 = Z_to_bv 64 (zlength b)
               /\ data_ok (bv_unsigned w1) a /\ data_ok (bv_unsigned w3) b
               /\ bv_unsigned w1 + zlength a < 2^64
      | _ => False
      end.












    Ltac sysret_fast ret :=
      zstep; zstep; zstep; zstep;
      let Hr := fresh "Hr" in (if_cases Hr; zify_cond Hr); [ | exfalso; lia ];
      zstep; replace (ret_pc (Z_to_bv 64 ret)) with (Z_to_bv 64 ret : word) by (symmetry; apply ret_pc_even; [lia| reflexivity]).




  End Body.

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
                F (Z_to_bv 64 0x8e904) fc None m (seg_rom bsegs)).
  Proof using St. ltac2:(PinC.pin_clear [@St; @F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.stdio_write_spec bsegs 0x8e904 0x8974c 0x890e0 0x890e8 0x8e7b8 0x8e8fc 0x9a560 0x5f4ad0 (proj1 __stdio_write_code_AU) (proj2 __stdio_write_code_AU) (proj1 __syscall_ret_code_AU) (proj2 __syscall_ret_code_AU)) as LT.
  link_fill LT.
Qed.
End StdioWrite.
End CANSEC1.
