(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of RtCells, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 2 section lemmas. Addresses of this build written as names
   of its symbol module, Symbols.AsanUbsan. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition strnlen_i_entry : Z := Symbols.AsanUbsan.s____interceptor_strnlen.
Definition STRNLEN_I_DEPTH : Z := 4400.

Definition strnlen_rl (n : Z) (buf : list byte) : Z :=
  match find_byte 0 (firstn (Z.to_nat n) buf) with Some j => Z.of_nat j + 1 | None => n end.

Lemma strnlen_rl_res : forall n buf, 0 <= n -> strnlen_rl n buf = Z.min (strnlen_res n buf + 1) n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n buf Hn. unfold strnlen_rl, strnlen_res.
  destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
  pose proof (find_byte_Some _ _ _ E) as [Hj _]. rewrite length_firstn in Hj. lia.
Qed.

Lemma strnlen_rl_cstr : forall n (str slack : list byte), ~ In (Z_to_bv 8 0) str -> 0 <= n ->
  strnlen_rl n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str) + 1) n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n str slack NONUL Hn. unfold strnlen_rl. destruct (Z.lt_ge_cases (Z.of_nat (length str)) n).
  - rewrite (find_byte_cstr 0 n str slack NONUL) by lia. lia.
  - rewrite (find_byte_cstr_short 0 n str slack NONUL) by lia. lia.
Qed.

Definition strnlen_a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P n : Z) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - STRNLEN_I_DEPTH, bv_unsigned sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ bytes_at bsegs m' P buf.

Definition strnlen_a_stmt : Prop :=
  forall (RNG : footprint) (r : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P n : Z) (buf : list byte) (lo : Z),
    a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> 0 < P -> 0 <= n < 2^64 ->
    bytes_at bsegs m P buf -> memchr_ok P 0 n buf ->
    mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - STRNLEN_I_DEPTH -> KHIGH <= lo ->
    (P + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= P) ->
    ashenv m -> rclean m r -> inreg r P (strnlen_rl n buf) -> strnlen_rl n buf <= 2^40 ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF bsegs RNG (strnlen_a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P n buf lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 strnlen_i_entry) fc None m (seg_rom bsegs)).
End CANSEC1.
