(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_vprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 2 of its 41 lines of code are new or changed and 377 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Canon PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_pieces Printf_bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s I_consts I_qck RT_iface D_iface D_defs D_kit D_clx. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import X_bridge X_bridge2. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import I_iodefs I_lift F_achk F_printf_iface Printf_stdio_iface F_stdout_write F_fwritex_stdout F_vfprintf_stdout I_pcbits I_pchead I_pcfmt I_vprintfw I_vpbridge F_fwrite FX_lib F_pop_arg F_pkit X_open I_read.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition pf_consts (m : mem) : Prop :=
  pfcells m /\ ictx m /\ acc bsegs m 0x147d0 4 /\ acc bsegs m PFX_A 10 /\ acc bsegs m XDIG_A 16 /\ acc bsegs m NULLS_A 7

  /\ acc bsegs m 0x1585c 17 /\ acc bsegs m 0x1d869 21 /\ acc bsegs m 0x1d87e 23 /\ acc bsegs m 0x19773 33.

Section XVprintf.
Variable RT : rt_sig.

Hypothesis AF : art_facts RT.
Hypothesis RIP : rip_stmt.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_PF : forall Σ m, ART RT Σ m -> pf_consts m.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kHighShadowEnd in *; lia.

Lemma rng_class_sub : forall Σ p n p' n', rng_class RT Σ p n -> p <= p' -> p' + n' <= p + n -> rng_class RT Σ p' n'.
Proof.
  intros Σ p n p' n' H H1 H2. unfold rng_class in *.
  destruct H as [(q & k & IN & A1 & A2) | [(f & k & IN & A1 & A2) | [(A1 & A2) | (A1 & A2)]]].
  - left. exists q, k. split; [exact IN| lia].
  - right; left. exists f, k. split; [exact IN| lia].
  - right; right; left. lia.
  - right; right; right. lia.
Qed.

Lemma chkr_of : forall Σ m p n, ART RT Σ m -> 0 < n <= 2^40 -> acc bsegs m p n -> rng_class RT Σ p n -> chkr m p n.
Proof using AF_SHW.
  intros Σ m p n ART0 Hn AC RC. split; [exact AC|]. split.
  - intros i Hi. destruct (AF_SHW Σ m (p + i) 1 ART0 ltac:(lia) (rng_class_sub Σ p n (p + i) 1 RC ltac:(lia) ltac:(lia))) as (QW & _).
    destruct (QW ltac:(lia)) as (w1 & w2 & W1 & _). exists w1. exact W1.
  - destruct (AF_SHW Σ m p n ART0 ltac:(lia) RC) as (_ & RIM). split; [exact RIM| lia].
Qed.

End XVprintf.
