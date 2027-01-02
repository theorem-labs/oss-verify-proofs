(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/DrvTRunA.v from W5D/DrvTRunA.v, stage md5                                  *)
(** * W5E.DrvTRunA — DRAFT r2 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
      r2: the post also says 0 <= r < 256 (main returns the run's result to exit; a strengthening, r1 aside as
      aside-src/DrvTRunA.v.r1-9b515b00).
      r1: the post in LO-FORM (DrvTRunA1's design): the stack floor [lo] is an existential fixed at target_run's
      entry (the harness call's post does not keep rt_sp0, so the post cannot say `stk (rt_sp0 - STACK_WIN)`), CLX
      without errno (CLXN; the harness may write errno and nothing after target_run reads it), and the model's stdout
      in the shape EXIT reads (so_lines k, k < 500).  r0's post (sp0-form) is kept aside (aside-src/DrvTRunA.v.r0-k1).

    The ASan round trip's target_run statement in       's implM form, the twin of plain W5P Driver_iface's
    [rtarget_run_stmtC]: from target_run's entry (e_target_run        , called from main with ra = RET_TR), with
    A's runtime / driver invariant at the entry ([TPRE], A's target_run pre, carried as W5D.A.D_tr1, read from W5E.A.D_tpre), the code
    refines the model's [run cfg payload] and returns to RET_TR with A's post-return invariant (the machine part of
    A's [TRET]).  The proof (r1+) composes A's evt walks (W5E.A.D_trwalk / D_tr1-2) with the harness call
    [DrvCallB.rfuzz_one_stmtA] (m3A_stmt at RtEnvBX).  Statement only here (no proof). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.A.D_tpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Section TRunA.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.

(** A's post-return invariant (the machine part of A's TRET) in lo-form, with the model's state [s']: back at RET_TR
    with sp, gp, tp and the callee-saved registers as at the call, a0 = the run's result [r]; the stack floor [lo]
    (8-aligned, at or above rt_sp0 - STACK_WIN, LOFIT below target_run's frame); CLXN at the model's stdout, which is
    a buffered so_lines k. *)
Definition rtarget_run_postA (usp buf cap : Z) (gp : word) (x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) (r : Z) (s' : PState) (ms' : machine_state) : Prop :=
  exists (Σ : rts RT) (lo : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ms' = MS (mkR (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 (Z_to_bv 64 r)
                  a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 RET_TR) fc None m (seg_rom asegs)
    /\ ART RT Σ m /\ mem_inv asegs m /\ CLXN OUT_rep ERR_rep LIB XENV (ps_so s') m
    /\ (exists k, (k < 500)%nat /\ ps_so s' = so_lines k)
    /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ stk asegs m lo (usp - 80)
    /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo mod 8 = 0 /\ SEGTOP_A <= lo /\ lo + LOFIT <= usp - 160
    /\ usp mod 16 = 0 /\ usp + 16 <= USTACK_TOP
    /\ In (buf, cap) (rt_live RT Σ) /\ rt_frames RT Σ = [] /\ rt_vsh RT Σ = []
    (* r2 (main walk): the result is an exit status (main returns it to exit) *)
    /\ 0 <= r < 256.

(** target_run's statement: A's entry invariant [TPRE] (stdout untouched, the input buffer the one live block, no
    fake frame), the model at stdout_init; the run's config byte and payload as main passes them. *)
Definition rtarget_run_stmtA (run : Z -> list Z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState Z) : Prop :=
  forall (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
         (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ps_so s = stdout_init ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs
    (run (if 0 <? L then bv_unsigned c0b else 0) (map (fun b => bv_unsigned b) payload)) s
    (fun r s' ms' => rtarget_run_postA usp buf cap gp x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 c0 c1 c2 c3 c4 c5 c6 c7 r s' ms')
    (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
              (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc e_target_run m).
End TRunA.
