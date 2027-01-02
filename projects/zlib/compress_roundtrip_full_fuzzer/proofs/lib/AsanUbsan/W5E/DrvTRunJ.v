(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/DrvTRunJ.v from W5D/DrvTRunJ.v, stage md5                                  *)
(** * W5E.DrvTRunJ — target_run's statement at J (      ,           ; R1 option 2,             ).  NEW.
    W5D/DrvTRunA's rtarget_run_stmtA with the walk-level judgment JM (W5D/ImplJA) in place of implM: the pre's
    runtime state [Σ] is the ghost, and the post's existential runtime state is the end config's ghost [Σ'].
    Otherwise word for word: rtarget_run_postJ is rtarget_run_postA without its [exists Σ]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Section TRunJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable LIB : mem -> Prop.

(** DrvTRunA.rtarget_run_postA, its runtime state the ghost [Σ] *)
Definition rtarget_run_postJ (usp buf cap : Z) (gp : word) (x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) (r : Z) (s' : PState) (Σ : rts RT) (ms' : machine_state) : Prop :=
  exists (lo : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ms' = MS (mkR (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 (Z_to_bv 64 r)
                  a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 RET_TR) fc None m (seg_rom asegs)
    /\ ART RT Σ m /\ mem_inv asegs m /\ CLXN OUT_rep ERR_rep LIB XENV (ps_so s') m
    /\ (exists k, (k < 500)%nat /\ ps_so s' = so_lines k)
    /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ stk asegs m lo (usp - 80)
    /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo mod 8 = 0 /\ SEGTOP_A <= lo /\ lo + LOFIT <= usp - 160
    /\ usp mod 16 = 0 /\ usp + 16 <= USTACK_TOP
    /\ In (buf, cap) (rt_live RT Σ) /\ rt_frames RT Σ = [] /\ rt_vsh RT Σ = []
    /\ 0 <= r < 256.

(** DrvTRunA.rtarget_run_stmtA at JM *)
Definition rtarget_run_stmtJ (run : Z -> list Z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState Z) : Prop :=
  forall (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
         (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  ps_so s = stdout_init ->
  JM step nexit silent MR RT
    (run (if 0 <? L then bv_unsigned c0b else 0) (map (fun b => bv_unsigned b) payload)) s
    (fun r s' Σ' ms' => rtarget_run_postJ usp buf cap gp x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 c0 c1 c2 c3 c4 c5 c6 c7
                          r s' Σ' ms')
    Σ (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
              (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc e_target_run m).

End TRunJ.
