(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Link the scalar compressBound contract. *)
(*                              (a16 red l.58): the walk over 1.4's compressBound (       , 11 steps: the saturating
   sltu / neg / or after the sum); statement unchanged. *)
(** * ZL2W.RtCBoundW — compressBound (       ) at the round-trip ASan image, WIDE (            ,           ;          
      FUZZJ (A1), the bound wrapper's source).  NEW.
    W5A/A/Z_cboundA.compressBound_proofA gives the result only for 1 <= n <= ZH_MAX (2^20); the K spec
    (RtM2DefsJK.rta_bound_specJK) asks 0 <= n <= 2^28.  The code is the same 8 instructions: this is that walk with the
    result stated as the formula, for 0 <= n <= 2^28, and the memory unchanged.  (ZRepro.zr_compress_bound_agrees then
    equates the formula with the model's bound.) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Framework.Length
  Contracts.Framework.Size.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.Deflate ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

(** zlib's compressBound formula *)
Definition cbound_f (n : Z) : Z := n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13.

Definition compressBound_stmtW : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (n : Z),
  0 <= n <= 2 ^ 28 -> a0 = wz n -> mem_inv RtImageA.rta_psegs m ->
  evt RtImageA.rta_psegs
    (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m (seg_rom RtImageA.rta_psegs)
       /\ a0' = wz (cbound_f n))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz e_compressBound) fc None m (seg_rom RtImageA.rta_psegs)).

Local Definition bound_image :=
  Size.load (Z_to_bv 64 e_compressBound) ret_pc (seg_rom RtImageA.rta_psegs)
    (mem_inv RtImageA.rta_psegs) mkR MS (evt RtImageA.rta_psegs) (evt_mono RtImageA.rta_psegs).

Lemma bound_link : Size.contract bound_image.
Proof. Size.prove bound_image ltac:(do 11 zstep; apply evt_done). Qed.

Theorem compressBound_proofW : compressBound_stmtW.
Proof.
  unfold compressBound_stmtW. intros until n. intros Hn -> MI.
  assert (V : Length.valid n) by (unfold Length.valid; lia).
  refine (Size.project bound_image bound_link
    (Size.pack m F fc ra sp gp tp t0 t1 t2 s0 s1
       a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    n (fun a => a = Z_to_bv 64 (cbound_f n)) V MI _).
  reflexivity.
Qed.
