(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span; the recorded (KReplay) proofs of TCTX_agree and TCTX_agree_nw re-proved by tactics). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/A02/D_trdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 293 of its 352 lines of code are new or changed and 123 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzBDrv/DrvDefs.v of this fuzz target, with its module paths changed; 13 of its 51 lines of code are new or changed and 314 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_rlkit B.D_trpro B.X_atexit B.X_atx B.D_trwalk B.D_trdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines GzA.RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBDrv.DrvDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ContractsW.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.

(** One call of gzio's harness from target_run at may-fail: [fuzz_one_g] with one branch per refusal word. *)
Definition fuzz_one_gW (rc_of_w : list Z -> Fs -> list bool -> Z) (fs_of_w : list Z -> Fs -> list bool -> Fs)
    (FSOK : Fs -> Prop) : Prop :=
  forall (Σ : rts RT) fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (d : Z) (bs : list byte) (lo : Z),
  FSOK fs0 ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 TP_A -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at bsegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ (bs = [] /\ d = TR_EMPTY)) ->
  rt_frames RT Σ = [] -> rt_vsh RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv bsegs m -> (exists v, rw_cells bsegs m ERRNO_A [C4 v]) ->
  (exists g, ro_cells bsegs m SSP_GUARD [C8 g]) ->
  stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  cpsI bsegs (ASTA RT Σ (PMfd fds0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                                       s10 s11 t3 t4 t5 t6 F fc e_fuzz m)))
    (fun (w : list bool) c => exists (Σ' : rts RT),
       ASTA RT Σ' (PMfd fds0 (fs_of_w (map bv_unsigned bs) fs0 w))
         (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 (Z_to_bv 64 (rc_of_w (map bv_unsigned bs) fs0 w)) m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (LIB_FP ++ IO_FP ++ ERRNO_FP) m m' /\ LIB m'
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')
            /\ (exists v, rw_cells bsegs m' ERRNO_A [C4 v])) c
       /\ (forall p n, In (p, n) (rt_live RT Σ) -> In (p, n) (rt_live RT Σ'))
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ))%nat
       /\ (forall p n, In (p, n) (rt_live RT Σ') -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ').

End ContractsW.
