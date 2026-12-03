(* reloc-zl14c 523ecebc89708f74d8c1c68d0e3dce26 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZHarnessC Canon Stdio.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition e_fuzz : Z := 0x855c0.
Definition e_fuzz_ret : Z := 0x84b70.

Definition LIB_FP : list (Z * Z) := [(0xbe260, 0xbe300); (0xbe320, 0xbe370); (0xbe3a0, 0xbe3c0); (0xbe3e0, 0xbe400); (0xbe420, 0xbe440); (0x5f9cc0, 0x5f9cc8); (0x5f9ce0, 0x5f9ce8)].

Definition FUZZ_COST : Z := 2^34.

Definition FUZZ_LIVE : Z := 16.

Definition FUZZ_STACK : Z := 0x40000.

Definition FUZZ_LEAK : Z := 7.
Definition leak_ok (leaked : list (Z * Z)) : Prop :=
  Z.of_nat (length leaked) <= FUZZ_LEAK /\ forall p n, In (p, n) leaked -> 0 < n.

Section LibIface.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable LIB : mem -> Prop.

Definition so_shape (so : stdout_st) : Prop := so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k.

(** The failed-check exit.  The issued binary is built without harness patch 02: a failed check calls
    __assert_fail and aborts, and no exit contract describes that.  NoCkFail (part C's round-trip fact,
    [Spec.TargetSafeR.NoCkFail]) makes the harness never reach a failed check ([Spec.NoCkExit]), so the
    contract the drivers thread is trivial: an inhabited proposition of its own, so that [assumption] never
    proves an unrelated [True] with it; [using] keeps its section-variable arguments. *)
Inductive ck_unused : Prop := ck_unused_i.
#[using="RT OUT_rep ERR_rep"]
Definition ckexit_contract (XE : mem -> Prop) : Prop := ck_unused.

Definition xe_ok (XE : mem -> Prop) (XE_FP : list (Z * Z)) : Prop :=
  (forall m m' : mem, XE m -> (forall a : word, in_ranges XE_FP (bv_unsigned a) -> m' a = m a) -> XE m')
  /\ (forall x, in_ranges XE_FP x -> client_static x /\ outside LIB_FP x /\ outside IO_FP x).

Definition fuzz_one_ret : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d : Z) (bs : list byte) (lo : Z),
  harness_exit (map bv_unsigned bs) = None ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 0x5fa618 -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at bsegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ bs = []) ->
  rt_frames RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_fuzz m)))
    (evw 2 (harness_msg (map bv_unsigned bs)))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 0) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (LIB_FP ++ IO_FP) m m' /\ LIB m'
         /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ leak_ok leaked /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ').

Definition fuzz_one_exit (XE : mem -> Prop) (XE_FP : list (Z * Z)) : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (d : Z) (bs : list byte) (lo : Z) (so : stdout_st) (msg : list Z),
  harness_exit (map bv_unsigned bs) = Some msg ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 0x5fa618 -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at bsegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ bs = []) ->
  rt_frames RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  so_shape so -> OUT_rep so m -> XE m ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_fuzz m)))
    (evw 2 msg ++ evw 1 (so_buf so))
    (EXITc fs0 AEF_EXIT).

Definition fuzz_one_cps : Prop :=
  fuzz_one_ret /\ (forall (XE : mem -> Prop) (XE_FP : list (Z * Z)), xe_ok XE XE_FP -> ckexit_contract XE -> fuzz_one_exit XE XE_FP).

End LibIface.
