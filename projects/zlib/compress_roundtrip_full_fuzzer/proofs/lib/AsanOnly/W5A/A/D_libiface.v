(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): A/D_libiface.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 0d89a9e7efb592e577f6f559e85668dd *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZHarnessC Asan.Spec.Canon ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition e_fuzz : Z := (symaddr Symbols.Asan.s_LLVMFuzzerTestOneInput).
Definition e_fuzz_ret : Z := (symaddr (Symbols.Asan.s_target_run + 0xcc)%Z).

Definition LIB_FP : list (Z * Z) := [((symaddr Symbols.Asan.s_configuration_table), (symaddr (Symbols.Asan.s_configuration_table + 0xa0)%Z)); ((symaddr Symbols.Asan.s_z_errmsg), (symaddr (Symbols.Asan.s_z_errmsg + 0x50)%Z)); ((symaddr Symbols.Asan.s_static_l_desc), (symaddr (Symbols.Asan.s_static_l_desc + 0x20)%Z)); ((symaddr Symbols.Asan.s_static_d_desc), (symaddr (Symbols.Asan.s_static_d_desc + 0x20)%Z)); ((symaddr Symbols.Asan.s_static_bl_desc), (symaddr (Symbols.Asan.s_static_bl_desc + 0x20)%Z)); ((symaddr (Symbols.Asan.s_oft_aligned_copy_empty + 0x18)%Z), (symaddr (Symbols.Asan.s_oft_aligned_copy_empty + 0x18)%Z)); ((symaddr (Symbols.Asan.s_oft_aligned_copy_empty + 0x18)%Z), 0x5f9c00)].

Definition FUZZ_COST : Z := 2^37. (*                    the harness run share, about 7.06e10 by                       *)

Definition FUZZ_LIVE : Z := 16.

Definition FUZZ_STACK : Z := 0x40000.

Definition FUZZ_LEAK : Z := 2.
Definition leak_ok (leaked : list (Z * Z)) : Prop :=
  Z.of_nat (length leaked) <= FUZZ_LEAK /\ forall p n, In (p, n) leaked -> 0 < n.

Definition ck_site (k : ckfail) : Z := match k with CK1 => (symaddr (Symbols.Asan.s__ZNK11__sanitizer12DenseMapBaseINS_8DenseMapINS_6detail12DenseMapPairImmEEmNS_12DenseMapInfoIS4_EENS3_IS4_mEEEES4_mS6_S7_E15LookupBucketForIS4_EEbRKT_RPKS7_ + 0x14c)%Z) | CK2 => (symaddr (Symbols.Asan.s__ZNK11__sanitizer12DenseMapBaseINS_8DenseMapINS_6detail12DenseMapPairImmEEmNS_12DenseMapInfoIS4_EENS3_IS4_mEEEES4_mS6_S7_E15LookupBucketForIS4_EEbRKT_RPKS7_ + 0x170)%Z) end.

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
         F (fc : fcsr0) (m : mem) (d : Z) (bs : list byte) (lo : Z),
  harness_exit (map bv_unsigned bs) = None ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 0x5fa550 -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at asegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ bs = []) ->
  rt_frames RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_fuzz m)))
    (evw 2 (harness_msg (map bv_unsigned bs)))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 0) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (LIB_FP ++ IO_FP) m m' /\ LIB m'
         /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ leak_ok leaked /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ - FUZZ_COST <= rt_credit RT Σ').

Definition fuzz_one_exit (XE : mem -> Prop) (XE_FP : list (Z * Z)) : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (d : Z) (bs : list byte) (lo : Z) (so : stdout_st) (msg : list Z),
  harness_exit (map bv_unsigned bs) = Some msg ->
  fd_lookup F0 (Z_to_bv 64 1) = Some (FdChannel (Z_to_bv 64 1)) ->
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 (Z.of_nat (length bs)) -> tp = Z_to_bv 64 0x5fa550 -> ra = Z_to_bv 64 e_fuzz_ret ->
  0 < d -> Z.of_nat (length bs) < 2^26 -> bytes_at asegs m d bs ->
  ((exists p n, In (p, n) (rt_live RT Σ) /\ p <= d /\ d + Z.of_nat (length bs) <= p + n) \/ bs = []) ->
  rt_frames RT Σ = [] -> (forall p n, In (p, n) (rt_live RT Σ) -> 0 < n) ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE <= LIVE_MAX -> FUZZ_COST <= rt_credit RT Σ ->
  (bv_unsigned s0 < bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  LIB m -> ERR_rep m -> io_ssp m -> ART RT Σ m -> mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo + FUZZ_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_sp0 RT Σ ->
  so_shape so -> OUT_rep so m -> XE m ->
  cpsE asegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_fuzz m)))
    (evw 2 msg ++ evw 1 (so_buf so))
    (EXITc fs0 ALLOCINJ_EXIT).

Definition fuzz_one_cps : Prop :=
  fuzz_one_ret /\ (forall (XE : mem -> Prop) (XE_FP : list (Z * Z)), xe_ok XE XE_FP -> ckexit_contract XE -> fuzz_one_exit XE XE_FP).

End LibIface.
