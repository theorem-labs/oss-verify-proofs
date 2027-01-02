(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvContractsJ — the driver's callee contracts at J (      ,           ; R1 option 2,             ).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      STATEMENTS ONLY, for the twins' owners: unit-d (VPR, FPR, FWR, EXIT, from their implM cores and W5A's cps),
                   and              (MALLOC, FREE, by W5D/ImplJAProofs.J_path from W5A's RT cps contracts).

    Each is W5D/DrvContractsA's implM contract with one change, the walk-level judgment JM (W5D/ImplJA) in place of
    implM: the pre gains the runtime ghost [Σ] (the same Σ as the pre's ART), and the post receives the ghost [Σ'] of
    the end config.
    - Calls that keep the runtime state (VPR, FPR, FWR) say [Σ' = Σ]; their A-world post is the implM one at Σ.
    - MALLOC / FREE: the implM post's existential runtime state IS the ghost Σ' now.
    - EXIT does not return: any post, as in exit_implA.
    FREE0 / MEMCPY are machine [evt] contracts (no model act); they stay DrvContractsA's, and JM_evt lifts them.
    The J instance ([step], [nexit], [silent], [MR]) is a parameter, as in               's ZL2/RtMainJA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DrvContractsJ.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** VPR: vprintf(FMT_emit, ap) at e_vprintf (DrvContractsA.vprintf_emit0_implA at JM) *)
Definition vprintf_emit0_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (ap lo : Z),
  (forall x so, get_so (set_so so x) = so) -> (forall x so so', set_so so' (set_so so x) = set_so so' x) ->
  a0 = Z_to_bv 64 FMT_emit -> a1 = Z_to_bv 64 ap ->
  rw_cells asegs m ap [C8 (Z_to_bv 64 0)] -> ap = bv_unsigned sp + 24 ->
  OUT_rep (get_so st) m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs (stdout_vprintf get_so set_so pieces_emit_0) st
    (fun _ st' Σ' ms' => Σ' = Σ /\ exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ OUT_rep (get_so st') m' /\ (ERR_rep m -> ERR_rep m'))
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_vprintf m).

(** FPR: fprintf(stderr, fmt, arg) at e_fprintf (DrvContractsA.fprintf_diag_implA at JM) *)
Definition fprintf_diag_implJ : Prop :=
  forall (Σ : rts RT) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (lo : Z),
  a0 = Z_to_bv 64 STDERR_FILE -> diag_argsA RT Σ d m sp lo a1 a2 ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag (St := St) d) st
    (fun _ st' Σ' ms' => Σ' = Σ /\ exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m') /\ st' = st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m).

(** FWR: fwrite(s, |s|, 1, stderr) at e_fwrite (DrvContractsA.fwrite_diag_implA at JM) *)
Definition fwrite_diag_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (s : list Z) (lo : Z),
  (a0 = Z_to_bv 64 (symaddr (RtSymsA.sec_rodata + 0xf6b2)) \/ a0 = Z_to_bv 64 0x15875) ->
  bytes_at asegs m (bv_unsigned a0) (map (fun c => Z_to_bv 8 c) s) -> Forall (fun c => 0 <= c < 256) s ->
  0 < Z.of_nat (length s) <= 64 ->
  a1 = Z_to_bv 64 (Z.of_nat (length s)) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 STDERR_FILE ->
  checked_src RT Σ m sp lo (bv_unsigned a0) (Z.of_nat (length s)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs (stderr_fwrite s : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St unit) st
    (fun _ st' Σ' ms' => Σ' = Σ /\ exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m') /\ st' = st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m).

(** EXIT: exit(code) at e_exit (DrvContractsA.exit_implA at JM), for any post *)
Definition exit_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (code lo : Z)
         (Q : Empty_set -> St -> rts RT -> machine_state -> Prop),
  (forall x so, get_so (set_so so x) = so) -> (forall x so so', set_so so' (set_so so x) = set_so so' x) ->
  (forall x, set_so (get_so x) x = x) ->
  a0 = Z_to_bv 64 code -> 0 <= code < 256 -> tp = Z_to_bv 64 TP_A ->
  (get_so st = stdout_init \/ exists k, (k < 500)%nat /\ get_so st = so_lines k) ->
  OUT_rep (get_so st) m -> ERR_rep m -> XENV m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> io_ssp m ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.exit_model
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.io_S get_so set_so) code) st
           Q
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m).

(** MALLOC / FREE (DrvContractsA.malloc_implA / free_implA at JM): the implM post's runtime state is the ghost Σ' *)
Context {ptrD : Type} (rmalloc : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St (option ptrD))
  (rfree : ptrD -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St unit) (paddr :
    ptrD -> Z).

Definition malloc_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (n lo : Z),
  1 <= n <= 2 ^ 30 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (rmalloc n) st
    (fun r st' Σ' ms' => exists (q : ptrD) (m' : mem),
       r = Some q /\ ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (paddr q)) fc m' ms'
       /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ wr_at asegs m' (paddr q) n /\ acc asegs m' (paddr q) n
       /\ rt_live RT Σ' = (paddr q, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n
       /\ 0 < paddr q /\ paddr q mod 16 = 0 /\ paddr q + n < USTACK_TOP
       /\ get_so st' = get_so st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m).

Definition free_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (q : ptrD) (n lo : Z),
  In (paddr q, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 (paddr q) -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (rfree q) st
    (fun _ st' Σ' ms' => exists (v : word) (m' : mem),
       ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ rt_live RT Σ' = live_remove (paddr q) (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ
       /\ get_so st' = get_so st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).

End DrvContractsJ.
