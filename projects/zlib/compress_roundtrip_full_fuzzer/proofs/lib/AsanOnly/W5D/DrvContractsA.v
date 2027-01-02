(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvContractsA — DRAFT r4 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      r4 (unit-d       ): FWR takes fc : fcsr0 and the RT's two strings         /        ; EXIT the third lens law.
      r3: the driver's MALLOC / FREE as A-world implM twins (malloc_implA / free_implA) over the driver's allocator
      acts (parameters), in place of RtM2DefsA's envAX contracts for the driver's own calls: the driver's state is A's,
      and A3 needs these cores anyway for rta_malloc_spec / rta_free_spec.  Earlier rows unchanged.
      r2: main's FPR / FWR / EXIT twins (fprintf_diag_implA, fwrite_diag_implA, exit_implA) and diag_argsA, for
      unit-d's DiagBridge (built over KH's green twin kht1 in               ); the
      new Section variable XENV is read by exit_implA only (VPR / FREE0 / MEMCPY keep their arguments).
      STATEMENTS ONLY.  UNBUILT until          's KH close note (my views mount live).
      r1 (unit-d       ): VPR gains the get / set laws as premises and drops the so-shape premise.  unit-d's proof
      carries gzio-asan's four RT facts (AF, RIP, AF_SHW, AF_PF) as named premises: on the driver's list until the RT
      instance's owner proves them.

    The callee contracts target_run's implM walk (DrvTRunA) names, at the round-trip ASan image (RtImageA):
    - MALLOC / FREE (r3): [malloc_implA] / [free_implA], the implM twins of W5A's malloc / free contracts over the
      driver's allocator acts (road (A)'s raw_mallocA / raw_freeA).  r0-r2 named RtM2DefsA's envAX contracts here;
      the driver's state between calls is A's, and these cores are A3's first half anyway.
    - FREE0 ([free_null_evtA]): free(NULL).  The machine twin of W5A's [free_null_contract_ok]: ASan's interceptor
      returns at once, with no syscall, so an [evt] walk (no model act: target_run_g's free of [None] is [mret tt]).
    - MEMCPY ([memcpy_evtA]): the payload copy.  The machine twin of W5A's [memcpy_icontract] at e_memcpy: with the
      ranges checked (addressable, in a live block) __asan_memcpy reports nothing, so no syscall (and no model act:
      the copy is not a step of target_run_g).
    - VPR ([vprintf_emit0_implA]): the emit of "0\n".  The implM twin of W5A's [vprintf_emit0_icontract]: plain's
      act (stdout_vprintf get_so set_so pieces_emit_0, Printf_stdio_iface's emit_printf_stmt), the A world's pre / post
      (ART, OUT_rep / ERR_rep, io_ssp, call_ok, rt_after, rt_pres_fp over IO_FP).  unit-d's DiagBridge (         ).
    - the harness: DrvCallA's [rfuzz_one_stmtA] (m3A_stmt at RtEnvAX), applied by DrvFuzzA.
    Each pre / post is W5A's contract's, with the lps-model parts (PMc, fd_lookup) dropped: implM / evt read the
    machine state only, the kernel's answers come through the act's nodes.  main's contracts (fprintf / fwrite /
    exit twins) come with rmain_stmtA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DrvContractsA.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
(** r2: the driver's own statics invariant (W5A D_iface's exit_contract reads it) *)
Variable XENV : mem -> Prop.

(** FREE0: free(NULL) at e_free *)
Definition free_null_evtA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  a0 = Z_to_bv 64 0 -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  evt asegs (fun ms' => exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
                 /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                 /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m')
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).

(** MEMCPY: memcpy(d, s, |bs|) at e_memcpy, the ranges checked and apart *)
Definition memcpy_evtA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (d s : Z) (bs : list byte) (lo : Z),
  a0 = Z_to_bv 64 d -> a1 = Z_to_bv 64 s -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  0 <= d <= 2^47 -> 0 <= s <= 2^47 -> Z.of_nat (length bs) < 2^40 -> bytes_at asegs m s bs ->
  checked_src RT Σ m sp lo s (Z.of_nat (length bs)) -> checked_dst RT Σ m sp d (Z.of_nat (length bs)) ->
  (d + Z.of_nat (length bs) <= s \/ s + Z.of_nat (length bs) <= d) ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  evt asegs (fun ms' => exists m' : mem, ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 d) fc m' ms'
                 /\ rt_after RT Σ (bv_unsigned sp) lo m m'
                 /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) d (Z.of_nat (length bs)) m m'
                 /\ bytes_at asegs m' d bs)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_memcpy m).

(** VPR: vprintf(FMT_emit, ap) at e_vprintf, refining plain's emit act at the model's stdout *)
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Definition vprintf_emit0_implA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (ap lo : Z),
  (* r1 (unit-d's        fit check): the get / set laws, as plain's emit_printf_stmt has them; the so-shape premise
     dropped (only the CPS lift read it) *)
  (forall x so, get_so (set_so so x) = so) -> (forall x so so', set_so so' (set_so so x) = set_so so' x) ->
  a0 = Z_to_bv 64 FMT_emit -> a1 = Z_to_bv 64 ap ->
  rw_cells asegs m ap [C8 (Z_to_bv 64 0)] -> ap = bv_unsigned sp + 24 ->
  OUT_rep (get_so st) m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs (stdout_vprintf get_so
    set_so pieces_emit_0) st
    (fun _ st' ms' => exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ OUT_rep (get_so st') m' /\ (ERR_rep m -> ERR_rep m'))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_vprintf m).

(** ** r2: main's twins (rmain_stmtA's list): FPR and EXIT *)

(** FPR's arguments: plain Printf_stdio_iface.diag_args at the ASan image, with W5A's fprintf_stderr_icontract's facts
    about the string (fp_str: the bytes with their terminator, no inner NUL, short, checked, on the stack above sp,
    with an 8-byte-rounding slack below the stack top); the too-big message's argument is the round trip's cap *)
Definition diag_argsA (Σ : rts RT) (d :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg) (m : mem) (sp : word)
    (lo : Z) (fmtp argw : word) : Prop :=
  match d with
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage s
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DCannotOpen s
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError s =>
      fmtp = Z_to_bv 64 (match d with
                         | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DUsage _ =>
                           FMT_usage
                         | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DCannotOpen
                           _ => FMT_cannot_open
                         | _ => FMT_read_error end)
      /\ exists (bs slack : list byte),
           map bv_unsigned bs = s /\ bytes_at asegs m (bv_unsigned argw) (bs ++ [Z_to_bv 8 0]) /\ ~ In (Z_to_bv 8 0) bs
           /\ Z.of_nat (length bs) < 131072
           /\ checked_src RT Σ m sp lo (bv_unsigned argw) (Z.of_nat (length bs) + 1)
           /\ bv_unsigned sp <= bv_unsigned argw
           /\ bytes_at asegs m (bv_unsigned argw + Z.of_nat (length bs) + 1) slack
           /\ (- (bv_unsigned argw + Z.of_nat (length bs) + 1)) mod 8 <= Z.of_nat (length slack)
           /\ bv_unsigned argw + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DTooBig => fmtp = Z_to_bv 64
    FMT_too_big /\ argw = Z_to_bv 64 67108864
  | _ => False
  end.

(** FPR: fprintf(stderr, fmt, arg) at e_fprintf, refining the round trip's diagnostic (Driver_rt.s_diag, plain FPR's
    act); the model state is unchanged; the A post of W5A's fprintf_stderr_icontract.  Only the four fprintf
    messages (usage, cannot open, read error, too big): DShortHdr / DCfgOverrun are fwrites (FWR below); DOom is
    unreachable (the ASan model's malloc never answers NULL). *)
Definition fprintf_diag_implA : Prop :=
  forall (Σ : rts RT) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (lo : Z),
  a0 = Z_to_bv 64 STDERR_FILE -> diag_argsA Σ d m sp lo a1 a2 ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> bv_unsigned sp <= rt_ceil RT Σ -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag (St := St) d) st
    (fun _ st' ms' => exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m') /\ st' = st)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fprintf m).

(** FWR: fwrite(s, |s|, 1, stderr) at e_fwrite, refining stderr_fwrite s (plain FWR's act; the round trip's
    DShortHdr / DCfgOverrun messages, Driver_rt.s_diag); the model state is unchanged; W5A's fwrite_stderr_icontract's
    pre with the RT's two string addresses (r4; r2 dropped gzio's pair) and its post *)
Definition fwrite_diag_implA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (s : list Z) (lo : Z),
  (* r4 (unit-d       ): the RT's two fwrite strings (the walk is per string, through its aligned shadow blocks) *)
  (a0 = Z_to_bv 64 (symaddr (RtSymsA.sec_rodata + 0xf6b2)) \/ a0 = Z_to_bv 64 0x15875) ->
  bytes_at asegs m (bv_unsigned a0) (map (fun c => Z_to_bv 8 c) s) -> Forall (fun c => 0 <= c < 256) s ->
  0 < Z.of_nat (length s) <= 64 ->
  a1 = Z_to_bv 64 (Z.of_nat (length s)) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 STDERR_FILE ->
  checked_src RT Σ m sp lo (bv_unsigned a0) (Z.of_nat (length s)) ->
  ERR_rep m -> io_ssp m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs (stderr_fwrite s :
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St unit) st
    (fun _ st' ms' => exists (v : word) (m' : mem), ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after RT Σ (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
       /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m') /\ st' = st)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m).

(** EXIT: exit(code) at e_exit, refining plain's exit tail (Exit.exit_from_at_exit's act: the io's exit, stdout's
    flush, then the exit node), for any post (it does not return); W5A's exit_contract's pre *)
Definition exit_implA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (code lo : Z)
         (Q : Empty_set -> St -> machine_state -> Prop),
  (forall x so, get_so (set_so so x) = so) -> (forall x so so', set_so so' (set_so so x) = set_so so' x) ->
  (* r4 (unit-d       ): the third lens law (W5A F_stdio_exit l.76-78) *)
  (forall x, set_so (get_so x) x = x) ->
  a0 = Z_to_bv 64 code -> 0 <= code < 256 -> tp = Z_to_bv 64 TP_A ->
  (get_so st = stdout_init \/ exists k, (k < 500)%nat /\ get_so st = so_lines k) ->
  OUT_rep (get_so st) m -> ERR_rep m -> XENV m ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> io_ssp m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.exit_model
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.io_S get_so set_so) code) st Q
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m).

(** ** r3: the driver's MALLOC / FREE as A-world implM twins (of W5A's malloc_contract_ok / free_contract_ok), over the
    driver's own allocator acts [rmalloc] / [rfree] (road (A)'s A1: RtMSpecA.raw_mallocA / raw_freeA, whose pointer's
    address is [paddr] = snd (fst q)).  The acts are parameters so this file does not read A1's texts.  ASan's malloc
    never answers NULL (its failures are the model's Unr leaves), so the post's result is [Some q].  The range is
    r10's (n <= RT_MALLOC_MAX = 2^30), which             's malloc-range raise (with road (c)) brings to W5A's
    contract.  These are the cores A3 also needs for RtM2DefsA's rta_malloc_spec / rta_free_spec at envAX. *)
Context {ptrD : Type} (rmalloc : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St (option ptrD))
  (rfree : ptrD -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St unit) (paddr :
    ptrD -> Z).

Definition malloc_implA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (n lo : Z),
  1 <= n <= 2 ^ 30 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs (rmalloc n) st
    (fun r st' ms' => exists (Σ' : rts RT) (q : ptrD) (m' : mem),
       r = Some q /\ ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (paddr q)) fc m' ms'
       /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ wr_at asegs m' (paddr q) n /\ acc asegs m' (paddr q) n
       /\ rt_live RT Σ' = (paddr q, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n
       /\ 0 < paddr q /\ paddr q mod 16 = 0 /\ paddr q + n < USTACK_TOP
       /\ get_so st' = get_so st)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m).

Definition free_implA : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (q : ptrD) (n lo : Z),
  In (paddr q, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 (paddr q) -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.implM asegs (rfree q) st
    (fun _ st' ms' => exists (Σ' : rts RT) (v : word) (m' : mem),
       ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ rt_live RT Σ' = live_remove (paddr q) (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ
       /\ get_so st' = get_so st)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).

End DrvContractsA.
