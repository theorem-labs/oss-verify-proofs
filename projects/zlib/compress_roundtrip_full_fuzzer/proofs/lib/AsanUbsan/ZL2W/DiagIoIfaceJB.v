(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (       ,           ; RtM2FileBX stage 2):                   (       's             ) over                    , md5                                  *)
(** * ZL2W.DiagIoIfaceJB (unit-d,           ; R1 option 2,       's        ask): main's I/O callees at J.  NEW.
    STATEMENTS ONLY.  Each is ZL2W/DiagIoIfaceA's implM contract (r0,         ) with one change, the walk-level
    judgment JM (W5D/ImplJA, 231fdfe9) in place of implM, by       's rule (W5D/DrvContractsJ):
    - the pre gains the runtime ghost [Σ] (the same Σ as the pre's ART);
    - the post receives the end config's ghost [Σ'].  All three calls keep the runtime state, so each post is
      [Σ' = Σ /\ <the implM post, word for word>].
    - OPEN  ([open_implJ]):  open(path, O_RDONLY) at e_open, the node NOpen s;
    - READ  ([read_implJ]):  read(fd, read_stage, cnt) at e_read, the node NRead fd g_read_stage cnt;
    - CLOSE ([close_implJ]): close(fd) at e_close, the node NClose fd.
    The pres are DiagIoIfaceA's, with ONE premise added (r1): OPEN's path has no slash ([path_has_slash s = false],
    Lib/Nodes' and NodesRt's nsafe for NOpen).  implM needed none, because it never asks how the kernel answers.  J
    does.  lps answers a path with a slash by a separate spec (Sys/Fs/Open.v openat_sep_spec), whose answer can differ
    from the node's (nstep_rt: ENOENT or the key's file) or be Unmodeled, which is the error transition; there no J
    triple can hold.  READ and CLOSE need none (their nsafe is True).  The J instance ([step], [nexit], [silent], [MR]) is a parameter, as
    in DrvContractsJ and               's ZL2/RtMainJA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoIfaceJB.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** OPEN: open(path, O_RDONLY) at e_open (DiagIoIfaceA.open_implA at JM).           (CALL C, lps         ): the act
    is the node NOpenR, the v6 driver main's read-only openat (Spec/Driver, W5P/P/Driver_rt; DiagIoIfaceB's
    open_implA likewise); NOpen is the v5 harness's node. *)
Definition open_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (path : Z) (s : list byte) (lo : Z),
  a0 = Z_to_bv 64 path -> a1 = Z_to_bv 64 0 ->
  bytes_at asegs m path (s ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) s ->
  path_has_slash s = false ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m ->
  tp = Z_to_bv 64 TP_A -> (path + Z.of_nat (length s) + 1 <= lo \/ bv_unsigned sp <= path) ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NOpenR s)
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_open) st
    (fun r st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists m' : mem,
       match r with
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.SErr e =>
           ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m' ms'
           /\ musl_after RT Σ (bv_unsigned sp) lo [(errno_cell tp, errno_cell tp + 4)] m m'
           /\ rw_cells asegs m' (errno_cell tp) [C4 (Z_to_bv 64 e)]
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.SVal fd =>
           ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 fd) m' ms'
           /\ musl_after RT Σ (bv_unsigned sp) lo [] m m'
       end)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).

(** READ: read(fd, read_stage, count) at e_read (DiagIoIfaceA.read_implA at JM) *)
Definition read_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (fd count lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 g_read_stage -> a2 = Z_to_bv 64 count ->
  3 <= fd < 2^32 -> 0 < count <= 65536 -> checked_dst RT Σ m sp g_read_stage count ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NRead fd g_read_stage count)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read g_read_stage count)) st
    (fun a st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists m' : mem, rt_after RT Σ (bv_unsigned sp) lo m m' /\
       match a with
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdErr _ =>
           ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) fc m' ms'
           /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(errno_cell tp, errno_cell tp + 4)] m m'
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdData bs =>
           ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (Z.of_nat (length bs))) fc m' ms'
           /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
                         [(g_read_stage, g_read_stage + Z.of_nat (length bs))] m m'
           /\ bytes_at asegs m' g_read_stage bs
       end)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_read m).

(** CLOSE: close(fd) at e_close (DiagIoIfaceA.close_implA at JM); the return value is left free *)
Definition close_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (fd lo : Z),
  a0 = Z_to_bv 64 fd -> 3 <= fd < 2^31 ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NClose fd)
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_close) st
    (fun _ st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists (v : word) (m' : mem),
       ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
       /\ musl_after RT Σ (bv_unsigned sp) lo [(errno_cell tp, errno_cell tp + 4)] m m')
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_close m).

End DiagIoIfaceJB.
