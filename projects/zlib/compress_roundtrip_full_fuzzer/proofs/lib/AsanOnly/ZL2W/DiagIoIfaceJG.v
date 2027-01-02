(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoIfaceJG (          ,           ;               item 4 /     section 4, the getcwd part): the v6
    harness's getcwd(buf, 2) at J.  NEW.  STATEMENTS ONLY.
    [getcwd_implJ]: getcwd entered at RtM2FileDefsA.rta_fcallee_pc RFGetcwd (= RtSymsA.s___wrap_getcwd + 0, the jump
    to ASan's __interceptor_getcwd, which calls musl's getcwd through REAL(getcwd) and then checks the written
    string with WRITE_RANGE), with the buffer a client destination of 2 bytes, at the act
    [msys (NGetcwd B 2) (RtMSpec.dec_getcwd_rt B)] (RtMSpec.s_getcwd's node).  The shape is ZL2W/DiagIoJH's
    read_implJH (checked_dst, call_ok, a MUNCH post); the answer is getcwd's: the buffer on success, or NULL with the
    errno cell's word below 2^31, and the act's bool is "NULL with ERANGE" (RtM2FileDefsJK.rta_getcwd_specJK's post).
    User: the getcwd AX instance (RtM2FileDefsJK.rta_getcwd_specJK at RTBA).
               (          , the walk ZL2W/GetcwdWalkJ): the pre gains the buffer's cells (rw_cells, as the AX spec's
    pre has them) and the buffer's place apart from the errno cell and the canary SSP_GUARD: on the ENOENT path musl
    stores the errno after the kernel wrote the buffer, and every path checks getcwd's canary after that write. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2FileDefs
  AsanOnly.ZL2W.RtM2FileDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoIfaceJG.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** GETCWD: getcwd(B, 2) at ASan's wrapper; the act is the node NGetcwd B 2 (RtMSpec.s_getcwd's) *)
Definition getcwd_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (B lo : Z),
  a0 = Z_to_bv 64 B -> a1 = Z_to_bv 64 2 ->
  0 < B -> B + 2 <= 2^47 -> checked_dst RT Σ m sp B 2 -> (exists jk, rw_cells asegs m B [CB 2 jk]) ->
  (B + 2 <= errno_cell tp \/ errno_cell tp + 4 <= B) -> (B + 2 <= SSP_GUARD \/ SSP_GUARD + 8 <= B) ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) -> tp = Z_to_bv 64 TP_A ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NGetcwd B 2)
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_getcwd_rt B)) st
    (fun r st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists (m' : mem) (x : word) (res : Z),
       ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo (bv_unsigned sp)
       /\ ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 res) m' ms'
       /\ munch [(bv_unsigned sp - RT_STACK, bv_unsigned sp); (errno_cell tp, errno_cell tp + 4); (B, B + 2)] m m'
       /\ rw_cells asegs m' (errno_cell tp) [C4 x] /\ (exists jk, rw_cells asegs m' B [CB 2 jk])
       /\ (res = 0 \/ res = B)
       /\ (res = 0 -> bv_unsigned x < 2 ^ 31)
       /\ (r = true <-> (res = 0 /\ x = Z_to_bv 64 34)))
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsA.rta_fcallee_pc
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFGetcwd) m).

End DiagIoIfaceJG.
