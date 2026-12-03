(** * ZL2W.DiagIoIfaceJSB: the v6 harness's fstat(fd, st) at J.  NEW.  STATEMENTS ONLY.
    [fstat_implJ]: fstat entered at RtM2FileDefsB.rta_fcallee_pc RFFstat (= RtSymsB.s_fstat + 0, musl's fstat, which
    tail-calls fstatat(fd, "", st, AT_EMPTY_PATH)), with the struct a client destination of 128 bytes, at the act
    [msys (NFstat fd kb) (RtMSpec.dec_fstat_rt kb)] (RtMSpec.s_fstat's node) for the kernel's buffer kb in fstatat's
    own frame, 160 bytes below the caller's sp.  The shape is ZL2W/DiagIoIfaceJG's getcwd_implJ (call_ok, a MUNCH
    post over the stack below sp, the errno cell and the struct); the answer is fstat's: 0 or -1, the struct's mode
    word, and the act's bool is "0 with a regular file" (RtM2FileDefsJKB.rta_fstat_specJK's post).
    User: the fstat AX instance (RtM2FileDefsJKB.rta_fstat_specJK at RTBA). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Decode.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prelim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Canon.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoIfaceJSB.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** FSTAT: fstat(fd, SB) at musl's fstat; the act is the node NFstat fd kb (RtMSpec.s_fstat's) at fstatat's buffer *)
Definition fstat_implJ : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (fd SB lo : Z),
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 SB ->
  3 <= fd < 2 ^ 31 -> 0 <= SB -> SB mod 8 = 0 ->
  (forall i, 0 <= i < 128 -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (SB + i)) ->
  (exists jk, rw_cells asegs m SB [CB 128 jk]) ->
  (SB + 128 <= errno_cell tp \/ errno_cell tp + 4 <= SB) -> (SB + 128 <= SSP_GUARD \/ SSP_GUARD + 8 <= SB) ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) -> tp = Z_to_bv 64 TP_A ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.msys (NFstat fd (bv_unsigned sp - 160))
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.dec_fstat_rt (bv_unsigned sp - 160))) st
    (fun r st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists (m' : mem) (x : word) (res MODE : Z) (j1 j2 : list byte),
       ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo (bv_unsigned sp)
       /\ ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 res) m' ms'
       /\ munch [(bv_unsigned sp - RT_STACK, bv_unsigned sp); (errno_cell tp, errno_cell tp + 4); (SB, SB + 128)] m m'
       /\ rw_cells asegs m' (errno_cell tp) [C4 x]
       /\ rw_cells asegs m' SB [CB 16 j1; C4 (Z_to_bv 64 MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32
       /\ (res = 0 \/ res = -1)
       /\ (r = true <-> (res = 0 /\ (Z.land MODE 61440 =? 32768) = true)))
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsB.rta_fcallee_pc
            OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefs.RFFstat) m).

End DiagIoIfaceJSB.
