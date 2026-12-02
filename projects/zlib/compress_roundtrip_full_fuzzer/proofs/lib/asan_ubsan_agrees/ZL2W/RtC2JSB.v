(* B twin (            ,           ): carry round j3's               md5                                  as ZL2W.RtC2JSB (              ) *)
(*               (          ): ZL2W/RtC2JS.v from ZL2W/RtC2JS.v, stage md5                                  *)
(** * ZL2W.RtC2JS — STATEMENT ONLY: compress2 at J on the ASan round-trip image (              ,           ; FUZZJ
      share (B),           route (a) /               (R)).  NEW.  No proof here: ZL2W/RtC2J proves [compress2_JStmt];
    the K lift (callk at rta_compress2_specJK) takes it as a Section hypothesis.
    - The act is the K spec's: [zc_compress2 (rzc_specA cu u2win) src cl lv] (RtMSpecA l.270-283).
    - The pre is W5A/A/Zc_iface.rcompress2_cpsA's (c14), at J: the destination chunk (C, cl) live, the destLen cell
      PL in a frame ([zlen_cell]), the source in a live chunk, level -1 .. 9, input up to RT_INPUT_CAP (2^28),
      cl = zc_bound n (compressBound), the c14 wrapper env [zhc_env] at [ZC2J_STACK], LIB_A, five free live slots,
      credit [ZC2J_COST].
    - The post: the K spec's (return code; on 0 the bytes and the length cell), c14's frame lines, the live list up to
      permutation (deflateEnd frees in reverse order), frames / sp0 / vsh kept, the stdout state kept. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtDeflKitCB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.

(** the stack the walk needs below sp (c14's wrapper room) and its credit: SM2 / memset (1 + 64), deflateInit2_'s five
    blocks (at most 5 * ZCA_BLK_COST + 16 at 15 / 8), one deflate call over fewer than 2^31 input bytes (RtDeflKitCB.CD_AX),
    deflateEnd *)
Definition ZC2J_STACK : Z := ZHC_WRAP_STACK.
Definition ZC2J_COST : Z := 65 + (5 * ZCA_BLK_COST + 16) + RtDeflKitCB.CD_AX + ZA_END_COST.

Section C2JS.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Definition c2J_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    (C cl PL : Z) (s : PState) : (Z * list Z) -> PState -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' =>
    (exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (fst r)) m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(C, C + cl); (PL, PL + 8)] m m'
       /\ (fst r = 0 ->
           bytes_at asegs m' C (to_bytes (snd r)) /\ Forall (fun x => 0 <= x < 256) (snd r)
           /\ zlength (snd r) <= cl /\ rw_cells asegs m' PL [C8 (wz (zlength (snd r)))])
       /\ wr_at asegs m' C cl /\ (exists bs : list byte, Z.of_nat (length bs) = cl /\ bytes_at asegs m' C bs)
       /\ LIB_A m')
    /\ Permutation (rt_live RT Σ') (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ - ZC2J_COST <= rt_credit RT Σ'
    /\ ps_so s' = ps_so s.

Definition compress2_JStmt : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (C cl PL NI n lv : Z) (src oldc : list Z) (lo : Z) (s : PState),
  a0 = wz C -> a1 = wz PL -> a2 = wz NI -> a3 = wz n -> a4 = wz lv -> tp = wz TP_A ->
  bytes_at asegs m C (to_bytes oldc) -> zlength oldc = cl -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  (* the destination apart from the shadow (deflate's output room; envAX's apart_shA of an owned block) *)
  (C + cl <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad 0
   \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad 0x800000000000 <= C) ->
  zlen_cell RT Σ m PL cl ->
  bytes_at asegs m NI (to_bytes src) -> Forall (fun x => 0 <= x < 256) src -> zlength src = n -> 0 <= NI ->
  (* the source in a live chunk, or empty anywhere (                the K pre cinpAX's image case) *)
  (in_chunk (rt_live RT Σ) NI n \/ (n = 0 /\ NI < 2 ^ 64)) ->
  (NI + n <= C \/ C + cl <= NI) ->
  0 <= n <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.RT_INPUT_CAP ->
  cl = RMP.zc_bound (RMSA.rzc_specA cu u2win) n -> -1 <= lv <= 9 ->
  zhc_env RT Σ m sp lo ZC2J_STACK -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZC2J_COST <= rt_credit RT Σ ->
  JM step nexit silent MR RT (St := PState) (RMP.zc_compress2 (RMSA.rzc_specA cu u2win) src cl lv) s
    (c2J_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m C cl PL s) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              e_compress2 m).
End C2JS.
