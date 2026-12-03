(** * ZL2W.DiagIoIfaceJF (          ,           ; group JK2): the round-trip harness's STREAM open at J.  NEW.
    STATEMENTS ONLY.  ZL2W/DiagIoIfaceJ's [open_implJ] word for word (the same imports, Section and pre), with two
    changes that the v6 harness's stream open needs:
    - the flags premise is [a1 = Z_to_bv 64 RT_O_FLAGS] (O_RDONLY | O_NOFOLLOW | O_NONBLOCK, the harness's open of the
      v6 walk; RtM2FileDefsJK         's rta_open_specJK), not [a1 = Z_to_bv 64 0];
    - the act is the model's stream-open node [msys (NOpen s) dec_open] (ZL2/RtMSpec.s_open; Lib/Nodes' NOpen, the
      no-follow stream open whose at_node takes the flags word by open_v5_flags), not [NOpenR s]: since         's
      CALL C, DiagIoIfaceJ's open_implJ is the DRIVER main's read-only openat (NOpenR), which s_open does not name.
    User: ZL2W/RtOpenAXJK (Hypothesis OPNJ), and through it ZL2W/RtM2FileAX's OPNJ. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ITree Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM2FileDefs.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoIfaceJF.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** STREAM OPEN: open(path, RT_O_FLAGS) at e_open; the act is the node NOpen s (RtMSpec.s_open's) *)
Definition open_implJF : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (st : St) (path : Z) (s : list byte) (lo : Z),
  a0 = Z_to_bv 64 path -> a1 = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2FileDefs.RT_O_FLAGS ->
  bytes_at asegs m path (s ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) s ->
  path_has_slash s = false ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (exists v, rw_cells asegs m (errno_cell tp) [C4 v]) ->
  ssp_cells m -> ART RT Σ m -> mem_inv asegs m ->
  tp = Z_to_bv 64 TP_A -> (path + Z.of_nat (length s) + 1 <= lo \/ bv_unsigned sp <= path) ->
  JMs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys (NOpen s) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.dec_open) st
    (fun r st' Σ' ms' => Σ' = Σ /\ st' = st /\ exists m' : mem,
       match r with
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.SErr e =>
           ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (-1)) m' ms'
           /\ musl_after RT Σ (bv_unsigned sp) lo [(errno_cell tp, errno_cell tp + 4)] m m'
           /\ rw_cells asegs m' (errno_cell tp) [C4 (Z_to_bv 64 e)]
       | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Decode.SVal fd =>
           ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 fd) m' ms'
           /\ musl_after RT Σ (bv_unsigned sp) lo [] m m'
       end)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).

End DiagIoIfaceJF.
