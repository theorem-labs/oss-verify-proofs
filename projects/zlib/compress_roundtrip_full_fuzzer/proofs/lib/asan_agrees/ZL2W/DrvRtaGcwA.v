(** * ZL2W.DrvRtaGcwA (          ,           ;               F1): REAL(getcwd)'s cell at ART_A.  NEW.
    The cell is W5A/A/TopA_iodefs' io_ro row for REAL(getcwd) (          ,     F1); [rtaD_gcw] reads it as
    ZL2W/DrvRtaConstsA's rtaD_icpt reads its rows (rtaD_io, drc_ro_row).  User: ZL2W/DrvJRtba's djr_GCW (the
    hypothesis AF_GCW of ZL2W/DiagIoJG at RTBA). *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Frame Cells Step ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.TopA_iodefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA RtSymsA.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** AF_GCW at ART_A: the io_ro row of REAL(getcwd) *)
Lemma rtaD_gcw : forall (Σ : rtsA) (m : mem), ART_A Σ m ->
  ro_cells asegs m (symaddr (RtSymsA.s__ZN14__interception11real_getcwdE + 0x0))
    [C8 (Z_to_bv 64 (symaddr (RtSymsA.s_getcwd + 0x0)))].
Proof.
  intros Σ m HA. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.rtaD_io Σ m HA) as (_ & IRO).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DrvRtaConstsA.drc_ro_row m); [exact IRO|].
  cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.
