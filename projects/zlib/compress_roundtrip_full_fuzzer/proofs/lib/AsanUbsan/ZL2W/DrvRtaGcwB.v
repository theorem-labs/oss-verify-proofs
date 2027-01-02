(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DrvRtaGcwB: the cell of getcwd's stored real-function pointer at the runtime invariant.
    The cell is a read-only row of the runtime's io cells; [rtaD_gcw] reads it from the invariant as the other
    constant rows are read (rtaD_io, drc_ro_row).  It discharges the hypothesis AF_GCW of the getcwd J proof at the
    concrete runtime. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.DrvRtaConstsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtSymsB.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma rtaD_gcw : forall (Σ : rtsA) (m : mem), ART_A Σ m ->
  ro_cells asegs m (symaddr (RtSymsB.s__ZN14__interception11real_getcwdE + 0x0))
    [C8 (Z_to_bv 64 (symaddr (RtSymsB.s_getcwd + 0x0)))].
Proof.
  intros Σ m HA. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvRtaConstsB.rtaD_io
    Σ m HA) as (_ & IRO).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.DrvRtaConstsB.drc_ro_row m); [exact
    IRO|].
  cbv [io_ro]; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.
