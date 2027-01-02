(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         slia pin shim: the B donor's named slia_W5R_P_Z_dkitG over the tree's W5R/P/Z_dkitG.v (tactic only, no global override) *)
(** * W5R.P.Z_dkitG — Z_dkit's layout tactics at every deflateInit2 geometry (mmap-port,           ; geometry pin
      sample, layer (i);           s3: NON-breaking, beside Z_dkit, whose tactics keep the old sizes)

    The layout facts of [Z_drepG] ([dlay_okG L WS HS LB], [dlay_belowG], [dio_sepG]) opened and used the way Z_dkit
    opens [dlay_ok]: [dlay_rangesG] / [lay_openG] / [below_openG] / [io_openG]; the separation tactics [k1_zsepG_fast]
    (the lgo / iog fields in place of the lo / io ones), added to [slia] next to Z_dkit's; [open_DSTG] for the 17 fields of
    [DSTxG]; [open_winG] / [open_pendG] / [open_u16G] for the four buffers at the state's sizes; [tr_groupsG], Z_dkit's
    [tr_groups] plus the four G buffers.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.

Ltac slia_W5R_P_Z_dkitG :=
  first [ exact I | k1_zsep_fast | k1_zsepG_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | k1_zsep_fast | k1_zsepG_fast | lia | zsep | zsepG ] ]
        | lia ].
