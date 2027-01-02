(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3InstD — three of the six call contracts of m3 at the instance, from the arms in live (          ,
              ).  NEW.

    RtM3InstZ.m3_inst_z and               's RtM3InstStk.m3_inst_stmt_stk keep six call contracts as premises.
    Three of them are already closed arms in live, at the arms' own stacks (= RtM3InstZ.zstk_inst):
    - DEFLATE from M0J/GSwitchFullG.rt_deflate_brGS (the G call arm at             's Dp6_closedG.deflate_in_gG);
    - DEFLATEF from M0J/GSwitchFileG.rt_deflate_file_brGS (the file-mode G arm, same closure);
    - INFLATE from M0J/IBrClosed.rt_inflate_closed (IBrRT2 with its model facts IBrFacts.zfacts_proof).
    Each arm restates the M2 contract at the instance; the lemmas below are the M2 contracts, by conversion.
    m3_inst_stmt_d is Fuzz_rt.m3_inst_stmt at               's stacks with only BOUND, COMPRESS2 and UNCOMPRESS2
    left (unit-d's c2fam arms). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2ZDefs Core.ZL2W.RtM2Run Core.ZL2W.RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.GSwitchFullG Core.M0J.GSwitchFileG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IBrClosed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM3InstZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtStkInst Core.ZL2W.RtM3InstStk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Fuzz_rt.
Import ListNotations.
Open Scope Z_scope.


Section D.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsrG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr).
Local Notation dsown := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsownG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr).

Lemma deflate_z : rt_deflate_spec z addr env frame client
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.GSwitchFullG.rt_deflate_brGS cu u2win
    Z_DEFLATE_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.GSwitchFullG.rt_deflate_brGS;
          reflexivity) ].
Qed.

Lemma deflatef_z : rt_deflate_spec_file z addr env frame client
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.GSwitchFileG.rt_deflate_file_brGS cu
    u2win Z_DEFLATE_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.GSwitchFileG.rt_deflate_file_brGS;
          reflexivity) ].
Qed.

Lemma inflate_z : rt_inflate_spec z addr env frame client
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM3InstZ.zstk_inst isr isown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrClosed.rt_inflate_closed cu u2win
    Z_INFLATE_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IBrClosed.rt_inflate_closed;
          reflexivity) ].
Qed.

Theorem m3_inst_stmt_d :
  rt_bound_spec z addr env frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst
    ->
  rt_compress2_spec z addr env frame client
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst ->
  rt_uncompress2_spec z addr env frame client
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Fuzz_rt.m3_inst_stmt cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.cstk_inst
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.hstk_inst
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtStkInst.fcstk_inst.
Proof.
  intros BOUND COMPRESS2 UNCOMPRESS2.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM3InstStk.m3_inst_stmt_stk cu u2win
           deflate_z deflatef_z inflate_z BOUND COMPRESS2 UNCOMPRESS2).
Qed.
End D.
