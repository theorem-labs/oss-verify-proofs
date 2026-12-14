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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.RtM2Defs asan_ubsan_agrees.ZL2W.RtM2MemDefs asan_ubsan_agrees.ZL2W.RtM2ZDefs asan_ubsan_agrees.ZL2W.RtM2Run asan_ubsan_agrees.ZL2W.RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchFullG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchFileG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrClosed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstStk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Fuzz_rt.
Import ListNotations.
Open Scope Z_scope.

Module RMSd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RGXd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module M3Zd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstZ.
Module SKId := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst.
Module GSFd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchFullG.
Module GSFFd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.GSwitchFileG.
Module IBCd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrClosed.

Section D.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (RMSd.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (RGXd.dsrG RMSd.gptr RMSd.gaddr).
Local Notation dsown := (RGXd.dsownG RMSd.gptr).

Lemma deflate_z : rt_deflate_spec z addr env frame client M3Zd.zstk_inst dsr dsown.
Proof.
  first [ exact (GSFd.rt_deflate_brGS cu u2win Z_DEFLATE_STACK eq_refl)
        | (eapply GSFd.rt_deflate_brGS; reflexivity) ].
Qed.

Lemma deflatef_z : rt_deflate_spec_file z addr env frame client M3Zd.zstk_inst dsr dsown.
Proof.
  first [ exact (GSFFd.rt_deflate_file_brGS cu u2win Z_DEFLATE_STACK eq_refl)
        | (eapply GSFFd.rt_deflate_file_brGS; reflexivity) ].
Qed.

Lemma inflate_z : rt_inflate_spec z addr env frame client M3Zd.zstk_inst isr isown.
Proof.
  first [ exact (IBCd.rt_inflate_closed cu u2win Z_INFLATE_STACK eq_refl)
        | (eapply IBCd.rt_inflate_closed; reflexivity) ].
Qed.

Theorem m3_inst_stmt_d :
  rt_bound_spec z addr env frame SKId.cstk_inst ->
  rt_compress2_spec z addr env frame client SKId.cstk_inst ->
  rt_uncompress2_spec z addr env frame client SKId.cstk_inst ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Fuzz_rt.m3_inst_stmt cu u2win SKId.cstk_inst SKId.hstk_inst SKId.fcstk_inst.
Proof.
  intros BOUND COMPRESS2 UNCOMPRESS2.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstStk.m3_inst_stmt_stk cu u2win
           deflate_z deflatef_z inflate_z BOUND COMPRESS2 UNCOMPRESS2).
Qed.
End D.
