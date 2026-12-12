(** * ZL2W.RtM3InstStk —                           (          s5: the stack-budget premises). NEW, DRAFT over
               ovl/m3i ZL2W/RtM3InstZ.v ee0b74fe.

    W5P Fuzz_rt.[m3_inst_stmt] at the instance stacks of ZL2W.RtStkInst (cstk_inst / hstk_inst / fcstk_inst, icstk
    icstk_inst), from            RtM3InstZ.[m3_inst_z].  Every stack-budget premise (FCSTK, HRI, HIC, HDS, HRE, HSD,
    CSTK_MALLOC, CSTK_FREE, HICF) is a RtStkInst (      ) lemma; the six call contracts (DEFLATE,
    DEFLATEF, INFLATE, BOUND, COMPRESS2, UNCOMPRESS2) stay premises (their producers own them).  With
    RtStkInst.cstk_inst_fit / hstk_inst_fit / fcstk_inst_fit (unit-d main_rt_closed CST / HST / FST), the stack budgets
    leave the top. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2ICGenDefs RtM2FileDefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Fuzz_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst.
Import ListNotations.
Open Scope Z_scope.

Module RMSj := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RGXj := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module M3Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3InstZ.
Module SKI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtStkInst.

Section J.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (RMSj.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (RGXj.dsrG RMSj.gptr RMSj.gaddr).
Local Notation dsown := (RGXj.dsownG RMSj.gptr).

(** the call contracts, as RtM3InstZ Section Top names them, at the instance stacks *)
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client M3Z.zstk_inst dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client M3Z.zstk_inst dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client M3Z.zstk_inst isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame SKI.cstk_inst.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client SKI.cstk_inst.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client SKI.cstk_inst.

Theorem m3_inst_stmt_stk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Fuzz_rt.m3_inst_stmt cu u2win
  SKI.cstk_inst SKI.hstk_inst SKI.fcstk_inst.
Proof using CE__ RN__ cu u2win DEFLATE DEFLATEF INFLATE BOUND COMPRESS2 UNCOMPRESS2.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Fuzz_rt.m3_inst_stmt. intros.
  eapply (M3Z.m3_inst_z cu u2win SKI.cstk_inst SKI.hstk_inst SKI.icstk_inst SKI.fcstk_inst);
    first [ exact SKI.fcstk_inst_FCSTK
          | exact (SKI.inst_HRI 0 ltac:(cbv; split; discriminate))
          | exact SKI.inst_HIC | exact SKI.inst_HDS | exact SKI.inst_HRE | exact SKI.inst_HSD
          | exact SKI.inst_CSTK_MALLOC | exact SKI.inst_CSTK_FREE
          | exact DEFLATE | exact DEFLATEF | exact INFLATE | exact BOUND | exact COMPRESS2 | exact UNCOMPRESS2
          | exact SKI.inst_HICF | eassumption ].
Qed.
End J.
