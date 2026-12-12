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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImage RtM2Defs RtM2MemDefs RtM2ZDefs RtM2Run RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2ICGenDefs RtM2FileDefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Fuzz_rt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module RMSj := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RGXj := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG expanded *)
(* kitfix4 alias stage: Module M3Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ expanded *)
(* kitfix4 alias stage: Module SKI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst expanded *)

Section J.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.dsrG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr).
Local Notation dsown := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.dsownG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr).

(** the call contracts, as RtM3InstZ Section Top names them, at the instance stacks *)
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ.zstk_inst isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst.

Theorem m3_inst_stmt_stk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Fuzz_rt.m3_inst_stmt cu u2win
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.hstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.fcstk_inst.
Proof using CE__ RN__ cu u2win DEFLATE DEFLATEF INFLATE BOUND COMPRESS2 UNCOMPRESS2.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Fuzz_rt.m3_inst_stmt. intros.
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM3InstZ.m3_inst_z cu u2win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.cstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.hstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.icstk_inst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.fcstk_inst);
    first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.fcstk_inst_FCSTK
          | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HRI 0 ltac:(cbv; split; discriminate))
          | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HIC | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HDS | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HRE | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HSD
          | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_CSTK_MALLOC | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_CSTK_FREE
          | exact DEFLATE | exact DEFLATEF | exact INFLATE | exact BOUND | exact COMPRESS2 | exact UNCOMPRESS2
          | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtStkInst.inst_HICF | eassumption ].
Qed.
End J.
