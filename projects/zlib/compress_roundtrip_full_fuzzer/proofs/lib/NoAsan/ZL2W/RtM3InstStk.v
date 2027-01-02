(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2ZDefs Core.ZL2W.RtM2Run Core.ZL2W.RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.M0J.IRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2ICGenDefs
  Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtM3InstZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.W5P.P.Fuzz_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtStkInst.
Import ListNotations.
Open Scope Z_scope.


Section J.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLX.raddr.
Local Notation env := RtEnvLX.rt_env.
Local Notation frame := RtEnvLX.rt_frame.
Local Notation client := RtEnvLX.rt_client.
Local Notation dsr := (RtM0DRepG.dsrG NoAsan.ZL2.RtMSpec.gptr NoAsan.ZL2.RtMSpec.gaddr).
Local Notation dsown := (RtM0DRepG.dsownG NoAsan.ZL2.RtMSpec.gptr).

(** the call contracts, as RtM3InstZ Section Top names them, at the instance stacks *)
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client NoAsan.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client NoAsan.ZL2W.RtM3InstZ.zstk_inst dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client NoAsan.ZL2W.RtM3InstZ.zstk_inst isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame RtStkInst.cstk_inst.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client RtStkInst.cstk_inst.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client RtStkInst.cstk_inst.

Theorem m3_inst_stmt_stk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.W5P.P.Fuzz_rt.m3_inst_stmt cu
  u2win
  RtStkInst.cstk_inst RtStkInst.hstk_inst RtStkInst.fcstk_inst.
Proof using CE__ RN__ cu u2win DEFLATE DEFLATEF INFLATE BOUND COMPRESS2 UNCOMPRESS2.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.W5P.P.Fuzz_rt.m3_inst_stmt. intros.
  eapply (NoAsan.ZL2W.RtM3InstZ.m3_inst_z cu u2win RtStkInst.cstk_inst RtStkInst.hstk_inst RtStkInst.icstk_inst
    RtStkInst.fcstk_inst);
    first [ exact RtStkInst.fcstk_inst_FCSTK
          | exact (RtStkInst.inst_HRI 0 ltac:(cbv; split; discriminate))
          | exact RtStkInst.inst_HIC | exact RtStkInst.inst_HDS | exact RtStkInst.inst_HRE | exact RtStkInst.inst_HSD
          | exact RtStkInst.inst_CSTK_MALLOC | exact RtStkInst.inst_CSTK_FREE
          | exact DEFLATE | exact DEFLATEF | exact INFLATE | exact BOUND | exact COMPRESS2 | exact UNCOMPRESS2
          | exact RtStkInst.inst_HICF | eassumption ].
Qed.
End J.
