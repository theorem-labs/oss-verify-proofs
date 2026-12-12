(** * ZL2W.RtM3UInstStkM — RtM3UInstStk.m3u_inst_stmt_stk with the malloc slot RMALLOC62 discharged (       ,
                ; note-1803).  NEW.

    The premises left are other owners' rows only: the stream reps and their keep laws, the zlib calls' contracts
    (       's M0J UBSan twins), BOUND / COMPRESS2 / UNCOMPRESS2 (       's RtCallee* twins) and SD (ubsan-sd-r2). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs ubsan_agrees.Gz.GzRel ubsan_agrees.Gz.GzContracts ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU RtM2UDefs RtM2UMemDefs RtM2UZDefs RtM2URun RtEnvLXU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require UU_rt_settings_decode RtTopUStmt RtM3UInstZ RtStkInstU RtM3UInstStk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2L Require RtHeapCU62.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).

(* kitfix4 alias stage: Module RMSm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)

Section StkM.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLXU.raddr.
Local Notation env := RtEnvLXU.rt_env.
Local Notation frame := RtEnvLXU.rt_frame.
Local Notation client := RtEnvLXU.rt_client.
Local Notation zstk := RtM3UInstZ.zstk_instU.
Local Notation cstk := RtStkInstU.cstk_instU.

Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk dsr dsown.
Hypothesis IINIT : rt_iinit_spec z addr env frame client zstk isr isown.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk isr isown.
Hypothesis DEND : rt_dend_spec z addr env frame client zstk dsr dsown.
Hypothesis IEND : rt_iend_spec z addr env frame client zstk isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis SD : UU_rt_settings_decode.rtu_settings_decode_stmt.

Theorem m3u_inst_stmt_stkM :
  RtTopUStmt.m3u_inst_stmt cu u2win RtStkInstU.cstk_instU RtStkInstU.hstk_instU RtStkInstU.fcstk_instU.
Proof using CE__ RN__ cu u2win dsr isr dsown isown DSR_K ISR_K DINIT IINIT DEFLATE DEFLATEF INFLATE DEND IEND BOUND COMPRESS2 UNCOMPRESS2 SD.
  eapply (RtM3UInstStk.m3u_inst_stmt_stk cu u2win dsr isr dsown isown DSR_K ISR_K);
    first [ exact RtHeapCU62.rmalloc_stmt62_ok | eassumption ].
Qed.

End StkM.
