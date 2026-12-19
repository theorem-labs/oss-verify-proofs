(** * J2M3.M3Lf — r3 (            , 2026-11-03 03:5xZ): the [last_flush] walk moved to the shared RT file
      RtParamsLf.v (with pc-inflate's lf_fresh); this file re-exports it, so M3Sf0's [Require Import M3Lf] is
      unchanged.  [DeflateLf] / [deflate_lf] are RtParamsLf's. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Export RtParamsLf.
