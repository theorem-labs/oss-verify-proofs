(** * ZL2L.RtHeapCU62 — RtHeapCU's named slot RMALLOC62 DISCHARGED (       ,           ; note-1726,        's       
      NEW-rows word).  NEW.

    [rmalloc_stmt62_ok]: the UBSan mallocng spec at n < 2^62, from W5U/MallocU62/RF_malloc_spec.rmalloc_spec (unit-d's
    widened W5P/MallocP chain relocated to RtImageU, over live W5U/MallocU's unchanged kit).  RtHeapCU's
    [rmalloc_stmt62] and W5U/MallocU62/RMalloc_iface62's are the same statement word for word (both over W5U's
    definitions at RtImageU), so the proof is the conversion. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2L Require RtHeapCU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU62.RMalloc_iface62.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU62.RF_malloc_spec.

Section S.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem rmalloc_stmt62_ok : RtHeapCU.rmalloc_stmt62.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU62.RF_malloc_spec.rmalloc_spec. Qed.

End S.
