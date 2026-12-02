(** * ZL2W.RtIcHicBX —                    (                           s6: the IcF HIC lemma at B's table).  NEW.
    The HIC premise of RtIcFBXJK.ic_file_BXJK (           ) at B's concrete stack table (W5E.RtStkA), with
    fstk := fun _ => fcstkA, as        's RtIcAXInst.HICF5 states it at A (W5D.RtStkA). It is W5E.RtStkA's HIC_A and
    HICF_A put together; both are closed there by [stkc] at B's constants. For IcW, HIC is W5E.RtStkA.HIC_A as it is. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2ZDefs RtM2FileDefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Local Open Scope Z_scope.

Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.

(** IcF's stack table at fstk := fcstkA, word for word the HIC that ic_file_BXJK asks at
    cstk := cstkA, zstk := zstkA, fstk := fun _ => fcstkA, icstk := icstkA *)
Lemma HICF_BX :
  0 <= STK.zstkA ZInflate
  /\ 0 <= STK.cstkA RCMemcmp
  /\ 0 <= (fun _ : RtM2FileDefs.rt_fcallee => STK.fcstkA) RFRead
  /\ 112 + STK.zstkA ZInflate <= STK.icstkA
  /\ 112 + STK.cstkA RCMemcmp <= STK.icstkA
  /\ 112 + (fun _ : RtM2FileDefs.rt_fcallee => STK.fcstkA) RFRead <= STK.icstkA.
Proof.
  pose proof STK.HIC_A as (H1 & H2 & H3 & H4).
  pose proof STK.HICF_A as (H5 & H6).
  cbv beta. repeat split; assumption.
Qed.
