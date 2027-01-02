(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIcHicBX —                    (                           s6: the IcF HIC lemma at B's table).  NEW.
    The HIC premise of RtIcFBXJK.ic_file_BXJK (           ) at B's concrete stack table (W5E.RtStkA), with
    fstk := fun _ => fcstkA, as        's RtIcAXInst.HICF5 states it at A (W5D.RtStkA). It is W5E.RtStkA's HIC_A and
    HICF_A put together; both are closed there by [stkc] at B's constants. For IcW, HIC is W5E.RtStkA.HIC_A as it is. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2ZDefs Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA.
Local Open Scope Z_scope.


(** IcF's stack table at fstk := fcstkA, word for word the HIC that ic_file_BXJK asks at
    cstk := cstkA, zstk := zstkA, fstk := fun _ => fcstkA, icstk := icstkA *)
Lemma HICF_BX :
  0 <= W5E.RtStkA.zstkA ZInflate
  /\ 0 <= W5E.RtStkA.cstkA RCMemcmp
  /\ 0 <= (fun _ : RtM2FileDefs.rt_fcallee => W5E.RtStkA.fcstkA) RFRead
  /\ 112 + W5E.RtStkA.zstkA ZInflate <= W5E.RtStkA.icstkA
  /\ 112 + W5E.RtStkA.cstkA RCMemcmp <= W5E.RtStkA.icstkA
  /\ 112 + (fun _ : RtM2FileDefs.rt_fcallee => W5E.RtStkA.fcstkA) RFRead <= W5E.RtStkA.icstkA.
Proof.
  pose proof W5E.RtStkA.HIC_A as (H1 & H2 & H3 & H4).
  pose proof W5E.RtStkA.HICF_A as (H5 & H6).
  cbv beta. repeat split; assumption.
Qed.
