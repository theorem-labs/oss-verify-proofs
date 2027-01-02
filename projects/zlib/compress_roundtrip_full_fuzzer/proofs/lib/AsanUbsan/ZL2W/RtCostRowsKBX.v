(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtCostRowsKBX — B's run_init cost row NL_HRI (MemBX l.208 / FileBX l.219) at the B instance (            ,
                ;           s3,           's map row 9).  NEW.
    [HRI_BX]:             's RtRunInitKB.cost_riAX O pl R PL (      ) reads only the plan, and equals RtCostRowsBX's
    written-out budget [ri_bBX pl]; so NL_HRI holds at ri_bB := ri_bBX (A's HRI_AX at ri_bAX).  Split from RtCostRowsBX
    so that text reads no        row. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtCostRowsBX
  AsanUbsan.ZL2W.RtRunInitKB AsanUbsan.ZL2W.RtDinitBXJK AsanUbsan.ZL2W.RtIinitBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
Import ListNotations.
Local Open Scope Z_scope.

Lemma HRI_BX : forall (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) pl
  R PL,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtRunInitKB.cost_riAX O pl R PL
  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtCostRowsBX.ri_bBX pl.
Proof.
  intros O pl R PL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtCostRowsBX.ri_bBX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtRunInitKB.cost_riAX,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtRunInitKB.cost_msAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtRunInitKB.cost_maAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtDinitBXJK.dinit_costAX,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtIinitBXJK.iinit_costAX.
  lia.
Qed.
