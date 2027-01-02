(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
Import ListNotations. Local Open Scope Z_scope.

Definition required L fk:=
  FrameOccA.sm_free L fk 0 /\ In [ABase.AMALLOC_PC] (ABase.al_U L).

Lemma listed L fk lb lib :
  required L fk -> FrameOccA.sm_free L (GzCallAU.gz_blocksA lb lib fk) 0 /\ In [ABase.AMALLOC_PC] (ABase.al_U L).
Proof.
  intros [(pos & range & available) malloc]. split;[|exact malloc]. exists pos;split;[exact range|].
  unfold GzCallAU.gz_blocksA;rewrite in_app_iff. intros [found|found];[|contradiction].
  apply in_map_iff in found;destruct found as [[[handle address] size] [equal _]];discriminate equal.
Qed.

Lemma from_listed L fk lb lib :
  FrameOccA.sm_free L (GzCallAU.gz_blocksA lb lib fk) 0 -> In [ABase.AMALLOC_PC] (ABase.al_U L) -> required L fk.
Proof.
  intros (pos & range & available) malloc;split;[|exact malloc]. exists pos;split;[exact range|].
  intros found;apply available;apply in_or_app;now right.
Qed.
