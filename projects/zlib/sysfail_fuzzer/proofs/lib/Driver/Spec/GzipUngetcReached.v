(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
Local Open Scope Z_scope.

Definition slot (d:dstate AsanCtrl.aptr zt zobj) g :=
  DriverGzipFrames.slots (d_h d) /\
  exists idx, (idx<16)%N /\ DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g).

Lemma read_conditions d g : slot d g -> gz_mode g=GZ_READ ->
  (gz_how g<>COPY -> gz_eof g<>0 -> gz_again g=0 \/ gz_avail_in g=0) /\
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0).
Proof.
  intros [[eof fresh] [idx [_ handle]]] mode.
  exact (conj (eof idx g handle mode) (proj1 (fresh idx g handle mode))).
Qed.
