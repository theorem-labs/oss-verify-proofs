(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require SrepHaxU.
Open Scope Z_scope.

Theorem srep_def_HA_ok : forall m L (HA HA' : Z -> option Z) pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
  (forall k a, HA k = Some a -> HA' k = Some a) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds H X.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SrepHaxU.srep_def_hz_monoSU _ _ _ m L HA HA' pv z ds H
           (fun x h _ E => X x h E)).
Qed.
