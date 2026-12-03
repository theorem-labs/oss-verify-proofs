(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
Open Scope Z_scope.

Theorem srep_def_zs_okU : forall (m : bv 64 -> option (bv 8)) (L : N -> option MallocBlocks.block) (HA : Z -> option Z)
    (pv : Z) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
  exists S : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.zsrep m pv S z.
Proof.
  intros m L HA pv z ds (ds' & _ & (S & p & gh & ZS & _) & _).
  exists S.
  exact ZS.
Qed.
