(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
Local Open Scope Z_scope.

Definition srep_def_zc0P (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) : Prop :=
  ZdRepP.srep_def_h ZRepP.HK_ZC m L HA pv z ds /\ ds_gzhead ds = 0.
