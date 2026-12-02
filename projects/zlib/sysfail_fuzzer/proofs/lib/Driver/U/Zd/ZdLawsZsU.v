(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
Open Scope Z_scope.

Theorem srep_def_zsh_ok : forall m L (HA : Z -> option Z) pv z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def m L HA pv z ds ->
  exists za zf S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZRepU.zsrep_hz za zf m pv S z.
Proof.
  intros m L HA pv z ds (ds' & _ & (S & p & gh & ZS & _) & _).
  exists OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_fa_zalloc_hook, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_fa_zfree_hook, S.
  exact ZS.
Qed.
