(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Spec Behavior Combined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressEndA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable shadow : AFreeIshzSAU.AFREE_ISHZ AI.
Variable errno : exists iv, In iv (AMalloc_iface.aci AI) /\
  fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.

Theorem verified : DeflateEnd.Spec.contract (DeflateEnd.Combined.image AI reserved).
Proof.
  exact (DeflateEnd.Combined.lift AI reserved
    (CompressEndA.deflateEnd_zcA AI reserved shadow errno)).
Qed.

Definition provider : DeflateEnd.Behavior.implementation :=
  Total.link DeflateEnd.Spec.model (DeflateEnd.Combined.image AI reserved) verified
    (DeflateEnd.Combined.semantics AI reserved).

Definition finish := DeflateEnd.Combined.lower AI reserved (Total.verified provider).
End Link.
