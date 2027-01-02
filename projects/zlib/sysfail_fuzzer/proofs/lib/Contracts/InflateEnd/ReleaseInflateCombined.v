(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require Spec Behavior Combined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressEndA.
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

Theorem verified : InflateEnd.Spec.contract (InflateEnd.Combined.image AI reserved).
Proof.
  exact (InflateEnd.Combined.lift AI reserved
    (UncompressEndA.inflateEnd_zcA AI reserved shadow errno)).
Qed.

Definition provider : InflateEnd.Behavior.implementation :=
  Total.link InflateEnd.Spec.model (InflateEnd.Combined.image AI reserved) verified
    (InflateEnd.Combined.semantics AI reserved).

Definition finish := InflateEnd.Combined.lower AI reserved (Total.verified provider).
End Link.
