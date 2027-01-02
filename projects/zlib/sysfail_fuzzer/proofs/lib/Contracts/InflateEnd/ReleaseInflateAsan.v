(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require Spec Behavior Asan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressEndA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA.
Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable errno : exists iv, In iv (AMalloc_iface.aci AI) /\
  fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.

Theorem verified : InflateEnd.Spec.contract (InflateEnd.Asan.image AI reserved).
Proof.
  exact (InflateEnd.Asan.lift AI reserved
    (UncompressEndA.inflateEnd_zcA AI reserved errno)).
Qed.

Definition provider : InflateEnd.Behavior.implementation :=
  Total.link InflateEnd.Spec.model (InflateEnd.Asan.image AI reserved) verified
    (InflateEnd.Asan.semantics AI reserved).

Definition finish := InflateEnd.Asan.lower AI reserved (Total.verified provider).
End Link.
