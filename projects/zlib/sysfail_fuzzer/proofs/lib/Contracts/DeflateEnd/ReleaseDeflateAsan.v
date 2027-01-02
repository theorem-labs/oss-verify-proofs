(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Spec Behavior Asan.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require CompressEndA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA.
Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable errno : exists iv, In iv (AMalloc_iface.aci AI) /\
  fst iv <= RTlsA.RERRNO_A /\ RTlsA.RERRNO_A + 4 <= snd iv.

Theorem verified : DeflateEnd.Spec.contract (DeflateEnd.Asan.image AI reserved).
Proof.
  exact (DeflateEnd.Asan.lift AI reserved
    (CompressEndA.deflateEnd_zcA AI reserved errno)).
Qed.

Definition provider : DeflateEnd.Behavior.implementation :=
  Total.link DeflateEnd.Spec.model (DeflateEnd.Asan.image AI reserved) verified
    (DeflateEnd.Asan.semantics AI reserved).

Definition finish := DeflateEnd.Asan.lower AI reserved (Total.verified provider).
End Link.
