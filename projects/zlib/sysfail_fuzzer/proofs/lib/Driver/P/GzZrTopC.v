(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0 GzZrC0b GzZrC0d GzZrTop.
Open Scope Z_scope.

Lemma cnz_placed : GzZrC0.CNZ_stmt.
Proof. exact GzCompRunPf.comp_m_nz. Qed.

Section ZeroTopC.
  Context {rc : runConstT}.

  Theorem gz_zero_at_c : forall (Dz Tz Dc Tc Di Ti : Z),
    GzZrC0b.zcomp_at5 Dc Tc -> GzZrC0b.zinit_at5 Di Ti -> GzZrC0d.F2G8_stmt ->
    (forall g, gz_wok g -> 8 <= gz_want g) ->
    48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz /\ 7 + Tc <= Tz ->
    GzZrC0b.zzero_at5 Dz Tz.
  Proof.
    intros Dz Tz Dc Tc Di Ti HCOMP HINIT F2G8 WANT8 HB.
    exact (GzZrTop.gz_zero_at Dz Tz Dc Tc Di Ti HCOMP HINIT cnz_placed F2G8 WANT8 HB).
  Qed.
End ZeroTopC.
