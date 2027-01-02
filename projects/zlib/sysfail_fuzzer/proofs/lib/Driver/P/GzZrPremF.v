(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0b GzZrC0d GzZrTopC GzZrPrem.
Open Scope Z_scope.

Theorem f2g8 : GzZrC0d.F2G8_stmt.
Proof. exact (GzZrPrem.f2g8_of_drain DeflMuFuel.dloop_fuel). Qed.

Section ZeroTopP.
  Context {rc : runConstT}.

  Theorem gz_zero_at_c2 : forall (Dz Tz Dc Tc Di Ti : Z),
    GzZrC0b.zcomp_at5 Dc Tc -> GzZrC0b.zinit_at5 Di Ti ->
    48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz /\ 7 + Tc <= Tz ->
    GzZrC0b.zzero_at5 Dz Tz.
  Proof.
    intros Dz Tz Dc Tc Di Ti HCOMP HINIT HB.
    exact (GzZrTopC.gz_zero_at_c Dz Tz Dc Tc Di Ti HCOMP HINIT f2g8 GzZrPrem.want8 HB).
  Qed.
End ZeroTopP.
