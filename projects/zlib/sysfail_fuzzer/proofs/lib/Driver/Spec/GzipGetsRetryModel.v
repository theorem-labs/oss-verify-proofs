(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzErrorS GzReadFuel GzGetsM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
Local Open Scope Z_scope.

Definition tail n g := gzgets_siteP_prefix.K1m n GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g).

Lemma split_retry n g f sf hk gh :
  (1<=n)%Z -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  ZIface.sbind (GzErrorS.gz_error_h hk g 0 None) (fun h=>gzgets_siteP_prefix.K1m n f sf h hk) gh =
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f n g gh.
Proof.
  intros width mode retry. unfold GzGetsM.gzgets_m.
  rewrite (proj2 (Z.ltb_ge n 1) width),mode,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) retry).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL gzgets_siteP_prefix.RESTm gzgets_siteP_prefix.skl.
Lemma without_skip n g h hk gh :
  gz_skip h=0 -> tail n g h hk gh = gzgets_siteP_prefix.RESTm n GzReadM.GZ_RD_FUEL (0,h) hk gh.
Proof. intros none. unfold tail,gzgets_siteP_prefix.K1m;rewrite none,Z.eqb_refl;reflexivity. Qed.

Lemma with_skip n g h hk gh :
  gz_skip h<>0 -> tail n g h hk gh = gzgets_siteP_prefix.SKm n GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) h hk gh.
Proof. intros pending. unfold tail,gzgets_siteP_prefix.K1m;rewrite (proj2 (Z.eqb_neq _ _) pending);reflexivity. Qed.
