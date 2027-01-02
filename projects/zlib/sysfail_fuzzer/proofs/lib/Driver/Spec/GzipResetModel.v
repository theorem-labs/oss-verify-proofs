(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzCompModelL GzErrorS StrError ZHooksS.
Local Open Scope Z_scope.
#[local] Abbreviation hk := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation comp := (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m).

Lemma reset_work g ext flush gh :
  gz_size g <> 0 -> gz_direct g = 0 -> gz_finish g = 0 -> gz_reset g <> 0 ->
  (gz_avail_in g <> 0 \/ flush <> 0) ->
  comp g ext flush gh = comp (GzCompModelL.comp_g0 g) ext flush gh.
Proof.
  intros size direct finish reset work.
  pose proof (proj2 (Z.eqb_neq _ _) reset) as pending.
  assert (fields : gz_size (GzCompModelL.comp_g0 g) = gz_size g /\
                   gz_direct (GzCompModelL.comp_g0 g) = gz_direct g /\
                   gz_reset (GzCompModelL.comp_g0 g) = 0).
  { unfold GzCompModelL.comp_g0, GzWrite_m.reset_strm. rewrite pending.
    destruct (gz_strm g) as [|z ds|z ds]; try (repeat split; reflexivity).
    destruct (Api14.deflateReset14_m ds (ZIface.mkZCall nil 0 z)); repeat split; reflexivity. }
  destruct fields as (size' & direct' & reset').
  rewrite !GzCompModelL.comp_x_tail by
    first [assumption | now rewrite size' | now rewrite direct' | now rewrite GzCompModelL.comp_g0_fin].
  assert (active : (gz_avail_in g =? 0) && (flush =? GzWrite_m.ZW_NO_FLUSH) = false).
  { destruct work as [input|fl].
    - now rewrite (proj2 (Z.eqb_neq _ _) input).
    - unfold GzWrite_m.ZW_NO_FLUSH. now rewrite (proj2 (Z.eqb_neq _ _) fl), andb_false_r. }
  unfold GzWrite_m.gz_comp_tail. rewrite pending, reset'.
  cbn [negb andb Z.eqb]. rewrite active. unfold GzCompModelL.comp_g0. now rewrite pending.
Qed.
