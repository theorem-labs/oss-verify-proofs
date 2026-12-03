(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzErrorS GzReadFuel StrError ZHooksS GzUngetcRunS.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Notation clear := GzErrorS.gz_error_h.
Local Notation look := (GzReadFuel.rd_look StrError.strerror_m).
Local Notation skip fuel := (GzReadM.gz_skip_m StrError.strerror_m (@clear) (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel)).
Local Notation whole sf fuel ch g hk := (GzRdOpsM.gzungetc_m StrError.strerror_m (@clear)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk sf fuel ch g).

Lemma bypass_test g : (gz_how g<>LOOK \/ 0<gz_have g) ->
    ((gz_how g =? LOOK) && (gz_have g =? 0))%bool=false.
Proof.
  intros [how|have];[rewrite (proj2 (Z.eqb_neq (gz_how g) LOOK) how)|
    rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),Bool.andb_false_r];reflexivity.
Qed.

Lemma retry sf fuel ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  gz_mode g=GZ_READ -> (gz_how g<>LOOK \/ 0<gz_have g) -> gz_again g<>0 ->
  whole sf fuel ch g hk gh = ZIface.sbind (clear hk g 0 None) (fun h=>GzUngetcRunS.ug_after_ac sf fuel ch h hk) gh.
Proof.
  intros read bypass outstanding. rewrite GzUngetcRunS.ug_model_eq by exact read. unfold GzUngetcRunS.ug_head.
  pose proof (bypass_test _ bypass) as no_look.
  rewrite no_look. unfold ZIface.sbind,ZIface.sret;cbn. unfold GzUngetcRunS.ug_rest,GzUngetcRunS.ug_ac.
  rewrite (proj2 (Z.eqb_neq _ _) outstanding),Bool.andb_false_r;reflexivity.
Qed.

Lemma seeking sf fuel ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh :
  gz_mode g=GZ_READ -> (gz_how g<>LOOK \/ 0<gz_have g) -> gz_again g=0 -> 0<gz_size g -> 0<gz_skip g ->
  whole sf fuel ch g hk gh = ZIface.sbind (skip fuel hk sf fuel g) (fun r=>GzUngetcRunS.ug_tail ch r hk) gh.
Proof.
  intros read bypass again size pending. rewrite GzUngetcRunS.ug_model_eq by exact read. unfold GzUngetcRunS.ug_head.
  pose proof (bypass_test _ bypass) as no_look.
  rewrite no_look. unfold ZIface.sbind,ZIface.sret;cbn. unfold GzUngetcRunS.ug_rest,GzUngetcRunS.ug_ac.
  rewrite again,Z.eqb_refl,(proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)),Bool.andb_false_r.
  unfold ZIface.sbind,ZIface.sret;cbn. unfold GzUngetcRunS.ug_after_ac,GzUngetcRunS.ug_skp.
  rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia));reflexivity.
Qed.
