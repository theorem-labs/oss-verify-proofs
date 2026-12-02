(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadFuel GzErrorS GzUngetcRunS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation look := (GzReadFuel.rd_look StrError.strerror_m).
Local Notation whole sf fuel ch g hk := (GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk sf fuel ch g).

Lemma after_look sf fuel ch g (hk:ZHooksS.gzhooks ZHooksS.zgS) gh result ghx :
  gz_mode g=GZ_READ -> gz_how g=LOOK -> gz_have g=0 -> look hk g gh=Prog.MRet(result,ghx) ->
  whole sf fuel ch g hk gh=ZIface.sbind (look hk g) (fun r=>GzUngetcRunS.ug_rest sf fuel ch (snd r) hk) gh.
Proof.
  intros mode how have ran. rewrite GzUngetcRunS.ug_model_eq by exact mode. unfold GzUngetcRunS.ug_head.
  rewrite how,have,!Z.eqb_refl. cbn [andb]. unfold ZIface.sbind,ZIface.sret;rewrite ran;reflexivity.
Qed.
