(*         (Part D,           ): deflateParams_pm keeps the state's blocks with no legality premise (ZDefKeepG's
   deflateParams_pm_facts, its bk half: a state that fails deflateStateCheck is returned as is, a legal one is
   deflateParams_pcore_gk's case;        's A10_push.deflate_gm_blks shape). In ZDefKeepG's own import cone. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters RefDeflatePost DeflInvBk
  DeflateGz DeflateParams DeflateApi2 DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt ZDefStatus ZDefKeepG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma params_bk : forall gzh ds zc level strategy ds' zr,
  deflateParams_pm gzh ds zc level strategy = (ds', zr) -> bk ds' = bk ds.
Proof.
  intros gzh ds zc level strategy ds' zr E. unfold deflateParams_pm in E.
  destruct (deflateStateCheck (set_strm ds (cstrm_of_call zc))) eqn:DC.
  - unfold deflateParams_pcore in E. rewrite DC in E. injection E as <- _. apply bk_set_strm_call.
  - pose proof (deflateParams_pcore_gk gzh (set_strm ds (cstrm_of_call zc)) level strategy DC) as [B' _].
    destruct (deflateParams_pcore gzh _ level strategy) as [s1 rc]. injection E as <- _. cbn [fst] in B'.
    rewrite B'. apply bk_set_strm_call.
Qed.
