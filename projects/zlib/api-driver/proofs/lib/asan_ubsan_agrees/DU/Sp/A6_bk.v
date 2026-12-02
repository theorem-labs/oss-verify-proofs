(*         (Part D,           ): deflateSetDictionary keeps the state's blocks with no legality premise (ZDefKeepG's
   setdict_facts, its bk half: the proof never reads dleg). In ZDefKeepG's own import cone. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters RefDeflatePost DeflInvBk
  DeflateGz DeflateParams DeflateApi2 DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt ZDefStatus ZDefKeepG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma setdict_bk : forall ds zc dict ds' zr, deflateSetDictionary_m ds zc dict = (ds', zr) -> bk ds' = bk ds.
Proof.
  intros ds zc dict ds' zr E. revert E. unfold deflateSetDictionary_m. cbv zeta.
  destruct (deflateStateCheck _); [intros E; injection E as <- _; reflexivity|].
  destruct (_ || _ || _); [intros E; injection E as <- _; reflexivity|].
  lazymatch goal with |- (let '(a, b) := ?p in _) = _ -> _ =>
    assert (H1 : lkeep ds (fst p)) by (split; [bkR| skR]); destruct p as [s1 dict1]; cbn [fst] in H1 end.
  cbv beta iota. intros E. injection E as <- _.
  lazymatch goal with |- context [setdict_outer ?fu ?w] => pose proof (setdict_outer_lkeep fu w) as [B2 K2] end.
  destruct H1 as [B1 K1].
  bkR; rewrite B2; bkR.
Qed.
