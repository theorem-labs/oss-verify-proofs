(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Import Spec.
Local Open Scope Z_scope.

Lemma empty g f sf :
  gz_have g = 0 ->
  model (read g true) f sf = model (read g false) f sf.
Proof.
  intro H. unfold model, GzRdOpsM.gzgetc_macro_m. cbn [macro handle].
  rewrite H, Z.eqb_refl. reflexivity.
Qed.

Lemma select_empty g (v : N) f sf :
  (v = 0%N -> gz_have g = 0) ->
  (fun hk => if (v =? 0)%N then model (read g true) f sf hk
             else model (read g false) f sf hk) = model (read g false) f sf.
Proof. intro H. destruct (N.eqb_spec v 0); [apply empty, H; assumption|reflexivity]. Qed.

Lemma buffered g use_macro f sf hooks env :
  gz_have g <> 0 ->
  (use_macro = true \/ (gz_mode g = GZ_READ /\ gz_again g = 0)) ->
  model (read g use_macro) f sf hooks env =
    Prog.MRet ((GzRdOpsM.gz_out_at g (gz_next g), GzRdOpsM.gz_take1 g), env).
Proof.
  intros Have Mode. apply Z.eqb_neq in Have.
  destruct use_macro.
  - unfold model, GzRdOpsM.gzgetc_macro_m. cbn [macro handle]. rewrite Have. reflexivity.
  - destruct Mode as [Bad | [Mode Again]]; [discriminate|].
    unfold model, GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear. cbn [macro handle].
    rewrite Mode, Z.eqb_refl, Have, andb_false_r, Again, Z.eqb_refl.
    cbv beta iota zeta delta [ZIface.sbind ZIface.sret Prog.mbind fst snd negb].
    rewrite Have. reflexivity.
Qed.
