(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
Local Open Scope Z_scope.

 
Lemma returned f sf hk g start code h finish :
  gzgets_siteP_prefix.skl f sf g hk start=Prog.MRet ((code,h),finish) ->
  code= -1 \/ (code=0 /\ gz_skip h=0).
Proof.
  unfold gzgets_siteP_prefix.skl. revert g start. induction sf as [|sf IH];intros g start result.
  - cbn [GzReadM.gz_skip_loop ZIface.sret] in result;inversion result;auto.
  - cbn [GzReadM.gz_skip_loop] in result.
    Ltac finish_skip result recurse :=
      match type of result with context [if (?s =? 0) then _ else _] =>
        destruct (s =? 0) eqn:zero in result;
        [apply Z.eqb_eq in zero;cbn [ZIface.sret] in result;injection result as <- <- <-;auto
        |eapply recurse;exact result] end.
    destruct (negb (gz_have g =? 0)) in result.
    + finish_skip result IH.
    + destruct (negb (gz_eof g =? 0) && (gz_avail_in g =? 0))%bool in result;
        unfold ZIface.sbind in result;
        match type of result with context [Prog.mbind ?action _] =>
          destruct action as [state| | |] eqn:ran;try discriminate end.
      * destruct state as [u next]. cbn [Prog.mbind fst snd ZIface.sret] in result.
        injection result as <- <- <-;right;split;reflexivity.
      * destruct state as [[rc after] next]. cbn [Prog.mbind fst snd] in result.
        destruct ((rc =? -1) && (gz_have after =? 0))%bool in result.
        -- cbn [ZIface.sret] in result;inversion result;auto.
        -- finish_skip result IH.
Qed.

Lemma tick_bound g (code:Z) h :
  GzReadLoopDS.nsk GzReadRunL.gz_psiL g (code,h)<=7.
Proof.
  pose proof (GzReadLoopDS.nsk_le GzReadRunL.gz_psiL GzReadSkipW.psiL_ge0 g (code,h)).
  pose proof (GzReadSkipW.psiL_range g);lia.
Qed.
