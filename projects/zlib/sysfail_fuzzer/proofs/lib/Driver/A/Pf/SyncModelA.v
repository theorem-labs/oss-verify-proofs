(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate InflateSync InflateCarrier InflateCarrier14.
Import -(notations) ZIface InflateState.
From Stdlib Require Import ZArith List.
Import ListNotations. Local Open Scope Z_scope.
Lemma resetH_headA : forall iv St (hooks : zhooks St) x z2 st s3 z3 rc3 st3,
  InflateSync.inflateResetH iv hooks x z2 st = Prog.MRet ((s3, z3, rc3), st3) ->
  is_head s3 = 0 \/ is_head s3 = is_head x.
Proof.
  intros iv St hooks x z2 st s3 z3 rc3 st3 E.
  assert (PR : forall t z, is_head (fst (fst (Inflate.inflateReset iv t z))) = 0
                         \/ is_head (fst (fst (Inflate.inflateReset iv t z))) = is_head t).
  { intros t z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp. cbv zeta.
    change (Inflate.inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (Inflate.inflateStateCheck t).
    destruct (Inflate.inflateStateCheck t); [right; reflexivity|].
    left. destruct (iv_aux iv); reflexivity. }
  unfold InflateSync.inflateResetH in E.
  destruct (Inflate.inflateStateCheck x).
  { unfold sret in E. injection E as <- _ _ _. right. reflexivity. }
  unfold sbind in E.
  assert (FIN : forall t st1, is_head t = is_head x ->
            sret (Inflate.inflateReset iv (iset_wrap t (is_reqwrap t)) z2) st1 = Prog.MRet (s3, z3, rc3, st3) ->
            is_head s3 = 0 \/ is_head s3 = is_head x).
  { intros t st1 HT E1. unfold sret in E1. injection E1 as E1 _.
    pose proof (PR (iset_wrap t (is_reqwrap t)) z2) as P. rewrite E1 in P. cbn [fst] in P.
    rewrite <- HT. exact P. }
  destruct (negb (is_wbits x =? is_reqbits x)).
  - destruct (is_window_blk x) as [b|] eqn:EB.
    + destruct (zfree hooks b st) as [[u st4]| | |] eqn:EZ; cbn [Prog.mbind fst snd] in E; try discriminate E.
      unfold sret in E. cbn [Prog.mbind fst snd] in E.
      eapply FIN; [| exact E]. reflexivity.
    + unfold sret in E. cbn [Prog.mbind fst snd] in E.
      eapply FIN; [| exact E]. reflexivity.
  - unfold sret in E. cbn [Prog.mbind fst snd] in E.
    eapply FIN; [| exact E]. reflexivity.
Qed.

 
Lemma isync_headA : forall iv St (hooks : zhooks St) s zc st s' r st',
  InflateSync.V14.inflateSync_m iv hooks s zc st = Prog.MRet ((s', r), st') ->
  is_head s' = 0 \/ is_head s' = is_head s.
Proof.
  intros iv St hooks s zc st s' r st' E.
  assert (DH : forall f t acc, is_head (fst (InflateSync.sync_drain f t acc)) = is_head t).
  { induction f as [|f IH]; intros t acc; cbn [InflateSync.sync_drain]; [reflexivity|].
    destruct (8 <=? is_bits t); [| reflexivity]. cbv zeta.
    match goal with |- context [InflateSync.sync_drain f ?t1 ?a1] => rewrite (IH t1 a1) end. reflexivity. }
  assert (PH : is_head (InflateCarrier.sync_pre s) = is_head s).
  { unfold InflateCarrier.sync_pre. destruct (negb (is_mode s =? SYNC)); [| reflexivity]. cbv zeta.
    match goal with |- context [InflateSync.sync_drain ?f ?t []] =>
      pose proof (DH f t []) as A; destruct (InflateSync.sync_drain f t []) as [d buf] eqn:ED end.
    rewrite ?ED in A. cbn [fst] in A.
    match goal with |- context [InflateSync.syncsearch ?h buf] => destruct (InflateSync.syncsearch h buf) as [g1 n1] end.
    exact A. }
  destruct (InflateCarrier14.sync14_cases iv St hooks s zc st s' r st' E)
    as [->| (_ & g & _ & [->| (z2 & s3 & z3 & rc3 & st3 & w & X & ER & _ & HX & ->)])].
  - right. reflexivity.
  - right. exact PH.
  - destruct (resetH_headA iv St hooks _ z2 st s3 z3 rc3 st3 ER) as [H0|H0];
      [left| right; rewrite <- PH].
    + destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; exact H0.
    + destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]]; exact H0.
Qed.
