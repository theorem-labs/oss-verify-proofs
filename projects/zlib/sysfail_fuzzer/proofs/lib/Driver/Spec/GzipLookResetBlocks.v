(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzGrantLaws.
Import ListNotations. Local Open Scope Z_scope.

Lemma identities ist z :
  let s:=fst (fst (GzipLookResetModel.value ist z)) in
  InflateState.is_self_blk s=InflateState.is_self_blk ist /\ InflateState.is_window_blk s=InflateState.is_window_blk ist.
Proof.
  unfold GzipLookResetModel.value;destruct (Inflate.inflateStateCheck ist);[auto|].
  cbv zeta. split;[|rewrite GzReadRunPf.window_inflateReset;reflexivity].
  unfold Inflate.inflateReset,Inflate.inflateResetKeep,Inflate.auxp.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end);reflexivity.
Qed.

Theorem same g j z st :
  gz_strm g=GzInf z st -> gz_blks (GzipLookResetModel.commit j g (GzipLookResetModel.value st z))=gz_blks g.
Proof.
  intros stream;pose proof (identities st z) as owns. destruct (GzipLookResetModel.value st z) as [[s z'] code];cbn [fst] in owns.
  change (gz_blks (gz_set_strm (GzInf z' s) g)=gz_blks g).
  eapply GzReadRunPf.blks_strm_same;[exact stream|exact (proj1 owns)|exact (proj2 owns)].
Qed.

Lemma prefix g : gz_blks (gz_set_strm GzNoStrm g)=GzReadRunPf.blksP g.
Proof. rewrite GzReadRunPf.blks_split;cbn [gz_strm gz_set_strm gz_strm_blks];rewrite app_nil_r;reflexivity. Qed.

Lemma member g id : In id (gz_ownedA (gz_set_strm GzNoStrm g)) -> In id (gz_ownedA g).
Proof.
  unfold gz_ownedA;rewrite prefix,GzReadRunPf.blks_split. destruct (GzReadRunPf.blksP g) as [|x l];[contradiction|].
  cbn [app tl];intros present;apply in_or_app;now left.
Qed.

Lemma apart g z ist id :
  gz_strm g=GzInf z ist -> NoDup (gz_blks g) -> In id (gz_ownedA (gz_set_strm GzNoStrm g)) -> ~In id (gz_inf_blks ist).
Proof.
  intros stream unique inside. rewrite GzReadRunPf.blks_split,stream in unique.
  intros in_stream;eapply (GzGrantLaws.grant_nodup_app_both _ (GzReadRunPf.blksP g) (gz_inf_blks ist) id unique);[|exact in_stream].
  unfold gz_ownedA in inside;rewrite prefix in inside. destruct (GzReadRunPf.blksP g) as [|x l];[contradiction|now right].
Qed.
