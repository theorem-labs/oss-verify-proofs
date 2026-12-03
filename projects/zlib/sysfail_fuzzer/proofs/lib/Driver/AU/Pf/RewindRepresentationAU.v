(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS GzReadM GzBoundS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHinvMsgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzHinvMsgAU GzStateAU GzRepsCAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations GzStateS.
Local Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rh:=GzRhinvCAU.gz_rhinvCA.
Local Notation wh:=(GzCallAU.gz_whinvA DAUSImg.psegsAUS).

Lemma reset_read m m' L L' p g :
  rh m L p g -> GzReadM.gz_rhinv (gz_reset_m g) -> rh m' L' p (gz_reset_m g).
Proof.
  intros (R & Q & UI & WB & COPY) R'. split;[exact R'|].
  split;[exact Q|]. split;[exact UI|]. split;[exact WB|]. intros _. reflexivity.
Qed.
Lemma after_mode g g' : g'=g \/ g'=gz_reset_m g -> gz_mode g'=gz_mode g.
Proof. intros [-> | ->]; reflexivity. Qed.
Lemma after_bound s g g' : g'=g \/ g'=gz_reset_m g -> GzBoundS.gz_runU s g -> GzBoundS.gz_runU s g'.
Proof.
  intros E (LOW & SUM). destruct E as [-> | ->];[exact (conj LOW SUM)|].
  cbn [gz_reset_m GzBoundS.gz_sum GzBoundS.gz_lowU gz_have gz_skip gz_pos].
  unfold GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum in *.
  cbn [gz_reset_m gz_pos gz_skip gz_have] in *; lia.
Qed.
Lemma handle m m' L L' p g g' :
  g'=g \/ g'=gz_reset_m g -> GzStateAU.gz_handle_invA gd gi rh wh m L p g ->
  GzStateAU.gzrepA gd gi m' L' p g' -> (gz_mode g'=GZ_READ -> GzReadM.gz_rhinv g') ->
  (gz_mode g'=GZ_WRITE -> gz_have g'=0 /\ wh m' L' p g') ->
  GzStateAU.gz_handle_invA gd gi rh wh m' L' p g'.
Proof.
  intros E (_ & R & _) REP RD WR. split;[exact REP|]. split;[|exact WR].
  intros M. destruct E as [-> | ->];[exact (R M)|]. eapply reset_read;[exact (R M)|exact (RD M)].
Qed.
