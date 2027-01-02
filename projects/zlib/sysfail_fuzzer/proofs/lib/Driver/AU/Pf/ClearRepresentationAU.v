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

Lemma read_keep : GzHinvMsgAU.GZ_RHINV_EMEP_A rh.
Proof.
  intros m m' L L' p g e msg eo pa (R & REST) RD E EO PA MM MAP MEM BL.
  split;[exact (GzHinvMsgAU.gz_rhinv_emep_pureA m m' L L' p g e msg eo pa R RD E EO PA MM MAP MEM BL)|].
  destruct g. exact REST.
Qed.
Lemma after_eq g : GzqS.gz_valid g=true ->
    GzqS.gz_clearerr_m g=GzHinvMsgP.gz_emep Z_OK GzNoMsg
      (if gz_mode g =? GZ_READ then 0 else gz_eof g)
      (if gz_mode g =? GZ_READ then 0 else gz_past g) g.
Proof. intros V. unfold GzqS.gz_clearerr_m. rewrite V, <-GzHinvMsgP.gz_clearerr_emep. reflexivity. Qed.
Lemma after_mode g : gz_mode (GzqS.gz_clearerr_m g)=gz_mode g.
Proof. unfold GzqS.gz_clearerr_m. destruct (GzqS.gz_valid g) eqn:V;[unfold GzqS.gz_clearerr_eof;destruct (gz_mode g=?GZ_READ)|];reflexivity. Qed.
Lemma after_bound s g : GzBoundS.gz_runU s g -> GzBoundS.gz_runU s (GzqS.gz_clearerr_m g).
Proof. intros B. unfold GzqS.gz_clearerr_m. destruct (GzqS.gz_valid g);[unfold GzqS.gz_clearerr_eof;destruct (gz_mode g=?GZ_READ)|];destruct g;exact B. Qed.
Lemma handle m m' L L' p g :
  GzStateAU.gz_handle_invA gd gi rh wh m L p g -> GzqS.gz_valid g=true ->
  GzStateAU.gzrepA gd gi m' L' p (GzqS.gz_clearerr_m g) ->
  (forall b, In b (gz_blks g) -> In b (gz_blks (GzqS.gz_clearerr_m g)) -> L' b=L b) ->
  (forall a, p<=a<p+248 -> ~GzHinvMsgP.gz_emep_w p a -> m' (wa a)=m (wa a)) ->
  (forall b k a, In b (GzStateBlkA.gz_ownedA g) -> In b (gz_blks (GzqS.gz_clearerr_m g)) ->
      L b=Some k -> LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> m' (wa a)=m (wa a)) ->
  GzStateAU.gz_handle_invA gd gi rh wh m' L' p (GzqS.gz_clearerr_m g).
Proof.
  intros H V. rewrite (after_eq g V). intros REP MAP MEM BL.
  eapply (GzHinvMsgAU.gz_hinv_errmsgCA gd gi rh read_keep);[exact H|left;reflexivity| |intros;reflexivity|exact MAP|exact MEM|exact BL|exact REP].
  intros RD. rewrite RD. cbn. split;left;reflexivity.
Qed.
