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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzipDirectRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.

Lemma message m L p g : GzStateAU.gzrepA gd gi m L p g -> GzReadRun.gz_msgok g.
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 &
    _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & msg & _) & _).
  unfold GzReadRun.gz_msgok, GzStateAU.msg_okA in *. intro E. destruct (gz_msg g); [reflexivity|tauto].
Qed.

Lemma handle m m' L L' p g g' :
  GzipDirectRun.changed g g' ->
  GzStateAU.gz_handle_invA gd gi rh wh m L p g ->
  GzStateAU.gzrepA gd gi m' L' p g' ->
  (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g') ->
  (gz_mode g' = GZ_READ -> GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g' /\ GzReadRun.gz_rdWB g'
     /\ (gz_how g' = COPY -> gz_avail_in g' = 0)) ->
  GzReadSAUW2.blk_mkeepA g g' L L' ->
  (GzqS.gzdirect_looks g = false -> forall a, p <= a < p + 248 -> m' (wa a) = m (wa a)) ->
  GzStateAU.gz_handle_invA gd gi rh wh m' L' p g'.
Proof.
  intros change (_ & _ & write) rep read rd_extra blocks bytes.
  split; [exact rep|]. split.
  - intro R. destruct (rd_extra R) as (W & U & B & C). exact (conj (read R) (conj W (conj U (conj B C)))).
  - intro W. pose proof (eq_trans (eq_sym (GzipDirectRun.mode g g' change)) W) as original.
    assert (N : GzqS.gzdirect_looks g = false) by (unfold GzqS.gzdirect_looks; rewrite original; reflexivity).
    destruct change as [[_ ->]|[looks _]]; [|congruence].
    destruct (write original) as (H & pure & buffer). split; [exact H|]. split; [exact pure|].
    intro sz. destruct (buffer sz) as (b & content & k & I & K & cell).
    assert (listed : In b (gz_blks g)) by (unfold gz_blks; rewrite I; cbn [app]; now right; right; left).
    exists b, content, k. split; [exact I|]. split; [rewrite (blocks b listed listed); exact K|].
    eapply GzHinvMsgAU.rw_cells_agree_pwA; [exact cell|].
    intros a A. change (p + 136 <= a < p + 136 + 8) in A. apply bytes; [exact N|lia].
Qed.
