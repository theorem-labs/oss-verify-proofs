(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookBufferReleaseAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzMallocCalleeSAU. Module F:=LookBufferReleaseAU.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation name r:=(option_map fst r).
Lemma undo n d lib r addr dx libx mx live :
  M.malloc_resA n d lib r addr dx libx mx -> d_blocks live=d_blocks dx ->
  d_blocks (F.after (name r) live)=d_blocks d /\ F.labels (name r) live libx=lib.
Proof.
  destruct r as [[id dirty]|].
  - intros (_ & _ & _ & _ & obj & _ & -> & _ & _ & -> & _) blocks.
    cbn [option_map fst F.after F.labels d_blocks sd_blocks]. rewrite blocks.
    cbn [d_blocks sd_alloc_n sd_t sd_blocks lremA blk_remove]. now rewrite !N.eqb_refl.
  - intros (_ & -> & ->) blocks;exact (conj blocks eq_refl).
Qed.

Theorem buffers ni no d d1 d2 live lib lib1 lib2 ri ro i o m1 m2 :
  let out:=name ro in let inp:=name ri in
  let cleared_o:=F.after out live in let labels_o:=F.labels out live lib2 in
  let done:=F.after inp cleared_o in let labels:=F.labels inp cleared_o labels_o in
  M.malloc_resA ni d lib ri i d1 lib1 m1 -> M.malloc_resA no d1 lib1 ro o d2 lib2 m2 ->
  NoDup (map fst (d_blocks d2)) -> d_blocks live=d_blocks d2 ->
  F.pointer inp live lib2 i ni /\ F.pointer out live lib2 o no /\ d_blocks done=d_blocks d /\ labels=lib.
Proof.
  intros out inp cleared_o labels_o done labels first second unique same.
  destruct (undo no d1 lib1 ro o d2 lib2 m2 live second same) as [blocks strip].
  fold out cleared_o in blocks;fold out labels_o in strip.
  destruct (undo ni d lib ri i d1 lib1 m1 cleared_o first blocks) as [original names].
  split.
  - pose proof (F.allocated _ _ _ _ _ _ _ _ first) as ptr.
    destruct ri as [[bi data]|];[destruct ptr as [id at0]|exact ptr]. exists id.
    rewrite same;eapply F.earlier;[exact at0|exact second|exact unique].
  - split.
    + pose proof (F.allocated _ _ _ _ _ _ _ _ second) as ptr. destruct ro as [[bo data]|];[|exact ptr].
      destruct ptr as [id at0];exists id;now rewrite same.
    + split;[exact original|change (F.labels inp cleared_o labels_o=lib);replace labels_o with lib1 by (symmetry;exact strip);exact names].
Qed.
Lemma system n d lib r addr dx libx mx :
  M.malloc_resA n d lib r addr dx libx mx ->
  DslZlibS.zt_sys (d_t dx)=DslZlibS.zt_sys (d_t d) /\
  (DslZlibS.zt_errno (d_t dx)=DslZlibS.zt_errno (d_t d) \/ DslZlibS.zt_errno (d_t dx)=DslZlibS.ENOMEM).
Proof.
  destruct r as [[id dirty]|].
  - intros (_ & _ & _ & _ & obj & _ & _ & _ & _ & -> & _);split;[reflexivity|now left].
  - intros (_ & _ & ->);split;[reflexivity|now right].
Qed.
