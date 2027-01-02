(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ranges g h : gz_ranges g -> gz_ranges h -> gz_ranges (GzipFinishModel.restore g h).
Proof.
  intros original inner. unfold GzipFinishModel.restore, gz_ranges in *.
  cbn -[gz_s32 gz_s64 gz_u32 gz_bytes_ok gz_posbound] in *. tauto.
Qed.

Lemma input_window g h : gz_next_in h = gz_next_in g ->
  gz_in_live (GzipFinishModel.restore g h) = gz_in_live g.
Proof.
  intros same. unfold gz_in_live. change (gz_next_in (GzipFinishModel.restore g h)) with (gz_next_in h).
  change (gz_avail_in (GzipFinishModel.restore g h)) with (gz_avail_in g). now rewrite same.
Qed.



Lemma recover segs m0 m a original current :
  rw_cells segs m0 a original -> rw_cells segs m a current ->
  cells_size original = cells_size current ->
  (forall x, a <= x < a+Z.of_nat (cells_size original) -> m (wa x) = m0 (wa x)) ->
  rw_cells segs m a original.
Proof.
  intros ((wf & lo & hi & before) & _) (_ & writable) size kept.
  split; [|now rewrite size]. split; [exact wf|].
  split; [exact lo|]. split; [exact hi|]. intros i within.
  rewrite <- (before i within). unfold mrd.
  rewrite (kept (a+Z.of_nat i)); [reflexivity|rewrite cells_bytes_length in within by exact wf; lia].
Qed.

Lemma cells segs m m' p g h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let layout := fun state saved => GzStateP.gz_cells state pa ma ia oa nx st jk hw ef rs fn saved no ao pad1 pad2 zr1 zr2 in
  let actual := GzStateP.gz_ptr_val ia (gz_next_in h) in
  rw_cells segs m p (layout h ni) -> Frame.munch [(p+144,p+148)] m m' -> Frame.wmono segs m m' ->
  rw_cells segs m' (p+136) [GzStateP.c8 actual] -> rw_cells segs m' (p+144) [GzStateP.c4 (gz_avail_in g)] ->
  rw_cells segs m' p (layout (GzipFinishModel.restore g h) actual).
Proof.
  intros layout actual old changed mono cursor avail.
  set (prefix := firstn 26 (layout h ni)). set (suffix := skipn 28 (layout h ni)).
  assert (form : layout (GzipFinishModel.restore g h) actual =
      prefix ++ [GzStateP.c8 actual] ++ [GzStateP.c4 (gz_avail_in g)] ++ suffix).
  { unfold prefix,suffix,layout,actual,GzStateP.gz_cells.
    change (gz_avail_in (GzipFinishModel.restore g h)) with (gz_avail_in g).
    destruct (gz_avail_in g =? 0); reflexivity. }
  assert (head : rw_cells segs m' p prefix).
  { eapply Frame.rw_cells_transport; [|exact changed|exact mono|].
    - rewrite <- (Z.add_0_r p). exact (GzipOutputState.slice _ _ _ _ 0 26 old).
    - change (Frame.disjoint_from [(p+144,p+148)] p 136). cbn [Frame.disjoint_from]. intuition lia. }
  assert (tail : rw_cells segs m' (p+148) suffix).
  { eapply Frame.rw_cells_transport; [exact (GzipOutputState.slice _ _ _ _ 28 4 old)|exact changed|exact mono|].
    change (Frame.disjoint_from [(p+144,p+148)] (p+148) 100). cbn [Frame.disjoint_from]. intuition lia. }
  rewrite form. repeat rewrite Startup_kit.rw_cells_app.
  change (rw_cells segs m' p prefix /\ rw_cells segs m' (p+136) [GzStateP.c8 actual] /\
    rw_cells segs m' (p+136+8) [GzStateP.c4 (gz_avail_in g)] /\ rw_cells segs m' (p+136+8+4) suffix).
  repeat match goal with |- _ /\ _ => split end.
  all: match goal with |- rw_cells _ _ ?a _ => ring_simplify a end; assumption.
Qed.
