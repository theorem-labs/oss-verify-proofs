(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWriteRun GzipFinishModel GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ranges g : gz_ranges g -> gz_ranges (GzipFinishModel.inner_handle g).
Proof.
  intros valid. apply GzCompModelL.ranges_finish0 in valid.
  unfold GzipFinishModel.inner_handle. unfold gz_ranges in *.
  cbn -[gz_s32 gz_s64 gz_u32 gz_bytes_ok gz_posbound] in *. intuition (unfold gz_u32; lia).
Qed.

Lemma invariant g : gz_size g <> 0 ->
  (GzWriteRun.gz_wokwc g -> GzWriteRun.gz_wokwc (GzipFinishModel.inner_handle g)) /\
  (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (GzipFinishModel.inner_handle g)).
Proof.
  intros size. split.
  - intros ((mode & want & bound & direct & skip & again & reset & finish & zero & start) & extra).
    split; [|exact extra]. refine (conj mode (conj want (conj bound (conj direct (conj skip
      (conj again (conj reset (conj (or_introl eq_refl) (conj _ _))))))))).
    + intros empty. contradiction.
    + intros _. destruct (start size) as (same & input & ptr & direct1 & direct0).
      refine (conj same (conj input (conj _ (conj direct1 direct0)))).
      destruct ptr as [at_ptr|[(_ & buf)|(q & at_q & lo & pos & hi)]].
      * now left.
      * right; left. exact (conj eq_refl buf).
      * right; left. split; [reflexivity|exists q; split; [exact at_q|]].
        change (0 <= q <= 2 * gz_want g). lia.
  - intros (well & extra). exact (conj (GzCompModelL.wok_fa0 _ well size) extra).
Qed.

Definition stores (p : Z) := [(p+108,p+112); (p+144,p+148)].

Lemma cells segs m m' p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let layout := fun h saved => GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn saved no ao pad1 pad2 zr1 zr2 in
  let actual := if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g) in
  gz_mode g = GZ_WRITE -> rw_cells segs m p (layout g ni) ->
  Frame.munch (stores p) m m' -> Frame.wmono segs m m' ->
  rw_cells segs m' (p+108) [GzStateP.c4 0] -> rw_cells segs m' (p+144) [GzStateP.c4 0] ->
  rw_cells segs m' p (layout (GzipFinishModel.inner_handle g) actual).
Proof.
  intros layout actual mode old changed mono finish count.
  set (head := firstn 21 (layout g ni)).
  set (middle := firstn 5 (skipn 22 (layout g ni))).
  set (last := firstn 4 (skipn 28 (layout g ni))).
  assert (form : layout (GzipFinishModel.inner_handle g) actual =
    head ++ [GzStateP.c4 0] ++ middle ++ [GzStateP.c4 0] ++ last).
  { unfold head,middle,last,layout,actual,GzStateP.gz_cells.
    change (GzStateP.gz_rd (GzipFinishModel.inner_handle g)) with (GzStateP.gz_rd g).
    assert (writer : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; now rewrite mode).
    rewrite writer. reflexivity. }
  assert (part : forall i n, Frame.disjoint_from (stores p)
      (p+Z.of_nat (cells_size (firstn i (layout g ni))))
      (Z.of_nat (cells_size (firstn n (skipn i (layout g ni))))) ->
    rw_cells segs m' (p+Z.of_nat (cells_size (firstn i (layout g ni)))) (firstn n (skipn i (layout g ni)))).
  { intros i n disjoint. eapply Frame.rw_cells_transport;
      [exact (GzipOutputState.slice _ _ _ _ _ _ old)|exact changed|exact mono|exact disjoint]. }
  assert (prefix : rw_cells segs m' (p+0) head).
  { apply (part 0%nat 21%nat). change (Frame.disjoint_from (stores p) (p+0) 108). cbn [stores Frame.disjoint_from]. intuition lia. }
  assert (between : rw_cells segs m' (p+112) middle).
  { apply (part 22%nat 5%nat). change (Frame.disjoint_from (stores p) (p+112) 32). cbn [stores Frame.disjoint_from]. intuition lia. }
  assert (suffix : rw_cells segs m' (p+148) last).
  { apply (part 28%nat 4%nat). change (Frame.disjoint_from (stores p) (p+148) 100). cbn [stores Frame.disjoint_from]. intuition lia. }
  rewrite Z.add_0_r in prefix. rewrite form. repeat rewrite Startup_kit.rw_cells_app.
  change (rw_cells segs m' p head /\ rw_cells segs m' (p+108) [GzStateP.c4 0] /\
    rw_cells segs m' (p+108+4) middle /\ rw_cells segs m' (p+108+4+32) [GzStateP.c4 0] /\
    rw_cells segs m' (p+108+4+32+4) last).
  repeat match goal with |- _ /\ _ => split end.
  all: match goal with |- rw_cells _ _ ?a _ => ring_simplify a end; assumption.
Qed.
