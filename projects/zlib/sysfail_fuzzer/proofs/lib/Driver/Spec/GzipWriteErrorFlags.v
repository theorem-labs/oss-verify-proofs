(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzCompRunPf GzWrite_m GzWriteRun GzipOutputState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition writer flush ret errno g :=
  gz_set_finish (if (flush =? 4) && negb (ret =? 1) then 1 else gz_finish g)
    (gz_set_reset (if (flush =? 4) && (ret =? 1) then 1 else gz_reset g)
      (gz_set_again (if errno =? 11 then 1 else gz_again g) g)).

Lemma model flush ret errno g : writer flush ret errno g = GzCompModelL.comp_wrg flush ret errno g.
Proof.
  unfold writer,GzCompModelL.comp_wrg. destruct g.
  change GzWrite_m.ZW_FINISH with 4. change GzWrite_m.ZW_STREAM_END with 1. change GzWrite_m.EAGAIN_W with 11.
  destruct (flush =? 4), (ret =? 1), (errno =? 11); reflexivity.
Qed.

Lemma ranges flush ret errno g : gz_ranges g -> gz_ranges (writer flush ret errno g).
Proof.
  intros valid. rewrite model. unfold GzCompModelL.comp_wrg.
  destruct (flush =? GzWrite_m.ZW_FINISH), (ret =? GzWrite_m.ZW_STREAM_END), (errno =? GzWrite_m.EAGAIN_W);
    first [apply GzCompModelL.ranges_reset|apply GzCompModelL.ranges_finish1|idtac];
    first [exact valid|now apply GzCompModelL.ranges_again1].
Qed.

Local Lemma set_bit (set : bool) old : (old = 0 \/ old = 1) ->
  let v := if set then 1 else old in v = 0 \/ v = 1.
Proof. destruct set; auto. Qed.

Lemma invariant flush ret errno g :
  (GzWriteRun.gz_wokwc g -> GzWriteRun.gz_wokwc (writer flush ret errno g)) /\
  (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (writer flush ret errno g)).
Proof.
  split.
  - intros ((mode & want & bound & direct & skip & again & reset & finish & rest) & extra).
    refine (conj (conj mode (conj want (conj bound (conj direct (conj skip (conj _ (conj _ (conj _ rest)))))))) extra).
    + exact (set_bit (errno =? 11) _ again).
    + exact (set_bit ((flush =? 4) && (ret =? 1)) _ reset).
    + exact (set_bit ((flush =? 4) && negb (ret =? 1)) _ finish).
  - intros well. rewrite model.
    exact (proj1 (GzCompRunPf.dl_if_fin g _ (flush =? 4) (ret =? 1)
      (GzCompRunPf.dl_if_again g g (errno =? 11) (GzCompRunPf.dl_refl g well)))).
Qed.

Definition touched p x := p+76 <= x < p+80 \/ p+104 <= x < p+112.

Lemma cells segs m m' p g flush ret errno pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let layout := fun h => GzStateP.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  let h := writer flush ret errno g in
  gz_mode g = GZ_WRITE -> rw_cells segs m p (layout g) -> Frame.wmono segs m m' ->
  (forall x, p <= x < p+248 -> ~ touched p x -> m' (wa x) = m (wa x)) ->
  rw_cells segs m' (p+76) [GzStateP.c4 (gz_again h)] ->
  rw_cells segs m' (p+104) [GzStateP.c4 (gz_reset h)] ->
  rw_cells segs m' (p+108) [GzStateP.c4 (gz_finish h)] -> rw_cells segs m' p (layout h).
Proof.
  intros layout h mode old mono kept again reset finish.
  set (head := firstn 14 (layout g)). set (middle := firstn 5 (skipn 15 (layout g))).
  set (tail := firstn 10 (skipn 22 (layout g))).
  assert (form : layout h = head ++ [GzStateP.c4 (gz_again h)] ++ middle ++ [GzStateP.c4 (gz_reset h)] ++
    [GzStateP.c4 (gz_finish h)] ++ tail).
  { unfold layout,GzStateP.gz_cells. change (GzStateP.gz_rd h) with (GzStateP.gz_rd g).
    assert (write : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; now rewrite mode).
    rewrite write. unfold head,middle,tail,layout,GzStateP.gz_cells. rewrite write. reflexivity. }
  assert (part : forall i n off len, Z.of_nat (cells_size (firstn i (layout g))) = off ->
    Z.of_nat (cells_size (firstn n (skipn i (layout g)))) = len ->
    (forall x, p+off <= x < p+off+len -> p <= x < p+248 /\ ~ touched p x) ->
    rw_cells segs m' (p+off) (firstn n (skipn i (layout g)))).
  { intros i n off len start width interval. pose proof (GzipOutputState.slice segs m p (layout g) i n old) as before.
    rewrite start in before. apply (GzStateP.rw_cells_agree _ _ _ _ _ before mono). rewrite width.
    intros x within. destruct (interval x within) as [inside outside]. exact (kept x inside outside). }
  assert (prefix := part 0%nat 14%nat 0 76 eq_refl eq_refl ltac:(unfold touched; intros; lia)).
  assert (between := part 15%nat 5%nat 80 24 eq_refl eq_refl ltac:(unfold touched; intros; lia)).
  assert (suffix := part 22%nat 10%nat 112 136 eq_refl eq_refl ltac:(unfold touched; intros; lia)).
  rewrite Z.add_0_r in prefix. rewrite form. repeat rewrite Startup_kit.rw_cells_app.
  change (rw_cells segs m' p head /\ rw_cells segs m' (p+76) [GzStateP.c4 (gz_again h)] /\
    rw_cells segs m' (p+76+4) middle /\ rw_cells segs m' (p+76+4+24) [GzStateP.c4 (gz_reset h)] /\
    rw_cells segs m' (p+76+4+24+4) [GzStateP.c4 (gz_finish h)] /\ rw_cells segs m' (p+76+4+24+4+4) tail).
  repeat match goal with |- _ /\ _ => split end.
  all: match goal with |- rw_cells _ _ ?a _ => ring_simplify a end; assumption.
Qed.
