(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWriteRun GzCompRunPf GzipDeflateCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
Import ListNotations.
Local Open Scope Z_scope.

Definition set_flag (finish : bool) v g := if finish then gz_set_finish v g else gz_set_reset v g.
Definition offset (finish : bool) : Z := if finish then 108 else 104.
Definition index (finish : bool) : nat := if finish then 21 else 20.

Lemma ranges finish g v : (v = 0 \/ v = 1) -> gz_ranges g -> gz_ranges (set_flag finish v g).
Proof.
  intros [zero|one] valid; subst v; destruct finish; first [apply GzCompModelL.ranges_finish0|apply GzCompModelL.ranges_finish1|
    apply GzCompModelL.ranges_reset0|apply GzCompModelL.ranges_reset]; exact valid.
Qed.

Lemma same_blocks finish g v : GzStateRebuildP.gz_same_blocks g (set_flag finish v g).
Proof. destruct finish; repeat split; try reflexivity; left; reflexivity. Qed.

Lemma invariant finish g v : (v = 0 \/ v = 1) ->
  (GzWriteRun.gz_wokwc g -> GzWriteRun.gz_wokwc (set_flag finish v g)) /\
  (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (set_flag finish v g)).
Proof.
  intros flag. split.
  - intros ((mode & want & bound & direct & skip & again & reset & fin & zero & start) & extra).
    destruct finish.
    + exact (conj (conj mode (conj want (conj bound (conj direct (conj skip (conj again (conj reset (conj flag (conj zero start))))))))) extra).
    + exact (conj (conj mode (conj want (conj bound (conj direct (conj skip (conj again (conj flag (conj fin (conj zero start))))))))) extra).
  - intros well. destruct finish; [exact (proj1 (GzCompRunPf.dl_finish v g flag well))|
      exact (proj1 (GzCompRunPf.dl_reset v g flag well))].
Qed.

Lemma cells segs m m' p finish g v pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let layout := fun state => GzStateP.gz_cells state pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  let a := p+offset finish in
  gz_mode g = GZ_WRITE -> rw_cells segs m p (layout g) ->
  Frame.munch [(a,a+4)] m m' -> Frame.wmono segs m m' -> rw_cells segs m' a [GzStateP.c4 v] ->
  rw_cells segs m' p (layout (set_flag finish v g)).
Proof.
  intros layout a mode fields changed mono store.
  set (k := index finish). set (first := firstn k (layout g)). set (last := skipn (S k) (layout g)).
  set (old := nth k (layout g) (CB 0 [])).
  assert (parts : layout g = first ++ old :: last) by (destruct finish; reflexivity).
  assert (width : csize old = csize (GzStateP.c4 v)) by (destruct finish; reflexivity).
  assert (at_flag : p+Z.of_nat (cells_size first) = a) by (destruct finish; reflexivity).
  assert (assigned : layout (set_flag finish v g) = first ++ GzStateP.c4 v :: last).
  { unfold layout,first,last,k. destruct g. cbn in mode. subst. destruct finish; reflexivity. }
  rewrite assigned. rewrite parts in fields.
  eapply GzipDeflateCells.store_cell; [exact width|exact fields|now rewrite at_flag|exact mono|now rewrite at_flag].
Qed.
