(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Arr Frame Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).

Section Fields.
  Variable segs : list Segment.
  Definition fields m p g : Prop :=
    exists old next alloc free opaque : word,
      rw_cells segs m (p+56) [C8 old] /\ rw_cells segs m (p+44) [C4 (wz (gz_want g))]
      /\ rw_cells segs m (p+40) [C4 (wz (gz_size g))] /\ rw_cells segs m (p+144) [C4 (wz (gz_avail_in g))]
      /\ rw_cells segs m (p+136) [C8 next] /\ rw_cells segs m (p+200) [C8 alloc]
      /\ rw_cells segs m (p+208) [C8 free] /\ rw_cells segs m (p+216) [C8 opaque].

  Local Lemma word_at m a bs (n k : nat) : (k+8<=n)%nat -> rw_cells segs m a [CB n bs] ->
    exists w, rw_cells segs m (a+Z.of_nat k) [C8 w].
  Proof.
    intros cap cells. pose proof cells as [([length0 _] & _) _]. change (length bs=n) in length0.
    pose proof (u8arr_of_rw_cells segs m a n bs cells) as [bytes writable].
    set (left := firstn k bs). set (mid := firstn 8 (skipn k bs)).
    assert (split : bs=left++mid++skipn 8 (skipn k bs))
      by (unfold left,mid;rewrite !firstn_skipn;reflexivity).
    assert (L : length left=k) by (unfold left;rewrite length_firstn;lia).
    assert (M : length mid=8%nat) by (unfold mid;rewrite length_firstn,length_skipn;lia).
    rewrite split in bytes. apply bytes_at_app in bytes as [_ bytes]. apply bytes_at_app in bytes as [bytes _]. rewrite L in bytes.
    exists (le_bytes_to_word mid). split;[split|].
    - cbn;auto.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r,Shadow.le8_of_bytes by exact M. exact bytes.
    - eapply InitMem.wr_at_sub;[exact writable|lia|change (a+Z.of_nat k+8<=a+Z.of_nat (length bs));lia].
  Qed.

  Lemma of_header m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
    rw_cells segs m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    fields m p g.
  Proof.
    intro cells.
    assert (tail : rw_cells segs m (p+172) [CB 76 zr2]) by exact (GzqRepCellsP.rw_cells_slice segs m p _ 31 1 cells).
    destruct (word_at m (p+172) zr2 76 28 ltac:(lia) tail) as [alloc A].
    destruct (word_at m (p+172) zr2 76 36 ltac:(lia) tail) as [free F].
    destruct (word_at m (p+172) zr2 76 44 ltac:(lia) tail) as [opaque O].
    exists (wz oa),(wz (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))),alloc,free,opaque.
    split;[exact (GzqRepCellsP.rw_cells_slice segs m p _ 10 1 cells)|].
    split;[exact (GzqRepCellsP.rw_cells_slice segs m p _ 8 1 cells)|].
    split;[exact (GzqRepCellsP.rw_cells_slice segs m p _ 7 1 cells)|].
    split;[exact (GzqRepCellsP.rw_cells_slice segs m p _ 27 1 cells)|].
    split;[exact (GzqRepCellsP.rw_cells_slice segs m p _ 26 1 cells)|].
    replace (p+200) with (p+172+Z.of_nat 28) by ring.
    replace (p+208) with (p+172+Z.of_nat 36) by ring.
    replace (p+216) with (p+172+Z.of_nat 44) by ring.
    exact (conj A (conj F O)).
  Qed.

  Lemma transfer m m' p g :
    fields m p g ->
    (forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
      a+Z.of_nat (cells_size cs)<=p+48 \/ p+56<=a -> rw_cells segs m a cs -> rw_cells segs m' a cs) ->
    fields m' p g.
  Proof.
    intros (old & next & alloc & free & opaque & outptr & want & size & avail & input & aw & fw & ow) carry.
    exists old,next,alloc,free,opaque.
    repeat lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end; apply carry;first [exact outptr|exact want|exact size|exact avail|exact input|exact aw|exact fw|exact ow|
      cbn [cells_size csize];lia].
  Qed.
End Fields.
