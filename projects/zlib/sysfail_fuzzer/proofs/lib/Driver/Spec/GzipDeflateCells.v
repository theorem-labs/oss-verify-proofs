(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDeflBridgeP.
Import ListNotations.
Local Open Scope Z_scope.

Lemma state_cells segs m p g z' ds' o c pa ma ia oa nx st jk hw ef rs fn pad1 pad2 zr1 zr2 :
  let next := GzStateP.gz_ptr_val ia (GzWrite_m.ptr_add (gz_next_in g) c) in
  rw_cells segs m p (GzDeflBridgeP.gzc_pre_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2) ->
  rw_cells segs m (p+136) [GzStateP.c8 next] ->
  rw_cells segs m (p+144) [GzStateP.c4 (gz_avail_in g-c)] ->
  rw_cells segs m (p+148) [CB 12 zr1] ->
  rw_cells segs m (p+160) [GzStateP.c8 (oa+GzWrite_m.ptr_off (gz_next_out g)+GzWrite_m.zlen o)] ->
  rw_cells segs m (p+168) [GzStateP.c4 (gz_avail_out g-GzWrite_m.zlen o)] ->
  rw_cells segs m (p+172) [CB 76 zr2] ->
  rw_cells segs m p (GzStateP.gz_cells (GzDeflBridgeP.gz_dupd g z' ds' o c)
    pa ma ia oa nx st jk hw ef rs fn next 0 0 pad1 pad2 zr1 zr2).
Proof.
  intros next prefix input available pad_input output room pad_output.
  rewrite GzDeflBridgeP.gz_cells_split_d, GzDeflBridgeP.gzc_pre_dupd_d.
  apply Startup_kit.rw_cells_app. split; [exact prefix|].
  change (Z.of_nat (cells_size (GzDeflBridgeP.gzc_pre_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2))) with 136.
  change (rw_cells segs m (p+136)
    [GzStateP.c8 (if gz_avail_in g-c =? 0 then next else next); GzStateP.c4 (gz_avail_in g-c);
     CB 12 zr1; GzStateP.c8 (oa+(GzWrite_m.ptr_off (gz_next_out g)+GzWrite_m.zlen o));
     GzStateP.c4 (gz_avail_out g-GzWrite_m.zlen o); CB 76 zr2]).
  replace (if gz_avail_in g-c =? 0 then next else next) with next by now destruct (gz_avail_in g-c =? 0).
  rewrite Z.add_assoc.
  repeat lazymatch goal with
  | |- rw_cells _ _ _ (?h :: ?i :: ?tl) =>
    change (h :: i :: tl) with ([h] ++ i :: tl);
    apply Startup_kit.rw_cells_app; split;
      [lazymatch goal with |- rw_cells _ _ ?a _ => ring_simplify a end; assumption|];
    cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]
  end.
  lazymatch goal with |- rw_cells _ _ ?a _ => ring_simplify a end; exact pad_output.
Qed.

Lemma output_cells segs m a bytes lo q o cap prefix tail :
  0 <= lo <= q -> cap = GzWrite_m.zlen bytes-q -> GzWrite_m.zlen o <= cap ->
  rw_cells segs m a [CB (Z.to_nat lo) prefix; CB (Z.to_nat (q-lo)) (GzStateP.zbytes (gz_slice bytes lo q))] ->
  rw_cells segs m (a+q) [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (cap-GzWrite_m.zlen o)) tail] ->
  let bytes' := GzWrite_m.splice bytes q o in
  let q' := q+GzWrite_m.zlen o in
  rw_cells segs m a [CB (Z.to_nat lo) prefix; CB (Z.to_nat (q'-lo)) (GzStateP.zbytes (gz_slice bytes' lo q'));
    CB (length bytes'-Z.to_nat q') tail].
Proof.
  intros bounds room fits head written bytes' q'.
  assert (joined : rw_cells segs m a
    ([CB (Z.to_nat lo) prefix; CB (Z.to_nat (q-lo)) (GzStateP.zbytes (gz_slice bytes lo q))] ++
     [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (cap-GzWrite_m.zlen o)) tail])).
  { apply Startup_kit.rw_cells_app. split; [exact head|]. cbn [cells_size csize].
    replace (a+Z.of_nat (Z.to_nat lo+(Z.to_nat (q-lo)+0))) with (a+q) by lia. exact written. }
  pose proof (proj1 (proj1 joined)) as valid.
  cbn [cells_wf cell_wf List.app] in valid.
  unfold bytes', q'. rewrite GzDeflBridgeP.splice_length_d, GzDeflBridgeP.slice_splice_end_d by lia.
  unfold GzStateP.zbytes. rewrite map_app. change (map (Z_to_bv 8) o) with (Stdio.to_bytes o).
  apply (InitMem.rw_cells_recast segs m a _ _ joined).
  - cbn [cells_wf cell_wf]. rewrite length_app. unfold GzWrite_m.zlen, GzStateP.zbytes in *. intuition lia.
  - cbn [cells_bytes cbytes List.app]. now rewrite !app_assoc.
  - cbn [cells_size csize List.app]. unfold GzWrite_m.zlen in *. lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_put_post.

Lemma advance_cursor segs m m' a inp base ni c :
  rw_cells segs m a [C8 (wa inp)] ->
  rw_cells segs m a [GzStateP.c8 (GzStateP.gz_ptr_val base ni)] ->
  rw_cells segs m' a [C8 (wa (inp+c))] ->
  rw_cells segs m' a [GzStateP.c8 (GzStateP.gz_ptr_val base (GzWrite_m.ptr_add ni c))].
Proof.
  intros [old _] [model _] advanced.
  pose proof (cells_at_read segs m a _ 0 _ old eq_refl) as read.
  pose proof (cells_at_read segs m a _ 0 _ model eq_refl) as read_model.
  cbn [csize cbytes GzStateP.c8] in read,read_model. rewrite read in read_model.
  pose proof (f_equal (fun v => match v with Some bs => le_bytes_to_word bs | None => wa 0 end) read_model) as same.
  change (le_bytes_to_word (le8 (wa inp)) = le_bytes_to_word (le8 (wa (GzStateP.gz_ptr_val base ni)))) in same.
  rewrite !le_bytes_to_word_le8 in same.
  pose proof (G_put_post.wz_shift _ _ c same) as shifted. unfold wa in advanced.
  rewrite shifted in advanced. destruct ni; cbn [GzWrite_m.ptr_add GzStateP.gz_ptr_val] in *.
  - rewrite Z.add_assoc. exact advanced.
  - exact advanced.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.

Lemma frame_word segs m base first last w :
  rw_cells segs m base (first ++ C8 w :: last) ->
  rw_cells segs m (base+Z.of_nat (cells_size first)) [C8 w].
Proof.
  intros cells. apply Startup_kit.rw_cells_app in cells as [_ suffix].
  exact (proj1 (proj1 (Startup_kit.rw_cells_app segs m _ [C8 w] last) suffix)).
Qed.

Lemma store_cell segs m m' base first last old val :
  let a := base+Z.of_nat (cells_size first) in
  csize old = csize val -> rw_cells segs m base (first ++ old :: last) ->
  Frame.munch [(a,a+Z.of_nat (csize val))] m m' -> Frame.wmono segs m m' ->
  rw_cells segs m' a [val] -> rw_cells segs m' base (first ++ val :: last).
Proof.
  intros a width cells changed mono written.
  apply Startup_kit.rw_cells_app in cells as [head suffix].
  apply Startup_kit.rw_cells_app. split.
  - eapply Frame.rw_cells_transport; [exact head|exact changed|exact mono|].
    cbn [Frame.disjoint_from fst snd]. unfold a. intuition lia.
  - fold a in suffix |- *. change (old :: last) with ([old]++last) in suffix.
    apply Startup_kit.rw_cells_app in suffix as [_ tail].
    apply (proj2 (Startup_kit.rw_cells_app segs m' a [val] last)).
    cbn [cells_size] in tail |- *. rewrite !Nat.add_0_r in tail |- *. rewrite width in tail.
    split; [exact written|]. eapply Frame.rw_cells_transport; [exact tail|exact changed|exact mono|].
    cbn [Frame.disjoint_from fst snd]. intuition lia.
Qed.
