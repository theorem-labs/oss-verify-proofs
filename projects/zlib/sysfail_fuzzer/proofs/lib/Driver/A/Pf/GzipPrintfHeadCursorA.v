(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVacatePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA GzRepsCA GzRepsCKeepA GzStateA GzStateRebuildA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfCursorCellsA GzipPrintfCursorKeepA GzipPrintfHeadHistoryA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation GD := GzRepsCA.gz_defrepCA.
Local Notation GI := GzRepsCA.gz_infrepCA.
Local Notation reset g := (gz_set_next_in (GpBuf 0) g).
Local Notation map d bs := (bmapA (DState.d_blocks d) bs).
Local Notation wz := (Z_to_bv 64).
Lemma valid g : GzWriteRun.gz_wokw g -> gz_avail_in g=0 -> GzWriteRun.gz_wokw (reset g).
Proof.
  intros strict empty. apply GzVacatePf.vac_wokwc_strict;[apply GzVacatePf.vac_wokwc_avail0;[now apply GzWriteRun.gz_wokw_wokwc|exact empty]|].
  intros _. split;[intros a bad;discriminate|]. intros q cursor count. change (0<gz_avail_in g) in count;lia.
Qed.
Section Store.
Context {rc:runConstT}.
Theorem run m m' d bs p g b bytes k L R a LB FK :
  GzWriteSA.gz_whandleA GD GI m d bs p g -> gz_size g<>0 -> gz_avail_in g=0 -> gz_in g=Some (b,bytes) -> map d bs b=Some k ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R a (GzCallA.gz_blocksA LB bs FK) m -> 0<p -> p+248<=ATOP ->
  munch [(p+136,p+144)] m m' -> wmono psegsAS m m' -> rw_cells psegsAS m' (p+136) [C8 (wz (ab3_addr k))] ->
  GzWriteSA.gz_whandleA GD GI m' d bs p (reset g).
Proof.
  intros (mode & rep & have & (strict & _) & owns) size empty buf mapped arena positive high edit mono changed.
  pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2
    & self & cells & lp1 & lp2 & lz1 & lz2 & ranges & rest & bounds & flags & apart & (_ & _ & app)).
  pose proof rest as (r1 & r2 & r3 & r4 & buffers & r6).
  assert (live:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;apply negb_true_iff,Z.eqb_neq;exact size).
  destruct (buffers live) as [inside _]. rewrite buf in inside. destruct inside as ((k' & mapped' & addr & cap) & _).
  rewrite mapped in mapped'. injection mapped' as <-. rewrite addr in changed.
  assert (oldlive:gz_in_live g=(0,0)) by (unfold gz_in_live;rewrite empty;destruct (gz_next_in g);reflexivity).
  assert (newlive:gz_in_live (reset g)=(0,0)) by (change ((if gz_avail_in g=?0 then (0,0) else (0,0+gz_avail_in g))=(0,0));now rewrite empty).
  assert (same:GzStateRebuildP.gz_same_blocks g (reset g)) by exact (conj eq_refl (conj eq_refl (conj eq_refl
    (conj eq_refl (conj eq_refl (conj eq_refl (or_introl eq_refl))))))).
  assert (components:GzStateA.gzrestA GD GI m (map d bs) p (reset g) pa ma ia oa).
  { split;[exact r1|]. split;[exact r2|]. split;[exact r3|]. split;[exact r4|]. split;[|exact r6].
    intro on. destruct (buffers on) as [old out]. split;[|exact out]. rewrite newlive. rewrite oldlive in old;exact old. }
  assert (keep:GzStateRebuildA.gz_stw_keepA (map d bs) p g m m').
  { eapply (GzipPrintfCursorKeepA.keep m m' _ p g bs);[exact edit|exact owns| |exact apart|exact app|lia|exact high].
    intros blk member. apply (GzCallInstSA.gzc_aheap_below_lawA AInstanceFSA.AI_SA L R _ _ m (GzCallA.to_ablockS blk) arena).
    exact (GzipPrintfHeadHistoryA.block_member LB bs FK blk member). }
  assert (fields:rw_cells psegsAS m' p (GzStateP.gz_cells (reset g) pa ma ia oa nx st0 jk hw ef rs fn ia no ao pd1 pd2 z1 z2)).
  { replace (GzStateP.gz_cells (reset g) pa ma ia oa nx st0 jk hw ef rs fn ia no ao pd1 pd2 z1 z2)
      with (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pd1 pd2 z1 z2)
      by (unfold GzStateP.gz_cells;change (gz_avail_in (reset g)) with (gz_avail_in g);rewrite empty;reflexivity).
    eapply GzipPrintfCursorCellsA.store; eassumption. }
  split;[exact mode|]. split.
  - eapply (GzStateRebuildA.gzrepA_rebuild GD GI m m' (map d bs) p g (reset g) pa ma ia oa nx st0 jk hw ef rs fn ia no ao pd1 pd2 z1 z2);
      first [eassumption|apply GzStateKeepA.gz_defrep_frame_of_keepA;exact GzRepsCKeepA.gz_defrepCA_keepA
        |apply GzStateKeepA.gz_infrep_frame_of_keepA;exact GzRepsCKeepA.gz_infrepCA_keepA].
  - split;[exact have|]. split;[|exact owns]. split;[exact (valid g strict empty)|].
    intros _. exists b,bytes,k. split;[exact buf|]. split;[exact mapped|].
    change (rw_cells psegsAS m' (p+136) [C8 (wz (ab3_addr k+0))]);now rewrite Z.add_0_r,addr.
Qed.
End Store.
