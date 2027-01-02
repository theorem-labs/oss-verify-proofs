(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel GzipFinishFields GzipRestoreFields
  GzCompModelL ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzRepsCAU GzRepsCKeepAU
  GzLeafKeepAU GzLeafRebuildAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFlagStoreAU GzipOutputHandleAU GzipCompressErrorStateAU.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma input_window m0 m map0 map g b bytes a0 a lo hi lo' hi' :
  gz_in g = Some (b,bytes) -> map b = map0 b -> GzWriteSAU.in_bytes_keptAU map0 g m0 m ->
  GzStateAU.buf_okA m0 map0 (Some (b,bytes)) a0 lo hi ->
  GzStateAU.buf_okA m map (Some (b,bytes)) a lo' hi' ->
  GzStateAU.buf_okA m map (Some (b,bytes)) a lo hi.
Proof.
  intros input lookup kept ((k0 & found0 & addr0 & fits) & bounds & len & (left & right & old) & _)
    (block & bounds' & len' & (left' & right' & now) & shadow).
  destruct block as (k & found & addr & fits').
  assert (same : k = k0) by (rewrite lookup,found0 in found; now injection found).
  subst k0. rewrite <- addr in *. rewrite <- addr0 in old. clear addr0.
  split; [exists k; auto|]. split; [exact bounds|]. split; [exact len|]. split; [|exact shadow].
  exists left,right. eapply GzipRestoreFields.recover; [exact old|exact now| |].
  - cbn [cells_size csize]. lia.
  - cbn [cells_size csize]. intros x inside. apply (kept b bytes k x input found0). lia.
Qed.

Section Restore.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma after L R st L' R' st' lb lbl fk m0 d0 lbl0 g m d h m' p gh r unused post :
  let blocks := GzCallAU.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' ->
  handle m0 d0 lbl0 p g -> GzipCompressErrorStateAU.state m0 d0 lbl0 g m d lbl h p ->
  gz_size g <> 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzipFinishModel.inner g (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet ((r,h,unused),post) ->
  FR.munch [(p+144,p+148)] m m' -> FR.wmono psegsAUS m m' ->
  rw_cells psegsAUS m' (p+144) [GzStateP.c4 (gz_avail_in g)] ->
  GzipCompressErrorStateAU.state m0 d0 lbl0 g m' d lbl (GzipFinishModel.restore g h) p.
Proof.
  intros blocks heap heap' original (current & buffers & strict & _ & _ & bytes) size sys run changed mono store.
  set (map := bmapA (DState.d_blocks d) lbl).
  set (map0 := bmapA (DState.d_blocks d0) lbl0).
  set (restored := GzipFinishModel.restore g h).
  assert (kept : forall a, gzfpA map p h a -> ~ (p+144 <= a < p+148) -> m' (wa a) = m (wa a)).
  { intros a fp outside. apply changed. rewrite (proj1 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ heap current fp)).
    exact (conj outside I). }
  destruct original as (_ & rep0 & _ & (valid0 & _) & _).
  destruct rep0 as (? & ? & ia0 & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
                    _ & _ & _ & _ & _ & _ & ranges0 & (_ & _ & _ & _ & storage0 & _) & _).
  destruct (GzipFinishModel.inner_relation _ _ _ _ _ _ size (proj1 (GzipFinishFields.invariant g size) valid0) sys run)
    as (_ & same_size & same_want & same_input & _ & _ & _ & ptr & _).
  change (gz_size h = gz_size g) in same_size. change (gz_want h = gz_want g) in same_want.
  change (gz_in h = gz_in g) in same_input. specialize (ptr eq_refl).
  change (gz_next_in h = gz_next_in g) in ptr.
  assert (size_h : gz_size h <> 0) by (now rewrite same_size).
  destruct current as (mode & rep & have & (well & cursor) & owned).
  destruct (cursor size_h) as (b & data & k & at_h & found & field).
  assert (at_g : gz_in g = Some (b,data)) by (now rewrite <- same_input).
  destruct (proj1 buffers _ _ at_g) as (data' & _ & lookup).
  change (map b = map0 b) in lookup. change (map b = Some k) in found.
  pose proof rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     self & cells & l1 & l2 & l3 & l4 & ranges & rest & missing & modes & apart & _).
  destruct rest as (path & pathmem & shadow & msg & storage & stream).
  assert (ready : GzStateP.gz_bufs h = true) by
    (unfold GzStateP.gz_bufs; apply Bool.negb_true_iff, Z.eqb_neq; exact size_h).
  assert (ready0 : GzStateP.gz_bufs g = true) by
    (unfold GzStateP.gz_bufs; apply Bool.negb_true_iff, Z.eqb_neq; exact size).
  destruct (storage ready) as [input output], (storage0 ready0) as [original_input _].
  rewrite at_g in original_input. rewrite at_h in input.
  assert (address : ab3_addr k = ia).
  { pose proof input as ((k' & key & addr & _) & _). change (map b = Some k') in key.
    rewrite found in key. now injection key as <-. }
  assert (rest' : GzStateAU.gzrestA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m map p restored pa ma ia oa).
  { refine (conj path (conj pathmem (conj shadow (conj msg (conj _ stream))))).
    intros _. split; [|exact output]. unfold restored. rewrite (GzipRestoreFields.input_window _ _ ptr).
    change (gz_in (GzipFinishModel.restore g h)) with (gz_in h). rewrite at_h.
    exact (input_window _ _ _ _ _ _ _ _ _ _ _ _ _ at_g lookup bytes original_input input). }
  assert (cursor' : rw_cells psegsAUS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in h))]).
  { eapply FR.rw_cells_transport; [exact field|exact changed|exact mono|].
    cbn [FR.disjoint_from cells_size GzStateP.c8 csize]. intuition lia. }
  assert (preserve : GzLeafRebuildAU.gz_stw_keepA map p h m m').
  { eapply GzipFlagStoreAU.frame; [exact heap|exact heap'|exact self|exact owned|exact apart|].
    intros a fp outside. apply kept; [exact fp|]. unfold GzStateP.gz_state_w in outside. lia. }
  set (saved := GzStateP.gz_ptr_val ia (gz_next_in h)).
  assert (physical : GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m' map p restored).
  { eapply (GzLeafRebuildAU.gzrepA_rebuild _ _ m m' map p h restored pa ma ia oa nx stw jk hw ef rs fn saved no ao pad1 pad2 zr1 zr2);
      [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA|
       apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA|
       exact rep|repeat split; try reflexivity; now left|exact rest'|exact (GzipRestoreFields.ranges _ _ ranges0 ranges)|
       exact missing|exact modes|exact l1|exact l2|exact l3|exact l4|exact mono|exact preserve|].
    eapply GzipRestoreFields.cells; [exact cells|exact changed|exact mono|now rewrite <- address|exact store]. }
  assert (cursor_restored : gz_size restored <> 0 -> exists b data k, gz_in restored = Some (b,data) /\
      map b = Some k /\ rw_cells psegsAUS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in restored))]).
  { intros _. exists b,data,k. exact (conj at_h (conj found cursor')). }
  destruct well as [relaxed_h extra]. destruct valid0 as [relaxed_g _].
  split.
  - exact (conj mode (conj physical (conj have (conj (conj (conj (GzCompModelL.wokc_restore g h
        relaxed_h relaxed_g size same_size same_want ptr) extra) cursor_restored) owned)))).
  - split; [exact buffers|]. split.
    + intros strict_g. pose proof (strict strict_g) as (_ & _ & _ & ((well_h & _) & _) & _).
      destruct strict_g as (_ & _ & _ & ((well_g & _) & _) & _).
      exact (conj mode (conj physical (conj have (conj (conj (conj (GzCompModelL.wok_restore g h
        well_h well_g size same_size same_want ptr) extra) cursor_restored) owned)))).
    + split; [apply Z.le_refl|]. split; [intros q at_q _; exists q; exact (eq_trans ptr at_q)|].
      intros bi bs ki a inp before inside. assert (inp' : gz_in h = Some (bi,bs)) by (now rewrite same_input).
      destruct (proj1 buffers _ _ inp) as (bs' & _ & equal).
      change (map bi = map0 bi) in equal.
      assert (found' : map bi = Some ki) by (rewrite equal; exact before).
      pose proof (GzStateP.in_owned_in h bi bs inp') as member.
      transitivity (m (wa a)); [|exact (bytes bi bs ki a inp before inside)].
      apply kept; [apply (GzipFlagStoreAU.footprint _ _ _ apart self); right; exists bi,ki; auto|].
      destruct (apart bi ki member found'); lia.
Qed.
End Restore.
