(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Mem Step Cells MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzSetparamsWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ARecW2N.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require BtA_25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4KitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU GzDeflCvSAU GzDeflCallSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AFake_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsDeflateInputAU GzipDeflateUpdateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdParamsStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateConventionAU.
Module Convention := GzipDeflateConventionAU.
#[local] Abbreviation fake_ivls := ZdParamsStmtA.fake_ivlsA.
#[local] Abbreviation strm_rngs := ZdParamsStmtA.strm_rngsA.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzCallInstSAU.
Module C := GzCallAU.
Module P := GzSetparamsWalkP.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Stream := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.
Module NativeFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation win := GzDeflCvSAU.gzd_cv_winA.
#[local] Abbreviation handle := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Return.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).

Lemma frame L R st blocks m m' map pv ds out cap lo sp :
  Heap.AHEAP AI L R st blocks m -> ATOP+4096<=lo -> lo<=sp ->
  munch ((Stream.strm_ivlsA map pv ds ++ [(out,out+cap)] ++ fake_ivls L) ++ [(lo,sp)]) m m' ->
  wmono segs m m' ->
  NativeFrame.fk_keep_out (strm_rngs map pv ds ++ [(out,cap)]) blocks m m' ->
  G.gzc_apresA AI blocks sp (win map pv ds out cap) m m'.
Proof.
  intros heap floor below writes mono listed addr range client off. split;[|apply mono].
  destruct (Convention.dcv_client_anyA AI blocks sp addr ltac:(lia) client) as [safe|in_heap].
  2: apply listed;[exact range|exact off|exact in_heap].
  apply writes. rewrite wa_unsigned by exact range.
  apply ARecW2N.outside_of. intros start stop member inside.
  apply in_app_or in member as [member|[eq|[]]].
  2: { injection eq as <- <-. eapply (G.gzc_fk_win_out AI L R st blocks m lo sp lo sp addr heap floor below
    (or_introl (conj (Z.le_refl _) (Z.le_refl _))) safe);exact inside. }
  apply in_app_or in member as [stream|body].
  - apply off. unfold win. apply BtA_25.in_franges_app;left. destruct stream as [eq|in_block].
    + injection eq as <- <-. now left.
    + apply in_flat_map in in_block as (id & present & member). destruct (map id) as [k|] eqn:found;[|contradiction].
      destruct member as [eq|[]]. injection eq as <- <-. right.
      eapply ZdDeflW4KitA.in_franges_of_In;[|exact inside].
      apply in_flat_map. exists id;split;[exact present|rewrite found;now left].
  - destruct body as [eq|[eq|[eq|[]]]].
    + injection eq as <- <-. apply off. apply BtA_25.in_franges_app;right;now left.
    + injection eq as <- <-. eapply (G.gzc_fk_win_out AI L R st blocks m lo sp _ _ addr heap floor below
        (or_intror (or_introl (conj (Z.le_refl _) (Z.le_refl _)))) safe);exact inside.
    + injection eq as <- <-. eapply (G.gzc_fk_win_out AI L R st blocks m lo sp _ _ addr heap floor below
        (or_intror (or_intror (conj (Z.le_refl _) (Z.le_refl _)))) safe);exact inside.
Qed.

Theorem restored L R st d lb bs fk m p g z ds ni b os k q lv sv F ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms :
  let map:=bmapA (DState.d_blocks d) bs in
  let blocks:=C.gz_blocksA lb bs fk in
  let out:=ab3_addr k+q in
  let g':=GzSetparamsM.params_step g lv sv in
  Heap.AHEAP AI L R st blocks m -> ATOP+4096<=lo -> lo<=bv_unsigned sp ->
  handle m d bs p g -> gz_size g<>0 -> gz_avail_in g=0 -> gz_direct g=0 ->
  gz_strm g=GzDef z ds -> gz_out g=Some (b,os) -> map b=Some k -> gz_next_out g=GpBuf q ->
  rw_cells segs m (p+136) [C8 (wa ni)] ->
  GzipParamsDeflateInputAU.returned L R st blocks m map p g z ds ni out lv sv F ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms ->
  handle (ms_mem ms) d bs p g' /\ gz_blks g'=gz_blks g /\ gz_self g'=gz_self g /\
  G.gzc_apresA AI blocks (bv_unsigned sp) (win map (p+136) ds out (gz_avail_out g)) m (ms_mem ms).
Proof.
  intros map blocks out g' heap floor below writer size empty direct stream output found next prev post.
  unfold GzipParamsDeflateInputAU.returned in post.
  destruct (DeflateGz.deflateParams_pm gz_header_zero ds (mkZCall [] (gz_avail_out g) z) lv sv) as [ds' zr] eqn:run.
  destruct post as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc & m' &
    -> & _ & _ & writes & mono & _ & _ & _ & _ & native & curs & (tail & bytes) & fits & values & head & heap' & kept).
  cbn [ms_mem MS].
  pose proof (frame L R st blocks m m' map (p+136) ds out (gz_avail_out g) lo (bv_unsigned sp)
    heap floor below writes mono kept) as preserved.
  destruct writer as (mode & physical & have & (well & in_field) & own).
  pose proof (proj1 (proj2 (proj2 well)) z ds stream) as (checked & invariant).
  assert (model:DeflateGz.deflateParams_pm gz_header_zero ds (mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv sv=(ds',zr))
    by (rewrite P.in_src_nil_sp by exact empty;exact run).
  pose proof (P.params_consumed0_sp g z ds lv sv (proj1 well) stream invariant empty) as consumed.
  rewrite model in consumed. cbn [snd] in consumed.
  pose proof (P.params_wokw_sp g z ds lv sv ds' zr well size empty stream model fits head) as well'.
  pose proof (P.params_step_dupd_sp g z ds lv sv ds' zr stream model) as update.
  fold g' in update. rewrite consumed in update.
  pose proof (proj1 (ZDefKeepG.deflateParams_pm_facts _ _ _ _ _ _ _ run checked)) as same.
  unfold DeflInvBk.bk in same. injection same as a w pr h pend _ _ _.
  assert (ids:gz_def_blks ds'=gz_def_blks ds) by (unfold gz_def_blks;now rewrite a,w,pr,h,pend).
  assert (state':gz_strm g'=GzDef (zr_strm zr) ds') by (rewrite update;apply GzDeflBridgeP.gz_dupd_strm).
  pose proof (proj2 (proj1 (proj2 (proj2 well')) (zr_strm zr) ds' state')) as (_ & _ & _ & _ & _ & _ & allocated).
  pose proof (proj1 well) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & init).
  destruct (init size) as (sz & _ & _ & _ & compressed).
  destruct (compressed direct) as (b0 & os0 & z0 & ds0 & q0 & out_at & len & _ & _ & _ & _ & _ & _ & q_at & _ & _ & _ & cap).
  rewrite output in out_at. injection out_at as <- <-. rewrite next in q_at. injection q_at as <-.
  assert (room:gz_avail_out g=GzWrite_m.zlen os-q) by (clear -len sz cap;lia).
  assert (cursor:GzDeflCallSAU.gzd_cursorsA m' (p+136) (ni+0) (gz_avail_in g-0)
                (ab3_addr k+q+GzWrite_m.zlen (zr_output zr)) (gz_avail_out g-GzWrite_m.zlen (zr_output zr))).
  { rewrite Z.add_0_r,Z.sub_0_r,empty. exact curs. }
  destruct (GzipDeflateUpdateAU.representation _ _ L R st st lb bs fk m m' (bv_unsigned sp) map p g z ds (zr_strm zr) ds'
    (zr_output zr) 0 b os k q ni tail heap heap' ltac:(intros addr range client off;apply preserved;[exact range|exact client|tauto])
    physical own mode size stream output found next room ltac:(rewrite empty;lia) fits values ids allocated native
    prev (in_field size) cursor bytes) as (_ & rep' & own' & input').
  rewrite <-update in rep',own',input'.
  split.
  - split;[now rewrite update,GzDeflBridgeP.gz_dupd_mode|]. split;[exact rep'|]. split;[now rewrite update,GzDeflBridgeP.gz_dupd_have|].
    split;[exact (conj well' (fun _=>input'))|exact own'].
  - split;[rewrite update;eapply GzDeflBridgeP.gz_blks_dupd_d;eassumption|].
    split;[rewrite update;reflexivity|exact preserved].
Qed.
End Return.
