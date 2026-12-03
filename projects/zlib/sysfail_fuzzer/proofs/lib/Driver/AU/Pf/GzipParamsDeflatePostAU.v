(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzSetparamsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzSetparamsSAU ArmStmtSAU GzCallAU
  GzCallInstSAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsDeflateReturnAU GzipParamsDeflateInputAU
  GzipDeflateFrameAU GzipStreamWindowAU GzipDirectMemoryAU GlobalShadowAU CharEffectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceIshzSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module G := GzCallInstSAU.
Module C := GzCallAU.
Module S := GzSetparamsSAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Return := GzipParamsDeflateReturnAU.
Module Input := GzipParamsDeflateInputAU.
Module Convention := Return.Convention.
Module E := CharEffectsAU.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation handle := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Post.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (S.cpreA (G.gzc_AHEAPA AI) G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA
  G.gzc_errno_preA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA
  (fun L => Heap.aresv_ok L resv)).
Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
Local Ltac runtime := first [exact AInstanceIshzSAU.AI_SA_free_ishz|exact GlobalShadowAU.gs_frame_AI_SA|solve [region]|solve [split;region]].

Local Lemma empty_client blocks sp a : G.gzc_aclientA AI [] sp a -> G.gzc_aclientA AI blocks sp a.
Proof.
  intros [above|[image|[(k & [] & _)|(x & [stack|[image|(c & at_ & len & [] & _)]] & eq)]]].
  - now left.
  - right;now left.
  - right;right;right. exists x;split;[now left|exact eq].
  - right;right;right. exists x;split;[right;now left|exact eq].
Qed.

Theorem canonical D ticks L R st d lb bs fk m p g z ds ni b os k q lv sv F ra sp gp tp fc B
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms :
  let map:=bmapA (DState.d_blocks d) bs in
  let blocks:=C.gz_blocksA lb bs fk in
  let g':=GzSetparamsM.params_step g lv sv in
  0<=D -> pre D ticks L R m st d lb bs fk ra sp tp fc lo B ->
  handle m d bs p g -> gz_size g<>0 -> gz_avail_in g=0 -> gz_direct g=0 ->
  gz_strm g=GzDef z ds -> gz_out g=Some (b,os) -> map b=Some k -> gz_next_out g=GpBuf q ->
  rw_cells segs m (p+136) [C8 (wa ni)] ->
  Input.returned L R (ModelA.psa_m st) blocks m map p g z ds ni (ab3_addr k+q) lv sv F ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms ->
  handle (ms_mem ms) d bs p g' /\
  E.effects D sp tp L R lb bs fk p g d lo m st d (ms_mem ms) bs (ms_fcsr ms) B R g'.
Proof.
  intros map blocks g' depth entry writer size empty direct stream output found next prev raw.
  set (X:=GzStateBlkA.gzfpA map p g).
  destruct entry as [(heap & rel & nodup & aux & high & sys & errno & sched & floor & _ & rt & glob & shadow & shadoww & _ & _)
                     (tls & _ & _ & _ & boundary & _ & _ & _ & _ & _ & ids & _)].
  destruct (G.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sys0 & _ & room).
  pose proof (G.gzc_errno_cell_lawA _ _ _ _ _ errno) as errno0.
  change (ATOP+4096<=lo) in floor.
  pose proof (Return.restored L R _ d lb bs fk m p g z ds ni b os k q lv sv F ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ms heap floor ltac:(lia) writer size empty direct
    stream output found next prev raw) as (writer' & same_blocks & same_self & held).
  split;[exact writer'|].
  pose proof (GzWriteSAU.gz_whandle_whandle_cAU _ _ _ _ _ _ _ writer) as relaxed.
  destruct (GzipStreamWindowAU.buffers _ _ m d lb bs p g relaxed size direct)
    as (_ & _ & b0 & os0 & k0 & q0 & _ & _ & _ & _ & _ & _ & ob & tab & _ & no & range & _ & limit & capacity & _).
  rewrite output in ob. injection ob as <- <-. fold map in tab. rewrite found in tab. injection tab as <-.
  rewrite next in no. injection no as <-.
  destruct writer as (_ & rep & _ & _ & owned).
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
                   self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  pose proof (GzipDeflateFrameAU.window_in_handle map p g z ds b os k q (gz_avail_out g) apart self
    stream output found ltac:(lia) ltac:(lia)) as in_handle.
  assert (all:G.gzc_apresA AI blocks (bv_unsigned sp) X m (ms_mem ms)).
  { intros addr bound client off. apply held;[exact bound|exact client|intros touch;exact(off (in_handle addr touch))]. }
  assert (none:G.gzc_apresA AI [] (bv_unsigned sp) (fun _=>False) m (ms_mem ms)).
  { intros addr bound client off. apply all;[exact bound|now apply empty_client|].
    intro touch. destruct (GzipDirectMemoryAU.footprint_block map bs g p addr self owned touch) as (v & member & inside).
    assert (live:In (C.to_ablockS v) blocks) by (unfold blocks,C.gz_blocksA;apply in_or_app;left;apply in_map,in_or_app;now right).
    exact (Convention.dcv_blk_outA AI L R _ blocks m (bv_unsigned sp) v addr heap live ltac:(lia)
      (Convention.dcv_client_nilA AI (bv_unsigned sp) addr ltac:(lia) client) inside). }
  unfold Input.returned in raw.
  destruct (DeflateGz.deflateParams_pm gz_header_zero ds (mkZCall [] (gz_avail_out g) z) lv sv) as [ds' zr].
  destruct raw as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc' & m' & -> & frm & _ &
    _ & _ & memok & _ & stack & _ & _ & _ & _ & _ & _ & _ & heap' & _).
  cbn [ms_mem ms_fcsr MS] in *.
  split.
  - split;[|exact(conj frm (conj nodup ids))].
    split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl L R)|]. split;[exact memok|]. split;[exact stack|].
    split;[eapply (G.gzc_rauxv_keepA AI);first [exact aux|exact none|exact high|runtime]|].
    split;[exact heap'|]. split;[exact rel|].
    split;[intros addr bound client off; apply all;[exact bound|exact client|tauto]|].
    split;[eapply (G.gzc_sys_keepA AI);first [exact sys0|exact none|runtime]|].
    split;[eapply (G.gzc_errno_keepA AI);first [exact errno0|exact none|exact tls|runtime]|].
    split;[eapply (G.gzc_sched_keepA AI);first [exact sched|exact none|runtime]|].
    split;[intros v member;now left|].
    split;[eapply (G.gzc_rt_heapA AI);first [exact heap|exact heap'|exact none|exact rt|runtime]|].
    split;[eapply (G.gzc_glob_keepA AI);first [exact glob|exact none|runtime]|].
    eapply (G.gzc_stksh_keepA AI);first [exact shadow|exact shadoww|exact none|lia|runtime].
  - split;[intros id e at_;now left|]. split;[intros id e v _ _ found';eapply bmapA_In;exact found'|].
    split;[lia|]. split;[exact same_self|]. intros id member. left. now rewrite <-same_blocks.
Qed.
Lemma append_prefix D ticks L R R1 st st1 d d1 lb bs bs1 fk p g g1 g2 m m1 m2
    ra sp tp fc fc1 fc2 lo B :
  pre D ticks L R m st d lb bs fk ra sp tp fc lo B -> 0<D ->
  E.effects D sp tp L R lb bs fk p g d lo m st1 d1 m1 bs1 fc1 B R1 g1 ->
  E.effects D sp tp L R1 lb bs1 fk p g1 d1 lo m1 st1 d1 m2 bs1 fc2 B R1 g2 ->
  E.effects D sp tp L R lb bs fk p g d lo m st1 d1 m2 bs1 fc2 B R1 g2.
Proof.
  intros entry depth prefix (called & kept & listed & tick & self & ids).
  exact (E.compose resv D ticks sp tp L R R1 R1 lb bs bs1 bs1 fk p g g1 g2 lo B
    m m1 m2 st st1 st1 d d1 d1 ra fc fc1 fc2 entry depth prefix called kept listed tick self
    (fun _ _ _ h=>h) ids).
Qed.
End Post.
