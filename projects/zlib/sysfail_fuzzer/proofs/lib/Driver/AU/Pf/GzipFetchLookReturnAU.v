(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookFailureAU GzipReadNestedFrameAU GzipAvailStartAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
Local Notation frame_size:=GzipFetchLookFailureAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma restore_at T D L R Rx m start mx st sx d dx lb lib libx fk ra sp tp fc fc' lo B p g saved :
  let top:=bv_unsigned sp in let q:=top-frame_size in
  frame_size<D -> pre D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  munch [(q,top)] m start -> wmono image m start -> rw_cells image start q saved -> Z.of_nat (cells_size saved)=frame_size ->
  post (D-frame_size) (wz q) tp L R lb lib fk (window d lib p g) lo start sx dx mx libx fc' B Rx ->
  rw_cells image mx q saved /\ GzRdOpsNrLeafPfAU.nrl_geoA frame_size top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA Rx frame_size top /\
  mem_inv image mx /\ stk image mx lo q /\ post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx.
Proof.
  intros top q width pre0 hand writes wm cells size inner.
  assert (nested:post (D-frame_size) (wz q) tp L R lb lib fk
      (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a) lo start sx dx mx libx fc' B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact inner|]. intros a [touch|empty];[now left|contradiction]. }
  destruct (GzipReadNestedFrameAU.pop resv frame_size D T L R Rx m start mx st sx d dx lb lib libx fk ra sp tp fc fc' lo B saved p g 0
    ltac:(unfold frame_size in *;lia) eq_refl ltac:(lia) size pre0 hand writes wm cells nested) as (restored & parent).
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _ & _ & _ & _ & _ & oldfp & _) (_ & align & _ & _ & _ & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). fold top in room,align,ceiling.
  change (ATOP+4096<=lo) in page. pose proof (proj1 parent) as (fpk & valid & stack & _). fold top in stack.
  destruct (proj1 (GzipAvailStartAU.facts resv D T L R m st d lb lib fk ra sp tp fc lo B pre0)
      frame_size top ltac:(unfold frame_size;lia) ltac:(lia) ltac:(lia) align) as [geo _].
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo ltac:(apply Z.leb_le;reflexivity)
    ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fpk oldfp) as (stackfp & _ & text & _).
  assert (foot:GzRdOpsNrLeafPfAU.nrl_fpA Rx frame_size top) by (split;[exact text|eapply rng_sub;[exact stackfp|pose proof (proj1 geo);lia|lia]]).
  assert (low:stk image mx lo q) by (apply (proj1 (stk_split image mx lo q top stack ltac:(unfold q;pose proof (proj1 geo);unfold frame_size in *;lia)))).
  split;[exact restored|]. split;[exact geo|]. split;[exact foot|]. split;[exact valid|]. split;[exact low|].
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact parent|]. intros a [touch|empty];[now left|unfold GzReadP.in_buf in empty;lia].
Qed.

Definition restore := restore_at GzReadPW2.GZFETCH_TICKS_W.

Theorem failure D L R Rx m start mx st sx d dx lb lib libx fk ra sp tp fc fc' lo B p g pad
    gp t0 t1 t2 c0 c1 b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6 fr
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let top:=bv_unsigned sp in let q:=top-frame_size in let link:=GzipFetchLookFailureAU.resume in
  let saved:=CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  frame_size<D -> pre D GzReadPW2.GZFETCH_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  munch [(q,top)] m start -> wmono image m start -> rw_cells image start q saved ->
  post (D-frame_size) (wz q) tp L R lb lib fk (window d lib p g) lo start sx dx mx libx fc' B Rx ->
  evtF image Rx (fun last=>exists b1',
     last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) b1' b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (ret_pc ra) fc' None mx (seg_rom image) /\ post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx libx fc' B Rx)
    (MS (mkR link (wz q) gp tp t0 t1 t2 c0 c1 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
       fr (ret_pc link) fc' None mx (seg_rom image)).
Proof.
  intros top q link saved width pre0 hand writes wm cells inner.
  destruct (restore D L R Rx m start mx st sx d dx lb lib libx fk ra sp tp fc fc' lo B p g saved
    width pre0 hand writes wm cells eq_refl inner) as (restored & geo & foot & valid & low & parent).
  assert (pc:ret_pc link=link) by (unfold link,GzipFetchLookFailureAU.resume;apply ret_pc_even;[split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity|reflexivity]).
  rewrite pc. eapply evtF_mono;[eapply GzipFetchLookFailureAU.from_look;[exact geo|exact foot|exact valid|exact low|exact restored]|].
  intros last (v & -> & _). exists v;split;[unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity|].
  exact parent.
Qed.
End Caller.
