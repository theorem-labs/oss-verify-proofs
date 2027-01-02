(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU GzDpostSeqAU GzRepsCAU GzLeafStateAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchGzipIssueAU GzipFetchLoopPublicAU GzipFetchLayoutAU
  GzipFetchLoopSetupAU GzipReadFrameAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookReturnAU LookFieldMemoryAU
  GzipReadRetryInputAU GzipReadRetryReportAU GzipGetsNativeFetchAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Loop:=GzipFetchLoopSetupAU. Module Issue:=GzipFetchGzipIssueAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Definition frame_size:Z:=192.

Lemma inside_frame m mx q saved a cs :
  rw_cells image m q saved -> rw_cells image mx q saved -> rw_cells image m a cs ->
  q<=a -> a+Z.of_nat (cells_size cs)<=q+Z.of_nat (cells_size saved) -> rw_cells image mx a cs.
Proof.
  intros [[wf (_ & _ & old)] _] [[_ (_ & _ & new)] (_ & _ & access)]
    [[valid (start & bound & read)] (lo & hi & _)] left right.
  pose proof (cells_bytes_length saved wf) as full. pose proof (cells_bytes_length cs valid) as width.
  split;[split;[exact valid|]|].
  - split;[exact start|]. split;[exact bound|]. intros i in_cs.
    set (j:=Z.to_nat (a+Z.of_nat i-q)).
    assert (offset:Z.of_nat j=a+Z.of_nat i-q) by (unfold j;rewrite Z2Nat.id;lia).
    assert (within:(j<length (cells_bytes saved))%nat) by lia.
    replace (a+Z.of_nat i) with (q+Z.of_nat j) by lia.
    rewrite (new j within),<-(old j within),offset. replace (q+(a+Z.of_nat i-q)) with (a+Z.of_nat i) by ring.
    now apply read.
  - split;[exact lo|]. split;[exact hi|]. intros i valid_i.
    replace (a+i) with (q+(a+i-q)) by ring. apply access;lia.
Qed.

Section Restore.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation window d lib p g := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.no_buf a).
Local Notation native d lib p g := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a).
Theorem restore T D L R Rx m prior start final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g saved :
  let top:=bv_unsigned sp in let q:=top-frame_size in
  frame_size<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  Z.of_nat (cells_size saved)=frame_size ->
  munch [(q,top)] m prior -> wmono image m prior -> rw_cells image prior q saved ->
  F.post (D-frame_size) (wz q) tp L R lb lib fk (fun a=>p+160<=a<p+172) lo prior st d start lib fc B R ->
  rw_cells image start q saved -> Loop.locals p q start ->
  F.post (D-frame_size) (wz q) tp L R lb lib fk (native d lib p g) lo start sx dx final libx fcx B Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx ->
  rw_cells image final q saved /\ Loop.locals p q final /\
  GzRdOpsNrLeafPfAU.nrl_geoA frame_size top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA Rx frame_size top /\
  mem_inv image final /\ stk image final lo q /\
  F.post D sp tp L R lb lib fk (window d lib p g) lo m sx dx final libx fcx B Rx /\
  LazyCallRegion.agrees image GzipGetsNativeFetchAU.destination m final /\
  (forall t site,bv_unsigned site mod 2=0 -> DState.d_alloc_n dx+t<2^31 ->
     F.pre resv D t L Rx final sx dx lb libx fk site sp tp fcx lo B /\ pin final tp).
Proof.
  intros top q deep entry pinned initial size push mono prior_frame cursor entry_frame locals call schedule config ticks.
  assert (inner:F.post (D-frame_size) (wz q) tp L R lb lib fk (window d lib p g) lo prior sx dx final libx fcx B Rx).
  { eapply LookFieldMemoryAU.combine;[exact cursor|exact call|]. intros a [written|[old|empty]].
    - left;left;lia.
    - now left.
    - unfold GzReadP.in_buf in empty;lia. }
  destruct (GzipFetchLookReturnAU.restore_at resv T D L R Rx m prior final st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g saved
     deep entry initial push mono prior_frame size inner) as (frame & geo & foot & valid & low & parent).
  split;[exact frame|]. split.
  - unfold Loop.locals in locals |- *. repeat match type of locals with _ /\ _=>let slot:=fresh "slot" in destruct locals as [slot locals] end.
    repeat match goal with |- _ /\ _=>split end.
    all:eapply (inside_frame start final q saved);[exact entry_frame|exact frame|eassumption|lia|].
    all:rewrite size;unfold frame_size;cbn [cells_size csize];lia.
  - split;[exact geo|]. split;[exact foot|]. split;[exact valid|]. split;[exact low|]. split;[exact parent|].
    pose proof entry as [(hp & _) (thread & _)].
    assert (only:F.post D sp tp L R lb lib fk (gzfpA (bmapA (DState.d_blocks d) lib) p g) lo m sx dx final libx fcx B Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact parent|]. intros a [x|none];tauto. }
    split.
    + intros a within;eapply GzipReadRetryInputAU.scratch_kept;[exact hp|exact initial|exact thread|exact only|now left].
    + intros t site aligned budget;subst tp.
      eapply (GzipReadRetryReportAU.next_budget resv D T t L R Rx m final st sx d dx lb lib libx fk ra sp fc fcx lo B p g 0 site);
        first [assumption|solve [unfold frame_size in *;lia]|idtac].
      eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact only|now left].
Qed.
End Restore.
