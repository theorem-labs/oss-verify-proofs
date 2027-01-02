(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzOpenSAU GzRepsCAU GzLeafStateAU GzLeafKeepAU GzDpostSeqAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailStartAU GzipErrorSavedRegionAU GzRdOpsNrPfAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module N:=GzRdOpsNrLeafPfAU. Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module S:=GzipAvailStartAU.
Module Seq:=GzDpostSeqAU. Module A:=AMalloc_iface.
Local Notation wz:=(Z_to_bv 64). Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation change d lib p g:=(GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) lib) p g).
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Theorem restore frame D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx Rx :
  let top:=bv_unsigned sp in let q:=top-frame in let child:=wz q in let table:=bmapA (DState.d_blocks d) lib in
  0<frame -> frame mod 16=0 -> frame+depth<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m table p g -> gz_in_heapA table g lib ->
  F.post depth child tp L R lb lib fk (change d lib p g) lo m sx dx mx libx fcx B Rx ->
  (forall a cs,q<=a -> a+Z.of_nat (cells_size cs)<=top -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs) /\
  (forall width end_,0<=width -> q<=end_-width -> end_<=top -> end_ mod 16=0 ->
     N.nrl_geoA width end_ lo /\ N.nrl_fpA Rx width end_) /\
  stk psegsAUS mx lo top /\ F.post D sp tp L R lb lib fk (change d lib p g) lo m sx dx mx libx fcx B Rx.
Proof.
  intros top q child table positive aligned deep before repr owned report.
  pose proof before as [(heap & _ & _ & _ & upper & sys & _ & _ & page & _ & _ & _ & sh0 & shw & oldfp & _)
    (thread & align & _ & _ & cap & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stk0 & lower).
  change (ATOP+4096<=lo) in page;change depth with 32768 in deep. pose proof (@ATOP_lo rc). fold top in align,upper,lower,ceiling,stk0.
  assert (qword:bv_unsigned child=q) by (unfold child;apply wa_unsigned;unfold q;lia).
  pose proof (GzipErrorSavedRegionAU.saved_for_rep depth L R m (ModelA.psa_m st) d lb lib fk p g child lo sx dx mx libx fcx B Rx q frame
      heap repr owned ltac:(subst tp;exact report) ltac:(rewrite qword;lia) ltac:(unfold q;lia) ltac:(unfold q;lia)) as same.
  assert (saves:forall a cs,q<=a -> a+Z.of_nat (cells_size cs)<=top -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs).
  { intros a cs start end_ held. eapply GzLeafKeepAU.rw_cells_agree_wkA;[exact held| |];
    intros x band;first [eapply (proj2 (same x ltac:(unfold q in *;lia)))|exact (proj1 (same x ltac:(unfold q in *;lia)))]. }
  assert (upper_stack:stk psegsAUS mx q top).
  { destruct stk0 as (l & h & live). split;[unfold q;lia|]. split;[exact h|]. intros a band.
    pose proof (live a ltac:(unfold q in *;lia)) as old. unfold wview,mrd;rewrite (proj1 (same a ltac:(unfold q in *;lia)));exact old. }
  pose proof report as [(_ & valid & low_stack & _) _]. rewrite qword in low_stack.
  assert (entire:stk psegsAUS mx lo top).
  { pose proof low_stack as (l & _ & lower_live). pose proof upper_stack as (_ & h & upper_live).
    split;[exact l|]. split;[exact h|]. intros a band;destruct (Z_lt_ge_dec a q);[apply lower_live|apply upper_live];lia. }
  split;[exact saves|]. split.
  - intros width end_ width0 space end0 alignment. destruct (S.facts resv D T L R m st d lb lib fk ra sp tp fc lo B before) as (places & _).
    destruct (places width end_ width0 ltac:(unfold q in *;lia) end0 alignment) as (geo & _).
    destruct (Seq.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R Rx lo ltac:(apply Z.leb_le;reflexivity)
      ltac:(apply Z.leb_le;reflexivity) ltac:(lia) (proj1 (proj1 report)) oldfp) as (stack & _ & text & _).
    split;[exact geo|]. split;[exact text|]. eapply rng_sub;[exact stack|unfold q in *;lia|lia].
  - split;[exact entire|].
    assert (off:forall a,0<=a<2^47 -> ~change d lib p g (shadow_of a)).
    { intros a band touch. destruct (PublicWriteFrameAU.w0_errx_blkA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA table p g lib m (shadow_of a)
        repr owned touch) as (block & present & inside).
      assert (listed:In (GzCallAU.to_ablockS block) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
      exact (C.gzc_aheap_off_shadowA AI _ _ _ _ _ block a heap listed band inside). }
    assert (full:F.post (D-frame) child tp L R lb lib fk (change d lib p g) lo m sx dx mx libx fcx B Rx).
    { eapply Seq.gz_call_post_depthA with (aclientS:=C.gzc_aclientA AI)(RATPA:=C.gzc_RATPA)(Dk':=depth);
        [apply C.gzc_apres_clientA|apply C.gzc_aclient_stkshA|apply C.gzc_xsys_off_stkshA|
         change depth with 32768;lia|change depth with 32768;lia|rewrite qword;unfold q,depth;Z.div_mod_to_equations;lia|rewrite qword;unfold q;lia|
         rewrite qword;unfold q;lia|exact thread| |exact report|].
      - intros gap;rewrite qword. eapply (Seq.shok_sub psegsAUS m (top-D) D);[exact (conj sh0 shw)| | | |];unfold q,depth in *;lia.
      - intros a band;apply off;rewrite qword in band;unfold q,depth in *;lia. }
    eapply (Seq.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (A.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
      C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
      (fun l=>A.aresv_ok l resv) (C.gzc_aclientA AI)
      (C.gzc_aheap_frameA AI) (C.gzc_aheap_below_lawA AI) (C.gzc_apres_stk_lawA AI)
      C.gzc_rauxv_frameA C.gzc_sched_frameA C.gzc_rt_frameA C.gzc_glob_frameA C.gzc_sys_pre_lawA
      (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_monoA AI)
      (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA
      D (D-frame) T L R m st d lb lib fk ra sp child tp fc fcx lo B m mx mx (change d lib p g) (change d lib p g) sx dx libx Rx before).
    all:rewrite ?qword;try fold top. all:first [exact full|exact valid|exact upper_stack|tauto|
      intros a h;apply off;unfold q in *;lia|solve [unfold q;lia]|solve [unfold q;Z.div_mod_to_equations;lia]|
      solve [split;[apply wmono_refl|intros;reflexivity]]].
Qed.
End Frame.
