(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS StrError GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzWriteSA GzRepsCA GzStackDepthsSA GzOpenSA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileA GzipReadFileReportA GzipReadFileStartFrameA
  GzipRuntimePinA GzipErrorResultA GzipReadRetryFactsA GzipReadRetryOwnedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module W := GzipFetchFileA.
Local Notation wz := (Z_to_bv 64).
Local Notation back := (wz (AddrAS.f_gz_fetch+1108)).
Local Notation atstr := (wz (AddrAS.f_gz_fetch+1088)).
Local Notation E tp := (C.gzc_errno_addrA tp).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzOpenS.GZERROR_TICKS.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Section Call.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem run resv L R m st d lb lib fk sp gp tp p g out cap lo B t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let err:=DslZlibS.zt_errno (DState.d_t d) in let msg:=Some (StrError.strerror_m err) in
  bv_unsigned sp<=ABase.al_top L -> pre resv depth ticks L R m st d lb lib fk back sp tp fc lo B ->
  pin m tp -> handle m d lib p g -> 0<p<2^64 -> gz_mode g=GZ_READ -> -2^31<=err<2^31 ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv g (-1) msg d) st
    (fun v sx Rx ms=>let h:=fst v in let dx:=snd v in
      exists mx libx fx fcx i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6,
      ms=W.load_state (AddrAS.f_gz_fetch+1108) p out (-1) back sp gp tp i0 i1 i2 (E tp)
        y0 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fx fcx mx /\
      post depth sp tp L R lb lib fk (GzOpenSA.gz_error_xA (lm d lib) p g) lo m sx dx mx libx fcx B Rx /\
      GzCallA.gz_bkeepA d dx lib (GzOpenSA.gz_error_xA (lm d lib) p g) /\ GzCallA.gz_lkeepA d dx lib libx /\
      rep mx (lm dx libx) p h /\ gz_in_heapA (lm dx libx) h libx /\ GzipReadRetryFactsA.fresh d dx /\
      DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
      DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+1 /\ (exists b,h=gz_error_m g (-1) msg b) /\
      (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b))
    (W.load_state AddrAS.f___interceptor_trampoline_strerror p out cap atstr sp gp tp t0 t1 t2 (E tp)
       (wz err) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros err msg limit entry pinned held pos mode erange.
  pose proof entry as [(_ & _ & unique & _ & _ & sys & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image & _) & _)
    (thread & _ & _ & _ & _ & _ & _ & low & budget & _)];subst tp.
  pose proof (SysCellsP.sys_cells_wf psegsAS AddrAS.d_fabsent m _ (proj1 (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys))) as wf.
  assert (fit:DState.d_alloc_n d+1<2^31) by (unfold ticks in budget;lia).
  assert (short:forall txt,msg=Some txt -> (length txt<=40)%nat)
    by (intros txt eq;injection eq as <-;apply GzReadRunPf.strerror_short).
  eapply ImplAKit.implMDA_mono.
  - eapply GzipReadRetryOwnedA.outcome with (p:=p)(m:=m)(lib:=lib);
      [exact held|exact mode|exact wf|exact low|exact fit|exact short|].
    eapply GzipReadRetryFactsA.outcome_budget with (p:=p)(m:=m)(lib:=lib);
      [exact held|exact mode|exact wf|exact low|exact fit|exact unique|exact short|].
    unfold W.load_state. eapply GzipReadFileReportA.diagnose with (back:=back)(error_s8:=wz (-1));
      [exact limit|exact entry|exact pinned|exact held|exact pos|exact mode|exact erange|].
    intros. replace (ret_pc atstr) with atstr by (apply bv_eq;vm_compute;reflexivity).
    apply (W.error_call p out cap);exact image.
  - intros [h dx] sx Rx ms [[ans [fresh [schedule [config [cost shape]]]]] owner].
    destruct ans as (fx & fcx & floats & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6
      & mx & libx & eq & after & blocks & maps & repr & heap & _).
    exists mx,libx,fx,fcx,i0,i1,i2,y0,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6.
    replace (ret_pc back) with back in eq by (apply bv_eq;vm_compute;reflexivity).
    split;[exact eq|]. exact (conj after (conj blocks (conj maps (conj repr (conj heap
      (conj fresh (conj schedule (conj config (conj cost (conj shape owner)))))))))).
Qed.
End Call.
