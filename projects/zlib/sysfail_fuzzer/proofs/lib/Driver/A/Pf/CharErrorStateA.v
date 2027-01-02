(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzDpostSeqA GzCallInstSA GzCallA GzWriteSA GzRepsCA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzipErrorDeniedA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrWhinvPfA PublicWriteFrameA GzWriteIdlePfA
  CharNativeGuardA CharNativeRepresentationA WriterDirectCellsA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation gd:=GzRepsCA.gz_defrepCA.
Local Notation gi:=GzRepsCA.gz_infrepCA.
Local Notation rep:=(GzOpenSA.repA gd gi).
Local Notation whandle:=(GzWriteSA.gz_whandleA gd gi).
Local Notation handle:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation mapping d bs:=(bmapA (DState.d_blocks d) bs).
Local Notation errx d bs p g:=(GzOpenSA.gz_error_xA (mapping d bs) p g).
Local Notation clear g:=(gz_error_m g 0 None None).
Section State.
Context {rc:runConstT}.
Local Notation AI:=(@AInstanceFSA.AI_SA rc).
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation loc:=AciLocaleSA.LOCP_SA.
Local Notation post:=(@GzOpenSA.cpostA rc heap (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA
   GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
   GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
Local Notation owned LB bs X := (forall a, X a -> exists k, In k (LB++bs) /\ ab3_addr k<=a<ab3_addr k+ab3_size k).
Lemma extend resv D T inner L R R' m st d LB bs FK ra sp tp fc lo B X st' d' m' bs' fc' :
  0<inner<=D -> (bv_unsigned sp-inner) mod 8=0 ->
  write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B ->
  owned LB bs X ->
  post inner sp tp L R LB bs FK X lo m st' d' m' bs' fc' B R' ->
  post D sp tp L R LB bs FK X lo m st' d' m' bs' fc' B R'.
Proof.
  intros ROOM ALIGN PRE OWN CP.
  destruct PRE as [(HE & _ & _ & _ & SPB & SY & _ & _ & LOW & _ & _ & _ & SH & SW & _) (TP & _ & _ & _ & B47 & _)].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ SY) as (_ & _ & FLOOR).
  change (ATOP+4096<=lo) in LOW. change (lo<=bv_unsigned sp-D) in FLOOR.
  pose proof (@RunDraw.atop_range rc).
  eapply GzDpostSeqA.gz_call_post_depthA with (aclientS:=GzCallInstSA.gzc_aclientA AI) (RATPA:=GzCallInstSA.gzc_RATPA) (Dk':=inner);
    first [exact CP|exact TP|exact ALIGN|apply GzCallInstSA.gzc_apres_clientA|
      apply GzCallInstSA.gzc_aclient_stkshA|apply GzCallInstSA.gzc_xsys_off_stkshA|
      solve [unfold GzCallA.GZA_PAGE in *;lia]|idtac].
  - intro gap. eapply (GzDpostSeqA.shok_sub psegsAS m (bv_unsigned sp-D) D);[exact (conj SH SW)|lia..].
  - intros a WINDOW TOUCH. destruct (OWN _ TOUCH) as (k & member & inside).
    eapply (GzCallInstSA.gzc_aheap_off_shadowA AI L R _ _ m k a HE);[|lia|exact inside].
    unfold GzCallA.gz_blocksA. apply in_or_app;left;now apply in_map.
Qed.

Lemma reenter resv D T inner L R R' m st d LB bs FK ra sp tp fc lo B p g st' d' m' bs' fc' :
  0<inner<=D -> (bv_unsigned sp-inner) mod 8=0 ->
  write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B ->
  GzipRuntimePinA.pin psegsAS loc m tp -> gz_mode g=GZ_WRITE -> handle m d bs p g ->
  DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
  post inner sp tp L R LB bs FK (errx d bs p g) lo m st' d' m' bs' fc' B R' ->
  GzCallA.gz_lkeepA d d' bs bs' -> rep m' (mapping d' bs') p (clear g) ->
  GzStateBlkA.gz_in_heapA (mapping d' bs') (clear g) bs' -> GzOpenSA.gz_error_lookup_keepA g d d' ->
  write_prekit44 AI resv D T L R' m' st' d' LB bs' FK ra sp tp fc' lo B /\
  GzipRuntimePinA.pin psegsAS loc m' tp /\ whandle m' d' bs' p (clear g) /\
  post D sp tp L R LB bs FK (errx d bs p g) lo m st' d' m' bs' fc' B R'.
Proof.
  intros ROOM ALIGN PRE PIN MODE [[REP [_ WR]] IH] S C TICK CP LK REP' IH' LOOK.
  pose proof PRE as [(HE & LR & _) (TP & _)].
  pose proof (GzWriteIdlePfA.gzwi_in_heap_app _ g LB bs IH) as IH2.
  assert (OWN:owned LB bs (errx d bs p g)).
  { intros a H. exact (PublicWriteFrameA.w0_errx_blkA gd gi _ p g _ m a REP IH2 H). }
  pose proof (extend resv D T inner L R R' m st d LB bs FK ra sp tp fc lo B (errx d bs p g) st' d' m' bs' fc' ROOM ALIGN PRE OWN CP) as FULL.
  pose proof (GzipErrorDeniedA.heap_off_pin resv D T L R m st d LB bs FK ra sp tp fc lo B _ PRE OWN) as OFF.
  destruct (GzipErrorDeniedA.after_effect resv D T L R R' m m' st st' d d' LB bs bs' FK ra sp tp fc fc' lo B _ PRE PIN FULL OFF S C TICK ltac:(lia))
    as [NEXT PIN'].
  split;[exact NEXT|]. split;[exact PIN'|]. split;[|exact FULL].
  destruct (WR MODE) as [HAVE INVAR]. pose proof (proj1 INVAR) as W.
  pose proof CP as [(_ & _ & _ & _ & HE' & LR' & AP & _) _]. rewrite TP in AP.
  split;[exact MODE|]. split;[exact REP'|]. split;[exact HAVE|]. split;[|exact IH'].
  eapply (GzErrWhinvPfA.gz_error_whinv_keptA heap (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA gd gi
    (GzCallInstSA.gzc_aclientA AI) (GzCallInstSA.gzc_apres_clientA AI) (GzCallInstSA.gzc_aclient_heapA AI)
    (GzCallInstSA.gzc_aheap_blk_eqA AI) (GzCallInstSA.gzc_aheap_off_xsysA AI) (GzCallInstSA.gzc_aheap_id_eqA AI)
    L R R' _ _ LB bs bs' FK m m m' d d' p (bv_unsigned sp) g (clear g));
    first [eassumption|reflexivity|apply GzErrorRun.gz_error_m_wokw;exact W].
Qed.
End State.

Section Seek.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (m:word->option BvBase.byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation ev ip regs:=(evtF psegsAS R Q (MS regs F ip fc None m (seg_rom psegsAS))).
  Local Notation pc ofs:=(wz (addr! (AddrAS.f_gzputc+ofs))).
  Lemma seek resv D T L st d LB bs FK ra tp lo B p g :
    0<p -> whandle m d bs p g ->
    write_prekit44 AInstanceFSA.AI_SA resv D T L R m st d LB bs FK ra x2 tp fc lo B ->
    (gz_skip g=0 -> ev (pc 0x19c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (gz_skip g)) (wz 0) x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (gz_skip g<>0 -> ev (wz AddrAS.f_gz_zero) (mkR (pc 0x190) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz 0) x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev (pc 0x16c) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros P H PRE ZERO PEND. pose proof H as (MODE & REP & HAVE & INV & IH).
    pose proof (GzWriteSA.gz_whandle_whandle_cA gd gi m d bs p g H) as HC.
    destruct (WriterDirectCellsA.gwc_cells_rd gd gi m d bs p g HC) as (_ & _ & _ & _ & SK & _).
    destruct (WriterDirectCellsA.gwc_bounds gd gi m d bs p g HC) as (_ & _ & SKR & _).
    destruct (GzWriteIdlePfA.gzwi_cellsA gd gi m _ p g REP) as (_ & _ & BLK & _).
    destruct PRE as [(HE & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & (_ & _ & IMG & _) & _) _].
    assert (HANY:handle m d bs p g).
    { split;[split;[exact REP|split]|exact IH].
      - intro MR. rewrite MODE in MR;discriminate.
      - intros _. exact (conj HAVE INV). }
    pose proof (CharNativeRepresentationA.footprint L R _ m d LB bs FK p g HANY HE) as FP.
    eapply CharNativeGuardA.seek_pending;eassumption.
  Qed.
End Seek.
