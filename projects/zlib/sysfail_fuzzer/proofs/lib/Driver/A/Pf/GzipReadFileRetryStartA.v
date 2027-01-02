(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP TrampSysStmt GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzReadSA GzWriteSA GzRepsCA
  TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzBandSA GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileErrnoA GzipReadFileStartA GzipReadFileStartWalkA GzipReadFileStartFrameA
  GzipReadFrameA GzipReadFileLoopA GzipReadFileEntryA GzipReadFileEofA GzipReadFileFlagA GzipReadFilePostA
  GzipReadRetryReportA GzipRuntimePinA GzipGetcBufferedFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module File := GzipReadFileEntryA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := TrampSysStmt.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation depth := TrampSysStmt2SA.READ_DEPTH_A.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Definition writes (top E p:Z) := [(top-272,top);(E,E+4);(p+76,p+80)].



Section Retry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Lemma context D T L R m mf st d lb lib fk ra sp tp fc lo B p g n :
  let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let dx:=Frame.cleared d in
  4416<=D -> 0<=n<=32768 -> AddrAS.img_hi<=p -> gz_mode g=GZ_READ ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  munch (writes top E p) m mf -> wmono psegsAS m mf -> mem_inv psegsAS mf -> stk psegsAS mf lo top ->
  rw_cells psegsAS mf E [C4 (wz 0)] -> rw_cells psegsAS mf (p+76) [C4 (wz 0)] ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st dx mf lib fc B R /\
  Frame.pre resv D T L R mf st dx lb lib fk ra sp tp fc lo B /\ pin mf tp /\
  Frame.pre resv depth T L R mf st dx lb lib fk (wz (AddrAS.f_gz_read+1308)) (wz (top-272)) tp fc lo B /\
  handle mf dx lib p (gz_set_again 0 g).
Proof.
  intros top E dx deep width above mode before runtime hand changed wm inv full errno flag.
  pose proof before as [(heap & _ & _ & _ & _ & relation & _ & _ & floor & _)
    (thread_eq & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  subst tp. change (ATOP+4096<=lo) in floor.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ relation) as (cells & _ & room). fold top in room.
  assert (sys:C.gzc_sys_cellsA mf (DslZlibS.zt_sys (DState.d_t d))).
  { eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch psegsAS _ _ _ changed wm)| |exact cells].
    intros x within. change (P.PLAN_TAB AddrAS.d_fabsent<=x<P.SYS_END AddrAS.d_fabsent) in within.
    assert (hi:P.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    assert (hi_heap:AddrAS.img_hi<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc) as atoplo.
    assert (away:E+4<=P.PLAN_TAB AddrAS.d_fabsent \/ P.SYS_END AddrAS.d_fabsent<=E)
      by (unfold E;first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
    change (~(top-272<=x<top) /\ ~(E<=x<E+4) /\ ~(p+76<=x<p+80) /\ True);intuition lia. }
  assert (wide:munch [(io,io+n);(top-4416,top);(P.PLAN_TAB AddrAS.d_fabsent,P.SYS_END AddrAS.d_fabsent);
     P.errno_ivl thread;(p+76,p+80)] m mf).
  { intros x out;apply changed. unfold P.errno_ivl in out;cbn [writes outside] in *;fold E in out;intuition lia. }
  pose proof (GzipReadFilePostA.restore resv D T L R m mf st d lb lib fk ra sp thread fc lo B n p g 4416 [(p+76,p+80)]
    _ 0 ltac:(lia) width before (proj1 runtime) hand ltac:(repeat constructor;cbn;lia) wide wm inv full sys errno) as after.
  split;[exact after|].
  destruct (GzipReadRetryReportA.next_budget resv D T T L R R m mf st st d dx lb lib lib fk ra sp fc fc lo B p g n ra
      even ltac:(lia) width before runtime hand after eq_refl eq_refl (Z.le_refl _) ticks) as (parent & runtime').
  split;[exact parent|]. split;[exact runtime'|]. split.
  - exact (Frame.syscall_pre resv D T L R mf st dx lb lib fk ra sp thread fc lo B deep parent inv full).
  - exact (GzipReadFileFlagA.set_flag L R st d lb lib fk m mf p g top thread n _ 0 0 heap hand mode
      (or_introl eq_refl) eq_refl ltac:(lia) (proj2 width) wide wm flag).
Qed.

Theorem run D T L R m st d lb lib fk lo B p g n bytes suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let offset:=Z.of_nat (length bytes) in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in let dx:=Frame.cleared d in
  4416<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io bytes m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  evtF psegsAS R (fun ms=>exists b1 b2 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz len) (wz (io+offset)) (wz len) (wz len) (wz offset) (wz 0)
       (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz E) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf top /\
    GzipReadFileLoopA.grd_loop_preA p (gz_fd g) len 0 mf R top /\
    Frame.pre resv depth T L R mf st dx lb lib fk (wz (AddrAS.f_gz_read+1308)) (wz (top-272)) tp fc lo B /\
    pin mf tp /\ GzReadSA.buf_bytesA io bytes mf /\ rw_cells psegsAS mf (io+offset) [CB (Z.to_nat len) suffix] /\
    Frame.pre resv D T L R mf st dx lb lib fk ra sp tp fc lo B /\ handle mf dx lib p (gz_set_again 0 g) /\
    F.grd_st_preA p mf R top lo (File.grd_spill3A j0 p E++saved) /\ rw_cells psegsAS mf E [C4 (wz 0)] /\
    rw_cells psegsAS mf (p+76) [C4 (wz 0)] /\ post D sp tp L R lb lib fk (X d lib p g n) lo m st dx mf lib fc B R /\
    munch (writes top E p) m mf /\ wmono psegsAS m mf)
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved dx deep progress width direct mode copy have eof before runtime hand ready prefix suffix0.
  pose proof before as [(heap & _ & _ & _ & _ & _ & _ & _ & _ & _) (thread_eq & _)].
  pose proof ready as (blk & (_ & _ & _ & geo & foot) & away & ptrfp).
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (obj & member & loc & size).
  assert (listed:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (lower & _ & upper).
  change (AddrAS.img_hi<=ab3_addr obj) in lower.
  assert (above:AddrAS.img_hi<=p) by lia.
  destruct (GzipReadFileStartA.fields m _ p g (proj1 (proj1 hand)) mode copy have eof)
    as (how & no_eof & no_have & again & _ & size_cell & fd & fdrange & size_range).
  destruct (GzipReadFileStartA.errno_ready resv D T L R st d lb lib fk lo B ra sp tp fc m p ltac:(lia) before above geo)
    as (err & errgeo & ebounds). fold E top in err,errgeo,ebounds.
  eapply evtF_cut;[eapply GzipReadFileStartWalkA.load with (sz:=gz_size g)(lo:=lo);first [eassumption|unfold len;lia]|].
  intros ms (mx & -> & flag & store & frame).
  pose proof (GzipReadFileEofA.after_field _ _ _ _ _ _ _ _ (p+76) (p+80) ready ltac:(lia) ltac:(lia) store frame) as readyx.
  pose proof frame as (_ & _ & _ & mono).
  destruct (GzipReadFileErrnoA.after_flag p E R top m mx _ blk errgeo err store mono) as (eg & ex).
  eapply evtF_mono;[eapply GzipReadFileStartWalkA.errno_return;[exact readyx|exact ex|exact eg]|].
  intros ms (b1 & b2 & mf & -> & zero & stores & spill & inv & short & wm).
  fold E top in zero,stores,spill,short |- *.
  assert (changed:munch (writes top E p) m mf).
  { eapply munch_trans;intros a out;first [apply store|apply stores];cbn [writes outside] in *;tauto. }
  pose proof (wmono_trans _ _ _ _ mono wm) as writable.
  assert (flag':rw_cells psegsAS mf (p+76) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact flag|exact stores|exact wm|].
    change ((p+76+4<=top-272 \/ top<=p+76) /\ (p+76+4<=E \/ E+4<=p+76) /\ True);intuition lia. }
  pose proof geo as (room & _ & _ & _ & floor).
  pose proof (stk_release psegsAS mf lo (top + -272) _ short spill ltac:(lia)) as full.
  change (stk psegsAS mf lo (top + -272 + 272)) in full. replace (top + -272 + 272) with top in full by ring.
  destruct (context D T L R m mf st d lb lib fk ra sp tp fc lo B p g n deep ltac:(lia) above mode before runtime hand
    changed writable inv full zero flag') as (post' & parent & runtime' & child & cleared).
  pose proof (proj1 (proj1 cleared)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & blk').
  assert (fd':rw_cells psegsAS mf (p+28) [C4 (wz (gz_fd g))]).
  { eapply rw_cells_transport;[exact fd|exact changed|exact writable|].
    change (disjoint_from (writes top E p) (p+28) 4);cbn [writes disjoint_from];intuition lia. }
  assert (iohigh:io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (ioaway:E+4<=io \/ io+32768<=E)
    by (unfold E;rewrite thread_eq;first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  exists b1,b2,mf. split;[reflexivity|]. split.
  - unfold GzipReadFileLoopA.grd_loop_preA. repeat first [exact fdrange|assumption|unfold len;lia|split].
  - split;[exact child|]. split;[exact runtime'|]. split.
    + eapply rw_cells_transport;[exact prefix|exact changed|exact writable|].
      cbn [writes disjoint_from cells_size csize];rewrite Nat.add_0_r;fold offset;intuition lia.
    + split.
      * eapply rw_cells_transport;[exact suffix0|exact changed|exact writable|].
        cbn [writes disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by (unfold len;lia);unfold len;intuition lia.
      * split;[exact parent|]. split;[exact cleared|]. split.
        -- exact (conj blk' (conj (conj spill (conj short (conj inv (conj geo foot)))) (conj away ptrfp))).
        -- exact (conj zero (conj flag' (conj post' (conj changed writable)))).
Qed.
End Retry.
