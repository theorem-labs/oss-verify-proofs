(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel GzipReadFileModel GzBoundS SysState StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzDpostMonoA GzDpostSeqA GzCallA GzCallInstSA GzOpenSA GzStateA
  GzStackDepthsSA GzRepsCA GzWriteSA GzReadSAW2 GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileReportedPostA GzipReadFileReportKeepA GzipReadFileErrorFinishA GzipReadFileEntryA
  GzipReadFrameA GzipReadRetryFactsA GzipGetcBufferedFrameA PublicWriteFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module M := GzipReadFileErrorModel.
Module Keep := GzipReadFileReportKeepA.
Module Post := GzipReadFileReportedPostA.
Module F := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation site := (wz (AddrAS.f_gz_read+1572)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation te := GzOpenS.GZERROR_TICKS.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (gzfpA (lm d lib) p g).
Local Notation X d lib p g n := (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rep := (GzStateA.gzrepA gd gi).
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation got bytes := (Z.of_nat (length bytes)).

Section Return.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Definition result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    bytes h dx sx Rx ms :=
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fc final libx,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz (got bytes)) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m sx dx final libx fc B Rx /\
    GzCallA.gz_lkeepA d dx lib libx /\ gz_in_heapA (lm dx libx) h libx /\ GzCallA.gz_bkeepA d dx lib (fp d lib p g) /\
    GzReadSAW2.rd_hpostW2A gd gi snd p (bytes,h) final (lm dx libx) /\ GzReadSA.buf_bytesA io bytes final /\
    GzReadSAW2.blk_mkeepA g h (lm d lib) (lm dx libx) /\ (exists junk,rw_cells psegsAS final io [CB (Z.to_nat n) junk]) /\
    got bytes<=n.

 
Lemma prefix D L R m first d di lb lib fk p g gi n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    st fc bytes h dx sx Rx ms :
  DState.d_blocks di=DState.d_blocks d -> gz_blks gi=gz_blks g -> gz_self gi=gz_self g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st di first lib fc B R ->
  result D L R first di lb lib fk p gi n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 bytes h dx sx Rx ms ->
  result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 bytes h dx sx Rx ms.
Proof.
  intros table same self earlier (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr &
    fcx & final & libx & returned & last & listed & live & kept & fields & data & mapped & window & amount).
  unfold gzfpA in last,kept. unfold GzCallA.gz_lkeepA in listed. unfold GzCallA.gz_bkeepA in kept.
  unfold GzReadSAW2.blk_mkeepA in mapped.
  rewrite table,same,self in last,kept. rewrite table in listed. rewrite table,same in mapped.
  exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fcx,final,libx. split;[exact returned|]. split.
  - eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    + eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact earlier|exact last].
    + intros a [hit|hit];exact hit.
  - exact (conj listed (conj live (conj kept (conj fields (conj data (conj mapped (conj window amount))))))).
Qed.

Theorem run_window_budget T resv D L R m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    sy err failed j0 (prior bytes:list Z) sx dx Rx mx libx h fx fcx i0 i1 i2 a1 a2 a3 a4 a5 a6 a7 i3 i4 i5 i6 :
  let offset:=got prior in let total:=offset+n in let delivered:=prior++bytes in
  let top:=bv_unsigned sp in let child:=wz (top + -272) in let d1:=state d sy err in let gf:=M.flagged g err in
  let change:=GzOpenSA.gz_error_xA (lm d1 lib) p gf in
  let saved:=GzipReadFileEntryA.grd_spill3A j0 p (C.gzc_errno_addrA tp) ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  depth<=D-272 -> got bytes<n -> total<=32768 -> gz_mode g=GZ_READ -> gz_eof g=0 -> GzipReadFileHandleA.room g (got bytes) ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g total) lo m st d1 failed lib fc B R ->
  pre resv D te L R failed st d1 lb lib fk site sp tp fc lo B -> handle failed d1 lib p gf ->
  F.grd_st_preA p failed R top lo saved -> GzReadSA.buf_bytesA io delivered failed ->
  (exists suffix,rw_cells psegsAS failed (io+got delivered) [CB (Z.to_nat (total-got delivered)) suffix]) ->
  (exists alloc,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) ->
  post depth child tp L R lb lib fk change lo failed sx dx mx libx fcx B Rx ->
  GzCallA.gz_bkeepA d1 dx lib change -> GzCallA.gz_lkeepA d1 dx lib libx ->
  rep mx (lm dx libx) p h -> gz_in_heapA (lm dx libx) h libx -> GzipReadRetryFactsA.fresh d1 dx ->
  evtF psegsAS Rx (result D L R m d lb lib fk p g total lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     delivered (M.after_error h n (got bytes)) dx sx Rx)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz (io+offset)) (wz n) (wz n) (wz offset) (wz (got bytes))
      site gp tp i0 i1 i2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 i3 i4 i5 i6 fx fcx mx top).
Proof.
  intros offset total delivered top child d1 gf change saved deep short width mode eof bound before old first parent flagged ready prefix [suffix tail]
    [alloc shape] report blocks listed represented owned fresh.
  assert (counted:got delivered=offset+got bytes) by (unfold delivered,offset;rewrite length_app,Nat2Z.inj_add;reflexivity).
  pose proof before as [(hp & relation & _) (thread_eq & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  subst tp. pose proof parent as [(hpf & _ & _ & _ & _ & sys & _ & _ & page & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in room;change (ATOP+4096<=lo) in page.
  assert (floor:ATOP<=top-272) by (unfold depth in deep;lia).
  assert (fmode:gz_mode gf=GZ_READ) by (unfold gf,M.flagged;destruct (err =? SysState.EAGAIN);exact mode).
  pose proof (Keep.model g err alloc) as (same_mode & same_eof & same_pos & same_have & same_skip & _).
  fold gf in same_mode,same_eof,same_pos,same_have,same_skip. rewrite <-shape in same_mode,same_eof,same_pos,same_have,same_skip.
  assert (hmode:gz_mode h=GZ_READ) by congruence.
  assert (heof:gz_eof h=0) by congruence.
  pose proof (Keep.returned_handle failed d1 lib p gf mx dx libx err alloc h flagged fmode shape represented owned) as hand.
  destruct (Keep.fields mx _ p h represented hmode) as (_ & position & end_input). rewrite heof in end_input.
  pose proof (Keep.frame depth L R failed (ModelA.psa_m st) d1 lb lib fk p gf top lo sx dx mx libx fcx B Rx h saved
                  hpf flagged ready floor eq_refl report hand hmode) as ready'.
  destruct (Keep.output depth L R failed (ModelA.psa_m st) d1 lb lib fk p gf child lo sx dx mx libx fcx B Rx total delivered suffix
                hpf flagged report ltac:(unfold total in *;lia) prefix tail) as (data & _ & window).
  pose proof report as [(_ & _ & _ & _ & hpx & _ & _) _].
  eapply evtF_mono.
  - eapply GzipReadFileErrorFinishA.finish_at with (ps:=gz_pos h)(lo:=lo)(E:=C.gzc_errno_addrA thread);
      [exact ready'|lia|unfold total,offset in *;lia|exact position|exact end_input].
  - intros ms (y1 & y2 & final & -> & advanced & delta & mono & valid & stack).
    pose proof (Post.restore resv D te L R failed st d1 lb lib fk site sp thread fc lo B p gf total sx dx mx libx fcx Rx h final
               deep parent flagged report hand delta mono valid stack) as last.
    pose proof (Post.compose D L R m st d lb lib fk sp thread fc lo B p g total sy err failed sx dx final libx fcx Rx first last) as final_post.
    assert (room_h:GzipReadFileHandleA.room h (got bytes)).
    { unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in *;now rewrite same_pos,same_skip,same_have. }
    pose proof (GzipReadFileErrorFinishA.handle_advance L Rx sx dx lb libx fk mx final p h top (got bytes)
        hpx hand hmode room_h floor ltac:(unfold total,offset in *;lia) delta mono advanced) as final_handle.
    set (v:=M.after_error h n (got bytes)).
    assert (shape_v:v=GzipReadFileModel.advance h (got bytes)).
    { unfold v,M.after_error. change (gz_eof (GzipReadFileModel.advance h (got bytes))) with (gz_eof h).
      rewrite heof,Z.eqb_refl;cbn [negb];now rewrite Bool.andb_false_r. }
    rewrite <-shape_v in final_handle.
    assert (vmode:gz_mode v=GZ_READ).
    { unfold v,M.after_error;destruct (_ && _)%bool;exact hmode. }
    pose proof (proj1 (proj1 final_handle)) as repr.
    destruct ((proj1 (proj2 (proj1 final_handle))) vmode) as (rh & wq & ui & _ & copy).
    assert (hpost:GzReadSAW2.rd_hpostW2A gd gi snd p (delivered,v) final (lm dx libx))
      by exact (conj (conj repr rh) (conj wq (conj ui copy))).
    assert (kept:GzCallA.gz_bkeepA d dx lib (fp d lib p g)).
    { intros id e mapping. destruct (blocks id e mapping) as [keep|freed];[now left|right].
      intros k mem ptr a band. apply (proj1 (Post.flagged_window (lm d lib) p g err a)).
      eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 flagged))|exact (freed k mem ptr a band)]. }
    pose proof final_post as [(_ & _ & _ & _ & final_heap & relx & _) _].
    pose proof (GzipReadRetryFactsA.map L Rx sx final d dx lb lib libx fk g v final_heap relation relx ids
                   (proj2 old) (proj2 final_handle) listed fresh) as preserved.
    destruct (GzipGetcBufferedFrameA.block m d lib p g old) as (k & live & address & _).
    assert (known:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;now right).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp known) as above.
    change (AddrAS.img_hi<=ab3_addr k) in above. assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    assert (retain:forall cs,Z.of_nat (cells_size cs)<=total -> rw_cells psegsAS mx io cs -> rw_cells psegsAS final io cs).
    { intros cs len cells;eapply rw_cells_transport;[exact cells|exact delta|exact mono|].
      cbn [disjoint_from];intuition lia. }
    unfold result. exists i0,i1,i2,y1,y2,a3,a4,a5,a6,a7,i3,i4,i5,i6,fx,fcx,final,libx.
    split;[now rewrite counted|]. split;[exact final_post|]. split;[exact listed|]. split;[exact (proj2 final_handle)|].
    split;[exact kept|]. split;[exact hpost|]. split.
    + apply retain;[cbn [cells_size csize];rewrite Nat.add_0_r;unfold total in *;lia|exact data].
    + split;[exact preserved|]. split;[|unfold total in *;lia]. exists (map (Z_to_bv 8) delivered++suffix).
      apply retain;[cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id;unfold total,offset in *;lia|exact window].
Qed.

Definition run_window := run_window_budget tc.

Theorem run resv D L R m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    sy err failed j0 bytes sx dx Rx mx libx h fx fcx i0 i1 i2 a1 a2 a3 a4 a5 a6 a7 i3 i4 i5 i6 :
  let top:=bv_unsigned sp in let child:=wz (top + -272) in let d1:=state d sy err in let gf:=M.flagged g err in
  let change:=GzOpenSA.gz_error_xA (lm d1 lib) p gf in
  let saved:=GzipReadFileEntryA.grd_spill3A j0 p (C.gzc_errno_addrA tp) ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  depth<=D-272 -> got bytes<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_eof g=0 -> GzBoundS.gz_bndU g ->
  pre resv D tc L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  post D sp tp L R lb lib fk (X d lib p g n) lo m st d1 failed lib fc B R ->
  pre resv D te L R failed st d1 lb lib fk site sp tp fc lo B -> handle failed d1 lib p gf ->
  F.grd_st_preA p failed R top lo saved -> GzReadSA.buf_bytesA io bytes failed ->
  (exists suffix,rw_cells psegsAS failed (io+got bytes) [CB (Z.to_nat (n-got bytes)) suffix]) ->
  (exists alloc,h=gz_error_m gf (-1) (Some (StrError.strerror_m err)) alloc) ->
  post depth child tp L R lb lib fk change lo failed sx dx mx libx fcx B Rx ->
  GzCallA.gz_bkeepA d1 dx lib change -> GzCallA.gz_lkeepA d1 dx lib libx ->
  rep mx (lm dx libx) p h -> gz_in_heapA (lm dx libx) h libx -> GzipReadRetryFactsA.fresh d1 dx ->
  evtF psegsAS Rx (result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     bytes (M.after_error h n (got bytes)) dx sx Rx)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz io) (wz n) (wz n) (wz 0) (wz (got bytes))
      site gp tp i0 i1 i2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 i3 i4 i5 i6 fx fcx mx top).
Proof.
  intros top child d1 gf change saved deep short width mode eof bound before old first parent flagged ready prefix tail shape
    report blocks listed represented owned fresh.
  pose proof (run_window resv D L R m st d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    sy err failed j0 [] bytes sx dx Rx mx libx h fx fcx i0 i1 i2 a1 a2 a3 a4 a5 a6 a7 i3 i4 i5 i6 deep short width mode eof
    (GzipReadFileHandleA.initial_room g (got bytes) bound ltac:(lia)) before old first parent flagged ready prefix tail
    shape report blocks listed represented owned fresh) as complete.
  change (io+got (@nil Z)) with (io+0) in complete;now rewrite Z.add_0_r in complete.
Qed.
End Return.
