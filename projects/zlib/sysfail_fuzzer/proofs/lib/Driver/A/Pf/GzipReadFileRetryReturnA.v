(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileEofModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadFileRetryStartA
  GzipReadFileStartFrameA GzipReadFileTurnsA GzipReadFileRetryExitA GzipGetcBufferedFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Lemma from_header D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err Q :
  let offset:=Z.of_nat (length prior) in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4416<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  (forall mid ms,AddrAS.img_hi<=p -> p+248<=ATOP -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    Frame.pre resv D T L R mid st (Frame.cleared d) lb lib fk ra sp tp fc lo B -> pin mid tp ->
    handle mid (Frame.cleared d) lib p (gz_set_again 0 g) ->
    F.grd_st_preA p mid R top lo (GzipReadFileEntryA.grd_spill3A j0 p E++saved) ->
    GzReadSA.buf_bytesA io prior mid -> rw_cells psegsAS mid (p+76) [C4 (wz 0)] ->
    post D sp tp L R lb lib fk (X d lib p g n) lo m st (Frame.cleared d) mid lib fc B R ->
    munch (GzipReadFileRetryStartA.writes top E p) m mid -> wmono psegsAS m mid ->
    GzipReadFileTurnsA.exit_at resv T L R st d lb lib fk lo B p (gz_fd g) offset len top (wz len) (wz offset)
      gp tp fr fc mid r bytes sy err ms -> evtF psegsAS R Q ms) ->
  evtF psegsAS R Q
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved deep progress width direct mode copy empty eof pre runtime hand frame prefix tail model cont.
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _) _].
  destruct (GzipGetcBufferedFrameA.block m d lib p g hand) as (obj & member & location & size).
  assert (listed:In (GzCallA.to_ablockS obj) (GzCallA.gz_blocksA lb lib fk)) by
    (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap listed) as (lower & _ & upper).
  change (AddrAS.img_hi<=ab3_addr obj) in lower. change (ab3_addr obj+ab3_size obj<=ATOP) in upper.
  assert (above:AddrAS.img_hi<=p) by lia. assert (bound:p+248<=ATOP) by lia.
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (syscells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ syscells) as wf.
  eapply evtF_cut;[exact (GzipReadFileRetryStartA.run resv D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc deep progress width direct mode copy empty eof pre runtime hand frame prefix tail)|].
  intros ms (b1 & b2 & mid & -> & loop & child & runtime' & prior' & suffix' & parent & cleared & spill & _ & flag & post' & header & wm).
  pose proof (GzipReadFileTurnsA.run_empty_at resv T L R st d lb lib fk lo B p (gz_fd g) offset len top (wz len) (wz offset)
     gp tp fr fc mid (DslZlibS.zt_sys (DState.d_t d)) 0 suffix (wz (AddrAS.f_gz_read+1224)) t0 t1 t2 (wz E) b1 b2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 (proj1 progress) ltac:(unfold len;lia) above bound wf ltac:(lia) child (proj1 runtime') loop suffix') as turns.
  rewrite model in turns. eapply evtF_cut;[exact turns|]. intros ms exit.
  exact (cont mid ms above bound wf parent runtime' cleared spill prior' flag post' header wm exit).
Qed.

Theorem run D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err :
  let offset:=Z.of_nat (length prior) in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4416<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  0<=r -> (r=0 -> gz_avail_in g=0) ->
  evtF psegsAS R (fun ret=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 mid mf,
    ret=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length (prior++bytes)))) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    GzReadSA.buf_bytesA io (prior++bytes) mf /\ (exists all,rw_cells psegsAS mf io [CB (Z.to_nat n) all]) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+Z.of_nat (length bytes)))] /\ GzipReadFileRetryExitA.eof_fields mf p r /\
    C.gzc_sys_cellsA mf sy /\ rw_cells psegsAS mf E [C4 (wz err)] /\ mem_inv psegsAS mf /\ stk psegsAS mf lo top /\
    Frame.pre resv D T L R mid st (Frame.cleared d) lb lib fk ra sp tp fc lo B /\ pin mid tp /\
    handle mid (Frame.cleared d) lib p (gz_set_again 0 g) /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st (Frame.cleared d) mid lib fc B R /\
    munch (GzipReadFileRetryStartA.writes top E p) m mid /\ wmono psegsAS m mid /\
    munch (GzipReadFileRetryExitA.writes top tp offset len p r) mid mf /\ wmono psegsAS mid mf)
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved deep progress width direct mode copy empty eof pre runtime hand frame prefix tail model nonnegative avail.
  eapply (from_header D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    r bytes sy err _ deep progress width direct mode copy empty eof pre runtime hand frame prefix tail model).
  intros mid ms above bound wf parent runtime' cleared spill prior' _ post' header wm exit.
  assert (short:r=0 -> Z.of_nat (length bytes)<len).
  { intros ->. exact (GzipReadFileEofModel.short_length _ _ len [] _ _ _ _ _ ltac:(cbn;unfold len;lia) wf model). }
  eapply evtF_mono.
  - exact (GzipReadFileRetryExitA.finish resv T L R st d lb lib fk lo B p (gz_set_again 0 g) offset len prior bytes sy err r j0 ra sp gp tp fr fc mid
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms eq_refl ltac:(unfold len;lia) ltac:(unfold len;lia) nonnegative short mode copy empty eof avail
      above bound (proj1 (proj1 cleared)) spill prior' exit).
  - intros ret (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> &
      joined & buffer & advanced & flags & syscall & errno & rest & mono & inv & stack).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mid,mf.
    split;[rewrite length_app,Nat2Z.inj_add;reflexivity|]. replace (offset+len) with n in buffer by (unfold len;ring).
    do 15 (split;[assumption|]). exact mono.
Qed.
End Return.
