(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileRetryModel GzBoundS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzRepsCA GzWriteSA GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileFlagA GzipReadFileHandleA GzipReadFilePostA GzipReadFileContinueA GzipReadFileRetryProgressA GzipReadFileEntryA GzipReadFileFailureA GzWriteIdlePfA
  GzipReadFrameA GzipReadFileFailureEntryA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation state := GzipReadFileFrameA.state.
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).
Section Context.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).


Lemma continue_at D T L R m failed st d lb lib fk lo B p g n prior bytes suffix sy j0
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 k0 k1 k2 y1 y4 y5 y6 y7 k3 k4 k5 k6 fr fc :
  let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let off:=Z.of_nat (length prior) in let got:=Z.of_nat (length bytes) in let len:=n-off in let total:=off+got in
  let dx:=state d sy SysState.EAGAIN in let advanced:=GzipReadFileRetryModel.resumed g bytes in
  let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let saved:=GzipReadFileEntryA.grd_spill3A j0 p E++regs in
  4416<=D -> 0<got<len -> n<=32768 -> AddrAS.img_hi<=p -> gz_mode g=GZ_READ -> GzipReadFileHandleA.room g len ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  GzipReadFrameA.grd_st_preA p failed R top lo saved -> rw_cells psegsAS failed (p+76) [C4 (wz 1)] ->
  GzReadSA.buf_bytesA io (prior++bytes) failed -> rw_cells psegsAS failed (io+off+got) [CB (Z.to_nat (len-got)) suffix] ->
  C.gzc_sys_cellsA failed sy -> rw_cells psegsAS failed E [C4 (wz SysState.EAGAIN)] ->
  munch (GzipReadFileFailureEntryA.writes top tp n p) m failed -> wmono psegsAS m failed ->
  evtF psegsAS R (fun ms=>exists r9 b1 b2 final,
    ms=GzipReadFrameA.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) (wz (io+total)) (wz len) (wz (n-total)) (wz total) r9
      (wz (AddrAS.f_gz_read+1308)) gp tp k0 k1 k2 (wz 0) b1 b2 (wz (ShadowA.shadow_of E)) y4 y5 y6 y7 k3 k4 k5 k6 fr fc final top /\
    pre resv D T L R final st dx lb lib fk ra sp tp fc lo B /\ pin final tp /\ handle final dx lib p advanced /\
    GzipReadFrameA.grd_st_preA p final R top lo saved /\
    (exists j8 j56,GzipReadFrameA.grd_st_preA p final R top lo (GzipReadFrameA.grd_spill2A j0 j8 j56 p++regs)) /\
    GzReadSA.buf_bytesA io (prior++bytes) final /\ rw_cells psegsAS final (io+total) [CB (Z.to_nat (n-total)) suffix] /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st dx final lib fc B R /\ wmono psegsAS m final /\
    off<total<n /\ GzipReadFileHandleA.room advanced (n-total))
    (GzipReadFrameA.grd_ms2A (AddrAS.f_gz_read+1000) p (wz len) (wz (io+off)) (wz len) (wz len) (wz off) (wz got)
      (wz (AddrAS.f_gz_read+1308)) gp tp k0 k1 k2 (wz 0) y1 (wz E) (wz (ShadowA.shadow_of E)) y4 y5 y6 y7 k3 k4 k5 k6 fr fc failed top).
Proof.
  intros top E off got len total dx advanced regs saved deep short width above mode space before runtime hand ready flag prefix tail sys errno writes mono.
  pose proof before as [(heap & _ & _ & _ & _ & system & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & room). fold top in room. change (ATOP+4096<=lo) in floor.
  pose proof ready as (_ & (saved_cells & short_stack & valid & _ & _) & _).
  assert (full_stack:stk psegsAS failed lo top).
  { pose proof (stk_release psegsAS failed lo (top + -272) _ short_stack saved_cells ltac:(lia)) as release.
    change (stk psegsAS failed lo (top + -272 + 272)) in release. replace (top + -272 + 272) with top in release by ring. exact release. }
  pose proof (GzipReadFilePostA.restore resv D T L R m failed st d lb lib fk ra sp tp fc lo B n p g 4416 [(p+76,p+80)]
    sy SysState.EAGAIN ltac:(lia) ltac:(unfold len,off in *;lia) before (proj1 runtime) hand ltac:(repeat constructor;cbn;lia)
    writes mono valid full_stack sys errno) as first_post.
  pose proof first_post as [(_ & _ & _ & _ & heap' & _) _].
  pose proof (GzipReadFileFlagA.set_flag L R st d lb lib fk m failed p g top tp n sy SysState.EAGAIN 1 heap hand mode
      (or_intror eq_refl) thread ltac:(lia) width writes mono flag) as flagged.
  assert (local_room:GzipReadFileHandleA.room g got) by (unfold GzipReadFileHandleA.room in *;lia).
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
     _ & _ & _ & _ & _ & _ & ranges & _).
  pose proof (proj1 (GzipReadFileHandleA.offsets_room g got ranges local_room ltac:(lia))) as exact_pos.
  assert (next_room:GzipReadFileHandleA.room advanced (n-total)).
  { unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in space |- *.
    change (SysState.s64 (gz_pos g+got)+gz_skip g+gz_have g+(n-total)<=GZ_OFF_MAX).
    rewrite exact_pos;unfold len,total in *;lia. }
  eapply evtF_mono;[eapply (GzipReadFileRetryProgressA.run_at L R st dx lb lib fk p g len prior bytes suffix failed top lo j0 E
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);first [eassumption|unfold len,off;lia]|].
  intros next (r9 & b1 & b2 & final & -> & resumed & frame3 & frame2 & data & window & pos & last & wm).
  destruct (GzipReadFileContinueA.reenter_budget resv D T L R m failed final st d lb lib fk ra sp tp fc lo B p g n sy SysState.EAGAIN saved
    deep ltac:(unfold len,off in *;lia) above eq_refl before runtime hand writes mono sys errno last wm frame3)
    as (after & parent & runtime').
  replace (io+off+got) with (io+total) in * by (unfold total;ring).
  replace (len-got) with (n-total) in * by (unfold len,total;ring).
  exists r9,b1,b2,final. split;[reflexivity|]. do 8 (split;[assumption|]).
  split;[exact (wmono_trans _ _ _ _ mono wm)|]. split;[unfold total,len in *;lia|exact next_room].
Qed.

Theorem run D L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy :
  let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in let got:=Z.of_nat (length bytes) in
  let dx:=state d sy SysState.EAGAIN in let advanced:=GzipReadFileRetryModel.resumed g bytes in
  let saved:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4416<=D -> 0<n<=32768 -> 2*gz_size g<=n -> gz_mode g=GZ_READ -> gz_how g=COPY ->
  gz_skip g=0 -> gz_have g=0 -> gz_again g=0 -> gz_eof g=0 -> GzBoundS.gz_bndU g -> bv_unsigned a0=p ->
  pre resv D tc L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,SysState.EAGAIN) ->
  r<0 -> bytes<>[] ->
  evtF psegsAS R (fun ms=>exists k0 k1 k2 b1 b2 b4 b5 b6 b7 k3 k4 k5 k6 j0 j8 j56 r9 mx suffix,
    ms=GzipReadFrameA.grd_ms2A (AddrAS.f_gz_read+848) p (wz n) (wz (io+got)) (wz n) (wz (n-got)) (wz got) r9
      (wz (AddrAS.f_gz_read+1308)) gp tp k0 k1 k2 (wz 0) b1 b2 (wz (ShadowA.shadow_of E)) b4 b5 b6 b7 k3 k4 k5 k6 fr fc mx top /\
    pre resv D tc L R mx st dx lb lib fk ra sp tp fc lo B /\ pin mx tp /\ handle mx dx lib p advanced /\
    GzipReadFrameA.grd_st_preA p mx R top lo (GzipReadFrameA.grd_spill2A j0 j8 j56 p++saved) /\
    GzReadSA.buf_bytesA io bytes mx /\ rw_cells psegsAS mx (io+got) [CB (Z.to_nat (n-got)) suffix] /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st dx mx lib fc B R /\ 0<got<n)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros top E got dx advanced saved depth width large mode how skip have again eof bounded file before runtime hand dst wf trace negative nonempty.
  pose proof before as [(heap & _ & _ & _ & _ & system & _ & _ & floor & _) (thread_eq & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & room); fold top in room. change (ATOP+4096<=lo) in floor.
  assert (positive:0<got) by (unfold got;destruct bytes;[contradiction|cbn;lia]).
  eapply evtF_cut.
  { eapply (GzipReadFileFailureEntryA.read resv D tc L R m st d lb lib fk lo B p g n
      ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r bytes sy SysState.EAGAIN);
      first [eassumption|exact (proj1 (proj1 hand))|apply GzWriteIdlePfA.gzwi_in_heap_app;exact (proj2 hand)]. }
  intros ms (i0 & i1 & i2 & y1 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & j0 & -> & ready & pin1 & flag
      & prefix & (suffix & tail) & sys' & errno' & writes & mono & erange & above & short).
  fold got top E saved in ready,tail,short,prefix,writes,errno' |- *. assert (decision:GzipReadFileFailureA.reports SysState.EAGAIN got=false).
  { unfold GzipReadFileFailureA.reports. change (SysState.EAGAIN=?11) with true.
    rewrite (proj2 (Z.eqb_neq got 0) ltac:(lia));reflexivity. }
  rewrite decision.
  pose proof (continue_at D tc L R m mf st d lb lib fk lo B p g n [] bytes suffix sy j0
     ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i0 i1 i2 y1 y4 y5 y6 y7 i3 i4 i5 i6 fr fc) as advance.
  cbn [length Z.of_nat app] in advance. rewrite !Z.sub_0_r,!Z.add_0_l in advance.
  eapply evtF_mono;[apply advance;first [eassumption|exact (conj positive short)|exact (proj2 width)
     |apply GzipReadFileHandleA.initial_room;[exact bounded|lia]]|].
  intros next (r9 & b1 & b2 & mx & -> & parent & runtime' & resumed & frame3 & (j8 & j56 & frame2) & data & window & joined & wm & _).
  exists i0,i1,i2,b1,b2,y4,y5,y6,y7,i3,i4,i5,i6,j0,j8,j56,r9,mx,suffix.
  exact (conj eq_refl (conj parent (conj runtime' (conj resumed (conj frame2
    (conj data (conj window (conj joined (conj positive short))))))))).
Qed.
End Context.
