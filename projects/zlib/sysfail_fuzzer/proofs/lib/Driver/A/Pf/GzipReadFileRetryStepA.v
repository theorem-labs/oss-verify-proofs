(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileEofModel GzipReadFileRetryModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadFileRetryStartA
  GzipReadFileStartFrameA GzipReadFileFrameA GzipReadFileHandleA GzipReadFilePartialEntryA GzipReadFileRetryReturnA
  GzipReadFileFailureEntryA GzipReadFileFailureA GzipRuntimePinA.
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
Section Step.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation X d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Theorem run D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy :
  let offset:=Z.of_nat (length prior) in let len:=n-offset in let top:=bv_unsigned sp in let E:=C.gzc_errno_addrA tp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let total:=Z.of_nat (length (prior++bytes)) in let dx:=GzipReadFileFrameA.state d sy SysState.EAGAIN in
  let h:=GzipReadFileRetryModel.resumed g bytes in
  4416<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,SysState.EAGAIN) ->
  r<0 -> bytes<>[] -> GzipReadFileHandleA.room g len ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 b1 b2 b4 b5 b6 b7 i3 i4 i5 i6 r9' final suffix',
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) (wz (io+total)) (wz len) (wz (n-total)) (wz total) r9'
       (wz (AddrAS.f_gz_read+1308)) gp tp i0 i1 i2 (wz 0) b1 b2 (wz (ShadowA.shadow_of E))
       b4 b5 b6 b7 i3 i4 i5 i6 fr fc final top /\
    Frame.pre resv D T L R final st dx lb lib fk ra sp tp fc lo B /\ pin final tp /\ handle final dx lib p h /\
    F.grd_st_preA p final R top lo (GzipReadFileEntryA.grd_spill3A j0 p E++saved) /\
    (exists j8' j56',F.grd_st_preA p final R top lo (F.grd_spill2A j0 j8' j56' p++saved)) /\
    GzReadSA.buf_bytesA io (prior++bytes) final /\ rw_cells psegsAS final (io+total) [CB (Z.to_nat (n-total)) suffix'] /\
    post D sp tp L R lb lib fk (X d lib p g n) lo m st dx final lib fc B R /\ wmono psegsAS m final /\
    offset<total<n /\ GzipReadFileHandleA.room h (n-total))
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top E saved total dx h deep progress width direct mode copy empty eof pre runtime hand frame prefix tail model failed nonempty room.
  set (got:=Z.of_nat (length bytes)).
  assert (new:0<got) by (unfold got;destruct bytes;[contradiction|cbn;lia]).
  eapply (GzipReadFileRetryReturnA.from_header resv D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      r bytes sy SysState.EAGAIN _ deep progress width direct mode copy empty eof pre runtime hand frame prefix tail model).
  intros mid ms above bound wf parent pinned cleared spill prior' flag0 post' header wm exit.
  pose proof (GzipReadFileEofModel.short_result (S (Z.to_nat len)) (gz_fd g) len [] _ 0 r bytes sy SysState.EAGAIN
     ltac:(cbn;unfold len;lia) wf ltac:(lia) model) as short. fold got in short.
  eapply evtF_cut;[exact (GzipReadFileFailureEntryA.from_exit_at resv T L R st d lb lib fk lo B p (gz_fd g) prior len r bytes sy SysState.EAGAIN j0 ra sp
     gp tp fr fc mid s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ltac:(unfold len;lia) ltac:(fold offset;unfold len;lia)
     above bound failed spill prior' flag0 exit)|].
  intros next (i0 & i1 & i2 & v1 & v4 & v5 & v6 & v7 & i3 & i4 & i5 & i6 & mf & -> & ready & flag & data & (rest & window) &
      sys' & errno' & stores & wm' & _).
  assert (quiet:GzipReadFileFailureA.reports SysState.EAGAIN got=false).
  { unfold GzipReadFileFailureA.reports. change (SysState.EAGAIN=?11) with true. rewrite (proj2 (Z.eqb_neq got 0) ltac:(lia));reflexivity. }
  fold got offset E top in ready,flag,data,window,sys',errno',stores |- *. rewrite quiet.
  assert (changed:munch (GzipReadFileFailureEntryA.writes top tp n p) m mf).
  { intros a out;transitivity (mid a);[apply stores|apply header];unfold GzipReadFileFailureEntryA.writes_at,
     GzipReadFileFailureEntryA.writes,GzipReadFileRetryStartA.writes,TrampSysStmt.errno_ivl in *;
     cbn [outside] in out |- *;unfold len in *;clear -out progress;intuition lia. }
  eapply evtF_mono;[exact (GzipReadFilePartialEntryA.continue_at resv D T L R m mf st d lb lib fk lo B p g n prior bytes rest sy j0
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i0 i1 i2 v1 v4 v5 v6 v7 i3 i4 i5 i6 fr fc deep (conj new short)
    width above mode room pre runtime hand ready flag data window sys' errno' changed (wmono_trans _ _ _ _ wm wm'))|].
  intros ret (r9' & b1 & b2 & final & -> & resumed).
  exists i0,i1,i2,b1,b2,v4,v5,v6,v7,i3,i4,i5,i6,r9',final,rest.
  unfold total. rewrite length_app,Nat2Z.inj_add. exact (conj eq_refl resumed).
Qed.
End Step.
