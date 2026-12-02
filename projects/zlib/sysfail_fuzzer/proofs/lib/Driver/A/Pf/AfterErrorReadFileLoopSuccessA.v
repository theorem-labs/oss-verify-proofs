(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileReloadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileHandleA GzipReadFileRetryReturnA AfterErrorReadFileReloadPostA AfterErrorReadFileReportedReturnA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadFileReloadModel.
Module F := GzipReadFrameA.
Module Frame := GzipReadFileStartFrameA.
Module C := GzCallInstSA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ticks := GzipReadAfterErrorBudgetA.remaining.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation count bs := (Z.of_nat (length bs)).

Theorem run_budget {rc:runConstT} T resv D L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
    ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes sy err :
  let offset:=Z.of_nat (length prior) in let len:=n-offset in let top:=bv_unsigned sp in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4416<=D -> 0<=offset<n -> n<=32768 -> 2*gz_size g<=len ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++saved) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m (io+offset) [CB (Z.to_nat len) suffix] ->
  GzLoadKitP.load_run (S (Z.to_nat len)) (gz_fd g) len [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  0<=r -> (r=0 -> gz_avail_in g=0) ->
  GzipReadFileHandleA.room g (count bytes) ->
  evtF psegsAS R (AfterErrorReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (prior++bytes) (Model.returned g r bytes) (GzipReadFileFrameA.state d sy err) st R)
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz (io+offset)) r4 (wz len) (wz offset) r9
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset len top saved deep progress width direct mode copy empty eof pre runtime hand frame prefix tail trace nonnegative avail room.
  pose proof pre as [(_ & _ & _ & _ & _ & system & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (cells & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ cells) as wf.
  pose proof (Model.last_size g len _ r bytes sy err ltac:(unfold len;lia) wf nonnegative trace) as size.
  assert (fits:offset+count bytes<=n) by (destruct (r=?0);unfold len in size;lia).
  eapply evtF_mono.
  - exact (GzipReadFileRetryReturnA.run resv D T L R m st d lb lib fk lo B p g n prior suffix j0 j8 j56
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r2 r4 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc r bytes sy err deep progress width direct mode copy empty eof pre runtime hand frame prefix tail
      trace nonnegative avail).
  - intros ms (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mid & final & returned &
      data & whole & pos & flags & sys & errno & valid & stack & parent & pinned & cleared & header & _ & _ & writes & wm).
    destruct (AfterErrorReadFileReloadPostA.finish_window_budget resv T D L R m mid final st d lb lib fk ra sp tp fc lo B p g n prior bytes r sy err
      deep fits width room mode header parent pinned cleared writes wm valid stack sys errno pos flags)
      as (post & listed & owned & kept & fields & mapped).
    exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fc,final,lib.
    do 9 (split;[assumption|]). rewrite length_app,Nat2Z.inj_add. exact fits.
Qed.

Definition run {rc:runConstT}:=@run_budget rc ticks.
