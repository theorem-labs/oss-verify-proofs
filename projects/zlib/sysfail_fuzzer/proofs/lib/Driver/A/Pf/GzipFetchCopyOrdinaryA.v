(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel GzBoundS StrError ZHooksS
  GzipFetchCopyRun GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA GzipFetchFileOrdinaryA GzipFetchCopyInputA
  GzipFetchCopyReturnA GzipFetchCyclePublicA GzipReadFileFrameA GzipReadFileLiftA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Public:=GzipFetchCyclePublicA. Module F:=GzipAvailFrameA. Module FC:=GzipFetchFileFramesA.
Module Copy:=GzipReadSmallCopyModel. Module W:=GzReadSAW2.
Local Notation image:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation sy d:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation err d:=(DslZlibS.zt_errno (DState.d_t d)).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Theorem run {rc:runConstT} resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R m d st lib g fc fuel t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr bo oo r bytes next e :
  4352<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> pin m tp ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  gz_out g=Some (bo,oo) -> Copy.ordinary r e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,e) ->
  Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros depth entry hand pinned enough addr mode empty how positive bound [file [wf signed]] guard opened ordinary trace.
  set (h:=Copy.fetched g bo oo r bytes).
  destruct (GzipFetchCopyRun.ordinary fuel g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (sy d) (err d)
    r bytes next e enough how positive opened guard file wf signed ordinary trace) as (ran & next_file & next_wf & next_errno).
  fold h in ran,next_file. unfold Public.implementation.
  eapply GzipReadFileLiftA.lift with (value:=(0,h))(sy:=next)(err:=e);[exact ran|].
  assert (ptr:wz p=a0) by (rewrite <-addr;apply Z_to_bv_bv_unsigned).
  pose proof (GzipFetchCopyInputA.frame resv D ticks L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) entry hand mode) as caller.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (GzReadM.gz_rhinv_want g rh) as [_ size].
  pose proof (Copy.fill_length g (sy d) r bytes next e positive wf trace) as count.
  assert (room:GzipReadFileHandleA.room g (Z.of_nat (length bytes))).
  { unfold GzipReadFileHandleA.room,GZ_OFF_MAX. change (GzBoundS.gz_sum g<=2^62+2^21) in bound.
    destruct (0<?r);lia. }
  pose proof (GzipFetchFileOrdinaryA.run (gz_eof g) FC.public ra resv D ticks L R m st d lb lib fk lo B p g 0 [] ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next e
    depth ltac:(lia) ltac:(lia) mode how empty eq_refl guard ordinary room trace entry pinned hand caller eq_refl) as returned.
  cbn [FC.size] in returned. rewrite Z.add_0_r,Z_to_bv_bv_unsigned in returned.
  eapply evtF_mono;[rewrite <-ptr;exact returned|].
  intros last (b & data & obj & mx & orig & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & -> & repr & _ & filled).
  pose proof filled as (out & _ & _ & _ & _ & _ & after & _). rewrite opened in out;injection out as <- <-. fold h in repr.
  assert (read:gz_mode h=GZ_READ) by (unfold h,Copy.fetched;destruct (r<?0),(r=?0);exact mode).
  eapply GzipFetchCopyReturnA.finish;first [eassumption|reflexivity|exact (conj next_file (conj next_wf next_errno))].
Qed.
