(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuel GzBoundS StrError ZHooksS
  GzipFetchCopyRun GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCopyFetchLoadedAU GzipCopyFetchExitAU GzipFetchCopyReturnAU GzipFetchCyclePublicAU GzipReadFileLiftAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Public:=GzipFetchCyclePublicAU. Module F:=GzipAvailFrameAU.
Module Copy:=GzipReadSmallCopyModel. Module W:=GzReadSAUW2.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Local Notation sy d:=(DslZlibS.zt_sys (DState.d_t d)). Local Notation err d:=(DslZlibS.zt_errno (DState.d_t d)).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Theorem run {rc:runConstT} resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    R m d st lib g fc fuel t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr bo oo r bytes next e :
  4624<=D -> F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> pin m tp ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_how g=COPY -> 0<gz_size g ->
  GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  gz_out g=Some (bo,oo) -> Copy.ordinary r e bytes ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,e) ->
  Public.implementation resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros depth entry hand pinned enough addr mode empty how positive bound file guard opened ordinary trace.
  set (h:=Copy.fetched g bo oo r bytes).
  pose proof file as (related & wf & signed).
  destruct (GzipFetchCopyRun.ordinary fuel g bo oo (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) (sy d) (err d)
    r bytes next e enough how positive opened guard related wf signed ordinary trace) as (ran & next_file & next_wf & next_errno).
  fold h in ran,next_file. unfold Public.implementation.
  eapply GzipReadFileLiftAU.lift with (value:=(0,h))(sy:=next)(err:=e);[exact ran|].
  eapply evtF_cut;[eapply (GzipCopyFetchLoadedAU.run resv D L R m st d lb lib fk ra sp gp tp fc lo B p g
     t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr r bytes next e);eassumption|].
  intros last (mx & pad & bo' & oo' & obj & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 &
      route & out & represented & _ & child & after & saved & geo & foot & _).
  rewrite opened in out;injection out as <- <-.
  assert (flags:GzipCopyLoadStopAU.reported r e bytes=false /\ GzipCopyLoadStopAU.retry r e=(r<?0)).
  { unfold GzipCopyLoadStopAU.reported,GzipCopyLoadStopAU.retry.
    destruct (Z.ltb_spec r 0) as [negative|pos];[|split;reflexivity].
    destruct ordinary as [bad|[er nonempty]];[lia|]. change (e=11) in er;subst e.
    destruct bytes;[contradiction|split;reflexivity]. }
  rewrite (proj1 flags) in route;rewrite (proj2 flags),GzipCopyHandleAU.as_fetched_with_eof in represented by reflexivity.
  fold h in represented. set (top:=bv_unsigned sp) in *. set (q:=top-192) in *.
  assert (q64:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top;pose proof geo as (_ & _ & ceiling & floor & _);
    unfold HIGHMEM_LO in floor;lia).
  destruct route as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & -> & stack).
  rewrite q64 in stack |- *. replace (ret_pc GzipCopyFetchDispatchAU.link) with (wz (AddrAUS.f_gz_fetch+692)) by (apply bv_eq;vm_compute;reflexivity).
  pose proof child as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _) _].
  eapply evtF_mono;[eapply (GzipCopyFetchExitAU.return_to_fetch 0 top lo R mx ra gp tp u0 u1 u2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    GzipCopyFetchDispatchAU.link (wz p) k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fc pad);
    first [eassumption|auto]|].
  intros end_ ->. unfold top;rewrite Z_to_bv_bv_unsigned.
  assert (read:gz_mode h=GZ_READ) by (unfold h,Copy.fetched;destruct (r<?0),(r=?0);exact mode).
  eapply GzipFetchCopyReturnAU.finish;first [eassumption|reflexivity|exact (conj next_file (conj next_wf next_errno))].
Qed.
