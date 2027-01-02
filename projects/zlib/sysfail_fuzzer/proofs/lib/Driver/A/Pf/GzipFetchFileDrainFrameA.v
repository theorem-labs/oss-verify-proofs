(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadSmallCopyError GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzRdOpsNrLeafPfA GzipFetchFileA
  GzipFetchFileStartA GzipFetchFileCallA GzipReadFileStartFrameA GzipRuntimePinA
  GzipReadBufferLoopEndA GzipReadSmallCopyA GzipReadFileLoopRunA GzipReadFileHandleA
  GzipReadSmallCopyReturnA GzipReadSmallCopyStepA GzipReadSourceA.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzipFetchFileA.
Module F := GzipReadFrameA.
Module Run := GzipReadFileLoopRunA.
Module N := GzRdOpsNrLeafPfA.
Module Call := GzipFetchFileCallA.
Local Notation io := AddrAS.d_sc_io.
Local Notation wz := (Z_to_bv 64).
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation ablk := (AsanCtrl.aptr*Z*Z)%type.
Local Notation back := (wz (AddrAS.f_gz_read+1176)).
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D T n:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (lb lib:list ablk) (fk:list ABase.ablock) (lo B p:Z)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation SP := (bv_unsigned sp).
Local Notation top := (SP + -272).
Local Notation q := (top + -208).
Local Notation E := (GzCallInstSA.gzc_errno_addrA tp).
Local Notation outer p j0 j8 j56 := (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation inner p j len dest total := (GzipFetchFileStartA.slots p j++Call.saved p len dest total).
Local Notation ret m d h bytes := (Run.result D L R m d lb lib fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bytes,d) st R).

Definition ready m d h prior bytes fc :=
  let len:=n-count prior in let k:=GzipReadSmallCopyStepA.amount len bytes in
  4368<=D /\ 0<=count prior<n /\ n<=32768 /\ gz_have h=count bytes /\ gz_mode h=GZ_READ /\ gz_how h=COPY /\
  gz_skip h=0 /\ gz_avail_in h=0 /\ gz_eof h=0 /\ gz_err h<>0 /\
  GzipBufferedRead.bytes h k=firstn (Z.to_nat k) bytes /\ GzipReadFileHandleA.room h len /\
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B /\ pin m tp /\ handle m d lib p h /\
  N.nrl_geoA 208 top lo /\ N.nrl_fpA R 208 top /\ stk psegsAS m lo q /\
  exists j0 j8 j56 j suffix,
    F.grd_st_preA p m R SP lo (outer p j0 j8 j56) /\
    rw_cells psegsAS m q (inner p j len (wz (io+count prior)) (wz (count prior))) /\
    GzReadSA.buf_bytesA io prior m /\ rw_cells psegsAS m (io+count prior) [CB (Z.to_nat len) suffix].

Theorem run m d h prior bytes fc out link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let len:=n-count prior in
  ready m d h prior bytes fc ->
  evtF psegsAS R (ret m d h (GzipReadSmallCopyError.drain len prior bytes h))
    (W.load_state (AddrAS.f_gz_fetch+1108) p out (-1) link (wz q) gp tp t0 t1 t2 E
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros len (depth & progress & width & have & mode & how & skip & avail & eof & error & contents & room & pre &
    pinned & hand & geo & foot & free & j0 & j8 & j56 & j & suffix & spill & slots & prefix & window).
  set (offset:=count prior) in *. set (got:=count bytes) in *. fold len in slots,window,room,contents |- *.
  pose proof spill as (block & (_ & _ & valid & _ & caller_fp) & _ & handle_fp).
  pose proof (proj1 (GzipReadBufferLoopEndA.fields m _ p h (proj1 (proj1 hand)) mode)) as count_cell.
  rewrite have in count_cell.
  assert (range:0<=got<2^31).
  { assert (0<=got) by (unfold got;lia). destruct (Z.eq_dec got 0);[lia|].
    pose proof (proj1 (GzipReadSourceA.output L R _ lb lib fk m d p h 1 (proj1 (proj1 pre)) hand mode ltac:(lia))) as limit;lia. }
  eapply evtF_cut;[eapply W.error_return;exact (proj1 caller_fp)|]. intros ms ->.
  eapply evtF_cut.
  - eapply (Call.resume_with (-1) p out len (wz (io+offset)) (wz offset));first [eassumption].
  - intros ms (-> & restored). eapply evtF_cut.
    + eapply (GzipReadSmallCopyA.returned p len got (-1));first [unfold len;fold offset;lia|now right|intros _;tauto|exact caller_fp].
    + intros ms (a0' & ->).
      eapply (GzipReadSmallCopyReturnA.drain resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        m d h prior bytes);first [eassumption|idtac].
      unfold Run.frame_at. fold offset len got.
      exists suffix,j0,j8,j56,(wz len),(wz len),(wz 0),back,t0,t1,t2,a0',(wz (-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc.
      split;[destruct (got=?0);reflexivity|].
      exact (conj pre (conj pinned (conj hand (conj spill (conj prefix window))))).
Qed.
End Return.
