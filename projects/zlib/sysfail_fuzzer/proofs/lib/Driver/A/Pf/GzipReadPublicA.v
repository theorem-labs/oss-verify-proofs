(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzRepsCA GzStateA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSourceA GzipReadModelA GzipReadStaticA GzipReadCallFrameA GzipReadWrapperA GzipReadWrapperStatusA GzipReadInputsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzErrorS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedPublic.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadTransferA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcRangeA GzipGetcBufferA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation image := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation heap := (H.AHEAP AI).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Section Public.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).

Local Notation io := AddrAS.d_sc_io.
Local Notation entry := (wz AddrAS.f_gzread).
Local Notation link := (wz (AddrAS.f_gzread+260)).
Local Notation frame := GzipReadWrapperA.saved.

Theorem buffered F L R m st d lb lib fk lo B p g n fuel skip_fuel fetch_fuel inflate_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let len:=Z.of_nat n in let top:=bv_unsigned sp in
  4448<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> ArmStmtSA.fpA F R ->
  ArmStmtSA.sbufs_cellsA m -> bv_unsigned a0=p -> handle m d lib p g ->
  gz_mode g=GZ_READ -> gz_again g=0 -> gz_skip g=0 -> 0<len<=gz_have g -> len<=32769 ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel len g) d) st
    (fun result st' R' ms => let '(res,d'):=result in
      res=(len,GzipBufferedRead.bytes g len,GzipBufferedRead.consumed g len) /\ d'=d /\ st'=st /\ R'=R /\
      exists i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 mf,
      ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz len) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom image) /\
      handle mf d' lib p (snd res) /\ GzReadSA.buf_bytesA io (snd (fst res)) mf /\
      munch [(io,io+len);(top-4448,top);(p,p+4);(p+8,p+24)] m mf /\
      wmono image m mf /\ mem_inv image mf /\ stk image mf lo top)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr entry fc None m (seg_rom image)).
Proof.
  cbv zeta. intros deep orig fp buffers file hand reading no_retry skip take width.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) reading)) as rh.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _
     (Z.of_nat n,GzipBufferedRead.bytes g (Z.of_nat n),GzipBufferedRead.consumed g (Z.of_nat n)) d st).
  { apply GzipBufferedPublic.read;[exact rh|exact reading|exact no_retry|exact skip|exact take|lia]. }
  destruct (GzipReadStaticA.arguments resv depth ticks F L R m st d lb lib fk ra sp tp fc lo B p g n
    orig fp buffers hand ltac:(lia)) as (arg & far & area & win & wrng).
  destruct (GzipReadInputsA.prepare resv depth ticks L R m st d lb lib fk ra sp tp fc lo B a0 p g io n
    ltac:(lia) orig file hand reading skip take arg far area win wrng) as
    (_ & _ & (_ & _ & _ & block & inv & stack & geo & fps & apart & base & handle_fp) & _).
  pose proof (GzipReadCallFrameA.entry_fields L R _ lb lib fk m d p g (proj1 (proj1 orig)) hand) as (pos & mode & _).
  rewrite reading in mode. pose proof geo as (room & align & spmax & high & image_lo).
  pose proof fps as (img & stack_fp).
  assert (geometry:GzRdOpsNrLeafPfA.nrl_geoA 80 (bv_unsigned sp) lo) by (unfold GzRdOpsNrLeafPfA.nrl_geoA;intuition lia).
  assert (foot:GzRdOpsNrLeafPfA.nrl_fpA R 80 (bv_unsigned sp)).
  { split;[exact img|eapply rng_sub;[exact stack_fp|lia|lia]]. }
  eapply evtF_cut.
  { eapply GzipReadWrapperA.enter with (p:=p) (lo:=lo);first [eassumption|lia]. }
  intros ms (m1 & -> & saved & stack1 & inv1 & writable1 & entered).
  destruct (GzipReadCallFrameA.push resv depth ticks L R m m1 st d lb lib fk ra sp tp fc lo B p g
    deep orig hand buffers entered writable1 inv1 stack1) as (inner & hand1 & buffers1).
  pose proof (proj1 (proj1 inner)) as heap1.
  destruct (GzipReadSourceA.output L R _ lb lib fk m1 d p g (Z.of_nat n) heap1 hand1 reading take) as
    (have_bound & error_bound & block1 & have & _ & _ & error & _).
  pose proof (GzipReadCallFrameA.entry_fields L R _ lb lib fk m1 d p g heap1 hand1) as (_ & _ & retry).
  rewrite no_retry in retry.
  pose proof (CharNativeRepresentationA.footprint L R _ m1 d lb lib fk p g hand1 heap1) as handle_fp1.
  eapply evtF_cut.
  { eapply GzipReadWrapperStatusA.buffered with (err:=gz_err g) (have:=gz_have g);first [eassumption|lia]. }
  intros ms (v3 & ->). eapply evtF_cut.
  { eapply GzipReadWrapperStatusA.call; try eassumption. rewrite Shadow.signed_lit_small64 by lia;lia. }
  intros ms (u3 & ->).
  assert (sp1:bv_unsigned (wz (bv_unsigned sp-80))=bv_unsigned sp-80)
    by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  assert (file1:bv_unsigned (wz p)=p) by (rewrite <-file;now rewrite Z_to_bv_bv_unsigned).
  destruct (GzipReadStaticA.arguments resv (depth-80) ticks F L R m1 st d lb lib fk link (wz (bv_unsigned sp-80)) tp
    fc lo B p g n inner fp buffers1 hand1 ltac:(lia)) as (arg1 & far1 & area1 & win1 & wrng1).
  eapply evtF_cut.
  { eapply GzipReadModelA.native with (depth:=depth-80) (ticks:=ticks) (resv:=resv) (L:=L) (lo:=lo)
      (st:=st) (d:=d) (lb:=lb) (lib:=lib) (fk:=fk) (B:=B) (p:=p) (g:=g) (n:=n);
      first [eassumption|lia]. }
  intros ms (_ & _ & _ & _ & i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & mf & ->
               & final_handle & data & changed & writable & final_inv & inner_stack).
  rewrite sp1 in changed,inner_stack.
  assert (saved':rw_cells image mf (bv_unsigned sp-80) (frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8)).
  { eapply rw_cells_transport;[exact saved|exact changed|exact writable|].
    change (disjoint_from [(io,io+Z.of_nat n);(bv_unsigned sp-80-4368,bv_unsigned sp-80);(p,p+4);(p+8,p+24)] (bv_unsigned sp-80) 80).
    clear -apart high width. cbn [disjoint_from fst snd]. unfold HIGHMEM_LO in high;intuition lia. }
  replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
  eapply evtF_mono.
  { eapply GzipReadWrapperA.finish;first [exact saved'|exact final_inv|exact inner_stack|exact foot|exact geometry|lia]. }
  intros ms (-> & restored). do 4 (split;[reflexivity|]).
  exists i0,i1,i2,x1,x2,x3,x4,x5,x6,x7,i3,i4,i5,i6,mf. rewrite Z_to_bv_bv_unsigned.
  split;[reflexivity|]. split;[exact final_handle|]. split;[exact data|]. split.
  - eapply munch_trans; eapply munch_weaken;[|exact entered| |exact changed];
      intros x away;clear -away;cbn [outside fst snd] in *;intuition lia.
  - exact (conj (wmono_trans _ _ _ _ writable1 writable) (conj final_inv restored)).
Qed.
End Public.
