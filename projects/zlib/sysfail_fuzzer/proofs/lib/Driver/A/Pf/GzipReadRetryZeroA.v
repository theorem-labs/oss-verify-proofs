(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS StrError GzReadM GzPathS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzDpostMonoA GzCallA GzCallInstSA
  GzWriteSA GzRepsCA GzStackDepthsSA GzOpenSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzRhinvCA GzipWriteCallsA GzipStrerrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipReadCallFrameA GzipReadRetryWalkA
  CharNativeRepresentationA PublicWriteFrameA GzipReadStrerrorFrameA GzipReadRetryErrorA GzipReadEmptyA GzipReadFrameA GzRdOpsNrLeafPfA ErrorStringCallA GzipErrorResultA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
Module W := GzipReadRetryWalkA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation ea := (C.gzc_errno_addrA thread).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzOpenS.GZERROR_TICKS.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Section Error.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Theorem read_and_report L R m st d lb lib fk sp gp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 dest s9 s10 s11 t3 t4 t5 t6 fr fc lo B p g :
  let e:=DslZlibS.zt_errno (DState.d_t d) in let text:=StrError.strerror_m e in
  pre depth ticks L R m st d lb lib fk (pc 236) sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> -2^31<=e<2^31 -> gz_err g=0 -> gz_again g<>0 ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some text) d) st
    (GzipErrorResultA.result (pc 364) sp gp thread (wz (-1)) (wz (p+120)) (wz (p+76)) (wz p) (wz SHB)
       (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) dest (wz 0) s9 s10 s11 fr fc L R m d lb lib fk p g (-1) text lo B)
    (MS (mkR (pc 236) sp gp thread t0 t1 t2 s0 (wz (p+120)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) dest (wz 0) s9 s10 s11 t3 t4 t5 t6)
       fr (pc 236) fc None m (seg_rom psegsAS)).
Proof.
  intros e text entered pinned hand pos mode range er retry. set (top:=bv_unsigned sp) in *.
  pose proof entered as [(heap & _ & _ & _ & ceiling & sys & _ & _ & above & inv & _ & _ & _ & _ &
      (frameR & _ & img & _) & _) (_ & align & _ & _ & limit & _ & _ & _ & _ & _ & _ & cap & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & floor).
  pose proof GzRdOpsNrPfA.atop_geoA as (highmem & image). unfold GzCallA.GZA_PAGE,depth in above,floor.
  fold top in ceiling,align,cap,stack,floor.
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply W.read;[exact img|num]. }
  intros ms ->. eapply evtF_cut.
  { eapply GzipReadEmptyA.native with (lo:=lo);[reflexivity|]. split;[exact inv|]. split;[exact stack|].
    split;[unfold GzRdOpsNrLeafPfA.nrl_geoA;fold top;intuition lia|]. split;[exact img|].
    eapply rng_sub;[exact frameR|fold top;lia|fold top;lia]. }
  intros ms (now & -> & writes & valid & restored & wm).
  replace (ret_pc (pc 260)) with (pc 260) by (apply bv_eq;vm_compute;reflexivity).
  change (munch [(top-272,top)] m now) in writes.
  assert (cnt:rw_cells psegsAS now (StrErrorStmtSA.lsan_cnt thread) [C4 (wz 0)]).
  { eapply rw_cells_transport;[exact (AInstanceFSA.AI_SA_tp16 _ _ _ _ _ heap)|exact writes|exact wm|].
    assert (c:StrErrorStmtSA.lsan_cnt thread+4<=HIGHMEM_LO) by num.
    change (disjoint_from [(top-272,top)] (StrErrorStmtSA.lsan_cnt thread) 4);cbn [disjoint_from];intuition lia. }
  assert (before:pre depth ticks L R m st d lb lib fk (pc 364) sp thread fc lo B).
  { destruct entered as [dp [tp [al [_ rest]]]]. exact (conj dp (conj tp (conj al (conj eq_refl rest)))). }
  destruct (GzipReadStrerrorFrameA.restore resv depth ticks L R m now st d lb lib fk (pc 364) sp fc lo B p g 272
    ltac:(num) ltac:(num) before pinned hand ltac:(intros a [away _];apply writes;exact (conj away I)) wm valid restored cnt)
    as (next & pin' & updated & first). apply evtF_done. eapply ImplAKit.implMDA_mono.
  { eapply GzipReadRetryErrorA.report;first [exact next|exact pin'|exact updated|exact pos|exact mode|exact range|left;exact er|exact retry]. }
  intros [h dx] sx Rx ms (fr' & fc' & floats & u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 &
    u3 & u4 & u5 & u6 & final & lib' & same & last & stable).
  exists fr',fc'. split;[exact floats|].
  exists u0,u1,u2,v0,v1,v2,v3,v4,v5,v6,v7,u3,u4,u5,u6,final,lib'.
  split;[exact same|]. split;[|exact stable].
  eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
  - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact last].
  - intros a [impossible|hit];tauto.
Qed.
End Error.
