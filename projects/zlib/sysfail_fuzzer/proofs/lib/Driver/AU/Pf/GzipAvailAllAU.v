(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzReadM GzReadRun StrError DslZlibS GzipAvailModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzCallInstSAU ArmStmtSAU GzReadSAUW2 GzReadSAUW2C TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailIdlePublicAU GzipAvailPublicAU GzipAvailFailedPublicAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module S:=GzReadSAUW2. Module Good:=GzipAvailPublicAU.
Module Bad:=GzipAvailFailedPublicAU. Module Idle:=GzipAvailIdlePublicAU.
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).

Lemma outcome g d : GzReadM.gz_rhinv g -> Good.accepted g d \/ Bad.reporting g d.
Proof.
  intros (_ & _ & _ & _ & _ & room & _).
  unfold Good.accepted,Bad.reporting. set (n:=gz_size g-gz_avail_in g).
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0)
    as [[[r got] sy] er] eqn:read. destruct (Z_le_gt_dec 0 r) as [nonneg|neg];[left;now left|].
  pose proof (GzReadCopyDP.load_run_neg _ _ _ _ _ _ _ _ _ _ read ltac:(change (0<=n);unfold n;lia) ltac:(lia)) as ->.
  destruct (Z.eq_dec er 11),got as [|byte tail];unfold GzipAvailModel.accepted,GzipReadFileErrorModel.report,SysState.EAGAIN;
    intuition congruence.
Qed.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rd:=(S.rdo_contractBKDHA (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Theorem call D p g a1 a2 : 208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  rd D GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
    fst p g (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ 0<gz_size h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ gz_how h<>COPY)
    (fun _=>True) (fun m _ tp=>strong m tp) GzReadP.no_buf snd (fun _ _=>True)
    (fun r m L mf Lf=>S.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p r mf Lf /\
       S.blk_mkeepA g (snd r) L Lf /\
       (forall a,p+160<=a<p+172 -> mf (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> L bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wa a)=m (wa a))).
Proof.
  intros deep. assert (read_depth:208+TrampSysStmt2SAU.READ_DEPTH_A<=D).
  { change (208+32768<=D) in deep. change (208+TrampSysStmt2SAU.READ_DEPTH_A<=D).
    assert (TrampSysStmt2SAU.READ_DEPTH_A<=32768) by (vm_compute;discriminate);lia. }
  assert (idle_depth:80<=D) by (change (208+32768<=D) in deep;lia).
  assert (route:Idle.stopped g \/ ((gz_err g=0 \/ gz_err g= -5) /\ gz_eof g=0)).
  { unfold Idle.stopped,GzReadM.gz_serious;change ZIface.Z_OK with 0;change ZIface.Z_BUF_ERROR with (-5).
    destruct (Z.eqb_spec (gz_err g) 0),(Z.eqb_spec (gz_err g) (-5)),(Z.eq_dec (gz_eof g) 0);simpl;intuition. }
  destruct route as [idle|[errors eof]];[exact (Idle.call resv D p g a1 a2 idle_depth idle)|].
  intros L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 f fc lo B args entry represented owned handle _ pin bounds client.
  destruct (outcome g d (proj1 handle)) as [accepted|report].
  - exact (Good.cases resv D p g a1 a2 read_depth errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B args entry represented owned handle accepted (proj1 pin) bounds client).
  - exact (Bad.call resv D p g a1 a2 deep errors eof L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B args entry represented owned handle report pin bounds client).
Qed.
Definition canonical := @GzReadSAUW2C.gz_avail_stmtSAUW2K rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
  C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
  (fun l=>AMalloc_iface.aresv_ok l resv) (C.gzc_aclientA AI) AciLocaleSAU.LOCP_SAU resv
  GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA.
Definition specification D : Prop :=
  ltac:(let contract:=eval unfold canonical,GzReadSAUW2C.gz_avail_stmtSAUW2K in (canonical D) in
    lazymatch contract with context Ctx [GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU] =>
      let explicit_pin:=context Ctx [strong] in exact explicit_pin end).
Theorem public_contract D : 208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> specification D.
Proof.
  intros depth p g a1 a2 L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B args entry represented owned handle data pin bounds client.
  eapply (call D p g a1 a2 depth L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc lo B args entry represented owned).
  all:first [eassumption|exact (proj2 handle)|exact (proj2 pin)].
Qed.
End Public.
