(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) GzipFetchLayoutA.required.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipSkipLayoutLoopA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSkipNx GzRdSFuel GzStateBlkA GzBoundS LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostSeqA GzReadSA GzReadSAW2 GzWriteSA
  GzRepsCA GzStackDepthsSA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipGetsNativeFetchA GzSkipGuaPcA
  GzipSkipGlobalsA GzipSkipCallStateA GzipRuntimePinA GzipSkipCallerA GzSkipWalkA GzSkipLayoutTopA GzipSkipLayoutLoopA.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzSkipWalkA.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation thread := (wz RATP_A).
Local Notation pin := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation db := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Local Notation model g d := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
  (gzgets_siteP_prefix.skl fuel (GzRdSFuel.GZ_RD_SFUEL g) g) d).

Local Notation effect depth := (@W.skip_postA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA GzipSkipGlobalsA.globals
  GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA depth db AciLocaleSA.LOCP_SA).

Definition pc_result p top gp x1 x2 code h (last:machine_state) :=
  if code=?0 then gz_skip h=0 /\ exists rs link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    (rs=W.gua_loopA p x1 x2 \/ rs=W.gua_tailA p x1 x2) /\
    last=W.sk_msA 192 rs (W.ss_done W.gua_siteA) link gp thread t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      fr (ms_fcsr last) (ms_mem last) top
  else code=(-1) /\ gz_have h=0 /\ W.gua_failA p x1 x2 gp thread (ms_mem last) top last.

Definition returned depth top gp x1 x2 L R lb lib fk lo B p slots m d g (v:(Z*gzst)*_) sx Rx last :=
  let '((code,h),dx):=v in exists libx,
    effect depth 192 top thread L R lb lib fk lo B p slots m d g sx dx (ms_mem last) libx (ms_fcsr last) Rx h /\
    pc_result p top gp x1 x2 code h last.

Theorem run_from D child p top lo B g d st L R lb lib fk m x1 x2 parent_link link gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc slots :
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required L fk -> 0<child<=D-192 -> child mod 8=0 -> db<=child ->
  gz_mode g=GZ_READ -> 0<gz_skip g -> GzipGetcInvokeA.conditions g -> GzReadSAW2.rd_f2sA g d -> GzBoundS.gz_bndU g ->
  d_alloc_n d+15<2^31 -> bv_unsigned (wz top)=top -> bv_unsigned link mod 2=0 ->
  pre D 0 L R m st d lb lib fk parent_link (wz top) thread fc lo B -> pin m thread -> handle m d lib p g ->
  W.ss_fr W.gua_siteA p slots -> W.sk_st_preA 192 p m R top lo slots ->
  ImplA.implMDA R (model g d) st (returned child top gp x1 x2 L R lb lib fk lo B p slots m d g)
    (W.sk_msA 192 (W.gua_loopA p x1 x2) (W.ss_head W.gua_siteA) link gp thread t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m top).
Proof.
  intros refill layout fits align depth mode pending conditions files bound budget topw even pre0 pinned hand shape
    (block & mid & apart & footprint). pose proof mid as (slots0 & stack & valid & geo & foot).
  destruct (GzipSkipCallerA.inputs m d lib p g lb hand mode conditions files) as (turns & invariant & owned).
  pose proof (GzipSkipCallerA.prepare resv 192 link D child L R m st d lb lib fk parent_link (wz top) thread fc lo B
    ltac:(lia) eq_refl even fits depth pre0 pinned budget valid) as prepared. rewrite topw in prepared. specialize (prepared stack).
  eapply (GzipSkipLayoutLoopA.run resv child W.gua_siteA (proj1 fits) align refill (GzRdSFuel.GZ_RD_SFUEL g) fuel p top lo B g d st
    L R lb lib fk m layout x1 x2 link gp thread t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 link fr fc slots
    (returned child top gp x1 x2 L R lb lib fk lo B p slots m d g) GzSkipGuaPcA.gua_piecesA
    (proj1 GzSkipLayoutTopA.gua_evenA) (proj2 GzSkipLayoutTopA.gua_evenA) (Nat.le_refl _) turns pending shape
    (GzSkipLayoutTopA.gua_frszA p slots shape) prepared (proj1 (proj1 hand)) owned (conj invariant (conj bound files))
    (conj block (conj mid (conj apart footprint))) (proj1 pinned) GzSkipLayoutTopA.gua_litA).
  - intros rs sx dx mm libx fcx Rx h ra u0 u1 u2 y0 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx regs post skipped.
    apply evtF_done. exists libx;split;[exact post|]. split;[exact skipped|].
    exists rs,ra,u0,u1,u2,y0,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx;exact (conj regs eq_refl).
  - intros sx dx mm libx fcx Rx h last post empty [failure formed].
    destruct failure as (ra & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & frx & fcy & ->).
    cbn [W.sk_msA ms_fcsr MS] in formed;subst fcy. apply evtF_done. exists libx;split;[exact post|].
    split;[reflexivity|]. split;[exact empty|]. do 18 eexists;reflexivity.
Qed.
Theorem run D child p top lo B g d st L R lb lib fk m x1 x2 link gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc slots :
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required L fk -> 0<child<=D-192 -> child mod 8=0 -> db<=child ->
  gz_mode g=GZ_READ -> 0<gz_skip g -> GzipGetcInvokeA.conditions g -> GzReadSAW2.rd_f2sA g d -> GzBoundS.gz_bndU g ->
  d_alloc_n d+15<2^31 -> bv_unsigned (wz top)=top -> bv_unsigned link mod 2=0 ->
  pre D 0 L R m st d lb lib fk link (wz top) thread fc lo B -> pin m thread -> handle m d lib p g ->
  W.ss_fr W.gua_siteA p slots -> W.sk_st_preA 192 p m R top lo slots ->
  ImplA.implMDA R (model g d) st (returned child top gp x1 x2 L R lb lib fk lo B p slots m d g)
    (W.sk_msA 192 (W.gua_loopA p x1 x2) (W.ss_head W.gua_siteA) link gp thread t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m top).
Proof. exact (run_from D child p top lo B g d st L R lb lib fk m x1 x2 link link gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc slots). Qed.
End Call.
