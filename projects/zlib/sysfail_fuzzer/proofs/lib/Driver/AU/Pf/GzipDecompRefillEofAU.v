(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzErrorRun GzErrorS DslZlibS ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDcL GzDcL0 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzOpenSAU GzRepsCAU GzLeafStateAU ZliftTblA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompDiagnosticCallAU GzipDecompRefillCallAU
 GzipAvailDiagnosticFactsAU GzipGetcCallerAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Report:=GzipDecompDiagnosticCallAU. Module Call:=GzipDecompRefillCallAU.
Module Steps:=Call.Steps. Module Walk:=Call.Walk. Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation error:=(fun g (hk:ZHooksS.gzhooks ZHooksS.zgS)=>GzErrorS.gz_error_h hk g (-5) (Some GzReadM.msg_unexpected_eof)).
Section Eof.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run tgt f D L R m st d lb lib fk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc top lo B p g cap mid previous acc saved
      (Q:(Z*list Z*gzst)*DS->ModelA.PStateA->footprint->machine_state->Prop) :
  let q:=top-160 in let link:=Report.link 984 in
  GzStackDepthsSA.GZERROR_STACK_SA<=D -> pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk link (wz q) tp fc lo B ->
  pin m tp -> Steps.N.nrl_geoA 160 top lo -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 -> 0<p<2^64 ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g -> gz_avail_in g=0 -> gz_again g=0 ->
  (forall h ghost dx sx Rx final,
      Report.returned false 984 D L R m d lb lib fk gp tp top lo B p g cap mid (wz previous) saved h ghost (h,dx) sx Rx final ->
      impl Rx (lift (fun _=>GzDcL0.dtail tgt (previous,acc,h)) dx) sx Q final) ->
  impl R (lift (fun hk=>ZIface.sbind (GzDcL0.drest hk f cap previous acc (0,g)) (GzDcL0.dtail tgt)) d) st Q
     (Walk.gdc_at_msAU AddrAUS.f_gz_error p cap mid (wz previous) link gp tp t0 t1 t2 (wz p) (wz (-5))
       (wz AddrAUS.d_gzread____str__3) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros q link deep entry pinned place ceiling saved0 width pointer physical owned rh rdw empty again next.
  pose proof (proj1 entry) as (_ & _ & _ & _ & _ & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & _).
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g (-5) (Some GzReadM.msg_unexpected_eof) (gz_blks g)
     (GzipAvailDiagnosticFactsAU.msgok _ _ _ _ physical) (Permutation_refl _)
     ltac:(intros text eq b;injection eq as <-;eapply GzReadRunPf.req_ok_msg;[exact (GzReadM.gz_rhinv_path _ rh)|apply Nat.leb_le;reflexivity])
     (ZHooksS.gs0 d) (SysCellsP.sys_cells_wf _ _ _ _ cells))
    as (h & [tk sched cfg sy er log] & es & oracle & _ & schedule & config & _).
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in schedule,config;subst sched cfg.
  set (ghost:=ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy er log) in *.
  pose proof (Report.eof resv D L R m st d lb lib fk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc top lo B p g cap mid
      (wz previous) saved h ghost deep entry pinned place ceiling saved0 width pointer physical owned rh rdw oracle) as report.
  eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>ZIface.sbind (error g hk) (fun h=>GzDcL0.dtail tgt (previous,acc,h)))).
  { rewrite (GzDcL0.drest_eof _ f cap previous acc 0 g ltac:(lia) empty),again.
    cbn [Z.eqb]. symmetry;exact (GzDcL.err_then_ret_run tgt _ _ _ _ _ _ _ _ oracle). }
  destruct (GzDcL0.dtail_pure tgt (previous,acc,h)) as (result & tail).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (error g)
      (fun h _=>GzDcL0.dtail tgt (previous,acc,h)) d h tk sy er log result tk sy er [] st _ Q _ oracle
      ltac:(intros l;exact (tail _)) report).
  intros dx sx Rx final returned;exact (next h ghost dx sx Rx final returned).
Qed.
End Eof.
