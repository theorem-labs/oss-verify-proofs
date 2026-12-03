(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrChangedHandlesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA StackA ShadowWrA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpKitSAU.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ChangedHandlesAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
#[local] Abbreviation librep := DriverAstrRepAU.rep.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Theorem reframe {rc:runConstT} : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
      MemInvAo librep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
      librep m d' (pws c') LA LBL ->
      munch W m m' -> wmono psegsAUS m m' -> warmA F W S -> scr_ivsA LA S ->
      mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
      stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
      VAT psegsAUS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
      mv_arena c' = mv_arena c ->
      d_arena d' = d_arena d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d')) -> sbufs_cellsA m' ->
      (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
      MemInvAc librep hp AI F RNG d' s' m' c'.

Proof.
  intros F R d d' s s' m m' W S c c' LA LBL er mo site lr mu wm wa si mi st stdout state sh scratch vat rel wf
    arena ea et eb ep ec es en sys buf gz.
  pose proof mo as (_ & _ & _ & chain & _ & heap & _).
  assert (kept:librep m' d' (pws c') LA LBL).
  { refine (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.librep_frame_armA rc librep AI ltac:(DriverAstrCallsAU.operation_frame) false F 0 R W S s LA LBL m m' wa heap si site mu wm ltac:(discriminate) d' (pws c') lr _).
    unfold arena_blocks_ofA;rewrite ea;eapply arena_chain_blocks_ofA;exact chain. }
  eapply (DriverAstrChangedHandlesAU.close false F 0 R d d' s s' m m' W S c c' LA LBL er);
    first [eassumption|exact wa|discriminate].
Qed.
