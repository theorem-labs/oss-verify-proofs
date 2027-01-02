(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrChangedHandlesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation librep := LR.
#[local] Abbreviation hp := HP.
Theorem reframe {rc:runConstT} {oldrep:mem -> DS -> list Z -> list (aptrA*Z*Z) -> list (aptrA*Z*Z) -> Prop} : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
      MemInvAo oldrep hp AI F RNG d s m c LA LBL errv -> actx_siteA F ->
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
