(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushGuardA InflateCopyBodyA StageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Open Scope Z_scope.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Stack := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Stage.
Context {rc : runConstT}.
Lemma run_stage resv F FB R d0 d s m c sv hw stream input s8 s10 s11
                t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Stack.ctx23 resv F FB sv ->
  Stack.st23c LR HP AI F FB R d s m c sv hw ->
  Stack.room23 d0 21 d ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] ->
  0 < input < 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZArmsD.stageD (St:=PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
      DslZlib.SC_IN DslZlib.K_ZBUF d) s
    (fun r s' R' ms' => exists la lbl err,
      Site.stageA_post LR HP AI (arm_ctxA F FB) d c m (ac_s1 F) input 8192 la lbl err
        (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
        (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz stream) (wz Guard.input_base)
        s8 (wz Guard.output_base) s10 s11 fr fc s R r s' R' ms')
    (MS (arm_regsSAU F FB (wz 2) (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A)
         t0 t1 t2 (wz (V_A F)) (wz input) (wz 8192) (wz 2) a4 a5 a6 a7
         (wz stream) (wz Guard.input_base) s8 (wz Guard.output_base) s10 s11 t3 t4 t5 t6)
        fr (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ctx & top & fake & count & reserve) (fp & inv & frame & fk) (room & gzroom & advance & valid) cin bounds.
  apply MemInvAc_iff in inv. destruct inv as (la & lbl & err & opened).
  pose proof ctx as (sp32 & _).
  assert (prog : 0 < zlength (d_prog d)).
  { rewrite (ArmKitPA.mf_progA _ _ _ advance). exact (proj2 room). }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - change (V_A F) with (V_A (arm_ctxA F FB)).
    eapply (DriverAstrCallsAU.stage (arm_ctxA F FB) R d s m c la lbl err (ac_s1 F) input 0%nat DslZlib.K_ZBUF);
      first [apply actx_site_pushA; assumption | exact fp | exact opened | exact valid | exact prog | exact cin
            | right; reflexivity | lia
            | unfold ARM_STACK_A, Site.STAGE_DEPTH_A, SAU_DS_FRAME in *;cbn [arm_ctxA push_fkA ac_sp];lia
            | unfold SAU_DS_FRAME in top;clear - sp32 top;Z.div_mod_to_equations;lia].
  - intros r s' R' ms' post. exists la,lbl,err. exact post.
Qed.
End Stage.
