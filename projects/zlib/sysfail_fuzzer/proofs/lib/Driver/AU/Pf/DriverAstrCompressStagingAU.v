(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells Tac Image Walk AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS stage_siteSA_stmt LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA A_minvA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CompressCallerAU StageCallAU CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Caller := CompressCallerAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module STG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segments := psegsAUS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Section Staging.
Context {rc : runConstT}.
Variable R : footprint.
Variable FR : bvmap 5 word.
Variable fc : bv 32.
Variables sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s4 s6 s7 s10 s11 t3 t4 t5 t6 : word.
Variables fb sb : Z.
#[local] Abbreviation vm_register := s11.
#[local] Abbreviation entry_state := (Caller.entry_state FR fc sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7
  s4 s10 s11 t3 t4 t5 t6 fb sb).



Definition stage_result F d s c sv m src r s' R' ms' :=
  exists m1 bs LA LBL errv,
    munch [(sb + 40, sb + 41)] m m1 /\ wmono segments m m1 /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m1 /\
    0<src<2^64 /\ rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz src)] /\
    LK.arm_slotA LR HP AI F fb R d s m1 c sv 320 40 [CB 8 bs] [Z_to_bv 8 0] /\
    STG.stageA_post LR HP AI (arm_ctxA F fb) d c m1 (ac_s1 F) src (Z.of_N DslZlib.SC_IN) LA LBL errv
      (wz Caller.after_stage) gp tp s0 s1 (wz fb) (wz sb) s4 (wz (fb + 320)) s6 s7
      (wz (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 s11 FR fc s R r s' R' ms'.

Lemma run_staging F d s c sv lo mid m ra a0 a1 a2 a3 s5 input_register s9 :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
  Block.ablk fb (fb + 1024) -> length sv = 13%nat ->
  fpA F R -> MemInvAc LR HP AI (arm_ctxA F fb) R d s m c -> dframeA F fb lo mid sv m -> dfkA fb m ->
  dinv d -> 0 < zlength (d_prog d) ->
  sp = wz (ac_s1 F) -> sb = shadow_of fb -> vm_register = wz (V_A F) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (ZArmsD.stageD (St:=PStateA) (ptr:=AsanCtrl.aptr) DslZlib.SC_IN DslZlib.K_RAW d) s
    (fun r s' R' ms' => exists src dst,
      rw_cells segments m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz src)] /\ rw_cells segments m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [C8 (wz dst)] /\
      stage_result F d s c sv m src r s' R' ms')
    (entry_state m (SAU_ARM_ENTRY 1) ra a0 a1 a2 a3 s5 s6 s7 input_register s9).
Proof.
  intros ctx top fake len fp inv frame fk valid prog stack sh vm.
  assert (span : LK.slot_okA 320 8 40 1) by (vm_compute; intuition congruence).
  destruct (LK.arm_slot_openA LR HP AI F fb R d s m c sv 320 8 40 1 span fp inv
    (ex_intro _ lo (ex_intro _ mid frame)) fk) as (bs & size & slot).
  change (LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 [CB 8 bs] [Z_to_bv 8 (-8)]) in slot.
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (_ & _ & MI & _ & _ & shadow_cell).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 320 8 40 1 span fp inv) as (_ & shadow_rng).
  pose proof (LK.arm_slot_numA fb fake) as (fblo & fbhi & sblo & sbhi).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  pose proof inv as (la & lbl & er & opened).
  pose proof opened as (_ & _ & _ & _ & scr & heap & _).
  destruct scr as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & i & o & dict & win & j1 & j2 & j3 & live & cin & cout & _).
  assert (in_range : forall p a n, In (p,a,n) la -> 0 < a+16 < 2^64).
  { intros p a n member.
    assert (has : In (p,a,n) (ac_lb (arm_ctxA F fb) ++ la ++ lbl))
      by (apply in_or_app; right; apply in_or_app; left; exact member).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI (ac_L (arm_ctxA F fb)) R (psa_m s) (arm_ctxA F fb) la lbl m _ heap has) as (block & positive & _).
    cbn [ab3_addr ab3_size fst snd] in block, positive.
    pose proof (Block.ablk_lin _ _ block) as (_ & low & _ & high). lia. }
  assert (inputs : 0<i+16<2^64 /\ 0<o+16<2^64).
  { split; [eapply (in_range p1 _ 8208)|eapply (in_range p2 _ 16400)];
      rewrite live; apply in_or_app; right; cbn; tauto. }
  pose proof fp as FD. destruct FD as (_ & _ & image & _).
  pose proof ctx as (sp32 & floor & depth & cap & limit & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply Caller.stage_from_dispatch with (src:=i+16) (dst:=o+16) (old:=Z_to_bv 8 (-8));
    first [exact MI|exact cin|exact cout|exact image|rewrite sh; eassumption|lia|idtac].
  intros m1 mu wm mi1 cell1. apply evtF_done.
  destruct (LK.arm_slot_shA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
      F fb R d s m m1 c sv 320 40 [CB 8 bs] [Z_to_bv 8 (-8)] [Z_to_bv 8 0]
      ctx top fake aligned len span slot
      ltac:(rewrite <- sh; change (munch [(sb+40,sb+40+1)] m m1); replace (sb+40+1) with (sb+41) by lia; exact mu)
      wm mi1 ltac:(rewrite <- sh; exact cell1) eq_refl) as (updated & setup).
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m1 c sv _ _ _ _ updated) as (_ & (la1 & lbl1 & er1 & opened1) & _).
  assert (cin1 : rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz (i+16))]).
  { eapply rw_cells_transport; [exact cin|exact mu|exact wm|].
    cbn [disjoint_from cells_size csize]. rewrite sh. repeat split; first [exact I|right; lia|left; lia]. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - unfold Caller.entry_state. rewrite stack, sh, vm. change (V_A F) with (V_A (arm_ctxA F fb)).
    eapply (DriverAstrCallsAU.stage (arm_ctxA F fb) R d s m1 c la1 lbl1 er1 (ac_s1 F) (i+16) 0%nat DslZlib.K_RAW);
      first [apply actx_site_pushA; assumption|exact fp|exact opened1|exact valid|exact prog|exact cin1|
             left;reflexivity|lia|unfold ARM_STACK_A,STG.STAGE_DEPTH_A,SAU_DS_FRAME in *; cbn [arm_ctxA push_fkA ac_sp]; lia|
             unfold SAU_DS_FRAME in top; clear - sp32 top; Z.div_mod_to_equations; lia].
  - intros r s' R' ms' post. exists (i+16),(o+16); split; [exact cin|]. split; [exact cout|].
    exists m1,bs,la1,lbl1,er1; split;[exact mu|]. split;[exact wm|]. split;[exact setup|]. split;[exact (proj1 inputs)|]. split;[exact cin1|]. split;[exact updated|]. rewrite sh, vm. exact post.
Qed.
End Staging.
