(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells Tac Image Walk AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressWalkAU StageCallAU CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Caller := UncompressWalkAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module STG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segments := psegsAUS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.



Definition shadows (edge : bv 8) : list (bv 8) :=
  [edge; Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); edge].
Definition shadow_writes (sb : Z) := [(sb+44,sb+45);(sb+48,sb+49)].

Lemma length_shadows m m' sb old new :
  rw_cells segments m (sb+44) (map C1 (shadows old)) ->
  munch (shadow_writes sb) m m' -> wmono segments m m' ->
  rw_cells segments m' (sb+44) [C1 new] -> rw_cells segments m' (sb+48) [C1 new] ->
  rw_cells segments m' (sb+44) (map C1 (shadows new)).
Proof.
  intros before changes mono first last.
  set (red := C1 (Z_to_bv 8 (-14))).
  change (rw_cells segments m (sb+44) ([C1 old] ++ [red; red; red] ++ [C1 old])) in before.
  apply (proj1 (rw_cells_app _ _ _ [_] _)) in before as [_ rest].
  apply (proj1 (rw_cells_app _ _ _ [red;red;red] _)) in rest as [middle _].
  change (rw_cells segments m' (sb+44) ([C1 new] ++ [red; red; red] ++ [C1 new])).
  apply (proj2 (rw_cells_app _ _ _ [_] _)); split; [exact first|].
  apply (proj2 (rw_cells_app _ _ _ [red;red;red] _)); split.
  - eapply rw_cells_transport; [exact middle|exact changes|exact mono|].
    unfold red, shadow_writes; cbn [cells_size csize disjoint_from]; intuition lia.
  - unfold red; replace (sb + 44 + Z.of_nat (cells_size [C1 new]) +
      Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))]))
      with (sb+48) by (cbn [cells_size csize]; lia). exact last.
Qed.

Section Staging.
Context {rc : runConstT}.
Variables R : footprint.
Variables FR : bvmap 5 word.
Variables fc : bv 32.
Variables gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 ra : word.

Definition stage_post F fb d s sv m src dst result s' R' ms' :=
  exists m1 bytes c la lbl err,
    munch (shadow_writes (shadow_of fb)) m m1 /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m1 /\
    0<src<2^64 /\ 0<dst<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=src /\ src+8192<=ac_lo F /\
    rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz src)] /\ rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [C8 (wz dst)] /\
    LK.arm_slotA LR HP AI F fb R d s m1 c sv 352 44 [CB 40 bytes] (shadows (Z_to_bv 8 0)) /\
    STG.stageA_post LR HP AI (arm_ctxA F fb) d c m1 (ac_s1 F) src (Z.of_N DslZlib.SC_IN) la lbl err
      (wz Caller.SA2_RET_STAGE) gp tp (wz (ac_sp F)) (wz (ac_s1 F)) (wz fb) (wz (shadow_of fb))
      (wz fb) (wz (fb+352)) (wz (fb+384)) s7 (wz Caller.SA2_AUI8) s9 (wz Caller.SA2_AUI10)
      (wz (V_A F)) FR fc s R result s' R' ms'.

Lemma run_staging F fb d s c sv lo mid m :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
  Block.ablk fb (fb + 1024) -> length sv = 13%nat ->
  fpA F R -> MemInvAc LR HP AI (arm_ctxA F fb) R d s m c -> dframeA F fb lo mid sv m -> dfkA fb m ->
  dinv d -> 0 < zlength (d_prog d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZArmsD.stageD (St:=PStateA) (ptr:=AsanCtrl.aptr) DslZlib.SC_IN DslZlib.K_ZBUF d) s
    (fun r s' R' ms' => exists src dst,
      rw_cells segments m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz src)] /\ rw_cells segments m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [C8 (wz dst)] /\
      stage_post F fb d s sv m src dst r s' R' ms')
    (MS (arm_regsSAU F fb (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F))
          t3 t4 t5 t6) FR (wz (SAU_ARM_ENTRY 2)) fc None m (seg_rom segments)).
Proof.
  intros ctx top fake len fp inv frame fk valid prog.
  assert (span : LK.slot_okA 352 40 44 5) by (vm_compute; intuition congruence).
  destruct (LK.arm_slot_openA LR HP AI F fb R d s m c sv 352 40 44 5 span fp inv
    (ex_intro _ lo (ex_intro _ mid frame)) fk) as (bytes & size & slot).
  change (LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 [CB 40 bytes] (shadows (Z_to_bv 8 (-8)))) in slot.
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (_ & _ & MI & _ & _ & shadow).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 352 40 44 5 span fp inv) as (_ & shadow_rng).
  pose proof (LK.arm_slot_numA fb fake) as (fblo & fbhi & sblo & sbhi).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  pose proof inv as (la & lbl & err & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & _ & _ & _ & la0 & p1 & p2 & p3 & p4 & i & o & dict & win & j1 & j2 & j3 & live & cin & cout & _).
  pose proof ctx as (sp32 & floor & depth & cap & limit & _).
  assert (range : forall p a n, In (p,a,n) la ->
    0<a+16<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=a+16 /\ a+n<=ac_lo F).
  { intros p a n member. assert (has : In (p,a,n) (ac_lb (arm_ctxA F fb) ++ la ++ lbl))
      by (apply in_or_app; right; apply in_or_app; left; exact member).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI (ac_L (arm_ctxA F fb)) R
      (psa_m s) (arm_ctxA F fb) la lbl m _ heap has) as (block & positive & _).
    cbn [ab3_addr ab3_size fst snd] in block, positive.
    pose proof (Block.ablk_lin _ _ block) as (start & low & end_ & high). unfold Block.AIMG_HI in start;lia. }
  assert (inputs : (0<i+16<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=i+16 /\ i+8208<=ac_lo F) /\
    (0<o+16<2^64 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=o+16 /\ o+16400<=ac_lo F)).
  { split; [eapply (range p1 _ 8208)|eapply (range p2 _ 16400)]; rewrite live; apply in_or_app; right; cbn; tauto. }
  pose proof fp as (_ & _ & image & _).
  set (sb := shadow_of fb) in *.
  pose proof shadow as sh.
  change (rw_cells segments m (sb+44) ([C1 (Z_to_bv 8 (-8))] ++
    [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))] ++ [C1 (Z_to_bv 8 (-8))])) in sh.
  apply (proj1 (rw_cells_app _ _ _ [_] _)) in sh as [dshadow sh].
  apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in sh as [_ sshadow].
  replace (sb+44+Z.of_nat (cells_size [C1 (Z_to_bv 8 (-8))]) +
      Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))]))
    with (sb+48) in sshadow by (cbn [csize cells_size]; lia).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  rewrite <- Caller.sa2_entry_arm. unfold arm_regsSAU. fold sb.
  eapply Caller.sa2_sh0; first [exact dshadow|exact sshadow|exact MI|lia|eapply rng_sub; [exact shadow_rng|lia|lia]|idtac].
  intros m1 mu wm mi1 ds ss.
  assert (update : LK.arm_slotA LR HP AI F fb R d s m1 c sv 352 44 [CB 40 bytes] (shadows (Z_to_bv 8 0)) /\
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m1).
  { eapply (LK.arm_slot_shA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
      F fb R d s m m1 c sv 352 44 [CB 40 bytes] (shadows (Z_to_bv 8 (-8))) (shadows (Z_to_bv 8 0))
      ctx top fake aligned len span slot
      ltac:(eapply (munch_weaken (shadow_writes sb)); [unfold sub_fp, shadow_writes; cbn [outside shadows length]; fold sb; intuition lia|exact mu])
      wm mi1 (length_shadows _ _ sb _ _ shadow mu wm ds ss) eq_refl). }
  destruct update as [updated preserved].
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m1 c sv _ _ _ _ updated)
    as (_ & (la1 & lbl1 & er1 & opened1) & _).
  assert (cin1 : rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [C8 (wz (i+16))]).
  { eapply rw_cells_transport; [exact cin|exact mu|exact wm|].
    cbn [disjoint_from cells_size csize]; intuition lia. }
  assert (cout1 : rw_cells segments m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [C8 (wz (o+16))]).
  { eapply rw_cells_transport; [exact cout|exact mu|exact wm|].
    cbn [disjoint_from cells_size csize]; intuition lia. }
  eapply (Caller.sa2_s0 _ R (i+16) m1 FR fc); [lia|exact mi1|exact cin1|exact image|intros bad; lia|intros _].
  eapply (Caller.sa2_s1 _ R (o+16) m1 FR fc); [lia|exact mi1|exact cout1|exact image|intros bad; lia|intros _].
  eapply (Caller.sa2_s2 _ R fb (V_A F) m1 FR fc); [lia|]. apply evtF_done.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - change (V_A F) with (V_A (arm_ctxA F fb)).
    eapply (DriverAstrCallsAU.stage (arm_ctxA F fb) R d s m1 c la1 lbl1 er1 (ac_s1 F) (i+16) 0%nat DslZlib.K_ZBUF);
      first [apply actx_site_pushA; assumption|exact fp|exact opened1|exact valid|exact prog|exact cin1|
             right;reflexivity|lia|unfold ARM_STACK_A,STG.STAGE_DEPTH_A,SAU_DS_FRAME in *; cbn [arm_ctxA push_fkA ac_sp]; lia|
             unfold SAU_DS_FRAME in top; clear - sp32 top; Z.div_mod_to_equations; lia].
  - intros r s' R' ms' post. exists (i+16),(o+16); split; [exact cin|]. split; [exact cout|].
    exists m1,bytes,c,la1,lbl1,er1. split;[exact mu|]. split;[exact preserved|].
    destruct inputs as ((src_ok & src_image & src_top) & (dst_ok & _)).
    split;[exact src_ok|]. split;[exact dst_ok|]. split;[exact src_image|]. split;[lia|].
    split;[exact cin1|]. split;[exact cout1|]. split;[exact updated|]. exact post.
Qed.
End Staging.
