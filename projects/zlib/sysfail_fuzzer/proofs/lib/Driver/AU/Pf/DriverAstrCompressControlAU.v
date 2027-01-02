(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressLiveAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFlagAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells FP MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A16_sites DriverAstrCompressLiveAU DriverAstrFlagAU CoreCallsAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA ModelFrameA SA_A26_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BoundedReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16 H_bounded U_u8.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Live := DriverAstrCompressLiveAU.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedRunA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Section Reads.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint).
Variables (d0 d:dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (s:PStateA) (m:mem) (sv:list word) (bs:list Z) (cl:list cell).
Variables (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32) (ret:Z).
#[local] Abbreviation pre := (Live.input F fb R d s m sv cl bs).
#[local] Abbreviation regs := (arm_regsSAU F fb (wz (fb+320))).
#[local] Abbreviation finish := (fun word => Live.resume F fb d0 R m 8 ret word s6 s7 s8 s9 s10 s11
  (fun R1 d1 s1 m1 => Live.input F fb R1 d1 s1 m1 sv cl bs)).
Lemma flag :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat -> pre -> ret_pc (wz ret)=wz ret -> Arm.room02 d0 8 d -> frm0 fc ->
  impl R (Arm.mFL02 d) s
    (fun r s' R' ms' => finish (wz (Z.b2z (fst r))) (snd r) s' R' ms')
    (MS (regs (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_flag) fc None m (seg_rom segs)).
Proof.
  intros context size input even (ar & gz & mf & di) rounding.
  pose proof context as (ctx & top & fake & saves & _). pose proof input as ((_ & _ & c & slot) & _).
  pose proof slot as (fp & (la & lbl & err & opened) & (lo & mid & frame) & _).
  assert (prog : 0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  eapply (Arm.implMDA_run02 R _ FlagModel.flagD);[intros s0;apply FlagModel.dsl_flag_run|].
  unfold arm_regsSAU. eapply evtF_mono.
  - eapply (DriverAstrFlagAU.open_scoped la lbl err F fb R d s m c sv lo mid);eassumption.
  - intros ms (ra & u5 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & machine & opened' & frame' & _ & pres & mu & wm).
    assert (changed : munch (Cursor.operand_writes F 64) m mx).
    { eapply munch_weaken;[|exact mu]. intros x off. cbn [Cursor.operand_writes DriverAstrFlagAU.changes outside] in *.
      unfold SAU_V_SIZE in off;intuition lia. }
    pose proof (Live.after_read resv F fb R d (snd (FlagModel.flagD d)) s m mx _ sv cl bs 64
      context size input ltac:(lia) (ex_intro _ la (ex_intro _ lbl (ex_intro _ err opened')))
      (ex_intro _ lo (ex_intro _ mid frame')) pres changed wm) as [input' kept].
    unfold Live.resume. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists fc,mx. split.
    + unfold Arm.ret02. exists ra,u5,t1,t2,u11,u12,u13,u14,u15,u16,u17,t3,t4,t5,t6,fr.
      rewrite even in machine. exact machine.
    + split;[exact rounding|]. split;[exact input'|]. split;[exact kept|].
      split;[exact ar|]. split;[exact gz|]. split;[|exact (FlagModel.flagD_dinv d di)].
      eapply (mf_transA 8 0 d0 d);[exact mf|apply FlagModel.flagD_mf;pose proof (vw_cur _ (di_wf _ di));lia|lia|lia].
Qed.

Lemma bounded :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat -> pre -> ret_pc (wz ret)=wz ret -> Arm.room02 d0 8 d -> frm0 fc ->
  impl R (Arm.mBD02 d) s
    (fun r s' R' ms' => exists n, 0<=n /\ (n<=16384 /\ Z.of_N (fst r)=n) /\ finish (wz n) (snd r) s' R' ms')
    (MS (regs (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 16384) a2 a3 a4 a5 a6 a7
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom segs)).
Proof.
  intros context size input even (ar & gz & mf & di) rounding.
  pose proof context as (ctx & top & fake & saves & _). pose proof input as ((_ & _ & c & slot) & _).
  pose proof slot as (fp & inv & (lo & mid & frame) & _). pose proof inv as (la & lbl & err & opened).
  assert (prog : 0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F fb R d s m c ctx top fake fp inv prog) as
    (vat & payload & mi & ready & stack & room & high & vm_sep & ptop & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
  pose proof rel as (_ & _ & pc & _ & pend & _). pose proof (vw_cur _ wf) as cur.
  set (P:=to_bytes (d_prog d)) in *.
  pose proof (H_u16.u16_bounds (mv_frame_end c) P (mv_pc c) ltac:(lia)) as (ur & _).
  change (0<=H_u16.u16_val c P<65536) in ur.
  eapply (Arm.implMDA_run02 R _ (B.boundedDA 16384%N));[intros s0;apply B.dsl_bounded_evalSA|].
  destruct (B.bounded_simA HP (ac_pay F) (ac_cfg F) 16384%N d c rel wf) as (value & rel' & wf' & stay).
  pose proof (SA_A26_proof.boundedDA_prstep26 16384%N d) as progress.
  destruct (B.boundedDA 16384%N d) as [cap d'] eqn:res. cbn [fst snd] in value,rel',wf',progress |- *.
  destruct (SA_A26_proof.prstep_fields26 _ _ progress) as (arena & handles & table & blocks & program & cfg & sched & ticks & steps & _).
  change (Z.of_N cap=H_u16.u16_val c P mod 16385) in value.
  pose proof ctx as (_ & _ & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_low. unfold SAU_V_SIZE in vm_low.
  unfold arm_regsSAU. eapply evtF_mono.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BoundedReadAU.bounded_read_full R (ac_s1 F) (V_A F) 16384 c P (ac_lo F) m fr fc); first [eassumption|lia|right;unfold VSIZE;lia].
  - intros ms (ra & u11 & u12 & u13 & u14 & u15 & u16 & u17 & mx & machine & writes & wm & mi' & vat' & _).
    assert (changed : munch (Cursor.operand_writes F 48) m mx).
    { eapply munch_weaken;[|exact writes]. intros x off. cbn [Cursor.operand_writes outside] in *.
      unfold SAU_V_SIZE in off;intuition lia. }
    destruct (Cursor.operand_state LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
      ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) F fb R d d' s m mx c _ sv lo mid 48 la lbl err
      ctx top fake saves opened frame ltac:(lia) vat' rel' wf' eq_refl eq_refl arena handles table blocks program cfg sched ticks steps changed wm mi')
      as (opened' & frame' & _ & _ & pres).
    pose proof (Live.after_read resv F fb R d d' s m mx _ sv cl bs 48
      context size input ltac:(lia) (ex_intro _ la (ex_intro _ lbl (ex_intro _ err opened')))
      (ex_intro _ lo (ex_intro _ mid frame')) pres changed wm) as [input' kept].
    pose proof (Z.mod_pos_bound (H_u16.u16_val c P) 16385 ltac:(lia)) as modrange.
    exists (H_u16.u16_val c P mod 16385). split;[lia|]. split;[split;lia|].
    unfold Live.resume. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists fc,mx. split.
    + unfold Arm.ret02. exists ra,t0,t1,t2,u11,u12,u13,u14,u15,u16,u17,t3,t4,t5,t6,fr.
      rewrite even in machine. exact machine.
    + split;[exact rounding|]. split;[exact input'|]. split;[exact kept|].
      split;[exact ar|]. split;[exact gz|]. split;[|eapply ArmKit25SA.prstep_dinv;[exact progress|lia|exact di]].
      eapply (mf_transA 8 0 d0 d);[exact mf|apply ModelFrameA.prstep_mfA;[exact progress|lia]|lia|lia].
Qed.
End Reads.
