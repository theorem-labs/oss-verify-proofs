(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg RTlsA ShadowA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A16_sites CompressLiveA FlagOperandA CoreCallsA SA_A02_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA ModelFrameA SA_A26_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompressCallerA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompressReadLevelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16 H_bounded U_u8.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A02_proof.
Module Live := CompressLiveA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LocalCursorA.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.BoundedRunA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation segs := psegsAS.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Module Caller := CompressCallerA.
Section Level.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d0 d:dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
  (s:PStateA) (m:mem) (sv:list word) (bs:list Z) (cap:Z) (prior_status:word).
Variables ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 : word.
Variables (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation address := AddrAS.f_dsl_step.
#[local] Abbreviation vm_register := (wz (V_A F)).
#[local] Abbreviation regs := (arm_regsSA F fb (wz (fb+320))).
#[local] Abbreviation ret := (addr! (address+0x40dc)).
Definition ready (lv:N) d' ms : Prop :=
  exists operand mx u0 u1 u2 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6,
    let level := operand mod 11-1 in
    0<=operand<256 /\ Z.of_N lv=operand mod 11 /\
    Live.input F fb R d' s mx sv [C8 (wz cap)] bs /\ presFA AI (arm_ctxA F fb) (winArmSA F fb) m mx /\ Arm.room02 d0 8 d' /\
    ms=MS (regs (wz ret) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 vm_register v1 v2 v3 v4 v5 v6 v7
      (wz (zlength bs)) prior_status (wz level) (wz Caller.output_base) s10 (wz SHB) u3 u4 u5 u6) fr (wz AddrAS.f_dsl_flag) fc None mx (seg_rom segs).
Lemma run :
  Arm.ctx02 resv F fb sv -> Live.input F fb R d s m sv [C8 (wz cap)] bs -> Arm.room02 d0 8 d -> frm0 fc ->
  impl R (DslPrimD.dsl_choice 11 d) s
    (fun r sx Rx ms => sx=s /\ Rx=R /\ ready (fst r) (snd r) ms)
    (MS (regs ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz (zlength bs)) prior_status s8 (wz Caller.output_base) s10 (wz SHB) t3 t4 t5 t6)
      fr (wz (addr! (address + 0x4014))) fc None m (seg_rom segs)).
Proof.
  intros context input (ar & gz & mf & di) round.
  pose proof context as (ctx & top & fake & saves & _). pose proof input as ((_ & _ & c & slot) & _).
  pose proof slot as (fp & inv & (lo & mid & frame) & _). pose proof inv as (la & lbl & err & opened).
  assert (prog : 0<zlength (d_prog d)) by (rewrite (mf_progA _ _ _ mf);exact (proj2 ar)).
  destruct (ProgramInputA.available LR HP AI F fb R d s m c ctx top fake fp inv prog) as
    (vat & payload & mi & pre & stack & depth & high & vm_sep & ptop & plen & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
  set (P:=to_bytes (d_prog d)) in *. set (b:=U_u8.u8_val c P) in *. set (pc:=U_u8.u8_pc c).
  assert (byte : 0<=b<256) by apply U_u8.u8_val_range.
  pose proof rel as (_ & _ & rpc & _ & rfe & _).
  assert (position : d_pc d<=pc<=d_fe d).
  { unfold pc,U_u8.u8_pc. destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));pose proof (vw_cur _ wf);lia. }
  assert (room' : Arm.room02 d0 8 (sd_pc d pc)).
  { split;[exact ar|]. split;[exact gz|]. split.
    - eapply (mf_transA 8 0 d0 d);[exact mf|apply SA_A29_proof.mf_sd_pc29;lia|lia|lia].
    - apply SA_A28_proof.dinv_sd_pc28A;[exact di|pose proof (vw_cur _ wf);lia]. }
  eapply (Arm.implMDA_run02 R _ (fun _ => ((Z.to_N b mod 11)%N,sd_pc d pc))).
  { intros st. apply (InputByteModel.choice_model HP 11 _ c (ac_pay F) (ac_cfg F));[exact rel|exact wf|discriminate]. }
  assert (restore : forall mx, munch (Cursor.operand_writes F 0) m mx -> wmono segs m mx -> mem_inv segs mx ->
    VAT segs mx (V_A F) (set_pc c pc) ->
    Live.input F fb R (sd_pc d pc) s mx sv [C8 (wz cap)] bs /\ presFA AI (arm_ctxA F fb) (winArmSA F fb) m mx).
  { intros mx changed mono mi' vat'.
    destruct (Cursor.operand_state LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
      ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
      F fb R d (sd_pc d pc) s m mx c (set_pc c pc) sv lo mid 0 la lbl err ctx top fake saves opened frame ltac:(lia)
      vat' (SA_A29_proof.vm_rel_sd_pc29A _ _ _ _ _ _ rel)
      (SA_A29_proof.vm_wf_sd_pc29A d pc wf (proj1 (SA_A29_proof.choice_pc29A d c rpc rfe wf)))
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl changed mono mi')
      as (opened' & frame' & _ & _ & pres).
    exact (Live.after_read resv F fb R d (sd_pc d pc) s m mx (set_pc c pc) sv [C8 (wz cap)] bs 0
      context eq_refl input ltac:(lia) (ex_intro _ la (ex_intro _ lbl (ex_intro _ err opened')))
      (ex_intro _ lo (ex_intro _ mid frame')) pres changed mono). }
  assert (choice : Z.of_N (Z.to_N b mod 11)=b mod 11) by (rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity).
  unfold arm_regsSA. eapply CompressReadLevelA.read_level;[exact vat|exact payload|exact mi|exact pre|exact plen|exact shv|exact shp|exact vr|exact pr|exact vf|exact vs|exact pf|exact ps|].
  intros mx v1 v2 v3 vat' _ mi' _ _ writes mono. apply evtF_done.
  assert (changed : munch (Cursor.operand_writes F 0) m mx).
  { eapply munch_weaken;[|exact writes]. intros x off. cbn [Cursor.operand_writes outside] in *. unfold SA_V_SIZE in off;intuition lia. }
  destruct (restore mx changed mono mi' vat') as [input' pres]. split;[reflexivity|]. split;[reflexivity|].
  exists b,mx,t0,t1,t2,v1,v2,v3,a4,a5,a6,a7,t3,t4,t5,t6.
  exact (conj byte (conj choice (conj input' (conj pres (conj room' eq_refl))))).
Qed.
End Level.
