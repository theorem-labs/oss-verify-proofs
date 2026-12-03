(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressBodyAU DriverAstrCompressControlAU DriverAstrCompressLiveAU DriverAstrCompressStagePostAU DriverAstrCompressTailAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Frame FP MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressTailAU DriverAstrCompressBodyAU DriverAstrCompressStagePostAU DriverAstrCompressControlAU CompressCallerAU DriverAstrCompressLiveAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A00_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA DriverCallerFrameA DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Foot := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
Module Live := DriverAstrCompressLiveAU.
Module Tail := DriverAstrCompressTailAU.
Module Control := DriverAstrCompressControlAU.
Module Caller := CompressCallerAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Module Body := DriverAstrCompressBodyAU.
Module Stage := DriverAstrCompressStagePostAU.
Section Capacity.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (F:actxA) (fb:Z) (sv:list word)
  (d0:DS) (R0:footprint) (m0:word->option byte) (bs:list Z) (bytes:list byte) (s8 s10:word).
#[local] Abbreviation regs := (arm_regsSAU F fb (wz (fb+320))).
#[local] Abbreviation final := (Tail.final F fb sv d0 R0 m0).
#[local] Abbreviation address := AddrAUS.f_dsl_step.
#[local] Abbreviation bound := (Deflate.compressBound_m (zlength bs)).
Definition capacity (b:bool) :=
  if b then retD (if Z.of_N DslZlib.SC_OUT <? bound then Z.of_N DslZlib.SC_OUT else bound)
  else bindD Arm.mBD02 (fun v => retD (Z.of_N v)).
Definition store_post R m (r:Z*DS) sx Rx ms := 0<=fst r<=16384 /\ exists av,
  Live.resume F fb d0 R m 8 (addr! (address+0x3668)) av (wz (zlength bs)) (wz (fst r))
    (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F))
    (fun R' d' s' m' => Live.input F fb R' d' s' m' sv [CB 8 bytes] bs) (snd r) sx Rx ms.
Lemma choose R d s m b ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> Live.input F fb R d s m sv [CB 8 bytes] bs -> Arm.room02 d0 8 d -> frm0 fc ->
  impl R (capacity b d) s (store_post R m)
    (MS (regs ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z b)) a1 a2 a3 a4 a5 a6 a7
      (wz (zlength bs)) (wz bound) (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz Caller.after_bound_flag) fc None m (seg_rom segs)).
Proof.
  intros ctx input room round.
  assert (bound_range:0<=bound<2^64) by apply SA_A00_note.cbm_rangeA0.
  destruct b;unfold capacity.
  - change (Z.of_N DslZlib.SC_OUT) with 16384.
    replace (if 16384 <? bound then 16384 else bound) with (Z.min bound 16384)
      by (destruct (Z.ltb_spec 16384 bound);[rewrite Z.min_r|rewrite Z.min_l];lia).
    apply Kit.implMDA_ret. unfold arm_regsSAU. eapply Caller.bound_capacity;[exact bound_range|].
    apply evtF_done. unfold store_post;cbn [fst snd]. split;[lia|]. exists (wz 16384).
    split;[apply Foot.fpk_refl|]. exists fc,m. split;[unfold Arm.ret02;do 16 eexists;reflexivity|].
    split;[exact round|]. split;[exact input|]. split;[intros x h hc;split;[reflexivity|auto]|exact room].
  - apply Arm.implMDA_prefix02. unfold arm_regsSAU. eapply Caller.read_capacity. apply evtF_done.
    eapply Arm.implMDA_bindD02.
    { eapply Control.bounded with (cl:=[CB 8 bytes]) (bs:=bs) (d0:=d0) (sv:=sv);[exact ctx|reflexivity|exact input|apply bv_eq;vm_compute;reflexivity|exact room|exact round]. }
    intros cap dx sx Rx ms (n & nl & (nr & same) & grow & fx & mx & ret & rounding & next & pres & rm).
    destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
    apply Kit.implMDA_ret. cbn [fst snd] in same. unfold arm_regsSAU.
    eapply Caller.capacity_from_bounded.
    apply evtF_done. unfold store_post;cbn [fst snd]. rewrite same. split;[pose proof (Z.mod_pos_bound n 16385 ltac:(lia));lia|].
    eexists. split;[exact grow|]. exists fx,mx. split;[unfold Arm.ret02;do 16 eexists;reflexivity|].
    exact (conj rounding (conj next (conj pres rm))).
Qed.

Lemma after_stage R d s m (s6 s7:word) ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Live.input F fb R d s m sv [CB 8 bytes] bs -> Arm.room02 d0 8 d -> frm0 fc ->
  impl R (bindD Arm.mFL02 (fun b => bindD (capacity b) (Body.after_capacity resv bs)) d) s final
    (MS (regs ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (zlength bs)) a1 a2 a3 a4 a5 a6 a7
      s6 s7 (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz Caller.after_stage) fc None m (seg_rom segs)).
Proof.
  intros ctx first saved input room round. pose proof input as (_ & p & _ & _ & _ & _ & n).
  apply Arm.implMDA_prefix02. unfold arm_regsSAU. eapply Caller.stage_return_to_flag.
  { change (0<=zlength bs<=8192). unfold zlength in *;lia. }
  intros b1 b2 b3. apply evtF_done. eapply Arm.implMDA_bindD02.
  { eapply Control.flag with (cl:=[CB 8 bytes]) (bs:=bs) (d0:=d0) (sv:=sv);[exact ctx|reflexivity|exact input|apply bv_eq;vm_compute;reflexivity|exact room|exact round]. }
  intros b dx sx Rx ms (grow & fx & mx & ret & roundx & inputx & pres & rm).
  destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
  cbn [fst snd] in *. eapply Arm.implMDA_bindD02.
  { eapply choose;eassumption. }
  intros cap dy sy Ry msy (range & av & growy & fy & my & ry & roundy & inputy & presy & roomy).
  destruct ry as (rr & j0 & j1 & j2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & j3 & j4 & j5 & j6 & fry & ->).
  cbn [fst snd] in *. eapply Body.from_store with (s8:=s8) (s10:=s10);
    first [eassumption|exact (Foot.fpk_trans _ _ _ _ first (Foot.fpk_trans _ _ _ _ grow growy))|
      exact (Arm.presFA_trans02 AI _ _ _ _ _ saved (Arm.presFA_trans02 AI _ _ _ _ _ pres presy))].
Qed.
End Capacity.
Section Driver.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Theorem operation : DriverAstrOperationsAU.at_dispatch resv 1%N.
Proof.
  unfold DriverAstrOperationsAU.at_dispatch. intros until m.
  intros AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM sys GZR entry.
  lazymatch type of GZR with
  | _ /\ _ => destruct DF as (DF & free & caller);destruct GZR as (GZR & absent);rename entry into kit
  | _ => destruct entry as (kit & unwind & free & caller)
  end.
  apply proj1 in free.
  assert (ctx:Arm.ctx02 resv F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
  pose proof MI as (c & la & lbl & er & opened).
  pose proof opened as (_ & _ & _ & _ & (input_ok & output_ok & _) & _).
  assert (room:Arm.room02 d 0 d).
  { pose proof ROOM as ((pc & _) & _). exact (conj ROOM (conj GZR (conj (mf_reflA 0 d ltac:(lia) pc) DI))). }
  change (dtD_step _ 1%N d) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_compress (amallocD resv) afreeD psa_so set_so_psa d).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_compress. cbv beta zeta.
  apply (Arm.implMDA_pure_bindD02 RNG _ _ (d_t d));[intros s0;reflexivity|]. cbv beta. rewrite input_ok,output_ok;cbn [andb negb].
  eapply Arm.implMDA_bindD02.
  { eapply (Stage.run resv F FB RNG d d s sv m lo mid);eassumption. }
  intros bs dx sx Rx ms (bytes & grow & fx & mx & ret & round & input & pres & rm).
  destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
  cbn [fst snd] in *. eapply (after_stage resv close F FB sv d RNG m bs bytes);eassumption.
Qed.
End Driver.
