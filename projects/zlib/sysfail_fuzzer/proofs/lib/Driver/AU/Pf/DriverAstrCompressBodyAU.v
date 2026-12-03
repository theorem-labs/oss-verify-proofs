(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressCallAU DriverAstrCompressControlAU DriverAstrCompressLevelAU DriverAstrCompressLiveAU DriverAstrCompressPrintAU DriverAstrCompressTailAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompressTailAU DriverAstrCompressLevelAU DriverAstrCompressControlAU DriverAstrCompressCallAU CompressCallerAU DriverAstrCompressLiveAU DriverAstrCompressPrintAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require A1_modelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Foot := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module BW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
Module Live := DriverAstrCompressLiveAU.
Module Tail := DriverAstrCompressTailAU.
Module Level := DriverAstrCompressLevelAU.
Module Control := DriverAstrCompressControlAU.
Module Call := DriverAstrCompressCallAU.
Module Print := DriverAstrCompressPrintAU.
Module Caller := CompressCallerAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Section Body.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (F:actxA) (fb:Z) (sv:list word)
  (d0:DS) (R0:footprint) (m0:word->option byte) (bs:list Z).
#[local] Abbreviation regs := (arm_regsSAU F fb (wz (fb+320))).
#[local] Abbreviation final := (Tail.final F fb sv d0 R0 m0).
#[local] Abbreviation address := AddrAUS.f_dsl_step.
#[local] Abbreviation vm_register := (wz (V_A F)).
Definition after_flag cap level (two:bool) :=
  bindD (ZHooksS.zliftZC (amallocD resv) afreeD req_zc G0
    (fun hk => if two then Deflate.compress2_m hk cap bs level else Deflate.compress_m hk cap bs))
    (fun r => let '(rcv,out,written):=r in
      bindD (znote psa_so set_so_psa (A1_modelA.a1A_line1 (if two then level else ZIface.Z_DEFAULT_COMPRESSION) (zlength bs)))
        (fun _ => Tail.outcome resv rcv out written)).
Definition after_capacity cap :=
  bindD (DslPrimD.dsl_choice 11) (fun lv => bindD Arm.mFL02 (after_flag cap (-1+Z.of_N lv))).

Lemma flag_result R d s m cap operand (two:bool) (prior_status:word) (s10:word)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc :
  let level:=operand mod 11-1 in
  Arm.ctx02 resv F fb sv -> fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Live.input F fb R d s m sv [C8 (wz cap)] bs -> Arm.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 -> 0<=operand<256 ->
  impl R (after_flag cap level two d) s final
    (MS (regs ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (Z.b2z two)) a1 a2 a3 a4 a5 a6 a7
      (wz (zlength bs)) (wz operand) (wz (addr! (AddrAUS.d_sc_in - 1260))) (wz Caller.output_base) s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz (addr! (address+0x3680))) fc None m (seg_rom segs)).
Proof.
  cbv zeta. intros ctx first saved input room round cap_range byte.
  pose proof input as (_ & src & _ & _ & _ & _ & count).
  assert (size:0<=zlength bs<2^64) by (unfold zlength in *;lia).
  unfold after_flag. eapply Arm.implMDA_bindD02.
  { eapply Call.call with (operand:=operand) (sv:=sv) (d0:=d0);first [eassumption|reflexivity]. }
  intros [[rcv out] written] dx sx Rx ms (signed & grown & fx & mx & ret & roundx & output & pres & roomx).
  destruct ret as (rx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frx & ->).
  cbv beta iota. apply Arm.implMDA_prefix02. unfold arm_regsSAU. eapply Caller.note_after_compress.
  apply evtF_done. set (chosen:=if two then operand mod 11-1 else ZIface.Z_DEFAULT_COMPRESSION).
  eapply Arm.implMDA_bindD02 with (Q1:=fun (r:unit*DS) sy Ry msy => exists bv,
    Live.resume F fb d0 Rx mx 33 Caller.returned_note bv (wz (zlength bs)) (wz rcv) (wz chosen)
      (wz Caller.output_base) s10 (wz (V_A F))
      (fun R1 d1 s1 m1 => Live.output F fb R1 d1 s1 m1 sv written out) (snd r) sy Ry msy).
  { unfold chosen. destruct two; eapply (Print.note resv F fb Rx d0 dx sx mx sv out written 32 false);
      first [eassumption|pose proof (Z.mod_pos_bound operand 11 ltac:(lia));unfold ZIface.Z_DEFAULT_COMPRESSION;lia]. }
  intros u dy sy Ry msy (v & growy & fy & my & ry & roundy & outputy & presy & roomy).
  destruct ry as (rr & j0 & j1 & j2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & j3 & j4 & j5 & j6 & fry & ->).
  eapply (Tail.from_note resv close F fb sv d0 R0 m0 Ry dy sy my rcv out written).
  - exact ctx.
  - exact (Foot.fpk_trans _ _ _ _ first (Foot.fpk_trans _ _ _ _ grown growy)).
  - exact (Arm.presFA_trans02 AI _ _ _ _ _ saved (Arm.presFA_trans02 AI _ _ _ _ _ pres presy)).
  - exact outputy.
  - exact roomy.
  - exact signed.
  - exact roundy.
  - first [reflexivity|exact I].
Qed.

Lemma from_level R d s m cap (s8 s10 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc :
  Arm.ctx02 resv F fb sv -> fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Live.input F fb R d s m sv [C8 (wz cap)] bs -> Arm.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 ->
  impl R (after_capacity cap d) s final
    (MS (regs (wz (addr! (address + 0x3674))) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 vm_register a1 a2 a3 a4 a5 a6 a7
      (wz (zlength bs)) (wz cap) (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz AddrAUS.f_dsl_u8) fc None m (seg_rom segs)).
Proof.
  intros ctx grow pres input room round range. unfold after_capacity. eapply Arm.implMDA_bindD02.
  { eapply Level.run;eassumption. }
  intros lv dx sx Rx ms (-> & -> & operand & mx & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
    byte & value & inputx & presx & roomx & ->).
  cbn [fst snd] in byte,value,inputx,presx,roomx |- *. eapply Arm.implMDA_bindD02.
  { eapply Control.flag with (cl:=[C8 (wz cap)]) (bs:=bs) (d0:=d0) (sv:=sv);[exact ctx|reflexivity|exact inputx|apply bv_eq;vm_compute;reflexivity|exact roomx|exact round]. }
  intros two dy sy Ry msy (growy & fy & my & ret & roundy & inputy & presy & roomy).
  destruct ret as (rx & j0 & j1 & j2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & j3 & j4 & j5 & j6 & fry & ->).
  cbn [fst snd]. replace (-1+Z.of_N lv) with (operand mod 11-1) by lia.
  eapply flag_result with (prior_status:=wz cap) (s10:=s10);first [eassumption|exact (Foot.fpk_trans _ _ _ _ grow growy)|
    exact (Arm.presFA_trans02 AI _ _ _ _ _ pres (Arm.presFA_trans02 AI _ _ _ _ _ presx presy))].
Qed.

Lemma from_store R d s m cap bytes (s8 s10 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc :
  Arm.ctx02 resv F fb sv -> fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Live.input F fb R d s m sv [CB 8 bytes] bs -> Arm.room02 d0 8 d -> frm0 fc -> 0<=cap<=16384 ->
  impl R (after_capacity cap d) s final
    (MS (regs ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz (zlength bs)) (wz cap) (wz (addr! (AddrAUS.d_sc_in + (-1260)))) (wz Caller.output_base) s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz (addr! (address+0x3668))) fc None m (seg_rom segs)).
Proof.
  intros ctx grow pres input room round range.
  pose proof ctx as (_ & _ & fake & _). pose proof input as ((_ & _ & c & slot) & _).
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (fp & inv & mi & _ & cells & _).
  destruct (LK.arm_slot_numA fb fake) as (low & high & _).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 320 8 40 1 ltac:(vm_compute;intuition congruence) fp inv) as (access & _).
  destruct (BW.c8_of_CB _ _ _ cells) as (old & cell & _).
  apply Arm.implMDA_prefix02. unfold arm_regsSAU.
  eapply Caller.store_capacity with (old:=old);[lia|lia|exact mi|exact cell|exact access|].
  intros mx changed mono mi' new. replace (fb+320+8) with (fb+328) in changed by lia.
  destruct (Live.store resv F fb R d s m mx sv [CB 8 bytes] bs cap ctx eq_refl input changed mono mi' new) as (input' & pres').
  apply evtF_done. eapply from_level with (ra:=ra) (a0:=a0) (s8:=s8) (s10:=s10);first [eassumption|exact (Arm.presFA_trans02 AI _ _ _ _ _ pres pres')].
Qed.
End Body.
