(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrEofCallAU DriverAstrErrorMessageAU DriverAstrRepAU DriverAstrSlotAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AKit ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSlotAU GzErrorCallAU DriverAstrEofCallAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Diagnostics.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word).
Variables (p bit val:Z) (t0 t1 t2 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop).
Local Notation regs r x0 x1 x2 x3 x4 x5 x6 x7 r8 :=
  (arm_regsSAU F FB (wz bit) r (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x0 x1 x2 x3 x4 x5 x6 x7
    (wz p) (wz val) r8 (wz (V_A F)) s10 s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation st mm := (fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mm c /\ (exists lo mid,dframeA F FB lo mid sv mm) /\ dfkA FB mm).
Local Notation slot := (DriverAstrSlotAU.at_slot F FB R d s c sv 240).
Hypotheses (ok:actx_okA F) (sp:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))
  (aligned:FB mod 64=0) (len:length sv=13%nat).
Local Lemma slot_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA 240 4 (240/8) 1.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA,SAU_DS_LOC,SAU_DS_FKN;cbn;lia. Qed.
Local Ltac numbers :=
  let geom:=fresh "geom" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_numA FB block) as geom;
  assert (0<=AddrAUS.img_hi) by (vm_compute;discriminate);
  assert ((FB+240) mod 4=0) by (Z.div_mod_to_equations;lia).
Local Ltac write_shadow mm := pose proof (munch_refl [(sh FB+30,sh FB+30+1)] mm);pose proof (wmono_refl image mm).
Local Ltac write_word mm := pose proof (munch_refl [(FB+240,FB+240+4)] mm);pose proof (wmono_refl image mm).
Lemma start m ra a0 a1 a2 a3 a4 a5 a6 a7 s8 :
  st m ->
  (forall mm,slot mm (Z_to_bv 8 4) (wz 0) -> pres m mm ->
    ev mm (wz AddrAUS.f_gzerror) (regs (pc 0x3970) (wz p) (wz (FB+240)) a2 a3 a4 a5 a6 a7 (wz (FB+240)))) ->
  ev m (pc 0x3954) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 s8).
Proof.
  intros (fp & mem & frame & fake) next.
  destruct (DriverAstrSlotAU.open_slot F FB R d s c sv 240 slot_ok m fp mem frame fake) as (sb & w & slot0).
  destruct (DriverAstrSlotAU.cells F FB R d s c sv 240 slot_ok m sb w slot0) as (inv & shadow & local & rs & rl). change (240/8) with 30 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSAU. do 3 zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (m1:=mx) in * end.
  destruct (DriverAstrSlotAU.shadow F FB R d s c sv 240 ok sp block aligned len slot_ok m m1 sb (Z_to_bv 8 4) w slot0
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot1 & first).
  destruct (DriverAstrSlotAU.cells F FB R d s c sv 240 slot_ok m1 _ w slot1) as (_ & _ & local1 & _).
  repeat match goal with H:munch _ _ _ |- _ => clear H end.
  write_word m1. zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (DriverAstrSlotAU.store_preserves_frame F FB R d s c sv 240 ok sp block aligned len slot_ok m1 mm _ w (wz 0) slot1
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot2 & second).
  do 3 zstep. apply next;[exact slot2|eapply ASpPresSAU.presFA_trans;eassumption].
Qed.

Lemma end_error m ra a0 a1 a2 a3 a4 a5 a6 a7 er :
  -2^31<=er<2^31 -> slot m (Z_to_bv 8 4) (wz er) ->
  (forall mm,st mm -> pres m mm ->
    ev mm (wz AddrAUS.f_gzeof) (regs (pc 0x3984) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz er))) ->
  ev m (pc 0x3970) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 (wz (FB+240))).
Proof.
  intros width slot0 next.
  destruct (DriverAstrSlotAU.cells F FB R d s c sv 240 slot_ok m _ _ slot0) as (inv & shadow & local & rs & rl). change (240/8) with 30 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSAU. zstep. rewrite AKit.sx32_lit by lia. do 2 zstep.
  rewrite ShadowKitA.le1_Z. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.mem_after_store.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (DriverAstrSlotAU.shadow F FB R d s c sv 240 ok sp block aligned len slot_ok m mm _ (Z_to_bv 8 (-8)) (wz er)
    slot0 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (closed & written).
  do 2 zstep. apply next;[eapply DriverAstrSlotAU.close_slot;[exact slot_ok|reflexivity|exact closed]|exact written].
Qed.

Lemma to_note m ra a0 a1 a2 a3 a4 a5 a6 a7 er :
  ev m (wz AddrAUS.f_dsl_note) (regs (pc 0x39a4) (wz (V_A F)) (wz 0x236a0) (wz bit) (wz val)
    (wz er) a0 a6 a7 (wz er)) ->
  ev m (pc 0x3984) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 (wz er)).
Proof. intro next;unfold arm_regsSAU;do 8 zstep;exact next. Qed.

Theorem report g idx m ra a0 a1 a2 a3 a4 a5 a6 a7 s8 :
  st m -> dinv d -> 0<p -> (idx<16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  (forall mm b6,st mm -> pres m mm -> -2^31<=gz_err g<2^31 -> -2^31<=GzqS.gzeof_m g<2^31 ->
    ev mm (wz AddrAUS.f_dsl_note) (regs (pc 0x39a4) (wz (V_A F)) (wz 0x236a0) (wz bit)
      (wz val) (wz (gz_err g)) (wz (GzqS.gzeof_m g)) b6 a7 (wz (gz_err g)))) ->
  ev m (pc 0x3954) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 s8).
Proof.
  intros state invariant positive valid source pointed next.
  eapply start;[exact state|]. intros m1 opened before.
  eapply (DriverAstrErrorMessageAU.gzerror_value_call F FB R d s m1 c sv idx g p 240);try solve [eassumption|exact slot_ok|reflexivity].
  intros m2 ret j1 j2 j3 j4 j5 j6 _ err result scored _.
  replace (ret_pc _) with (pc 0x3970) by (apply bv_eq;vm_compute;reflexivity).
  eapply end_error;[exact err|exact result|]. intros m3 (fp & mem & frame & fake) closed.
  eapply (DriverAstrEofCallAU.eof_call F FB R d s m3 c sv idx g p);try eassumption.
  intros y1 y2 y3 mm final checked eof.
  replace (ret_pc _) with (pc 0x3984) by (apply bv_eq;vm_compute;reflexivity).
  apply to_note, next;try assumption.
  eapply ASpPresSAU.presFA_trans;[exact before|].
  eapply ASpPresSAU.presFA_trans;[exact scored|].
  eapply ASpPresSAU.presFA_trans;eassumption.
Qed.
End Diagnostics.
