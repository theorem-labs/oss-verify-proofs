(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame RTlsA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AKit ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ErrnoSlotA GzErrorCallA EofCallA.
Import ListNotations. Local Open Scope Z_scope.
Module E := ErrnoSlotA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Diagnostics.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word).
Variables (p bit val:Z) (t0 t1 t2 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop).
Local Notation regs r x0 x1 x2 x3 x4 x5 x6 x7 r8 :=
  (arm_regsSA F FB (wz val) r (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x0 x1 x2 x3 x4 x5 x6 x7
    (wz p) (wz bit) r8 s9 s10 s11 t3 t4 t5 t6).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Local Notation st mm := (fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mm c /\ (exists lo mid,dframeA F FB lo mid sv mm) /\ dfkA FB mm).
Local Notation slot := (E.at_slot F FB R d s c sv 240).
Hypotheses (ok:actx_okA F) (sp:ac_sp F=ac_s1 F+SA_DS_FRAME) (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024))
  (aligned:FB mod 64=0) (len:length sv=13%nat).
Local Lemma slot_ok : LK.slot_okA 240 4 (240/8) 1.
Proof. unfold LK.slot_okA,SA_DS_LOC,SA_DS_FKN;cbn;lia. Qed.
Local Ltac numbers :=
  let geom:=fresh "geom" in pose proof (LK.arm_slot_numA FB block) as geom;
  assert (0<=AddrAS.img_hi) by (vm_compute;discriminate);
  assert ((FB+240) mod 4=0) by (Z.div_mod_to_equations;lia).
Local Ltac write_shadow mm := pose proof (munch_refl [(sh FB+30,sh FB+30+1)] mm);pose proof (wmono_refl image mm).
Local Ltac write_word mm := pose proof (munch_refl [(FB+240,FB+240+4)] mm);pose proof (wmono_refl image mm).
Lemma start m ra a0 a1 a2 a3 a4 a5 a6 a7 s8 :
  st m ->
  (forall mm,slot mm (Z_to_bv 8 4) (wz 0) -> pres m mm ->
    ev mm (wz AddrAS.f_gzerror) (regs (pc 0x3e28) (wz p) (wz (FB+240)) a2 a3 a4 a5 a6 a7 (wz (FB+240)))) ->
  ev m (pc 0x3e0c) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 s8).
Proof.
  intros (fp & mem & frame & fake) next.
  destruct (E.open_slot F FB R d s c sv 240 slot_ok m fp mem frame fake) as (sb & w & slot0).
  destruct (E.cells F FB R d s c sv 240 slot_ok m sb w slot0) as (inv & shadow & local & rs & rl). change (240/8) with 30 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSA. do 3 zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (m1:=mx) in * end.
  destruct (E.shadow F FB R d s c sv 240 ok sp block aligned len slot_ok m m1 sb (Z_to_bv 8 4) w slot0
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot1 & first).
  destruct (E.cells F FB R d s c sv 240 slot_ok m1 _ w slot1) as (_ & _ & local1 & _).
  repeat match goal with H:munch _ _ _ |- _ => clear H end.
  write_word m1. zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (E.store_preserves_frame F FB R d s c sv 240 ok sp block aligned len slot_ok m1 mm _ w (wz 0) slot1
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot2 & second).
  do 3 zstep. apply next;[exact slot2|eapply ASpPresSA.presFA_trans;eassumption].
Qed.

Lemma end_error m ra a0 a1 a2 a3 a4 a5 a6 a7 er :
  -2^31<=er<2^31 -> slot m (Z_to_bv 8 4) (wz er) ->
  (forall mm,st mm -> pres m mm ->
    ev mm (wz AddrAS.f_gzeof) (regs (pc 0x3e3c) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz er))) ->
  ev m (pc 0x3e28) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 (wz (FB+240))).
Proof.
  intros width slot0 next.
  destruct (E.cells F FB R d s c sv 240 slot_ok m _ _ slot0) as (inv & shadow & local & rs & rl). change (240/8) with 30 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSA. zstep. rewrite AKit.sx32_lit by lia. do 2 zstep.
  rewrite ShadowKitA.le1_Z. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.mem_after_store.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (E.shadow F FB R d s c sv 240 ok sp block aligned len slot_ok m mm _ (Z_to_bv 8 (-8)) (wz er)
    slot0 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (closed & written).
  do 2 zstep. apply next;[eapply E.close_slot;[exact slot_ok|reflexivity|exact closed]|exact written].
Qed.

Lemma to_note m ra a0 a1 a2 a3 a4 a5 a6 a7 er :
  ev m (wz AddrAS.f_dsl_note) (regs (pc 0x3e5c) (wz (V_A F)) (wz 0x23660) (wz bit) (wz val)
    (wz er) a0 a6 a7 (wz er)) ->
  ev m (pc 0x3e3c) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 (wz er)).
Proof. intro next;unfold arm_regsSA;do 8 zstep;exact next. Qed.

Theorem report g idx m ra a0 a1 a2 a3 a4 a5 a6 a7 s8 :
  st m -> dinv d -> 0<p -> (idx<16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  (forall mm b6,st mm -> pres m mm -> -2^31<=gz_err g<2^31 -> -2^31<=GzqS.gzeof_m g<2^31 ->
    ev mm (wz AddrAS.f_dsl_note) (regs (pc 0x3e5c) (wz (V_A F)) (wz 0x23660) (wz bit)
      (wz val) (wz (gz_err g)) (wz (GzqS.gzeof_m g)) b6 a7 (wz (gz_err g)))) ->
  ev m (pc 0x3e0c) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 s8).
Proof.
  intros state invariant positive valid source pointed next.
  eapply start;[exact state|]. intros m1 opened before.
  eapply (GzErrorCallA.gzerror_call F FB R d s m1 c sv idx g p 240);try solve [eassumption|exact slot_ok|reflexivity].
  intros m2 ret j1 j2 j3 j4 j5 j6 err result scored.
  replace (ret_pc _) with (pc 0x3e28) by (apply bv_eq;vm_compute;reflexivity).
  eapply end_error;[exact err|exact result|]. intros m3 (fp & mem & frame & fake) closed.
  eapply (EofCallA.eof_call F FB R d s m3 c sv idx g p);try eassumption.
  intros y1 y2 y3 mm final checked eof.
  replace (ret_pc _) with (pc 0x3e3c) by (apply bv_eq;vm_compute;reflexivity).
  apply to_note, next;try assumption.
  eapply ASpPresSA.presFA_trans;[exact before|].
  eapply ASpPresSA.presFA_trans;[exact scored|].
  eapply ASpPresSA.presFA_trans;eassumption.
Qed.
End Diagnostics.
