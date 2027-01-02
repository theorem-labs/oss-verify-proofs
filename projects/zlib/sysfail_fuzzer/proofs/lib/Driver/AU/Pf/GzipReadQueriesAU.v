(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ErrnoSlotAU GzErrorCallAU EofCallAU ErrorMessageAU.
Import ListNotations. Local Open Scope Z_scope.
Module E := ErrnoSlotAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation sh := shadow_of.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Diagnostics.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word).
Variables (p len39 result:Z) (s6 s10:word) (t0 t1 t2 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32) (Q:machine_state->Prop).

Local Notation regs r x0 x1 x2 x3 x4 x5 x6 x7 rresult rerr :=
  (arm_regsSAU F FB rresult r (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x0 x1 x2 x3 x4 x5 x6 x7
    s6 (wz len39) (wz p) rerr s10 (wz (V_A F)) t3 t4 t5 t6).
Local Notation ev mm ip rs := (ExecF.evtF image R Q (MS rs fr ip fc None mm (seg_rom image))).
Local Notation pres := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
Local Notation st mm := (fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R d s mm c /\ (exists lo mid,dframeA F FB lo mid sv mm) /\ dfkA FB mm).
Local Notation slot := (E.at_slot F FB R d s c sv 272).
Hypotheses (ok:actx_okA F) (sp:ac_sp F=ac_s1 F+SAU_DS_FRAME) (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))
  (aligned:FB mod 64=0) (len:length sv=13%nat).
Local Lemma slot_ok : LK.slot_okA 272 4 (272/8) 1.
Proof. unfold LK.slot_okA,SAU_DS_LOC,SAU_DS_FKN;cbn;lia. Qed.
Local Ltac numbers :=
  let geom:=fresh "geom" in pose proof (LK.arm_slot_numA FB block) as geom;
  assert (0<=AddrAUS.img_hi) by (vm_compute;discriminate);
  assert ((FB+272) mod 4=0) by (Z.div_mod_to_equations;lia).
Local Ltac write_shadow mm := pose proof (munch_refl [(sh FB+34,sh FB+34+1)] mm);pose proof (wmono_refl image mm).
Local Ltac write_word mm := pose proof (munch_refl [(FB+272,FB+272+4)] mm);pose proof (wmono_refl image mm).
Definition changes := [(FB+272,FB+276);(sh FB+34,sh FB+35);(ac_s1 F-16,ac_s1 F)].
Local Ltac widen writes :=
  eapply munch_weaken;[|exact writes];intros ptr away;unfold changes in away;cbv [outside] in away |- *;clear -away;intuition lia.

Lemma start m ra a1 a2 a3 a4 a5 a6 a7 rresult :
  st m ->
  (forall mm,slot mm (Z_to_bv 8 4) (wz 0) -> pres m mm -> munch changes m mm ->
    ev mm (wz AddrAUS.f_gzerror) (regs (pc 9980) (wz p) (wz (FB+272)) a2 a3 a4 a5 a6 a7 (wz result) (wz (FB+272)))) ->
  ev m (pc 9952) (regs ra (wz result) a1 a2 a3 a4 a5 a6 a7 rresult (wz (FB+272))).
Proof.
  intros (fp & mem & frame & fake) next.
  destruct (E.open_slot F FB R d s c sv 272 slot_ok m fp mem frame fake) as (sb & w & slot0).
  destruct (E.cells F FB R d s c sv 272 slot_ok m sb w slot0) as (inv & shadow & local & rs & rl). change (272/8) with 34 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSAU. do 3 zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (m1:=mx) in * end.
  destruct (E.shadow F FB R d s c sv 272 ok sp block aligned len slot_ok m m1 sb (Z_to_bv 8 4) w slot0
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot1 & first).
  destruct (E.cells F FB R d s c sv 272 slot_ok m1 _ w slot1) as (_ & _ & local1 & _).
  assert (change1:True -> munch changes m m1) by
    (intros _;match goal with H:munch _ m m1 |- _ => widen H end).
  repeat match goal with H:munch _ _ _ |- _ => clear H end.
  write_word m1. zstep.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (E.store_preserves_frame F FB R d s c sv 272 ok sp block aligned len slot_ok m1 mm _ w (wz 0) slot1
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (slot2 & second).
  do 3 zstep. apply next;[exact slot2|eapply ASpPresSAU.presFA_trans;eassumption|].
  eapply munch_trans;[exact (change1 I)|]. match goal with H:munch _ m1 mm |- _ => widen H end.
Qed.

Lemma end_error m ra a0 a1 a2 a3 a4 a5 a6 a7 er :
  -2^31<=er<2^31 -> slot m (Z_to_bv 8 4) (wz er) ->
  (forall mm,st mm -> pres m mm -> munch changes m mm ->
    ev mm (wz AddrAUS.f_gzeof) (regs (pc 10000) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz result) (wz er))) ->
  ev m (pc 9980) (regs ra a0 a1 a2 a3 a4 a5 a6 a7 (wz result) (wz (FB+272))).
Proof.
  intros width slot0 next.
  destruct (E.cells F FB R d s c sv 272 slot_ok m _ _ slot0) as (inv & shadow & local & rs & rl). change (272/8) with 34 in shadow,rs.
  numbers. write_shadow m. unfold arm_regsSAU. zstep. rewrite AKit.sx32_lit by lia. do 2 zstep.
  rewrite ShadowKitA.le1_Z. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.mem_after_store.
  match goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => set (mm:=mx) in * end.
  destruct (E.shadow F FB R d s c sv 272 ok sp block aligned len slot_ok m mm _ (Z_to_bv 8 (-8)) (wz er)
    slot0 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as (closed & written).
  do 2 zstep. apply next;[eapply E.close_slot;[exact slot_ok|reflexivity|exact closed]|exact written|].
  match goal with H:munch _ m mm |- _ => widen H end.
Qed.

Theorem queries g idx m ra a1 a2 a3 a4 a5 a6 a7 rresult :
  st m -> dinv d -> 0<p -> (idx<16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g) -> DslBytes.nthN idx (pws c) 0=p ->
  (forall mm b1 b2 b3 b4 b5 b6,st mm -> pres m mm -> munch changes m mm ->
    -2^31<=gz_err g<2^31 -> -2^31<=GzqS.gzeof_m g<2^31 ->
    ev mm (pc 10000) (regs (pc 10000) (wz (GzqS.gzeof_m g)) b1 b2 b3 b4 b5 b6 a7 (wz result) (wz (gz_err g)))) ->
  ev m (pc 9952) (regs ra (wz result) a1 a2 a3 a4 a5 a6 a7 rresult (wz (FB+272))).
Proof.
  intros state invariant positive valid selected pointed next.
  eapply start;[exact state|]. intros m1 opened before changed1.
  eapply (ErrorMessageAU.gzerror_value_call F FB R d s m1 c sv idx g p 272);try solve [eassumption|exact slot_ok|reflexivity].
  intros m2 y0 y1 y2 y3 y4 y5 y6 message width slot2 pres2 changed2.
  replace (ret_pc _) with (pc 9980) by (apply bv_eq;vm_compute;reflexivity).
  eapply end_error;[exact width|exact slot2|]. intros m3 (fp & mem & frame & fake) pres3 changed3.
  eapply (EofCallAU.eof_call_frame F FB R d s m3 c sv idx g p);try eassumption.
  intros z1 z2 z3 mm final pres4 eof changed4.
  replace (ret_pc _) with (pc 10000) by (apply bv_eq;vm_compute;reflexivity).
  apply next;try eassumption.
  - eapply ASpPresSAU.presFA_trans;[exact before|].
    eapply ASpPresSAU.presFA_trans;[exact pres2|].
    eapply ASpPresSAU.presFA_trans;eassumption.
  - eapply munch_trans;[exact changed1|].
    eapply munch_trans;[widen changed2|].
    eapply munch_trans;[exact changed3|widen changed4].
Qed.
End Diagnostics.
