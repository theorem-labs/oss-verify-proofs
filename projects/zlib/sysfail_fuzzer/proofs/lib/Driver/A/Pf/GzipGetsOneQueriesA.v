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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ErrnoSlotA GzErrorCallA EofCallA ErrorMessageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk SA_A43_walkq SA_A39_close3io GzipGetsOneCallA GzipGetsOneSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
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
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Walk := SA_A43_walkq.
#[local] Abbreviation io := AddrAS.d_sc_io.
Section Queries.
Context {rc:runConstT}.
Lemma slot_ok : LK.slot_okA 208 4 (208/8) 1.
Proof. unfold LK.slot_okA,SA_DS_LOC,SA_DS_FKN;cbn;lia. Qed.
Definition changes F FB := [(FB+208,FB+212);(sh FB+26,sh FB+27);(ac_s1 F-16,ac_s1 F)].
Local Ltac widen writes :=
  eapply munch_weaken;[|exact writes];intros ptr away;unfold changes in away;cbv [outside] in away |- *;clear -away;intuition lia.
Lemma keep_byte W m mx : rw_cells image m io [C1 (Z_to_bv 8 0)] -> munch W m mx ->
  outside W io -> sbufs_cellsA mx -> rw_cells image mx io [C1 (Z_to_bv 8 0)].
Proof.
  intros ((shape & data) & _) writes apart ((old & raw) & _).
  destruct (GzipGetsOneCallA.first_byte _ _ raw) as (b & _ & writable).
  split;[split;[exact shape|]|exact writable]. eapply ShadowKitA.bytes_at_munch;[exact data|exact writes|].
  intros i inside. change (i<1)%nat in inside. replace i with O by lia. replace (io+Z.of_nat 0) with io by lia. exact apart.
Qed.

Lemma away {F FB} : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  forall a, io<=a<io+32768 -> outside (changes F FB) a.
Proof.
  intros ok top block a bounds. pose proof (LK.arm_slot_numA FB block) as (fb_low & fb_end & sh_low & sh_end).
  pose proof (@ATOP_lo rc). pose proof ok as (_ & low & room & _).
  assert (image_end:io+32768<=AddrAS.img_hi) by exact SA_A39_close3io.scio_below_img39.
  unfold changes,ARM_STACK_A,SA_DS_FRAME in *. cbn [outside fst snd]. intuition lia.
Qed.

Theorem query resv F FB R d s m c sv idx g p len q (Q:machine_state->Prop) ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> dinv d -> Op.gzslot43 d c idx g p ->
  (gz_mode g=GZ_READ \/ gz_mode g=GZ_WRITE) -> 0<=q<2^64 ->
  (forall mm b1 b2 b3 b4 b5 b6, Op.st43c lr hp AI F FB R d s mm c sv -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mm ->
    munch (changes F FB) m mm -> -2^31<=GzqS.gz_errnum g<2^31 -> -2^31<=GzqS.gzeof_m g<2^31 ->
    ExecF.evtF image R Q (MS (arm_regsSA F FB (wz q) (wz W.SA43_RET_EOF) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (GzqS.gzeof_m g)) b1 b2 b3 b4 b5 b6 a7
      (wz p) (wz (GzqS.gz_errnum g)) (wz len) (wz (if q=?0 then 1 else 0)) s10 s11 t3 t4 t5 t6) fr (wz W.SA43_RET_EOF) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz q) a1 a2 a3 a4 a5 a6 a7
     (wz p) (wz (FB+208)) (wz len) s9 s10 s11 t3 t4 t5 t6) fr (wz W.SA43_RET_GETS) fc None m (seg_rom image)).
Proof.
  intros (ok & top & block & saved & _) (fp & mem & frame & fake) inv (positive & index & selected & pointer) mode range next.
  assert (aligned:FB mod 64=0) by (eapply FrameAlignment.A.arm_frame_aligned;exact mem).
  pose proof (LK.arm_slot_numA FB block) as (fb_low & fb_end & sh_low & sh_end). assert (il:0<=AddrAS.img_hi) by (vm_compute;discriminate).
  assert (mod4:(FB+208) mod 4=0) by (Z.div_mod_to_equations;lia).
  destruct (E.open_slot F FB R d s c sv 208 slot_ok m fp mem frame fake) as (sb & w & opened).
  destruct (E.cells F FB R d s c sv 208 slot_ok m sb w opened) as (valid & shadow & local & rs & rl).
  unfold arm_regsSA. eapply (Walk.sa43_q1 _ R (sh FB) q sb m);try solve [eassumption|lia|split;apply Z.leb_le || apply Z.ltb_lt;reflexivity].
  intros m1 mu1 wm1 inv1 sh1. replace (sh FB+27) with (sh FB+26+1) in mu1 by lia.
  destruct (E.shadow F FB R d s c sv 208 ok top block aligned saved slot_ok m m1 sb (Z_to_bv 8 4) w opened mu1 wm1 inv1 sh1) as (slot1 & before1).
  destruct (E.cells F FB R d s c sv 208 slot_ok m1 _ w slot1) as (_ & _ & word1 & _).
  eapply (Walk.sa43_q2 _ R (FB+208) w (wz p) m1);try solve [eassumption|lia].
  intros m2 mu2 wm2 inv2 word2.
  destruct (E.store_preserves_frame F FB R d s c sv 208 ok top block aligned saved slot_ok m1 m2 _ w (wz 0) slot1 mu2 wm2 inv2 word2) as (slot2 & before2).
  eapply (ErrorMessageA.gzerror_value_call F FB R d s m2 c sv idx g p 208);try solve [eassumption|exact slot_ok|lia|reflexivity].
  intros m3 value y1 y2 y3 y4 y5 y6 msg width slot3 before3 mu3.
  replace (ret_pc _) with (wz W.SA43_RET_ERR) by (apply bv_eq;vm_compute;reflexivity).
  destruct (E.cells F FB R d s c sv 208 slot_ok m3 _ _ slot3) as (inv3 & sh3 & word3 & rs3 & rl3).
  eapply (Walk.sa43_q3 _ R (FB+208) (sh FB) (gz_err g) (Z_to_bv 8 4) (wz p) m3);try solve [eassumption|lia].
  intros m4 mu4 wm4 inv4 sh4. replace (sh FB+27) with (sh FB+26+1) in mu4 by lia.
  destruct (E.shadow F FB R d s c sv 208 ok top block aligned saved slot_ok m3 m4 _ (Z_to_bv 8 (-8)) (wz (gz_err g)) slot3 mu4 wm4 inv4 sh4) as (slot4 & before4).
  destruct (E.close_slot F FB R d s c sv 208 slot_ok m4 _ eq_refl slot4) as (fp4 & mem4 & frame4 & fake4).
  eapply (EofCallA.eof_call_frame F FB R d s m4 c sv idx g p);try solve [eassumption|lia].
  intros z1 z2 z3 mm state before5 eof mu5.
  replace (ret_pc _) with (wz W.SA43_RET_EOF) by (apply bv_eq;vm_compute;reflexivity).
  assert (valid_mode:GzqS.gz_valid g=true) by (unfold GzqS.gz_valid;destruct mode as [->| ->];reflexivity).
  unfold GzqS.gz_errnum in next;rewrite valid_mode in next. apply next;try assumption.
  - eapply ASpPresSA.presFA_trans;[exact before1|]. eapply ASpPresSA.presFA_trans;[exact before2|].
    eapply ASpPresSA.presFA_trans;[exact before3|]. eapply ASpPresSA.presFA_trans;eassumption.
  - eapply munch_trans;[widen mu1|]. eapply munch_trans;[widen mu2|].
      eapply munch_trans;[widen mu3|]. eapply munch_trans;[widen mu4|widen mu5].
Qed.

Theorem run resv F FB R d s m c sv idx g p (Q:machine_state->Prop) ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv -> dinv d -> Op.gzslot43 d c idx g p ->
  gz_mode g=GZ_READ -> rw_cells image m io [C1 (Z_to_bv 8 0)] ->
  (forall mm b1 b2 b3 b4 b5 b6, Op.st43c lr hp AI F FB R d s mm c sv -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m mm ->
    rw_cells image mm io [C1 (Z_to_bv 8 0)] -> -2^31<=GzqS.gz_errnum g<2^31 -> -2^31<=GzqS.gzeof_m g<2^31 ->
    ExecF.evtF image R Q (MS (arm_regsSA F FB (wz io) (wz W.SA43_RET_EOF) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (GzqS.gzeof_m g)) b1 b2 b3 b4 b5 b6 a7
      (wz p) (wz (GzqS.gz_errnum g)) (wz 1) (wz 0) s10 s11 t3 t4 t5 t6) fr (wz W.SA43_RET_EOF) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz io) a1 a2 a3 a4 a5 a6 a7
     (wz p) (wz (FB+208)) (wz 1) s9 s10 s11 t3 t4 t5 t6) fr (wz W.SA43_RET_GETS) fc None m (seg_rom image)).
Proof.
  intros ctx state inv slot mode zero next. eapply (query resv F FB R d s m c sv idx g p 1 io);
    first [exact ctx|exact state|exact inv|exact slot|now left|split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|idtac].
  intros mm b1 b2 b3 b4 b5 b6 state' kept mu err eof. apply next;try assumption.
  eapply (keep_byte (changes F FB) m mm zero mu).
  - destruct ctx as (ok & top & block & _). eapply away;[exact ok|exact top|exact block|lia].
  - destruct state' as (_ & (la & lb & er & opened) & _). unfold A_minvA.MemInvAo in opened;tauto.
Qed.
End Queries.
