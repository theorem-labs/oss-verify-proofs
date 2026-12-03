(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells Tac Image Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackShadowA CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Definition shadow (tag : Z) := map (Z_to_bv 8) (repeat tag 14 ++ repeat (-14) 4 ++ repeat tag 6).
Lemma shadow_cells tag : map C1 (shadow tag) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackShadowA.shadow_cells tag.
Proof. reflexivity. Qed.
Lemma slot_size : LK.slot_okA 544 192 68 24.
Proof. vm_compute; intuition congruence. Qed.

Section Frame.
Context {rc : runConstT}.
Definition frame F fb R d s m c sv cells tag :=
  LK.arm_slotA LR HP AI F fb R d s m c sv 544 68 cells (shadow tag).

Lemma open_frame F fb R d s m c sv :
  fpA F R -> MemInvAc LR HP AI (arm_ctxA F fb) R d s m c ->
  (exists lo mid, dframeA F fb lo mid sv m) -> dfkA fb m ->
  exists bytes, length bytes = 192%nat /\ frame F fb R d s m c sv [CB 192 bytes] (-8).
Proof. intros footprint inv stack fake. exact (LK.arm_slot_openA LR HP AI F fb R d s m c sv 544 192 68 24 slot_size footprint inv stack fake). Qed.

Lemma change_tags F fb R d s m m1 c sv cells before after :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) -> length sv = 13%nat ->
  Z.of_nat (cells_size cells) = 192 -> frame F fb R d s m c sv cells before ->
  munch [(shadow_of fb+68,shadow_of fb+92)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
  rw_cells psegsAUS m1 (shadow_of fb+68) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackShadowA.shadow_cells after) ->
  frame F fb R d s m1 c sv cells after /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m1.
Proof.
  intros ctx top block len size slot keep mono inv tags.
  pose proof slot as (_ & memory & _).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c memory) as aligned.
  eapply (LK.arm_slot_shA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
       ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
       ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
       F fb R d s m m1 c sv 544 68 cells (shadow before) (shadow after)); try eassumption.
  all: try solve [change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)); exact block].
  - rewrite size. exact slot_size.
  - replace (shadow_of fb+68+Z.of_nat (length (shadow before))) with (shadow_of fb+92) by (change (length (shadow before)) with 24%nat; lia). exact keep.
  - reflexivity.
Qed.

Lemma close_frame F fb R d s m c sv cells :
  Z.of_nat (cells_size cells) = 192 -> frame F fb R d s m c sv cells (-8) ->
  fpA F R /\ MemInvAc LR HP AI (arm_ctxA F fb) R d s m c /\ (exists lo mid, dframeA F fb lo mid sv m) /\ dfkA fb m.
Proof.
  intros sz slot. eapply (LK.arm_slot_closeA LR HP AI F fb R d s m c sv 544 68 cells 24); [rewrite sz; exact slot_size|exact slot].
Qed.

Section Scope.
Variables (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word).
Variables (fr : bvmap 5 word) (fc : bv 32) (F : actxA) (fb : Z).
Variables (R : footprint) (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (s : PStateA) (c : vmc) (sv : list word) (cl : list cell).
Hypotheses (ctx : actx_okA F) (top : ac_sp F = ac_s1 F + SAU_DS_FRAME)
   (block : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024))
   (len : length sv = 13%nat) (size : Z.of_nat (cells_size cl) = 192).
Local Definition point off x10 m :=
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 fb) (Z_to_bv 64 (shadow_of fb))
        x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
     fr (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+off)) fc None m (seg_rom psegsAUS).

Local Lemma region m tag : frame F fb R d s m c sv cl tag ->
  0 <= shadow_of fb /\ shadow_of fb + 92 <= 2^47 /\ mem_inv psegsAUS m /\
  rw_cells psegsAUS m (shadow_of fb+68) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackShadowA.shadow_cells tag) /\
  rng R (shadow_of fb + 68) 24.
Proof.
  intro slot. destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (fp & memory & inv & _ & _ & tags).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 544 192 68 24 slot_size fp memory) as [_ room].
  pose proof (LK.arm_slot_numA fb block) as (low & high & shlow & _).
  split; [lia|]. split; [change (Z.shiftr fb 3 + 2147450880 + 92 <= 2^47); rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia|].
  exact (conj inv (conj tags room)).
Qed.

Lemma unpoison m x10 (Q : machine_state -> Prop) : frame F fb R d s m c sv cl (-8) ->
  (forall m', frame F fb R d s m' c sv cl 0 ->
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m' -> munch [(shadow_of fb+68,shadow_of fb+92)] m m' ->
    evtF psegsAUS R Q (point 0x139c x10 m')) ->
  evtF psegsAUS R Q (point 0x134c x10 m).
Proof.
  intros slot next. destruct (region m (-8) slot) as (low & high & inv & tags & room).
  unfold point. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackShadowA.open_locals; try eassumption.
  intros m1 keep mono inv1 tags1. destruct (change_tags F fb R d s m m1 c sv cl (-8) 0 ctx top block len size slot keep mono inv1 tags1) as [updated preserved].
  exact (next m1 updated preserved keep).
Qed.

Lemma poison m x10 (Q : machine_state -> Prop) : frame F fb R d s m c sv cl 0 ->
  (forall m', fpA F R -> MemInvAc LR HP AI (arm_ctxA F fb) R d s m' c ->
    (exists lo mid, dframeA F fb lo mid sv m') -> dfkA fb m' ->
    presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m' -> munch [(shadow_of fb+68,shadow_of fb+92)] m m' ->
    evtF psegsAUS R Q (point 0x3c1c (Z_to_bv 64 (-8)) m')) ->
  evtF psegsAUS R Q (point 0x3e24 x10 m).
Proof.
  intros slot next. destruct (region m 0 slot) as (low & high & inv & tags & room).
  unfold point. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateBackShadowA.close_locals; try eassumption.
  intros m1 keep mono inv1 tags1. destruct (change_tags F fb R d s m m1 c sv cl 0 (-8) ctx top block len size slot keep mono inv1 tags1) as [updated preserved].
  destruct (close_frame F fb R d s m1 c sv cl size updated) as (fp & memory & stack & fk).
  exact (next m1 fp memory stack fk preserved keep).
Qed.
End Scope.
End Frame.
