(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU GzipPrintfErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ZBridge Arr FP RunConst Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA SAUSpFrame RTlsA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSettingsErrorWalkAU DriverAstrSlotAU GzErrorCallAU DriverAstrSettingsNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module W := GzipSettingsErrorWalkAU.
Module Slot := DriverAstrSlotAU.

Section Error.
  Context {rc : runConstT}.

  Definition post F FB R d s m c sv pv r g level strategy rcw s7 s8 s10 s11 ms : Prop :=
    exists lo' mid',
    exists (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) FR fc m',
      ms = MS (arm_regsSAU F FB rcw (wz W.note_return) (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz (V_A F)) (wz W.format_address) level strategy (wz r) (wz (GzStateS.gz_err g))
        a6 a7 (wz pv) s7 s8 (wz r) s10 s11 t3 t4 t5 t6)
        FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS) /\
      frm0 fc /\ DriverAstrSettingsNoteAU.state F FB R d s m' c lo' mid' sv /\
      -2^31 <= GzStateS.gz_err g < 2^31 /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.

  Theorem driver_error F FB R d s m c lo mid sv slot hn pv r g
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 level strategy s9 s10  t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> length sv = 13%nat ->
    DriverAstrSettingsNoteAU.state F FB R d s m c lo mid sv ->
    dinv d -> frm0 fc -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 < pv ->
    ExecF.evtF psegsAUS R
      (post F FB R d s m c sv pv r g level strategy (wz (FB + 288)) level strategy s10 (wz (V_A F)))
      (MS (arm_regsSAU F FB (wz (FB + 288)) ra (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 (wz pv) level strategy s9 s10 (wz (V_A F)) t3 t4 t5 t6)
        FR (wz W.params_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK SP BK LS (FP & MC & DF & FK) DI FRM LIM HANDLE PW PV.
    pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c MC) as F64.
    assert (F8 : FB mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    assert (bounds : ArmLocalKitSA.slot_okA 288 4 36 1) by
      (unfold ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; lia).
    pose proof (ArmLocalKitSA.arm_slot_numA FB BK) as (FL & FH & SL & SH).
    assert (IMG : 0 <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (Slot.open_slot F FB R d s c sv 288 bounds m FP MC
      (ex_intro _ lo (ex_intro _ mid DF)) FK) as (initial_shadow & initial_word & slot0).
    pose (slot_cells := Slot.cells F FB R d s c sv 288 bounds).
    pose (shadow := Slot.shadow F FB R d s c sv 288 OK SP BK F64 LS bounds).
    pose (store := Slot.store_preserves_frame F FB R d s c sv 288 OK SP BK F64 LS bounds).
    destruct (slot_cells _ _ _ slot0) as (MI0 & SC0 & WC0 & SR0 & WR0).
    unfold arm_regsSAU. eapply (W.open_shadow _ R (shadow_of FB) initial_shadow m FR fc).
    - lia.
    - lia.
    - exact MI0.
    - exact SC0.
    - exact SR0.
    - intros m1 MU1 WM1 MI1 SC1.
      replace (shadow_of FB + 37) with (shadow_of FB + 36 + 1) in MU1 by lia.
      destruct (shadow m m1 initial_shadow (Z_to_bv 8 4) initial_word slot0 MU1 WM1 MI1 SC1)
        as (slot1 & keep1).
      destruct (slot_cells _ _ _ slot1) as (_ & _ & WC1 & _ & _).
      eapply (W.zero_slot _ R FB initial_word m1 FR fc).
      + lia.
      + lia.
      + exact F8.
      + exact MI1.
      + exact WC1.
      + exact WR0.
      + intros m2 MU2 WM2 MI2 WC2.
        replace (FB + 292) with (FB + 288 + 4) in MU2 by lia.
        destruct (store m1 m2 (Z_to_bv 8 4) initial_word (wz 0) slot1 MU2 WM2 MI2 WC2) as (slot2 & keep2).
        destruct (proj1 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) slot2) as [ordinary buffer].
        eapply (GzipPrintfErrorCallAU.gzerror_call F FB R d s m2 c sv slot g pv 288).
        all: try assumption.
        * rewrite HANDLE. reflexivity.
        * reflexivity.
        * intros m3 b0 b1 b2 b3 b4 b5 b6 signed after keep3 preserve.
          pose proof (proj2 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (conj after (preserve buffer))) as slot3.
          assert (ret : ret_pc (wz W.error_return) = wz W.error_return)
            by (apply bv_eq; vm_compute; reflexivity).
          rewrite ret.
          destruct (slot_cells _ _ _ slot3) as (MI3 & SC3 & WC3 & SR3 & WR3).
          eapply (W.load_error _ R (V_A F) FB (shadow_of FB) (GzStateS.gz_err g) (Z_to_bv 8 4) m3 FR fc).
          -- exact signed.
          -- lia.
          -- lia.
          -- exact F8.
          -- lia.
          -- lia.
          -- exact MI3.
          -- exact WC3.
          -- exact SC3.
          -- exact WR3.
          -- exact SR3.
          -- intros m4 MU4 WM4 MI4 SC4.
             replace (shadow_of FB + 37) with (shadow_of FB + 36 + 1) in MU4 by lia.
             destruct (shadow m3 m4 (Z_to_bv 8 4) (Z_to_bv 8 (-8)) (wz (GzStateS.gz_err g))
               slot3 MU4 WM4 MI4 SC4) as (slot4 & keep4).
             destruct (Slot.close_slot F FB R d s c sv 288 bounds m4 _ eq_refl slot4)
               as (FP4 & MC4 & (lo' & mid' & DF4) & FK4).
             apply ExecF.evtF_done. unfold post. exists lo', mid'. cbn beta.
             exists t0, t1, t2, b6, a7, t3, t4, t5, t6, FR, fc, m4.
             split; [reflexivity|]. split; [exact FRM|].
             split; [exact (conj FP4 (conj MC4 (conj DF4 FK4)))|]. split; [exact signed|].
             eapply ASpPresSAU.presFA_trans; [exact keep1|].
             eapply ASpPresSAU.presFA_trans; [exact keep2|].
             eapply ASpPresSAU.presFA_trans; [exact keep3|exact keep4].
  Qed.
End Error.
