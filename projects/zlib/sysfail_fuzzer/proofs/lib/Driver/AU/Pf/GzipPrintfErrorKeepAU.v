(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA SAUSpFrame RTlsA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfErrorWalkAU ErrnoSlotAU GzErrorCallAU GzipPrintfNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfErrorCallAU GzipPrintfPreservationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module W := GzipPrintfErrorWalkAU.
Module Slot := ErrnoSlotAU.

Section Error.
  Context {rc : runConstT}.

  Definition post F FB R d s m c sv pv r g class width rcw s7 s8 s10 s11 ms : Prop :=
    exists lo' mid',
    exists (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) FR fc m',
      ms = MS (arm_regsSAU F FB rcw (wz W.SA48_RET_NOTE) (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz (V_A F)) (wz W.SA48_NFMT) class width (wz r) (wz (GzStateS.gz_err g))
        a6 a7 (wz pv) s7 s8 (wz r) s10 s11 t3 t4 t5 t6)
        FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS) /\
      frm0 fc /\ GzipPrintfNoteAU.state F FB R d s m' c lo' mid' sv /\
      -2^31 <= GzStateS.gz_err g < 2^31 /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ (KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m').

  Theorem driver_error F FB R d s m c lo mid sv slot hn pv r g
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 class width s9 s10  t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> length sv = 13%nat ->
    GzipPrintfNoteAU.state F FB R d s m c lo mid sv ->
    dinv d -> frm0 fc -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 < pv ->
    ExecF.evtF psegsAUS R
      (post F FB R d s m c sv pv r g class width class width (wz (FB + 128)) s10 (wz (V_A F)))
      (MS (arm_regsSAU F FB class ra (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 (wz pv) width (wz (FB + 128)) s9 s10 (wz (V_A F)) t3 t4 t5 t6)
        FR (wz W.SA48_RET_PF) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK SP BK LS (FP & MC & DF & FK) DI FRM LIM HANDLE PW PV.
    pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c MC) as F64.
    assert (F8 : FB mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    assert (bounds : ArmLocalKitSA.slot_okA 128 4 16 1) by
      (unfold ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; lia).
    pose proof (ArmLocalKitSA.arm_slot_numA FB BK) as (FL & FH & SL & SH).
    assert (IMG : 0 <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (Slot.open_slot F FB R d s c sv 128 bounds m FP MC
      (ex_intro _ lo (ex_intro _ mid DF)) FK) as (initial_shadow & initial_word & slot0).
    pose (slot_cells := Slot.cells F FB R d s c sv 128 bounds).
    pose (shadow := Slot.shadow F FB R d s c sv 128 OK SP BK F64 LS bounds).
    pose (store := Slot.store_preserves_frame F FB R d s c sv 128 OK SP BK F64 LS bounds).
    destruct (slot_cells _ _ _ slot0) as (MI0 & SC0 & WC0 & SR0 & WR0).
    unfold arm_regsSAU. eapply (W.sa48_err1 _ R (shadow_of FB) initial_shadow m FR fc).
    - lia.
    - lia.
    - exact MI0.
    - exact SC0.
    - exact SR0.
    - intros m1 MU1 WM1 MI1 SC1.
      replace (shadow_of FB + 17) with (shadow_of FB + 16 + 1) in MU1 by lia.
      destruct (shadow m m1 initial_shadow (Z_to_bv 8 4) initial_word slot0 MU1 WM1 MI1 SC1)
        as (slot1 & keep1).
      destruct (slot_cells _ _ _ slot1) as (_ & _ & WC1 & _ & _).
      eapply (W.sa48_err2 _ R FB initial_word m1 FR fc).
      + lia.
      + lia.
      + exact F8.
      + exact MI1.
      + exact WC1.
      + exact WR0.
      + intros m2 MU2 WM2 MI2 WC2.
        replace (FB + 132) with (FB + 128 + 4) in MU2 by lia.
        destruct (store m1 m2 (Z_to_bv 8 4) initial_word (wz 0) slot1 MU2 WM2 MI2 WC2) as (slot2 & keep2).
        eapply (GzipPrintfErrorCallAU.gzerror_call F FB R d s m2 c sv slot g pv 128).
        all: try assumption.
        * rewrite HANDLE. reflexivity.
        * reflexivity.
        * intros m3 b0 b1 b2 b3 b4 b5 b6 signed slot3 keep3 buffer3.
          assert (ret : ret_pc (wz W.SA48_RET_GZERR) = wz W.SA48_RET_GZERR)
            by (apply bv_eq; vm_compute; reflexivity).
          rewrite ret.
          destruct (slot_cells _ _ _ slot3) as (MI3 & SC3 & WC3 & SR3 & WR3).
          eapply (W.sa48_note _ R (V_A F) FB (shadow_of FB) (GzStateS.gz_err g) (Z_to_bv 8 4) m3 FR fc).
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
             replace (shadow_of FB + 17) with (shadow_of FB + 16 + 1) in MU4 by lia.
             destruct (shadow m3 m4 (Z_to_bv 8 4) (Z_to_bv 8 (-8)) (wz (GzStateS.gz_err g))
               slot3 MU4 WM4 MI4 SC4) as (slot4 & keep4).
             destruct (Slot.close_slot F FB R d s c sv 128 bounds m4 _ eq_refl slot4)
               as (FP4 & MC4 & (lo' & mid' & DF4) & FK4).
             apply ExecF.evtF_done. unfold post. exists lo', mid'. cbn beta.
             exists t0, t1, t2, b6, a7, t3, t4, t5, t6, FR, fc, m4.
             split; [reflexivity|]. split; [exact FRM|].
             split; [exact (conj FP4 (conj MC4 (conj DF4 FK4)))|]. split; [exact signed|].
             split.
             2: {
               intros buffer.
               pose proof (GzipPrintfPreservationAU.slot_bounds FB BK) as (frame & shadow_bound).
               unfold GzipPrintfPreservationAU.end_address in *.
               eapply GzipPrintfPreservationAU.outside_writes; [exact MU4|exact WM4|cbn [disjoint_from fst snd]; intuition lia|].
               apply buffer3.
               eapply GzipPrintfPreservationAU.outside_writes; [exact MU2|exact WM2|cbn [disjoint_from fst snd]; intuition lia|].
               eapply GzipPrintfPreservationAU.outside_writes; [exact MU1|exact WM1|cbn [disjoint_from fst snd]; intuition lia|exact buffer]. }
             eapply ASpPresSAU.presFA_trans; [exact keep1|].
             eapply ASpPresSAU.presFA_trans; [exact keep2|].
             eapply ASpPresSAU.presFA_trans; [exact keep3|exact keep4].
  Qed.
End Error.
