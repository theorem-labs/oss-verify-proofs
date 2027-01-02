(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA7_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x1708)).
Definition SA7_RET_WD : Z := (addr! (AddrAUS.f_dsl_step + 0x1718)).
Definition SA7_SCOPE : Z := (addr! (AddrAUS.f_dsl_step + 0x1720)).
Definition SA7_RET_DGD : Z := (addr! (AddrAUS.f_dsl_step + 0x1740)).
Definition SA7_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x175c)).
Definition SA7_RET_REPORT : Z := (addr! (AddrAUS.f_dsl_step + 0x1784)).
Definition SA7_RC : Z := (addr! (AddrAUS.f_dsl_step + 0x1798)).
Definition SA7_OUT : Z := (addr! (AddrAUS.f_dsl_step + 0x179c)).
Definition SA7_FMT : Z := AddrAUS.d___str__60.        Definition SA7_STR_DICT : Z := AddrAUS.d___str__50.   Definition SA7_SC_DICT : Z := AddrAUS.d_sc_dict.       Lemma sa7_entry_arm : SA7_ENTRY = SAU_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

Ltac rn7A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA7Walk.
  Context {rc : runConstT}.

  Lemma sa7_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA7_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x27 x21 (wz (FB + 528)) x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x27 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA7_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 K. unfold SA7_ENTRY, SA7_RET_WD in *.
    do 4 zstep. exact K.
  Qed.

  Lemma sa7_s1a : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 72 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 66) [C1 sb] -> rng RNG (SFB + 66) 1 ->
    (forall m', munch [(SFB + 66, SFB + 67)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 66) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 4) x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA7_SCOPE) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA7_RET_WD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA7_RET_WD, SA7_SCOPE in *.
    pose proof (munch_refl [(SFB + 66, SFB + 67)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 2 zstep.
    rn7A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 66) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S1AGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa7_s1b : forall (Q : machine_state -> Prop) (RNG : footprint) (FB pv sdict : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= FB < 2^47 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 528) [C4 w] -> rng RNG (FB + 528) 4 ->
    rw_cells psegsAUS m SA7_SC_DICT [C8 (wz sdict)] -> rng RNG SA7_SC_DICT 8 ->
    (forall m', pv = 0 -> rw_cells psegsAUS m' (FB + 528) [C4 (wz 0)] -> munch [(FB + 528, FB + 532)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) (wz (FB + 528)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA7_OUT) fc None m' (seg_rom psegsAUS))) ->
    (forall m', pv <> 0 -> rw_cells psegsAUS m' (FB + 528) [C4 (wz 0)] -> munch [(FB + 528, FB + 532)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA7_RET_DGD) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz sdict) (wz (FB + 528)) x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_inflateGetDictionary) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz (FB + 528)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA7_SCOPE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 PVR SDR MI C RC SD RS KS KC.
    unfold SA7_SCOPE, SA7_OUT, SA7_RET_DGD, SA7_SC_DICT in *.
    pose proof (munch_refl [(FB + 528, FB + 532)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_t B0. try clear B0.
      rn7A m.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 528) _ |- _ => rename H into C1 end | idtac "noC"] end.
      first [eapply (KS _); [reflexivity| exact C1| exact MU1| exact WM1| exact MI1]
            | idtac "S1BZGOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f B0. try clear B0.
      zstep. zstep. zstep. brF_f B1. try clear B1.
      zstep. zstep.
      rn7A m.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 528) _ |- _ => rename H into C1 end | idtac "noC"] end.
      first [eapply (KC _); [exact PNZ| exact C1| exact MU1| exact WM1| exact MI1]
            | idtac "S1BCGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  Lemma sa7_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA rcz dlen : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= FB < 2^47 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 528) [C4 (wz dlen)] -> rng RNG (FB + 528) 4 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA7_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA7_FMT) (wz rcz) (wz dlen) x14 x15 x16 x17
                              x18 x19 x27 (wz rcz) (wz (FB + 528)) x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x27 x21 (wz (FB + 528)) x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA7_RET_DGD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 RC DL MI C RS K. unfold SA7_RET_DGD, SA7_RET_NOTE, SA7_FMT in *.
    zstep. first [rewrite (sx32_small dlen) by lia | idtac].
    do 6 zstep. exact K.
  Qed.

  Lemma sa7_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA rcz dlen sdict : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= FB < 2^47 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 528) [C4 (wz dlen)] -> rng RNG (FB + 528) 4 ->
    rw_cells psegsAUS m SA7_SC_DICT [C8 (wz sdict)] -> rng RNG SA7_SC_DICT 8 ->
    (~ (rcz = 0 /\ dlen <= 32768) ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                                 (wz (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17
                                 x18 x19 x27 (wz rcz) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz SA7_RC) fc None m (seg_rom psegsAUS))) ->
    (rcz = 0 -> dlen <= 32768 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA7_RET_REPORT) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA7_STR_DICT) (wz 0) (wz sdict)
                                 (wz dlen) x15 x16 x17
                                 x18 x19 x27 (wz rcz) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x27 (wz rcz) (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA7_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 RC DL SDR MI C RS SD RSD KF KR.
    unfold SA7_RET_NOTE, SA7_RC, SA7_RET_REPORT, SA7_STR_DICT, SA7_SC_DICT in *.
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B0. try clear B0.
      zstep. first [rewrite (sx32_small dlen) by lia | idtac]. zstep. zstep.
      destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
      + brF_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
      + brF_f B1. try clear B1.
        do 6 zstep. apply KR; [reflexivity| exact LE].
    - brF_t B0. all: try clear B0.
      replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
      rewrite !MState.Z_to_bv_bv_unsigned in KF.
      apply KF. lia.
  Qed.

  Lemma sa7_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA dlen sdict : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrAUS.img_hi <= FB < 2^47 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (FB + 528) [C4 (wz dlen)] -> rng RNG (FB + 528) 4 ->
    rw_cells psegsAUS m SA7_SC_DICT [C8 (wz sdict)] -> rng RNG SA7_SC_DICT 8 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA7_RC) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 1) (wz sdict) (wz dlen) x14 x15 x16 x17
                              x18 x19 x27 x21 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_keep) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x27 x21 (wz (FB + 528)) (wz (SA7_SC_DICT + (-1136))) x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA7_RET_REPORT) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros FB0 DL SDR MI C RS SD RSD K.
    unfold SA7_RET_REPORT, SA7_RC, SA7_SC_DICT in *.
    zstep. zstep.
    first [replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen)
             by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity) | idtac].
    zstep. zstep. zstep. exact K.
  Qed.

  Lemma sa7_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA7_OUT) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA7_RC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC K. unfold SA7_RC, SA7_OUT in *.
    zstep.
    lazymatch goal with |- context [Z.b2z (0 <? ?e)] =>
      replace (Z.b2z (0 <? e)) with (if rcz =? 0 then 0 else 1); [exact K|];
      destruct (Z.eqb_spec rcz 0) as [EZ|NE];
      [ subst rcz; vm_compute; reflexivity
      | destruct (Z.ltb_spec 0 e); [reflexivity| exfalso; Z.div_mod_to_equations; lia] ]
    end.
  Qed.

  Lemma sa7_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 72 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 66) [C1 sb] -> rng RNG (SFB + 66) 1 ->
    (forall m' (y10 : word), munch [(SFB + 66, SFB + 67)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 66) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA7_OUT) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA7_OUT, SAU_DEPI in *.
    pose proof (munch_refl [(SFB + 66, SFB + 67)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zstep.
    first [replace (wz (-8)) with (wz (2 ^ 64 - 8)) by (apply bv_eq; reflexivity) | idtac].
    zstep. zstep.
    rn7A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 66) _ |- _ => rename H into C1 end | idtac "noC"] end.
    lazymatch type of C1 with rw_cells _ _ _ [Cells.C1 (Z_to_bv 8 ?v)] =>
      replace (Z_to_bv 8 v) with (Z_to_bv 8 (-8)) in C1 by (apply bv_eq; reflexivity) end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S6GOAL"; match type of C1 with ?T => idtac "C1:" T end; fail 1].
  Qed.
End SA7Walk.
