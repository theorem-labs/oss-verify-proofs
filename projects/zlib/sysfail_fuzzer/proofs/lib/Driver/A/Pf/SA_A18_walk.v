(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkitz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkitp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Section SA18Walk.
  Context {rc : runConstT}.
Ltac rn18A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac]
  end.
  Lemma sa18_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_WI) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_inf) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA18_ENTRY, SA18_RET_WI in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 zstep.
    rn18A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (S1 + 112) _ |- _ => rename H into C1 end | idtac] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1] | dbgP "S0GOAL"; fail 1].
  Qed.
  Lemma sa18_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_ZA1) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 80) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_WI) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold SA18_RET_WI, SA18_RET_ZA1, SA_DEPI in *.
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zstep. first [exact (KS0 eq_refl) | dbgP "S1GOAL0"; fail 1].
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. zstep. first [exact (KC PNZ) | dbgP "S1GOAL1"; fail 1].
  Qed.
  Lemma sa18_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (hb : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hb < 2^64 ->
    (hb = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz hb) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (hb <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_U1) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz hb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz hb) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_ZA1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros HBR KS0 KC.
    unfold SA18_RET_ZA1, SA18_RET_U1, SA_DEPI in *.
    zstep.
    destruct (Z.eq_dec hb 0) as [HZ|HNZ].
    - subst hb. brF_f B0. try clear B0. zstep. first [exact (KS0 eq_refl) | dbgP "S2GOAL0"; fail 1].
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. first [exact (KC HNZ) | dbgP "S2GOAL1"; fail 1].
  Qed.
  Lemma sa18_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_EJ) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_ZE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA18_RET_ZE, SA18_EJ in *.
    zstep. first [exact K | dbgP "S6GOAL"; fail 1].
  Qed.
  Lemma sa18_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x10 x27 x28 x29 x30 x31)
                         FR (wz SA18_CJ) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_ZN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA18_RET_ZN, SA18_CJ in *.
    zstep. zstep. first [exact K | dbgP "S8GOAL"; fail 1].
  Qed.
  Lemma sa18_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (cm : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= cm < 2^64 ->
    (cm = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (wz 0) x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 (wz cm) x26 x27 x28 x29 x30 x31)
                            FR (wz SA18_HJ) fc None m (seg_rom psegsAS))) ->
    (cm <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_ZC) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz cm) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 (wz cm) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz cm) x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_CJ) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros CMR K0 K1.
    unfold SA18_CJ, SA18_RET_ZC, SA18_HJ in *.
    zstep.
    destruct (Z.eq_dec cm 0) as [CZ|CNZ].
    - subst cm. brF_t B0. try clear B0. zstep. first [exact (K0 eq_refl) | dbgP "S9GOAL0"; fail 1].
    - brF_f B0. try clear B0.
      zstep. zstep. zstep. first [exact (K1 CNZ) | dbgP "S9GOAL1"; fail 1].
  Qed.
  Lemma sa18_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x10 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_HJ) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_ZC) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA18_RET_ZC, SA18_HJ in *.
    zstep. zstep. first [exact K | dbgP "S10GOAL"; fail 1].
  Qed.
  Lemma sa18_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (u1 : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= u1 < 65536 -> mem_inv psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall y11 y12 : word,
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_U2) x2 x3 x4 x5 x6 x7 x8 x9 x20 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz (u1 mod 257)) (wz 65535) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u1) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_U1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros U1R MI IMG K. unfold SA18_RET_U1, SA18_RET_U2 in *.
    first [imglit18 IMG | dbgP "S3IMG"; fail 1].
    first [zstep | dbgP "S3STEP1"; fail 1].
    first [pool18 m MI (-120) | dbgP "S3POOL"; fail 1].
    first [zstep | dbgP "S3STEP2"; fail 1].
    try wzreg18 11.

    first [do 7 zstep | dbgP "S3STEP9"; fail 1].

    first [md_reg16 24 u1 257 | dbgP "S3BF"; fail 1].
    first [do 2 zstep | dbgP "S3STEP11"; fail 1].
    first [apply K | dbgP "S3GOAL"; fail 1].
  Qed.
  Lemma sa18_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (u2 : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= u2 < 65536 -> mem_inv psegsAS m -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (y11 y12 : word) (k129 : Z), 2^64 <= 129 * k129 < 2^64 + 2^32 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_U3) x2 x3 x4 x5 x6 x7 x8 x9 x20 y11 y12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (u2 mod 129)) x22 x23 x24 (wz 65535) (wz k129) x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u2) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz 65535) x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_U2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros U2R MI IMG K. unfold SA18_RET_U2, SA18_RET_U3 in *.
    first [imglit18 IMG | dbgP "S4IMG"; fail 1].
    first [zstep | dbgP "S4STEP1"; fail 1].
    first [pool18 m MI (-180) | dbgP "S4POOL"; fail 1].
    first [zstep | dbgP "S4STEP2"; fail 1].
    try wzreg18 26.

    first [do 5 zstep | dbgP "S4STEP7"; fail 1].

    first [md_reg16 21 u2 129 | dbgP "S4BF"; fail 1].
    first [do 2 zstep | dbgP "S4STEP9"; fail 1].
    first [ refine (K _ _ _ _);
            first [ lia | split; [vm_compute; discriminate| vm_compute; reflexivity] ]
          | dbgP "S4GOAL"; fail 1 ].
  Qed.
  Lemma sa18_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (u3 em k129 : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x27 x28 x29 x30 x31 : word),
    0 <= u3 < 65536 -> 0 <= em < 2^64 -> 2^64 <= 129 * k129 < 2^64 + 2^32 ->
    (em = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz em) (wz u3) (wz (129 * (u3 / 129))) x27 x28 x29 x30 x31)
                            FR (wz SA18_EJ) fc None m (seg_rom psegsAS))) ->
    (em <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_ZE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz em) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz em) (wz u3) (wz (129 * (u3 / 129))) x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u3) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz em) (wz 65535) (wz k129) x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_U3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros U3R EMR HK K0 K1. unfold SA18_RET_U3, SA18_RET_ZE, SA18_EJ in *.
    pose proof (recip_range18 129 k129 ltac:(lia) HK) as KR.
    pose proof (mulhu_shr18 129 k129 u3 ltac:(lia) U3R HK) as MH.
    pose proof (mulhu_div18 129 k129 u3 ltac:(lia) U3R HK) as MD.
    assert (QR : 0 <= u3 / 129 <= 509) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
    first [zstep | dbgP "S5STEP1"; fail 1].
    first [reg16 25 u3 (fun x : Z => x) | dbgP "S5BF25"; fail 1].
    first [zstep | dbgP "S5STEP2"; fail 1].

    first [ rewrite MH | rewrite MD | dbgP "S5MULHU"; fail 1 ].
    first [do 2 zstep | dbgP "S5STEP4"; fail 1].

    first [reg16 26 u3 (fun x : Z => 129 * (x / 129)) | dbgP "S5BF26"; fail 1].
    zstep.
    destruct (Z.eq_dec em 0) as [EZ|ENZ].
    - subst em. brF_f B0. try clear B0.
      zstep. zstep. first [exact (K0 eq_refl) | dbgP "S5GOAL0"; fail 1].
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. first [exact (K1 ENZ) | dbgP "S5GOAL1"; fail 1].
  Qed.
Ltac rn18C m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac]
  end.
  Lemma sa18_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 nm u3 : Z) (pew w80 : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 80) [C8 w80] ->
    rng RNG (S1 + 80) 8 -> 0 <= u3 < 65536 -> 0 <= nm < 2^64 ->
    (nm = 0 -> forall m', munch [(S1 + 80, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 80) [C8 pew] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) pew x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz nm) x22 x23 x24 (wz (u3 mod 129)) (wz 0) x27 x28 x29 x30 x31)
                            FR (wz SA18_CJ) fc None m' (seg_rom psegsAS))) ->
    (nm <> 0 -> forall m', munch [(S1 + 80, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 80) [C8 pew] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_ZN) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz nm) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz nm) x22 x23 x24 (wz (u3 mod 129)) (wz (129 * (u3 / 129))) x27 x28 x29
                                 x30 x31)
                            FR (wz AddrAS.f_dsl_zalloc) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) pew x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz nm) x22 x23 x24 (wz u3) (wz (129 * (u3 / 129))) x27 x28 x29 x30 x31)
                         FR (wz SA18_EJ) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS U3R NMR K0 K1. unfold SA18_EJ, SA18_RET_ZN, SA18_CJ in *.
    pose proof (munch_refl [(S1 + 80, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    first [do 2 zstep | dbgP "S7STEP2"; fail 1].

    first [reg16 25 u3 (fun x : Z => x mod 129) | dbgP "S7BF"; fail 1].
    zstep.
    rn18C m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (S1 + 80) _ |- _ => rename H into C1 end | idtac] end.
    destruct (Z.eq_dec nm 0) as [NZ|NNZ].
    - subst nm. brF_t B0. try clear B0.
      zstep. first [eapply (K0 eq_refl); [exact MU1| exact WM1| exact MI1| exact C1] | dbgP "S7GOAL0"; fail 1].
    - brF_f B0. try clear B0.
      zstep. zstep. zstep.
      first [eapply (K1 NNZ); [exact MU1| exact WM1| exact MI1| exact C1] | dbgP "S7GOAL1"; fail 1].
  Qed.
  Lemma mask18A : forall M p v, M = 2^64 -> 0 <= p < 2^64 -> 0 <= v < 2^31 ->
    Z.land ((Z.b2z (p <? 1) + -1) mod M) v = max18A p v.
  Proof.
    intros M p v -> HP HV. unfold max18A.
    destruct (Z.eqb_spec p 0) as [->|NZ].
    - reflexivity.
    - replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
      replace ((0 + -1) mod 2^64) with (Z.ones 64) by reflexivity.
      rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
  Qed.
  Ltac mask18 :=
    repeat match goal with
           | |- context [Z.land ((Z.b2z (?p <? 1) + -1) mod ?M) ?v] => rewrite (mask18A M p v eq_refl) by lia
           end.
  Lemma nshz80_18 : forall hb, 0 <= hb -> hb mod 8 = 0 -> nshz hb 80 = 10%nat.
  Proof.
    intros hb H0 H8.
    first [ unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            replace ((hb + 80 - 1) / 8 - hb / 8 + 1) with 10 by (Z.div_mod_to_equations; lia); reflexivity
          | dbgP "NSHZ80"; unfold nshz; dbgP "NSHZ80U"; fail 1 ].
  Qed.
  Lemma sa18_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hb pe pn pc em nm cm : Z)
      (j24 j36 j40 j48 j56 j64 w72 : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x23 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 ->
    0 <= hb -> hb + 80 <= 2^64 -> hb mod 8 = 0 -> mem_inv psegsAS m ->
    0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^31 -> 0 <= nm < 2^31 -> 0 <= cm < 2^31 ->
    shz0 psegsAS m hb 80 -> 0 <= shadow_of hb -> shadow_of hb + 10 <= 2^64 ->
    (shadow_of hb + 10 <= hb \/ hb + 80 <= shadow_of hb) ->
    (shadow_of hb + 10 <= S1 \/ S1 + 120 <= shadow_of hb) ->
    (hb + 80 <= S1 \/ S1 + 120 <= hb) ->
    rw_cells psegsAS m (hb + 24) [C8 j24] -> rw_cells psegsAS m (hb + 36) [C4 j36] -> rw_cells psegsAS m (hb + 40) [C8 j40] ->
    rw_cells psegsAS m (hb + 48) [C4 j48] -> rw_cells psegsAS m (hb + 56) [C8 j56] -> rw_cells psegsAS m (hb + 64) [C4 j64] ->
    rw_cells psegsAS m (S1 + 72) [C8 w72] -> rw_cells psegsAS m (S1 + 80) [C8 (wz pe)] ->
    rng RNG hb 80 -> rng RNG (shadow_of hb) 10 -> rng RNG (S1 + 72) 16 ->
    (forall m', munch [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                       (hb + 56, hb + 64); (hb + 64, hb + 68); (S1 + 72, S1 + 80)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (hb + 24) [C8 (wz pe)] -> rw_cells psegsAS m' (hb + 36) [C4 (wz (max18A pe em))] ->
       rw_cells psegsAS m' (hb + 40) [C8 (wz pn)] -> rw_cells psegsAS m' (hb + 48) [C4 (wz (max18A pn nm))] ->
       rw_cells psegsAS m' (hb + 56) [C8 (wz pc)] -> rw_cells psegsAS m' (hb + 64) [C4 (wz (max18A pc cm))] ->
       rw_cells psegsAS m' (S1 + 72) [C8 (wz pn)] -> rw_cells psegsAS m' (S1 + 80) [C8 (wz pe)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_IGH) x2 x3 x4 x5 x6 x7 x8 (wz S1) x23 (wz hb) x12 (wz pe) (wz pc) x15 x16 x17
                                 x18 x19 x20 (wz nm) (wz hb) (wz pc) (wz (max18A pe em)) (wz (max18A pc cm))
                                 (wz (max18A pn nm)) (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_inflateGetHeader) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 (wz pc) x15 x16 x17
                              x18 x19 x20 (wz nm) (wz hb) x23 (wz em) (wz cm) (wz pn) (wz SHB) x28 x29 x30 x31)
                         FR (wz SA18_HJ) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros S0 SB S8 H0 HB H8 MI PER PNR PCR EMR NMR CMR SZ HS0 HS1 D1 D2 D3 C24 C36 C40 C48 C56 C64 CS72 CS80 RH RHS RS K.
    unfold SA18_HJ, SA18_RET_IGH in *.
    pose proof (munch_refl [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                            (hb + 56, hb + 64); (hb + 64, hb + 68); (S1 + 72, S1 + 80)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz80_18 hb H0 H8) as N10.
    unfold shz0 in SZ. rewrite N10 in SZ. unfold shadow_of in *.
    assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr hb 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr hb 3 + SHB)) by reflexivity. clearbody SV.
    first [zstep | dbgP "S11LD"; fail 1].
    first [do 3 zstep | dbgP "S11A3"; fail 1].

    first [vsh18 hb 24 SV ESV | dbgP "S11VSH24"; fail 1].
    first [shz_rd SZ 3 | dbgP "S11RD24"; fail 1].
    first [zstep | dbgP "S11LBU24"; fail 1].
    first [zstep | dbgP "S11BEQ24"; fail 1].
    brF_t0 B0.

    first [zstep | dbgP "S11SD24"; fail 1].
    do 3 zstep. first [vsh18 hb 36 SV ESV | dbgP "S11VSH36"; fail 1]. first [shz_rd SZ 4 | dbgP "S11RD36"; fail 1].
    first [do 2 zstep | dbgP "S11LB36"; fail 1]. brF_t0 B0.
    first [do 4 zstep | dbgP "S11AND8"; fail 1].

    mask18.
    first [do 3 zstep | dbgP "S11SW36"; fail 1].
    first [vsh18 hb 40 SV ESV | dbgP "S11VSH40"; fail 1]. first [shz_rd SZ 5 | dbgP "S11RD40"; fail 1].
    first [do 2 zstep | dbgP "S11LBU40"; fail 1]. brF_t0 B0.
    first [do 4 zstep | dbgP "S11SD40"; fail 1].
    first [vsh18 hb 48 SV ESV | dbgP "S11VSH48"; fail 1]. first [shz_rd SZ 6 | dbgP "S11RD48"; fail 1].
    first [do 2 zstep | dbgP "S11LB48"; fail 1]. brF_t0 B0.
    first [do 5 zstep | dbgP "S11AND10"; fail 1].
    mask18.
    first [do 3 zstep | dbgP "S11SW48"; fail 1].
    first [vsh18 hb 56 SV ESV | dbgP "S11VSH56"; fail 1]. first [shz_rd SZ 7 | dbgP "S11RD56"; fail 1].
    first [do 2 zstep | dbgP "S11LBU56"; fail 1]. brF_t0 B0.
    first [do 4 zstep | dbgP "S11SD56"; fail 1].
    first [vsh18 hb 64 SV ESV | dbgP "S11VSH64"; fail 1]. first [shz_rd SZ 8 | dbgP "S11RD64"; fail 1].
    first [do 2 zstep | dbgP "S11LB64"; fail 1]. brF_t0 B0.
    first [do 3 zstep | dbgP "S11AND9"; fail 1].
    mask18.
    first [do 5 zstep | dbgP "S11TAIL"; fail 1].
    first [eapply K; eassumption | dbgP "S11GOAL"; fail 1].
  Qed.
  Lemma c8_cb8A18 : forall (m : mem) A (w : word), rw_cells psegsAS m A [C8 w] -> rw_cells psegsAS m A [CB 8 (le8 w)].
  Proof.
    intros m A w H.
    first [ eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity]
          | dbgP "C8CB8"; fail 1 ].
  Qed.
  Lemma swrap32_18 : forall v, 0 <= v < 2^31 -> bv_swrap 32 (v + 0) = v.
  Proof.
    intros v H.
    first [ unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; rewrite Z.add_0_r;
            repeat match goal with |- context [2 ^ ?n] => let w := eval vm_compute in (2 ^ n) in change (2 ^ n) with w end;
            repeat match goal with |- context [?a / 2] => let w := eval vm_compute in (a / 2) in change (a / 2) with w end;
            rewrite Z.mod_small by lia; lia
          | dbgP "SWRAP"; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; dbgP "SWRAPU"; fail 1 ].
  Qed.
  Lemma sa18_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hnv me mn mc : Z) (rcw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> 0 <= hnv < 2^64 ->
    0 <= me < 2^31 -> 0 <= mn < 2^31 -> 0 <= mc < 2^31 ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA18_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (wz S1) x20 (wz SA18_FMT)
                              (wz (hnv mod 256 + -64)) (wz me) (wz mn) (wz mc) rcw x17
                              x18 x19 x20 rcw x22 x23 (wz me) (wz mc) (wz mn) x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz me) (wz mc) (wz mn) x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_IGH) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SB S8 MI HNR MER MNR MCR CH RH K.
    unfold SA18_RET_IGH, SA18_RET_NOTE, SA18_FMT in *.
    apply c8_cb8A18 in CH.
    first [do 3 zstep | dbgP "S12STEP3"; fail 1].

    first [rewrite (lbu_le8_0A hnv) | dbgP "S12LBU"; fail 1].
    first [do 3 zstep | dbgP "S12STEP6"; fail 1].

    rewrite ?(swrap32_18 me MER), ?(swrap32_18 mn MNR), ?(swrap32_18 mc MCR).
    first [do 5 zstep | dbgP "S12STEP11"; fail 1].
    first [exact K | dbgP "S12GOAL"; fail 1].
  Qed.
  Lemma sa18_s13 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 rcz : Z) (j0 j1 j2 j3 j4 j5 j6 j7 w72 w80 : word)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> AddrAS.img_hi <= S1 -> mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_ihdr [C8 j0; C8 j1; C8 j2; C8 j3; C4 j4; C4 j5; C4 j6; C4 j7] ->
    rng RNG AddrAS.d_ihdr 48 -> rng RNG (S1 + 72) 16 ->
    rw_cells psegsAS m (S1 + 72) [C8 w72] -> rw_cells psegsAS m (S1 + 80) [C8 w80] ->
    (rcz <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 -> forall (m' : mem) (y10 y11 : word),
       rw_cells psegsAS m' AddrAS.d_ihdr [C8 x22; C8 w80; C8 w72; C8 x23; C4 x24; C4 x26; C4 x25; C4 (wz 0)] ->
       munch [(AddrAS.d_ihdr, AddrAS.d_ihdr + 48)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA18_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC S0 SB S8 IMG MI IH RI RF CS72 CS80 KE KO.
    unfold SA18_RET_NOTE, SA_DEPI in *.
    pose proof (munch_refl [(AddrAS.d_ihdr, AddrAS.d_ihdr + 48)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_f B0. try clear B0.
      first [do 3 zstep | dbgP "S13STEP3"; fail 1].

      first [do 5 zstep | dbgP "S13STEP8"; fail 1].
      first [do 5 zstep | dbgP "S13STEP13"; fail 1].
      first [eapply (KO eq_refl); eassumption | dbgP "S13GOAL0"; fail 1].
    - brF_t B0. try clear B0.
      zstep. zstep. first [exact (KE RNZ) | dbgP "S13GOAL1"; fail 1].
  Qed.
  Lemma sa18_entry_arm : SA18_ENTRY = SA_ARM_ENTRY 18.
  Proof. vm_compute. reflexivity. Qed.
End SA18Walk.
