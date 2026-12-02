(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition GW_38 : Z := (addr! (AddrUS.f_gzread + 0x38)).
Definition GW_3c : Z := (addr! (AddrUS.f_gzread + 0x3c)).
Definition GW_5c : Z := (addr! (AddrUS.f_gzread + 0x5c)).
Definition GW_7c : Z := (addr! (AddrUS.f_gzread + 0x7c)).     
Definition GW_84 : Z := (addr! (AddrUS.f_gzread + 0x84)).
Definition GW_90 : Z := (addr! (AddrUS.f_gzread + 0x90)).     
Definition GW_b0 : Z := (addr! (AddrUS.f_gzread + 0xb0)).
Definition GW_bc : Z := (addr! (AddrUS.f_gzread + 0xbc)).     
Definition GW_d0 : Z := (addr! (AddrUS.f_gzread + 0xd0)).     
Definition GW_e4 : Z := (addr! (AddrUS.f_gzread + 0xe4)).     
Definition GW_e8 : Z := (addr! (AddrUS.f_gzread + 0xe8)).
Definition GW_10c : Z := (addr! (AddrUS.f_gzread + 0x10c)).   
Definition GW_110 : Z := (addr! (AddrUS.f_gzread + 0x110)).   
Definition GW_130 : Z := (addr! (AddrUS.f_gzread + 0x130)).

Lemma gw_land7 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
Lemma gw_land3 : forall e, 0 <= e -> e mod 4 = 0 -> Z.land e 3 = 0.
Proof. intros e H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4. Qed.

 
Lemma gw_sextw : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r mod 18446744073709551616 + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma gw_sextw0 : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Ltac gw_sext r R := first [ rewrite (gw_sextw r R) | rewrite (gw_sextw0 r R) | idtac ].

 
Lemma gw_lts : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 63) with 9223372036854775808 in Ha, Hb.
  rewrite (Z.mod_small (a + 9223372036854775808)) by lia. rewrite (Z.mod_small (b + 9223372036854775808)) by lia.
  f_equal; lia.
Qed.

Section GwHead.

  Lemma gw_pro0 : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
       rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 (wz (-1)) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_110) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gzread) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold GW_110 in *.
    pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 48%nat ST.
    do 6 zstep.
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gw_pro : forall (Q : machine_state -> Prop) (SP lo p mode : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= mode < 2^31 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 24) [C4 (wz mode)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
       rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz p) (wz (-1)) (wz mode) x11 x12 (wz 7247) x14 x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_38) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gzread) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 MR SEP CM K. unfold GW_38 in *.
    pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 48%nat ST.
    do 6 zstep.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (gw_land7 p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small mode MR).
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma gw_38n : forall (Q : machine_state -> Prop) (mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= mode < 2^31 -> mode <> 7247 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz mode) x11 x12 (wz 7247) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz mode) x11 x12 (wz 7247) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_38) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MR MN K. unfold GW_38, GW_110 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_38y : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 7247) x11 x12 (wz 7247) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_3c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 7247) x11 x12 (wz 7247) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_38) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_38, GW_3c in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  

  Lemma gw_3cok : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> err = 0 \/ err = -5 -> rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    (forall y10 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_5c) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB EV CE K. unfold GW_3c, GW_5c in *.
    destruct EV as [-> | ->].
    - zstep. rewrite (sx32_small 0 ltac:(lia)).
      zstep.
      zstep. first [br_f G; try clear G | if_false].
      zstep. first [br_t G; try clear G | if_true].
      eapply K.
    - zstep. rewrite (sx32_small (-5) ltac:(lia)).
      zstep.
      zstep. first [br_t G; try clear G | if_true].
      eapply K.
  Qed.

  Lemma gw_3cag : forall (Q : machine_state -> Prop) (p err ag : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> err <> -5 -> -2^31 <= ag < 2^31 -> ag <> 0 ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz ag)] ->
    (forall y10 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_5c) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E0 E5 AR AN CE CA K. unfold GW_3c, GW_5c in *.
    zstep. rewrite (sx32_small err ER).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ag AR).
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  Lemma gw_3chv : forall (Q : machine_state -> Prop) (p err hv : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> err <> -5 -> -2^31 <= hv < 2^31 -> hv <> 0 ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    rw_cells psegsUS m p [C4 (wz hv)] ->
    (forall y10 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_5c) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E0 E5 HR HN CE CA CH K. unfold GW_3c, GW_5c in *.
    zstep. rewrite (sx32_small err ER).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small hv HR).
    zstep. first [br_f G; try clear G | if_false].
    eapply K.
  Qed.

  Lemma gw_3cbad : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> err <> -5 ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    rw_cells psegsUS m p [C4 (wz 0)] ->
    (forall y10 y13 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_110) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E0 E5 CE CA CH K. unfold GW_3c, GW_110 in *.
    zstep. rewrite (sx32_small err ER).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    eapply K.
  Qed.

  

  Lemma gw_5c0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_84) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_5c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GW_5c, GW_84 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_5c1 : forall (Q : machine_state -> Prop) (p ag : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ag < 2^31 -> ag <> 0 -> rw_cells psegsUS m (p + 76) [C4 (wz ag)] ->
    evt psegsUS Q (MS (mkR (wz GW_7c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 0) (wz 0) x13 x14 x15 x16 x17 x11 x12 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_5c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GW_5c, GW_7c in *.
    zstep. rewrite (sx32_small ag AR).
    zstep. first [br_f G; try clear G | if_false].
    do 6 zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

  Lemma gw_7c : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x18 x19 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_84) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_7c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_7c, GW_84 in *.
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gw_84neg : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^63 <= len < 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_e8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GW_84, GW_e8 in *.
    zstep. first [ change z64 with (wz 0) | idtac ].
    rewrite (gw_lts len 0 ltac:(lia) ltac:(lia)).
    replace (len <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
    exact K.
  Qed.

  Lemma gw_84 : forall (Q : machine_state -> Prop) (p len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= len < 2^63 ->
    evt psegsUS Q (MS (mkR (wz GW_90) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_read) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GW_84, GW_90 in *.
    zstep. first [ change z64 with (wz 0) | idtac ].
    rewrite (gw_lts len 0 ltac:(lia) ltac:(lia)).
    replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    zstep. zstep.
    exact K.
  Qed.
End GwHead.

Section GwTail.

   
  Lemma gw_90n : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz r) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GW_90, GW_110 in *.
    zstep.
    zstep. gw_sext r RR.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_90z0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 120) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CE K. unfold GW_90, GW_b0 in *.
    zstep.
    zstep. gw_sext 0 ltac:(lia).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    try change z64 with (wz 0).
    exact K.
  Qed.

  Lemma gw_90ze : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> err <> -5 ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-1)) (wz err) (wz (-5)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E0 E5 CE K. unfold GW_90, GW_110 in *.
    zstep.
    zstep. gw_sext 0 ltac:(lia).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_90z5 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 120) [C4 (wz (-5))] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-1)) (wz (-5)) (wz (-5)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CE K. unfold GW_90, GW_b0 in *.
    zstep.
    zstep. gw_sext 0 ltac:(lia).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small (-5) ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gw_b0z : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_130) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GW_b0, GW_130 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_b0n : forall (Q : machine_state -> Prop) (p ag : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ag < 2^31 -> ag <> 0 -> rw_cells psegsUS m (p + 76) [C4 (wz ag)] ->
    evt psegsUS Q (MS (mkR (wz GW_bc) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz ag) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f___errno_location) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GW_b0, GW_bc in *.
    zstep. rewrite (sx32_small ag AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

   
  Lemma gw_bc : forall (Q : machine_state -> Prop) (e ev : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < e < 2^64 -> e mod 4 = 0 -> -2^31 <= ev < 2^31 -> rw_cells psegsUS m e [C4 (wz ev)] ->
    evt psegsUS Q (MS (mkR (wz GW_d0) x2 x3 x4 x5 x6 x7 x8 x9 (wz ev) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_strerror) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz e) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros ER E4 VR CE K. unfold GW_bc, GW_d0 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gw_land3 e ltac:(lia) E4).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ev VR).
    zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

  Lemma gw_d0 : forall (Q : machine_state -> Prop) (p msg : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GW_e4) x2 x3 x4 x5 x6 x7 (wz p) (wz (-1)) (wz p) (wz (-1)) (wz msg) x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz msg) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_d0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_d0, GW_e4 in *.
    do 5 zstep.
    exact K.
  Qed.

  Lemma gw_e4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_e4, GW_110 in *.
    zstep.
    exact K.
  Qed.

  

  Lemma gw_e8x : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> err <> -5 ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz err) (wz (-5)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_e8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER E0 E5 CE K. unfold GW_e8, GW_110 in *.
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gw_e8e : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> err = 0 \/ err = -5 -> rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR (wz GW_10c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-2)) (wz AddrUS.a_gzread_1) x13 x14 x15
                          x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_e8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB EV CE K. unfold GW_e8, GW_10c in *.
    destruct EV as [-> | ->].
    - zstep. rewrite (sx32_small 0 ltac:(lia)).
      zstep. first [br_t G; try clear G | if_true].
      do 5 zstep.
      exact K.
    - zstep. rewrite (sx32_small (-5) ltac:(lia)).
      zstep. first [br_f G; try clear G | if_false].
      zstep.
      zstep. first [br_f G; try clear G | if_false].
      do 5 zstep.
      exact K.
  Qed.

  Lemma gw_10c : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_10c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_10c, GW_110 in *.
    zstep.
    exact K.
  Qed.

  Lemma gw_130 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_130) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GW_130, GW_110 in *.
    zstep. zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

   
  Lemma gw_eloc : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (bv_unsigned x4 + -164)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz AddrUS.f___errno_location) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K.
    do 3 zstep.
    exact K.
  Qed.

   
  Lemma gw_epi : forall (Q : machine_state -> Prop) (SP lo v : Z) (j : list byte) (r1 r8 r9 r18 r19 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= v < 2^31 ->
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -48) -> lo <= SP + -48 ->
    rw_cells psegsUS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz v) x11 x12 x13 x14 x15 x16 x17 r18 r19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 (wz v) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_110) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros VR MI ST LO FR K. unfold GW_110 in *.
    zstep. gw_sext v VR.
    do 7 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End GwTail.
