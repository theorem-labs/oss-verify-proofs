(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).




Definition PS_1c : Z := (addr! (AddrUS.f_gzputs + 0x1c)).

Definition PS_48 : Z := (addr! (AddrUS.f_gzputs + 0x48)).

Definition PS_58 : Z := (addr! (AddrUS.f_gzputs + 0x58)).

Definition PS_5c : Z := (addr! (AddrUS.f_gzputs + 0x5c)).

Definition PS_64 : Z := (addr! (AddrUS.f_gzputs + 0x64)).

Definition PS_b0 : Z := (addr! (AddrUS.f_gzputs + 0xb0)).

 
Lemma land7_aligned_ps : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.

Section PsBody.

  Lemma ps_pro : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
       rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PS_1c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gzputs) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold PS_1c in *.
    pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 48%nat ST.
    do 6 zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma ps_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_1c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PS_1c, PS_b0 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma ps_mode : forall (Q : machine_state -> Prop) (p mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= mode < 2^31 -> mode <> 31153 ->
    rw_cells psegsUS m (p + 24) [C4 (wz mode)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz mode) (wz 31153) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_1c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 MR MW CM K. unfold PS_1c, PS_b0 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_ps p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small mode MR).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma ps_errE : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= err < 2^31 -> err <> 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz 0) (wz 31153) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_1c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 ER EN CM CE CA K. unfold PS_1c, PS_b0 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_ps p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma ps_pass0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] -> rw_cells psegsUS m (p + 120) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz 0) (wz 31153) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_48) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_1c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 CM CE K. unfold PS_1c, PS_48 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_ps p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma ps_pass1 : forall (Q : machine_state -> Prop) (p err again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= err < 2^31 -> err <> 0 -> -2^31 <= again < 2^31 -> again <> 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz again)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz again) (wz 31153) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_48) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_1c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 ER EN AR AN CM CE CA K. unfold PS_1c, PS_48 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_ps p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma ps_pre : forall (Q : machine_state -> Prop) (p s : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz s) (wz p) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_58) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz s) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PS_48) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PS_48, PS_58 in *.
    do 4 zstep.
    exact K.
  Qed.

  Lemma ps_slen : forall (Q : machine_state -> Prop) (s : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s) (wz s) x11 x12 x13 x14 x15 x16 x17 (wz s) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_64) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                          x28 x29 x30 x31)
           F (wz PS_5c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PS_5c, PS_64 in *.
    zstep. zstep.
    exact K.
  Qed.
End PsBody.





Definition PS_68 : Z := (addr! (AddrUS.f_gzputs + 0x68)).

Definition PS_80 : Z := (addr! (AddrUS.f_gzputs + 0x80)).

Definition PS_84 : Z := (addr! (AddrUS.f_gzputs + 0x84)).

Definition PS_ac : Z := (addr! (AddrUS.f_gzputs + 0xac)).

Lemma shr31_small : forall x, 0 <= x < 2^31 -> Z.shiftr x 31 = 0.
Proof. intros x H. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. Qed.

Lemma swrap32_int : forall v, -2^31 <= v < 2^31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

Section PsTail.

  Lemma ps_lenS : forall (Q : machine_state -> Prop) (p s len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= len < 2^31 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz len) (wz p) (wz s) (wz len) x13 x14 x15 x16 x17 (wz s) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_80) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz len) x11 x12 x13 x14 x15 x16 x17 (wz s) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_68) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold PS_68, PS_80 in *.
    zstep. zstep. zstep.
    rewrite (shr31_small len LR).
    first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma ps_lenB : forall (Q : machine_state -> Prop) (p s len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    2^31 <= len < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz len) (wz p) (wz (-2)) (wz AddrUS.a_gzputs_1) x13 x14 x15 x16 x17
                          (wz s) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_ac) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz len) x11 x12 x13 x14 x15 x16 x17 (wz s) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_68) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold PS_68, PS_ac in *.
    zstep. zstep. zstep.
    assert (QB : 1 <= Z.shiftr len 31 < 2^33).
    { rewrite Z.shiftr_div_pow2 by lia. split.
      - apply Z.div_le_lower_bound; lia.
      - apply Z.div_lt_upper_bound; lia. }
    set (q := Z.shiftr len 31) in *. clearbody q.
    first [br_t G; try clear G | if_true].
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma ps_wret_gen : forall (Q : machine_state -> Prop) (len put : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= len < 2^31 -> 0 <= put < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz put) (wz (0 - Z.land (Z.b2z (0 <? len)) (Z.b2z (put <? 1))))
                          (wz (Z.b2z (put <? 1))) x13 x14 x15 x16 x17 x18
                          (wz (Z.lor ((0 - Z.land (Z.b2z (0 <? len)) (Z.b2z (put <? 1))) mod 18446744073709551616) put))
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz put) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR PR K. unfold PS_84, PS_b0 in *.
    do 6 zstep.
    exact K.
  Qed.

  Lemma ps_wretE : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < len < 2^31 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz 0) (wz (-1)) (wz 1) x13 x14 x15 x16 x17 x18 (wz (-1))
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K.
    apply ps_wret_gen; [lia | lia | ].
    replace (0 <? len) with true by (symmetry; apply Z.ltb_lt; lia).
    change (0 - Z.land (Z.b2z true) (Z.b2z (0 <? 1))) with (-1).
    change (Z.b2z (0 <? 1)) with 1.
    change (Z.lor ((-1) mod 18446744073709551616) 0) with 18446744073709551615.
    replace (wz 18446744073709551615) with (wz (-1)) by (apply bv_eq; vm_compute; reflexivity).
    exact K.
  Qed.

  Lemma ps_wretL0 : forall (Q : machine_state -> Prop) (put : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= put < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) (wz put) (wz 0) (wz (Z.b2z (put <? 1))) x13 x14 x15 x16 x17 x18 (wz put)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) (wz put) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros PR K.
    apply ps_wret_gen; [lia | exact PR | ].
    change (Z.b2z (0 <? 0)) with 0. rewrite Z.land_0_l.
    change (0 - 0) with 0. rewrite (Z.mod_0_l 18446744073709551616) by lia. rewrite Z.lor_0_l.
    exact K.
  Qed.

  Lemma ps_wretPN : forall (Q : machine_state -> Prop) (len put : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= len < 2^31 -> 0 < put < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz put) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 (wz put)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz len) (wz put) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PS_84) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR PR K.
    apply ps_wret_gen; [exact LR | lia | ].
    replace (put <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    change (Z.b2z false) with 0. rewrite Z.land_0_r.
    change (0 - 0) with 0. rewrite (Z.mod_0_l 18446744073709551616) by lia. rewrite Z.lor_0_l.
    exact K.
  Qed.

  Lemma ps_epi : forall (Q : machine_state -> Prop) (SP lo v : Z) (j : list byte) (r1 r8 r9 r18 r19 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= v < 2^31 ->
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -48) -> lo <= SP + -48 ->
    rw_cells psegsUS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz v) x11 x12 x13 x14 x15 x16 x17 r18 r19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz v) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PS_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros VR MI ST LO FR K. unfold PS_b0 in *.
    zstep. rewrite (swrap32_int v VR).
    do 7 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End PsTail.
