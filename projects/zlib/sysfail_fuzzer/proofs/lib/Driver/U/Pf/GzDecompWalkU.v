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

Definition GD_60 : Z := (addr! (AddrUS.f_gz_decomp + 0x60)).     
Definition GD_70 : Z := (addr! (AddrUS.f_gz_decomp + 0x70)).     
Definition GD_88 : Z := (addr! (AddrUS.f_gz_decomp + 0x88)).     
Definition GD_198 : Z := (addr! (AddrUS.f_gz_decomp + 0x198)).   

 
Lemma gd_land7 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GdHead.

  

  Lemma gd_pro : forall (Q : machine_state -> Prop) (SP lo p had : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 96 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= had < 2^31 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 168) [C4 (wz had)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -96, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -96) ->
       rw_cells psegsUS m' (SP + -96)
         [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 (wz p) (wz 0) (wz 0) x11 x12 x13 x14 x15 x16 x17
                             (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
                             x26 x27 x28 x29 x30 x31)
              F (wz GD_60) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_decomp) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 HR SEP CH K. unfold GD_60 in *.
    pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 96%nat ST.
    do 6 zstep.
    do 7 zstep.
    zstep. rewrite (gd_land7 p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. rewrite (sx32_small had HR).
    do 6 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gd_ain0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GD_70) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_avail) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GD_60) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GD_60, GD_70 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gd_ain1 : forall (Q : machine_state -> Prop) (p ain : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ain < 2^31 -> ain <> 0 -> rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR (wz GD_88) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (p + 136)) (wz 0) x12 x13 x14 x15 x16 x17
                          (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_60) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GD_60, GD_88 in *.
    zstep. rewrite (sx32_small ain AR).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gd_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte)
      (r1 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -96) -> lo <= SP + -96 ->
    rw_cells psegsUS m (SP + -96) [CB 8 j; C8 r25; C8 r24; C8 r23; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 r23 r24 r25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -96)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_198) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GD_198 in *.
    do 6 zstep.
    do 7 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End GdHead.

Definition GD_140 : Z := (addr! (AddrUS.f_gz_decomp + 0x140)).   
Definition GD_98 : Z := (addr! (AddrUS.f_gz_decomp + 0x98)).     



Section GdAvail.

  Lemma gd_avm1 : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz err) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER CE K. unfold GD_70, GD_140 in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small err ER).
    zstep.
    exact K.
  Qed.

  Lemma gd_av1 : forall (Q : machine_state -> Prop) (p r ain : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> -2^31 <= ain < 2^31 -> ain <> 0 ->
    rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR (wz GD_88) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (p + 136)) (wz 0) x12 x13 x14 x15 x16 x17
                          (wz (p + 136)) x19 (wz (-1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN AR AN CA K. unfold GD_70, GD_88 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ain AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma gd_av0e : forall (Q : machine_state -> Prop) (p r eof : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> -2^31 <= eof < 2^31 -> eof <> 0 ->
    rw_cells psegsUS m (p + 144) [C4 (wz 0)] -> rw_cells psegsUS m (p + 76) [C4 (wz eof)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz eof) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN ER EN CA CE K. unfold GD_70, GD_140 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small eof ER).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gd_av0n : forall (Q : machine_state -> Prop) (p r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 ->
    rw_cells psegsUS m (p + 144) [C4 (wz 0)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GD_140) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-5)) (wz AddrUS.a_gz_decomp_4) x13 x14 x15
                          x16 x17 x18 x19 (wz (-1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN CA CE K. unfold GD_70, GD_140 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    exact K.
  Qed.

  

  Lemma gd_88ge : forall (Q : machine_state -> Prop) (p ret had aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ret < 2^31 -> 0 <= had < 2^31 -> 0 <= aout < 2^31 -> had <= aout ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) (wz ret) (wz aout) x12 x13 x14 x15 x16 x17 x18 (wz had)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz ret) x11 x12 x13 x14 x15 x16 x17 x18 (wz had)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_88) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR HR AR LE CA K. unfold GD_88, GD_98 in *.
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gd_88lt : forall (Q : machine_state -> Prop) (p ret had aout : Z) (w68 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= ret < 2^31 -> 0 <= had < 2^31 -> 0 <= aout < 2^31 -> aout < had ->
    mem_inv psegsUS m -> rw_cells psegsUS m (p + 168) [C4 (wz aout)] -> rw_cells psegsUS m (p + 68) [C4 w68] ->
    (forall (m' : word -> option byte),
       munch [(p + 68, p + 72)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 68) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) (wz ret) (wz aout) x12 x13 x14 x15 x16 x17 x18 (wz had)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GD_98) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz ret) x11 x12 x13 x14 x15 x16 x17 x18 (wz had)
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_88) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR HR AR LT MI CA C68 K. unfold GD_88, GD_98 in *.
    pose proof (munch_refl [(p + 68, p + 72)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    eapply K; eassumption.
  Qed.
End GdAvail.

 
Lemma gd_lts : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 63) with 9223372036854775808 in Ha, Hb.
  rewrite (Z.mod_small (a + 9223372036854775808)) by lia. rewrite (Z.mod_small (b + 9223372036854775808)) by lia.
  f_equal; lia.
Qed.

 
Ltac gd_lt a b :=
  rewrite (gd_lts a b ltac:(lia) ltac:(lia));
  first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)
        | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ].

Definition GD_b0 : Z := (addr! (AddrUS.f_gz_decomp + 0xb0)).     



Section GdDispatch.

  Lemma gd_rm4 : forall (Q : machine_state -> Prop) (p aout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GD_140) x2 x3 x4 x5 x6 x7 (wz p) (wz (-4)) (wz p) (wz (-4)) (wz AddrUS.a_gz_decomp_2) x13
                          x14 x15 x16 x17 x18 x19 x20 (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-4)) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GD_98, GD_140 in *.
    zstep. gd_lt (-3) (-4).
    zstep. first [br_t G; try clear G | if_true].
    do 7 zstep.
    exact K.
  Qed.

  Lemma gd_rse : forall (Q : machine_state -> Prop) (p ret aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 : word),
    ret = -2 \/ ret = 2 ->
    evt psegsUS Q (MS (mkR (wz GD_140) x2 x3 x4 x5 x6 x7 (wz p) (wz ret) (wz p) (wz (-2)) (wz AddrUS.a_gz_decomp_1) x13
                          x14 x15 x16 x17 x18 x19 x20 (wz (-3)) x22 x23 (wz (-2)) (wz 2) x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) x22 x23 (wz (-2)) (wz 2) x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RV K. unfold GD_98, GD_140 in *.
    destruct RV as [-> | ->].
    - zstep. gd_lt (-3) (-2).
      zstep. first [br_t G; try clear G | if_true].
      do 6 zstep.
      exact K.
    - zstep. gd_lt (-3) 2.
      zstep. first [br_f G; try clear G | if_false].
      zstep. first [br_t G; try clear G | if_true].
      do 6 zstep.
      exact K.
  Qed.

  Lemma gd_rm3p : forall (Q : machine_state -> Prop) (p aout : Z) (w72 w88 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 68) [C4 (wz 1)] ->
    rw_cells psegsUS m (p + 72) [C4 w72] -> rw_cells psegsUS m (p + 88) [C4 w88] -> rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 72, p + 76); (p + 88, p + 92); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 72) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 88) [C4 (wz 1)] ->
       rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) (wz 1) (wz 1) x12 x13 x14 x15 x16 x17 x18 x19 x20
                             (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GD_140) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-3)) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI C68 C72 C88 C144 K. unfold GD_98, GD_140 in *.
    pose proof (munch_refl [(p + 72, p + 76); (p + 88, p + 92); (p + 144, p + 148)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. gd_lt (-3) (-3).
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small 1 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. zstep. zstep.
    zstep.
    eapply K; eassumption.
  Qed.

  Lemma gd_rm3m : forall (Q : machine_state -> Prop) (p aout past msg : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= past < 2^31 -> past <> 1 -> 0 < msg < 2^64 ->
    rw_cells psegsUS m (p + 68) [C4 (wz past)] -> rw_cells psegsUS m (p + 184) [C8 (wz msg)] ->
    evt psegsUS Q (MS (mkR (wz GD_140) x2 x3 x4 x5 x6 x7 (wz p) (wz (-3)) (wz p) (wz (-3)) (wz msg) x13 x14 x15 x16 x17
                          x18 x19 x20 (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-3)) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB PR PN MR C68 C184 K. unfold GD_98, GD_140 in *.
    zstep. gd_lt (-3) (-3).
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small past PR).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    do 5 zstep.
    exact K.
  Qed.

  Lemma gd_rm3d : forall (Q : machine_state -> Prop) (p aout past : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= past < 2^31 -> past <> 1 ->
    rw_cells psegsUS m (p + 68) [C4 (wz past)] -> rw_cells psegsUS m (p + 184) [C8 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GD_140) x2 x3 x4 x5 x6 x7 (wz p) (wz (-3)) (wz p) (wz (-3)) (wz AddrUS.a_gz_decomp_3) x13
                          x14 x15 x16 x17 x18 x19 x20 (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-3)) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB PR PN C68 C184 K. unfold GD_98, GD_140 in *.
    zstep. gd_lt (-3) (-3).
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small past PR).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    do 7 zstep.
    exact K.
  Qed.

   
  Lemma gd_rgen : forall (Q : machine_state -> Prop) (p ret aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= ret < 2^31 -> ret <> -4 -> ret <> -3 -> ret <> -2 -> ret <> 2 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 (wz (-2)) (wz 2) x26 x27 x28 x29 x30 x31)
           F (wz GD_b0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          (wz (-3)) (wz (-4)) x23 (wz (-2)) (wz 2) x26 x27 x28 x29 x30 x31)
           F (wz GD_98) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR R4 R3 R2 RP K. unfold GD_98, GD_b0 in *.
    zstep. rewrite (gd_lts (-3) ret ltac:(lia) ltac:(lia)).
    destruct (Z.ltb_spec (-3) ret) as [LT | GE].
    - zstep. first [br_f G; try clear G | if_false].
      zstep. first [br_f G; try clear G | if_false].
      exact K.
    - zstep. first [br_f G; try clear G | if_false].
      zstep. first [br_t G; try clear G | if_true].
      exact K.
  Qed.

  Lemma gd_b0full : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GD_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GD_b0, GD_140 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gd_b0loop : forall (Q : machine_state -> Prop) (ret aout : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= ret < 2^31 -> ret <> 1 -> 0 <= aout < 2^31 -> aout <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz ret) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (wz 1) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_60) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz ret) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (wz 1) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR R1 AR AN K. unfold GD_b0, GD_60 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gd_b0end : forall (Q : machine_state -> Prop) (aout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= aout < 2^31 -> aout <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 1) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (wz 1) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 1) x10 (wz aout) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          (wz 1) x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_b0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros AR AN K. unfold GD_b0, GD_140 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.
End GdDispatch.

 
Lemma gd_lxor_ne : forall o h, 0 <= h -> h < o -> (Z.lxor o h <? 1) = false.
Proof.
  intros o h H0 H1. apply Z.ltb_ge.
  assert (N : 0 <= Z.lxor o h) by (apply Z.lxor_nonneg; split; intros; lia).
  assert (E : Z.lxor o h <> 0) by (intros E; apply (proj1 (Z.lxor_eq_0_iff o h)) in E; rewrite E in H1; exact (Z.lt_irrefl _ H1)).
  lia.
Qed.

 
Lemma gd_seqz_ne0 : forall r, -2^31 <= r < 2^31 -> r <> 0 -> (r mod 18446744073709551616 <? 1) = false.
Proof. intros r R N. apply Z.ltb_ge. Z.div_mod_to_equations. lia. Qed.



Section GdTail.

  Lemma gd_tend : forall (Q : machine_state -> Prop) (p had aout o : Z) (w0 w8 w68 w72 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= aout <= had -> had < 2^31 -> had - aout < o < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] -> rw_cells psegsUS m (p + 160) [C8 (wz o)] ->
    rw_cells psegsUS m p [C4 w0] -> rw_cells psegsUS m (p + 8) [C8 w8] ->
    rw_cells psegsUS m (p + 68) [C4 w68] -> rw_cells psegsUS m (p + 72) [C4 w72] ->
    (forall (m' : word -> option byte) (y12 y13 : word),
       munch [(p, p + 4); (p + 8, p + 16); (p + 68, p + 72); (p + 72, p + 76)] m m' -> wmono psegsUS m m' ->
       mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz (had - aout))] -> rw_cells psegsUS m' (p + 8) [C8 (wz (o - (had - aout)))] ->
       rw_cells psegsUS m' (p + 68) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 72) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 1) (wz 0) (wz 1) y12 y13 x14 x15 x16 x17 x18 (wz had)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GD_198) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 1) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz had) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR HR OR MI CA CO C0 C8 C68 C72 K. unfold GD_140, GD_198 in *.
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 68, p + 72); (p + 72, p + 76)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep. zstep. zstep. zstep.
    rewrite (swrap32_id (had - aout) ltac:(lia)).
    rewrite (Z.mod_small (had - aout) 18446744073709551616) by lia.
    rewrite (Z.mod_small (had - aout) 4294967296) by lia.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    replace (0 <? o) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gd_lxor_ne o (had - aout) ltac:(lia) ltac:(lia)). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (o - (had - aout))) by lia.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gd_tok0 : forall (Q : machine_state -> Prop) (p had aout o : Z) (w0 w8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= aout <= had -> had < 2^31 -> had - aout < o < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] -> rw_cells psegsUS m (p + 160) [C8 (wz o)] ->
    rw_cells psegsUS m p [C4 w0] -> rw_cells psegsUS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte) (y12 y13 : word),
       munch [(p, p + 4); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz (had - aout))] -> rw_cells psegsUS m' (p + 8) [C8 (wz (o - (had - aout)))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) (wz 0) (wz 1) y12 y13 x14 x15 x16 x17 x18 (wz had)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GD_198) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz had) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR HR OR MI CA CO C0 C8 K. unfold GD_140, GD_198 in *.
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 16)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep. zstep. zstep. zstep.
    rewrite (swrap32_id (had - aout) ltac:(lia)).
    rewrite (Z.mod_small (had - aout) 18446744073709551616) by lia.
    rewrite (Z.mod_small (had - aout) 4294967296) by lia.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    replace (0 <? o) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gd_lxor_ne o (had - aout) ltac:(lia) ltac:(lia)). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (o - (had - aout))) by lia.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gd_terr : forall (Q : machine_state -> Prop) (p ret had aout o : Z) (w0 w8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= ret < 2^31 -> ret <> 0 -> ret <> 1 ->
    0 < p -> p + 248 <= 2^64 -> 0 <= aout <= had -> had < 2^31 -> had - aout < o < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 168) [C4 (wz aout)] -> rw_cells psegsUS m (p + 160) [C8 (wz o)] ->
    rw_cells psegsUS m p [C4 w0] -> rw_cells psegsUS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte) (y12 y13 : word),
       munch [(p, p + 4); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz (had - aout))] -> rw_cells psegsUS m' (p + 8) [C8 (wz (o - (had - aout)))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) (wz (-1)) (wz 1) y12 y13 x14 x15 x16 x17 x18 (wz had)
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GD_198) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz ret) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz had) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GD_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR R0 R1 P0 PB AR HR OR MI CA CO C0 C8 K. unfold GD_140, GD_198 in *.
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 16)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small aout ltac:(lia)).
    zstep. zstep. zstep. zstep.
    rewrite (swrap32_id (had - aout) ltac:(lia)).
    rewrite (Z.mod_small (had - aout) 18446744073709551616) by lia.
    rewrite (Z.mod_small (had - aout) 4294967296) by lia.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    replace (0 <? o) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gd_lxor_ne o (had - aout) ltac:(lia) ltac:(lia)). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (o - (had - aout))) by lia.
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (gd_seqz_ne0 ret RR R0). cbn [Z.b2z].
    zstep.
    eapply K; eassumption.
  Qed.
End GdTail.
