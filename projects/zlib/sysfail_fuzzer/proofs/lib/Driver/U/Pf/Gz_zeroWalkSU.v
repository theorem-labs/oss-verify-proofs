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

Definition GZ_28 : Z := (addr! (AddrUS.f_gz_zero + 0x28)).
Definition GZ_34 : Z := (addr! (AddrUS.f_gz_zero + 0x34)).     
Definition GZ_3c : Z := (addr! (AddrUS.f_gz_zero + 0x3c)).
Definition GZ_50 : Z := (addr! (AddrUS.f_gz_zero + 0x50)).     
Definition GZ_58 : Z := (addr! (AddrUS.f_gz_zero + 0x58)).
Definition GZ_7c : Z := (addr! (AddrUS.f_gz_zero + 0x7c)).     
Definition GZ_94 : Z := (addr! (AddrUS.f_gz_zero + 0x94)).     
Definition GZ_d8 : Z := (addr! (AddrUS.f_gz_zero + 0xd8)).
Definition GZ_e4 : Z := (addr! (AddrUS.f_gz_zero + 0xe4)).     
Definition GZ_108 : Z := (addr! (AddrUS.f_gz_zero + 0x108)).   
Definition GZ_148 : Z := (addr! (AddrUS.f_gz_zero + 0x148)).
Definition GZ_158 : Z := (addr! (AddrUS.f_gz_zero + 0x158)).   
Definition GZ_164 : Z := (addr! (AddrUS.f_gz_zero + 0x164)).   

 
Lemma land7_aligned_z : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.
 
Lemma zx32_small_z : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
 
Lemma land_pow63_small_z : forall y, 0 <= y < 2 ^ 63 -> Z.land y 9223372036854775808 = 0.
Proof.
  intros y Hy. change 9223372036854775808 with (2 ^ 63).
  rewrite <- (Z.mod_small y (2 ^ 63) Hy). rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc. change (Z.land (Z.ones 63) (2 ^ 63)) with 0. apply Z.land_0_r.
Qed.
Lemma lxor_add63_z : forall y, 0 <= y < 2 ^ 63 -> Z.lxor y 9223372036854775808 = y + 9223372036854775808.
Proof. intros y Hy. symmetry. apply Z.add_nocarry_lxor. apply land_pow63_small_z. exact Hy. Qed.

 
Lemma bv_lts_small : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 63) with 9223372036854775808 in Ha, Hb.
  rewrite (Z.mod_small (a + 9223372036854775808)) by lia. rewrite (Z.mod_small (b + 9223372036854775808)) by lia.
  f_equal; lia.
Qed.

Section ZrHead.

   
  Lemma zr_pro : forall (Q : machine_state -> Prop) (SP lo p size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 48 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= size < 2^31 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -48, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -48) ->
       rw_cells psegsUS m' (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz p) x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GZ_28) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_zero) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 SR SEP CS K. unfold GZ_28 in *.
    pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 48%nat ST.
    do 7 zstep.
    zstep. rewrite (land7_aligned_z p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small size SR).
    eapply K; eassumption.
  Qed.

   
  Lemma zr_sz0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GZ_34) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_init) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GZ_28, GZ_34 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma zr_sznz : forall (Q : machine_state -> Prop) (size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= size < 2^31 -> size <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_3c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SR SN K. unfold GZ_28, GZ_3c in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma zr_iok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_3c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_34) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GZ_34, GZ_3c in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma zr_ierr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_164) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_34) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GZ_34, GZ_164 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma zr_av0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_58) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GZ_3c, GZ_58 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma zr_av1 : forall (Q : machine_state -> Prop) (p avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= avail < 2^31 -> avail <> 0 -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    evt psegsUS Q (MS (mkR (wz GZ_50) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_3c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GZ_3c, GZ_50 in *.
    zstep. rewrite (sx32_small avail AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma zr_cok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_58) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_50) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GZ_50, GZ_58 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma zr_cerr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_164) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_50) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GZ_50, GZ_164 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma zr_first : forall (Q : machine_state -> Prop) (p skip size inb : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < skip < 2^63 -> 0 < size < 2^31 -> 0 <= inb < 2^64 ->
    rw_cells psegsUS m (p + 112) [C8 (wz skip)] -> rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR (wz GZ_7c) x2 x3 x4 x5 x6 x7 (wz p) (wz (Z.min skip size)) (wz inb) (wz 0)
                          (wz (Z.min skip size)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_memset) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_58) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB KR SR IR CK CS CI K. unfold GZ_58, GZ_7c in *.
    zstep. zstep. rewrite (zx32_small_z size ltac:(lia)).
    zstep.
    destruct (Z.lt_ge_cases skip size) as [LT|GE].
    - replace (Z.min skip size) with skip in K by lia.
      zstep. rewrite (bv_lts_small skip size ltac:(lia) ltac:(lia)).
      replace (skip <? size) with true by (symmetry; apply Z.ltb_lt; lia).
      zstep. zstep.
      rewrite (Z.mod_small skip 4294967296) by lia.
      zstep. zstep.
      exact K.
    - replace (Z.min skip size) with size in K by lia.
      zstep. rewrite (bv_lts_small skip size ltac:(lia) ltac:(lia)).
      replace (skip <? size) with false by (symmetry; apply Z.ltb_ge; lia).
      zstep. zstep. zstep. rewrite (Z.mod_small size 4294967296) by lia.
      zstep. zstep.
      exact K.
  Qed.
End ZrHead.

Definition GZ_6c : Z := (addr! (AddrUS.f_gz_zero + 0x6c)).

Section ZrSlice.

   
  Lemma zr_fset : forall (Q : machine_state -> Prop) (p n inb : Z) (w136 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < n < 2^31 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] -> rw_cells psegsUS m' (p + 144) [C4 (wz n)] ->
       evt psegsUS Q (MS (mkR (wz GZ_94) x2 x3 x4 x5 x6 x7 (wz p) (wz n) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz n) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_7c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NR IR MI CI CN CA K. unfold GZ_7c, GZ_94 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 6 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma zr_fupd : forall (Q : machine_state -> Prop) (p n av pos skip : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= av <= n -> n < 2^31 -> 0 <= pos -> pos + (n - av) < 2^63 ->
    n - av <= skip < 2^63 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz av)] -> rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    rw_cells psegsUS m (p + 112) [C8 (wz skip)] ->
    (forall (m' : word -> option byte) (y11 y12 y13 y14 : word),
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 16) [C8 (wz (pos + (n - av)))] -> rw_cells psegsUS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (-1)) x10 y11 y12 y13 y14 x15 x16 x17 (wz (skip - (n - av))) x19
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GZ_d8) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz n) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_94) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AV NR PS0 PC KR MI CA CP CK K. unfold GZ_94, GZ_d8 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small av ltac:(lia)).
    do 4 zstep.
    rewrite (swrap32_id (n - av) ltac:(lia)).
    rewrite (Z.mod_small (n - av) 18446744073709551616) by lia.
    rewrite (Z.mod_small (n - av) 4294967296) by lia.
    do 3 zstep.
    rewrite (lxor_add63_z (pos + (n - av)) ltac:(lia)), (lxor_add63_z pos ltac:(lia)), (lxor_add63_z (n - av) ltac:(lia)).
    replace (pos + (n - av) + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    replace (n - av + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    rewrite (lxor_add63_z (skip - (n - av)) ltac:(lia)), (lxor_add63_z skip ltac:(lia)).
    rewrite (lxor_add63_z (n - av) ltac:(lia)).
    replace (skip - (n - av) + 9223372036854775808 <? skip + 9223372036854775808) with (0 <? n - av)
      by (destruct (Z.ltb_spec (skip - (n - av) + 9223372036854775808) (skip + 9223372036854775808));
          destruct (Z.ltb_spec 0 (n - av)); lia).
    replace (9223372036854775808 <? n - av + 9223372036854775808) with (0 <? n - av)
      by (destruct (Z.ltb_spec 9223372036854775808 (n - av + 9223372036854775808));
          destruct (Z.ltb_spec 0 (n - av)); lia).
    destruct (0 <? n - av); cbn [Z.b2z];
      (zstep; first [br_f G; try clear G | if_false];
       zstep; zstep;
       try rewrite (Z.mod_small (skip - (n - av))) by lia;
       eapply K; eassumption).
  Qed.

   
  Lemma zr_ferr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_158) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_d8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GZ_d8, GZ_158 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma zr_fdone : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_164) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_d8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GZ_d8, GZ_164 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma zr_fmore : forall (Q : machine_state -> Prop) (r k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 -> 0 < k < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz k) (wz (-1)) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_e4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz (-1)) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz k) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_d8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN KR K. unfold GZ_d8, GZ_e4 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

   
  Lemma zr_lp : forall (Q : machine_state -> Prop) (p k size inb : Z) (w136 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < k < 2^63 -> 0 < size < 2^31 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    rw_cells psegsUS m (p + 136) [C8 w136] -> rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] -> rw_cells psegsUS m' (p + 144) [C4 (wz (Z.min k size))] ->
       evt psegsUS Q (MS (mkR (wz GZ_108) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 0) x12 x13 x14 x15 x16 x17
                             (wz (Z.min k size)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz k) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_e4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB KR SR IR MI CS CI CN CA K. unfold GZ_e4, GZ_108 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (zx32_small_z size ltac:(lia)).
    zstep. rewrite (bv_lts_small k size ltac:(lia) ltac:(lia)).
    destruct (Z.lt_ge_cases k size) as [LT|GE].
    - replace (Z.min k size) with k in K by lia.
      replace (k <? size) with true by (symmetry; apply Z.ltb_lt; lia).
      do 6 zstep.
      eapply K; eassumption.
    - replace (Z.min k size) with size in K by lia.
      replace (k <? size) with false by (symmetry; apply Z.ltb_ge; lia).
      do 7 zstep.
      eapply K; eassumption.
  Qed.

   
  Lemma zr_lupd : forall (Q : machine_state -> Prop) (p n av pos skip : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= av <= n -> n < 2^31 -> 0 <= pos -> pos + (n - av) < 2^63 ->
    n - av <= skip < 2^63 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz av)] -> rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    rw_cells psegsUS m (p + 112) [C8 (wz skip)] ->
    (forall (m' : word -> option byte) (y11 y12 y13 y14 : word),
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 16) [C8 (wz (pos + (n - av)))] -> rw_cells psegsUS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 y11 y12 y13 y14 x15 x16 x17 (wz (skip - (n - av))) x19
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GZ_148) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz n) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GZ_108) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AV NR PS0 PC KR MI CA CP CK K. unfold GZ_108, GZ_148 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small av ltac:(lia)).
    do 4 zstep.
    rewrite (swrap32_id (n - av) ltac:(lia)).
    rewrite (Z.mod_small (n - av) 18446744073709551616) by lia.
    rewrite (Z.mod_small (n - av) 4294967296) by lia.
    do 3 zstep.
    rewrite (lxor_add63_z (pos + (n - av)) ltac:(lia)), (lxor_add63_z pos ltac:(lia)), (lxor_add63_z (n - av) ltac:(lia)).
    replace (pos + (n - av) + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    replace (n - av + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    rewrite (lxor_add63_z (skip - (n - av)) ltac:(lia)), (lxor_add63_z skip ltac:(lia)).
    rewrite (lxor_add63_z (n - av) ltac:(lia)).
    replace (skip - (n - av) + 9223372036854775808 <? skip + 9223372036854775808) with (0 <? n - av)
      by (destruct (Z.ltb_spec (skip - (n - av) + 9223372036854775808) (skip + 9223372036854775808));
          destruct (Z.ltb_spec 0 (n - av)); lia).
    replace (9223372036854775808 <? n - av + 9223372036854775808) with (0 <? n - av)
      by (destruct (Z.ltb_spec 9223372036854775808 (n - av + 9223372036854775808));
          destruct (Z.ltb_spec 0 (n - av)); lia).
    destruct (0 <? n - av); cbn [Z.b2z];
      (zstep; first [br_f G; try clear G | if_false];
       zstep;
       try rewrite (Z.mod_small (skip - (n - av))) by lia;
       eapply K; eassumption).
  Qed.

   
  Lemma zr_lerr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_158) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_148) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GZ_148, GZ_158 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma zr_lmore : forall (Q : machine_state -> Prop) (r k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 -> 0 < k < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz k) (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_e4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz k) (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_148) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN KR K. unfold GZ_148, GZ_e4 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma zr_ldone : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_164) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_148) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GZ_148, GZ_164 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma zr_err : forall (Q : machine_state -> Prop) (p inb : Z) (w136 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GZ_164) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GZ_158) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IR MI CI CN CA K. unfold GZ_158, GZ_164 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 3 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma zr_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 r18 r19 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -48) -> lo <= SP + -48 ->
    rw_cells psegsUS m (SP + -48) [CB 8 j; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x9 x11 x12 x13 x14 x15 x16 x17 r18 r19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GZ_164) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GZ_164 in *.
    do 8 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End ZrSlice.
