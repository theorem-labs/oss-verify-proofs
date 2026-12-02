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

Definition GR_40 : Z := (addr! (AddrUS.f_gz_read + 0x40)).
Definition GR_4c : Z := (addr! (AddrUS.f_gz_read + 0x4c)).     
Definition GR_54 : Z := (addr! (AddrUS.f_gz_read + 0x54)).
Definition GR_64 : Z := (addr! (AddrUS.f_gz_read + 0x64)).     
Definition GR_70 : Z := (addr! (AddrUS.f_gz_read + 0x70)).
Definition GR_a0 : Z := (addr! (AddrUS.f_gz_read + 0xa0)).     
Definition GR_dc : Z := (addr! (AddrUS.f_gz_read + 0xdc)).     
Definition GR_12c : Z := (addr! (AddrUS.f_gz_read + 0x12c)).   
Definition GR_1b4 : Z := (addr! (AddrUS.f_gz_read + 0x1b4)).   
Definition GR_120 : Z := (addr! (AddrUS.f_gz_read + 0x120)).   
Definition GR_13c : Z := (addr! (AddrUS.f_gz_read + 0x13c)).   
Definition GR_15c : Z := (addr! (AddrUS.f_gz_read + 0x15c)).   
Definition GR_168 : Z := (addr! (AddrUS.f_gz_read + 0x168)).   
Definition GR_17c : Z := (addr! (AddrUS.f_gz_read + 0x17c)).   
Definition GR_184 : Z := (addr! (AddrUS.f_gz_read + 0x184)).   
Definition GR_194 : Z := (addr! (AddrUS.f_gz_read + 0x194)).   
Definition GR_1a4 : Z := (addr! (AddrUS.f_gz_read + 0x1a4)).   
Definition GR_1bc : Z := (addr! (AddrUS.f_gz_read + 0x1bc)).   
Definition GR_1c0 : Z := (addr! (AddrUS.f_gz_read + 0x1c0)).   
Definition GR_1d0 : Z := (addr! (AddrUS.f_gz_read + 0x1d0)).   
Definition GR_1fc : Z := (addr! (AddrUS.f_gz_read + 0x1fc)).   
Definition GR_224 : Z := (addr! (AddrUS.f_gz_read + 0x224)).   

Lemma gr_land7 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
Lemma gr_zx32 : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma gr_sextw : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r mod 18446744073709551616 + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Lemma gr_sextw0 : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Ltac gr_sext r := first [ rewrite (gr_sextw r ltac:(lia)) | rewrite (gr_sextw0 r ltac:(lia)) | idtac ].

Section GrHead.

  Lemma gr_pro0 : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 80 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -80, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -80) ->
       rw_cells psegsUS m' (SP + -80) [CB 16 j; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -80)) x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_1b4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_read) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold GR_1b4 in *.
    pose proof (munch_refl [(SP + -80, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 80%nat ST.
    do 9 zstep.
    zstep. first [br_t G; try clear G | if_true].
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gr_pro : forall (Q : machine_state -> Prop) (SP lo p len buf skip : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 80 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> 0 < len < 2^64 -> 0 <= buf < 2^64 -> 0 <= skip < 2^64 ->
    (p + 248 <= lo \/ SP <= p) -> rw_cells psegsUS m (p + 112) [C8 (wz skip)] ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -80, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -80) ->
       rw_cells psegsUS m' (SP + -80) [CB 16 j; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -80)) x3 x4 x5 x6 x7 (wz p) x9 (wz skip) (wz buf) (wz len) x13 x14 x15 x16 x17
                             (wz len) (wz buf) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_40) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz buf) (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_read) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 LR BR SR SEP CS K. unfold GR_40 in *.
    pose proof (munch_refl [(SP + -80, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 80%nat ST.
    do 9 zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (gr_land7 p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep.
    eapply K; eassumption.
  Qed.

  Lemma gr_40z : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_54) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_40) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_40, GR_54 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_40s : forall (Q : machine_state -> Prop) (p skip : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < skip < 2^64 ->
    evt psegsUS Q (MS (mkR (wz GR_4c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_skip) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz skip) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_40) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SR K. unfold GR_40, GR_4c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gr_4cm1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1b4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_4c, GR_1b4 in *.
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_4c : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_54) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GR_4c, GR_54 in *.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma gr_54 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1))
                          (wz 4294967295) (wz 1) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_64) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GR_54) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_54, GR_64 in *.
    do 4 zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

   
  Lemma gr_64a : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= len < 4294967295 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz len) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20
                          (wz 4294967295) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_70) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 (wz 4294967295) x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_64) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GR_64, GR_70 in *.
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_64b : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    4294967295 <= len < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4294967295) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20
                          (wz 4294967295) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_70) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 (wz 4294967295) x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_64) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GR_64, GR_70 in *.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.
End GrHead.

 
Lemma gr_ptr_ok : forall a n, 0 < a -> 0 <= n -> a + n < 2^64 -> (a + n <? 1) = false.
Proof. intros a n A N B. apply Z.ltb_ge. lia. Qed.
 
Lemma gr_seqz_ne0 : forall r, -2^31 <= r < 2^31 -> r <> 0 -> (r mod 18446744073709551616 <? 1) = false.
Proof. intros r R N. apply Z.ltb_ge. Z.div_mod_to_equations. lia. Qed.



Section GrCopy.

  Lemma gr_70z : forall (Q : machine_state -> Prop) (p sp n : Z) (w12 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->0 <= n < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m p [C4 (wz 0)] -> rw_cells psegsUS m (sp + 12) [C4 w12] ->
    (forall (m' : word -> option byte),
       munch [(sp + 12, sp + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (sp + 12) [C4 (wz n)] ->
       evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz n) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_12c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP NR MI CH C12 K. unfold GR_70, GR_12c in *.
    pose proof (munch_refl [(sp + 12, sp + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gr_70ge : forall (Q : machine_state -> Prop) (p sp n have buf next : Z) (w12 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->0 <= n < 2^31 -> 0 < have < 2^31 -> n <= have ->
    0 <= buf < 2^64 -> 0 <= next < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m p [C4 (wz have)] -> rw_cells psegsUS m (p + 8) [C8 (wz next)] ->
    rw_cells psegsUS m (sp + 12) [C4 w12] ->
    (forall (m' : word -> option byte) (y12 : word),
       munch [(sp + 12, sp + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (sp + 12) [C4 (wz n)] ->
       evt psegsUS Q (MS (mkR (wz GR_a0) (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz buf) (wz next) (wz n) x13 x14 x15 x16 x17
                             x18 (wz buf) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 (wz buf) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP NR HR LE BR XR MI CH CN C12 K. unfold GR_70, GR_a0 in *.
    pose proof (munch_refl [(sp + 12, sp + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small have ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (gr_sextw0 n ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep.
    zstep. zstep.
    try rewrite (Z.mod_small n 18446744073709551616) by lia.
    try rewrite (Z.mod_small n 4294967296) by lia.
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma gr_70lt : forall (Q : machine_state -> Prop) (p sp n have buf next : Z) (w12 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->0 <= n < 2^31 -> 0 < have < 2^31 -> have < n ->
    0 <= buf < 2^64 -> 0 <= next < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m p [C4 (wz have)] -> rw_cells psegsUS m (p + 8) [C8 (wz next)] ->
    rw_cells psegsUS m (sp + 12) [C4 w12] ->
    (forall (m' : word -> option byte),
       munch [(sp + 12, sp + 16); (sp + 12, sp + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (sp + 12) [C4 (wz have)] ->
       evt psegsUS Q (MS (mkR (wz GR_a0) (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz buf) (wz next) (wz have) x13 x14 x15 x16 x17
                             x18 (wz buf) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 (wz buf) x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_70) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP NR HR LT BR XR MI CH CN C12 K. unfold GR_70, GR_a0 in *.
    pose proof (munch_refl [(sp + 12, sp + 16); (sp + 12, sp + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small have ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. gr_sext n.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep.
    zstep. zstep.
    try rewrite (Z.mod_small have 18446744073709551616) by lia.
    try rewrite (Z.mod_small have 4294967296) by lia.
    zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma gr_a0z : forall (Q : machine_state -> Prop) (p sp n have next : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->
    0 <= n <= have -> have < 2^31 -> 0 < next -> next + n < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (sp + 12) [C4 (wz n)] -> rw_cells psegsUS m p [C4 (wz have)] ->
    rw_cells psegsUS m (p + 8) [C8 (wz next)] -> rw_cells psegsUS m (p + 120) [C4 (wz 0)] ->
    (forall (m' : word -> option byte) (y12 y13 : word),
       munch [(p, p + 4); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz (have - n))] -> rw_cells psegsUS m' (p + 8) [C8 (wz (next + n))] ->
       evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz n) y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_dc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_a0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP NR HR X0 XB MI C12 CH CN CE K. unfold GR_a0, GR_dc in *.
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (gr_zx32 n ltac:(lia)).
    zstep.
    zstep. try rewrite (Z.mod_small (next + n)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? next) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gr_ptr_ok next n X0 ltac:(lia) XB). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small have ltac:(lia)).
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. rewrite (swrap32_id (have - n) ltac:(lia)).
    zstep. zstep.
    zstep. zstep.
    try change z64 with (wz 0).
    eapply K; eassumption.
  Qed.

  Lemma gr_a0e : forall (Q : machine_state -> Prop) (p sp n have next err : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->
    0 <= n <= have -> have < 2^31 -> 0 < next -> next + n < 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (sp + 12) [C4 (wz n)] -> rw_cells psegsUS m p [C4 (wz have)] ->
    rw_cells psegsUS m (p + 8) [C8 (wz next)] -> rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    (forall (m' : word -> option byte) (y12 y13 : word),
       munch [(p, p + 4); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz (have - n))] -> rw_cells psegsUS m' (p + 8) [C8 (wz (next + n))] ->
       evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) (wz n) y12 y13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_dc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_a0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP NR HR X0 XB ER EN MI C12 CH CN CE K. unfold GR_a0, GR_dc in *.
    pose proof (munch_refl [(p, p + 4); (p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (gr_zx32 n ltac:(lia)).
    zstep.
    zstep. try rewrite (Z.mod_small (next + n)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? next) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gr_ptr_ok next n X0 ltac:(lia) XB). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small have ltac:(lia)).
    zstep. rewrite (sx32_small err ER).
    zstep. rewrite (swrap32_id (have - n) ltac:(lia)).
    zstep. zstep.
    zstep. rewrite (gr_seqz_ne0 err ER EN). cbn [Z.b2z].
    zstep.
    eapply K; eassumption.
  Qed.
End GrCopy.

 
Lemma gr_lts : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 63) with 9223372036854775808 in Ha, Hb.
  rewrite (Z.mod_small (a + 9223372036854775808)) by lia. rewrite (Z.mod_small (b + 9223372036854775808)) by lia.
  f_equal; lia.
Qed.

 
Lemma gr_lxor63 : forall a, 0 <= a < 2^63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a A.
  assert (E : Z.land a (Z.ones 63) = a) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (L : Z.land a 9223372036854775808 = 0).
  { rewrite <- E, <- Z.land_assoc. replace (Z.land (Z.ones 63) 9223372036854775808) with 0 by reflexivity.
    apply Z.land_0_r. }
  rewrite (Z.add_nocarry_lxor a 9223372036854775808 L). reflexivity.
Qed.

Section GrUpdate.

  

  Lemma gr_dc : forall (Q : machine_state -> Prop) (p n buf pos len got : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= n < 2^31 -> 0 < buf -> buf + n < 2^64 -> 0 <= pos -> pos + n < 2^63 ->
    n <= len < 2^64 -> 0 <= got -> got + n < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word),
       munch [(p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 16) [C8 (wz (pos + n))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (got + n)) x10 y11 y12 y13 y14 y15 x16 x17 (wz (len - n))
                             (wz (buf + n)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_120) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz got) x10 (wz n) x12 x13 x14 x15 x16 x17 (wz len) (wz buf) x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_dc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NR B0 BB S0 SB LR G0 GB MI CS K. unfold GR_dc, GR_120 in *.
    pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep.
    try rewrite (Z.mod_small n 18446744073709551616) by lia.
    try rewrite (Z.mod_small n 4294967296) by lia.
    zstep. try rewrite (Z.mod_small (buf + n)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? buf) with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite (gr_ptr_ok buf n B0 ltac:(lia) BB). cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. try rewrite (Z.mod_small (pos + n)) by lia.
    zstep. rewrite (gr_lxor63 (pos + n) ltac:(lia)), (gr_lxor63 pos ltac:(lia)).
    replace (pos + n + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    zstep. rewrite (gr_lxor63 n ltac:(lia)).
    replace (n + 9223372036854775808 <? 0 + 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (len - n)) by lia.
    zstep. try rewrite (Z.mod_small (got + n)) by lia.
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gr_120z : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_120, GR_1bc in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_120l : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < len < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_64) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GR_120, GR_64 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_120s : forall (Q : machine_state -> Prop) (len a : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < len < 2^64 -> -2^31 <= a < 2^31 -> a <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz a) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1bc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz a) x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR AR AN K. unfold GR_120, GR_1bc in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.
End GrUpdate.



 
Lemma gr_sllw1 : forall s, 0 <= s < 2^30 -> bv_swrap 32 (Z.shiftl s 1) = 2 * s.
Proof.
  intros s S. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. rewrite Z.mul_comm.
  apply swrap32_id. lia.
Qed.

Section GrFetch.

  Lemma gr_12c0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 88) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_13c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_12c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CE K. unfold GR_12c, GR_13c in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_12ce : forall (Q : machine_state -> Prop) (p eof : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= eof < 2^31 -> eof <> 0 ->
    rw_cells psegsUS m (p + 88) [C4 (wz eof)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1fc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_12c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER EN CE CA K. unfold GR_12c, GR_1fc in *.
    zstep. rewrite (sx32_small eof ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_12ca : forall (Q : machine_state -> Prop) (p eof ain : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= eof < 2^31 -> eof <> 0 -> -2^31 <= ain < 2^31 -> ain <> 0 ->
    rw_cells psegsUS m (p + 88) [C4 (wz eof)] -> rw_cells psegsUS m (p + 144) [C4 (wz ain)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz ain) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_13c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_12c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER EN AR AN CE CA K. unfold GR_12c, GR_13c in *.
    zstep. rewrite (sx32_small eof ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small ain AR).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma gr_13cl : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 72) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GR_15c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_fetch) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_13c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CH K. unfold GR_13c, GR_15c in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gr_13cd : forall (Q : machine_state -> Prop) (p how size n : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= how < 2^31 -> how <> 0 -> 0 <= size < 2^30 -> 0 <= n < 2^31 -> 2 * size <= n ->
    rw_cells psegsUS m (p + 72) [C4 (wz how)] -> rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz n) (wz how) (wz n) (wz (2 * size)) x14 x15 x16 x17 x18 x19
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_168) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_13c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN SR NR LE CH CS K. unfold GR_13c, GR_168 in *.
    zstep. rewrite (sx32_small how HR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small size ltac:(lia)).
    zstep. gr_sext n.
    zstep. rewrite (gr_sllw1 size ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_13cf : forall (Q : machine_state -> Prop) (p how size n : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= how < 2^31 -> how <> 0 -> 0 <= size < 2^30 -> 0 <= n < 2^31 -> n < 2 * size ->
    rw_cells psegsUS m (p + 72) [C4 (wz how)] -> rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR (wz GR_15c) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz how) (wz n) (wz (2 * size)) x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_fetch) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_13c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN SR NR LT CH CS K. unfold GR_13c, GR_15c in *.
    zstep. rewrite (sx32_small how HR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small size ltac:(lia)).
    zstep. gr_sext n.
    zstep. rewrite (gr_sllw1 size ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gr_15cm1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1)) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_184) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1)) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_15c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_15c, GR_184 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_15c : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1)) x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (-1)) x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_15c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GR_15c, GR_120 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

  Lemma gr_168d : forall (Q : machine_state -> Prop) (how : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= how < 2^31 -> how <> 1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz how) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz 1) x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_194) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz how) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz 1) x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_168) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros HR HN K. unfold GR_168, GR_194 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_168c : forall (Q : machine_state -> Prop) (p sp buf : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= sp -> sp + 16 <= 2^64 ->
    evt psegsUS Q (MS (mkR (wz GR_17c) (wz sp) x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz buf) x12 (wz (sp + 12)) x14 x15 x16
                          x17 x18 (wz buf) x20 x21 (wz 1) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_load) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 x10 (wz 1) x12 x13 x14 x15 x16 x17 x18 (wz buf) x20 x21
                          (wz 1) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_168) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros S0 SB K. unfold GR_168, GR_17c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (sp + 12)) by lia.
    zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma gr_17c : forall (Q : machine_state -> Prop) (sp g : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 <= sp -> sp + 16 <= 2^64 -> -2^31 <= g < 2^31 -> rw_cells psegsUS m (sp + 12) [C4 (wz g)] ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 (wz g) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_dc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_17c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros S0 SB GR CG K. unfold GR_17c, GR_dc in *.
    zstep. rewrite (sx32_small g GR).
    zstep.
    exact K.
  Qed.

  Lemma gr_184h : forall (Q : machine_state -> Prop) (p have : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> 0 < have < 2^31 -> rw_cells psegsUS m p [C4 (wz have)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_184) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR CH K. unfold GR_184, GR_120 in *.
    zstep. rewrite (sx32_small have ltac:(lia)).
    zstep. try rewrite (Z.mod_small have 18446744073709551616) by lia.
    replace (0 <? have) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
    zstep. zstep.
    exact K.
  Qed.

  Lemma gr_184z : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m p [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_120) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_184) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CH K. unfold GR_184, GR_120 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma gr_194 : forall (Q : machine_state -> Prop) (p buf n : Z) (w160 w168 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= buf < 2^64 -> 0 <= n < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 160) [C8 w160] -> rw_cells psegsUS m (p + 168) [C4 w168] ->
    (forall (m' : word -> option byte),
       munch [(p + 160, p + 168); (p + 168, p + 172)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 160) [C8 (wz buf)] -> rw_cells psegsUS m' (p + 168) [C4 (wz n)] ->
       evt psegsUS Q (MS (mkR (wz GR_1a4) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 (wz buf) x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_decomp) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 (wz buf) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_194) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB BR NR MI C160 C168 K. unfold GR_194, GR_1a4 in *.
    pose proof (munch_refl [(p + 160, p + 168); (p + 168, p + 172)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  Lemma gr_1a4 : forall (Q : machine_state -> Prop) (p sp have : Z) (w12 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= sp -> sp + 16 <= 2^64 -> (p + 248 <= sp \/ sp + 16 <= p) ->
    -2^31 <= have < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m p [C4 (wz have)] -> rw_cells psegsUS m (sp + 12) [C4 w12] ->
    (forall (m' : word -> option byte),
       munch [(p, p + 4); (sp + 12, sp + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' p [C4 (wz 0)] -> rw_cells psegsUS m' (sp + 12) [C4 (wz have)] ->
       evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 x10 (wz have) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_dc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1a4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB S0 SB SEP HR MI CH C12 K. unfold GR_1a4, GR_dc in *.
    pose proof (munch_refl [(p, p + 4); (sp + 12, sp + 16)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small have HR).
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.
End GrFetch.

Section GrExit.

  Lemma gr_1b4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1d0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GR_1b4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_1b4, GR_1d0 in *.
    zstep. zstep.
    try change z64 with (wz 0).
    exact K.
  Qed.

  Lemma gr_1bcz : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1d0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_1bc, GR_1d0 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_1bcn : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < len < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz len) x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1bc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros LR K. unfold GR_1bc, GR_1c0 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  Lemma gr_1c0z : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 88) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1d0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CE K. unfold GR_1c0, GR_1d0 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_1c0e : forall (Q : machine_state -> Prop) (p eof : Z) (w92 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= eof < 2^31 -> eof <> 0 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 88) [C4 (wz eof)] -> rw_cells psegsUS m (p + 92) [C4 w92] ->
    (forall (m' : word -> option byte),
       munch [(p + 92, p + 96)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 92) [C4 (wz 1)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31)
              F (wz GR_1d0) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER EN MI CE C92 K. unfold GR_1c0, GR_1d0 in *.
    pose proof (munch_refl [(p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small eof ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gr_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte)
      (r1 r8 r9 r18 r19 r20 r21 r22 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -80) -> lo <= SP + -80 ->
    rw_cells psegsUS m (SP + -80) [CB 16 j; C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x9 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -80)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1d0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GR_1d0 in *.
    do 6 zstep.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gr_1fcn : forall (Q : machine_state -> Prop) (p how : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= how < 2^31 -> how <> 2 -> rw_cells psegsUS m (p + 72) [C4 (wz how)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz how) (wz 2) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1fc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB HR HN CH K. unfold GR_1fc, GR_1c0 in *.
    zstep. rewrite (sx32_small how HR).
    zstep.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_1fce : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 ->
    rw_cells psegsUS m (p + 72) [C4 (wz 2)] -> rw_cells psegsUS m (p + 120) [C4 (wz err)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz err) (wz 2) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1fc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB ER EN CH CE K. unfold GR_1fc, GR_1c0 in *.
    zstep. rewrite (sx32_small 2 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  Lemma gr_1fcg : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    0 < p -> p + 248 <= 2^64 -> rw_cells psegsUS m (p + 72) [C4 (wz 2)] -> rw_cells psegsUS m (p + 120) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR (wz GR_224) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-5)) (wz AddrUS.a_gz_read_1) x13 x14 x15
                          x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GR_1fc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CH CE K. unfold GR_1fc, GR_224 in *.
    zstep. rewrite (sx32_small 2 ltac:(lia)).
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    exact K.
  Qed.

  Lemma gr_224 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GR_1c0) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GR_224) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GR_224, GR_1c0 in *.
    zstep.
    exact K.
  Qed.
End GrExit.
