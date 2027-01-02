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

Definition PUTC_14 : Z := (addr! (AddrUS.f_gzputc + 0x14)).
Definition PUTC_44 : Z := (addr! (AddrUS.f_gzputc + 0x44)).
Definition PUTC_50 : Z := (addr! (AddrUS.f_gzputc + 0x50)).      
Definition PUTC_54 : Z := (addr! (AddrUS.f_gzputc + 0x54)).      
Definition PUTC_64 : Z := (addr! (AddrUS.f_gzputc + 0x64)).      
Definition PUTC_68 : Z := (addr! (AddrUS.f_gzputc + 0x68)).      
Definition PUTC_78 : Z := (addr! (AddrUS.f_gzputc + 0x78)).
Definition PUTC_114 : Z := (addr! (AddrUS.f_gzputc + 0x114)).    

 
Lemma land7_aligned_pc : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.

Section PutcHead.

   
  Lemma putc_pro : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 32 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -32) ->
       rw_cells psegsUS m' (SP + -32) [CB 8 j; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_14) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gzputc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold PUTC_14 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 5 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma putc_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_114) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_14) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PUTC_14, PUTC_114 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_mode : forall (Q : machine_state -> Prop) (p mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= mode < 2^31 -> mode <> 31153 ->
    rw_cells psegsUS m (p + 24) [C4 (wz mode)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 (wz mode) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_114) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_14) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 MR MW CM K. unfold PUTC_14, PUTC_114 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_pc p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small mode MR).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_errE : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= err < 2^31 -> err <> 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x11 (wz p) (wz 0) x12 (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_114) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_14) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 ER EN CM CE CA K. unfold PUTC_14, PUTC_114 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_pc p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_pass0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] -> rw_cells psegsUS m (p + 120) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x11 (wz p) (wz 0) x12 (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_44) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_14) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 CM CE K. unfold PUTC_14, PUTC_44 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_pc p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_pass1 : forall (Q : machine_state -> Prop) (p err again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= err < 2^31 -> err <> 0 -> -2^31 <= again < 2^31 -> again <> 0 ->
    rw_cells psegsUS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsUS m (p + 120) [C4 (wz err)] -> rw_cells psegsUS m (p + 76) [C4 (wz again)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x11 (wz p) (wz again) x12 (wz 31153) (wz 31153) x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_44) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_14) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 ER EN AR AN CM CE CA K. unfold PUTC_14, PUTC_44 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (land7_aligned_pc p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep.
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma putc_pre : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_50) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_44) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PUTC_44, PUTC_50 in *.
    do 3 zstep.
    exact K.
  Qed.
End PutcHead.

Section PutcMid.

   
  Lemma putc_mid0 : forall (Q : machine_state -> Prop) (p c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsUS m (p + 112) [C8 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_54) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CK K. unfold PUTC_54, PUTC_78 in *.
    zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_mid1 : forall (Q : machine_state -> Prop) (p c skip : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^63 <= skip < 2^63 -> skip <> 0 ->
    rw_cells psegsUS m (p + 112) [C8 (wz skip)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz skip) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_64) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_54) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SR SN CK K. unfold PUTC_54, PUTC_64 in *.
    zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    zstep.
    exact K.
  Qed.

   
  Lemma putc_zok : forall (Q : machine_state -> Prop) (p c r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz r) (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_68) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold PUTC_68, PUTC_78 in *.
    zstep. zstep. zstep. zstep.
    first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma putc_zerr : forall (Q : machine_state -> Prop) (p c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz p) (wz (-1)) (wz (-1)) x13 x14 x15 x16 x17 x18 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_114) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz c) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_68) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold PUTC_68, PUTC_114 in *.
    zstep. zstep. zstep. zstep.
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.
End PutcMid.

Definition PUTC_c8 : Z := (addr! (AddrUS.f_gzputc + 0xc8)).      
Definition PUTC_12c : Z := (addr! (AddrUS.f_gzputc + 0x12c)).    

Lemma zx32_small_pc : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma swrap32_low_pc : forall x, 0 <= x mod 2^32 < 2^31 -> bv_swrap 32 x = x mod 2^32.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

 
Ltac ptr_bools :=
  repeat match goal with
         | |- context [ (0 <? ?x) ] => replace (0 <? x) with true by (symmetry; apply Z.ltb_lt; lia)
         | |- context [ (?x <? 1) ] => replace (x <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
         end;
  try change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.

 
Ltac ptr_bools0 :=
  repeat match goal with
         | |- context [ (0 <? ?x) ] => replace (0 <? x) with false by (symmetry; apply Z.ltb_ge; lia)
         | |- context [ (?x <? 1) ] => replace (x <? 1) with true by (symmetry; apply Z.ltb_lt; lia)
         end;
  try change (Z.lxor (Z.b2z false) (Z.b2z true)) with 1.

 
Ltac swrap0 :=
  lazymatch goal with
  | |- context [bv_swrap 32 ?e] =>
      replace (bv_swrap 32 e) with 0
        by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; cbn; Z.div_mod_to_equations; lia)
  end.

Section PutcSize.

   
  Lemma putc_size0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsUS m (p + 40) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_12c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CS K. unfold PUTC_78, PUTC_12c in *.
    zstep. zstep. zstep.
    rewrite (sx32_small 0 ltac:(lia)).
    first [br_t G; try clear G | if_true].
    exact K.
  Qed.

  

  Lemma putc_full : forall (Q : machine_state -> Prop) (p size avail nexti inb : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 < avail < 2^32 -> 0 < nexti -> nexti + avail < 2^64 ->
    0 <= inb < 2^64 ->
    size <= (nexti + avail - inb) mod 2^32 < 2^31 ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsUS m (p + 136) [C8 (wz nexti)] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz (nexti + avail))
                          (wz ((nexti + avail - inb) mod 2^32)) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_12c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX NA IB HV MI CS CA CN CI K. unfold PUTC_78, PUTC_12c in *.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. rewrite (zx32_small_pc avail ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep. ptr_bools.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    rewrite (swrap32_low_pc (nexti + avail - inb) ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma putc_fastA : forall (Q : machine_state -> Prop) (p size avail nexti inb : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 < avail < 2^32 -> 0 < nexti -> nexti + avail < 2^64 ->
    0 <= inb < 2^64 ->
    0 <= (nexti + avail - inb) mod 2^32 < size ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsUS m (p + 136) [C8 (wz nexti)] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz (nexti + avail))
                          (wz ((nexti + avail - inb) mod 2^32)) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_c8) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX NA IB HV MI CS CA CN CI K. unfold PUTC_78, PUTC_c8 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. rewrite (zx32_small_pc avail ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep. ptr_bools.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    rewrite (swrap32_low_pc (nexti + avail - inb) ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

  

  Lemma putc_fastA0 : forall (Q : machine_state -> Prop) (p size inb : Z) (w136 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 <= inb < 2^64 ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] -> rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    rw_cells psegsUS m (p + 136) [C8 w136] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x9 (wz size) (wz inb) (wz inb) (wz 0) x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_c8) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz PUTC_78) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SZ IB MI CS CA CN CI K. unfold PUTC_78, PUTC_c8 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. zstep.
    rewrite (sx32_small size ltac:(lia)).
    first [br_f G; try clear G | if_false].
    zstep. rewrite (zx32_small_pc 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    destruct (Z.eq_dec inb 0) as [I0 | I0]; [ptr_bools0 | ptr_bools].
    all: zstep; first [br_f G; try clear G | if_false].
    all: zstep; zstep; swrap0.
    all: zstep; first [br_f G; try clear G | if_false].
    all: eapply K; eassumption.
  Qed.
End PutcSize.

Definition PUTC_13c : Z := (addr! (AddrUS.f_gzputc + 0x13c)).    
Definition PUTC_140 : Z := (addr! (AddrUS.f_gzputc + 0x140)).    
Definition PUTC_154 : Z := (addr! (AddrUS.f_gzputc + 0x154)).    

Lemma le1_single_pc : forall v, exists b, le1 v = [b].
Proof.
  intros v. pose proof (length_le1 v) as L.
  destruct (le1 v) as [|b [|b' l]]; cbn in L; try discriminate; eauto.
Qed.

Lemma land255_mod64_pc : forall c, Z.land (c mod 18446744073709551616) 255 = Z.land c 255.
Proof.
  intros c. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lor_ones64_pc : forall x, 0 <= x < 2^64 -> Z.lor 18446744073709551615 x = 18446744073709551615.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
  destruct (Z.ltb_spec i 64) as [L|L].
  - rewrite Z.ones_spec_low by lia. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite <- (Z.mod_small x (2^64)) by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

 
Lemma lts_succ_pc : forall x, 0 <= x < 2^63 - 1 -> bv_lts (wz (x + 1)) (wz x) = false.
Proof.
  intros x Hx. unfold bv_lts. rewrite !zb_signed. rewrite !unsigned_lit by lia.
  replace (x + 1 <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (x <? 2^63) with true by (symmetry; apply Z.ltb_lt; lia).
  apply Z.ltb_ge. lia.
Qed.

Section PutcFast.

  

  Lemma putc_fastB : forall (Q : machine_state -> Prop) (p size avail t inb pos c have q : Z) (w0 : byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < size < 2^31 -> 0 <= avail < 2^31 - 1 -> 0 <= t < 2^64 -> 0 < inb < 2^64 ->
    0 <= pos < 2^63 - 1 -> 0 <= c < 2^64 ->
    have = (t - inb) mod 2^32 -> have < size -> q = inb + have -> q + 1 <= 2^64 ->
    (q + 1 <= p \/ p + 248 <= q) ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m q [C1 w0] -> rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (cb : byte),
       le1 (wz c) = [cb] ->
       munch [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' q [C1 cb] -> rw_cells psegsUS m' (p + 144) [C4 (wz (avail + 1))] ->
       rw_cells psegsUS m' (p + 16) [C8 (wz (pos + 1))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz c) (wz p) (wz c) (wz (Z.land c 255)) (wz pos) (wz (avail + 1))
                             (wz 0) x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_114) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz c) (wz p) (wz c) (wz size) (wz inb) (wz t) (wz have) x16
                          x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_c8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SZ AV NX IB PS CR HAVE HV QA IH SEP MI CB CA CP K. unfold PUTC_c8, PUTC_114 in *.
    pose proof (munch_refl [(q, q + 1); (p + 144, p + 148); (p + 16, p + 24)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    assert (H0 : 0 <= have) by (rewrite HAVE; apply Z.mod_pos_bound; lia).
    do 4 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (inb + ?e)] =>
      replace e with have by (rewrite HAVE; Z.div_mod_to_equations; lia) end.
    rewrite <- QA.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. ptr_bools.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    destruct (le1_single_pc (wz c)) as (cb & ECB).
    zstep. rewrite ECB. mem_after_store.
    zstep. zstep.
    rewrite (sx32_small avail ltac:(lia)) in *.
    zstep. zstep. zstep.
    zstep. if_false_by (lts_succ_pc pos ltac:(lia)).
    zstep. zstep.
    try rewrite unsigned_lit in * by lia.
    eapply K; eassumption.
  Qed.
End PutcFast.

Section PutcTail.

   
  Lemma putc_slow : forall (Q : machine_state -> Prop) (p c SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (forall (m' : word -> option byte) (cb : byte),
       le1 (wz c) = [cb] ->
       munch [(SP + -32, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -32) ->
       rw_cells psegsUS m' (SP + -32) [CB 7 (firstn 7 j); C1 cb; C8 r9; C8 r8; C8 r1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 (wz c) x9 (wz p) (wz (SP + -25)) (wz 1) x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz PUTC_13c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_12c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_12c, PUTC_13c in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    destruct (le1_single_pc (wz c)) as (cb & ECB).
    zstep. rewrite ECB. mem_after_store.
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma putc_sret_gen : forall (Q : machine_state -> Prop) (c n : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 -> 0 <= n < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9
                          (wz (Z.lor ((Z.b2z ((n + -1) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                                     (Z.land (c mod 18446744073709551616) 255)))
                          (wz (Z.land (c mod 18446744073709551616) 255))
                          x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_154) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros CR NR K. unfold PUTC_140, PUTC_154 in *.
    do 5 zstep.
    exact K.
  Qed.

   
  Lemma putc_sret1 : forall (Q : machine_state -> Prop) (c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz (Z.land c 255)) (wz (Z.land c 255)) x12 x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_154) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros CR K.
    apply putc_sret_gen; [exact CR | lia | ].
    lazymatch goal with |- context [Z.b2z ?b + -1] => replace (Z.b2z b + -1) with 0 by reflexivity end.
    rewrite (Z.mod_0_l 18446744073709551616) by lia. rewrite Z.lor_0_l. rewrite land255_mod64_pc.
    exact K.
  Qed.

   
  Lemma putc_sretF : forall (Q : machine_state -> Prop) (c n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= c < 2^31 -> 0 <= n < 2^64 -> n <> 1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz (-1)) (wz (Z.land c 255)) x12 x13 x14 x15 x16 x17 x18
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_154) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz c) x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz PUTC_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros CR NR N1 K.
    apply putc_sret_gen; [exact CR | exact NR | ].
    assert (B : (n + -1) mod 18446744073709551616 <? 1 = false)
      by (apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    lazymatch goal with |- context [Z.b2z ?b + -1] => replace (Z.b2z b + -1) with (-1) by (rewrite B; reflexivity) end.
    rewrite land255_mod64_pc.
    change ((-1) mod 18446744073709551616) with 18446744073709551615.
    assert (LB : 0 <= Z.land c 255 < 2^64).
    { change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound c (2^8) ltac:(lia)). lia. }
    rewrite (lor_ones64_pc (Z.land c 255) LB).
    replace (wz 18446744073709551615) with (wz (-1)) by (apply bv_eq; vm_compute; reflexivity).
    exact K.
  Qed.

   
  Lemma putc_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 8 j; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x12 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_114) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_114 in *.
    do 6 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma putc_epiS : forall (Q : machine_state -> Prop) (SP lo : Z) (j7 : list byte) (cb : byte) (r1 r8 r9 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsUS m (SP + -32) [CB 7 j7; C1 cb; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz PUTC_154) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold PUTC_154 in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End PutcTail.
