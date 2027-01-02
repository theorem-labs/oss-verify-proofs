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

Definition GWR_24 : Z := (addr! (AddrUS.f_gz_write + 0x24)).
Definition GWR_40 : Z := (addr! (AddrUS.f_gz_write + 0x40)).
Definition GWR_4c : Z := (addr! (AddrUS.f_gz_write + 0x4c)).     
Definition GWR_54 : Z := (addr! (AddrUS.f_gz_write + 0x54)).
Definition GWR_64 : Z := (addr! (AddrUS.f_gz_write + 0x64)).     
Definition GWR_6c : Z := (addr! (AddrUS.f_gz_write + 0x6c)).
Definition GWR_7c : Z := (addr! (AddrUS.f_gz_write + 0x7c)).     
Definition GWR_16c : Z := (addr! (AddrUS.f_gz_write + 0x16c)).   
Definition GWR_21c : Z := (addr! (AddrUS.f_gz_write + 0x21c)).   

 
Lemma land7_aligned_w : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.

 
Lemma zx32_small_w : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section WrHead.

   
  Lemma wr_pro : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 64 ->
    (forall (m' : word -> option byte),
       munch [(SP + -64, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -64) ->
       rw_cells psegsUS m' (SP + -64) [C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR x1 (wz (SP + -64)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_24) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_write) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold GWR_24 in *.
    pose proof (munch_refl [(SP + -64, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 64%nat ST.
    do 9 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_len0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_24) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GWR_24, GWR_21c in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_ptr : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> 0 < len < 2^64 -> -2^31 <= size < 2^31 ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 (wz len) x13 x14 x15 x16 x17 x11 x19 x20 x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_40) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_24) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB P8 LR SR CS K. unfold GWR_24, GWR_40 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. rewrite (land7_aligned_w p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    rewrite (sx32_small size SR).
    exact K.
  Qed.

   
  Lemma wr_sz0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GWR_4c) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_init) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_40) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GWR_40, GWR_4c in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_sznz : forall (Q : machine_state -> Prop) (size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= size < 2^31 -> size <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_54) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_40) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros SR SN K. unfold GWR_40, GWR_54 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_iok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_54) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_4c, GWR_54 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_ierr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GWR_4c, GWR_21c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_sk0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsUS m (p + 112) [C8 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_54) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CK K. unfold GWR_54, GWR_6c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_sknz : forall (Q : machine_state -> Prop) (p skip : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^63 <= skip < 2^63 -> skip <> 0 ->
    rw_cells psegsUS m (p + 112) [C8 (wz skip)] ->
    evt psegsUS Q (MS (mkR (wz GWR_64) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_zero) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_54) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SR SN CK K. unfold GWR_54, GWR_64 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_zok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_6c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_64) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_64, GWR_6c in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_zerr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_64) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GWR_64, GWR_21c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_dir : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= size < 2^32 -> 0 <= len < 2^64 -> size <= len ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_16c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_6c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SR LR LE CS K. unfold GWR_6c, GWR_16c in *.
    zstep. rewrite (zx32_small_w size SR).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_buf : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= size < 2^32 -> 0 <= len < 2^64 -> len < size ->
    rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz len)
                          (wz (-1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_7c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_6c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB SR LR LT CS K. unfold GWR_6c, GWR_7c in *.
    zstep. rewrite (zx32_small_w size SR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 r9 r18 r19 r20 r21 r22 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -64) -> lo <= SP + -64 ->
    rw_cells psegsUS m (SP + -64) [C8 r22; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x8 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 r22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -64)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GWR_21c in *.
    do 11 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End WrHead.



Definition GWR_a4 : Z := (addr! (AddrUS.f_gz_write + 0xa4)).
Definition GWR_104 : Z := (addr! (AddrUS.f_gz_write + 0x104)).   

 
Lemma mod64_32_w : forall a b,
  ((a mod 18446744073709551616 - b) mod 18446744073709551616) mod 4294967296 = (a - b) mod 2^32.
Proof. intros a b. Z.div_mod_to_equations. lia. Qed.

 
Lemma mod64_mod32_w : forall x, (x mod 18446744073709551616) mod 4294967296 = x mod 2^32.
Proof. intros x. Z.div_mod_to_equations. lia. Qed.

 
Lemma room_w : forall size t inb, 0 <= size - (t - inb) mod 2^32 < 2^32 ->
  (bv_swrap 32 (size - (t - inb) mod 18446744073709551616) mod 18446744073709551616) mod 4294967296
  = size - (t - inb) mod 2^32.
Proof.
  intros size t inb H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2 ^ 32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Section WrLoopIn.

   
  Lemma wr_lav : forall (Q : machine_state -> Prop) (p avail nexti : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < avail < 2^32 -> 0 <= nexti -> nexti + avail < 2^64 ->
    rw_cells psegsUS m (p + 144) [C4 (wz avail)] -> rw_cells psegsUS m (p + 136) [C8 (wz nexti)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz (nexti + avail)) (wz nexti) x12 x13 x14 x15 x16 x17 x18 x19 x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_a4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_7c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AV NX NW CA CN K. unfold GWR_7c, GWR_a4 in *.
    zstep. rewrite (zx32_small_w avail ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    try rewrite (Z.mod_small (nexti + avail)) by lia.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_la0 : forall (Q : machine_state -> Prop) (p inb : Z) (w136 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz 0)] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz inb) (wz inb) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_a4) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_7c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IB MI CA CN CI K. unfold GWR_7c, GWR_a4 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (zx32_small_w 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep.
    rewrite ?Z.add_0_r, ?Z.add_0_l. rewrite ?(Z.mod_small inb) by lia.
    zstep. first [br_f G; try clear G | if_false].
    eapply K; eassumption.
  Qed.

   
  Lemma wr_lcp : forall (Q : machine_state -> Prop) (p inb size t bse n buf : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < bse < 2^64 -> 0 < t < 2^64 -> 0 < inb ->
    inb + (t - inb) mod 2^32 < 2^64 ->
    0 <= size < 2^31 -> (t - inb) mod 2^32 <= size -> 0 <= n < 2^64 ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 40) [C4 (wz size)] ->
    evt psegsUS Q (MS (mkR (wz GWR_104) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz (inb + (t - inb) mod 2^32)) (wz buf)
                          (wz (Z.min n (size - (t - inb) mod 2^32))) (wz 0) x14 x15 x16 x17 (wz buf)
                          (wz (Z.min n (size - (t - inb) mod 2^32))) (wz n) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_memcpy) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz t) (wz bse) x12 x13 x14 x15 x16 x17 (wz buf) x19 (wz n) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_a4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB BR TR IB0 NW SR HS NR CI CS K. unfold GWR_a4, GWR_104 in *.
    zstep. zstep. zstep.
    replace (0 <? bse) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (t <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    rewrite (mod64_mod32_w (t - inb)).
    set (hv := (t - inb) mod 2^32) in *.
    assert (HV0 : 0 <= hv < 2^32) by (subst hv; apply Z.mod_pos_bound; lia).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? inb) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (hv + inb <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small size ltac:(lia)).
    do 3 zstep.
    rewrite (room_w size t inb ltac:(subst hv; lia)). fold hv.
    rewrite (Z.add_comm hv inb).
    set (room := size - hv) in *.
    destruct (Z.lt_ge_cases n room) as [LT|GE].
    - zstep. zstep. first [br_t G; try clear G | if_true].
      zstep. zstep. zstep.
      replace (Z.min n room) with n in K by lia.
      exact K.
    - zstep. zstep. first [br_f G; try clear G | if_false].
      zstep. zstep. zstep. zstep.
      replace (Z.min n room) with room in K by lia.
      exact K.
  Qed.
End WrLoopIn.



Definition GWR_140 : Z := (addr! (AddrUS.f_gz_write + 0x140)).
Definition GWR_154 : Z := (addr! (AddrUS.f_gz_write + 0x154)).   

 
Lemma land_pow63_small_w : forall y, 0 <= y < 2 ^ 63 -> Z.land y 9223372036854775808 = 0.
Proof.
  intros y Hy. change 9223372036854775808 with (2 ^ 63).
  rewrite <- (Z.mod_small y (2 ^ 63) Hy). rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc. change (Z.land (Z.ones 63) (2 ^ 63)) with 0. apply Z.land_0_r.
Qed.
Lemma lxor_add63_w : forall y, 0 <= y < 2 ^ 63 -> Z.lxor y 9223372036854775808 = y + 9223372036854775808.
Proof. intros y Hy. symmetry. apply Z.add_nocarry_lxor. apply land_pow63_small_w. exact Hy. Qed.

 
Lemma tail_res_w : forall again x, -2^31 <= again < 2^31 -> 0 <= x < 2^64 ->
  Z.land ((Z.b2z (again mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) x
  = (if again =? 0 then 0 else x).
Proof.
  intros again x AR XR. destruct (Z.eqb_spec again 0) as [->|NE].
  - change ((Z.b2z (0 mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
  - replace (again mod 18446744073709551616 <? 1) with false
      by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
    change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section WrLoopUpd.

   
  Lemma wr_lcu : forall (Q : machine_state -> Prop) (p avail pos copy buf : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= avail -> 0 <= copy -> avail + copy < 2^31 -> 0 <= pos -> pos + copy < 2^63 ->
    0 < buf -> buf + copy < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz avail)] -> rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (y10 y11 y13 : word),
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 144) [C4 (wz (avail + copy))] -> rw_cells psegsUS m' (p + 16) [C8 (wz (pos + copy))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) y10 y11 (wz (avail + copy)) y13 x14 x15 x16 x17 (wz buf)
                             (wz copy) x20 x21 (wz (buf + copy)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_140) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf) (wz copy) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_104) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AV0 CP0 AC PS0 PC BF0 BC MI CA CP K. unfold GWR_104, GWR_140 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small avail ltac:(lia)).
    do 6 zstep.
    rewrite (lxor_add63_w (pos + copy) ltac:(lia)), (lxor_add63_w pos ltac:(lia)), (lxor_add63_w copy ltac:(lia)).
    replace (pos + copy + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    replace (copy + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (buf + copy)) by lia.
    zstep.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    replace (0 <? buf) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (buf + copy <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z Z.lxor].
    zstep. first [br_f G; try clear G | if_false].
    eapply K; eassumption.
  Qed.

   
  Lemma wr_ldone : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz n) (wz 0) x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz n) (wz n) x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros NR K. unfold GWR_140, GWR_21c in *.
    zstep. rewrite Z.sub_diag.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_lmore : forall (Q : machine_state -> Prop) (p n copy : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= copy < n -> n < 2^64 ->
    evt psegsUS Q (MS (mkR (wz GWR_154) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 (wz copy)
                          (wz (n - copy)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz copy) (wz n) x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_140) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros CR NR K. unfold GWR_140, GWR_154 in *.
    zstep. try rewrite (Z.mod_small (n - copy)) by lia.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_lrok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x22 x19 x20 (wz (-1)) x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_7c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (-1)) x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_154) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_154, GWR_7c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_lrerr : forall (Q : machine_state -> Prop) (p len n again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= n <= len -> len < 2^64 -> -2^31 <= again < 2^31 ->
    rw_cells psegsUS m (p + 76) [C4 (wz again)] ->
    (forall y10 y11 : word,
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz (if again =? 0 then 0 else len - n)) (wz p) y10 y11 x12 x13 x14 x15
                             x16 x17 x22 x19 (wz n) (wz (-1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_21c) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz n) (wz (-1))
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_154) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB NR LR AR CA K. unfold GWR_154, GWR_21c in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    do 5 zstep.
    rewrite (tail_res_w again (len - n) AR ltac:(lia)).
    eapply K.
  Qed.
End WrLoopUpd.



Definition GWR_180 : Z := (addr! (AddrUS.f_gz_write + 0x180)).   
Definition GWR_188 : Z := (addr! (AddrUS.f_gz_write + 0x188)).
Definition GWR_198 : Z := (addr! (AddrUS.f_gz_write + 0x198)).   
Definition GWR_1b4 : Z := (addr! (AddrUS.f_gz_write + 0x1b4)).   

Section WrDirect.

   
  Lemma wr_d0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsUS m (p + 144) [C4 (wz 0)] ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_188) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_16c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB CA K. unfold GWR_16c, GWR_188 in *.
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_d1 : forall (Q : machine_state -> Prop) (p avail : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= avail < 2^31 -> avail <> 0 ->
    rw_cells psegsUS m (p + 144) [C4 (wz avail)] ->
    evt psegsUS Q (MS (mkR (wz GWR_180) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_16c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AR AN CA K. unfold GWR_16c, GWR_180 in *.
    zstep. rewrite (sx32_small avail AR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_d1ok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_188) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GWR_180) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_180, GWR_188 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_d1err : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_21c) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GWR_180) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GWR_180, GWR_21c in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_dset : forall (Q : machine_state -> Prop) (p len : Z) (w136 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 x18] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) (wz (-1))
                             (wz (2^32 - 1)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_198) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_188) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB MI CN K. unfold GWR_188, GWR_198 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    do 4 zstep.
    change 4294967295 with (2^32 - 1).
    eapply K; eassumption.
  Qed.

   
  Lemma wr_dsl : forall (Q : machine_state -> Prop) (p left : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < left < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte),
       munch [(p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 144) [C4 (wz (Z.min left (2^32 - 1)))] ->
       evt psegsUS Q (MS (mkR (wz GWR_1b4) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 (wz left) x19
                             (wz (2^32 - 1)) (wz (Z.min left (2^32 - 1))) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz left) x19 (wz (2^32 - 1)) x21
                          x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_198) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB LR MI CA K. unfold GWR_198, GWR_1b4 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    destruct (Z.lt_ge_cases left (2^32 - 1)) as [LT|GE].
    - replace (Z.min left (2^32 - 1)) with left in K by lia.
      zstep. zstep. first [br_t G; try clear G | if_true].
      zstep. zstep. zstep. zstep.
      change 4294967295 with (2^32 - 1).
      eapply K; eassumption.
    - replace (Z.min left (2^32 - 1)) with (2^32 - 1) in K by lia.
      zstep. zstep. change 4294967295 with (2^32 - 1). first [br_f G; try clear G | if_false].
      zstep. zstep. zstep. zstep. zstep.
      eapply K; eassumption.
  Qed.
End WrDirect.



Definition GWR_1e0 : Z := (addr! (AddrUS.f_gz_write + 0x1e0)).

Section WrDirectUpd.

   
  Lemma wr_dupd : forall (Q : machine_state -> Prop) (p n av pos left : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= av <= n -> n < 2^31 -> n <= left < 2^64 -> 0 <= pos -> pos + (n - av) < 2^63 ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 144) [C4 (wz av)] -> rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (y11 y12 y13 y14 : word),
       munch [(p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 y11 y12 y13 y14 x15 x16 x17 (wz (left - (n - av))) x19 x20
                             (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_1e0) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz left) x19 x20 (wz n) x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_1b4) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB AV NR LR PS0 PC MI CA CP K. unfold GWR_1b4, GWR_1e0 in *.
    pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. rewrite (sx32_small av ltac:(lia)).
    do 4 zstep.
    rewrite (swrap32_id (n - av) ltac:(lia)).
    rewrite (Z.mod_small (n - av) 18446744073709551616) by lia.
    rewrite (Z.mod_small (n - av) 4294967296) by lia.
    do 3 zstep.
    rewrite (lxor_add63_w (pos + (n - av)) ltac:(lia)), (lxor_add63_w pos ltac:(lia)), (lxor_add63_w (n - av) ltac:(lia)).
    replace (pos + (n - av) + 9223372036854775808 <? pos + 9223372036854775808) with false
      by (symmetry; apply Z.ltb_ge; lia).
    replace (n - av + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    try rewrite (Z.mod_small (left - (n - av))) by lia.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_dmore : forall (Q : machine_state -> Prop) (r left : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 -> 0 < left < 2^64 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_198) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_1e0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros RR RN LR K. unfold GWR_1e0, GWR_198 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_ddone : forall (Q : machine_state -> Prop) (p r inb : Z) (w136 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> -1 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 136) [C8 w136] ->
    (forall (m' : word -> option byte) (y10 : word),
       munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) y10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_21c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz r) x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (-1)) x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_1e0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN MI CI CN K. unfold GWR_1e0, GWR_21c in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [br_f G; try clear G | if_false].
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_derr : forall (Q : machine_state -> Prop) (p len left again inb : Z) (w136 w144 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= left <= len -> len < 2^64 -> -2^31 <= again < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m (p + 76) [C4 (wz again)] ->
    rw_cells psegsUS m (p + 136) [C8 w136] -> rw_cells psegsUS m (p + 144) [C4 w144] ->
    (forall (m' : word -> option byte) (y10 y11 : word),
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz inb)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz (if again =? 0 then 0 else len - left)) (wz p) y10 y11 x12 x13 x14
                             x15 x16 x17 (wz left) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GWR_21c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 (wz left) (wz (-1)) x20
                          x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GWR_1e0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB LR LN AR MI CI CA CN CV K. unfold GWR_1e0, GWR_21c in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. rewrite (sx32_small again AR).
    zstep. zstep.
    do 4 zstep.
    rewrite (tail_res_w again (len - left) AR ltac:(lia)).
    eapply K; eassumption.
  Qed.
End WrDirectUpd.
