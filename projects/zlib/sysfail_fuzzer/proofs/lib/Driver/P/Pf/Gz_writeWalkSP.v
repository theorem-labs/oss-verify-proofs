(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition GWR_20 : Z := (addr! (AddrPS.f_gz_write + 0x20)).
Definition GWR_34 : Z := (addr! (AddrPS.f_gz_write + 0x34)).
Definition GWR_40 : Z := (addr! (AddrPS.f_gz_write + 0x40)).     
Definition GWR_48 : Z := (addr! (AddrPS.f_gz_write + 0x48)).
Definition GWR_58 : Z := (addr! (AddrPS.f_gz_write + 0x58)).     
Definition GWR_60 : Z := (addr! (AddrPS.f_gz_write + 0x60)).
Definition GWR_70 : Z := (addr! (AddrPS.f_gz_write + 0x70)).     
Definition GWR_110 : Z := (addr! (AddrPS.f_gz_write + 0x110)).   
Definition GWR_1b4 : Z := (addr! (AddrPS.f_gz_write + 0x1b4)).   

 
Lemma zx32_small_w : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section WrHead.

   
  Lemma wr_pro : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 64 ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(SP + -64, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -64) ->
       rw_cells psegsS m' (SP + -64) [CB 8 j; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -64)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                            x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GWR_20) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_write) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold GWR_20 in *.
    pose proof (munch_refl [(SP + -64, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 64%nat ST.
    do 8 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_len0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_1b4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_20) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWR_20, GWR_1b4 in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_ptr : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < len < 2^64 -> -2^31 <= size < 2^31 ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 (wz len) x13 x14 x15 x16 x17 x11 x19 x20 x21
                         x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_34) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_20) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB LR SR CS K. unfold GWR_20, GWR_34 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    rewrite (sx32_small size SR).
    exact K.
  Qed.

   
  Lemma wr_sz0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz GWR_40) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_init) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_34) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWR_34, GWR_40 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_sznz : forall (Q : machine_state -> Prop) (size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= size < 2^31 -> size <> 0 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_48) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_34) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros SR SN K. unfold GWR_34, GWR_48 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_iok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_48) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_40) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_40, GWR_48 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_ierr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_1b4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_40) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWR_40, GWR_1b4 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_sk0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 112) [C8 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_60) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_48) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CK K. unfold GWR_48, GWR_60 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_sknz : forall (Q : machine_state -> Prop) (p skip : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^63 <= skip < 2^63 -> skip <> 0 ->
    rw_cells psegsS m (p + 112) [C8 (wz skip)] ->
    evt psegsS Q (MS (mkR (wz GWR_58) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_zero) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_48) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SR SN CK K. unfold GWR_48, GWR_58 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_zok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_60) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_58) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_58, GWR_60 in *.
    zstep. zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma wr_zerr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz 0) x9 (wz (-1)) (wz (-1)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_1b4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_58) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWR_58, GWR_1b4 in *.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_dir : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= size < 2^32 -> 0 <= len < 2^64 -> size <= len ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_110) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_60) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SR LR LE CS K. unfold GWR_60, GWR_110 in *.
    zstep. rewrite (zx32_small_w size SR).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_buf : forall (Q : machine_state -> Prop) (p len size : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= size < 2^32 -> 0 <= len < 2^64 -> len < size ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz size) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz len)
                         (wz (-1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_70) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_60) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB SR LR LT CS K. unfold GWR_60, GWR_70 in *.
    zstep. rewrite (zx32_small_w size SR).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_epi : forall (Q : machine_state -> Prop) (SP lo : Z) (j : list byte) (r1 r8 r9 r18 r19 r20 r21 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -64) -> lo <= SP + -64 ->
    rw_cells psegsS m (SP + -64) [CB 8 j; C8 r21; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 x8 x11 x12 x13 x14 x15 x16 x17 r18 r19 r20 r21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -64)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_1b4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GWR_1b4 in *.
    do 10 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.
End WrHead.

Definition GWR_90 : Z := (addr! (AddrPS.f_gz_write + 0x90)).
Definition GWR_cc : Z := (addr! (AddrPS.f_gz_write + 0xcc)).     

 
Lemma swrap32_have_w : forall t inb,
  (bv_swrap 32 (t mod 18446744073709551616 - inb) mod 18446744073709551616) mod 4294967296 = (t - inb) mod 2^32.
Proof.
  intros t inb. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2 ^ 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma swrap32_room_w : forall size t inb, 0 <= size - (t - inb) mod 2^32 < 2^31 ->
  bv_swrap 32 (size - bv_swrap 32 (t mod 18446744073709551616 - inb) mod 18446744073709551616) = size - (t - inb) mod 2^32.
Proof.
  intros size t inb H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296 in *. change (Z.div 4294967296 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648 in *.
  Z.div_mod_to_equations. lia.
Qed.

Section WrLoopIn.

   
  Lemma wr_lav : forall (Q : machine_state -> Prop) (p av nx inb : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < av < 2^32 ->
    rw_cells psegsS m (p + 144) [C4 (wz av)] -> rw_cells psegsS m (p + 136) [C8 (wz nx)] ->
    rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz inb) (wz av) (wz nx) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_90) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AV CA CN CI K. unfold GWR_70, GWR_90 in *.
    zstep. rewrite (zx32_small_w av ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_la0 : forall (Q : machine_state -> Prop) (p inb : Z) (w136 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 144) [C4 (wz 0)] -> rw_cells psegsS m (p + 136) [C8 w136] ->
    rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz inb)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz inb) (wz 0) (wz inb) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                            x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GWR_90) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_70) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MI CA CN CI K. unfold GWR_70, GWR_90 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (zx32_small_w 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma wr_lcp : forall (Q : machine_state -> Prop) (p inb av nx size n buf : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 -> 0 <= av < 2^32 -> 0 <= nx < 2^64 -> 0 <= size < 2^31 ->
    (nx + av - inb) mod 2^32 <= size -> inb + (nx + av - inb) mod 2^32 < 2^64 -> 0 <= n < 2^64 -> 0 <= buf < 2^64 ->
    rw_cells psegsS m (p + 40) [C4 (wz size)] ->
    evt psegsS Q (MS (mkR (wz GWR_cc) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz (inb + (nx + av - inb) mod 2^32)) (wz buf)
                         (wz (Z.min n (size - (nx + av - inb) mod 2^32))) (wz (size - (nx + av - inb) mod 2^32)) x14 x15
                         x16 x17 (wz buf) (wz (Z.min n (size - (nx + av - inb) mod 2^32))) (wz n) x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz AddrPS.f_memcpy) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) (wz inb) (wz av) (wz nx) x13 x14 x15 x16 x17 (wz buf) x19 (wz n) x21
                         x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_90) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB IB AV NX SR HS NW NR BR CS K. unfold GWR_90, GWR_cc in *.
    set (hv := (nx + av - inb) mod 2^32) in *.
    assert (HV0 : 0 <= hv < 2^32) by (subst hv; apply Z.mod_pos_bound; lia).
    zstep. rewrite (sx32_small size ltac:(lia)).
    do 5 zstep.
    rewrite (swrap32_room_w size (nx + av) inb ltac:(subst hv; lia)). fold hv.
    rewrite (Z.mod_small (size - hv) 18446744073709551616) by lia.
    rewrite (Z.mod_small (size - hv) 4294967296) by lia.
    set (room := size - hv) in *.
    zstep.
    destruct (Z.lt_ge_cases n room) as [LT|GE].
    - zstep. first [br_t G; try clear G | if_true].
      zstep. zstep. rewrite (swrap32_have_w (nx + av) inb). fold hv.
      zstep. try rewrite (Z.add_comm hv inb). try rewrite (Z.mod_small (inb + hv)) by lia.
      zstep. zstep. zstep.
      replace (Z.min n room) with n in K by lia.
      exact K.
    - zstep. first [br_f G; try clear G | if_false].
      zstep. zstep. zstep. rewrite (swrap32_have_w (nx + av) inb). fold hv.
      zstep. try rewrite (Z.add_comm hv inb). try rewrite (Z.mod_small (inb + hv)) by lia.
      zstep. zstep. zstep.
      replace (Z.min n room) with room in K by lia.
      exact K.
  Qed.
End WrLoopIn.

Definition GWR_e8 : Z := (addr! (AddrPS.f_gz_write + 0xe8)).
Definition GWR_fc : Z := (addr! (AddrPS.f_gz_write + 0xfc)).     

 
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

   
  Lemma wr_lcu : forall (Q : machine_state -> Prop) (p avail pos copy n : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= avail < 2^31 -> 0 <= copy <= n -> n < 2^64 -> 0 <= pos < 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 144) [C4 (wz avail)] -> rw_cells psegsS m (p + 16) [C8 (wz pos)] ->
    (forall (m' : word -> option byte) (y10 y11 : word),
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 144) [C4 (wz (avail + copy))] -> rw_cells psegsS m' (p + 16) [C8 (wz (pos + copy))] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) y10 y11 x12 x13 x14 x15 x16 x17 x18 (wz copy) (wz (n - copy)) x21
                            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GWR_e8) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz copy) (wz n) x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_cc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB AV0 CN NR PS MI CA CP K. unfold GWR_cc, GWR_e8 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small avail ltac:(lia)).
    do 6 zstep.
    try rewrite (Z.add_comm copy pos) in *.
    eapply K; eassumption.
  Qed.

   
  Lemma wr_ldone : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 0) x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_1b4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 0) x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GWR_e8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GWR_e8, GWR_1b4 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_lmore : forall (Q : machine_state -> Prop) (p left buf copy : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < left < 2^64 -> 0 <= buf < 2^64 -> 0 <= copy < 2^64 ->
    evt psegsS Q (MS (mkR (wz GWR_fc) x2 x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 (wz (buf + copy))
                         (wz copy) (wz left) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_comp) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf) (wz copy) (wz left) x21 x22
                         x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_e8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros LR BR CR K. unfold GWR_e8, GWR_fc in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma wr_lrok : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 -> r <> -1 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (-1)) x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_70) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (-1)) x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GWR_fc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR RN K. unfold GWR_fc, GWR_70 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma wr_lrerr : forall (Q : machine_state -> Prop) (p len left again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= left <= len -> len < 2^64 -> -2^31 <= again < 2^31 ->
    rw_cells psegsS m (p + 76) [C4 (wz again)] ->
    (forall y10 y11 : word,
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz (if again =? 0 then 0 else len - left)) (wz p) y10 y11 x12 x13 x14 x15
                            x16 x17 x18 x19 (wz left) (wz (-1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GWR_1b4) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz len) (wz p) (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz left)
                         (wz (-1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GWR_fc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB NR LR AR CA K. unfold GWR_fc, GWR_1b4 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    do 5 zstep.
    rewrite (tail_res_w again (len - left) AR ltac:(lia)).
    eapply K.
  Qed.
End WrLoopUpd.
