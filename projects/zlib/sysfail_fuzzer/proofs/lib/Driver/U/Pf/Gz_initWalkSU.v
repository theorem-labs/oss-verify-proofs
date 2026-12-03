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

Definition GI_28 : Z := (addr! (AddrUS.f_gz_init + 0x28)).     

 
Lemma land7_aligned_i : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof.
  intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8.
Qed.

 
Lemma shl33_shr32 : forall w, 0 <= w < 2^30 -> Z.shiftr (Z.shiftl w 33 mod 18446744073709551616) 32 = 2 * w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 33) with 8589934592.
  rewrite Z.mod_small by (change (2 ^ 30) with 1073741824 in H; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  replace (w * 8589934592) with ((2 * w) * 4294967296) by lia.
  apply Z.div_mul. lia.
Qed.

Section GiHead.

   
  Lemma gi_pro : forall (Q : machine_state -> Prop) (SP lo p want : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo SP -> lo <= SP - 16 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> 0 <= want < 2^30 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsUS m (p + 44) [C4 (wz want)] ->
    (forall (m' : word -> option byte),
       munch [(SP + -16, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (SP + -16) ->
       rw_cells psegsUS m' (SP + -16) [C8 x8; C8 x1] ->
       evt psegsUS Q (MS (mkR (wz GI_28) (wz (SP + -16)) x3 x4 x5 x6 x7 (wz p) x9 (wz (2 * want)) x11 x12 x13 x14 x15 x16
                             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_tramp_malloc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_init) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB P8 WR SEP CW K. unfold GI_28 in *.
    pose proof (munch_refl [(SP + -16, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 16%nat ST.
    do 4 zstep.
    zstep. rewrite (land7_aligned_i p ltac:(lia) P8).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small want ltac:(lia)).
    zstep. zstep.
    rewrite (shl33_shr32 want WR).
    zstep.
    eapply K; eassumption.
  Qed.
End GiHead.

Definition GI_34 : Z := (addr! (AddrUS.f_gz_init + 0x34)).
Definition GI_38 : Z := (addr! (AddrUS.f_gz_init + 0x38)).
Definition GI_4c : Z := (addr! (AddrUS.f_gz_init + 0x4c)).
Definition GI_50 : Z := (addr! (AddrUS.f_gz_init + 0x50)).     
Definition GI_74 : Z := (addr! (AddrUS.f_gz_init + 0x74)).     
Definition GI_90 : Z := (addr! (AddrUS.f_gz_init + 0x90)).     
Definition GI_100 : Z := (addr! (AddrUS.f_gz_init + 0x100)).   
Definition GI_118 : Z := (addr! (AddrUS.f_gz_init + 0x118)).   
Definition GI_cc : Z := (addr! (AddrUS.f_gz_init + 0xcc)).     
Definition GI_d8 : Z := (addr! (AddrUS.f_gz_init + 0xd8)).     
Definition GI_e0 : Z := (addr! (AddrUS.f_gz_init + 0xe0)).     

 
Lemma zx32_small_i : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section GiBody.

   
  Lemma gi_m1fail : forall (Q : machine_state -> Prop) (p : Z) (w48 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x1 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (p + 48) [C8 w48] ->
    (forall (m' : word -> option byte),
       munch [(p + 48, p + 56)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 48) [C8 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz GI_74) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrUS.a_gz_init_1) x13 x14 x15
                             x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_gz_error) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x1. intros P0 PB MI CI K. unfold GI_28, GI_74 in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_t G; try clear G | if_true].
    do 5 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_m1ok : forall (Q : machine_state -> Prop) (p inb direct : Z) (w48 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < inb < 2^64 -> -2^31 <= direct < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 48) [C8 w48] -> rw_cells psegsUS m (p + 64) [C4 (wz direct)] ->
    (forall (m' : word -> option byte),
       munch [(p + 48, p + 56)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 48) [C8 (wz inb)] -> rw_cells psegsUS m' (p + 64) [C4 (wz direct)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GI_34) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_28) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IR DR MI CI CD K. unfold GI_28, GI_34 in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small direct DR).
    eapply K; eassumption.
  Qed.

   
  Lemma gi_dir1 : forall (Q : machine_state -> Prop) (direct : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= direct < 2^31 -> direct <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_38) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_34) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros DR DN K. unfold GI_34, GI_38 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gi_dir0 : forall (Q : machine_state -> Prop) (p want : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 ->
    rw_cells psegsUS m (p + 44) [C4 (wz want)] ->
    evt psegsUS Q (MS (mkR (wz GI_90) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz want) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_tramp_malloc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_34) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR CW K. unfold GI_34, GI_90 in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (zx32_small_i want ltac:(lia)).
    zstep.
    exact K.
  Qed.

   
  Lemma gi_set : forall (Q : machine_state -> Prop) (p want direct : Z) (w136 w40 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> -2^31 <= direct < 2^31 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 44) [C4 (wz want)] -> rw_cells psegsUS m (p + 64) [C4 (wz direct)] ->
    rw_cells psegsUS m (p + 136) [C8 w136] -> rw_cells psegsUS m (p + 40) [C4 w40] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 40, p + 44)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 136) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 40) [C4 (wz want)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz want) (wz direct) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GI_4c) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_38) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR DR MI CW CD CN CS K. unfold GI_38, GI_4c in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. rewrite (sx32_small want ltac:(lia)).
    zstep. rewrite (sx32_small direct DR).
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_fin1 : forall (Q : machine_state -> Prop) (direct : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= direct < 2^31 -> direct <> 0 ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz direct) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_50) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (wz direct) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros DR DN K. unfold GI_4c, GI_50 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gi_fin0 : forall (Q : machine_state -> Prop) (p want outb : Z) (w160 w168 w8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> 0 <= outb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 56) [C8 (wz outb)] ->
    rw_cells psegsUS m (p + 160) [C8 w160] -> rw_cells psegsUS m (p + 168) [C4 w168] -> rw_cells psegsUS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte),
       munch [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 160) [C8 (wz outb)] -> rw_cells psegsUS m' (p + 168) [C4 (wz want)] ->
       rw_cells psegsUS m' (p + 8) [C8 (wz outb)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz want) (wz outb) x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GI_100) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz want) (wz 0) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_4c) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB WR OR MI CO CN CA CX K. unfold GI_4c, GI_100 in *.
    pose proof (munch_refl [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. first [br_t G; try clear G | if_true].
    do 5 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_epi50 : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsUS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_50) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_50 in *.
    do 4 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gi_epi100 : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsUS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                           x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_100) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_100 in *.
    do 4 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma gi_err : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsUS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsUS m lo SP ->
     evt psegsUS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_74) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_74 in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma gi_m2fail : forall (Q : machine_state -> Prop) (p inb : Z) (w56 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 56) [C8 w56] -> rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 48) [C8 (wz inb)] ->
       evt psegsUS Q (MS (mkR (wz GI_118) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                             x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrUS.f_free) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IR MI CO CI K. unfold GI_90, GI_118 in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_m2ok : forall (Q : machine_state -> Prop) (p outb level strategy : Z) (w56 w200 w208 w216 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < outb < 2^64 -> -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    mem_inv psegsUS m ->
    rw_cells psegsUS m (p + 56) [C8 w56] -> rw_cells psegsUS m (p + 96) [C4 (wz level)] ->
    rw_cells psegsUS m (p + 100) [C4 (wz strategy)] ->
    rw_cells psegsUS m (p + 200) [C8 w200] -> rw_cells psegsUS m (p + 208) [C8 w208] -> rw_cells psegsUS m (p + 216) [C8 w216] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m m' -> wmono psegsUS m m' ->
       mem_inv psegsUS m' ->
       rw_cells psegsUS m' (p + 56) [C8 (wz outb)] -> rw_cells psegsUS m' (p + 200) [C8 (wz 0)] ->
       rw_cells psegsUS m' (p + 208) [C8 (wz 0)] -> rw_cells psegsUS m' (p + 216) [C8 (wz 0)] ->
       evt psegsUS Q (MS (mkR (wz GI_cc) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (p + 136)) (wz level) (wz 8) (wz 31) (wz 8)
                             (wz strategy) (wz AddrUS.a_gz_init_2) (wz 112) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                             x31)
              F (wz AddrUS.f_deflateInit2_) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (wz GI_90) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB OR LR SR MI CO CL CS C200 C208 C216 K. unfold GI_90, GI_cc in *.
    pose proof (munch_refl [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. rewrite (sx32_small level LR).
    zstep. rewrite (sx32_small strategy SR).
    do 10 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_dok : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_38) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_cc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GI_cc, GI_38 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gi_dfail : forall (Q : machine_state -> Prop) (p r outb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> 0 -> 0 <= outb < 2^64 ->
    rw_cells psegsUS m (p + 56) [C8 (wz outb)] ->
    evt psegsUS Q (MS (mkR (wz GI_d8) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GI_cc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB RR RN OR CO K. unfold GI_cc, GI_d8 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gi_fr1 : forall (Q : machine_state -> Prop) (p inb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 ->
    rw_cells psegsUS m (p + 48) [C8 (wz inb)] ->
    evt psegsUS Q (MS (mkR (wz GI_e0) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_free) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_d8) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros P0 PB IR CI K. unfold GI_d8, GI_e0 in *.
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gi_fr2 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GI_74) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrUS.a_gz_init_1) x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_e0) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GI_e0, GI_74 in *.
    do 6 zstep.
    exact K.
  Qed.

  Lemma gi_fr3 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR (wz GI_74) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrUS.a_gz_init_1) x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GI_118) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros K. unfold GI_118, GI_74 in *.
    do 6 zstep.
    exact K.
  Qed.
End GiBody.
