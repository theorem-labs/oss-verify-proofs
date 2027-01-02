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

Definition GI_20 : Z := (addr! (AddrPS.f_gz_init + 0x20)).     

 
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
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 16 ->
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^30 -> (p + 248 <= lo \/ SP <= p) ->
    rw_cells psegsS m (p + 44) [C4 (wz want)] ->
    (forall (m' : word -> option byte),
       munch [(SP + -16, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -16) ->
       rw_cells psegsS m' (SP + -16) [C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR (wz GI_20) (wz (SP + -16)) x3 x4 x5 x6 x7 (wz p) x9 (wz (2 * want)) x11 x12 x13 x14 x15 x16
                            x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrPS.f_tramp_malloc) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_init) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO P0 PB WR SEP CW K. unfold GI_20 in *.
    pose proof (munch_refl [(SP + -16, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 16%nat ST.
    do 4 zstep.
    zstep. rewrite (sx32_small want ltac:(lia)).
    zstep. zstep.
    rewrite (shl33_shr32 want WR).
    zstep.
    eapply K; eassumption.
  Qed.
End GiHead.

Definition GI_2c : Z := (addr! (AddrPS.f_gz_init + 0x2c)).
Definition GI_30 : Z := (addr! (AddrPS.f_gz_init + 0x30)).
Definition GI_40 : Z := (addr! (AddrPS.f_gz_init + 0x40)).     
Definition GI_64 : Z := (addr! (AddrPS.f_gz_init + 0x64)).     
Definition GI_80 : Z := (addr! (AddrPS.f_gz_init + 0x80)).     
Definition GI_bc : Z := (addr! (AddrPS.f_gz_init + 0xbc)).     
Definition GI_c8 : Z := (addr! (AddrPS.f_gz_init + 0xc8)).     
Definition GI_d0 : Z := (addr! (AddrPS.f_gz_init + 0xd0)).     
Definition GI_e4 : Z := (addr! (AddrPS.f_gz_init + 0xe4)).     
Definition GI_f0 : Z := (addr! (AddrPS.f_gz_init + 0xf0)).     
Definition GI_118 : Z := (addr! (AddrPS.f_gz_init + 0x118)).   

 
Lemma zx32_small_i : forall a, 0 <= a < 2^32 -> zx32 (wz a) = wz a.
Proof. intros a Ha. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section GiBody.

   
  Lemma gi_m1fail : forall (Q : machine_state -> Prop) (p : Z) (w48 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x1 : word),
    0 < p -> p + 248 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (p + 48) [C8 w48] ->
    (forall (m' : word -> option byte),
       munch [(p + 48, p + 56)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 48) [C8 (wz 0)] ->
       evt psegsS Q (MS (mkR (wz GI_64) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrPS.a_gz_init_1) x13 x14 x15
                            x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrPS.f_gz_error) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_20) fc None m (seg_rom psegsS)).
  Proof.
    intros until x1. intros P0 PB MI CI K. unfold GI_20, GI_64 in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. first [br_t G; try clear G | if_true].
    do 5 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_m1ok : forall (Q : machine_state -> Prop) (p inb direct : Z) (w48 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < inb < 2^64 -> -2^31 <= direct < 2^31 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 48) [C8 w48] -> rw_cells psegsS m (p + 64) [C4 (wz direct)] ->
    (forall (m' : word -> option byte),
       munch [(p + 48, p + 56)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 48) [C8 (wz inb)] -> rw_cells psegsS m' (p + 64) [C4 (wz direct)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                            x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GI_2c) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31)
          F (wz GI_20) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB IR DR MI CI CD K. unfold GI_20, GI_2c in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small direct DR).
    eapply K; eassumption.
  Qed.

   
  Lemma gi_dir1 : forall (Q : machine_state -> Prop) (direct : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= direct < 2^31 -> direct <> 0 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_30) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz direct) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_2c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros DR DN K. unfold GI_2c, GI_30 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gi_dir0 : forall (Q : machine_state -> Prop) (p want : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 ->
    rw_cells psegsS m (p + 44) [C4 (wz want)] ->
    evt psegsS Q (MS (mkR (wz GI_80) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz want) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                         x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_tramp_malloc) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_2c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB WR CW K. unfold GI_2c, GI_80 in *.
    zstep. first [br_t G; try clear G | if_true].
    zstep. rewrite (zx32_small_i want ltac:(lia)).
    zstep.
    exact K.
  Qed.

   
  Lemma gi_set : forall (Q : machine_state -> Prop) (p want : Z) (w40 w136 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 44) [C4 (wz want)] ->
    rw_cells psegsS m (p + 40) [C4 w40] -> rw_cells psegsS m (p + 136) [C8 w136] ->
    (forall (m' : word -> option byte),
       munch [(p + 40, p + 44); (p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 40) [C4 (wz want)] -> rw_cells psegsS m' (p + 136) [C8 (wz 0)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz want) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GI_40) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_30) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB WR MI CW CS CN K. unfold GI_30, GI_40 in *.
    pose proof (munch_refl [(p + 40, p + 44); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. rewrite (sx32_small want ltac:(lia)).
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_epi40 : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GI_40) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_40 in *.
    do 4 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

  Lemma gi_epi118 : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GI_118) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_118 in *.
    do 4 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma gi_err : forall (Q : machine_state -> Prop) (SP lo : Z) (r1 r8 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SP + -16) -> lo <= SP + -16 ->
    rw_cells psegsS m (SP + -16) [C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                          x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                         x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz GI_64) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO FR K. unfold GI_64 in *.
    do 5 zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma gi_m2fail : forall (Q : machine_state -> Prop) (p inb : Z) (w56 : word) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 56) [C8 w56] -> rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 56) [C8 (wz 0)] -> rw_cells psegsS m' (p + 48) [C8 (wz inb)] ->
       evt psegsS Q (MS (mkR (wz GI_e4) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
                            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrPS.f_free) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_80) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB IR MI CO CI K. unfold GI_80, GI_e4 in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. first [br_t G; try clear G | if_true].
    zstep. zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_m2ok : forall (Q : machine_state -> Prop) (p outb level strategy : Z) (w56 w200 w208 w216 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < outb < 2^64 -> -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    mem_inv psegsS m ->
    rw_cells psegsS m (p + 56) [C8 w56] -> rw_cells psegsS m (p + 96) [C4 (wz level)] ->
    rw_cells psegsS m (p + 100) [C4 (wz strategy)] ->
    rw_cells psegsS m (p + 200) [C8 w200] -> rw_cells psegsS m (p + 208) [C8 w208] -> rw_cells psegsS m (p + 216) [C8 w216] ->
    (forall (m' : word -> option byte),
       munch [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m m' -> wmono psegsS m m' ->
       mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 56) [C8 (wz outb)] -> rw_cells psegsS m' (p + 200) [C8 (wz 0)] ->
       rw_cells psegsS m' (p + 208) [C8 (wz 0)] -> rw_cells psegsS m' (p + 216) [C8 (wz 0)] ->
       evt psegsS Q (MS (mkR (wz GI_bc) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz (p + 136)) (wz level) (wz 8) (wz 31) (wz 8)
                            (wz strategy) (wz AddrPS.a_gz_init_2) (wz 112) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
                            x31)
             F (wz AddrPS.f_deflateInit2_) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 x28 x29 x30 x31)
          F (wz GI_80) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB OR LR SR MI CO CL CS C200 C208 C216 K. unfold GI_80, GI_bc in *.
    pose proof (munch_refl [(p + 56, p + 64); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep. first [br_f G; try clear G | if_false].
    zstep. try rewrite (Z.mod_small (p + 136)) by lia.
    zstep. rewrite (sx32_small level LR).
    zstep. rewrite (sx32_small strategy SR).
    do 10 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gi_dok : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_f0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_bc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GI_bc, GI_f0 in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gi_dfail : forall (Q : machine_state -> Prop) (p r outb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= r < 2^31 -> r <> 0 -> 0 <= outb < 2^64 ->
    rw_cells psegsS m (p + 56) [C8 (wz outb)] ->
    evt psegsS Q (MS (mkR (wz GI_c8) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz outb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                         x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_free) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                         x26 x27 x28 x29 x30 x31)
          F (wz GI_bc) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB RR RN OR CO K. unfold GI_bc, GI_c8 in *.
    zstep. first [br_f G; try clear G | if_false].
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gi_fr1 : forall (Q : machine_state -> Prop) (p inb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= inb < 2^64 ->
    rw_cells psegsS m (p + 48) [C8 (wz inb)] ->
    evt psegsS Q (MS (mkR (wz GI_d0) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz inb) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                         x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_free) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_c8) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB IR CI K. unfold GI_c8, GI_d0 in *.
    zstep. zstep.
    exact K.
  Qed.

   
  Lemma gi_fr2 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz GI_64) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrPS.a_gz_init_1) x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_d0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GI_d0, GI_64 in *.
    do 6 zstep.
    exact K.
  Qed.

  Lemma gi_fr3 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR (wz GI_64) x2 x3 x4 x5 x6 x7 (wz p) x9 (wz p) (wz (-4)) (wz AddrPS.a_gz_init_1) x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_e4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GI_e4, GI_64 in *.
    do 6 zstep.
    exact K.
  Qed.

   
  Lemma gi_fin1 : forall (Q : machine_state -> Prop) (p want direct : Z) (w136 w40 : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> -2^31 <= direct < 2^31 -> direct <> 0 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 44) [C4 (wz want)] -> rw_cells psegsS m (p + 64) [C4 (wz direct)] ->
    rw_cells psegsS m (p + 136) [C8 w136] -> rw_cells psegsS m (p + 40) [C4 w40] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 40, p + 44)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz 0)] -> rw_cells psegsS m' (p + 40) [C4 (wz want)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 (wz want) (wz direct) x13 x14 x15 x16 x17 x18 x19 x20 x21
                            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GI_40) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB WR DR DN MI CW CD CN CS K. unfold GI_f0, GI_40 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small want ltac:(lia)).
    zstep. rewrite (sx32_small direct DR).
    zstep. zstep.
    zstep. first [br_t G; try clear G | if_true].
    eapply K; eassumption.
  Qed.

  

  Lemma gi_fin0 : forall (Q : machine_state -> Prop) (p want outb : Z) (w136 w40 w160 w168 w8 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 <= want < 2^31 -> 0 <= outb < 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m (p + 44) [C4 (wz want)] -> rw_cells psegsS m (p + 64) [C4 (wz 0)] ->
    rw_cells psegsS m (p + 56) [C8 (wz outb)] ->
    rw_cells psegsS m (p + 136) [C8 w136] -> rw_cells psegsS m (p + 40) [C4 w40] ->
    rw_cells psegsS m (p + 160) [C8 w160] -> rw_cells psegsS m (p + 168) [C4 w168] -> rw_cells psegsS m (p + 8) [C8 w8] ->
    (forall (m' : word -> option byte),
       munch [(p + 136, p + 144); (p + 40, p + 44); (p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m m' ->
       wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (p + 136) [C8 (wz 0)] -> rw_cells psegsS m' (p + 40) [C4 (wz want)] ->
       rw_cells psegsS m' (p + 160) [C8 (wz outb)] -> rw_cells psegsS m' (p + 168) [C4 (wz want)] ->
       rw_cells psegsS m' (p + 8) [C8 (wz outb)] ->
       evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz 0) (wz want) (wz outb) x13 x14 x15 x16 x17 x18 x19 x20 x21
                            x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GI_118) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
          F (wz GI_f0) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB WR OR MI CW CD CO CN CS C160 C168 CX K. unfold GI_f0, GI_118 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44); (p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m)
      as MU.
    pose proof (wmono_refl psegsS m) as WM.
    zstep. rewrite (sx32_small want ltac:(lia)).
    zstep.
    zstep. zstep.
    zstep. first [br_f G; try clear G | if_false].
    do 5 zstep.
    eapply K; eassumption.
  Qed.
End GiBody.
