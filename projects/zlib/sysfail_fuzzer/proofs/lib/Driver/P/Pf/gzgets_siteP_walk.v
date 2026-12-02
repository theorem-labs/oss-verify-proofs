(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadM GzGetsM.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.

 
Lemma bv64_eqb_true : forall x : Z, bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 x) = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.
Lemma bv64_eqb_false : forall x y : Z, -2^63 <= x < 2^63 -> -2^63 <= y < 2^63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof.
  intros x y Hx Hy Hne. unfold bv_eqb. apply Z.eqb_neq. rewrite !MState.unsigned_lit_wrap. intro E. apply Hne.
  pose proof (Z.div_mod x (2^64) ltac:(lia)) as DX. pose proof (Z.div_mod y (2^64) ltac:(lia)) as DY.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)). pose proof (Z.mod_pos_bound y (2^64) ltac:(lia)). nia.
Qed.
 
Local Ltac bz :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      first [ rewrite bv64_eqb_true | rewrite bv64_eqb_false by lia ]; cbv [negb]; cbv iota
  end.

Definition S_GG : Z := AddrPS.f_gzgets.
Definition S_GG_50 : Z := (addr! (AddrPS.f_gzgets + 0x50)).    
Definition S_GG_80 : Z := (addr! (AddrPS.f_gzgets + 0x80)).    
Definition S_GG_EXIT : Z := (addr! (AddrPS.f_gzgets + 0x248)).    
Definition S_GG_98 : Z := (addr! (AddrPS.f_gzgets + 0x98)).    
Definition S_GG_120 : Z := (addr! (AddrPS.f_gzgets + 0x120)).    
Definition S_GG_DC : Z := (addr! (AddrPS.f_gzgets + 0xdc)).    
Definition S_GG_ERR : Z := AddrPS.f_gz_error.

 
 
 
Lemma gzw1_len0 : forall (Q : machine_state -> Prop) (SP p : Z) (jk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  0 < p < 2^64 -> bv_unsigned x11 <> 0 ->
  rw_cells psegsS m (SP + -96) [CB 96 jk] ->
  (forall (m' : word -> option byte),
     munch [(SP + -96, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S16 SPR MI PR BUF FR K. unfold S_GG in *.
  pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. do 12 zstep.
   
  zstep. zstep. zstep. br_f B0. try clear B0.
   
  zstep. zstep. br_f B1. try clear B1.
   
  zstep. zstep. br_t B2. try clear B2.
   
  do 12 zstep. zstep. zstep.
  exact (K _ MU WM MI FR).
Qed.

 
 
 
Lemma gzw_exit : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
        F (ret_pc x1) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_EXIT) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI FR K. unfold S_GG_EXIT in *.
  do 12 zstep. zstep.
  try replace (SP + -96 + 96) with SP by lia.
  zstep. exact K.
Qed.

 
 
 
 
Lemma gzw2_wr : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_WRITE ->
  (forall a1' : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_50) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 Hmode K. unfold S_GG_50 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc.
   
  zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep.
  eapply gzw_exit; [exact SPR | exact MI | exact FR | apply K].
Qed.

 
Lemma gzw2_go : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 -> 0 <= gz_have g < 2^31 ->
  (gz_err g = -5 \/ gz_err g = 0 \/ gz_again g <> 0 \/ gz_have g <> 0) ->
  (forall a0' a1' : word,
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 a0' a1' y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_80) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_50) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 Hmode RE RA RH NS K. unfold S_GG_50, S_GG_80 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
   
  zstep. zstep. zstep. zstep. brc.
   
  zstep. try (rewrite (sx32_small (gz_err g)) by lia). zstep. zstep.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5 | E5].
  { rewrite E5. bz. apply K. }
  bz.
   
  zstep. destruct (Z.eq_dec (gz_err g) 0) as [E0 | E0].
  { rewrite E0. bz. apply K. }
  bz.
   
  zstep. try (rewrite (sx32_small (gz_again g)) by lia). zstep.
  destruct (Z.eq_dec (gz_again g) 0) as [EA | EA].
  2:{ bz. apply K. }
  rewrite EA. bz.
   
  zstep. try (rewrite (sx32_small (gz_have g)) by lia). zstep.
  assert (EH : gz_have g <> 0) by (destruct NS as [? | [? | [? | ?]]]; [contradiction | contradiction | contradiction | assumption]).
  bz. apply K.
Qed.

 
Lemma gzw2_serr : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 ->
  gz_err g <> -5 -> gz_err g <> 0 -> gz_again g = 0 -> gz_have g = 0 ->
  (forall a1' : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_50) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 Hmode RE RA E5 E0 EA EH K. unfold S_GG_50 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, EA, EH in Hc. unfold GZ_READ in Hc.
  zstep. zstep. zstep. zstep. brc.
  zstep. try (rewrite (sx32_small (gz_err g)) by lia). zstep. zstep. bz.
  zstep. bz.
  zstep. zstep. brc.
  zstep. zstep. brc.
  eapply gzw_exit; [exact SPR | exact MI | exact FR | apply K].
Qed.

 
 
 
 
Lemma gzw3_none : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_again g = 0 ->
  (forall a0' : word,
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_98) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_80) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 EA K. unfold S_GG_80, S_GG_98 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite EA in Hc.
   
  zstep. zstep. brc. apply K.
Qed.

 
Lemma gzw3_err : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^31 <= gz_again g < 2^31 -> gz_again g <> 0 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_98) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   y13 y14 y15 y16 y17 (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_ERR) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_80) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 RA EA K. unfold S_GG_80, S_GG_98, S_GG_ERR in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. try (rewrite (sx32_small (gz_again g)) by lia). zstep. bz.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma gzw4_none : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_skip g = 0 ->
  (forall a0' : word,
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_120) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_98) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 ES K. unfold S_GG_98, S_GG_120 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite ES in Hc.
   
  zstep. zstep. brc. apply K.
Qed.

 
Lemma gzw4_skip : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_skip g < 2^63 ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (gz_skip g)) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_DC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_98) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 RS K. unfold S_GG_98, S_GG_DC in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. zstep. bz. zstep. zstep. exact K.
Qed.

 
Lemma gzw1_go : forall (Q : machine_state -> Prop) (SP p len : Z) (jk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  0 < p < 2^64 -> bv_unsigned x11 <> 0 -> 0 < len < 2^31 ->
  rw_cells psegsS m (SP + -96) [CB 96 jk] ->
  (forall (m' : word -> option byte),
     munch [(SP + -96, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 x11 (Z_to_bv 64 len) (Z_to_bv 64 0) x11 (Z_to_bv 64 len)
                      x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GG_50) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 (Z_to_bv 64 len) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S16 SPR MI PR BUF LR FR K. unfold S_GG, S_GG_50 in *.
  pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. do 12 zstep.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  exact (K _ MU WM MI FR).
Qed.

 
 
 
 
Lemma zx32_ltG : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.
 
Lemma bv64_lts : forall x y : Z, -2^63 <= x < 2^63 -> -2^63 <= y < 2^63 ->
  bv_lts (Z_to_bv 64 x) (Z_to_bv 64 y) = (x <? y).
Proof.
  intros x y Hx Hy. unfold bv_lts. rewrite !Z_to_bv_signed. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2^64 / 2) with (2^63).
  rewrite !Z.mod_small by lia. f_equal; lia.
Qed.
Lemma bv64_ltu : forall x y : Z, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  bv_ltu (Z_to_bv 64 x) (Z_to_bv 64 y) = (x <? y).
Proof.
  intros x y Hx Hy. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite !Z.mod_small by lia. reflexivity.
Qed.
 
Lemma land32_small : forall x, 0 <= x < 2^32 -> Z.land x 4294967295 = x.
Proof. intros x Hx. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2^32 / 2) with (2^31). rewrite Z.mod_small by lia. lia.
Qed.
                                                                                       
Lemma Z_to_bv_s64 : forall x, Z_to_bv 64 (SysState.s64 x) = Z_to_bv 64 x.
Proof.
  intros x. apply Z_to_bv_eqm. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (x mod 2 ^ 64 <? 2 ^ 63).
  - apply Z.mod_mod. lia.
  - replace (x mod 2 ^ 64 - 2 ^ 64) with (x mod 2 ^ 64 + (-1) * 2 ^ 64) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

 
Local Ltac blts :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      lazymatch c with
      | context [bv_lts (Z_to_bv 64 ?x) (Z_to_bv 64 ?y)] =>
          rewrite (bv64_lts x y) by lia;
          first [ rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia ]; cbv [negb]; cbv iota
      | context [bv_ltu (Z_to_bv 64 ?x) (Z_to_bv 64 ?y)] =>
          rewrite (bv64_ltu x y) by lia;
          first [ rewrite (proj2 (Z.ltb_lt x y)) by lia | rewrite (proj2 (Z.ltb_ge x y)) by lia ]; cbv [negb]; cbv iota
      end
  end.
 
Local Ltac wclean :=
  repeat match goal with
  | |- context [Z.land ?x 4294967295] => rewrite (land32_small x) by lia
  | |- context [bv_swrap 32 ?x] => rewrite (swrap32_small x) by lia
  | H : context [Z.land ?x 4294967295] |- _ => rewrite (land32_small x) in H by lia
  | H : context [bv_swrap 32 ?x] |- _ => rewrite (swrap32_small x) in H by lia
  end.
 
Local Ltac gzcbn :=
  cbn [GzReadM.gz_skip_have_m GzReadM.gz_set_xfer GzGetsM.gz_x_consume gz_set_skip gz_set_x gz_set_pos gz_set_next
       gz_set_have gz_set_past gz_have gz_next gz_pos gz_skip gz_mode gz_past].

Definition S_GG_104 : Z := (addr! (AddrPS.f_gzgets + 0x104)).    

 
 
 


Lemma gzw5_have : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < gz_skip g < 2^63 ->
  (gz_skip (GzReadM.gz_skip_have_m g) = 0 ->
   forall (m' : word -> option byte) (nx' : Z) (a1' a2' a3' a4' : word),
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p
       (gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) a1' a2' a3' a4' y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_120) fc None m' (seg_rom psegsS))) ->
  (gz_skip (GzReadM.gz_skip_have_m g) <> 0 ->
   forall (m' : word -> option byte) (nx' : Z) (a1' a2' a3' a4' : word),
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p
       (gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (gz_skip (GzReadM.gz_skip_have_m g))) a1' a2' a3' a4'
                      y15 y16 y17 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_DC) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (gz_skip g)) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_DC) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 HM RH RS K0 K1. unfold S_GG_DC, S_GG_120 in *.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite HM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. apply Z.ltb_lt. lia. }
  assert (EM : gz_mode (GzReadM.gz_skip_have_m g) = GZ_READ) by exact HM.
  unfold gz_cells, c4, c8 in Hc. rewrite NL in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. rewrite (zx32_ltG (gz_have g)) by lia. zstep. try unfold z64. bz.
  zstep. zstep.
  destruct (Z_lt_le_dec (gz_skip g) (gz_have g)) as [LT | GE].
  -  
    blts. do 12 zstep. wclean.
    zstep. replace (gz_skip g + - gz_skip g) with 0 in * by lia. first [brc | try unfold z64; bz].
    assert (E1 : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - gz_skip g) by (gzcbn; lia).
    assert (E2 : gz_next (GzReadM.gz_skip_have_m g) = gz_next g + gz_skip g) by (gzcbn; lia).
    assert (E3 : gz_pos (GzReadM.gz_skip_have_m g) = SysState.s64 (gz_pos g + gz_skip g))
      by (gzcbn; rewrite Z.min_r by lia; reflexivity).
    assert (E4 : gz_skip (GzReadM.gz_skip_have_m g) = 0) by (gzcbn; lia).
    assert (NL' : gz_next_live (GzReadM.gz_skip_have_m g) = true).
    { unfold gz_next_live, gz_rd. rewrite EM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. apply Z.ltb_lt. lia. }
    apply (K0 E4 _ nx _ _ _ _ MU WM MI).
    unfold gz_cells, c4, c8. rewrite NL', E1, E2, E3, E4, Z_to_bv_s64.
    replace (oa + (gz_next g + gz_skip g)) with (oa + gz_next g + gz_skip g) by lia.
    exact Hc.
  -  
    blts. zstep. zstep. do 12 zstep. wclean.
    replace (gz_have g - gz_have g) with 0 in * by lia.
    assert (E1 : gz_have (GzReadM.gz_skip_have_m g) = 0) by (gzcbn; lia).
    assert (E2 : gz_next (GzReadM.gz_skip_have_m g) = gz_next g + gz_have g) by (gzcbn; lia).
    assert (E3 : gz_pos (GzReadM.gz_skip_have_m g) = SysState.s64 (gz_pos g + gz_have g))
      by (gzcbn; rewrite Z.min_l by lia; reflexivity).
    assert (E4 : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g + - gz_have g) by (gzcbn; lia).
    assert (NL' : gz_next_live (GzReadM.gz_skip_have_m g) = false).
    { unfold gz_next_live, gz_rd. rewrite EM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. rewrite E1. reflexivity. }
    zstep.
    destruct (Z.eq_dec (gz_skip g) (gz_have g)) as [EQ | NE].
    + replace (gz_skip g + - gz_have g) with 0 in * by lia. first [brc | try unfold z64; bz].
      apply (K0 E4 _ (oa + gz_next g + gz_have g) _ _ _ _ MU WM MI).
      unfold gz_cells, c4, c8. rewrite NL', E1, E3, E4, Z_to_bv_s64.
      exact Hc.
    + try unfold z64. bz.
      assert (E4' : gz_skip (GzReadM.gz_skip_have_m g) <> 0) by lia.
      rewrite <- E4 in Hc |- *.
      apply (K1 E4' _ (oa + gz_next g + gz_have g) _ _ _ _ MU WM MI).
      unfold gz_cells, c4, c8. rewrite NL', E1, E3, Z_to_bv_s64.
      exact Hc.
Qed.

 
Lemma sx32_eqb0 : forall v, 0 <= v < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 v)) (Z_to_bv 64 0) = (v =? 0).
Proof.
  intros v Hv. unfold sx32, bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). change (2 ^ Z.of_N 32) with (2^32). change (2^32 / 2) with (2^31).
  apply eq_true_iff_eq. rewrite !Z.eqb_eq. Z.div_mod_to_equations. lia.
Qed.
 
Lemma bv64_eqb_false_u : forall x y : Z, 0 <= x < 2^64 -> 0 <= y < 2^64 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof.
  intros x y Hx Hy Hne. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite !Z.mod_small by lia. apply Z.eqb_neq. exact Hne.
Qed.
Lemma bv64_eqb_true0 : forall x : Z, x = 0 -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 0) = true.
Proof. intros x E. subst x. reflexivity. Qed.
 
Local Ltac bzu :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      first [ rewrite bv64_eqb_true | rewrite bv64_eqb_false by lia | rewrite bv64_eqb_false_u by lia
            | rewrite bv64_eqb_true0 by lia ];
      cbv [negb]; cbv iota
  end.

Definition S_GG_10C : Z := (addr! (AddrPS.f_gzgets + 0x10c)).    
Definition S_GG_118 : Z := (addr! (AddrPS.f_gzgets + 0x118)).    
Definition S_GG_1EC : Z := (addr! (AddrPS.f_gzgets + 0x1ec)).    
Definition S_GG_214 : Z := (addr! (AddrPS.f_gzgets + 0x214)).    
Definition S_GG_12C : Z := (addr! (AddrPS.f_gzgets + 0x12c)).    
Definition S_GG_240 : Z := (addr! (AddrPS.f_gzgets + 0x240)).    
Definition S_GG_FETCH : Z := AddrPS.f_gz_fetch.
Definition S_GG_MSG : Z := AddrPS.a_gzgets_1.    



Lemma gzw5_nohave : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> gz_have g = 0 -> -2^31 <= gz_eof g < 2^31 -> 0 <= gz_avail_in g < 2^32 ->
  ((gz_eof g = 0 \/ gz_avail_in g <> 0) -> forall a0' a1' : word,
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_104) fc None m (seg_rom psegsS))) ->
  (gz_eof g <> 0 -> gz_avail_in g = 0 -> forall a0' a1' : word,
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_1EC) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_DC) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 HM EH RE RA K104 K1EC. unfold S_GG_DC, S_GG_104, S_GG_1EC in *.
  assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HM; reflexivity).
  unfold gz_cells, c4, c8 in Hc. rewrite RD, EH in Hc. unfold pick in Hc. cbv beta iota in Hc.
   
  zstep. zstep. brc.
   
  zstep. rewrite (sx32_small (gz_eof g)) by lia. zstep.
  destruct (Z.eq_dec (gz_eof g) 0) as [E0 | E0].
  { rewrite E0. first [brc | try unfold z64; bzu]. apply (K104 (or_introl E0)). }
  try unfold z64. bzu.
   
  zstep. zstep. try unfold z64.
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A0].
  { rewrite A0. brc. apply (K1EC E0 A0). }
  rewrite (sx32_eqb0 (gz_avail_in g)) by lia. rewrite (proj2 (Z.eqb_neq _ _) A0). cbv iota.
  apply (K104 (or_intror A0)).
Qed.

 
Lemma gzw5_call : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_10C) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_FETCH) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_104) fc None m (seg_rom psegsS)).
Proof. intros until y31. intros K. unfold S_GG_104, S_GG_10C, S_GG_FETCH in *. zstep. zstep. exact K. Qed.

 
Lemma gzw5_118 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^63 <= gz_skip g < 2^63 ->
  (gz_skip g <> 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (gz_skip g)) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_DC) fc None m (seg_rom psegsS))) ->
  (gz_skip g = 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_120) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_118) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 RS KDC K120. unfold S_GG_118, S_GG_DC, S_GG_120 in *.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. try unfold z64.
  destruct (Z.eq_dec (gz_skip g) 0) as [E | E].
  - rewrite E. brc. exact (K120 E).
  - bzu. exact (KDC E).
Qed.



Lemma gzw5_back : forall (Q : machine_state -> Prop) (SP p rc : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^63 <= rc < 2^63 -> 0 <= gz_have g < 2^31 -> -2^63 <= gz_skip g < 2^63 ->
  (rc = -1 -> gz_have g = 0 -> forall a1' : word,
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  ((rc <> -1 \/ gz_have g <> 0) -> gz_skip g <> 0 ->
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (gz_skip g)) y11 y12 y13 y14 y15
                      y16 y17 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_DC) fc None m (seg_rom psegsS))) ->
  ((rc <> -1 \/ gz_have g <> 0) -> gz_skip g = 0 ->
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15
                      y16 y17 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_120) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_10C) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 RC RH RS KN KDC K120. unfold S_GG_10C in *.
  pose proof Hc as Hc0. unfold gz_cells, c4, c8 in Hc.
   
  zstep.
  destruct (Z.eq_dec rc (-1)) as [ER | ER].
  - rewrite ER. brc.
     
    zstep. rewrite (sx32_small (gz_have g)) by lia. zstep.
    destruct (Z.eq_dec (gz_have g) 0) as [EH | EH].
    + rewrite EH. brc.
      eapply gzw_exit; [exact SPR | exact MI | exact FR | apply (KN ER EH)].
    + try unfold z64. bzu.
      eapply gzw5_118; [exact P0 | exact PB | exact Hc0 | exact L1 | exact L2 | exact L3 | exact L4 | exact RS
                       | intro E; exact (KDC (or_intror EH) E) | intro E; exact (K120 (or_intror EH) E)].
  - try unfold z64. bzu.
    eapply gzw5_118; [exact P0 | exact PB | exact Hc0 | exact L1 | exact L2 | exact L3 | exact L4 | exact RS
                     | intro E; exact (KDC (or_introl ER) E) | intro E; exact (K120 (or_introl ER) E)].
Qed.

 
 
 


Lemma gzw6_eof : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> -2^31 <= gz_how g < 2^31 -> -2^31 <= gz_err g < 2^31 ->
  (gz_how g = GZIP -> gz_err g = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_214) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) (Z_to_bv 64 (-5))
                      (Z_to_bv 64 S_GG_MSG) y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_ERR) fc None m (seg_rom psegsS))) ->
  ((gz_how g <> GZIP \/ gz_err g <> 0) -> forall a0' a1' : word,
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_214) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_1EC) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 HM RHW RE KERR K214.
  unfold S_GG_1EC, S_GG_214, S_GG_ERR, S_GG_MSG in *.
  assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite HM; reflexivity).
  unfold gz_cells, c4, c8 in Hc. rewrite RD in Hc. unfold pick in Hc. cbv beta iota in Hc.
   
  zstep. rewrite (sx32_small (gz_how g)) by lia. zstep. zstep.
  destruct (Z.eq_dec (gz_how g) 2) as [EG | EG].
  2: { bzu. exact (K214 (or_introl EG) _ _). }
  rewrite EG. first [brc | bzu].
   
  zstep. rewrite (sx32_small (gz_err g)) by lia. zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | E0].
  2: { try unfold z64. bzu. exact (K214 (or_intror E0) _ _). }
  rewrite E0. brc.
   
  zstep. zstep. zstep. zstep. zstep.
  exact (KERR EG E0).
Qed.



Lemma gzw6_214 : forall (Q : machine_state -> Prop) (p len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < len < 2^31 ->
  (len - 1 <> 0 -> forall m' : word -> option byte,
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))
                             pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y8 y20 y21 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_12C) fc None m' (seg_rom psegsS))) ->
  (len - 1 = 0 -> forall m' : word -> option byte,
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))
                             pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y8 y20 y21 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_240) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_214) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 LR K12C K240. unfold S_GG_214, S_GG_12C, S_GG_240 in *.
  unfold gz_cells, c4, c8 in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  do 6 zstep. wclean.
  destruct (Z.eq_dec (len - 1) 0) as [E | E].
  - try unfold z64. bzu. zstep.
    apply (K240 E _ MU WM MI). exact Hc.
  - try unfold z64. bzu.
    apply (K12C E _ MU WM MI). exact Hc.
Qed.

 
 
 
 
Lemma gzw7 : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < len < 2^31 ->
  (len - 1 <> 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                      y18 y8 y20 y21 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_12C) fc None m (seg_rom psegsS))) ->
  (len - 1 = 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                      y18 y8 y20 y21 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_240) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_120) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros LR K12C K240. unfold S_GG_120, S_GG_12C, S_GG_240 in *.
  zstep. zstep. zstep. wclean.
  destruct (Z.eq_dec (len - 1) 0) as [E | E].
  - try unfold z64. bzu. exact (K240 E).
  - try unfold z64. bzu. exact (K12C E).
Qed.

Definition S_GG_138 : Z := (addr! (AddrPS.f_gzgets + 0x138)).    
Definition S_GG_144 : Z := (addr! (AddrPS.f_gzgets + 0x144)).    
Definition S_GG_158 : Z := (addr! (AddrPS.f_gzgets + 0x158)).    
Definition S_GG_178 : Z := (addr! (AddrPS.f_gzgets + 0x178)).    
Definition S_GG_1A4 : Z := (addr! (AddrPS.f_gzgets + 0x1a4)).    
Definition S_GG_1D8 : Z := (addr! (AddrPS.f_gzgets + 0x1d8)).    
Definition S_GG_1E0 : Z := (addr! (AddrPS.f_gzgets + 0x1e0)).    
Definition S_GG_230 : Z := (addr! (AddrPS.f_gzgets + 0x230)).    
Definition S_GG_MEMCHR : Z := AddrPS.f_memchr.
Definition S_GG_MEMCPY : Z := AddrPS.f_memcpy.

 
 
 
 
Lemma gzw8_12c : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_have g < 2^31 ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y8 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_138) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_12C) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 RH K. unfold S_GG_12C, S_GG_138 in *.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_have g)) by lia. zstep. zstep. exact K.
Qed.

 
Lemma gzw8_head : forall (Q : machine_state -> Prop) (p h : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
  -2^63 <= h < 2^63 ->
  (h <> 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_158) fc None m (seg_rom psegsS))) ->
  (h = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_144) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_FETCH) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_138) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros RH KH KF. unfold S_GG_138, S_GG_158, S_GG_144, S_GG_FETCH in *.
  zstep. try unfold z64.
  destruct (Z.eq_dec h 0) as [E | E].
  - subst h. brc. zstep. zstep. exact (KF eq_refl).
  - bzu. exact (KH E).
Qed.



Lemma gzw8_144 : forall (Q : machine_state -> Prop) (p rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^63 <= rc < 2^63 -> 0 <= gz_have g < 2^31 ->
  (rc = -1 -> gz_have g = 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_1D8) fc None m (seg_rom psegsS))) ->
  (rc <> -1 -> gz_have g = 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_230) fc None m (seg_rom psegsS))) ->
  (gz_have g <> 0 ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_158) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_144) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 RC RH K1D8 K230 K158.
  unfold S_GG_144, S_GG_1D8, S_GG_230, S_GG_158 in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. rewrite (sx32_small (gz_have g)) by lia. zstep.
  destruct (Z.eq_dec rc (-1)) as [ER | ER].
  - subst rc. bzu.
     
    zstep. try unfold z64.
    destruct (Z.eq_dec (gz_have g) 0) as [EH | EH].
    + bzu. exact (K1D8 eq_refl EH).
    + bzu. exact (K158 EH).
  - bzu.
     
    zstep. try unfold z64.
    destruct (Z.eq_dec (gz_have g) 0) as [EH | EH].
    + bzu. zstep. exact (K230 ER EH).
    + bzu. exact (K158 EH).
Qed.



Lemma gzw8_158 : forall (Q : machine_state -> Prop) (p left : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < left < 2^31 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_178) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (oa + gz_next g)) (Z_to_bv 64 10)
                   (Z_to_bv 64 (Z.min (gz_have g) left)) y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 (Z_to_bv 64 (oa + gz_next g)) y22 (Z_to_bv 64 left) y24
                   (Z_to_bv 64 (Z.min (gz_have g) left)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_MEMCHR) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 (Z_to_bv 64 left) y24 (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_158) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 HM RH RL K. unfold S_GG_158, S_GG_178, S_GG_MEMCHR in *.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite HM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. apply Z.ltb_lt. lia. }
  unfold gz_cells, c4, c8 in Hc. rewrite NL in Hc.
   
  zstep.
  destruct (Z_lt_le_dec (gz_have g) left) as [LT | GE].
  - blts. rewrite Z.min_l in K by lia.
     
    do 6 zstep. wclean. exact K.
  - blts. rewrite Z.min_r in K by lia.
     
    do 7 zstep. wclean. exact K.
Qed.



Lemma gzw8_nf : forall (Q : machine_state -> Prop) (n0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
  0 <= n0 < 2^31 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_1A4) y2 x3 x4 x5 x6 x7 y8 y9 y19 y21 (Z_to_bv 64 n0) y13 y14 y15 y16 y17
                   y18 y19 (Z_to_bv 64 0) y21 (Z_to_bv 64 n0) y23 y24 (Z_to_bv 64 n0) (Z_to_bv 64 n0) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_MEMCPY) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 n0) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_178) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros RN K. unfold S_GG_178, S_GG_1A4, S_GG_MEMCPY in *.
  zstep. zstep. zstep. brc.
  do 6 zstep. wclean. exact K.
Qed.



Lemma gzw8_found : forall (Q : machine_state -> Prop) (np i n0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
  0 < np -> np + n0 < 2^64 -> 0 <= i < n0 -> n0 < 2^31 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_GG_1A4) y2 x3 x4 x5 x6 x7 y8 y9 y19 (Z_to_bv 64 np) (Z_to_bv 64 (i + 1))
                   y13 y14 y15 y16 y17 y18 y19 (Z_to_bv 64 (np + i)) (Z_to_bv 64 np) (Z_to_bv 64 (i + 1)) y23 y24
                   (Z_to_bv 64 n0) (Z_to_bv 64 (i + 1)) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_MEMCPY) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (np + i)) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 (Z_to_bv 64 np) y22 y23 y24 (Z_to_bv 64 n0) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_178) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros NP NE IR NR K. unfold S_GG_178, S_GG_1A4, S_GG_MEMCPY in *.
  zstep. zstep. zstep. try unfold z64. bzu. zstep. zstep. wclean.
  replace (np + i - np + 1) with (i + 1) by lia.
  do 6 zstep. wclean. exact K.
Qed.



Lemma gzw8_1a4 : forall (Q : machine_state -> Prop) (p n r left cur : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y21 y24 y25 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < n <= gz_have g -> n <= left < 2^31 -> 0 <= r < 2^64 ->
  (r <> 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' : word),
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (cur + n)) (Z_to_bv 64 r) y21 (Z_to_bv 64 n) (Z_to_bv 64 left) y24
                      (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_1D8) fc None m' (seg_rom psegsS))) ->
  (r = 0 -> left - n <> 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' : word),
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (cur + n)) (Z_to_bv 64 r) y21 (Z_to_bv 64 n) (Z_to_bv 64 (left - n)) y24
                      (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_138) fc None m' (seg_rom psegsS))) ->
  (r = 0 -> left - n = 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' : word),
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (cur + n)) (Z_to_bv 64 r) y21 (Z_to_bv 64 n) (Z_to_bv 64 (left - n)) y24
                      (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_1D8) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 cur) (Z_to_bv 64 r) y21 (Z_to_bv 64 n) (Z_to_bv 64 left) y24 y25
                   (Z_to_bv 64 n) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_1A4) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 HM RH RN RL RR KF KL KE.
  unfold S_GG_1A4, S_GG_1D8, S_GG_138 in *.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite HM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. apply Z.ltb_lt. lia. }
  assert (E1 : gz_have (GzGetsM.gz_x_consume n g) = gz_have g - n) by reflexivity.
  assert (E2 : gz_next (GzGetsM.gz_x_consume n g) = gz_next g + n) by reflexivity.
   
  assert (E3 : gz_pos (GzGetsM.gz_x_consume n g) = SysState.s64 (gz_pos g + n)) by reflexivity.
  unfold gz_cells, c4, c8 in Hc. rewrite NL in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. rewrite (sx32_small (gz_have g)) by lia. do 9 zstep. wclean.
  name_mem mc.
  assert (Hc' : rw_cells psegsS mc p (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa (oa + gz_next g + n) st0 jk hw ef
                                        rs fn ni no ao pad1 pad2 zr1 zr2)).
  { unfold gz_cells, c4, c8. rewrite E1, E3, Z_to_bv_s64.
    destruct (gz_next_live (GzGetsM.gz_x_consume n g)).
    - rewrite E2. replace (oa + (gz_next g + n)) with (oa + gz_next g + n) by lia. exact Hc.
    - exact Hc. }
  rewrite <- E1.
   
  zstep. try unfold z64.
  destruct (Z.eq_dec r 0) as [R0 | R0].
  - subst r. brc.
     
    zstep. zstep. wclean. try unfold z64.
    destruct (Z.eq_dec (left - n) 0) as [EL | EL].
    + bzu. exact (KE eq_refl EL _ _ _ _ _ MU WM MI Hc').
    + bzu. exact (KL eq_refl EL _ _ _ _ _ MU WM MI Hc').
  - bzu. exact (KF R0 _ _ _ _ _ MU WM MI Hc').
Qed.

 
 
 
 
Lemma gzw9_1e0 : forall (Q : machine_state -> Prop) (SP cur buf : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 ->
  (cur <> buf ->
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) y9 y10 y11 y12 y13 y14 y15 y16 y17
                      y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_240) fc None m (seg_rom psegsS))) ->
  (cur = buf ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_1E0) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI FR RC RB K240 KN. unfold S_GG_1E0, S_GG_240 in *.
  zstep.
  destruct (Z.eq_dec cur buf) as [E | E].
  - subst cur. bzu. zstep. zstep.
    eapply gzw_exit; [exact SPR | exact MI | exact FR | exact (KN eq_refl)].
  - bzu. exact (K240 E).
Qed.

 
Lemma gzw9_1d8 : forall (Q : machine_state -> Prop) (SP cur buf len : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 -> 0 < len < 2^31 ->
  ((len < 2 \/ cur <> buf) -> forall a0' : word,
     evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) a0' y11 y12 y13 y14
                      y15 y16 y17 y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_240) fc None m (seg_rom psegsS))) ->
  (2 <= len -> cur = buf ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) y10 y11 y12 y13 y14
                   y15 y16 y17 y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_1D8) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI FR RC RB LR K240 KN. unfold S_GG_1D8, S_GG_240 in *.
  zstep. zstep.
  destruct (Z_lt_le_dec len 2) as [LT | GE].
  - blts. exact (K240 (or_introl LT) _).
  - blts.
    eapply gzw9_1e0; [exact SPR | exact MI | exact FR | exact RC | exact RB
                     | intro E; exact (K240 (or_intror E) _) | intro E; exact (KN GE E)].
Qed.



Lemma gzw9_230 : forall (Q : machine_state -> Prop) (p len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < len < 2^31 ->
  (2 <= len -> forall m' : word -> option byte,
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_past 1 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) (Z_to_bv 64 2) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_1E0) fc None m' (seg_rom psegsS))) ->
  (len < 2 -> forall m' : word -> option byte,
     munch [(p, p + 248)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_past 1 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) (Z_to_bv 64 2) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 S_GG_240) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_230) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 LR K1E0 K240. unfold S_GG_230, S_GG_1E0, S_GG_240 in *.
  unfold gz_cells, c4, c8 in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep.
  destruct (Z_lt_le_dec len 2) as [LT | GE].
  - blts. apply (K240 LT _ MU WM MI). exact Hc.
  - blts. apply (K1E0 GE _ MU WM MI). exact Hc.
Qed.

 
Lemma gzw9_240 : forall (Q : machine_state -> Prop) (SP cur : Z) (b : byte) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsS m -> 0 <= cur -> cur + 1 < 2^64 -> (cur + 1 <= SP + -96 \/ SP <= cur) ->
  rw_cells psegsS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsS m cur [CB 1 [b]] ->
  (forall m' : word -> option byte,
     munch [(cur, cur + 1)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' cur [Cells.C1 (Z_to_bv 8 0)] ->
     rw_cells psegsS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y8 y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 S_GG_240) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros SPR MI C0 C1 CA FR CB0 K. unfold S_GG_240 in *.
  pose proof (munch_refl [(cur, cur + 1)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep.
  eapply gzw_exit; [exact SPR | exact MI | exact FR | exact (K _ MU WM MI CB0 FR)].
Qed.
