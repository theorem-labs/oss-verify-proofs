(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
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

Definition U_GG : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets.
Definition U_GG_58 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x58)).    
Definition U_GG_88 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x88)).    
Definition U_GG_EXIT : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x1d0)).    
Definition U_GG_A0 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xa0)).    
Definition U_GG_B0 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xb0)).    
Definition U_GG_B8 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xb8)).    
Definition U_GG_ERR : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gz_error.
Definition U_GG_SKIP : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gz_skip.

 
 
 
Lemma gzw1_len0 : forall (Q : machine_state -> Prop) (SP p : Z) (jk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  0 < p < 2^64 -> bv_unsigned x11 <> 0 ->
  rw_cells psegsUS m (SP + -96) [CB 96 jk] ->
  (forall (m' : word -> option byte),
     munch [(SP + -96, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_GG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros S16 SPR MI PR BUF FR K. unfold U_GG in *.
  pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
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
  2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
        F (ret_pc x1) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_EXIT) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI FR K. unfold U_GG_EXIT in *.
  do 12 zstep. zstep.
  try replace (SP + -96 + 96) with SP by lia.
  zstep. exact K.
Qed.



Lemma gzw1_go : forall (Q : machine_state -> Prop) (SP p len : Z) (jk : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  0 < p < 2^64 -> p mod 8 = 0 -> bv_unsigned x11 <> 0 -> 0 < len < 2^31 ->
  rw_cells psegsUS m (SP + -96) [CB 96 jk] ->
  (forall (m' : word -> option byte),
     munch [(SP + -96, SP)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     forall a0' : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 x11 (Z_to_bv 64 len) a0' x11 (Z_to_bv 64 len)
                      x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_GG_58) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 (Z_to_bv 64 len) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_GG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros S16 SPR MI PR PM8 BUF LR FR K. unfold U_GG, U_GG_58 in *.
  pose proof (munch_refl [(SP + -96, SP)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. do 12 zstep.
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
   
  zstep. zstep.
  br_f_by B3 ltac:(first [rewrite (land7_mod8 p ltac:(lia) PM8) in B3; lia
                         | rewrite Z.mod_small in B3 by lia; rewrite (land7_mod8 p ltac:(lia) PM8) in B3; lia]).
  all: try clear B3.
  exact (K _ MU WM MI FR _).
Qed.

 
 
 
 
Lemma gzw2_wr : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_WRITE ->
  (forall a1' : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_58) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 Hmode K. unfold U_GG_58 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc.
   
  zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep.
  eapply gzw_exit; [exact SPR | exact MI | exact FR | apply K].
Qed.

 
Lemma gzw2_go : forall (Q : machine_state -> Prop) (SP p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 -> 0 <= gz_have g < 2^31 ->
  (gz_err g = -5 \/ gz_err g = 0 \/ gz_again g <> 0 \/ gz_have g <> 0) ->
  (forall a0' a1' : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 a0' a1' y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_88) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_58) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 Hmode RE RA RH NS K. unfold U_GG_58, U_GG_88 in *.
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
  2^40 <= SP < 2^47 -> mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 ->
  gz_err g <> -5 -> gz_err g <> 0 -> gz_again g = 0 -> gz_have g = 0 ->
  (forall a1' : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_58) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 Hmode RE RA E5 E0 EA EH K. unfold U_GG_58 in *.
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
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_again g = 0 ->
  (forall a0' : word,
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_A0) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_88) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 EA K. unfold U_GG_88, U_GG_A0 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite EA in Hc.
   
  zstep. zstep. brc. apply K.
Qed.

 
Lemma gzw3_err : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^31 <= gz_again g < 2^31 -> gz_again g <> 0 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_A0) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   y13 y14 y15 y16 y17 (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_ERR) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_88) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 RA EA K. unfold U_GG_88, U_GG_A0, U_GG_ERR in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. try (rewrite (sx32_small (gz_again g)) by lia). zstep. bz.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma gzw4_none : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_skip g = 0 ->
  (forall a0' : word,
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_B8) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_A0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 ES K. unfold U_GG_A0, U_GG_B8 in *.
  unfold gz_cells, c4, c8 in Hc. rewrite ES in Hc.
   
  zstep. zstep. brc. apply K.
Qed.

 
Lemma gzw4_call : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_skip g < 2^63 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_B0) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_SKIP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_A0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 RS K. unfold U_GG_A0, U_GG_B0, U_GG_SKIP in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. zstep. bz. zstep. zstep. exact K.
Qed.



Lemma gzw4_ret : forall (Q : machine_state -> Prop) (SP rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  -2^63 <= rc < 2^63 ->
  (rc = -1 -> forall a1' : word,
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1' y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  (rc <> -1 -> forall a1' : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) a1' y12 y13 y14 y15 y16 y17
                      y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_B8) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_B0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI FR RC KN KG. unfold U_GG_B0, U_GG_B8 in *.
   
  zstep. zstep.
  destruct (Z.eq_dec rc (-1)) as [ER | ER].
  - subst rc. brc.
     
    zstep. zstep.
    eapply gzw_exit; [exact SPR | exact MI | exact FR | apply (KN eq_refl)].
  - bz. apply (KG ER).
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

Definition U_GG_C4 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xc4)).    
Definition U_GG_1C8 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x1c8)).    
Definition U_GG_FETCH : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gz_fetch.

 
 
 
 
Lemma gzw7 : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < len < 2^31 ->
  (len - 1 <> 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                      y18 y19 y20 y8 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_C4) fc None m (seg_rom psegsUS))) ->
  (len - 1 = 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                      y18 y19 y20 y8 y22 (Z_to_bv 64 (len - 1)) y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1C8) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 (Z_to_bv 64 len) y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_B8) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros LR KC4 K1C8. unfold U_GG_B8, U_GG_C4, U_GG_1C8 in *.
  zstep. zstep. zstep. wclean.
  destruct (Z.eq_dec (len - 1) 0) as [E | E].
  - try unfold z64. bzu. exact (K1C8 E).
  - try unfold z64. bzu. exact (KC4 E).
Qed.

Definition U_GG_D0 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xd0)).    
Definition U_GG_DC : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xdc)).    
Definition U_GG_F0 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0xf0)).    
Definition U_GG_110 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x110)).    
Definition U_GG_13C : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x13c)).    
Definition U_GG_19C : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x19c)).    
Definition U_GG_1A8 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x1a8)).    
Definition U_GG_1B0 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x1b0)).    
Definition U_GG_1BC : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_gzgets + 0x1bc)).    
Definition U_GG_MEMCHR : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_memchr.
Definition U_GG_MEMCPY : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.f_memcpy.

 
 
 
 
Lemma gzw8_c4 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_have g < 2^31 ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y8 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_D0) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_C4) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 RH K. unfold U_GG_C4, U_GG_D0 in *.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_have g)) by lia. zstep. zstep. exact K.
Qed.

 
Lemma gzw8_head : forall (Q : machine_state -> Prop) (p h : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
  -2^63 <= h < 2^63 ->
  (h <> 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_F0) fc None m (seg_rom psegsUS))) ->
  (h = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_DC) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 p) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_FETCH) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 y24 (Z_to_bv 64 h) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_D0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros RH KH KF. unfold U_GG_D0, U_GG_F0, U_GG_DC, U_GG_FETCH in *.
  zstep. try unfold z64.
  destruct (Z.eq_dec h 0) as [E | E].
  - subst h. brc. zstep. zstep. exact (KF eq_refl).
  - bzu. exact (KH E).
Qed.



Lemma gzw8_dc : forall (Q : machine_state -> Prop) (p rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^63 <= rc < 2^63 -> 0 <= gz_have g < 2^31 ->
  (rc = -1 -> gz_have g = 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1B0) fc None m (seg_rom psegsUS))) ->
  (rc <> -1 -> gz_have g = 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1A8) fc None m (seg_rom psegsUS))) ->
  (gz_have g <> 0 ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_F0) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 rc) y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 y23 (Z_to_bv 64 (-1)) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_DC) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 RC RH K1B0 K1A8 KF0.
  unfold U_GG_DC, U_GG_1B0, U_GG_1A8, U_GG_F0 in *.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. rewrite (sx32_small (gz_have g)) by lia. zstep.
  destruct (Z.eq_dec rc (-1)) as [ER | ER].
  - subst rc. bzu.
     
    zstep. try unfold z64.
    destruct (Z.eq_dec (gz_have g) 0) as [EH | EH].
    + bzu. exact (K1B0 eq_refl EH).
    + bzu. exact (KF0 EH).
  - bzu.
     
    zstep. try unfold z64.
    destruct (Z.eq_dec (gz_have g) 0) as [EH | EH].
    + bzu. zstep. exact (K1A8 ER EH).
    + bzu. exact (KF0 EH).
Qed.



Lemma gzw8_f0 : forall (Q : machine_state -> Prop) (p left : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < left < 2^31 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_110) y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (oa + gz_next g)) (Z_to_bv 64 10)
                   (Z_to_bv 64 (Z.min (gz_have g) left)) y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 (Z_to_bv 64 (oa + gz_next g)) (Z_to_bv 64 left) y24
                   (Z_to_bv 64 (Z.min (gz_have g) left)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_MEMCHR) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) y19 y20 y21 y22 (Z_to_bv 64 left) y24 (Z_to_bv 64 (gz_have g)) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_F0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros P0 PB Hc L1 L2 L3 L4 HM RH RL K. unfold U_GG_F0, U_GG_110, U_GG_MEMCHR in *.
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
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_13C) y2 x3 x4 x5 x6 x7 y8 y9 y19 y22 (Z_to_bv 64 n0) y13 y14 y15 y16 y17
                   y18 y19 (Z_to_bv 64 0) (Z_to_bv 64 n0) y22 y23 y24 (Z_to_bv 64 n0) (Z_to_bv 64 n0) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_MEMCPY) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 (Z_to_bv 64 n0) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_110) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros RN K. unfold U_GG_110, U_GG_13C, U_GG_MEMCPY in *.
  zstep. zstep. zstep. brc.
  do 6 zstep. wclean. exact K.
Qed.



Lemma gzw8_found : forall (Q : machine_state -> Prop) (np i n0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y26 y27 y28 y29 y30 y31 : word),
  0 < np -> np + n0 < 2^64 -> 0 <= i < n0 -> n0 < 2^31 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_GG_13C) y2 x3 x4 x5 x6 x7 y8 y9 y19 (Z_to_bv 64 np) (Z_to_bv 64 (i + 1))
                   y13 y14 y15 y16 y17 y18 y19 (Z_to_bv 64 (np + i)) (Z_to_bv 64 (i + 1)) (Z_to_bv 64 np) y23 y24
                   (Z_to_bv 64 n0) (Z_to_bv 64 (i + 1)) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_MEMCPY) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 (np + i)) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 (Z_to_bv 64 np) y23 y24 (Z_to_bv 64 n0) y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_110) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros NP NE IR NR K. unfold U_GG_110, U_GG_13C, U_GG_MEMCPY in *.
  zstep. zstep. zstep. try unfold z64. bzu. zstep. zstep. wclean.
  replace (np + i - np + 1) with (i + 1) by lia.
  do 6 zstep. wclean. exact K.
Qed.

 
 
 
 
Lemma gzw9_1bc : forall (Q : machine_state -> Prop) (SP cur buf : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 ->
  (cur <> buf ->
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) y9 y10 y11 y12 y13 y14 y15 y16 y17
                      y18 y19 y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1C8) fc None m (seg_rom psegsUS))) ->
  (cur = buf ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_1BC) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI FR RC RB K1C8 KN. unfold U_GG_1BC, U_GG_1C8 in *.
  zstep.
  destruct (Z.eq_dec cur buf) as [E | E].
  - subst cur. bzu. zstep. zstep.
    eapply gzw_exit; [exact SPR | exact MI | exact FR | exact (KN eq_refl)].
  - bzu. exact (K1C8 E).
Qed.

 
Lemma gzw9_19c : forall (Q : machine_state -> Prop) (SP cur buf len : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 -> 0 < len < 2^31 ->
  ((len < 2 \/ cur <> buf) -> forall a0' : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) a0' y11 y12 y13 y14
                      y15 y16 y17 y18 y19 y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1C8) fc None m (seg_rom psegsUS))) ->
  (2 <= len -> cur = buf ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) y10 y11 y12 y13 y14
                   y15 y16 y17 y18 y19 y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_19C) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI FR RC RB LR K1C8 KN. unfold U_GG_19C, U_GG_1C8, U_GG_1BC in *.
  zstep. zstep.
  destruct (Z_lt_le_dec len 2) as [LT | GE].
  - blts. zstep. exact (K1C8 (or_introl LT) _).
  - blts.
    eapply gzw9_1bc; [exact SPR | exact MI | exact FR | exact RC | exact RB
                     | intro E; exact (K1C8 (or_intror E) _) | intro E; exact (KN GE E)].
Qed.

 
Lemma gzw9_1b0 : forall (Q : machine_state -> Prop) (SP cur buf len : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 -> 0 < len < 2^31 ->
  ((len < 2 \/ cur <> buf) -> forall a0' : word,
     evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) a0' y11 y12 y13 y14
                      y15 y16 y17 y18 (Z_to_bv 64 cur) y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_1C8) fc None m (seg_rom psegsUS))) ->
  (2 <= len -> cur = buf ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) y10 y11 y12 y13 y14
                   y15 y16 y17 y18 (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_1B0) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI FR RC RB LR K1C8 KN. unfold U_GG_1B0, U_GG_1C8, U_GG_1BC in *.
  zstep. zstep. zstep.
  destruct (Z_lt_le_dec len 2) as [LT | GE].
  - blts. exact (K1C8 (or_introl LT) _).
  - blts.
    eapply gzw9_1bc; [exact SPR | exact MI | exact FR | exact RC | exact RB
                     | intro E; exact (K1C8 (or_intror E) _) | intro E; exact (KN GE E)].
Qed.



Lemma gzw9_1a8 : forall (Q : machine_state -> Prop) (SP p cur buf len : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (SP + -96 + 96 <= p \/ p + 248 <= SP + -96) ->
  0 <= cur < 2^64 -> 0 <= buf < 2^64 -> 0 < len < 2^31 ->
  (forall m' : word -> option byte,
     munch [(p, p + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_past 1 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     ((len < 2 \/ cur <> buf) -> forall a0' : word,
        evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) a0' y11 y12 y13
                         y14 y15 y16 y17 (Z_to_bv 64 p) (Z_to_bv 64 cur) y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29
                         y30 y31)
              F (Z_to_bv 64 U_GG_1C8) fc None m' (seg_rom psegsUS)))
     /\ (2 <= len -> cur = buf ->
        evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegsUS)))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 (Z_to_bv 64 buf) (Z_to_bv 64 len) y10 y11 y12 y13 y14
                   y15 y16 y17 (Z_to_bv 64 p) (Z_to_bv 64 cur) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_1A8) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI P0 PB FR Hc L1 L2 L3 L4 DJ RC RB LR K. unfold U_GG_1A8 in *.
  unfold gz_cells, c4, c8 in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  name_mem mc.
  destruct (K mc MU WM MI Hc FR) as [K1 K2].
  eapply gzw9_1b0; [exact SPR | exact MI | exact FR | exact RC | exact RB | exact LR | exact K1 | exact K2].
Qed.

 
Lemma gzw9_1c8 : forall (Q : machine_state -> Prop) (SP cur : Z) (b : byte) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
    (y1 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  2^40 <= SP < 2^47 -> mem_inv psegsUS m -> 0 <= cur -> cur + 1 < 2^64 -> (cur + 1 <= SP + -96 \/ SP <= cur) ->
  rw_cells psegsUS m (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
  rw_cells psegsUS m cur [CB 1 [b]] ->
  (forall m' : word -> option byte,
     munch [(cur, cur + 1)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' cur [Cells.C1 (Z_to_bv 8 0)] ->
     rw_cells psegsUS m' (SP + -96) [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y8 y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 y27 y28 y29 y30 y31)
           F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 (Z_to_bv 64 (SP + -96)) x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 (Z_to_bv 64 cur) y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_1C8) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros SPR MI C0 C1 CA FR CB0 K. unfold U_GG_1C8 in *.
  pose proof (munch_refl [(cur, cur + 1)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep.
  eapply gzw_exit; [exact SPR | exact MI | exact FR | exact (K _ MU WM MI CB0 FR)].
Qed.

 
 
 


 
Lemma gzu_lxor63p : forall x, 0 <= x < 2 ^ 63 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros k Hk.
  rewrite Z.land_spec, Z.bits_0. change 9223372036854775808 with (2 ^ 63). rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 k) as [<-|N]; [|apply andb_false_r].
  rewrite andb_true_r. apply Z.testbit_false; [lia|]. rewrite Z.div_small by lia. reflexivity.
Qed.
 
Lemma gzu_lxor63 : forall x, - 2 ^ 63 <= x < 2 ^ 63 ->
  Z.lxor (x mod 18446744073709551616) 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. destruct (Z_lt_le_dec x 0) as [N|P].
  - replace (x mod 18446744073709551616) with ((x + 9223372036854775808) + 9223372036854775808)
      by (apply Z.mod_unique with (-1); lia).
    rewrite <- (gzu_lxor63p (x + 9223372036854775808)) by lia.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
  - rewrite Z.mod_small by lia. apply gzu_lxor63p. lia.
Qed.
Lemma gzu_lxor63L : forall x, - 2 ^ 63 <= x < 2 ^ 63 ->
  Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. apply gzu_lxor63. exact H.
Qed.
 
Local Ltac gzs_slt :=
  repeat match goal with
  | |- context [Z.lxor (Z.land ?x 18446744073709551615) 9223372036854775808] => rewrite (gzu_lxor63L x) by lia
  | |- context [Z.lxor (?x mod 18446744073709551616) 9223372036854775808] => rewrite (gzu_lxor63 x) by lia
  | |- context [Z.lxor ?x 9223372036854775808] => rewrite (gzu_lxor63p x) by lia
  end;
  repeat match goal with
  | |- context [?a <? ?b] =>
      first [replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
            | replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia)]
  end;
  cbn [Z.b2z].

Lemma gzw8_13c : forall (Q : machine_state -> Prop) (p n r left cur : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    (y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y22 y24 y25 y27 y28 y29 y30 y31 : word),
  mem_inv psegsUS m -> 0 < p -> p + 248 < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < n <= gz_have g -> n <= left < 2^31 -> 0 <= r < 2^64 ->
  0 < oa + gz_next g -> oa + gz_next g + n < 2^64 -> -2^63 <= gz_pos g -> gz_pos g + n < 2^63 ->
  0 < cur -> cur + n < 2^64 ->
  (r <> 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' a3' : word),
     munch [(p, p + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' a3' y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 cur) (Z_to_bv 64 r) (Z_to_bv 64 (cur + n)) y22 (Z_to_bv 64 left) y24
                      (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_19C) fc None m' (seg_rom psegsUS))) ->
  (r = 0 -> left - n <> 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' a3' : word),
     munch [(p, p + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' a3' y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (cur + n)) (Z_to_bv 64 r) (Z_to_bv 64 (cur + n)) y22 (Z_to_bv 64 (left - n))
                      y24 (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_D0) fc None m' (seg_rom psegsUS))) ->
  (r = 0 -> left - n = 0 -> forall (m' : word -> option byte) (nx' : Z) (a0' a1' a2' a3' : word),
     munch [(p, p + 248)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p
       (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 a0' a1' a2' a3' y14 y15 y16 y17
                      (Z_to_bv 64 p) (Z_to_bv 64 (cur + n)) (Z_to_bv 64 r) (Z_to_bv 64 (cur + n)) y22 (Z_to_bv 64 (left - n))
                      y24 (Z_to_bv 64 (gz_have (GzGetsM.gz_x_consume n g))) (Z_to_bv 64 n) y27 y28 y29 y30 y31)
           F (Z_to_bv 64 U_GG_19C) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 y2 x3 x4 x5 x6 x7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                   (Z_to_bv 64 p) (Z_to_bv 64 cur) (Z_to_bv 64 r) (Z_to_bv 64 n) y22 (Z_to_bv 64 left) y24 y25
                   (Z_to_bv 64 n) y27 y28 y29 y30 y31)
        F (Z_to_bv 64 U_GG_13C) fc None m (seg_rom psegsUS)).
Proof.
  intros until y31. intros MI P0 PB Hc L1 L2 L3 L4 HM RH RN RL RR NX0 NX1 PS0 PS1 CU0 CU1 KF KL KE.
  unfold U_GG_13C, U_GG_19C, U_GG_D0 in *.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite HM. cbn [Z.eqb]. unfold GZ_READ. rewrite Z.eqb_refl. apply Z.ltb_lt. lia. }
  unfold gz_cells, c4, c8 in Hc. rewrite NL in Hc.
  pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. rewrite (sx32_small (gz_have g)) by lia. do 4 zstep. wclean.
  assert (E1 : gz_have (GzGetsM.gz_x_consume n g) = gz_have g - n) by reflexivity.
  assert (E2 : gz_next (GzGetsM.gz_x_consume n g) = gz_next g + n) by reflexivity.
   
  assert (E3 : gz_pos (GzGetsM.gz_x_consume n g) = SysState.s64 (gz_pos g + n)) by reflexivity.
   
  zstep. blts.
   
  do 3 zstep. zstep. rewrite ptr_guard_xor by lia. brc.
  

  do 5 zstep. zstep. gzs_slt.
  lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    lazymatch c with context [gz_pos] => idtac "NOT CLOSED" c; fail 100 | _ => idtac end end.
  brc.
   
  do 2 zstep. zstep. try unfold z64. bzu.
   
  zstep. blts.
  name_mem mc.
  assert (Hc' : rw_cells psegsUS mc p (gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa (n + (oa + gz_next g)) st0 jk hw ef
                                        rs fn ni no ao pad1 pad2 zr1 zr2)).
  { unfold gz_cells, c4, c8. rewrite E1, E3, Z_to_bv_s64.
    destruct (gz_next_live (GzGetsM.gz_x_consume n g)).
    - rewrite E2. replace (oa + (gz_next g + n)) with (n + (oa + gz_next g)) by lia. exact Hc.
    - exact Hc. }
  rewrite <- E1.
  replace (n + cur) with (cur + n) by lia.
   
  zstep. try unfold z64.
  destruct (Z.eq_dec r 0) as [R0 | R0].
  - subst r. brc.
     
    zstep. zstep. zstep. wclean. try unfold z64.
    destruct (Z.eq_dec (left - n) 0) as [EL | EL].
    + bzu. exact (KE eq_refl EL _ _ _ _ _ _ MU WM MI Hc').
    + bzu. exact (KL eq_refl EL _ _ _ _ _ _ MU WM MI Hc').
  - bzu. exact (KF R0 _ _ _ _ _ _ MU WM MI Hc').
Qed.
