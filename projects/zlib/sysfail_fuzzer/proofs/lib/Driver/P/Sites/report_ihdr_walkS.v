(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_RI : Z := AddrPS.f_report_ihdr.
Definition S_RI_NOTED : Z := (addr! (AddrPS.f_report_ihdr + 0x60)).    
Definition S_RI_EXTRA : Z := (addr! (AddrPS.f_report_ihdr + 0x80)).    
Definition S_RI_NAME : Z := (addr! (AddrPS.f_report_ihdr + 0xa0)).     
Definition S_RI_NOTE : Z := AddrPS.f_dsl_note.
Definition S_RI_REPORT : Z := AddrPS.f_dsl_report.
Definition S_RI_FMT : Z := AddrPS.a_report_ihdr_1.      
Definition S_RI_HDR : Z := AddrPS.a_report_ihdr_2.      
Definition S_RI_XTAG : Z := AddrPS.a_report_ihdr_3.     
Definition S_RI_NTAG : Z := AddrPS.a_report_ihdr_4.     
Definition S_RI_CTAG : Z := AddrPS.a_report_ihdr_5.     

Lemma zx32_ltS : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

 
 
 
Lemma tr_RIS0z : forall (Q : machine_state -> Prop) (SP : Z) (jk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + -48) [CB 48 jk] ->
  rw_cells psegsS m (PDSL_STATICS + 40) [C8 (Z_to_bv 64 0)] ->
  (forall (m' : word -> option byte) (j : list byte),
     munch [(SP + -48, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + -48) [CB 24 j; C8 x9; C8 x8; C8 x1] ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S16 SPR MI FR IH K. unfold S_RI, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 40) with (addr! (AddrPS.d_dsl_alloc_armed + 40)) in IH by reflexivity.
  pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
   
  zstep. zstep. zstep. zstep. zstep.
  exact (K _ _ MU WM MI FR).
Qed.

 
 
 
Lemma tr_RIS0n : forall (Q : machine_state -> Prop) (SP vA h : Z) (jk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (text time xf os xlen hcrc done : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SP mod 16 = 0 -> 2^40 <= SP < 2^47 -> mem_inv psegsS m ->
  0 < h -> h mod 8 = 0 -> h + 80 <= SP + -48 ->
  -2^31 <= text < 2^31 -> 0 <= time < 2^64 -> -2^31 <= xf < 2^31 -> -2^31 <= os < 2^31 -> 0 <= xlen < 2^32 ->
  -2^31 <= hcrc < 2^31 -> -2^31 <= done < 2^31 ->
  rw_cells psegsS m (SP + -48) [CB 48 jk] ->
  rw_cells psegsS m (PDSL_STATICS + 40) [C8 (Z_to_bv 64 h)] ->
  rw_cells psegsS m h [C4 (Z_to_bv 64 text)] -> rw_cells psegsS m (h + 8) [C8 (Z_to_bv 64 time)] ->
  rw_cells psegsS m (h + 16) [C4 (Z_to_bv 64 xf)] -> rw_cells psegsS m (h + 20) [C4 (Z_to_bv 64 os)] ->
  rw_cells psegsS m (h + 32) [C4 (Z_to_bv 64 xlen)] -> rw_cells psegsS m (h + 68) [C4 (Z_to_bv 64 hcrc)] ->
  rw_cells psegsS m (h + 72) [C4 (Z_to_bv 64 done)] ->
  (forall (m' : word -> option byte) (j : list byte),
     munch [(SP + -48, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + -48) [C8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 (Z_to_bv 64 xlen)); C8 (Z_to_bv 64 hcrc); CB 8 j; C8 x9; C8 x8; C8 x1] ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_RI_NOTED) (Z_to_bv 64 (SP + -48)) x3 x4 (Z_to_bv 64 hcrc) x6 x7 (Z_to_bv 64 vA)
                      (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 vA) (Z_to_bv 64 S_RI_FMT) (Z_to_bv 64 S_RI_HDR)
                      (Z_to_bv 64 done) (Z_to_bv 64 text) (Z_to_bv 64 time) (Z_to_bv 64 xf) (Z_to_bv 64 os)
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_RI_NOTE) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros S16 SPR MI HP H8 HSP RT RTI RX RO RXL RH RD FR IH CT CTI CX CO CXL CH CD K.
  unfold S_RI, S_RI_NOTED, S_RI_NOTE, S_RI_FMT, S_RI_HDR, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 40) with (addr! (AddrPS.d_dsl_alloc_armed + 40)) in IH by reflexivity.
  pose proof (munch_refl [(SP + -48, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_f B0. try clear B0.
   
  zstep.
   
  do 11 zstep.
   
  do 4 zstep.
  rewrite (sx32_small text), (sx32_small hcrc), (sx32_small done), (sx32_small xf), (sx32_small os) in * by lia.
  exact (K _ _ MU WM MI FR).
Qed.

 
 
 
Lemma tr_RIS1z : forall (Q : machine_state -> Prop) (S : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 48) [C8 (Z_to_bv 64 0)] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 (Z_to_bv 64 0) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_EXTRA) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_NOTED) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI IE K. unfold S_RI_NOTED, S_RI_EXTRA, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 48) with (addr! (AddrPS.d_dsl_alloc_armed + 48)) in IE by reflexivity.
   
  zstep. zstep. br_t B0. try clear B0. exact K.
Qed.

Lemma tr_RIS1n : forall (Q : machine_state -> Prop) (S vA e emax : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 0 < e < 2^64 -> 0 <= emax < 2^32 ->
  rw_cells psegsS m (PDSL_STATICS + 48) [C8 (Z_to_bv 64 e)] -> rw_cells psegsS m (PDSL_STATICS + 72) [C4 (Z_to_bv 64 emax)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_RI_EXTRA) (Z_to_bv 64 S) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 PDSL_STATICS)
                   (Z_to_bv 64 vA) (Z_to_bv 64 S_RI_XTAG) (Z_to_bv 64 0) (Z_to_bv 64 e) (Z_to_bv 64 emax) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_REPORT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_NOTED) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI ER MR IE IM K. unfold S_RI_NOTED, S_RI_EXTRA, S_RI_REPORT, S_RI_XTAG, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 48) with (addr! (AddrPS.d_dsl_alloc_armed + 48)) in IE by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 72) with (addr! (AddrPS.d_dsl_alloc_armed + 72)) in IM by reflexivity.
   
  zstep. zstep. br_f B0. try clear B0.
   
  do 6 zstep.
  rewrite !zx32_ltS in * by lia.
  exact K.
Qed.

 
 
 
Lemma tr_RIS2z : forall (Q : machine_state -> Prop) (S : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 56) [C8 (Z_to_bv 64 0)] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 (Z_to_bv 64 0) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_NAME) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_EXTRA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI IE K. unfold S_RI_EXTRA, S_RI_NAME, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 56) with (addr! (AddrPS.d_dsl_alloc_armed + 56)) in IE by reflexivity.
   
  zstep. zstep. br_t B0. try clear B0. exact K.
Qed.

Lemma tr_RIS2n : forall (Q : machine_state -> Prop) (S vA e emax : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 0 < e < 2^64 -> 0 <= emax < 2^32 ->
  rw_cells psegsS m (PDSL_STATICS + 56) [C8 (Z_to_bv 64 e)] -> rw_cells psegsS m (PDSL_STATICS + 76) [C4 (Z_to_bv 64 emax)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_RI_NAME) (Z_to_bv 64 S) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 PDSL_STATICS)
                   (Z_to_bv 64 vA) (Z_to_bv 64 S_RI_NTAG) (Z_to_bv 64 0) (Z_to_bv 64 e) (Z_to_bv 64 emax) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_REPORT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_EXTRA) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI ER MR IE IM K. unfold S_RI_EXTRA, S_RI_NAME, S_RI_REPORT, S_RI_NTAG, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 56) with (addr! (AddrPS.d_dsl_alloc_armed + 56)) in IE by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 76) with (addr! (AddrPS.d_dsl_alloc_armed + 76)) in IM by reflexivity.
   
  zstep. zstep. br_f B0. try clear B0.
   
  do 6 zstep.
  rewrite !zx32_ltS in * by lia.
  exact K.
Qed.

 
 
 
Lemma tr_RIS3z : forall (Q : machine_state -> Prop) (S : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (wra ws0 ws1 : word)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 2^40 <= S < 2^47 ->
  rw_cells psegsS m (PDSL_STATICS + 64) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegsS m (S + 24) [C8 ws1; C8 ws0; C8 wra] ->
  evt psegsS Q (MS (mkR wra (Z_to_bv 64 (S + 48)) x3 x4 x5 x6 x7 ws0 ws1 x10 x11 x12 (Z_to_bv 64 0) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc wra) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_NAME) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI SR IE FR K. unfold S_RI_NAME, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 64) with (addr! (AddrPS.d_dsl_alloc_armed + 64)) in IE by reflexivity.
   
  zstep. zstep. br_t B0. try clear B0.
  zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

Lemma tr_RIS3n : forall (Q : machine_state -> Prop) (S vA e emax : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (wra ws0 ws1 : word)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsS m -> 2^40 <= S < 2^47 -> 0 < e < 2^64 -> 0 <= emax < 2^32 ->
  rw_cells psegsS m (PDSL_STATICS + 64) [C8 (Z_to_bv 64 e)] -> rw_cells psegsS m (PDSL_STATICS + 80) [C4 (Z_to_bv 64 emax)] ->
  rw_cells psegsS m (S + 24) [C8 ws1; C8 ws0; C8 wra] ->
  evt psegsS Q (MS (mkR wra (Z_to_bv 64 (S + 48)) x3 x4 x5 x6 x7 ws0 ws1
                   (Z_to_bv 64 vA) (Z_to_bv 64 S_RI_CTAG) (Z_to_bv 64 0) (Z_to_bv 64 e) (Z_to_bv 64 emax) x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_REPORT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 S) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 PDSL_STATICS) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RI_NAME) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros MI SR ER MR IE IM FR K. unfold S_RI_NAME, S_RI_REPORT, S_RI_CTAG, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 64) with (addr! (AddrPS.d_dsl_alloc_armed + 64)) in IE by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 80) with (addr! (AddrPS.d_dsl_alloc_armed + 80)) in IM by reflexivity.
   
  zstep. zstep. br_f B0. try clear B0.
  

  do 10 zstep.
  rewrite !zx32_ltS in * by lia.
  exact K.
Qed.
