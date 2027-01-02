(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_G_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xee8)).        
Definition S_G_RET_WI : Z := (addr! (AddrPS.f_dsl_step + 0xef4)).       
Definition S_G_RET_IGD : Z := (addr! (AddrPS.f_dsl_step + 0xf1c)).      
Definition S_G_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0xf38)).     
Definition S_G_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0xf68)).   
Definition S_G_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0xf7c)).     
Definition S_RC_STUB : Z := (addr! (AddrPS.f_dsl_step + 0x37a0)).       
 
Definition S_G_WANT_INF : Z := AddrPS.f_want_inf.
Definition S_INFLATEGETDICT : Z := AddrPS.f_inflateGetDictionary.
Definition S_G_NOTE : Z := AddrPS.f_dsl_note.
Definition S_G_REPORT : Z := AddrPS.f_dsl_report.
Definition S_G_KEEP : Z := AddrPS.f_keep.
Definition S_FMT_INF_GETDICT : Z := AddrPS.a_dsl_step_24.    
Definition S_STR_DICT : Z := AddrPS.a_dsl_step_22.           
Definition S_SC_DICT : Z := AddrPS.d_sc_dict.                

 
Lemma S_G_ENTRY_arm : S_G_ENTRY = S_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

 
Lemma land64_nzS : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma sg_s0 : forall (Q : machine_state -> Prop) (SP V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_WANT_INF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold S_G_ENTRY, S_G_WANT_INF, S_G_RET_WI in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma sg_s1 : forall (Q : machine_state -> Prop) (SP V pv sdict : Z) (wlo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 wlo] ->
  rw_cells psegsS m S_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
   
  (forall m', pv = 0 -> rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall m', pv <> 0 -> rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 116)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_IGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 (SP + 112)) x13 x14 x15 x16 x17 (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_INFLATEGETDICT) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_WI) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  unfold S_INFLATEGETDICT, S_G_RET_WI, S_G_RET_IGD, S_DEPI, S_SC_DICT in *.
  pose proof (munch_refl [(SP + 112, SP + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep.
    eapply (KS _); [reflexivity| | exact MU| exact WM|]; assumption.
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. br_t B1. try clear B1.
     
    zstep. zstep.
    eapply (KC _); [exact PNZ| | exact MU| exact WM|]; assumption.
Qed.

 
Lemma sg_s2 : forall (Q : machine_state -> Prop) (SP V rcz dlen : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 S_FMT_INF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_IGD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold S_G_NOTE, S_FMT_INF_GETDICT, S_G_RET_IGD, S_G_RET_NOTE in *.
   
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

 
Lemma sg_s3 : forall (Q : machine_state -> Prop) (SP V rcz dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsS m S_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_RC_STUB) fc None m (seg_rom psegsS))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 S_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_G_REPORT) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  unfold S_G_REPORT, S_STR_DICT, S_RC_STUB, S_G_RET_NOTE, S_G_RET_REPORT, S_SC_DICT in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
     
    zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
    destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
    + br_f B1. try clear B1.   zstep. cbn [Z.eqb] in KF. apply KF. lia.
    + br_t B1. try clear B1.
       
      do 6 zstep. apply KR; [reflexivity| exact LE].
  -  
    br_f B0. all: try clear B0.
      zstep.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

 
Lemma sg_s4 : forall (Q : machine_state -> Prop) (SP V dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsS m S_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_G_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_KEEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (S_SC_DICT + 180)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  unfold S_G_KEEP, S_G_RET_REPORT, S_G_RET_KEEP, S_SC_DICT in *.
   
  zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma sg_kr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RC_STUB) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_G_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_RC_STUB, S_G_RET_KEEP in *.
  zstep. exact K.
Qed.

 
Lemma sg_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_RC_STUB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_DEPI, S_RC_STUB in *.
   
  zstep.
   
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| exfalso; lia].
Qed.
