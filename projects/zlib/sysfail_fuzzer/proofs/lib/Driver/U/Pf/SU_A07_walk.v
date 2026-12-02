(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DG_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x109c)).
Definition U_DG_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0x10a8)).
Definition U_DG_RET_DGD : Z := (addr! (AddrUS.f_dsl_step + 0x10d0)).
Definition U_DG_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x10ec)).
Definition U_DG_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1114)).
Definition U_DG_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x123c)).
Definition U_DG_RC : Z := (addr! (AddrUS.f_dsl_step + 0x19f8)).
 
Definition U_DG_WANT_DEF : Z := AddrUS.f_want_def.
Definition U_DEFLATEGETDICT : Z := AddrUS.f_deflateGetDictionary.
Definition U_DG_NOTE : Z := AddrUS.f_dsl_note.
Definition U_DG_REPORT : Z := AddrUS.f_dsl_report.
Definition U_DG_KEEP : Z := AddrUS.f_keep.
Definition U_FMT_DEF_GETDICT : Z := AddrUS.a_dsl_step_29.    
Definition U_DG_STR_DICT : Z := AddrUS.a_dsl_step_30.        
Definition U_DG_SC_DICT : Z := AddrUS.d_sc_dict.             

 
Lemma U_DG_ENTRY_arm : U_DG_ENTRY = SU_ARM_ENTRY 7.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su7_s0 : forall (Q : machine_state -> Prop) (SP V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_DG_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_WANT_DEF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_DG_ENTRY, U_DG_WANT_DEF, U_DG_RET_WD in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su7_s1 : forall (Q : machine_state -> Prop) (SP V pv sdict : Z) (wlo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 wlo] ->
  rw_cells psegsUS m U_DG_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  (forall m', pv = 0 -> rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  (forall m', pv <> 0 -> rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_DG_RET_DGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17 (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DEFLATEGETDICT) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  unfold U_DEFLATEGETDICT, U_DG_RET_WD, U_DG_RET_DGD, SU_DEPI, U_DG_SC_DICT in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. zstep.
    eapply (KS _); [reflexivity| | exact MU| exact WM|]; assumption.
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. br_t B1. try clear B1.
    zstep. zstep.
    eapply (KC _); [exact PNZ| | exact MU| exact WM|]; assumption.
Qed.

 
Lemma su7_s2 : forall (Q : machine_state -> Prop) (SP V rcz dlen : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_DG_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 U_FMT_DEF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RET_DGD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold U_DG_NOTE, U_FMT_DEF_GETDICT, U_DG_RET_DGD, U_DG_RET_NOTE in *.
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

 
Lemma su7_s3 : forall (Q : machine_state -> Prop) (SP V rcz dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsUS m U_DG_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DG_RC) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_DG_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 U_DG_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DG_REPORT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  unfold U_DG_REPORT, U_DG_STR_DICT, U_DG_RC, U_DG_RET_NOTE, U_DG_RET_REPORT, U_DG_SC_DICT in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
     
    zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
    destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t B0. all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

 
Lemma su7_s4 : forall (Q : machine_state -> Prop) (SP V dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsUS m U_DG_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_DG_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_KEEP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (U_DG_SC_DICT - 444)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  unfold U_DG_KEEP, U_DG_RET_REPORT, U_DG_RET_KEEP, U_DG_SC_DICT in *.
   
  zstep. zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su7_kr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RC) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold U_DG_RC, U_DG_RET_KEEP in *.
  zstep. exact K.
Qed.

 
Lemma su7_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DG_RC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_DEPI, U_DG_RC in *.
  zstep.
   
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| exfalso; lia].
Qed.
