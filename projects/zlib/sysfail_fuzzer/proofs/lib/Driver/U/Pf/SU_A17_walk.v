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

Definition U_G_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x11b0)).
Definition U_G_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x11bc)).
Definition U_G_RET_IGD : Z := (addr! (AddrUS.f_dsl_step + 0x11e4)).
Definition U_G_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1200)).
Definition U_G_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1228)).
Definition U_G_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x123c)).
Definition U_RC_STUB : Z := (addr! (AddrUS.f_dsl_step + 0x19f8)).
 
Definition U_G_WANT_INF : Z := AddrUS.f_want_inf.
Definition U_INFLATEGETDICT : Z := AddrUS.f_inflateGetDictionary.
Definition U_G_NOTE : Z := AddrUS.f_dsl_note.
Definition U_G_REPORT : Z := AddrUS.f_dsl_report.
Definition U_G_KEEP : Z := AddrUS.f_keep.
Definition U_FMT_INF_GETDICT : Z := AddrUS.a_dsl_step_32.    
Definition U_STR_DICT : Z := AddrUS.a_dsl_step_30.           
Definition U_SC_DICT : Z := AddrUS.d_sc_dict.             

 
Lemma U_G_ENTRY_arm : U_G_ENTRY = SU_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

Lemma land64_nzSU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma su_s0 : forall (Q : machine_state -> Prop) (SP V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_G_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_WANT_INF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_G_ENTRY, U_G_WANT_INF, U_G_RET_WI in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su_s1 : forall (Q : machine_state -> Prop) (SP V pv sdict : Z) (wlo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 wlo] ->
  rw_cells psegsUS m U_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  (forall m', pv = 0 -> rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  (forall m', pv <> 0 -> rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_G_RET_IGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17 (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_INFLATEGETDICT) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  unfold U_INFLATEGETDICT, U_G_RET_WI, U_G_RET_IGD, SU_DEPI, U_SC_DICT in *.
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

 
Lemma su_s2 : forall (Q : machine_state -> Prop) (SP V rcz dlen : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_G_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 U_FMT_INF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_IGD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold U_G_NOTE, U_FMT_INF_GETDICT, U_G_RET_IGD, U_G_RET_NOTE in *.
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

 
Lemma su_s3 : forall (Q : machine_state -> Prop) (SP V rcz dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsUS m U_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_RC_STUB) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U_G_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) (Z_to_bv 64 V) (Z_to_bv 64 U_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_G_REPORT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  unfold U_G_REPORT, U_STR_DICT, U_RC_STUB, U_G_RET_NOTE, U_G_RET_REPORT, U_SC_DICT in *.
   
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

 
Lemma su_s4 : forall (Q : machine_state -> Prop) (SP V dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsUS m U_SC_DICT [C8 (Z_to_bv 64 sdict)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U_G_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_KEEP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 (U_SC_DICT - 168)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  unfold U_G_KEEP, U_G_RET_REPORT, U_G_RET_KEEP, U_SC_DICT in *.
  zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su_kr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_RC_STUB) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold U_RC_STUB, U_G_RET_KEEP in *.
  zstep. exact K.
Qed.

 
Lemma su_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_RC_STUB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_DEPI, U_RC_STUB in *.
  zstep.
   
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| exfalso; lia].
Qed.
