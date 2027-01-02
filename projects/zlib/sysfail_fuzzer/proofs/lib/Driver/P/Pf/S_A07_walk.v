(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateGetDictionary_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_DG_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xdcc)).         
Definition S_DG_RET_WD : Z := (addr! (AddrPS.f_dsl_step + 0xdd8)).        
Definition S_DG_RET_DGD : Z := (addr! (AddrPS.f_dsl_step + 0xe00)).       
Definition S_DG_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0xe1c)).      
Definition S_DG_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0xe4c)).    
Definition S_DG_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0xf7c)).      
Definition S_DG_RC : Z := (addr! (AddrPS.f_dsl_step + 0x37a0)).           
Definition S_DG_WANT_DEF : Z := AddrPS.f_want_def.
Definition S_DG_NOTE : Z := AddrPS.f_dsl_note.
Definition S_DG_REPORT : Z := AddrPS.f_dsl_report.
Definition S_DG_KEEP : Z := AddrPS.f_keep.
Definition S_FMT_DEF_GETDICT : Z := AddrPS.a_dsl_step_21.    
Definition S_STR_DICT : Z := AddrPS.a_dsl_step_22.           
Definition S_DG_S2 : Z := PDSL_STATICS - 80.                 

Lemma S_DG_ENTRY_arm : S_DG_ENTRY = S_ARM_ENTRY 7.
Proof. vm_compute. reflexivity. Qed.

 
Lemma land64_nz7 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma ds_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DG_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_WANT_DEF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_DG_ENTRY, S_DG_WANT_DEF, S_DG_RET_WD in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma ds_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (wlo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 wlo] ->
  rw_cells psegsS m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
   
  (forall m', pv = 0 -> rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 116)] m m' ->
     wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall m', pv <> 0 -> rw_cells psegsS m' (SP + 112) [C4 (Z_to_bv 64 0)] -> munch [(SP + 112, SP + 116)] m m' ->
     wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DG_RET_DGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 (SP + 112)) x13 x14 x15 x16 x17 (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEFLATEGETDICTIONARY) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RET_WD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  unfold S_DEFLATEGETDICTIONARY, S_DG_RET_WD, S_DG_RET_DGD, S_DEPI, S_DG_S2, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 24) with AddrPS.d_sc_dict in SD by reflexivity.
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

 
Lemma ds_s2 : forall (Q : machine_state -> Prop) (SP rcz dlen : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DG_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 S_FMT_DEF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RET_DGD) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold S_DG_NOTE, S_FMT_DEF_GETDICT, S_DG_RET_DGD, S_DG_RET_NOTE in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

 
Lemma ds_s3 : forall (Q : machine_state -> Prop) (SP rcz dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsS m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10))
                      x11 x12 x13 (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17
                      (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DG_RC) fc None m (seg_rom psegsS))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_DG_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x8 (Z_to_bv 64 S_STR_DICT)
                      (Z_to_bv 64 0) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17
                      (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DG_REPORT) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  unfold S_DG_REPORT, S_STR_DICT, S_DG_RC, S_DG_RET_NOTE, S_DG_RET_REPORT, S_DG_S2, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegsS m) as WM.
  replace (AddrPS.d_dsl_alloc_armed + 24) with AddrPS.d_sc_dict in SD by reflexivity.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. try clear B0.
     
    zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
    destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
    + br_f B1. try clear B1.   zstep. cbn [Z.eqb] in KF. apply KF. lia.
    + br_t B1. try clear B1.
       
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_f_by B0 ltac:(apply (land64_nz7 rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
      zstep.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.



Lemma ds_s4 : forall (Q : machine_state -> Prop) (SP dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegsS m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S_DG_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_KEEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 S_DG_S2) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  unfold S_DG_KEEP, S_DG_RET_REPORT, S_DG_RET_KEEP, S_DG_S2, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegsS m) as WM.
  replace (AddrPS.d_dsl_alloc_armed + 24) with AddrPS.d_sc_dict in SD by reflexivity.
   
  zstep. zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen)
    by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma ds_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_DEPI, S_DG_RC in *.
   
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz7 rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

 
Lemma ds_s5k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DG_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold S_DG_RET_KEEP in *.
   
  zstep. exact (ds_s5 Q rcz m F fc x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                       x28 x29 x30 x31 RC K).
Qed.
