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
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU2_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xf58)).
Definition SU2_NN1 : Z := (addr! (AddrUS.f_dsl_step + 0xf70)).
Definition SU2_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0xf7c)).
Definition SU2_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0xf8c)).
Definition SU2_RET_B : Z := (addr! (AddrUS.f_dsl_step + 0xf9c)).
Definition SU2_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0xfac)).
Definition SU2_TWO : Z := (addr! (AddrUS.f_dsl_step + 0xfc4)).
Definition SU2_RET_UNC2 : Z := (addr! (AddrUS.f_dsl_step + 0xfd0)).
Definition SU2_ONE : Z := (addr! (AddrUS.f_dsl_step + 0x29f8)).
Definition SU2_RET_UNC : Z := (addr! (AddrUS.f_dsl_step + 0x2a04)).
Definition SU2_J : Z := (addr! (AddrUS.f_dsl_step + 0x2a0c)).
Definition SU2_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2a28)).
Definition SU2_RET_REP : Z := (addr! (AddrUS.f_dsl_step + 0x2a50)).
Definition SU2_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x2b54)).
Definition SU2_TAIL : Z := (addr! (AddrUS.f_dsl_step + 0x2b70)).
Definition SU2_STAGEF : Z := AddrUS.f_stage_bytes.
Definition SU2_BOUNDED : Z := AddrUS.f_dsl_bounded.
Definition SU2_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU2_UNC2 : Z := AddrUS.f_uncompress2.
Definition SU2_UNC : Z := AddrUS.f_uncompress.
Definition SU2_NOTE : Z := AddrUS.f_dsl_note.
Definition SU2_REPORT : Z := AddrUS.f_dsl_report.
Definition SU2_KEEPF : Z := AddrUS.f_keep.
Definition SU2_AA : Z := AddrUS.d_dsl_alloc_armed.      
Definition SU2_AUI : Z := (addr! (AddrUS.d_dsl_alloc_armed - 772)).    
Definition SU2_AA8 : Z := (addr! (AddrUS.d_dsl_alloc_armed + 8)).      
Definition SU2_AA16 : Z := (addr! (AddrUS.d_dsl_alloc_armed + 16)).    
Definition SU2_FMT : Z := AddrUS.a_dsl_step_73.         
Definition SU2_RFMT : Z := AddrUS.a_dsl_step_23.        

Lemma su2_entry_arm : SU2_ENTRY = SU_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su2_s0 : forall (Q : machine_state -> Prop) (ai : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> 0 <= ai < 2^64 -> rw_cells psegsUS m SU2_AA8 [C8 (Z_to_bv 64 ai)] ->
  (ai = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 SU2_AUI) (Z_to_bv 64 ai) x12 x13 x14 x15
                       x16 x17 x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (ai <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 SU2_AUI) (Z_to_bv 64 ai) x12 x13 x14 x15
                       x16 x17 x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_NN1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI AIR AIC K0 K1. unfold SU2_ENTRY, SU2_NN1, SU2_AA, SU2_AA8, SU2_AUI, SU_DEPI in *.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [Z0|NZ].
  - subst ai. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. exact (K1 NZ).
Qed.

 
Lemma su2_s1 : forall (Q : machine_state -> Prop) (ao : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> 0 <= ao < 2^64 -> rw_cells psegsUS m SU2_AA16 [C8 (Z_to_bv 64 ao)] ->
  (ao = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (ao <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_STAGE) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_NN1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI AOR AOC K0 K1. unfold SU2_NN1, SU2_STAGE, SU2_AA, SU2_AA16, SU_DEPI in *.
   
  zstep. zstep.
  destruct (Z.eq_dec ao 0) as [Z0|NZ].
  - subst ao. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. exact (K1 NZ).
Qed.

 
Lemma su2_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_STAGEF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_STAGE, SU2_RET_STAGE, SU2_STAGEF in *.
   
  do 4 zstep. exact K.
Qed.

 
Lemma su2_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_B) x2 x3 x4 x5 x6 x7 x8 x10 x8 (Z_to_bv 64 16384) x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_BOUNDED) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_RET_STAGE, SU2_RET_B, SU2_BOUNDED in *.
   
  do 4 zstep. exact K.
Qed.

 
Lemma su2_s4 : forall (Q : machine_state -> Prop) (SP : Z) (w128 w80 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [C8 w128] -> rw_cells psegsUS m (SP + 80) [C8 w80] ->
  (forall m', munch [(SP + 128, SP + 136); (SP + 80, SP + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 x10] -> rw_cells psegsUS m' (SP + 80) [C8 x9] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_FLAG) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_B) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI C128 C80 K. unfold SU2_RET_B, SU2_RET_FLAG, SU2_FLAG in *.
  pose proof (munch_refl [(SP + 128, SP + 136); (SP + 80, SP + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into D128 end | idtac "no128"];
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 80) _ |- _ => rename H into D80 end | idtac "no80"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  exact (K _ MU1 WM1 MI1 D128 D80).
Qed.

 
Lemma su2_s5 : forall (Q : machine_state -> Prop) (SP ai ao fv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> mem_inv psegsUS m -> 0 <= ai < 2^64 -> 0 <= ao < 2^64 -> 0 <= fv < 2^64 ->
  rw_cells psegsUS m SU2_AA8 [C8 (Z_to_bv 64 ai)] -> rw_cells psegsUS m SU2_AA16 [C8 (Z_to_bv 64 ao)] ->
  (fv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 ai) x13
                       (Z_to_bv 64 ao) x15 x16 x17 x18 (Z_to_bv 64 fv) (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_ONE) fc None m (seg_rom psegsUS))) ->
  (fv <> 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 ai) x13
                       (Z_to_bv 64 ao) x15 x16 x17 x18 (Z_to_bv 64 fv) (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_TWO) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB MI AIR AOR FVR AIC AOC K0 K1.
  unfold SU2_RET_FLAG, SU2_ONE, SU2_TWO, SU2_AA, SU2_AA8, SU2_AA16 in *.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec fv 0) as [Z0|NZ].
  - subst fv. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. exact (K1 NZ).
Qed.

 
Lemma su2_s6 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_UNC2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x14 x11 x12 (Z_to_bv 64 (SP + 80)) x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_UNC2) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_TWO) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold SU2_TWO, SU2_RET_UNC2, SU2_UNC2 in *.
   
  do 3 zstep. exact K.
Qed.

 
Lemma su2_s7 : forall (Q : machine_state -> Prop) (SP : Z) (w80 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C8 w80] ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 w80 x15
                    x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_J) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_UNC2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI C80 K. unfold SU2_RET_UNC2, SU2_J in *.
   
  do 3 zstep. exact K.
Qed.

 
Lemma su2_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_UNC) x2 x3 x4 x5 x6 x7 x8 x9 x14 x11 x12 x9 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_UNC) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_ONE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_ONE, SU2_RET_UNC, SU2_UNC in *.
   
  do 3 zstep. exact K.
Qed.

 
Lemma su2_s8r : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x9 x15
                    x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_J) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_UNC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_RET_UNC, SU2_J in *.
   
  do 2 zstep. exact K.
Qed.

 
Lemma su2_s9 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU2_FMT) x19 x9 x14 x18
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_J) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_J, SU2_RET_NOTE, SU2_NOTE, SU2_FMT in *.
   
  do 7 zstep. exact K.
Qed.

Lemma bv_ltu_lit2 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

 
Lemma su2_s10 : forall (Q : machine_state -> Prop) (SP rcz dl ao : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m ->
  0 <= rcz < 2^64 -> 0 <= dl < 2^64 -> 0 <= ao < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 dl)] -> rw_cells psegsUS m SU2_AA16 [C8 (Z_to_bv 64 ao)] ->
  (rcz <> 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_TAIL) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> 16384 < dl ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 16384) x11 x12 x13 (Z_to_bv 64 dl) x15 x16 x17
                       (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_TAIL) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU2_RFMT)
                       (Z_to_bv 64 0) (Z_to_bv 64 ao) (Z_to_bv 64 dl) x15 x16 x17
                       (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU2_REPORT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI RCR DLR AOR C128 AOC K0 K1 K2.
  unfold SU2_RET_NOTE, SU2_TAIL, SU2_RET_REP, SU2_REPORT, SU2_RFMT, SU2_AA, SU2_AA16 in *.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [Z0|NZ].
  - subst rcz. br_f B0. try clear B0.
     
    do 3 zstep.
    rewrite (bv_ltu_lit2 16384 dl) by lia.
    destruct (Z.ltb_spec 16384 dl) as [LT|GE].
    + cbn [negb]. try (br_t B1; try clear B1). exact (K1 eq_refl LT).
    + cbn [negb]. try (br_f B1; try clear B1).
       
      do 6 zstep. exact (K2 eq_refl GE).
  - br_t B0. try clear B0. exact (K0 NZ).
Qed.

 
Lemma su2_s11 : forall (Q : machine_state -> Prop) (SP dl ao : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> 0 <= dl < 2^64 -> 0 <= ao < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 dl)] -> rw_cells psegsUS m SU2_AA16 [C8 (Z_to_bv 64 ao)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU2_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 1)
                    (Z_to_bv 64 ao) (Z_to_bv 64 dl) x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_KEEPF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 SU2_AA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_REP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI DLR AOR C128 AOC K.
  unfold SU2_RET_REP, SU2_RET_KEEP, SU2_KEEPF, SU2_AA, SU2_AA16 in *.
   
  do 6 zstep. exact K.
Qed.

 
Lemma su2_s12 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_TAIL) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU2_RET_KEEP, SU2_TAIL in *.
   
  zstep. exact K.
Qed.

 
Lemma su2_s13 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= rcz < 2^64 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (Z.b2z (0 <? rcz))) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU2_TAIL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RCR K. unfold SU2_TAIL, SU_DEPI in *.
   
  zstep. zstep. exact K.
Qed.
