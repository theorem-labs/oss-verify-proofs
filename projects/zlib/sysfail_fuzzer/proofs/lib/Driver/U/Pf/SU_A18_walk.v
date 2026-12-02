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

Definition SU18_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1610)).
Definition SU18_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x1620)).
Definition SU18_RET_ZA1 : Z := (addr! (AddrUS.f_dsl_step + 0x163c)).
Definition SU18_RET_B1 : Z := (addr! (AddrUS.f_dsl_step + 0x1654)).
Definition SU18_RET_B2 : Z := (addr! (AddrUS.f_dsl_step + 0x1664)).
Definition SU18_RET_B3 : Z := (addr! (AddrUS.f_dsl_step + 0x1674)).
Definition SU18_RET_ZE : Z := (addr! (AddrUS.f_dsl_step + 0x168c)).
Definition SU18_NJ : Z := (addr! (AddrUS.f_dsl_step + 0x2b94)).
Definition SU18_RET_ZN : Z := (addr! (AddrUS.f_dsl_step + 0x2ba4)).
Definition SU18_CJ : Z := (addr! (AddrUS.f_dsl_step + 0x2bb0)).
Definition SU18_RET_ZC : Z := (addr! (AddrUS.f_dsl_step + 0x2bc0)).
Definition SU18_HJ : Z := (addr! (AddrUS.f_dsl_step + 0x2bcc)).
Definition SU18_RET_IGH : Z := (addr! (AddrUS.f_dsl_step + 0x2c28)).
Definition SU18_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2c54)).
Definition SU18_WANT_INF : Z := AddrUS.f_want_inf.
Definition SU18_ZALLOC : Z := AddrUS.f_dsl_zalloc.
Definition SU18_BOUNDED : Z := AddrUS.f_dsl_bounded.
Definition SU18_IGH : Z := AddrUS.f_inflateGetHeader.
Definition SU18_NOTE : Z := AddrUS.f_dsl_note.
Definition SU18_FMT : Z := AddrUS.a_dsl_step_76.           
Definition SU18_STAT : Z := AddrUS.d_dsl_alloc_armed.      

Lemma su18_entry_arm : SU18_ENTRY = SU_ARM_ENTRY 18.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su18_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_WANT_INF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU18_ENTRY, SU18_WANT_INF, SU18_RET_WI in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma su18_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_ZA1) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 80) x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_ZALLOC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR K0 K1. unfold SU18_RET_WI, SU18_RET_ZA1, SU18_ZALLOC, SU_DEPI in *.
   
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (K1 PNZ).
Qed.

 
Lemma su18_s2 : forall (Q : machine_state -> Prop) (hb0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 < 2^64 ->
  (hb0 = 0 ->
     evt psegsUS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hb0) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (hb0 <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_B1) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 256) x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 hb0) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_BOUNDED) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR y1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 hb0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_ZA1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros HBR K0 K1. unfold SU18_RET_ZA1, SU18_RET_B1, SU18_BOUNDED, SU_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec hb0 0) as [HZ|HNZ].
  - subst hb0. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (K1 HNZ).
Qed.

 
Lemma su18_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_B2) x2 x3 x4 x5 x6 x7 x8 x10 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_BOUNDED) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_B1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU18_RET_B1, SU18_RET_B2, SU18_BOUNDED in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su18_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_B3) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 128) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_BOUNDED) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_B2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU18_RET_B2, SU18_RET_B3, SU18_BOUNDED in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su18_s5 : forall (Q : machine_state -> Prop) (em : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= em < 2^64 ->
  (em = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 0) x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_NJ) fc None m (seg_rom psegsUS))) ->
  (em <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_ZE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x8 (Z_to_bv 64 em) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_ZALLOC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_B3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros EMR K0 K1. unfold SU18_RET_B3, SU18_RET_ZE, SU18_ZALLOC, SU18_NJ in *.
   
  zstep. zstep.
  destruct (Z.eq_dec em 0) as [EZ|ENZ].
  - subst em. br_f B0. try clear B0.
     
    zstep. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 ENZ).
Qed.

 
Lemma su18_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_NJ) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_ZE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU18_RET_ZE, SU18_NJ in *.
   
  zstep. zstep. exact K.
Qed.

 
Lemma su18_s7 : forall (Q : machine_state -> Prop) (nm : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= nm < 2^64 ->
  (nm = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 (Z_to_bv 64 0) (Z_to_bv 64 nm) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_CJ) fc None m (seg_rom psegsUS))) ->
  (nm <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_ZN) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 nm) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 (Z_to_bv 64 nm) x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_ZALLOC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 (Z_to_bv 64 nm) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_NJ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros NMR K0 K1. unfold SU18_NJ, SU18_CJ, SU18_RET_ZN, SU18_ZALLOC in *.
   
  zstep.
  destruct (Z.eq_dec nm 0) as [NZ|NNZ].
  - subst nm. br_t B0. try clear B0.
     
    zstep. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 NNZ).
Qed.

 
Lemma su18_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_CJ) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_ZN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU18_RET_ZN, SU18_CJ in *.
   
  zstep. zstep. exact K.
Qed.

 
Lemma su18_s9 : forall (Q : machine_state -> Prop) (cm : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= cm < 2^64 ->
  (cm = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 (Z_to_bv 64 cm) (Z_to_bv 64 0) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_HJ) fc None m (seg_rom psegsUS))) ->
  (cm <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_ZC) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 cm) x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 (Z_to_bv 64 cm) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_ZALLOC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 cm) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_CJ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CMR K0 K1. unfold SU18_CJ, SU18_HJ, SU18_RET_ZC, SU18_ZALLOC in *.
   
  zstep.
  destruct (Z.eq_dec cm 0) as [CZ|CNZ].
  - subst cm. br_t B0. try clear B0.
     
    zstep. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 CNZ).
Qed.

 
Lemma su18_s10 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_HJ) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_ZC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU18_RET_ZC, SU18_HJ in *.
   
  zstep. zstep. exact K.
Qed.

 
Definition max18 (p v : Z) : Z := if p =? 0 then 0 else v.

 
Lemma mask18 : forall p v, 0 <= p < 2^64 -> 0 <= v < 2^31 ->
  bv_swrap 32 (Z.land ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) v + 0) = max18 p v.
Proof.
  intros p v HP HV. unfold max18, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  destruct (Z.eqb_spec p 0) as [->|NZ].
  - cbn. reflexivity.
  - replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. rewrite (Z.mod_small v) by lia.
    rewrite Z.add_0_r. rewrite (Z.mod_small (v + 2147483648)) by lia. lia.
Qed.



Lemma su18_s11 : forall (Q : machine_state -> Prop) (hb0 pe pn pc em nm cm : Z) (j24 j36 j40 j48 j56 j64 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hb0 -> hb0 + 80 <= 2^64 -> hb0 mod 8 = 0 -> mem_inv psegsUS m ->
  0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^31 -> 0 <= nm < 2^31 -> 0 <= cm < 2^31 ->
  rw_cells psegsUS m (hb0 + 24) [C8 j24] -> rw_cells psegsUS m (hb0 + 36) [C4 j36] -> rw_cells psegsUS m (hb0 + 40) [C8 j40] ->
  rw_cells psegsUS m (hb0 + 48) [C4 j48] -> rw_cells psegsUS m (hb0 + 56) [C8 j56] -> rw_cells psegsUS m (hb0 + 64) [C4 j64] ->
  (forall m', munch [(hb0 + 24, hb0 + 32); (hb0 + 36, hb0 + 40); (hb0 + 40, hb0 + 48); (hb0 + 48, hb0 + 52);
                     (hb0 + 56, hb0 + 64); (hb0 + 64, hb0 + 68)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (hb0 + 24) [C8 (Z_to_bv 64 pe)] -> rw_cells psegsUS m' (hb0 + 36) [C4 (Z_to_bv 64 (max18 pe em))] ->
     rw_cells psegsUS m' (hb0 + 40) [C8 (Z_to_bv 64 pn)] -> rw_cells psegsUS m' (hb0 + 48) [C4 (Z_to_bv 64 (max18 pn nm))] ->
     rw_cells psegsUS m' (hb0 + 56) [C8 (Z_to_bv 64 pc)] -> rw_cells psegsUS m' (hb0 + 64) [C4 (Z_to_bv 64 (max18 pc cm))] ->
     forall y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_IGH) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x19 (Z_to_bv 64 hb0) y12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 hb0) x19 (Z_to_bv 64 pe) (Z_to_bv 64 pn) (Z_to_bv 64 (max18 pe em)) (Z_to_bv 64 (max18 pn nm))
                       (Z_to_bv 64 pc) (Z_to_bv 64 (max18 pc cm)) x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU18_IGH) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 em) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 hb0) x19 (Z_to_bv 64 pe) (Z_to_bv 64 pn) (Z_to_bv 64 nm) (Z_to_bv 64 cm) (Z_to_bv 64 pc) x25
                    x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_HJ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros H0 HB H8 MI PER PNR PCR EMR NMR CMR C24 C36 C40 C48 C56 C64 K.
  unfold SU18_HJ, SU18_RET_IGH, SU18_IGH in *.
  pose proof (munch_refl [(hb0 + 24, hb0 + 32); (hb0 + 36, hb0 + 40); (hb0 + 40, hb0 + 48); (hb0 + 48, hb0 + 52);
                          (hb0 + 56, hb0 + 64); (hb0 + 64, hb0 + 68)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  rewrite (land7_mod8 hb0) by lia.
  br_f B0. try clear B0.
  

  do 12 zstep.
  rewrite (mask18 pe em PER EMR), (mask18 pn nm PNR NMR), (mask18 pc cm PCR CMR).
  

  do 6 zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

Lemma c8_cb8U18 : forall m A (w : word), rw_cells psegsUS m A [C8 w] -> rw_cells psegsUS m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.

 
Lemma lbu0_le8U18 : forall h, 0 <= h < 2^64 ->
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (Z_to_bv 64 h))))))) = h mod 256.
Proof.
  intros h Hh. unfold le8, word_to_le_bytes. rewrite (unsigned_lit h) by lia.
  cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  assert (R : 0 <= bv_unsigned (Z_to_bv 8 h) < 18446744073709551616).
  { pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 h)) as R. unfold bv_modulus in R. cbn in R. lia. }
  rewrite (Z.mod_small _ _ R).
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. reflexivity.
Qed.



Lemma su18_s12 : forall (Q : machine_state -> Prop) (SP hnv rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> 0 <= hnv < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU18_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz)
                    x8 (Z_to_bv 64 SU18_FMT) (Z_to_bv 64 (hnv mod 256 + -64)) x22 x23 x25 (Z_to_bv 64 rcz) x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_IGH) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 HNR CH K. unfold SU18_RET_IGH, SU18_RET_NOTE, SU18_NOTE, SU18_FMT in *.
  apply c8_cb8U18 in CH.
  

  do 11 zstep.
  rewrite (lbu0_le8U18 hnv HNR).
  exact K.
Qed.



Lemma su18_s13 : forall (Q : machine_state -> Prop) (rc j0 j1 j2 j3 j4 j5 j6 j7 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_ihdr [C8 j0; C8 j1; C8 j2; C8 j3; C4 j4; C4 j5; C4 j6; C4 j7] ->
  (bv_unsigned rc <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (forall (m' : word -> option byte) (y10 : word), bv_unsigned rc = 0 ->
     rw_cells psegsUS m' AddrUS.d_ihdr [C8 x18; C8 x20; C8 x21; C8 x24; C4 x22; C4 x23; C4 x25; C4 (Z_to_bv 64 0)] ->
     munch [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc y10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU18_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI IH KE KO. unfold SU18_RET_NOTE, SU_DEPI in *.
  pose proof (munch_refl [(AddrUS.d_ihdr, AddrUS.d_ihdr + 48)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep.
  destruct (Z.eq_dec (bv_unsigned rc) 0) as [R0|RN].
  2: { br_f Br. clear Br.   zstep. zstep. apply KE. exact RN. }
  br_t Br. clear Br.
  

  do 11 zstep.
  eapply KO; [exact R0| eassumption| exact MU| exact WM| eassumption].
Qed.
