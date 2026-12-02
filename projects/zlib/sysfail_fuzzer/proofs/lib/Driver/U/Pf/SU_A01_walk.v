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

Definition SU1_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x111c)).
Definition SU1_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0x1150)).
Definition SU1_RET_CBOUND : Z := (addr! (AddrUS.f_dsl_step + 0x1158)).
Definition SU1_RET_FLAGA : Z := (addr! (AddrUS.f_dsl_step + 0x1164)).
Definition SU1_RET_BOUNDED : Z := (addr! (AddrUS.f_dsl_step + 0x2a6c)).
Definition SU1_DLEN : Z := (addr! (AddrUS.f_dsl_step + 0x2a70)).
Definition SU1_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x2a7c)).
Definition SU1_RET_FLAGB : Z := (addr! (AddrUS.f_dsl_step + 0x2a88)).
Definition SU1_RET_COMPRESS2 : Z := (addr! (AddrUS.f_dsl_step + 0x2adc)).
Definition SU1_RET_COMPRESS : Z := (addr! (AddrUS.f_dsl_step + 0x2af8)).
Definition SU1_NOTEA_AT : Z := (addr! (AddrUS.f_dsl_step + 0x2b00)).
Definition SU1_RET_NOTEA : Z := (addr! (AddrUS.f_dsl_step + 0x2b18)).
Definition SU1_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x2b40)).
Definition SU1_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x2b54)).
Definition SU1_NOTEB_AT : Z := (addr! (AddrUS.f_dsl_step + 0x2b58)).
Definition SU1_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2b70)).
Definition SU1_STAGE : Z := AddrUS.f_stage_bytes.
Definition SU1_CBOUND : Z := AddrUS.f_compressBound.
Definition SU1_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU1_BOUNDED : Z := AddrUS.f_dsl_bounded.
Definition SU1_U8 : Z := AddrUS.f_dsl_u8.
Definition SU1_COMPRESS : Z := AddrUS.f_compress.
Definition SU1_COMPRESS2 : Z := AddrUS.f_compress2.
Definition SU1_NOTE : Z := AddrUS.f_dsl_note.
Definition SU1_REPORT : Z := AddrUS.f_dsl_report.
Definition SU1_KEEP : Z := AddrUS.f_keep.
Definition SU1_SB : Z := AddrUS.d_dsl_alloc_armed.   
Definition SU1_SCIN : Z := AddrUS.d_sc_in.
Definition SU1_SCOUT : Z := AddrUS.d_sc_out.
Definition SU1_FMT1 : Z := AddrUS.a_dsl_step_74.      
Definition SU1_FMT2 : Z := AddrUS.a_dsl_step_75.    
Definition SU1_RFMT : Z := AddrUS.a_dsl_step_23.     

Lemma su1_entry_arm : SU1_ENTRY = SU_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

Lemma su1_page_in : SU1_SB + 8 = SU1_SCIN.
Proof. reflexivity. Qed.
Lemma su1_page_out : SU1_SB + 16 = SU1_SCOUT.
Proof. reflexivity. Qed.



Lemma su1_s0 : forall (Q : machine_state -> Prop) (si so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> 0 <= si < 2^64 -> 0 <= so < 2^64 ->
  rw_cells psegsUS m SU1_SCIN [C8 (Z_to_bv 64 si)] -> rw_cells psegsUS m SU1_SCOUT [C8 (Z_to_bv 64 so)] ->
  (si = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 (SU1_SB - 320)) (Z_to_bv 64 si) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (si <> 0 -> so = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 so) (Z_to_bv 64 si) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (si <> 0 -> so <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 si) (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_STAGE) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI SIR SOR CI CO K0 K1 K2.
  unfold SU1_ENTRY, SU1_RET_STAGE, SU1_STAGE, SU1_SB, SU1_SCIN, SU1_SCOUT, SU_DEPI in *.
   
  do 5 zstep.
  destruct (Z.eq_dec si 0) as [SZ|SNZ].
  - subst si. br_f B0. try clear B0. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    do 2 zstep.
    destruct (Z.eq_dec so 0) as [OZ|ONZ].
    + subst so. br_f B1. try clear B1. zstep. exact (K1 SNZ eq_refl).
    + br_t B1. try clear B1.
       
      do 4 zstep. exact (K2 SNZ ONZ).
Qed.

 
Lemma su1_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_CBOUND) x2 x3 x4 x5 x6 x7 x8 x10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_CBOUND) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_STAGE, SU1_RET_CBOUND, SU1_CBOUND in *.
   
  do 2 zstep. exact K.
Qed.

 
Lemma su1_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_FLAGA) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_FLAG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_CBOUND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_CBOUND, SU1_RET_FLAGA, SU1_FLAG in *.
   
  do 3 zstep. exact K.
Qed.

Lemma bv_ltu_lit1 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

 
Lemma su1_s3 : forall (Q : machine_state -> Prop) (fl bd : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fl < 2^64 -> 0 <= bd < 2^64 ->
  (fl = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_BOUNDED) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 16384) x12 x13 x14 x15 x16 x17 (Z_to_bv 64 bd) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_BOUNDED) fc None m (seg_rom psegsUS))) ->
  (fl <> 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 16384) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (Z.min bd 16384)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_DLEN) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 bd) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_FLAGA) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FR BR K0 K1. unfold SU1_RET_FLAGA, SU1_RET_BOUNDED, SU1_BOUNDED, SU1_DLEN in *.
   
  zstep.
  destruct (Z.eq_dec fl 0) as [FZ|FNZ].
  - subst fl. br_f B0. try clear B0.
     
    do 4 zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0. pose proof (K1 FNZ) as K.
     
    do 2 zstep.
    rewrite (bv_ltu_lit1 bd 16384) by lia.
    destruct (Z.ltb_spec bd 16384) as [LT|GE].
    + cbn [negb].   zstep. rewrite Z.min_l in K by lia.
      exact K.
    + cbn [negb].   do 2 zstep. rewrite Z.min_r in K by lia.
      exact K.
Qed.

 
Lemma su1_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_DLEN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_BOUNDED) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_BOUNDED, SU1_DLEN in *.
   
  zstep. exact K.
Qed.

 
Lemma su1_s5 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 x18] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_U8) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_DLEN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU1_DLEN, SU1_RET_U8, SU1_U8 in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  do 3 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma su1_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_FLAGB) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_FLAG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_U8, SU1_RET_FLAGB, SU1_FLAG in *.
   
  do 3 zstep. exact K.
Qed.

 
Lemma byte_eq_check1 : forall (f g : Z -> Z),
  forallb (fun i => Z.eqb (f (Z.of_nat i)) (g (Z.of_nat i))) (seq 0 256) = true -> forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b Hb. rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.



Lemma su1_s7 : forall (Q : machine_state -> Prop) (SP fl b si so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= fl < 2^64 -> 0 <= b < 256 -> AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= si < 2^64 -> 0 <= so < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m SU1_SCIN [C8 (Z_to_bv 64 si)] -> rw_cells psegsUS m SU1_SCOUT [C8 (Z_to_bv 64 so)] ->
  (fl = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_COMPRESS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 so) (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 si) x9 x14 x15 x16 x17 (Z_to_bv 64 b) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_COMPRESS) fc None m (seg_rom psegsUS))) ->
  (fl <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_COMPRESS2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 so) (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 si) x9 (Z_to_bv 64 (b mod 11 - 1)) x15 x16 x17 (Z_to_bv 64 b) (Z_to_bv 64 (b mod 11 - 1)) (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_COMPRESS2) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 b) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_FLAGB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros FR BR SP0 SPB SIR SOR MI CI CO K0 K1.
  unfold SU1_RET_FLAGB, SU1_RET_COMPRESS, SU1_RET_COMPRESS2, SU1_COMPRESS, SU1_COMPRESS2, SU1_SB, SU1_SCIN, SU1_SCOUT in *.
   
  zstep.
  destruct (Z.eq_dec fl 0) as [FZ|FNZ].
  - subst fl. br_t B0. try clear B0.
     
    do 5 zstep. exact (K0 eq_refl).
  - br_f B0. try clear B0.
     
    do 10 zstep.
    do 10 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.land (bv_swrap 32 ?E mod 18446744073709551616) 255 + -1)] =>
      let f := lazymatch eval pattern b in E with ?f b => f end in
      pose proof (byte_eq_check1 (fun x => Z.land (bv_swrap 32 (f x) mod 18446744073709551616) 255 + -1) (fun x => x mod 11 - 1)
                    ltac:(vm_compute; reflexivity) b BR) as HL;
      cbv beta in HL; rewrite HL; clear HL
    end.
    exact (K1 FNZ).
Qed.

 
Lemma su1_s8 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_NOTEA) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU1_FMT1) x19 x9 x14 x15 x16 x17 x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_COMPRESS2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_COMPRESS2, SU1_RET_NOTEA, SU1_NOTE, SU1_FMT1 in *.
   
  do 8 zstep. exact K.
Qed.

 
Lemma su1_s8b : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_NOTEA) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU1_FMT1) (Z_to_bv 64 (-1)) x9 x14 x15 x16 x17 x10 (Z_to_bv 64 (-1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_COMPRESS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_COMPRESS, SU1_RET_NOTEA, SU1_NOTE, SU1_FMT1 in *.
   
  do 8 zstep. exact K.
Qed.

 
Lemma su1_s9 : forall (Q : machine_state -> Prop) (SP rcz dl so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m ->
  -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> 0 <= so < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 dl)] -> rw_cells psegsUS m SU1_SCOUT [C8 (Z_to_bv 64 so)] ->
  (rcz <> 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (Z_to_bv 64 dl) x15 x16 x17 (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTEB_AT) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> 16384 < dl ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 16384) x11 x12 x13 (Z_to_bv 64 dl) x15 x16 x17 (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTEB_AT) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 -> dl <= 16384 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU1_RFMT) (Z_to_bv 64 0) (Z_to_bv 64 so) (Z_to_bv 64 dl) x15 x16 x17 (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_REPORT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 rcz) x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_NOTEA) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI RCR DLR SOR CD CO K0 K1 K2.
  unfold SU1_RET_NOTEA, SU1_NOTEB_AT, SU1_RET_REPORT, SU1_REPORT, SU1_RFMT, SU1_SB, SU1_SCOUT in *.
   
  do 2 zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
     
    do 2 zstep.
    rewrite (bv_ltu_lit1 16384 dl) by lia.
    destruct (Z.ltb_spec 16384 dl) as [GT|LE].
    + exact (K1 eq_refl GT).
    +  
      do 6 zstep. exact (K2 eq_refl LE).
  - br_t B0. try clear B0. exact (K0 RNZ).
Qed.

 
Lemma su1_s10 : forall (Q : machine_state -> Prop) (SP dl so : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> 0 <= dl < 2^64 -> 0 <= so < 2^64 ->
  rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 dl)] -> rw_cells psegsUS m SU1_SCOUT [C8 (Z_to_bv 64 so)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 2) (Z_to_bv 64 so) (Z_to_bv 64 dl) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_KEEP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 SU1_SB) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI DLR SOR CD CO K.
  unfold SU1_RET_REPORT, SU1_RET_KEEP, SU1_KEEP, SU1_SB, SU1_SCOUT in *.
   
  do 5 zstep. exact K.
Qed.

 
Lemma su1_s11 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_RET_KEEP, SU1_EXIT in *. zstep. exact K.
Qed.

 
Lemma su1_s12 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU1_EXIT) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU1_FMT2) x18 x14 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_NOTEB_AT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU1_NOTEB_AT, SU1_EXIT, SU1_NOTE, SU1_FMT2 in *.
   
  do 6 zstep. exact K.
Qed.

Lemma snez_rc1 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  replace (0 <? rcz mod 18446744073709551616) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. clear - R NZ. Z.div_mod_to_equations. lia.
Qed.

 
Lemma su1_s13 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU1_EXIT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU1_EXIT, SU_DEPI in *.
   
  do 2 zstep. rewrite (snez_rc1 rcz RC). exact K.
Qed.
