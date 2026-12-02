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

Definition SU3_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1024)).
Definition SU3_RET_U1 : Z := (addr! (AddrUS.f_dsl_step + 0x102c)).
Definition SU3_RET_U2 : Z := (addr! (AddrUS.f_dsl_step + 0x103c)).
Definition SU3_RET_U3 : Z := (addr! (AddrUS.f_dsl_step + 0x1048)).
Definition SU3_RET_U4 : Z := (addr! (AddrUS.f_dsl_step + 0x1054)).
Definition SU3_RET_U5 : Z := (addr! (AddrUS.f_dsl_step + 0x1064)).
Definition SU3_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0x24e8)).
Definition SU3_RET_NEW : Z := (addr! (AddrUS.f_dsl_step + 0x24f4)).
Definition SU3_RET_DI : Z := (addr! (AddrUS.f_dsl_step + 0x2590)).
Definition SU3_DI2 : Z := (addr! (AddrUS.f_dsl_step + 0x27e0)).
Definition SU3_RET_DI2 : Z := (addr! (AddrUS.f_dsl_step + 0x2808)).
Definition SU3_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2834)).
Definition SU3_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).
Definition SU3_RET_MSG : Z := (addr! (AddrUS.f_dsl_step + 0x298c)).
Definition SU3_U8 : Z := AddrUS.f_dsl_u8.
Definition SU3_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU3_NEW : Z := AddrUS.f_new_stream.
Definition SU3_DINIT : Z := AddrUS.f_deflateInit_.
Definition SU3_DINIT2 : Z := AddrUS.f_deflateInit2_.
Definition SU3_NOTE : Z := AddrUS.f_dsl_note.
Definition SU3_HPUT : Z := AddrUS.f_dsl_hput.
Definition SU3_NMSG : Z := AddrUS.f_note_msg.
Definition SU3_VER : Z := AddrUS.a_dsl_step_27.      
Definition SU3_FMT : Z := AddrUS.a_dsl_step_68.      

Lemma su3_entry_arm : SU3_ENTRY = SU_ARM_ENTRY 3.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su3_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_U1) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_ENTRY, SU3_RET_U1, SU3_U8 in *.
  zstep. zstep. exact K.
Qed.

 
Lemma su3_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_U2) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x10 x23 (Z_to_bv 64 171) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_U1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_U1, SU3_RET_U2, SU3_U8 in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su3_s2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_U3) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_U2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_U2, SU3_RET_U3, SU3_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su3_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_U4) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_U3) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_U3, SU3_RET_U4, SU3_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su3_s4 : forall (Q : machine_state -> Prop) (b : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_U5) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (Z.land b 7 + 8)) (Z_to_bv 64 (Z.land b 7)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_U4) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B K. unfold SU3_RET_U4, SU3_RET_U5, SU3_U8 in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma byte_eq_check3 : forall (f g : Z -> Z),
  forallb (fun i => Z.eqb (f (Z.of_nat i)) (g (Z.of_nat i))) (seq 0 256) = true -> forall b, 0 <= b < 256 -> f b = g b.
Proof.
  intros f g H b Hb. rewrite forallb_forall in H. specialize (H (Z.to_nat b) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition su3_wb (b4 b5 : Z) : Z :=
  if b5 mod 3 =? 0 then Z.land b4 7 + 8 else if b5 mod 3 =? 1 then - (Z.land b4 7 + 8) else Z.land b4 7 + 24.



Lemma su3_s5 : forall (Q : machine_state -> Prop) (b4 b5 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b5 < 256 ->
  (forall y11 y12 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 y11 y12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 (su3_wb b4 b5)) (Z_to_bv 64 (Z.land b4 7)) x20 x21 x22 x23 (Z_to_bv 64 171) x25 x26 x27
                       x28 x29 x30 x31)
           F (Z_to_bv 64 SU3_FLAG) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b5) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (Z.land b4 7 + 8)) (Z_to_bv 64 (Z.land b4 7)) x20 x21 x22 x23 (Z_to_bv 64 171) x25 x26 x27
                    x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_U5) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B K. unfold SU3_RET_U5, SU3_RET_FLAG, SU3_FLAG in *.
  do 7 zstep.
  lazymatch goal with |- context [Z_to_bv 64 (Z.land (bv_swrap 32 ?E mod 18446744073709551616) 255)] =>
    let f := lazymatch eval pattern b5 in E with ?f b5 => f end in
    pose proof (byte_eq_check3 (fun b => Z.land (bv_swrap 32 (f b) mod 18446744073709551616) 255) (fun b => b mod 3)
                  ltac:(vm_compute; reflexivity) b5 B) as HM;
    cbv beta in HM; rewrite HM; clear HM
  end.
  pose proof (Z.mod_pos_bound b5 3 ltac:(lia)) as M3.
  destruct (Z.eq_dec (b5 mod 3) 0) as [M0|M0].
  -  
    rewrite M0. zstep. br_f BB. try clear BB.
     
    zstep. zstep. zstep.
    unfold su3_wb in K. rewrite M0 in K. cbn [Z.eqb Pos.eqb] in K. exact (K _ _).
  -  
    zstep. br_t BB. try clear BB.
     
    zstep. zstep.
    destruct (Z.eq_dec (b5 mod 3) 1) as [M1|M1].
    + rewrite M1. br_t BB. try clear BB.
       
      zstep. zstep. zstep. zstep.
      assert (W8 : (Z.land b4 7 + 8) mod 18446744073709551616 = Z.land b4 7 + 8).
      { apply Z.mod_small. pose proof (Z.land_ones b4 3 ltac:(lia)) as HL. change (Z.ones 3) with 7 in HL. rewrite HL.
        pose proof (Z.mod_pos_bound b4 8 ltac:(lia)). lia. }
      rewrite W8. replace (0 - (Z.land b4 7 + 8)) with (- (Z.land b4 7 + 8)) by ring.
      unfold su3_wb in K. rewrite M1 in K. cbn [Z.eqb Pos.eqb] in K. exact (K _ _).
    + br_f BB. try clear BB.
       
      zstep. zstep. zstep. zstep.
      assert (M2 : b5 mod 3 = 2) by lia.
      unfold su3_wb in K. rewrite M2 in K. cbn [Z.eqb Pos.eqb] in K. exact (K _ _).
Qed.



Lemma su3_s7 : forall (Q : machine_state -> Prop) (pv b1 b2 b3 fv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> (fv = 0 \/ fv = 1) ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 (Z_to_bv 64 fv) (Z_to_bv 64 b2) (Z_to_bv 64 b1) (Z_to_bv 64 b3) (Z_to_bv 64 171) x25 x26 x27
                       x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> fv = 0 -> forall y10 y11 y12 y13 y14 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b1 mod 12 - 2)) y10 y11 y12 y13 y14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) (Z_to_bv 64 fv) (Z_to_bv 64 (b2 mod 11)) (Z_to_bv 64 (b3 mod 6)) (Z_to_bv 64 b3)
                       (Z_to_bv 64 171) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU3_DI2) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> fv = 1 -> forall y14 : word,
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_DI) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b1 mod 12 - 2)) (Z_to_bv 64 pv)
                       (Z_to_bv 64 (b1 mod 12 - 2)) (Z_to_bv 64 SU3_VER) (Z_to_bv 64 112) y14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) (Z_to_bv 64 fv) (Z_to_bv 64 (b2 mod 11)) (Z_to_bv 64 (b3 mod 6)) (Z_to_bv 64 b3)
                       (Z_to_bv 64 171) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU3_DINIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 fv) (Z_to_bv 64 b2) (Z_to_bv 64 b1) (Z_to_bv 64 b3) (Z_to_bv 64 171) x25 x26 x27
                    x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_NEW) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV B1 B2 B3 FV K0 K1 K2.
  unfold SU3_RET_NEW, SU3_DI2, SU3_RET_DI, SU3_DINIT, SU3_VER, SU_DEPI in *.
  destruct (Z.eq_dec pv 0) as [P0|P0].
  -  
    pose proof (K0 P0) as K. subst pv. zstep. br_t BN. try clear BN. exact K.
  - zstep. br_f BN. try clear BN.
     
    do 8 zstep.
    do 8 zstep.
    do 8 zstep.
    do 4 zstep.
    do 3 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ((b1 + ?E) mod 18446744073709551616) 255 + -2)] =>
      let f := lazymatch eval pattern b1 in E with ?f b1 => f end in
      pose proof (byte_eq_check3 (fun x => Z.land ((x + f x) mod 18446744073709551616) 255 + -2) (fun x => x mod 12 - 2)
                    ltac:(vm_compute; reflexivity) b1 B1) as HL;
      cbv beta in HL; rewrite HL; clear HL
    end.
    lazymatch goal with |- context [Z_to_bv 64 (Z.land ((b3 + ?E) mod 18446744073709551616) 255)] =>
      let f := lazymatch eval pattern b3 in E with ?f b3 => f end in
      pose proof (byte_eq_check3 (fun x => Z.land ((x + f x) mod 18446744073709551616) 255) (fun x => x mod 6)
                    ltac:(vm_compute; reflexivity) b3 B3) as HT;
      cbv beta in HT; rewrite HT; clear HT
    end.
    lazymatch goal with |- context [Z_to_bv 64 (Z.land (bv_swrap 32 ?E mod 18446744073709551616) 255)] =>
      let f := lazymatch eval pattern b2 in E with ?f b2 => f end in
      pose proof (byte_eq_check3 (fun x => Z.land (bv_swrap 32 (f x) mod 18446744073709551616) 255) (fun x => x mod 11)
                    ltac:(vm_compute; reflexivity) b2 B2) as HM;
      cbv beta in HM; rewrite HM; clear HM
    end.
    destruct FV as [F0|F1].
    +  
      subst fv. zstep. br_t BF. try clear BF. exact (K1 P0 eq_refl _ _ _ _ _).
    +  
      subst fv. zstep. br_f BF. try clear BF.
       
      do 6 zstep. exact (K2 P0 eq_refl _).
Qed.

 
Lemma su3_s6 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_NEW) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_NEW) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_FLAG, SU3_RET_NEW, SU3_NEW in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su3_s8b : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_DI2) x2 x3 x4 x5 x6 x7 x8 x9 x19 x9 (Z_to_bv 64 8) x18 x21 x22
                    (Z_to_bv 64 SU3_VER) (Z_to_bv 64 112) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_DINIT2) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_DI2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_DI2, SU3_RET_DI2, SU3_DINIT2, SU3_VER in *.
   
  do 10 zstep. exact K.
Qed.



Lemma su3_di : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 8) (Z_to_bv 64 15) (Z_to_bv 64 8) (Z_to_bv 64 0) x12 x13
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_DINIT2) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_DINIT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_DINIT, SU3_DINIT2 in *.
  do 7 zstep. exact K.
Qed.

 
Lemma su3_s9 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU3_FMT) x9 x18 x21 x22 x20 x10
                    x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_DI2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_DI2, SU3_RET_NOTE, SU3_NOTE, SU3_FMT in *.
   
  do 11 zstep. exact K.
Qed.

 
Lemma su3_s8a : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU3_FMT) x9 (Z_to_bv 64 15) x21 x22
                    x20 x10 (Z_to_bv 64 15) x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_DI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_DI, SU3_RET_NOTE, SU3_NOTE, SU3_FMT in *.
   
  do 13 zstep. exact K.
Qed.

 
Lemma su3_s11 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_HPUT, SU_DEPI in *.
  zstep. zstep. exact K.
Qed.

 
Lemma su3_s12 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_MSG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU3_RET_MSG, SU_DEPI in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma su3_s10 : forall (Q : machine_state -> Prop) (rcv wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -16 <= wb <= 31 -> -2^31 <= rcv < 2^31 ->
  (rcv = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 3) x19 (Z_to_bv 64 (wb + 64))
                       x14 x15 x16 x17 (Z_to_bv 64 wb) x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU3_HPUT) fc None m (seg_rom psegsUS))) ->
  (rcv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU3_RET_MSG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x19 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 wb) x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU3_NMSG) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 wb) x19 x20 x21 x22 (Z_to_bv 64 rcv) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU3_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros WB RC K0 K1.
  unfold SU3_RET_NOTE, SU3_RET_HPUT, SU3_HPUT, SU3_RET_MSG, SU3_NMSG in *.
  destruct (Z.eq_dec rcv 0) as [R0|R0].
  -  
    pose proof (K0 R0) as K. subst rcv. zstep. br_t BZ. try clear BZ. do 5 zstep. exact K.
  -  
    pose proof (K1 R0) as K. zstep. br_f BZ. try clear BZ. do 4 zstep. exact K.
Qed.
