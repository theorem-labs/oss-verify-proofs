(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S41_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1240)).
Definition S41_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x1250)).    
Definition S41_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x125c)).      
Definition S41_MAC : Z := (addr! (AddrUS.f_dsl_step + 0x1270)).         
Definition S41_CALL : Z := (addr! (AddrUS.f_dsl_step + 0x2468)).        
Definition S41_RET_GZGETC : Z := (addr! (AddrUS.f_dsl_step + 0x2470)).  
Definition S41_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0x2474)).        
Definition S41_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x2484)).   
Definition S41_RET_GZEOF : Z := (addr! (AddrUS.f_dsl_step + 0x2490)).   
Definition S41_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x24b0)).    
Definition S41_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S41_FMT : Z := AddrUS.a_dsl_step_66.   

 
Lemma ss41_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S41_ENTRY, S41_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss41_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S41_RET_HGET, S41_RET_U8 in *.
  do 3 zstep. exact K.
Qed.

 
Local Ltac brtac41 := Z.div_mod_to_equations; lia.

 
Lemma land1_mod2_41 : forall b, Z.land b 1 = b mod 2.
Proof. intros b. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma land7_mod8_41 : forall p, Z.land p 7 = p mod 8.
Proof. intros p. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma signed_lit41 : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. rewrite Z_to_bv_signed. apply bv_swrap_small.
  assert (H : bv_half_modulus 64 = 2^63) by (vm_compute; reflexivity). rewrite H. lia.
Qed.

 
Lemma lts_pos1_41 : forall ps, - 2^63 <= ps < 2^63 - 1 -> bv_lts (Z_to_bv 64 (ps + 1)) (Z_to_bv 64 ps) = false.
Proof.
  intros ps R. unfold bv_lts. rewrite !signed_lit41 by lia. apply Z.ltb_ge. lia.
Qed.



Lemma ss41_s2 : forall (Q : machine_state -> Prop) (SP pv b : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= b < 256 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 2 = 1 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_CALL) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> b mod 2 = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_MAC) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV B K0 K1 KM. unfold S41_RET_U8, S41_EXIT, S41_CALL, S41_MAC in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(brtac41).
    zstep. zstep. rewrite !land1_mod2_41.
    pose proof (Z.mod_pos_bound b 2 ltac:(lia)) as MB.
    destruct (Z.eq_dec (b mod 2) 0) as [E0|E1].
    + rewrite E0. br_t Bv. exact (KM PNZ E0).
    + assert (E1' : b mod 2 = 1) by lia. rewrite E1'. br_f_by Bv ltac:(brtac41). zstep. exact (K1 PNZ E1').
Qed.



Lemma ss41_mac : forall (Q : machine_state -> Prop) (p hv nx ps : Z) (bb : byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  p mod 8 = 0 -> 0 <= p < 2^64 ->
  rw_cells psegsUS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsUS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
  rw_cells psegsUS m (p + 16) [C8 (Z_to_bv 64 ps)] -> rw_cells psegsUS m nx [CB 1 [bb]] ->
  (nx + 1 <= p \/ p + 24 <= nx) -> 0 <= hv < 2^31 -> - 2^63 <= ps < 2^63 - 1 -> 0 < nx < 2^64 - 1 ->
  mem_inv psegsUS m ->
  (hv = 0 -> forall z10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_CALL) fc None m (seg_rom psegsUS))) ->
  (hv <> 0 -> forall (m' : word -> option byte) (z10 z11 z12 z13 : word),
     rw_cells psegsUS m' p [C4 (Z_to_bv 64 (hv + -1))] -> rw_cells psegsUS m' (p + 8) [C8 (Z_to_bv 64 (nx + 1))] ->
     rw_cells psegsUS m' (p + 16) [C8 (Z_to_bv 64 (ps + 1))] ->
     munch [(p, p + 4); (p + 8, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 x14 x15 x16 x17 (Z_to_bv 64 p)
                       (Z_to_bv 64 (bv_unsigned bb)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_JOIN) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23
                    x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_MAC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros AL PR RH RN RP RB DJ HR PSR NXR MI K0 K1. unfold S41_MAC, S41_CALL, S41_JOIN in *.
  pose proof (rw_cells_bound _ _ _ _ RH) as BH. pose proof (rw_cells_bound _ _ _ _ RP) as BP.
  pose proof (rw_cells_bound _ _ _ _ RB) as BB. cbn [cells_size csize] in BH, BP, BB.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. rewrite !land7_mod8_41, AL. br_t B0.
   
  zstep. zstep. rewrite (sx32_small hv) by lia.
  destruct (Z.eqb_spec hv 0) as [E|E].
  - subst hv. br_f B1. zstep. eapply K0; reflexivity.
  - br_t_by B1 ltac:(brtac41).
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite (lts_pos1_41 ps PSR). cbn [negb].
     
    zstep. zstep. zstep. zstep. zstep.
    br_t_by B3 ltac:(brtac41).
     
    zstep. zstep. zstep.
    eapply K1; [exact E | exact RH | exact RN | exact RP | exact MU | exact WM | exact MI].
Qed.



Lemma ss41_mac0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  p mod 8 = 0 -> 0 <= p < 2^64 -> rw_cells psegsUS m p [C4 (Z_to_bv 64 0)] ->
  (forall z10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21
                       x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S41_CALL) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 p) x19 x20 x21 x22 x23
                    x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_MAC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros AL PR RH K0. unfold S41_MAC, S41_CALL in *.
  zstep. zstep. rewrite !land7_mod8_41, AL. br_t B0.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  br_f B1. zstep. apply K0.
Qed.

 
Lemma ss41_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_GZGETC) x2 x3 x4 x5 x6 x7 x8 x9 x18 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzgetc) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_CALL) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S41_CALL, S41_RET_GZGETC in *. do 2 zstep. exact K. Qed.

 
Lemma ss41_back : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_JOIN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_GZGETC) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S41_RET_GZGETC, S41_JOIN in *. zstep. exact K. Qed.

 
Lemma ss41_join : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S41_JOIN, S41_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 4 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss41_err : forall (Q : machine_state -> Prop) (SP e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_GZEOF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 e) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzeof) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S41_RET_GZERR, S41_RET_GZEOF in *.
  zstep. rewrite (sx32_small e ER).
  do 2 zstep. exact K.
Qed.



Lemma ss41_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S41_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S41_FMT) x9 x19 x20 x10 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_GZEOF) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold S41_RET_GZEOF, S41_RET_NOTE, S41_FMT in *. do 8 zstep. exact K. Qed.

 
Lemma ss41_tail : forall (Q : machine_state -> Prop) (c : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= c < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if c <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 c) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 c) x20 x21 x22 x23
                    x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S41_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros R K. unfold S41_RET_NOTE, S41_EXIT in *.
  zstep. zstep.
  assert (W : bv_wrap 32 (c mod 18446744073709551616) = c mod 2^32).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). Z.div_mod_to_equations; lia. }
  rewrite W, Z.shiftr_div_pow2 by lia.
  assert (D : (c mod 2^32) / 2^31 = if c <? 0 then 1 else 0)
    by (destruct (Z.ltb_spec c 0); Z.div_mod_to_equations; lia).
  rewrite D. destruct (c <? 0).
  - replace (bv_swrap 32 1) with 1 by (vm_compute; reflexivity). exact K.
  - replace (bv_swrap 32 0) with 0 by (vm_compute; reflexivity). exact K.
Qed.
