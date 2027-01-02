(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S2P_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xc5c)).         
Definition S2P_A0X : Z := AddrPS.p_dsl_step__c5c.                        
Definition S2P_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0xc90)).     
Definition S2P_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0xc9c)).       
Definition S2P_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0xcd8)).      
Definition S2P_RET_UNC2 : Z := (addr! (AddrPS.f_dsl_step + 0xcfc)).      
Definition S2P_RET_UNC : Z := (addr! (AddrPS.f_dsl_step + 0x2a68)).      
Definition S2P_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a70)).         
Definition S2P_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2a8c)).     
Definition S2P_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0x2ab4)).   
Definition S2P_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x2be8)).         
Definition S2P_RC : Z := (addr! (AddrPS.f_dsl_step + 0x2cd4)).           
Definition S2P_FMT : Z := AddrPS.a_dsl_step_68.       
Definition S2P_OUT : Z := AddrPS.a_dsl_step_69.       

Lemma S2P_ENTRY_arm : S2P_ENTRY = S_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.



Lemma ps2_s0 : forall (Q : machine_state -> Prop) (sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
   
  (sin = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 S2P_A0X) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (sin <> 0 -> sout = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
   
  (sin <> 0 -> sout <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) x8 (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_stage_bytes) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SIR SOR MI SI SO K0 K1 KC.
  unfold S2P_ENTRY, S2P_A0X, S2P_RET_STAGE, S_DEPI, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 8) with AddrPS.d_sc_in in SI by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1.   zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
       
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

 
Lemma ps2_s1 : forall (Q : machine_state -> Prop) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_U16) x2 x3 x4 x5 x6 x7 x8 n x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_u16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S2P_RET_STAGE, S2P_RET_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.



Lemma mod16385_recip2 : forall X, 0 <= X < 65536 ->
  X - Z.lor (Z.shiftl (Z.shiftr (Z.shiftr (Z.shiftl X 48 mod 18446744073709551616 * 4294770688) 64 mod 18446744073709551616) 30) 14
               mod 18446744073709551616)
            (Z.shiftr (Z.shiftr (Z.shiftl X 48 mod 18446744073709551616 * 4294770688) 64 mod 18446744073709551616) 30)
  = X mod 16385.
Proof.
  intros X HX.
  change 18446744073709551616 with (2^64).
  assert (E1 : Z.shiftl X 48 mod 2^64 = X * 2^48).
  { rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. }
  rewrite E1.
  assert (E2 : Z.shiftr (X * 2^48 * 4294770688) 64 = X * 65533).
  { rewrite Z.shiftr_div_pow2 by lia. replace (X * 2^48 * 4294770688) with (X * 65533 * 2^64) by lia.
    apply Z.div_mul. lia. }
  rewrite E2.
  assert (E3 : X * 65533 mod 2^64 = X * 65533) by (apply Z.mod_small; lia).
  rewrite E3.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as MB.
  assert (KB : 0 <= X / 16385 <= 3) by lia.
  assert (Q : Z.shiftr (X * 65533) 30 = X / 16385).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824. symmetry.
    apply (Z.div_unique (X * 65533) 1073741824 (X / 16385) (16381 * (X / 16385) + 65533 * (X mod 16385))); [left; lia| lia]. }
  rewrite Q.
  assert (E4 : Z.shiftl (X / 16385) 14 mod 2^64 = X / 16385 * 16384).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^14) with 16384. apply Z.mod_small. lia. }
  rewrite E4.
  assert (E5 : forall k, 0 <= k <= 3 -> Z.lor (k * 16384) k = k * 16385).
  { intros k Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity. }
  rewrite (E5 _ KB). lia.
Qed.

 
Lemma ps2_s2 : forall (Q : machine_state -> Prop) (SP X n : Z) (w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= X < 65536 -> 0 <= n < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C8 w1] -> rw_cells psegsS m (SP + 64) [C8 w2] ->
  (forall (m' : word -> option byte) (z11 z12 : word),
     mem_inv psegsS m' ->
     rw_cells psegsS m' (SP + 112) [C8 (Z_to_bv 64 (X mod 16385))] -> rw_cells psegsS m' (SP + 64) [C8 (Z_to_bv 64 n)] ->
     munch [(SP + 112, SP + 120); (SP + 64, SP + 72)] m m' -> wmono psegsS m m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_FLAG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 X) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB XR NR MI W1 W2 K.
  unfold S2P_RET_U16, S2P_RET_FLAG in *.
  pose proof (munch_refl [(SP + 112, SP + 120); (SP + 64, SP + 72)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  

  do 10 zstep.
  rewrite (mod16385_recip2 X XR).
  pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as XM.
   
  zstep.
  replace (Z.land (X mod 16385) 65535) with (X mod 16385)
    by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; change (2^16) with 65536; symmetry; apply Z.mod_small; lia).
   
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.



Lemma ps2_s3 : forall (Q : machine_state -> Prop) (SP two sin sout : Z) (n : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= two < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
   
  (two = 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_UNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 112)) (Z_to_bv 64 sin) n (Z_to_bv 64 sout) x15 x16 x17
                      x18 (Z_to_bv 64 two) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_uncompress) fc None m (seg_rom psegsS))) ->
   
  (two <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_UNC2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n (Z_to_bv 64 sout)
                      (Z_to_bv 64 (SP + 112)) (Z_to_bv 64 sin) (Z_to_bv 64 (SP + 64)) (Z_to_bv 64 sout) x15 x16 x17
                      x18 (Z_to_bv 64 two) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_uncompress2) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n (Z_to_bv 64 two) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB TR SIR SOR MI SI SO K0 K1.
  unfold S2P_RET_FLAG, S2P_RET_UNC, S2P_RET_UNC2, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 8) with AddrPS.d_sc_in in SI by reflexivity.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec two 0) as [T0|TN].
  - subst two. br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. exact (K1 TN).
Qed.

 
Lemma ps2_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S2P_FMT) x19 x9 x14 x18 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S2P_NOTE, S2P_RET_NOTE, S2P_FMT in *.
   
  do 7 zstep. exact K.
Qed.

 
Lemma ps2_s4u2 : forall (Q : machine_state -> Prop) (SP sl : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= sl < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 64) [C8 (Z_to_bv 64 sl)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S2P_FMT) x19 x9
                   (Z_to_bv 64 sl) rc x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_UNC2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SLR MI SL K. unfold S2P_RET_UNC2 in *.
   
  zstep. zstep. zstep.
  exact (ps2_note Q m F fc _ _ x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 _ x15 x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31 K).
Qed.

 
Lemma ps2_s4u : forall (Q : machine_state -> Prop) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S2P_FMT) x19 x9
                   x9 rc x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrPS.f_dsl_note) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_UNC) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S2P_RET_UNC in *.
   
  zstep. zstep.
  exact (ps2_note Q m F fc _ x2 x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x9 x15 x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31 K).
Qed.

 
Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma mod64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2^64).
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma ps2_s5 : forall (Q : machine_state -> Prop) (SP rcz dlen sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 dlen)] -> rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
   
  (rcz <> 0 ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 rcz) x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S2P_RC) fc None m (seg_rom psegsS))) ->
   
  (rcz = 0 -> 16384 < dlen ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 16384) x11 x12 x13 (Z_to_bv 64 dlen) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S2P_RC) fc None m (seg_rom psegsS))) ->
   
  (rcz = 0 -> dlen <= 16384 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S2P_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S2P_OUT)
                      (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dlen) x15 x16 x17
                      (Z_to_bv 64 rcz) x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_report) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI FR SO KN KB KR.
  unfold S2P_RET_NOTE, S2P_RC, S2P_RET_REPORT, S2P_OUT, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
     
    zstep. zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dlen) as [GT|LE].
    + br_t B1. try clear B1. exact (KB eq_refl GT).
    + br_f B1. try clear B1.
       
      do 6 zstep. exact (KR eq_refl LE).
  - br_t_by B0 ltac:(first [ apply (mod64_nz2 rcz); [lia| exact RNZ| exact B0]
                             | apply (land64_nz2 rcz); [lia| exact RNZ| exact B0] ]). all: try clear B0.
     
    exact (KN RNZ).
Qed.

 
Lemma ps2_s6 : forall (Q : machine_state -> Prop) (SP dlen sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> 0 <= dlen < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 112) [C8 (Z_to_bv 64 dlen)] -> rw_cells psegsS m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 1) (Z_to_bv 64 sout) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_KEEP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S2P_RET_REPORT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI FR SO K.
  unfold S2P_RET_REPORT, S2P_KEEP, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 16) with AddrPS.d_sc_out in SO by reflexivity.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.
