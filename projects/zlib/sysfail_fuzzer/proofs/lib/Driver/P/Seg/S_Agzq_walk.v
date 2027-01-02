(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S_GQ_HGET : Z := AddrPS.f_dsl_hget.
Definition S_GQ_NOTE : Z := AddrPS.f_dsl_note.
Definition S_GQ_EOF : Z := AddrPS.f_gzeof.
Definition S_GQ_RC0 : Z := (addr! (AddrPS.f_dsl_step + 0x35e8)).    

Lemma s_rc0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_RC0) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S_GQ_RC0, S_DEPI in *.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Definition S54_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1d24)).       
Definition S54_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x1d34)).    
Definition S54_RET_EOF : Z := (addr! (AddrPS.f_dsl_step + 0x1d40)).     
Definition S54_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1d54)).    
Definition S_FMT_GZ_EOF : Z := AddrPS.a_dsl_step_43.                    

Lemma S54_ENTRY_arm : S54_ENTRY = S_ARM_ENTRY 54.
Proof. vm_compute. reflexivity. Qed.

 
Lemma s54_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S54_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S54_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S54_ENTRY, S54_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s54_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S54_RET_EOF) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_EOF) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S54_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S54_RET_HGET, S54_RET_EOF, S_GQ_EOF, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. exact (KC PNZ).
Qed.

 
Lemma s54_s2 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S54_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_EOF) r
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S54_RET_EOF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S54_RET_EOF, S54_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_EOF in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s54_s3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S54_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S54_RET_NOTE in *.
   
  zstep.
  change (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x35e8))) with (Z_to_bv 64 S_GQ_RC0).
  apply s_rc0. exact K.
Qed.

 
 
 
Definition S52_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1da8)).       
Definition S52_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x1db8)).    
Definition S52_RET_TELL : Z := (addr! (AddrPS.f_dsl_step + 0x1dc4)).    
Definition S52_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1ddc)).    
Definition S_GQ_TELL : Z := AddrPS.f_gztell.
Definition S_FMT_GZ_TELL : Z := AddrPS.a_dsl_step_45.                   

Lemma S52_ENTRY_arm : S52_ENTRY = S_ARM_ENTRY 52.
Proof. vm_compute. reflexivity. Qed.

 
Lemma srl63_sign : forall v, -2^63 <= v < 2^63 -> Z.shiftr (v mod 2^64) 63 = (if v <? 0 then 1 else 0).
Proof.
  intros v R. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec v 0).
  - rewrite <- (Z.mod_add v 1 (2^64)) by lia. rewrite Z.mod_small by lia.
    replace (v + 1 * 2^64) with (1 * 2^63 + (v + 2^63)) by lia.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (v + 2^63)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

 
Lemma s52_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S52_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S52_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S52_ENTRY, S52_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s52_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S52_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_TELL) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S52_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S52_RET_HGET, S52_RET_TELL, S_GQ_TELL, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. exact (KC PNZ).
Qed.

 
Lemma s52_s2 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S52_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 r x8 (Z_to_bv 64 S_FMT_GZ_TELL) r
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S52_RET_TELL) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S52_RET_TELL, S52_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_TELL in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s52_s3 : forall (Q : machine_state -> Prop) (v : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= v < 2^63 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if v <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 v) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S52_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros VR K. unfold S_DEPI, S52_RET_NOTE in *.
   
  zstep.
  first [ rewrite (srl63_sign v VR)
        | match goal with |- context [Z.shiftr ?t 63] =>
            replace (Z.shiftr t 63) with (if v <? 0 then 1 else 0)
              by (rewrite <- (srl63_sign v VR); f_equal;
                  first [ reflexivity
                        | change 18446744073709551616 with (2^64); reflexivity
                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
          end ].
   
  zstep. exact K.
Qed.
