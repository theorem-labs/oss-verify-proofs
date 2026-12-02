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

Definition S35_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x448)).
Definition S35_RET_CSTR : Z := (addr! (AddrUS.f_dsl_step + 0x454)).    
Definition S35_RET_BM : Z := (addr! (AddrUS.f_dsl_step + 0x46c)).      
Definition S35_RET_GZO : Z := (addr! (AddrUS.f_dsl_step + 0x478)).     
Definition S35_RET_SL : Z := (addr! (AddrUS.f_dsl_step + 0x484)).      
Definition S35_RET_NFDS : Z := (addr! (AddrUS.f_dsl_step + 0x490)).    
Definition S35_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x4b0)).    
Definition S35_RET_HPUT : Z := (addr! (AddrUS.f_dsl_step + 0x2858)).   
Definition S35_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).       
Definition S35_FMT : Z := AddrUS.a_dsl_step_13.    

 
Lemma ss35_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_CSTR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 255) x12 x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_cstr) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S35_ENTRY, S35_RET_CSTR in *.
  do 3 zstep. exact K.
Qed.



Lemma ss35_c : forall (Q : machine_state -> Prop) (SP r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 ->
  (r = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S35_EXIT) fc None m (seg_rom psegsUS))) ->
  (r <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_BM) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128))
                       (Z_to_bv 64 (SP + 80)) x13 x14 x15 x16 x17
                       (Z_to_bv 64 r) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_build_mode) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_CSTR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR KS KC. unfold S35_RET_CSTR, S35_EXIT, S35_RET_BM in *.
  zstep.
  destruct (Z.eq_dec r 0) as [RZ|RNZ].
  - subst r. br_t Br. do 2 zstep. exact (KS eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia). do 5 zstep. exact (KC RNZ).
Qed.

 
Lemma ss35_bm : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_GZO) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (SP + 128))
                    x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzopen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_BM) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S35_RET_BM, S35_RET_GZO in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss35_go : forall (Q : machine_state -> Prop) (SP : Z) (f : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_SL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 f x18 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 f x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_GZO) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S35_RET_GZO, S35_RET_SL in *.
  do 3 zstep. exact K.
Qed.

 
Lemma ss35_sl : forall (Q : machine_state -> Prop) (SP p : Z) (len : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_NFDS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 p) len x11 x12 x13 x14 x15
                    x16 x17 len (Z_to_bv 64 (Z.b2z (0 <? p))) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_nfds) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 p) len x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_SL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P K. unfold S35_RET_SL, S35_RET_NFDS in *.
  do 3 zstep. exact K.
Qed.



Lemma ss35_nf : forall (Q : machine_state -> Prop) (SP : Z) (nfds : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S35_FMT)
                    (Z_to_bv 64 (SP + 128)) x18 x19 nfds x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 nfds x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_NFDS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S35_RET_NFDS, S35_RET_NOTE, S35_FMT in *.
  do 8 zstep. exact K.
Qed.



Lemma ss35_n : forall (Q : machine_state -> Prop) (SP p rw : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= p < 2^64 -> 0 <= rw < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C4 (Z_to_bv 64 rw)] ->
  (p = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S35_EXIT) fc None m (seg_rom psegsUS))) ->
  (p <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S35_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 p) x8 (Z_to_bv 64 5)
                       (Z_to_bv 64 p) (Z_to_bv 64 (rw + Z.b2z (rw <? 1))) x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_hput) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P RW MI CR KL KH. unfold S35_RET_NOTE, S35_EXIT, S35_RET_HPUT in *.
  zstep.
  destruct (Z.eq_dec p 0) as [PZ|PNZ].
  - subst p. br_f Br. do 3 zstep. exact (KL eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    zstep. rewrite (sx32_small rw ltac:(lia)).
    do 7 zstep. exact (KH PNZ).
Qed.

 
Lemma ss35_hp : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S35_RET_HPUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S35_RET_HPUT, S35_EXIT in *.
  do 2 zstep. exact K.
Qed.
