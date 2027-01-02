(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A24_lbl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Lemma ib_land64_nzO : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegsUS m dst [CB (Z.to_nat len) junk] -> mem_inv psegsUS m ->
  evt psegsUS (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

 
 
 
Lemma sw_head : forall (Q : machine_state -> Prop) (V : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_U8) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 V) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_IB_ENTRY, SU_IB_RET_U8 in *.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma sw_u8_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                         x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_IB_RET_U8, SU_IB_RET_FLAG in *.
  zstep. zstep. zstep. exact K.
Qed.

 


 
Lemma sw_flag_ret : forall (Q : machine_state -> Prop) (u Din Dwin : Z) (y1 y2 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 256 -> 0 < Din < 2^64 -> 0 < Dwin < 2^64 ->
  mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (Z.land u 7 + 8)) x8 (Z_to_bv 64 Din)
                         (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17
                         x10 (Z_to_bv 64 u) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_stage_bytes) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 u) x20 x21 x22 x23 x24 x25 x26
                         x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros U0 DIN DWIN MI STC K.
  unfold SU_IB_RET_FLAG, SU_IB_RET_STAGE, PDSL_STATICS in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. br_t B0. try clear B0.
   
  zstep. zstep. br_t B1. try clear B1.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

 
Lemma sw_flag_ret_skip : forall (Q : machine_state -> Prop) (Din Dwin : Z) (y1 y2 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= Din < 2^64 -> 0 <= Dwin < 2^64 -> (Din = 0 \/ Dwin = 0) ->
  mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (forall a0' a1' : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) a0' a1' x12 x13 x14 x15 x16 x17
                           x10 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_IB_EXIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                         x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros DIN DWIN NUL MI STC K.
  unfold SU_IB_RET_FLAG, SU_IB_EXIT, PDSL_STATICS in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec Din 0) as [D0|D0].
  -  
    subst Din. br_f B0. try clear B0. zstep. eapply K.
  - assert (W0 : Dwin = 0) by lia. subst Dwin.
    br_t B0. try clear B0.
     
    zstep. zstep. br_f B1. try clear B1. zstep. eapply K.
Qed.

 
 
 
Lemma sw_note0_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_NOTE0) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_IB_RET_NOTE0, SU_IB_EXIT in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma sw_back_ret : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_END) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                         (Z_to_bv 64 (SP + 128)) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_inflateBackEnd) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_BACK) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold SU_IB_RET_BACK, SU_IB_RET_END in *.
  zstep. zstep. zstep. exact K.
Qed.

 


 
Lemma sw_end_ret : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_NOTE1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                         x8 (Z_to_bv 64 SU_FMT_IB_WB) x9 x19 x18 x20 x10 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_END) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB K. unfold SU_IB_RET_END, SU_IB_RET_NOTE1, SU_FMT_IB_WB in *.
  do 9 zstep. exact K.
Qed.

 


 
Lemma sw_note1_ret : forall (Q : machine_state -> Prop) (SP c0 c1 c2 tot cal sto h : Z) (pad : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= sto < 2^31 ->
  rw_cells psegsUS m (SP + 80) [C8 (Z_to_bv 64 c0); C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 cal);
                                C4 (Z_to_bv 64 sto); C4 pad; C8 (Z_to_bv 64 h)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                         x8 (Z_to_bv 64 SU_FMT_IB_OUTN) (Z_to_bv 64 tot) (Z_to_bv 64 cal) (Z_to_bv 64 sto) (Z_to_bv 64 h) x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_NOTE1) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB STO CTX K. unfold SU_IB_RET_NOTE1, SU_IB_RET_NOTE2, SU_FMT_IB_OUTN in *.
  do 8 zstep.
  rewrite (sx32_small sto) by exact STO.
  exact K.
Qed.

 
 
 
Lemma sw_note2_ret : forall (Q : machine_state -> Prop) (rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rc < 2^31 ->
  (forall s4' : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rc =? 1 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                           x18 x19 s4' x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_IB_EXIT) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 (Z_to_bv 64 rc) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_IB_RET_NOTE2) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU_IB_RET_NOTE2, SU_IB_EXIT in *.
   
  zstep. zstep. zstep.
  replace (Z.b2z (0 <? Z.land (rc + -1) 18446744073709551615)) with (if rc =? 1 then 0 else 1); [eapply K|].
  destruct (Z.eqb_spec rc 1) as [->|NE]; [reflexivity|].
  assert (P : 0 < Z.land (rc + -1) 18446744073709551615).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    destruct (Z.lt_ge_cases (rc + -1) 0).
    - rewrite <- (Z.mod_add (rc + -1) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  apply Z.ltb_lt in P. rewrite P. reflexivity.
Qed.

 


 
 
Definition ib_fresh_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Lemma sw_stage_ret : forall (Q : machine_state -> Prop) (SP wb inn Din Dwin : Z) (y1 y2 : word) (zj : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= inn < 2^64 -> 0 <= wb < 2^64 ->
  mem_inv psegsUS m ->
  rw_cells psegsUS m (SP + 128) [CB 112 zj] ->
  rw_cells psegsUS m SU_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
  (forall (m' : word -> option byte) (w5 w6 w7 w15 w16 w17 w28 w29 w30 w31 : word),
     mem_inv psegsUS m' -> munch [(SP + 128, SP + 240)] m m' -> wmono psegsUS m m' ->
     rw_cells psegsUS m' (SP + 128) ib_fresh_cells ->
     rw_cells psegsUS m' SU_IB_FA_READY [CB 1 [Z_to_bv 8 1]] ->
     rw_cells psegsUS m' AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_INIT) (Z_to_bv 64 SP) x3 x4 w5 w6 w7 x8 (Z_to_bv 64 wb)
                         (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 wb) (Z_to_bv 64 Dwin) (Z_to_bv 64 SU_IB_VERSION) (Z_to_bv 64 112)
                         w15 w16 w17 x18 (Z_to_bv 64 inn) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 w28 w29 w30 w31)
           F (Z_to_bv 64 AddrUS.f_inflateBackInit_) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) (Z_to_bv 64 inn) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_IB_RET_STAGE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB INR WBR MI ZJ FA STC K.
  unfold SU_IB_RET_STAGE, SU_IB_RET_INIT, SU_IB_VERSION, SU_IB_FA_READY in *. unfold PDSL_STATICS in *.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply evt_cut; [eapply (memset_specZ (SP + 128) 0 112) with (F := F) (fc := fc) (m := m) (junk := zj); [lia| lia| lia| lia| exact ZJ| exact MI]|].
  cbv beta. intros ms1 PO1. unfold memset_postZ in PO1.
  destruct PO1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & Z1).
  replace (SP + 128 + 112) with (SP + 240) in MU1 by lia.
  change (0 mod 256) with 0 in Z1. change (Z.to_nat 112) with 112%nat in Z1.
  rewrite (ret_pc_even (addr! (AddrUS.f_dsl_step + 0xef0))) by (cbn; lia).
  assert (FA1 : rw_cells psegsUS m1 (addr! (AddrUS.d_dsl_alloc_armed + 4)) [CB 1 [Z_to_bv 8 1]])
    by (eapply rw_cells_transport; [exact FA| exact MU1| exact WM1| cbn; lia]).
  assert (STC1 : rw_cells psegsUS m1 AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)])
    by (eapply rw_cells_transport; [exact STC| exact MU1| exact WM1| cbn; lia]).
  clear FA STC.
   
  apply (rw_cells_split_CB psegsUS m1 (SP + 128) [] 112 _ [] [64; 8; 8; 8; 24]%nat) in Z1; [| reflexivity].
  cbn [mk_CB_cells app] in Z1.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (ZF : rw_cells psegsUS m1 (SP + 128) ib_fresh_cells).
  { eapply (Stdio_pure.rw_cells_recast psegsUS); [exact Z1| cbn; repeat split; reflexivity| vm_compute; reflexivity| reflexivity]. }
  eapply (K m1 t0' t1' t2' a5' a6' a7' t3' t4' t5' t6'); [exact MI1| exact MU1| exact WM1| exact ZF| exact FA1| exact STC1].
Qed.

 


 
Definition SU_IB_FNV : Z := 1469598103934665603.    

Definition ib_ctx0_cells (Din inn pre : Z) : list cell :=
  [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 inn); C4 (Z_to_bv 64 pre); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 SU_IB_FNV)].
Definition ib_zst_cells (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (Z_to_bv 64 nin); C4 (Z_to_bv 64 ain); CB 44 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook);
   C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 j2].

Lemma sw_init_ret : forall (Q : machine_state -> Prop) (SP wb inn pre rc Din Dwin S : Z) (y1 y2 : word) (cj j1 j2 : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= inn < 2^32 -> (pre = 0 \/ pre = 1) ->
  -2^31 <= rc < 2^31 -> 0 <= wb < 2^64 -> 0 <= Din < 2^64 -> length j1 = 56%nat ->
  mem_inv psegsUS m ->
  rw_cells psegsUS m AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
   
  (rc <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_NOTE0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb)
                         x8 (Z_to_bv 64 SU_FMT_IB_INIT) (Z_to_bv 64 wb) (Z_to_bv 64 rc) x14 x15 x16 x17
                         (Z_to_bv 64 pre) (Z_to_bv 64 inn) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS))) ->
   
  (rc = 0 -> rw_cells psegsUS m (SP + 80) [CB 48 cj]) ->
  (rc = 0 -> rw_cells psegsUS m (SP + 128) [CB 56 j1; C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook);
                                            C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0); CB 24 j2]) ->
  (rc = 0 ->
     forall (m' : word -> option byte),
       mem_inv psegsUS m' -> munch [(SP + 128, SP + 240); (SP + 80, SP + 128)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' (SP + 80) (ib_ctx0_cells Din inn pre) ->
       rw_cells psegsUS m' (SP + 128) (ib_zst_cells (if pre =? 1 then Din else 0) (if pre =? 1 then inn else 0)
                                                    (firstn 44 (skipn 4 (skipn 8 j1))) S j2) ->
       rw_cells psegsUS m' AddrUS.d_sc_in [C8 (Z_to_bv 64 Din); C8 y1; C8 y2; C8 (Z_to_bv 64 Dwin)] ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_IB_RET_BACK) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb)
                           (Z_to_bv 64 (SP + 128)) (Z_to_bv 64 AddrUS.f_ib_in) (Z_to_bv 64 (SP + 80)) (Z_to_bv 64 AddrUS.f_ib_out)
                           (Z_to_bv 64 (SP + 80)) x15 x16 x17
                           (Z_to_bv 64 pre) (Z_to_bv 64 inn) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrUS.f_inflateBack) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) (Z_to_bv 64 rc) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pre) (Z_to_bv 64 inn) (Z_to_bv 64 PDSL_STATICS) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_IB_RET_INIT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB INR PRE RCR WBR DIN LJ1 MI STC KF CTX0 ZST0 KS.
  unfold SU_IB_RET_INIT, SU_IB_RET_NOTE0, SU_IB_RET_BACK, SU_FMT_IB_INIT in *. unfold PDSL_STATICS in *.
  zstep.    
  destruct (Z.eq_dec rc 0) as [RZ|RNZ].
  - subst rc. br_f B0. clear B0.
    zstep.    
    specialize (KS eq_refl). specialize (CTX0 eq_refl). specialize (ZST0 eq_refl).
    pose proof (munch_refl [(SP + 128, SP + 240); (SP + 80, SP + 128)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    apply (rw_cells_split_CB psegsUS m (SP + 80) [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in CTX0; [| reflexivity]. cbn [mk_CB_cells app] in CTX0.
    apply (rw_cells_split_CB psegsUS m (SP + 128) [] 56 _ _ [8; 4; 44]%nat) in ZST0; [| reflexivity]. cbn [mk_CB_cells app] in ZST0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    name_mem mc.
    lazymatch type of CTX0 with rw_cells _ _ _ [_; _; _; CB 8 ?c3; _; CB 8 ?c5] =>
      assert (CTX1 : rw_cells psegsUS mc (SP + 80) [C8 (Z_to_bv 64 Din); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                                                   CB 8 c3; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 c5])
        by (eapply (Stdio_pure.rw_cells_recast psegsUS); [exact CTX0| | reflexivity| reflexivity];
            pose proof CTX0 as [[CW _] _]; cbn in CW |- *; tauto)
    end.
    clear CTX0.
     
    zstep. zstep. zstep. zstep.
    destruct PRE as [-> | ->].
    +  
      br_t B1. clear B1.
      zstep. zstep.    
      zstep. zstep.    
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.    
      zstep.    
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC].
    +  
      br_f B1. clear B1.
      zstep. zstep. zstep. zstep.    
      zstep. zstep.    
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      zstep.
      name_mem mf.
      eapply (KS mf); [exact MI| exact MU| exact WM| exact CTX1| exact ZST0| exact STC].
  - lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:B0 end.
    + zify_cond B0. clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      apply KF. exact RNZ.
    + exfalso. zify_cond B0. pose proof (ib_land64_nzO rc ltac:(lia) RNZ) as NZ. lia.
Qed.
