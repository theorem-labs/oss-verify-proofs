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

Definition S43_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1d8)).
Definition S43_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x1e8)).     
Definition S43_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0x1f8)).      
Definition S43_RET_GZS : Z := (addr! (AddrUS.f_dsl_step + 0x218)).      
Definition S43_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x230)).    
Definition S43_RET_GZEOF : Z := (addr! (AddrUS.f_dsl_step + 0x23c)).    
Definition S43_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x25c)).     
Definition S43_RET_STRLEN : Z := (addr! (AddrUS.f_dsl_step + 0x26c)).   
Definition S43_RET_REPORT : Z := (addr! (AddrUS.f_dsl_step + 0x1f50)).  
Definition S43_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S43_SCIO : Z := AddrUS.d_sc_io.           
Definition S43_FMT : Z := AddrUS.a_dsl_step_7.       
Definition S43_LINE : Z := AddrUS.a_dsl_step_8.      

 
Lemma ss43_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S43_ENTRY, S43_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss43_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_BND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 32768)
                    x12 x13 x14 x15 x16 x17 x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S43_RET_HGET, S43_RET_BND in *.
  do 4 zstep. exact K.
Qed.



Lemma ss43_s2 : forall (Q : machine_state -> Prop) (SP pv n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= n <= 32768 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S43_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_GZS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 S43_SCIO)
                       (Z_to_bv 64 n) x13 x14 x15 x16 x17
                       (Z_to_bv 64 n) (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzgets) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV NB K0 KC. unfold S43_RET_BND, S43_EXIT, S43_RET_GZS, S43_SCIO in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    do 6 zstep. exact (KC PNZ).
Qed.

 
Lemma seqz_val43 : forall rv, 0 <= rv < 2^64 -> Z.b2z (rv mod 18446744073709551616 <? 1) = if rv =? 0 then 1 else 0.
Proof.
  intros rv R. rewrite Z.mod_small by lia.
  destruct (Z.eqb_spec rv 0) as [->|NZ]; [reflexivity|].
  replace (rv <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.



Lemma ss43_s3 : forall (Q : machine_state -> Prop) (SP rv : Z) (pv nw w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= rv < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rv) pv
                       (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15 x16 x17 nw pv (Z_to_bv 64 (if rv =? 0 then 1 else 0))
                       x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rv) x11 x12 x13 x14 x15 x16 x17
                    nw pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_GZS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RV MI CW K. unfold S43_RET_GZS, S43_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 6 zstep.
  match goal with |- context [Z.b2z ?cnd] =>
    replace (Z.b2z cnd) with (if rv =? 0 then 1 else 0)
      by (rewrite ?Z.mod_small, ?Z.land_ones by lia; rewrite ?(Z.mod_small rv) by lia;
          destruct (Z.eqb_spec rv 0) as [E0|NZ];
          [ rewrite ?E0; reflexivity
          | first [ (replace cnd with false by (symmetry; apply Z.ltb_ge; lia); reflexivity)
                  | (rewrite (seqz_val43 rv RV), (proj2 (Z.eqb_neq rv 0) NZ); reflexivity) ] ])
  end.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma ss43_s4 : forall (Q : machine_state -> Prop) (SP e : Z) (pv : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_GZEOF) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 (Z_to_bv 64 e) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_gzeof) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S43_RET_GZERR, S43_RET_GZEOF in *.
  zstep. rewrite (sx32_small e ER).
  do 2 zstep. exact K.
Qed.



Lemma ss43_s5 : forall (Q : machine_state -> Prop) (SP : Z) (ev nw nl ew : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S43_FMT) nw nl
                    ew ev x16 x17 nw x19 nl ew x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 ev x11 x12 x13 x14 x15 x16 x17
                    nw x19 nl ew x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_GZEOF) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S43_RET_GZEOF, S43_RET_NOTE, S43_FMT in *.
  do 8 zstep. exact K.
Qed.

 
Lemma ss43_s6 : forall (Q : machine_state -> Prop) (SP rv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= rv < 2^64 ->
  (rv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S43_EXIT) fc None m (seg_rom psegsUS))) ->
  (rv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_STRLEN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rv) (Z_to_bv 64 rv)
                       x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_strlen) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rv) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RV K0 KS. unfold S43_RET_NOTE, S43_EXIT, S43_RET_STRLEN in *.
  zstep.
  destruct (Z.eq_dec rv 0) as [RZ|RNZ].
  - subst rv. br_f Br. do 3 zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    do 2 zstep. exact (KS RNZ).
Qed.



Lemma ss43_s7 : forall (Q : machine_state -> Prop) (SP : Z) (sw lw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S43_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 sw x8 (Z_to_bv 64 S43_LINE)
                    (Z_to_bv 64 0) sw lw x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 sw lw x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_STRLEN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S43_RET_STRLEN, S43_RET_REPORT, S43_LINE in *.
  do 8 zstep. exact K.
Qed.

 
Lemma ss43_s8 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S43_RET_REPORT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S43_RET_REPORT, S43_EXIT in *.
  do 3 zstep. exact K.
Qed.
