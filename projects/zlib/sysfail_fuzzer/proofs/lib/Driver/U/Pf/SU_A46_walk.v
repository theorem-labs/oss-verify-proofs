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

Definition S46_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x2364)).
Definition S46_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x2374)).     
Definition S46_RET_U16 : Z := (addr! (AddrUS.f_dsl_step + 0x2380)).      
Definition S46_RET_GZPC : Z := (addr! (AddrUS.f_dsl_step + 0x2394)).     
Definition S46_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x23a8)).    
Definition S46_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x23c4)).     
Definition S46_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         
Definition S46_FMT : Z := AddrUS.a_dsl_step_62.      

 
Lemma ss46_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S46_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S46_ENTRY, S46_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss46_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S46_RET_U16) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S46_RET_HGET, S46_RET_U16 in *.
  do 3 zstep. exact K.
Qed.



Lemma ss46_s2 : forall (Q : machine_state -> Prop) (SP pv : Z) (cw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 cw x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S46_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S46_RET_GZPC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) cw x12 x13 x14
                       x15 x16 x17 cw (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzputc) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 cw x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_RET_U16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV K0 KC. unfold S46_RET_U16, S46_EXIT, S46_RET_GZPC in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t Br. exact (K0 eq_refl).
  - br_f_by Br ltac:(Z.div_mod_to_equations; lia).
    do 4 zstep.
    exact (KC PNZ).
Qed.



Lemma ss46_s3 : forall (Q : machine_state -> Prop) (SP : Z) (rc pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S46_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    x18 pv x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_RET_GZPC) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S46_RET_GZPC, S46_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss46_s4 : forall (Q : machine_state -> Prop) (SP e : Z) (rc cw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S46_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 S46_FMT) cw
                    rc (Z_to_bv 64 e) x15 x16 x17 cw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    cw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S46_RET_GZERR, S46_RET_NOTE, S46_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 6 zstep. exact K.
Qed.

 
Lemma srlw_rc46 : forall rcz, -2^31 <= rcz < 2^31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (rcz mod 18446744073709551616)) 31) = if rcz <? 0 then 1 else 0.
Proof.
  intros rcz R.
  assert (E : bv_wrap 32 (rcz mod 18446744073709551616) = if rcz <? 0 then rcz + 4294967296 else rcz).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    destruct (Z.ltb_spec rcz 0) as [N|N].
    - rewrite <- (Z.mod_unique rcz 18446744073709551616 (-1) (rcz + 18446744073709551616)) by lia.
      symmetry. apply (Z.mod_unique _ _ 4294967295); lia.
    - rewrite (Z.mod_small rcz 18446744073709551616) by lia. apply Z.mod_small; lia. }
  rewrite E. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 31) with 2147483648.
  assert (H : forall z, -2147483648 <= z < 2147483648 -> bv_swrap 32 z = z).
  { intros z Rz. apply bv_swrap_small.
    unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 `div` 2) with (2 ^ 31). lia. }
  destruct (Z.ltb_spec rcz 0) as [N|N].
  - rewrite <- (Z.div_unique (rcz + 4294967296) 2147483648 1 (rcz + 2147483648)) by lia. apply H; lia.
  - rewrite (Z.div_small rcz 2147483648) by lia. apply H; lia.
Qed.

 
Lemma ss46_s5 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S46_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S46_RET_NOTE, S46_EXIT in *.
  do 3 zstep.
  rewrite (srlw_rc46 rcz RC).
  exact K.
Qed.
