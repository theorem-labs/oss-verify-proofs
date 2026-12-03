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

Definition S47_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x384)).
Definition S47_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x394)).     
Definition S47_RET_CSTR : Z := (addr! (AddrUS.f_dsl_step + 0x3a4)).     
Definition S47_RET_GZPS : Z := (addr! (AddrUS.f_dsl_step + 0x3c4)).     
Definition S47_RET_STRLEN : Z := (addr! (AddrUS.f_dsl_step + 0x3d0)).   
Definition S47_RET_GZERR : Z := (addr! (AddrUS.f_dsl_step + 0x3e4)).    
Definition S47_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x23c4)).    
Definition S47_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition S47_FMT : Z := AddrUS.a_dsl_step_11.      

 
Lemma ss47_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14
                    x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S47_ENTRY, S47_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss47_s1 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_CSTR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 4096) x12 x13 x14
                    x15 x16 x17 pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_cstr) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S47_RET_HGET, S47_RET_CSTR in *.
  do 4 zstep. exact K.
Qed.



Lemma ss47_s2 : forall (Q : machine_state -> Prop) (SP pv sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S47_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sv = 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 pv) (Z_to_bv 64 sv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S47_EXIT) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 -> sv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_GZPS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sv)
                       x12 x13 x14 x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 sv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                       x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzputs) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_CSTR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PV SV K0 K1 KC. unfold S47_RET_CSTR, S47_EXIT, S47_RET_GZPS in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f Br. zstep. exact (K0 eq_refl).
  - br_t_by Br ltac:(Z.div_mod_to_equations; lia).
    zstep.
    zstep.
    destruct (Z.eq_dec sv 0) as [SZ|SNZ].
    + subst sv. br_f Bs. zstep. exact (K1 PNZ eq_refl).
    + br_t_by Bs ltac:(Z.div_mod_to_equations; lia).
      do 3 zstep.
      exact (KC PNZ SNZ).
Qed.

 
Lemma ss47_s3 : forall (Q : machine_state -> Prop) (SP : Z) (rc sw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_STRLEN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc sw x11 x12 x13 x14 x15 x16 x17
                    x18 sw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_strlen) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                    x18 sw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_GZPS) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S47_RET_GZPS, S47_RET_STRLEN in *.
  do 3 zstep. exact K.
Qed.



Lemma ss47_s4 : forall (Q : machine_state -> Prop) (SP : Z) (nw pv w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C4 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_GZERR) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 pv (Z_to_bv 64 (SP + 128))
                       x12 x13 x14 x15 x16 x17 pv nw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 nw x11 x12 x13 x14 x15 x16 x17
                    pv x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_STRLEN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold S47_RET_STRLEN, S47_RET_GZERR in *.
  pose proof (munch_refl [(SP + 128, SP + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  do 5 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.



Lemma ss47_s5 : forall (Q : machine_state -> Prop) (SP e : Z) (rc nw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S47_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x8 (Z_to_bv 64 S47_FMT) nw
                    rc (Z_to_bv 64 e) x15 x16 x17 x18 nw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rc x10 x11 x12 x13 x14 x15 x16 x17
                    x18 nw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_GZERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros ER MI CE K. unfold S47_RET_GZERR, S47_RET_NOTE, S47_FMT in *.
  zstep. rewrite (sx32_small e ER).
  do 7 zstep. exact K.
Qed.

 
Lemma srlw_rc47 : forall rcz, -2^31 <= rcz < 2^31 ->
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

 
Lemma ss47_s6 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 S47_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold S47_RET_NOTE, S47_EXIT in *.
  do 3 zstep.
  rewrite (srlw_rc47 rcz RC).
  exact K.
Qed.
