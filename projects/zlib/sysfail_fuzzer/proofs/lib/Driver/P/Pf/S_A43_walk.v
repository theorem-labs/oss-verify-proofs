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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_Agzq_walk S_Agzq_walk2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition S43_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x15c)).         
Definition S43_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x16c)).      
Definition S43_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x178)).       
Definition S43_RET_GETS : Z := (addr! (AddrPS.f_dsl_step + 0x1b4)).      
Definition S43_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x1cc)).       
Definition S43_RET_EOF : Z := (addr! (AddrPS.f_dsl_step + 0x1d8)).       
Definition S43_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1f8)).      
Definition S43_RET_STRLEN : Z := (addr! (AddrPS.f_dsl_step + 0x208)).    
Definition S43_STUB : Z := (addr! (AddrPS.f_dsl_step + 0x33d4)).         
Definition S43_TAIL_E1 : Z := (addr! (AddrPS.f_dsl_step + 0x1894)).      
Definition S_GQ_GETS : Z := AddrPS.f_gzgets.
Definition S_GQ_STRLEN : Z := AddrPS.f_strlen.
Definition S_SC_IO43 : Z := AddrPS.d_sc_io.
Definition S_FMT_GZ_GETS : Z := AddrPS.a_dsl_step_5.                     
Definition S_STR_LINE43 : Z := AddrPS.a_dsl_step_6.                      

Lemma S43_ENTRY_arm : S43_ENTRY = S_ARM_ENTRY 43.
Proof. vm_compute. reflexivity. Qed.

 
Lemma clamp43 : forall u, 0 <= u < 65536 ->
  bv_swrap 32 (u + Z.land ((Z.b2z (u <? 32769) + -1) mod 18446744073709551616) 18446744073709518847) = u mod 32769.
Proof.
  intros u U. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  destruct (Z.ltb_spec u 32769) as [L|L]; cbn [Z.b2z].
  - change ((1 + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l, Z.add_0_r.
    rewrite (Z.mod_small u 32769) by lia. rewrite Z.mod_small by lia. lia.
  - change ((0 + -1) mod 18446744073709551616) with 18446744073709551615.
    change (Z.land 18446744073709551615 18446744073709518847) with 18446744073709518847.
    assert (E1 : u mod 32769 = u - 32769) by (symmetry; apply Z.mod_unique_pos with 1; lia).
    assert (E2 : (u + 18446744073709518847 + 2147483648) mod 4294967296 = u - 32769 + 2147483648).
    { symmetry. apply Z.mod_unique_pos with 4294967296; [lia|].
      change (4294967296 * 4294967296) with 18446744073709551616. lia. }
    rewrite E1, E2. lia.
Qed.

 
Lemma s43_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S43_ENTRY, S43_RET_HGET, S_GQ_HGET in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s43_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S43_RET_HGET, S43_RET_U16, S_DSL_U16 in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma s43_s2 : forall (Q : machine_state -> Prop) (pv u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= u < 65536 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_GETS) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 S_SC_IO43)
                      (Z_to_bv 64 (u mod 32769)) x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) (Z_to_bv 64 (u mod 32769)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_GETS) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR UR KS KC. unfold S43_RET_U16, S43_RET_GETS, S_GQ_GETS, S_DEPI, S_SC_IO43 in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (clamp43 u UR).
     
    zstep. zstep. zstep. zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s43_s3 : forall (Q : machine_state -> Prop) (r sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 ->
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x18
                      (Z_to_bv 64 (sp + 112)) x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (if r =? 0 then 1 else 0)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_GETS) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR CQ MI K. unfold S43_RET_GETS, S43_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  replace (Z.b2z (r <? 1)) with (if r =? 0 then 1 else 0)
    by (destruct (Z.eqb_spec r 0); destruct (Z.ltb_spec r 1); cbn; lia).
   
  zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s43_s4 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_EOF) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x18 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 e) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_EOF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S43_RET_ERR, S43_RET_EOF, S_GQ_EOF in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. exact K.
Qed.

 
Lemma s43_s5 : forall (Q : machine_state -> Prop) (v : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_GETS) x19 x20 x21 v x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 v x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_EOF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S43_RET_EOF, S43_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_GETS in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s43_stub : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_STUB) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S43_STUB, S_DEPI in *.
   
  zstep. zstep. exact K.
Qed.

 
Lemma s43_s6 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 ->
  (r = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (r <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S43_RET_STRLEN) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) (Z_to_bv 64 r) x11 x12 x13 x14
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_STRLEN) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR KS KC. unfold S43_RET_NOTE, S43_RET_STRLEN, S_GQ_STRLEN in *.
   
  zstep.
  destruct (Z.eq_dec r 0) as [RZ|RNZ].
  - subst r. br_f B0. try clear B0.
     
    zstep. apply s43_stub. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. exact (KC RNZ).
Qed.

 
Lemma s43_s7 : forall (Q : machine_state -> Prop) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_STR_LINE43) (Z_to_bv 64 0) x13 n x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_TAIL_E1) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S43_RET_STRLEN) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S43_RET_STRLEN, S43_TAIL_E1, S_STR_LINE43 in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.
