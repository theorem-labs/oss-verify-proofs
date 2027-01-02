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

 
 
 
Definition S39_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x16e8)).        
Definition S39_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x16f8)).     
Definition S39_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x1704)).      
Definition S39_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x1710)).     
Definition S39_RET_READ : Z := (addr! (AddrPS.f_dsl_step + 0x1750)).     
Definition S39_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x1764)).      
Definition S39_RET_EOF : Z := (addr! (AddrPS.f_dsl_step + 0x1770)).      
Definition S39_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1790)).     
Definition S39_RET_REP : Z := (addr! (AddrPS.f_dsl_step + 0x17b8)).      
Definition S39_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x17d8)).     
Definition S_GQ_FLAG : Z := AddrPS.f_dsl_flag.
Definition S_GQ_READ : Z := AddrPS.f_gzread.
Definition S_GQ_REPORT : Z := AddrPS.f_dsl_report.
Definition S_GQ_KEEP : Z := AddrPS.f_keep.
Definition S_SC_IO39 : Z := AddrPS.d_sc_io.
Definition S_FMT_GZ_READ : Z := AddrPS.a_dsl_step_33.                    
Definition S_STR_DATA39 : Z := AddrPS.a_dsl_step_34.                     

Lemma S39_ENTRY_arm : S39_ENTRY = S_ARM_ENTRY 39.
Proof. vm_compute. reflexivity. Qed.

 
Lemma clamp39 : forall u, 0 <= u < 65536 ->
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

 
Lemma srlw31_sign39 : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (r mod 2 ^ 64)) 31) = (if r <? 0 then 1 else 0).
Proof.
  intros r R. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite Z.shiftr_div_pow2 by (vm_compute; discriminate).
  change (2 ^ 64) with 18446744073709551616 in *. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648 in *.
  destruct (Z.ltb_spec r 0).
  - assert (A : r mod 18446744073709551616 = r + 18446744073709551616)
      by (symmetry; apply Z.mod_unique_pos with (-1); lia).
    rewrite A.
    assert (B : (r + 18446744073709551616) mod 4294967296 = r + 4294967296).
    { symmetry. apply Z.mod_unique_pos with 4294967295; [lia|].
      change (4294967296 * 4294967295) with 18446744069414584320. lia. }
    rewrite B.
    replace ((r + 4294967296) / 2147483648) with 1
      by (apply Z.div_unique_pos with (r + 4294967296 - 2147483648); lia).
    reflexivity.
  - rewrite (Z.mod_small r 18446744073709551616) by lia. rewrite Z.mod_small by lia. rewrite Z.div_small by lia.
    reflexivity.
Qed.

 
Lemma s39_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S39_ENTRY, S39_RET_HGET, S_GQ_HGET in *.
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s39_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 pv) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S39_RET_HGET, S39_RET_U16, S_DSL_U16 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s39_s2 : forall (Q : machine_state -> Prop) (u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_FLAG) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S39_RET_U16, S39_RET_FLAG, S_GQ_FLAG in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma s39_s3 : forall (Q : machine_state -> Prop) (pv u kv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= u < 65536 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kv) x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 pv) (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_READ) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 S_SC_IO39)
                      (Z_to_bv 64 (u mod 32769)) x13 x14 x15 x16 x17
                      (Z_to_bv 64 kv) (Z_to_bv 64 pv) (Z_to_bv 64 (u mod 32769)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_READ) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kv) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 pv) (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_FLAG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR UR KS KC. unfold S39_RET_FLAG, S39_RET_READ, S_GQ_READ, S_DEPI, S_SC_IO39 in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (clamp39 u UR).
     
    zstep. zstep. zstep. zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s39_s4 : forall (Q : machine_state -> Prop) (r : word) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x19 (Z_to_bv 64 (sp + 112))
                      x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_READ) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S39_RET_READ, S39_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s39_s5 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_EOF) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x19 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 e) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_EOF) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S39_RET_ERR, S39_RET_EOF, S_GQ_EOF in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. exact K.
Qed.

 
Lemma s39_s6 : forall (Q : machine_state -> Prop) (v : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_READ) x20 x9 x21 v x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 v x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_EOF) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S39_RET_EOF, S39_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_READ in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s39_stub : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrPS.f_dsl_step + 0x2d28))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S_DEPI in *.
   
  zstep.
  match goal with |- context [bv_swrap 32 ?X] =>
    replace (bv_swrap 32 X) with (if r <? 0 then 1 else 0) by (symmetry; exact (srlw31_sign39 r RR))
  end.
   
  zstep. exact K.
Qed.

 
Lemma s39_s7 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  (r <= 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (0 < r ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_REP) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 S_STR_DATA39)
                      (Z_to_bv 64 0) (Z_to_bv 64 S_SC_IO39) (Z_to_bv 64 r) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_REPORT) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR KS KC. unfold S39_RET_NOTE, S39_RET_REP, S_GQ_REPORT, S_STR_DATA39, S_SC_IO39 in *.
   
  zstep.
  destruct (Z_lt_ge_dec 0 r) as [P|P].
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact (KC P).
  - br_f B0. try clear B0.
     
    zstep. apply (s39_stub _ r); [exact RR|]. exact (KS ltac:(lia)).
Qed.

 
Lemma s39_s8 : forall (Q : machine_state -> Prop) (r kv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 -> 0 <= kv < 2^64 ->
  (kv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (kv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S39_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 1)
                      (Z_to_bv 64 S_SC_IO39) (Z_to_bv 64 r) x14 x15 x16 x17
                      (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_KEEP) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_REP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR KR KS KC. unfold S39_RET_REP, S39_RET_KEEP, S_GQ_KEEP, S_SC_IO39 in *.
   
  zstep.
  destruct (Z.eq_dec kv 0) as [KZ|KNZ].
  - subst kv. br_f B0. try clear B0.
    zstep. apply (s39_stub _ r); [exact RR|]. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. exact (KC KNZ).
Qed.

 
Lemma s39_s9 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_KEEP) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S39_RET_KEEP in *.
   
  zstep. apply (s39_stub _ r); [exact RR| exact K].
Qed.
