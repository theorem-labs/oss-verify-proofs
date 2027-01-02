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

 
 
 
Definition S42_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x189c)).        
Definition S42_RET_HGET : Z := (addr! (AddrPS.f_dsl_step + 0x18ac)).     
Definition S42_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x18b8)).      
Definition S42_RET_UNG : Z := (addr! (AddrPS.f_dsl_step + 0x18f8)).      
Definition S42_RET_ERR : Z := (addr! (AddrPS.f_dsl_step + 0x190c)).      
Definition S42_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x1928)).     
Definition S_GQ_U16 : Z := AddrPS.f_dsl_u16.
Definition S_GQ_UNG : Z := AddrPS.f_gzungetc.
Definition S_FMT_GZ_UNGETC : Z := AddrPS.a_dsl_step_37.                  

Lemma S42_ENTRY_arm : S42_ENTRY = S_ARM_ENTRY 42.
Proof. vm_compute. reflexivity. Qed.

 
Fixpoint chk_from42 (f : Z -> bool) (n : nat) (z : Z) : bool :=
  match n with O => true | S k => f z && chk_from42 f k (z + 1) end.

Lemma chk_from42_ok : forall f n z, chk_from42 f n z = true -> forall k, z <= k < z + Z.of_nat n -> f k = true.
Proof.
  intros f n. induction n as [|n IH]; intros z H k Hk; [cbn in Hk; lia|].
  cbn [chk_from42] in H. apply andb_true_iff in H as [H1 H2].
  rewrite Nat2Z.inj_succ in Hk.
  destruct (Z.eq_dec k z) as [->|NE]; [exact H1|]. apply (IH (z + 1)); [exact H2|lia].
Qed.



Definition F42 (u : Z) : bool :=
  Z.land (Z.modulo (Z.sub u (Z.modulo (Z.mul (Z.shiftr (Z.modulo (Z.shiftr (Z.mul (Z.modulo (Z.shiftl u 48)
    18446744073709551616) 1065418752) 64) 18446744073709551616) 22) 258) 18446744073709551616)) 18446744073709551616) 65535
  =? u mod 258.

Lemma F42_c0 : chk_from42 F42 8192 0 = true.     Proof. vm_compute. reflexivity. Qed.
Lemma F42_c1 : chk_from42 F42 8192 8192 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma F42_c2 : chk_from42 F42 8192 16384 = true. Proof. vm_compute. reflexivity. Qed.
Lemma F42_c3 : chk_from42 F42 8192 24576 = true. Proof. vm_compute. reflexivity. Qed.
Lemma F42_c4 : chk_from42 F42 8192 32768 = true. Proof. vm_compute. reflexivity. Qed.
Lemma F42_c5 : chk_from42 F42 8192 40960 = true. Proof. vm_compute. reflexivity. Qed.
Lemma F42_c6 : chk_from42 F42 8192 49152 = true. Proof. vm_compute. reflexivity. Qed.
Lemma F42_c7 : chk_from42 F42 8192 57344 = true. Proof. vm_compute. reflexivity. Qed.

Lemma F42_ok : forall u, 0 <= u < 65536 -> F42 u = true.
Proof.
  intros u U.
  assert (N : Z.of_nat 8192 = 8192) by reflexivity.
  assert (u < 8192 \/ 8192 <= u < 16384 \/ 16384 <= u < 24576 \/ 24576 <= u < 32768 \/ 32768 <= u < 40960
          \/ 40960 <= u < 49152 \/ 49152 <= u < 57344 \/ 57344 <= u) as [R|[R|[R|[R|[R|[R|[R|R]]]]]]] by lia;
    [ apply (chk_from42_ok _ _ _ F42_c0) | apply (chk_from42_ok _ _ _ F42_c1) | apply (chk_from42_ok _ _ _ F42_c2)
    | apply (chk_from42_ok _ _ _ F42_c3) | apply (chk_from42_ok _ _ _ F42_c4) | apply (chk_from42_ok _ _ _ F42_c5)
    | apply (chk_from42_ok _ _ _ F42_c6) | apply (chk_from42_ok _ _ _ F42_c7) ]; rewrite N; lia.
Qed.

 
Lemma srlw31_sign : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (r mod 2 ^ 64)) 31) = (if r <? 0 then 1 else 0).
Proof.
  intros r R. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite Z.shiftr_div_pow2 by (vm_compute; discriminate).
  change (2 ^ 64) with 18446744073709551616 in *. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648 in *.
  destruct (Z.ltb_spec r 0).
  -  
    assert (A : r mod 18446744073709551616 = r + 18446744073709551616)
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

 
Lemma s42_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S42_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_HGET) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S42_ENTRY, S42_RET_HGET, S_GQ_HGET in *.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s42_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S42_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_U16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_RET_HGET) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S42_RET_HGET, S42_RET_U16, S_GQ_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s42_s2 : forall (Q : machine_state -> Prop) (pv u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= u < 65536 ->
  (pv = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (pv <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S42_RET_UNG) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u mod 258 - 1))
                      (Z_to_bv 64 (u mod 258 - 1)) (Z_to_bv 64 pv) (Z_to_bv 64 65535) x13 x14 x15 x16 x17
                      (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_UNG) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 pv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros PVR UR KS KC. unfold S42_RET_U16, S42_RET_UNG, S_GQ_UNG, S_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
     
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with |- context [Z.land ?E 65535] =>
      let H := fresh "H" in
      assert (H : Z.land E 65535 = u mod 258) by (apply Z.eqb_eq; exact (F42_ok u UR));
      rewrite H; clear H
    end.
    replace (u mod 258 + -1) with (u mod 258 - 1) by lia.
     
    zstep. zstep. zstep. exact (KC PNZ).
Qed.

 
Lemma s42_s3 : forall (Q : machine_state -> Prop) (r : word) (sp : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsS m (sp + 112) [C4 w] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (sp + 112) [C4 (Z_to_bv 64 0)] -> munch [(sp + 112, sp + 116)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S42_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x18 (Z_to_bv 64 (sp + 112))
                      x12 x13 x14 x15 x16 x17 x18 r x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_GQ_ERR) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_RET_UNG) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CQ MI K. unfold S42_RET_UNG, S42_RET_ERR, S_GQ_ERR in *.
  pose proof (munch_refl [(sp + 112, sp + 116)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma s42_s4 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsS m (sp + 112) [C4 (Z_to_bv 64 e)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S42_RET_NOTE) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S_FMT_GZ_UNGETC) x9 x19
                   (Z_to_bv 64 e) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_GQ_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_RET_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros IE CQ K. unfold S42_RET_ERR, S42_RET_NOTE, S_GQ_NOTE, S_FMT_GZ_UNGETC in *.
   
  zstep. rewrite (sx32_s32W e IE).
   
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma s42_s5 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S42_RET_NOTE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RR K. unfold S42_RET_NOTE, S_DEPI in *.
   
  zstep.
  match goal with |- context [bv_swrap 32 ?X] =>
    replace (bv_swrap 32 X) with (if r <? 0 then 1 else 0) by (symmetry; exact (srlw31_sign r RR))
  end.
   
  zstep. exact K.
Qed.
