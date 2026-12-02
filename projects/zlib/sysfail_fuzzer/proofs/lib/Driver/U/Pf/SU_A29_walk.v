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

Definition SU29_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1f54)).
Definition SU29_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1f5c)).      
Definition SU29_TAKE : Z := (addr! (AddrUS.f_dsl_step + 0x1f70)).
Definition SU29_RET_TAKE : Z := (addr! (AddrUS.f_dsl_step + 0x1f80)).    
Definition SU29_BND : Z := (addr! (AddrUS.f_dsl_step + 0x259c)).
Definition SU29_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0x25a8)).     
Definition SU29_RET_FILL : Z := (addr! (AddrUS.f_dsl_step + 0x25cc)).    
Definition SU29_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x25d0)).
Definition SU29_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x25ec)).    
Definition SU29_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0x2c98)).
Definition SU29_RET_SET : Z := (addr! (AddrUS.f_dsl_step + 0x2ca4)).     
Definition SU29_RET_DIG : Z := (addr! (AddrUS.f_dsl_step + 0x2cb4)).     
Definition SU29_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x2cd0)).    
Definition SU29_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).        
Definition SU29_FMT : Z := AddrUS.a_dsl_step_77.    
 
Definition SU29_TARGET (r : Z) : Z := if r =? 1 then SU29_BND else if r =? 0 then SU29_TAKE else SU29_HGET.

Lemma su29_target1 : SU29_TARGET 1 = SU29_BND.
Proof. reflexivity. Qed.

Lemma su29_target0 : SU29_TARGET 0 = SU29_TAKE.
Proof. reflexivity. Qed.

Lemma su29_target23 : forall r, r <> 1 -> r <> 0 -> SU29_TARGET r = SU29_HGET.
Proof.
  intros r N1 N0. unfold SU29_TARGET.
  rewrite (proj2 (Z.eqb_neq r 1) N1), (proj2 (Z.eqb_neq r 0) N0). reflexivity.
Qed.

 
Lemma su29_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_U8) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_u8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_ENTRY, SU29_RET_U8 in *.
  do 2 zstep. exact K.
Qed.



Lemma su29_s1 : forall (Q : machine_state -> Prop) (SP b : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b < 256 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b mod 4)) (Z_to_bv 64 1) x11 x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (SU29_TARGET (b mod 4))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros B MI CW K. unfold SU29_RET_U8 in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  do 3 zstep.
  replace (Z.land b 3) with (b mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound b 4 ltac:(lia)) as RB.
  set (r := b mod 4) in *. clearbody r.
  destruct (Z.eq_dec r 1) as [R1E|R1N].
  -  
    subst r. rewrite su29_target1 in K. unfold SU29_BND in K.
    zstep. br_t B1. try clear B1.
    match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
  - zstep. br_f B1. try clear B1.
    destruct (Z.eq_dec r 0) as [R0E|R0N].
    +  
      subst r. rewrite su29_target0 in K. unfold SU29_TAKE in K.
      zstep. br_f B2. try clear B2.
      match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
    +  
      rewrite (su29_target23 r R1N R0N) in K. unfold SU29_HGET in K.
      zstep. br_t B2. try clear B2.
      match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma su29_take0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_TAKE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 65536)
                    (Z_to_bv 64 (SP + 128)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_take) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_TAKE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_TAKE, SU29_RET_TAKE in *.
  do 4 zstep. exact K.
Qed.



Lemma su29_take1 : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    w x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_JOIN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_TAKE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold SU29_RET_TAKE, SU29_JOIN in *.
  do 3 zstep. exact K.
Qed.

 
Lemma su29_bnd0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_BND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 65536) x12 x13
                    x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_BND, SU29_RET_BND in *.
  do 3 zstep. exact K.
Qed.



Lemma su29_bnd_zero : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  (forall (m' : word -> option byte) (y10 : word),
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 0) (Z_to_bv 64 AddrUS.d_sc_file) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU29_JOIN) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold SU29_RET_BND, SU29_JOIN in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. br_t B. try clear B.
  do 3 zstep.
  eapply K; eassumption.
Qed.



Lemma su29_bnd_fill : forall (Q : machine_state -> Prop) (SP n : Z) (w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < n < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 n)] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_FILL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8
                       (Z_to_bv 64 AddrUS.d_sc_file) (Z_to_bv 64 n) x13 x14 x15 x16 x17
                       (Z_to_bv 64 n) (Z_to_bv 64 AddrUS.d_sc_file) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_fill) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros NR MI CW K. unfold SU29_RET_BND, SU29_RET_FILL in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. br_f B. try clear B.
  do 7 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma su29_fill_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_JOIN) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_FILL) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_RET_FILL, SU29_JOIN in *.
  zstep. exact K.
Qed.



Lemma su29_hget0 : forall (Q : machine_state -> Prop) (SP r : Z) (u : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (r = 2 \/ r = 3) -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C8 u] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 80) [C8 (Z_to_bv 64 0)] -> munch [(SP + 80, SP + 88)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8
                       (Z_to_bv 64 (if r =? 2 then 1 else 2)) (Z_to_bv 64 (SP + 80)) x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR MI CW K. unfold SU29_HGET, SU29_RET_HGET in *.
  pose proof (munch_refl [(SP + 80, SP + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  destruct RR as [-> | ->].
  all: do 7 zstep.
  all: match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma su29_hget_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_RET_HGET, SU29_EXIT in *.
  zstep. br_f B. try clear B.
  do 3 zstep. exact K.
Qed.



Lemma su29_hget_ok : forall (Q : machine_state -> Prop) (SP p : Z) (w u : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p < 2^64 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 80) [C8 w] -> rw_cells psegsUS m (SP + 128) [C8 u] ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (SP + 128) [C8 w] -> munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                       w (Z_to_bv 64 p) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU29_JOIN) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PR MI C80 CW K. unfold SU29_RET_HGET, SU29_JOIN in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. br_t B. try clear B.
  do 4 zstep.
  match goal with |- context [MS _ _ _ _ None ?m0 _] => exact (K m0 CW MU WM MI) end.
Qed.

 
Lemma su29_join : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_SET) x2 x3 x4 x5 x6 x7 x8 x9 x19 x18 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_file_set) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_JOIN, SU29_RET_SET in *.
  do 3 zstep. exact K.
Qed.

 
Lemma su29_set_nz : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= r < 2^64 -> r <> 0 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_SET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR RNZ K. unfold SU29_RET_SET, SU29_EXIT in *.
  zstep. br_f B. try clear B.
  do 3 zstep. exact K.
Qed.

 
Lemma su29_set_z : forall (Q : machine_state -> Prop) (SP : Z) (w : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_DIG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15
                    x16 x17 w x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_SET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI CW K. unfold SU29_RET_SET, SU29_RET_DIG in *.
  zstep. br_t B. try clear B.
  do 2 zstep. exact K.
Qed.



Lemma su29_note : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU29_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU29_FMT) x9 x18 x10 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_DIG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_RET_DIG, SU29_RET_NOTE, SU29_FMT in *.
  do 7 zstep. exact K.
Qed.

 
Lemma su29_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_EXIT) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       F (Z_to_bv 64 SU29_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU29_RET_NOTE, SU29_EXIT in *.
  do 3 zstep. exact K.
Qed.
