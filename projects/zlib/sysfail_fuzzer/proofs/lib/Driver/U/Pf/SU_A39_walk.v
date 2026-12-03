(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S39_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1c3c)).
Definition S39_RET_HGET : Z := (addr! (AddrUS.f_dsl_step + 0x1c4c)).     
Definition S39_RET_BND : Z := (addr! (AddrUS.f_dsl_step + 0x1c5c)).      
Definition S39_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0x1c68)).     
Definition S39_RET_READ : Z := (addr! (AddrUS.f_dsl_step + 0x1c88)).     
Definition S39_RET_ERR : Z := (addr! (AddrUS.f_dsl_step + 0x1c9c)).      
Definition S39_RET_EOF : Z := (addr! (AddrUS.f_dsl_step + 0x1ca8)).      
Definition S39_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1cc8)).     
Definition S39_RET_REP : Z := (addr! (AddrUS.f_dsl_step + 0x1cec)).      
Definition S39_RET_KEEP : Z := (addr! (AddrUS.f_dsl_step + 0x1d08)).     
Definition S39_STUB : Z := (addr! (AddrUS.f_dsl_step + 0x2410)).         
Definition S39_SCIO : Z := AddrUS.d_sc_io.           
Definition S39_FMT : Z := AddrUS.a_dsl_step_47.      
Definition S39_DATA : Z := AddrUS.a_dsl_step_48.     

Lemma S39_ENTRY_arm : S39_ENTRY = SU_ARM_ENTRY 39.
Proof. vm_compute. reflexivity. Qed.

 
Lemma srliw31_sign39 : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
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

 
Lemma ss39_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 5) (Z_to_bv 64 0) x13 x14 x15 x16
                    x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_hget) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S39_ENTRY, S39_RET_HGET in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss39_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_BND) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 32768) x12 x13 x14 x15 x16 x17
                    x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_bounded) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_HGET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S39_RET_HGET, S39_RET_BND in *.
  do 4 zstep. exact K.
Qed.

 
Lemma ss39_s2 : forall (Q : machine_state -> Prop) (len : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 len) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_flag) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 len) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_BND) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S39_RET_BND, S39_RET_FLAG in *.
  do 3 zstep. exact K.
Qed.



Lemma ss39_s3 : forall (Q : machine_state -> Prop) (pv len kv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kv) x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 len) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_READ) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 S39_SCIO)
                       (Z_to_bv 64 len) x13 x14 x15 x16 x17
                       (Z_to_bv 64 kv) (Z_to_bv 64 len) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_gzread) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 kv) x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 len) (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KS KC. unfold S39_RET_FLAG, S39_RET_READ, S39_SCIO, SU_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    do 6 zstep. exact (KC PNZ).
Qed.

 
Lemma ss39_s4 : forall (Q : machine_state -> Prop) (r : word) (sp : Z) (w : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rw_cells psegsUS m (sp + 128) [C4 w] -> mem_inv psegsUS m ->
  (forall m' : word -> option byte,
     rw_cells psegsUS m' (sp + 128) [C4 (Z_to_bv 64 0)] -> munch [(sp + 128, sp + 132)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_ERR) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 r x20 (Z_to_bv 64 (sp + 128))
                       x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_gzerror) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_READ) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros CQ MI K. unfold S39_RET_READ, S39_RET_ERR in *.
  pose proof (munch_refl [(sp + 128, sp + 132)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?m2 _) => specialize (K m2 ltac:(first [exact CQ| eassumption]) MU WM MI) end.
   
  do 3 zstep. exact K.
Qed.

 
Lemma ss39_s5 : forall (Q : machine_state -> Prop) (q : word) (sp e : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= e < 2 ^ 31 -> mem_inv psegsUS m -> rw_cells psegsUS m (sp + 128) [C4 (Z_to_bv 64 e)] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_EOF) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 (Z_to_bv 64 e) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_gzeof) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 q x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_ERR) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros IE MI CQ K. unfold S39_RET_ERR, S39_RET_EOF in *.
   
  zstep. rewrite (sx32_small e IE).
   
  do 2 zstep. exact K.
Qed.



Lemma ss39_s6 : forall (Q : machine_state -> Prop) (v : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S39_FMT) x19 x9 x21 v x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_note) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 v x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_EOF) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold S39_RET_EOF, S39_RET_NOTE, S39_FMT in *.
   
  do 8 zstep. exact K.
Qed.

 
Lemma ss39_stub : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_STUB) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR K. unfold S39_STUB, SU_DEPI in *.
   
  zstep.
  match goal with |- context [bv_swrap 32 ?X] =>
    replace (bv_swrap 32 X) with (if r <? 0 then 1 else 0) by (symmetry; exact (srliw31_sign39 r RR))
  end.
   
  zstep. exact K.
Qed.



Lemma ss39_s7 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  (r <= 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (0 < r ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_REP) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 S39_DATA)
                       (Z_to_bv 64 0) (Z_to_bv 64 S39_SCIO) (Z_to_bv 64 r) x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_dsl_report) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR KS KC. unfold S39_RET_NOTE, S39_RET_REP, S39_DATA, S39_SCIO in *.
   
  zstep.
  destruct (Z_lt_ge_dec 0 r) as [P|P].
  - br_f B0. try clear B0.
     
    do 8 zstep. exact (KC P).
  - br_t B0. try clear B0.
    apply (ss39_stub _ r); [exact RR|]. exact (KS ltac:(lia)).
Qed.



Lemma ss39_s8 : forall (Q : machine_state -> Prop) (r kv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 -> 0 <= kv < 2^64 ->
  (kv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (kv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 S39_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 1)
                       (Z_to_bv 64 S39_SCIO) (Z_to_bv 64 r) x14 x15 x16 x17
                       (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrUS.f_keep) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 kv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_REP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR KR KS KC. unfold S39_RET_REP, S39_RET_KEEP, S39_SCIO in *.
   
  zstep.
  destruct (Z.eq_dec kv 0) as [KZ|KNZ].
  - subst kv. br_t B0. try clear B0.
    apply (ss39_stub _ r); [exact RR|]. exact (KS eq_refl).
  - br_f B0. try clear B0.
     
    do 6 zstep. exact (KC KNZ).
Qed.

 
Lemma ss39_s9 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  - 2 ^ 31 <= r < 2 ^ 31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r <? 0 then 1 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S39_RET_KEEP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR K. unfold S39_RET_KEEP in *.
  zstep. apply (ss39_stub _ r); [exact RR| exact K].
Qed.
