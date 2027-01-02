(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU19_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1d0c)).
Definition SU19_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x1d18)).
Definition SU19_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0x1d24)).
Definition SU19_RET_U16 : Z := (addr! (AddrUS.f_dsl_step + 0x1d30)).
Definition SU19_RET_IP : Z := (addr! (AddrUS.f_dsl_step + 0x1d70)).
Definition SU19_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1d90)).
Definition SU19_WANT_INF : Z := AddrUS.f_want_inf.
Definition SU19_U8 : Z := AddrUS.f_dsl_u8.
Definition SU19_U16 : Z := AddrUS.f_dsl_u16.
Definition SU19_IPRIME : Z := AddrUS.f_inflatePrime.
Definition SU19_NOTE : Z := AddrUS.f_dsl_note.
Definition SU19_FMT : Z := AddrUS.a_dsl_step_49.    

Lemma su19_entry_arm : SU19_ENTRY = SU_ARM_ENTRY 19.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su19_w0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU19_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_WANT_INF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU19_ENTRY, SU19_RET_WI, SU19_WANT_INF in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su19_w1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU19_RET_U8) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_U8) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU19_RET_WI, SU19_RET_U8, SU19_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su19_w2 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU19_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x10 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_U16) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_RET_U8) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU19_RET_U8, SU19_RET_U16, SU19_U16 in *.
  zstep. zstep. zstep. exact K.
Qed.



Lemma su19_w3 : forall (Q : machine_state -> Prop) (pv u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= u < 256 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 pv) (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU19_RET_IP) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u mod 19 - 1))
                       (Z_to_bv 64 pv) (Z_to_bv 64 (u mod 19 - 1)) x10 x13 x14 x15 x16 x17
                       x10 (Z_to_bv 64 pv) (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU19_IPRIME) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 pv) (Z_to_bv 64 u) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_RET_U16) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR UR K0 K1. unfold SU19_RET_U16, SU19_RET_IP, SU19_IPRIME, SU_DEPI in *.
   
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
     
    do 10 zstep.
    rewrite ?(unsigned_lit u) by lia.
     
    match goal with |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
      let Fb := (eval pattern u in (Z.land e 255)) in
      lazymatch Fb with ?f _ =>
        pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 19)) ltac:(vm_compute; reflexivity) u UR) as E19;
        cbv beta in E19; apply Z.eqb_eq in E19; rewrite E19
      end
    end.
     
    zstep. zstep. zstep. zstep.
    exact (K1 PNZ).
Qed.



Lemma su19_w4 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU19_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 SU19_FMT) x9 x18 (Z_to_bv 64 rcz)
                    x15 x16 x17 x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_RET_IP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU19_RET_IP, SU19_RET_NOTE, SU19_NOTE, SU19_FMT in *.
  do 8 zstep. exact K.
Qed.

 
Lemma land64_nz19U : forall r, -2^31 <= r < 2^31 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0) as [LT|GE].
  - rewrite <- (Z.mod_unique r (2^64) (-1) (r + 2^64)) by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

 
Lemma su19_w5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU19_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold SU19_RET_NOTE, SU_DEPI in *.
   
  zstep. zstep.
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nz19U rcz ltac:(lia) NE) as NZ. change 18446744073709551615 with (Z.ones 64) in NZ.
    rewrite Z.land_ones in NZ by lia.
    pose proof (Z.mod_pos_bound rcz 18446744073709551616 ltac:(lia)).
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.
