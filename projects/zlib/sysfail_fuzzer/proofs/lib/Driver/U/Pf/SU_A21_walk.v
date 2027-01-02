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

Definition U21_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x14e8)).
Definition U21_RET_WI : Z := (addr! (AddrUS.f_dsl_step + 0x14f4)).
Definition U21_RET_MARK : Z := (addr! (AddrUS.f_dsl_step + 0x1500)).
Definition U21_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1518)).
Definition U21_WANT_INF : Z := AddrUS.f_want_inf.
Definition U21_MARK : Z := AddrUS.f_inflateMark.
Definition U21_NOTE : Z := AddrUS.f_dsl_note.
Definition U21_FMT_INF_QUERY : Z := AddrUS.a_dsl_step_36.    

 
Lemma U21_ENTRY_arm : U21_ENTRY = SU_ARM_ENTRY 21.
Proof. vm_compute. reflexivity. Qed.

 
Lemma su21_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U21_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_WANT_INF) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold U21_ENTRY, U21_RET_WI, U21_WANT_INF in *.
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma su21_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 U21_RET_MARK) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U21_MARK) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_WI) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KS KC. unfold U21_RET_WI, U21_RET_MARK, U21_MARK, SU_DEPI in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
    zstep. exact (KC PNZ).
Qed.

 
Lemma su21_s2 : forall (Q : machine_state -> Prop) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 U21_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 r x8 (Z_to_bv 64 U21_FMT_INF_QUERY) r
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_MARK) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold U21_RET_MARK, U21_RET_NOTE, U21_NOTE, U21_FMT_INF_QUERY in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
Lemma seqz_mark21U : forall mark, -2^63 <= mark < 2^63 ->
  Z.b2z (Z.lxor (mark mod 18446744073709551616) 18446744073709486080 <? 1) = (if mark =? - 65536 then 1 else 0).
Proof.
  intros mark R. destruct (Z.eqb_spec mark (- 65536)) as [E|NE].
  - subst mark. vm_compute. reflexivity.
  - assert (U : 0 <= mark mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    assert (NU : mark mod 2^64 <> 18446744073709486080).
    { intros H. apply NE. destruct (Z.lt_ge_cases mark 0).
      - rewrite <- (Z.mod_add mark 1 (2^64)) in H by lia. rewrite Z.mod_small in H by lia. lia.
      - rewrite Z.mod_small in H by lia. lia. }
    change 18446744073709551616 with (2^64).
    assert (NN : 0 <= Z.lxor (mark mod 2^64) 18446744073709486080) by (apply Z.lxor_nonneg; lia).
    assert (NZ : Z.lxor (mark mod 2^64) 18446744073709486080 <> 0) by (intros H; apply NU; apply Z.lxor_eq_0_iff; exact H).
    destruct (Z.ltb_spec (Z.lxor (mark mod 2^64) 18446744073709486080) 1); [lia| reflexivity].
Qed.

Lemma su21_s3 : forall (Q : machine_state -> Prop) (mark : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^63 <= mark < 2^63 ->
  (forall y10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if mark =? - 65536 then 1 else 0)) y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 mark) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U21_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MR K. unfold SU_DEPI, U21_RET_NOTE in *.
  zstep. zstep. zstep.
  first [ rewrite (seqz_mark21U mark MR)
        | match goal with |- context [Z.b2z (?t <? 1)] =>
            replace (Z.b2z (t <? 1)) with (if mark =? - 65536 then 1 else 0)
              by (rewrite <- (seqz_mark21U mark MR); f_equal; f_equal;
                  first [ reflexivity
                        | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
          end ].
  zstep. eapply K.
Qed.
