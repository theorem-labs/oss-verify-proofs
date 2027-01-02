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

Definition SU13_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0x1528)).
Definition SU13_RET_WD : Z := (addr! (AddrUS.f_dsl_step + 0x1538)).
Definition SU13_RET_RESET : Z := (addr! (AddrUS.f_dsl_step + 0x1548)).
Definition SU13_JOIN : Z := (addr! (AddrUS.f_dsl_step + 0x156c)).       
Definition SU13_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x1594)).
Definition SU13_WANT_DEF : Z := AddrUS.f_want_def.
Definition SU13_RESET : Z := AddrUS.f_deflateReset.
Definition SU13_HSET : Z := AddrUS.f_dsl_hset.
Definition SU13_NOTE : Z := AddrUS.f_dsl_note.
Definition SU13_FMT : Z := AddrUS.a_dsl_step_37.    

 
Lemma su13_entry_arm : SU13_ENTRY = SU_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

Lemma land_m257U13 : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

Lemma land64_nzU13 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma snez_rcU13 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1) /\
  Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NE]; [split; reflexivity|].
  pose proof (land64_nzU13 rcz ltac:(lia) NE) as L. pose proof (Z.land_nonneg rcz 18446744073709551615) as L0.
  assert (E : Z.land rcz 18446744073709551615 = rcz mod 18446744073709551616)
    by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity).
  rewrite <- E. destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [split; reflexivity| lia].
Qed.

 
Lemma su13_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 w0] ->
  (forall m', munch [(SP + 128, SP + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (SP + 128) [C8 (Z_to_bv 64 0)] ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU13_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (SP + 128)) x12 x13 x14 x15
                       x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU13_WANT_DEF) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold SU13_ENTRY, SU13_WANT_DEF, SU13_RET_WD in *.
  pose proof (munch_refl [(SP + 128, SP + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegsUS mx (SP + 128) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegsUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

 
Lemma su13_s1 : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS))) ->
  (pv <> 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU13_RET_RESET) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16
                       x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU13_RESET) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_RET_WD) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros PVR KZ KC. unfold SU13_RET_WD, SU13_RET_RESET, SU13_RESET, SU_DEPI in *.
   
  zstep. destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.   zstep. zstep. zstep. apply KZ. reflexivity.
  - br_t B0. try clear B0.   zstep. zstep. apply KC. exact PNZ.
Qed.



Lemma su13_s2 : forall (Q : machine_state -> Prop) (SP VA pv rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 ->
  mem_inv psegsUS m -> rw_cells psegsUS m (SP + 128) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 pv) (Z_to_bv 64 rcz) x11 x12 x13 x14 x15
                       x16 x17 (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU13_JOIN) fc None m (seg_rom psegsUS))) ->
  (rcz = 0 ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU13_JOIN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 pv) (Z_to_bv 64 VA)
                       (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.land hnv (-257))) x15 x16 x17 (Z_to_bv 64 0)
                       x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU13_HSET) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 pv) (Z_to_bv 64 rcz) x11 x12 x13 x14 x15
                    x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_RET_RESET) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RC HR MI HN K1 K0. unfold SU13_RET_RESET, SU13_JOIN, SU13_HSET in *.
   
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257U13 hnv HR). apply K0. reflexivity.
  - br_t_by B0 ltac:(apply (land64_nzU13 rcz); [lia| exact RNZ|
                         first [exact B0| change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; exact B0]]).
    all: try clear B0.
    apply K1. exact RNZ.
Qed.



Lemma su13_s3 : forall (Q : machine_state -> Prop) (SP VA pv rcz : Z) (aw : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SP -> SP + 352 <= 2^64 -> 0 <= pv -> pv mod 8 = 0 -> -2^31 <= rcz < 2^31 ->
  rw_cells psegsUS m (pv + 96) [C8 aw] ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU13_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA)
                    (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) (Z_to_bv 64 VA) (Z_to_bv 64 SU13_FMT) (Z_to_bv 64 rcz) aw x14 x15 x16
                    x17 (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 VA) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                    (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_JOIN) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB PV0 PV8 RC C96 K. unfold SU13_JOIN, SU13_RET_NOTE, SU13_FMT, SU13_NOTE in *.
  pose proof (rw_cells_bound _ _ _ _ C96) as CB. cbn [cells_size csize] in CB.
   
  zstep. zstep.
  br_t_by B0 ltac:(first [rewrite (land7_mod8 pv PV0 PV8) in B0; lia
                         | rewrite Z.mod_small in B0 by lia; rewrite (land7_mod8 pv PV0 PV8) in B0; lia]).
  all: try clear B0.
   
  zstep. zstep.
  first [rewrite (proj1 (snez_rcU13 rcz RC)) | rewrite (proj2 (snez_rcU13 rcz RC))].
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma su13_s4 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU13_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof. intros until x31. intros K. unfold SU13_RET_NOTE, SU_DEPI in *. zstep. exact K. Qed.
