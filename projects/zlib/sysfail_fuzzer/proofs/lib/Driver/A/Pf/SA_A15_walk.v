(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA15_ENTRY    : Z := (addr! (AddrAS.f_dsl_step + 0x13e0)).    
Definition SA15_RET_WI   : Z := (addr! (AddrAS.f_dsl_step + 0x13f0)).    
Definition SA15_W1       : Z := (addr! (AddrAS.f_dsl_step + 0x1498)).    
Definition SA15_NULL     : Z := (addr! (AddrAS.f_dsl_step + 0x2dc)).     
Definition SA15_ENDW     : Z := (addr! (AddrAS.f_dsl_step + 0x33b4)).    
Definition SA15_W0       : Z := (addr! (AddrAS.f_dsl_step + 0x33c4)).    
Definition SA15_RET_R0   : Z := (addr! (AddrAS.f_dsl_step + 0x33cc)).    
Definition SA15_NOTE     : Z := (addr! (AddrAS.f_dsl_step + 0x33d4)).    
Definition SA15_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x33f0)).    
Definition SA15_MODE     : Z := (addr! (AddrAS.f_dsl_step + 0x4d90)).    
Definition SA15_R2CALL   : Z := (addr! (AddrAS.f_dsl_step + 0x4e28)).    
Definition SA15_RET_R2   : Z := (addr! (AddrAS.f_dsl_step + 0x4e34)).    
Definition SA15_HSET     : Z := (addr! (AddrAS.f_dsl_step + 0x510c)).    
Definition SA15_FMT      : Z := AddrAS.d___str__57.                       

Lemma sa15_entry_arm : SA15_ENTRY = SA_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma le8_Z_to_bvSA : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- Step.store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Mem.Z_to_le_bytes_mod 8 v 64). lia.
Qed.
Lemma rw_cells_C8_loSA : forall m A v, rw_cells psegsAS m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegsAS m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bvSA in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
 
Definition wbSA (n : Z) : Z := Z.land n 255 - 64.
Lemma wb_lbu64SA : forall hnv, Z_to_bv 64 (bv_unsigned (Z_to_bv 8 hnv) + -64) = Z_to_bv 64 (wbSA hnv).
Proof.
  intros hnv. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold wbSA. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma wb_lbu64SAm : forall hnv, Z_to_bv 64 (bv_unsigned (Z_to_bv 8 hnv) mod 18446744073709551616 + -64) = Z_to_bv 64 (wbSA hnv).
Proof.
  intros hnv. rewrite <- wb_lbu64SA. f_equal. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 hnv)) as R.
  unfold bv_modulus in R. cbn in R. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma mod64_nzSA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2^64). destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma land64_nzSA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  exact (mod64_nzSA r Hr NZ).
Qed.
Lemma snez_rcSAm : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (mod64_nzSA r R NE). pose proof (Z.mod_pos_bound r 18446744073709551616 ltac:(lia)).
  destruct (Z.ltb_spec 0 (r mod 18446744073709551616)); [reflexivity| lia].
Qed.
Lemma snez_rcSAl : forall r, -2^63 <= r < 2^63 -> Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. destruct (Z.eqb_spec r 0) as [->|NE]; [reflexivity|].
  pose proof (land64_nzSA r R NE). pose proof (Z.land_nonneg r 18446744073709551615).
  destruct (Z.ltb_spec 0 (Z.land r 18446744073709551615)); [reflexivity| lia].
Qed.

Lemma land1_mod2SA : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Ltac wzeq15 :=
  first [ reflexivity
        | apply bv_eq; rewrite ?Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with 18446744073709551616;
          cbn [iwb5S]; rewrite ?Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with 18446744073709551616;
          Z.div_mod_to_equations; lia
        | idtac "WZEQ"; match goal with |- ?G => idtac G end; fail 1 ].

Ltac rn15A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA15Walk.
  Context {rc : runConstT}.

   
  Lemma sa15_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA S1 : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 128 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA15_RET_WI) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_inf) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S2 S8 MI C RS K. unfold SA15_ENTRY, SA15_RET_WI in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn15A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (S1 + 112) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa15_endw : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 pv hnv : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 128 <= 2^64 -> S1 mod 8 = 0 -> 0 <= pv < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (forall z10 : word, pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) z10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 (wz (wbSA hnv)) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA15_W0) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_ENDW) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S2 S8 PVR MI HN RS KN K0. unfold SA15_ENDW, SA15_W0, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B1. try clear B1.
       
      zstep. zstep. zstep.
      first [exact (KN eq_refl) | idtac "ENDWNULL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B1. try clear B1.
       
      pose proof (rw_cells_C8_loSA _ _ _ HN) as HN1.
      zstep. clear HN1. zstep.
      first [ rewrite wb_lbu64SA | rewrite wb_lbu64SAm
            | (match goal with |- ?G => idtac "SA15ENDW_WB_FORM" G end; fail 1) ].
      first [eapply K0; exact PNZ | idtac "ENDWW0"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa15_w0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA15_RET_R0) x2 x3 x4 x5 x6 x7 x8 x9 x21 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_inflateReset) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_W0) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold SA15_W0, SA15_RET_R0 in *. do 2 zstep. exact K. Qed.

   
  Lemma sa15_r0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz 0) x23 x24 x10 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_NOTE) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_RET_R0) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold SA15_RET_R0, SA15_NOTE in *. do 2 zstep. exact K. Qed.

   
  Lemma sa15_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA15_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA15_FMT) x22 x23 x25 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA15_NOTE, SA15_RET_NOTE, SA15_FMT in *.
     
    do 7 zstep.
    first [exact K | idtac "NOTEGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa15_post : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 x24 (wz rcz) x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz rcz) x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC K. unfold SA15_RET_NOTE, SA_DEPI in *.
     
    zstep. zstep.
    first [ rewrite (snez_rcSAm rcz) by lia | rewrite (snez_rcSAl rcz) by lia
          | (match goal with |- ?G => idtac "SA15_POST_FORM" G end; fail 1) ].
     
    zstep.
    first [exact K | idtac "POSTGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa15_r2call : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA15_RET_R2) x2 x3 x4 x5 x6 x7 x8 x9 x21 x24 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_inflateReset2) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_R2CALL) fc None m (seg_rom psegsAS)).
  Proof. intros until x31. intros K. unfold SA15_R2CALL, SA15_RET_R2 in *. do 3 zstep. exact K. Qed.

   
  Lemma sa15_r2back : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    (rcz <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz rcz) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz 1) x23 x24 (wz rcz) x26 x27 x28 x29 x30 x31)
                            FR (wz SA15_NOTE) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA15_HSET) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz rcz) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_RET_R2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC KF KO. unfold SA15_RET_R2, SA15_HSET, SA15_NOTE in *.
     
    zstep.
    destruct (Z.eq_dec rcz 0) as [R0|R0].
    - subst rcz. brF_t B0. try clear B0.
      first [exact (KO eq_refl) | idtac "R2BACK0"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f_by B0 ltac:(first [ apply (mod64_nzSA rcz); [lia| exact R0| exact B0]
                              | apply (land64_nzSA rcz); [lia| exact R0| exact B0] ]). all: try clear B0.
       
      zstep. zstep. zstep.
      first [exact (KF R0) | idtac "R2BACK1"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
  

  Lemma sa15_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA S1 pv hnv : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 128 <= 2^64 -> S1 mod 8 = 0 -> 0 <= pv < 2^64 ->
    rw_cells psegsAS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (S1 + 120 <= vA + 16 \/ vA + 24 <= S1 + 112) ->
     
    (forall (z10 z11 z12 z13 : word), mv_frame_end v <= mv_pc v ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) z10 z11 z12 z13 x14 x15 x16 x17
                                 x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_ENDW) fc None m (seg_rom psegsAS))) ->
     
    (forall (m' : mem) (z10 z11 z12 z13 z14 z15 z16 : word), mv_pc v < mv_frame_end v -> pv = 0 ->
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) z10 z11 z12 z13 z14 z15 z16 x17
                                 x18 x19 (wz vA) (wz 2) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
     
    (forall (m' : mem) (z10 z11 z12 z13 z14 z15 z16 : word), mv_pc v < mv_frame_end v -> pv <> 0 -> u8_val v P mod 2 = 0 ->
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) z10 z11 z12 z13 z14 z15 z16 x17
                                 x18 x19 (wz vA) (wz pv) (wz 0) (wz (wbSA hnv)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_W0) fc None m' (seg_rom psegsAS))) ->
     
    (forall (m' : mem) (z10 z15 z16 : word), mv_pc v < mv_frame_end v -> pv <> 0 -> u8_val v P mod 2 = 1 ->
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) z10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                                 (wz (mv_frame_end v)) (wz (Z.shiftr vA 3 + SHB)) z15 z16 x17
                                 x18 x19 (wz vA) (wz pv) (wz 1) (wz (wbSA hnv)) x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_W1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA15_RET_WI) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S2 S8 PVR HN RH V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS SEPH KE KN K0 K1.
    unfold SA15_RET_WI, SA15_ENDW, SA15_W0, SA15_W1, SA_DEPI in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
     
    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU in K0, K1. rewrite EPC1 in KN, K0, K1.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K0, K1. unfold id in ESV. subst SV.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        first [ lazymatch goal with H : rw_cells psegsAS mc (S1 + 112) [C8 (wz hnv)] |- _ => rename H into HNc end
              | assert (HNc : rw_cells psegsAS mc (S1 + 112) [C8 (wz hnv)])
                  by (eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; split; [lia| exact I]]) ] end.
      pose proof (rw_cells_C8_loSA _ _ _ HNc) as HN1.
       
      destruct (Z.eqb_spec ks 0) as [KS0|KSN].
      + subst ks. zstep. brlit.
         
        zstep.
        destruct (Z.eq_dec pv 0) as [PZ|PNZ].
        * subst pv. brF_f B1. try clear B1.
           
          zstep. zstep. zstep.
          first [ eapply KN;
                  [ lia | reflexivity | vat_close; exact V | exact PB | exact MI
                  | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                  | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                  | exact MU | exact WM ]
                | idtac "S1NULL"; match goal with |- ?G => idtac G end; fail 1 ].
        * brF_t B1. try clear B1.
           
          zstep. zstep. zstep. zstep.
          first [ rewrite wb_lbu64SA | rewrite wb_lbu64SAm
                | (match goal with |- ?G => idtac "S1_WB_FORM" G end; fail 1) ].
          rewrite ?(land1_mod2SA (bv_unsigned b)) by lia.
          pose proof (Z.mod_pos_bound (bv_unsigned b) 2 ltac:(lia)) as WR.
           
          zstep.
          destruct (Z.eq_dec (bv_unsigned b mod 2) 0) as [W0|W0].
          -- brF_f B2. try clear B2. rewrite W0.
              
             zstep.
             first [ eapply K0;
                     [ lia | exact PNZ | exact W0 | vat_close; exact V | exact PB | exact MI
                     | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                     | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                     | exact MU | exact WM ]
                   | idtac "S1W0"; match goal with |- ?G => idtac G end; fail 1 ].
          -- brF_t B2. try clear B2.
             assert (W1 : bv_unsigned b mod 2 = 1) by lia. rewrite W1.
             first [ eapply K1;
                     [ lia | exact PNZ | exact W1 | vat_close; exact V | exact PB | exact MI
                     | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                     | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                     | exact MU | exact WM ]
                   | idtac "S1W1"; match goal with |- ?G => idtac G end; fail 1 ].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
         
        zstep.
        destruct (Z.eq_dec pv 0) as [PZ|PNZ].
        * subst pv. brF_f B1. try clear B1.
          zstep. zstep. zstep.
          first [ eapply KN;
                  [ lia | reflexivity | vat_close; exact V | exact PB | exact MI
                  | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                  | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                  | exact MU | exact WM ]
                | idtac "S1NULLs"; match goal with |- ?G => idtac G end; fail 1 ].
        * brF_t B1. try clear B1.
          zstep. zstep. zstep. zstep.
          first [ rewrite wb_lbu64SA | rewrite wb_lbu64SAm
                | (match goal with |- ?G => idtac "S1_WB_FORMs" G end; fail 1) ].
          rewrite ?(land1_mod2SA (bv_unsigned b)) by lia.
          pose proof (Z.mod_pos_bound (bv_unsigned b) 2 ltac:(lia)) as WR.
          zstep.
          destruct (Z.eq_dec (bv_unsigned b mod 2) 0) as [W0|W0].
          -- brF_f B2. try clear B2. rewrite W0.
             zstep.
             first [ eapply K0;
                     [ lia | exact PNZ | exact W0 | vat_close; exact V | exact PB | exact MI
                     | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                     | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                     | exact MU | exact WM ]
                   | idtac "S1W0s"; match goal with |- ?G => idtac G end; fail 1 ].
          -- brF_t B2. try clear B2.
             assert (W1 : bv_unsigned b mod 2 = 1) by lia. rewrite W1.
             first [ eapply K1;
                     [ lia | exact PNZ | exact W1 | vat_close; exact V | exact PB | exact MI
                     | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                     | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                     | exact MU | exact WM ]
                   | idtac "S1W1s"; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_f K2. clear K2.
       
      zstep.
      first [ eapply KE; lia | idtac "S1END"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa15_w1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (z10 z15 z16 : word), z15 = wz (u8_val v P mod 8) ->
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                                 (wz (mv_frame_end v)) (wz (Z.shiftr vA 3 + SHB)) z15 z16 x17
                                 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_MODE) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                              (wz (mv_frame_end v)) (wz (Z.shiftr vA 3 + SHB)) x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA15_W1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA15_W1, SA15_MODE in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [KS0|KSN].
      + subst ks. zstep. brlit.
         
        zstep. zstep. zstep.
        first [ eapply K;
                [ first [rewrite (land7_mod8A (bv_unsigned b)) by lia; reflexivity | wzeq15]
                | vat_close; exact V | exact PB | exact MI
                | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                | exact MU | exact WM ]
              | idtac "W1HIT"; match goal with |- ?G => idtac G end; fail 1 ].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        zstep. zstep. zstep.
        first [ eapply K;
                [ first [rewrite (land7_mod8A (bv_unsigned b)) by lia; reflexivity | wzeq15]
                | vat_close; exact V | exact PB | exact MI
                | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                | exact MU | exact WM ]
              | idtac "W1HITs"; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_f K2. clear K2.
       
      zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 8) with 0 in K. unfold id in ESV. subst SV.
      first [ eapply K;
              [ reflexivity
              | vat_close; exact V | exact PB | exact MI
              | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
              | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
              | exact MU | exact WM ]
            | idtac "W1END"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

  

  Lemma sa15_mode : forall (Q : machine_state -> Prop) (RNG : footprint) (vA bs : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= bs < 8 ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (z10 z11 z12 z13 z14 z16 z24 : word), z24 = wz (iwb5S bs (u8_val v P mod 5)) ->
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 z11 z12 z13 z14 (wz bs) z16 x17
                                 x18 x19 (wz vA) x21 x22 x23 z24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_R2CALL) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                              (wz (mv_frame_end v)) (wz (Z.shiftr vA 3 + SHB)) (wz bs) x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA15_MODE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros BS V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA15_MODE, SA15_R2CALL in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      assert (C5 : bv_unsigned b mod 5 = 0 \/ bv_unsigned b mod 5 = 1 \/ bv_unsigned b mod 5 = 2
                   \/ bv_unsigned b mod 5 = 3 \/ bv_unsigned b mod 5 = 4) by lia.
       
      destruct (Z.eqb_spec ks 0) as [KS0|KSN];
        [ subst ks; zstep; brlit
        | assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_f K3; clear K3; zstep; zstep; zstep;
          rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
          brlit; zstep ].
       
      all: do 10 zstep; modk_any b BR 5; destruct C5 as [E|[E|[E|[E|E]]]]; rewrite E in K |- *.
      all: lazymatch goal with
           | E : bv_unsigned ?bb mod 5 = 0 |- _ =>
                
               zstep; brlit; zstep; brlit; zstep
           | E : bv_unsigned ?bb mod 5 = 1 |- _ =>
                
               zstep; brlit; zstep; brlit; zstep; zstep; brlit; zstep; zstep; zstep
           | E : bv_unsigned ?bb mod 5 = 2 |- _ =>
                
               zstep; brlit; zstep; zstep; brlit; zstep; zstep
           | E : bv_unsigned ?bb mod 5 = 3 |- _ =>
                
               zstep; brlit; zstep; zstep; brlit; zstep; zstep; brlit; zstep; zstep
           | E : bv_unsigned ?bb mod 5 = 4 |- _ =>
                
               zstep; brlit; zstep; zstep; brlit; zstep; zstep; brlit
           end.
      all: first [ eapply K; [ wzeq15 | vat_close; exact V | exact PB | exact MI
                             | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                             | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                             | exact MU | exact WM ]
                 | idtac "MODEHIT"; match goal with |- ?G => idtac G end; fail 1 ].
    - brF_t K2. clear K2.
       
      zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 5) with 0 in K. unfold id in ESV. subst SV.
      first [ eapply K; [ wzeq15 | vat_close; exact V | exact PB | exact MI
                        | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; exact SZV'
                        | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
                        | exact MU | exact WM ]
            | idtac "MODEEND"; match goal with |- ?G => idtac G end; fail 1 ].
  Qed.

End SA15Walk.
