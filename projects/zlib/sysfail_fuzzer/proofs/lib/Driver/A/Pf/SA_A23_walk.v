(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA23_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x23c8)).
Definition SA23_RET_WI : Z := (addr! (AddrAS.f_dsl_step + 0x23d8)).      
Definition SA23_RET_ZA : Z := (addr! (AddrAS.f_dsl_step + 0x23f4)).      
Definition SA23_RET_IC : Z := (addr! (AddrAS.f_dsl_step + 0x2408)).      
Definition SA23_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x2420)).    
Definition SA23_RET_HPUT : Z := (addr! (AddrAS.f_dsl_step + 0x3d14)).    
Definition SA23_FMT : Z := AddrAS.d___str__67.       
Definition SA23_HN : Z := 112.                       

Lemma sa23_entry_arm : SA23_ENTRY = SA_ARM_ENTRY 23.
Proof. vm_compute. reflexivity. Qed.

Ltac rn23A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA23Walk.
  Context {rc : runConstT}.

   
  Lemma sa23_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (R1 : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= R1 -> R1 + 224 <= 2^64 -> R1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (R1 + 112) [C8 w0] ->
    rng RNG (R1 + 112) 8 ->
    (forall m', munch [(R1 + 112, R1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (R1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA23_RET_WI) x2 x3 x4 x5 x6 x7 x8 (wz R1) x20 (wz (R1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_want_inf) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz R1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros R0 RB R8 MI C RS K. unfold SA23_ENTRY, SA23_RET_WI in *.
    pose proof (munch_refl [(R1 + 112, R1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    do 4 zstep.
    rn23A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (R1 + 112) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa23_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
     
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
     
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA23_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 112) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_zalloc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_RET_WI) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold SA23_RET_WI, SA23_RET_ZA, SA_DEPI in *.
     
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.   zstep.
      first [exact (KS0 eq_refl) | idtac "S1NULLGOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep.
      first [exact (KC PNZ) | idtac "S1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa23_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv q : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= q < 2^64 ->
     
    (q = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
     
    (q <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA23_RET_IC) x2 x3 x4 x5 x6 x7 x8 x9 (wz q) (wz pv) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz q) (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_inflateCopy) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_RET_ZA) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros QR KS0 KC.
    unfold SA23_RET_ZA, SA23_RET_IC, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec q 0) as [QZ|QNZ].
    - subst q. brF_f B0. try clear B0.   zstep.
      first [exact (KS0 eq_refl) | idtac "S2NULLGOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep.
      first [exact (KC QNZ) | idtac "S2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa23_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (rw : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA23_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA23_FMT) rw x13 x14 x15 x16 x17
                              x18 x19 x20 rw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_RET_IC) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA23_RET_IC, SA23_RET_NOTE, SA23_FMT in *.
    do 6 zstep.
    first [exact K | idtac "S3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa23_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (R1 rcz q : Z) (hw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= R1 -> R1 + 224 <= 2^64 -> R1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (R1 + 112) [C8 hw] -> rng RNG (R1 + 112) 8 ->
     
    (rcz <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz R1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 1) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
     
    (rcz = 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA23_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (wz R1) x20 (wz 4) (wz q) hw x14 x15 x16 x17
                                 x18 x19 x20 (wz rcz) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_hput) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz R1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RC R0 RB R8 MI HN RS KF KH.
    unfold SA23_RET_NOTE, SA23_RET_HPUT, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      first [exact (KH eq_refl) | idtac "S4GOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep.
      first [exact (KF RNZ) | idtac "S4FAILGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa23_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA23_RET_HPUT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA23_RET_HPUT, SA_DEPI in *.
    zstep.
    first [exact K | idtac "S5GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA23Walk.
