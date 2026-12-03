(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Definition SA0_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x314)).         
Definition SA0_RET_VER : Z := (addr! (AddrAS.f_dsl_step + 0x318)).       
Definition SA0_RET_FLAGS : Z := (addr! (AddrAS.f_dsl_step + 0x320)).     
Definition SA0_RET_U32 : Z := (addr! (AddrAS.f_dsl_step + 0x32c)).       
Definition SA0_RET_CB : Z := (addr! (AddrAS.f_dsl_step + 0x338)).        
Definition SA0_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x350)).      
Definition SA0_RET_STRLEN : Z := (addr! (AddrAS.f_dsl_step + 0x360)).    
Definition SA0_RET_REPORT : Z := (addr! (AddrAS.f_dsl_step + 0x4b80)).   
Definition SA0_FMT : Z := AddrAS.d___str__37.     
Definition SA0_STRV : Z := AddrAS.d___str__38.    

Lemma sa0_entry_arm : SA0_ENTRY = SA_ARM_ENTRY 0.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Section SA0Walk.
  Context {rc : runConstT}.

   
  Lemma sa0_c0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_VER) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_zlibVersion) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_ENTRY, SA0_RET_VER in *.
     
    zstep. exact K.
  Qed.

   
  Lemma sa0_c1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_FLAGS) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_zlibCompileFlags) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_VER) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_RET_VER, SA0_RET_FLAGS in *.
     
    do 2 zstep. exact K.
  Qed.

   
  Lemma sa0_c2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_U32) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_FLAGS) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_RET_FLAGS, SA0_RET_U32 in *.
     
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa0_c3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (u : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= u < 2^32 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_CB) x2 x3 x4 x5 x6 x7 x8 x9 (wz (u mod 2^20)) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_compressBound) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_U32) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros U K. unfold SA0_RET_U32, SA0_RET_CB in *.
     
    do 3 zstep.
    first [exact K | idtac "C3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa0_c4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA0_FMT) x22 x10 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_CB) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_RET_CB, SA0_RET_NOTE, SA0_FMT in *.
     
    do 6 zstep.
    first [exact K | idtac "C4GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa0_c5 : forall (Q : machine_state -> Prop) (RNG : footprint) (A : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < A < 2^64 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_STRLEN) x2 x3 x4 x5 x6 x7 x8 x9 (wz A) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz A) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f___interceptor_trampoline_strlen) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz A) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AR K. unfold SA0_RET_NOTE, SA0_RET_STRLEN in *.
    assert (ANZ : A <> 0) by lia.
     
    zstep. brF_t B0. try clear B0.
     
    do 2 zstep.
    first [exact K | idtac "C5GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa0_c6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA0_RET_REPORT) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA0_STRV) (wz 0) x21 x10 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_STRLEN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_RET_STRLEN, SA0_RET_REPORT, SA0_STRV in *.
     
    do 9 zstep.
    first [exact K | idtac "C6GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa0_c7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA0_RET_REPORT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA0_RET_REPORT, SA_DEPI in *.
     
    do 2 zstep.
    first [exact K | idtac "C7GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA0Walk.
