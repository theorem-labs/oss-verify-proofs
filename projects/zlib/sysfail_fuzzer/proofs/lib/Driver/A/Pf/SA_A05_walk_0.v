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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Definition SA5_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x194c)).
Definition SA5_RET_WD : Z := (addr! (AddrAS.f_dsl_step + 0x1958)).
Definition SA5_RET_U16A : Z := (addr! (AddrAS.f_dsl_step + 0x1964)).
Definition SA5_RET_U16B : Z := (addr! (AddrAS.f_dsl_step + 0x1970)).
Definition SA5_RET_U16C : Z := (addr! (AddrAS.f_dsl_step + 0x197c)).
Definition SA5_NOTE_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x35bc)).
Definition SA5_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x35e4)).
Definition SA5_FMT : Z := AddrAS.d___str__46.
Lemma sa5_entry_arm : SA5_ENTRY = SA_ARM_ENTRY 5.
Proof. reflexivity. Qed.

Section CallCuts.
  Context {rc : runConstT}.
  Lemma sa5_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz SA5_RET_WD) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 0)
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intro K. unfold SA5_ENTRY, SA5_RET_WD in *.
    do 3 zstep. exact K.
  Qed.
  Lemma sa5_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz SA5_RET_U16A) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_RET_WD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intro K. unfold SA5_RET_WD, SA5_RET_U16A in *.
    do 3 zstep. exact K.
  Qed.
  Lemma sa5_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz SA5_RET_U16B) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x10 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_RET_U16A) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intro K. unfold SA5_RET_U16A, SA5_RET_U16B in *.
    do 3 zstep. exact K.
  Qed.
  Lemma sa5_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz SA5_RET_U16C) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x10 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_RET_U16B) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intro K. unfold SA5_RET_U16B, SA5_RET_U16C in *.
    do 3 zstep. exact K.
  Qed.
  Lemma sa5_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz SA5_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA5_FMT)
                 x21 x23 x24 x25 x10 x17 x18 x19 x20 x21 x10
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_NOTE_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intro K. unfold SA5_NOTE_ENTRY, SA5_RET_NOTE, SA5_FMT in *.
    do 10 zstep. exact K.
  Qed.
  Lemma sa5_snez : forall r : Z, -2^31 <= r < 2^31 ->
    Z.b2z (0 <? r mod (2^64)) = if r =? 0 then 0 else 1.
  Proof.
    intros r R. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
    assert (P : 0 < r mod (2^64)).
    { pose proof (Z.mod_pos_bound r (2^64) ltac:(lia)).
      destruct (Z.eq_dec (r mod (2^64)) 0) as [E|E]; [|lia].
      apply Z.mod_divide in E; [|lia]. destruct E as [k ->]. lia. }
    rewrite (proj2 (Z.ltb_lt 0 _) P). reflexivity.
  Qed.
  Lemma sa5_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if r =? 0 then 0 else 1)) (wz r)
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
                 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz r)
                 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA5_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros R K. unfold SA5_RET_NOTE, SA_DEPI in *.
    do 3 zstep. rewrite <- (sa5_snez r R) in K. exact K.
  Qed.
End CallCuts.
