(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac AddrEval Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition SA29_ENTRY := (addr! (AddrAUS.f_dsl_step+0x29e4)).
Definition SA29_BYTE := (addr! (AddrAUS.f_dsl_step+0x29ec)).
Definition SA29_CHOICE := (addr! (AddrAUS.f_dsl_step+0x29f4)).
Definition SA29_PICK := (addr! (AddrAUS.f_dsl_step+0x29f8)).
Definition SA29_TAKE := (addr! (AddrAUS.f_dsl_step+0x2a00)).
Definition SA29_RET_TAKE := (addr! (AddrAUS.f_dsl_step+0x2a10)).
Definition SA29_FILL := (addr! (AddrAUS.f_dsl_step+0x3094)).
Definition SA29_RET_BND := (addr! (AddrAUS.f_dsl_step+0x30a0)).
Definition SA29_FILLED := (addr! (AddrAUS.f_dsl_step+0x30c0)).
Definition SA29_HGET := (addr! (AddrAUS.f_dsl_step+0x30c4)).
Definition SA29_RET_HGET := (addr! (AddrAUS.f_dsl_step+0x30e0)).
Definition SA29_JOIN := (addr! (AddrAUS.f_dsl_step+0x3908)).
Definition SA29_RET_SET := (addr! (AddrAUS.f_dsl_step+0x3914)).
Definition SA29_RET_DIG := (addr! (AddrAUS.f_dsl_step+0x3924)).
Definition SA29_RET_NOTE := (addr! (AddrAUS.f_dsl_step+0x3940)).
Definition SA29_COUNTED := (addr! (AddrAUS.f_dsl_step+0x30a4)).
Definition SA29_FORK := (addr! (AddrAUS.f_dsl_step+0x30a8)).
Definition SA29_SLOTTED := (addr! (AddrAUS.f_dsl_step+0x30c8)).
Definition SA29_HANDLE := (addr! (AddrAUS.f_dsl_step+0x30e8)).
Definition SA29_HCOPY := (addr! (AddrAUS.f_dsl_step+0x30f0)).
Definition SA29_HCOPIED := (addr! (AddrAUS.f_dsl_step+0x30f4)).
Definition SA29_FMT := AddrAUS.d___str__82.
Lemma sa29_entry_arm : SA29_ENTRY = SAU_ARM_ENTRY 29%N. Proof. reflexivity. Qed.

Lemma entry : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_BYTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_ENTRY) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_ENTRY. zrun_toA K. Qed.

Lemma mask : forall (Q : machine_state -> Prop) (RNG : footprint) (z:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=z<256 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (z mod 4)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_CHOICE) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz z) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_BYTE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros ZR K. unfold SA29_BYTE,SA29_CHOICE in *. do 2 zstep. change 3 with (Z.ones 2);rewrite Z.land_ones by lia;exact K. Qed.

Lemma clear_count : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 -> S mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (S+112) 8 -> rng RNG (S+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_PICK) fc None (write_to_mem m (wa (S+112)) (le8 (wz 0))) (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_CHOICE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR SA MI WR RO K. unfold SA29_CHOICE,SA29_PICK in *. pose proof (wr_at_store_ok psegsAUS m (S+112) 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. zstep. exact K. Qed.

Lemma pick_0 : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_TAKE) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_PICK) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_PICK,SA29_TAKE in *. zstep. brF_f B;clear B. zstep. brF_f B;clear B. exact K. Qed.

Lemma pick_1 : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_FILL) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_PICK) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_PICK,SA29_FILL in *. zstep. brF_t B;clear B. exact K. Qed.

Lemma pick_2 : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HGET) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_PICK) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_PICK,SA29_HGET in *. zstep. brF_f B;clear B. zstep. brF_t B;clear B. exact K. Qed.

Lemma pick_3 : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 3) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HGET) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 1) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 3) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_PICK) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_PICK,SA29_HGET in *. zstep. brF_f B;clear B. zstep. brF_t B;clear B. exact K. Qed.

Lemma take : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_TAKE) x2 x3 x4 x5 x6 x7 x8 (wz S) x27 (wz 65536) (wz (S+112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_take) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_TAKE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR K. unfold SA29_TAKE. zrun_toA K. Qed.

Lemma taken : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_JOIN) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_TAKE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_RET_TAKE. zrun_toA K. Qed.

Lemma sa29_join : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (v:word) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsAUS m -> rw_cells psegsAUS m (S+112) [C8 v] -> rng RNG (S+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_SET) x2 x3 x4 x5 x6 x7 x8 (wz S) x22 v x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_tramp_sysm_file_set) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_JOIN) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros MI CW RO K. unfold SA29_JOIN,SA29_RET_SET in *. do 3 zstep. exact K. Qed.

Lemma sa29_set_z : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (v:word) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsAUS m -> rw_cells psegsAUS m (S+112) [C8 v] -> rng RNG (S+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_DIG) x2 x3 x4 x5 x6 x7 x8 (wz S) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 v x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_tramp_sysm_file_digest) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_SET) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros MI CW RO K. unfold SA29_RET_SET,SA29_RET_DIG in *. zstep. brF_t B;clear B. do 2 zstep. exact K. Qed.

Lemma sa29_note : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz SA29_FMT) x21 x22 x10 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_DIG) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_RET_DIG. zrun_toA K. Qed.

Lemma sa29_done : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_NOTE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_RET_NOTE. zrun_toA K. Qed.

Lemma bound : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_BND) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 65536) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_FILL) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_FILL. zrun_toA K. Qed.

Lemma save_count : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 -> S mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (S+112) 8 -> rng RNG (S+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_COUNTED) fc None (write_to_mem m (wa (S+112)) (le8 x10)) (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_BND) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR SA MI WR RO K. unfold SA29_RET_BND,SA29_COUNTED in *. pose proof (wr_at_store_ok psegsAUS m (S+112) 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. zstep. exact K. Qed.

Lemma fill_zero : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (forall y:word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz AddrAUS.d_sc_file) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_JOIN) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_COUNTED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_COUNTED,SA29_JOIN in *. zstep. brF_t B;clear B. do 2 zstep. apply K. Qed.

Lemma fill_bytes : forall (Q : machine_state -> Prop) (RNG : footprint) (n:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<n<65536 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_FILLED) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz AddrAUS.d_sc_file) (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz AddrAUS.d_sc_file) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_fill) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_COUNTED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros NR K. unfold SA29_COUNTED,SA29_FILLED in *. zstep. brF_f B. clear B. do 6 zstep. exact K. Qed.

Lemma filled : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_JOIN) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_FILLED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_FILLED. zrun_toA K. Qed.

Lemma clear_source : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 -> S mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (S+104) 8 -> rng RNG (S+104) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_SLOTTED) fc None (write_to_mem m (wa (S+104)) (le8 (wz 0))) (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HGET) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR SA MI WR RO K. unfold SA29_HGET,SA29_SLOTTED in *. pose proof (wr_at_store_ok psegsAUS m (S+104) 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. zstep. exact K. Qed.

Lemma get_2 : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_HGET) x2 x3 x4 x5 x6 x7 x8 (wz S) x27 (wz 1) (wz (S+104)) x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_SLOTTED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR K. unfold SA29_SLOTTED,SA29_RET_HGET in *. zrun_toA K. Qed.

Lemma get_3 : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA29_RET_HGET) x2 x3 x4 x5 x6 x7 x8 (wz S) x27 (wz 2) (wz (S+104)) x13 x14 x15 x16 x17 x18 x19 x20 (wz 3) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 3) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_SLOTTED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR K. unfold SA29_SLOTTED,SA29_RET_HGET in *. zrun_toA K. Qed.

Lemma miss : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_HGET) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_RET_HGET,SAU_DEPI in *. zstep. brF_f B;clear B. do 3 zstep. exact K. Qed.

Lemma hit : forall (Q : machine_state -> Prop) (RNG : footprint) (S P:Z) (u:word) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<P<2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S+104) [C8 u] -> rng RNG (S+104) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) u x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz P) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HCOPY) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) (wz P) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_RET_HGET) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros PP MI C RG K. unfold SA29_RET_HGET,SA29_HCOPY in *. zstep. brF_t B. clear B. do 2 zstep. exact K. Qed.

Lemma copy_count : forall (Q : machine_state -> Prop) (RNG : footprint) (S:Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0<=S<2^47 -> S mod 8=0 -> mem_inv psegsAUS m -> wr_at psegsAUS m (S+112) 8 -> rng RNG (S+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HCOPIED) fc None (write_to_mem m (wa (S+112)) (le8 x10)) (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HCOPY) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros SR SA MI WR RO K. unfold SA29_HCOPY,SA29_HCOPIED in *. pose proof (wr_at_store_ok psegsAUS m (S+112) 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. zstep. exact K. Qed.

Lemma copied : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_JOIN) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA29_HCOPIED) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA29_HCOPIED. zrun_toA K. Qed.
