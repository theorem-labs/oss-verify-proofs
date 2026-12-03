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
Definition SA28_ENTRY := (addr! (AddrAUS.f_dsl_step + 0x2960)).
Definition SA28_BYTE := (addr! (AddrAUS.f_dsl_step + 0x2968)).
Definition SA28_SLOT := (addr! (AddrAUS.f_dsl_step + 0x2998)).
Definition SA28_BODY := (addr! (AddrAUS.f_dsl_step + 0x299c)).
Definition SA28_RET_TAKE := (addr! (AddrAUS.f_dsl_step + 0x29ac)).
Definition SA28_RET_PLAN := (addr! (AddrAUS.f_dsl_step + 0x29c4)).
Definition SA28_RET_REP := (addr! (AddrAUS.f_dsl_step + 0x29e0)).
Definition SA28_REP_PLAN := AddrAUS.d___str__81.
Lemma sa28_entry_arm : SA28_ENTRY = SAU_ARM_ENTRY 28%N. Proof. reflexivity. Qed.
Definition clear_count m (sp : Z) := write_to_mem m (wa (sp+112)) (le8 (wz 0)).

Lemma sa28_entry : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR (wz SA28_BYTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_ENTRY) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA28_ENTRY. zrun_toA K. Qed.

Lemma sa28_mod : forall (Q : machine_state -> Prop) (RNG : footprint) (z : Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= z < 256 ->
  (forall y10 y11 y12 : word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (z mod 7)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_SLOT) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz z) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_BYTE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros ZR K. unfold SA28_BYTE, SA28_SLOT in *. do 12 zstep.
  match goal with |- context [wz (bv_swrap 32 (?u - ?v))] =>
    replace (bv_swrap 32 (u - v)) with (z mod 7) by (clear - ZR; byte_eq20 z ZR) end. eapply K. Qed.

Lemma sa28_slot : forall (Q : machine_state -> Prop) (RNG : footprint) (B : Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= B -> B+120 <= 2^47 -> mem_inv psegsAUS m -> wr_at psegsAUS m (B+112) 8 -> rng RNG (B+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz B) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_BODY) fc None (clear_count m B) (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz B) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_SLOT) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros L H MI WR RG K. unfold SA28_SLOT, SA28_BODY, clear_count in *. 
  pose proof (wr_at_store_ok psegsAUS m (B+112) 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. zstep. exact K. Qed.

Lemma sa28_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (B : Z) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= B < 2^47 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA28_RET_TAKE) x2 x3 x4 x5 x6 x7 x8 (wz B) x27 (wz 256) (wz (B+112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_take) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz B) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_BODY) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros L K. unfold SA28_BODY. zrun_toA K. Qed.

Lemma sa28_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (B k : Z) (w : word) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= k < 7 -> 0 <= B < 2^47 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (B+112) [C8 w] -> rng RNG (B+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA28_RET_PLAN) x2 x3 x4 x5 x6 x7 x8 (wz B) (wz k) x10 w x13 x14 x15 x16 x17 x18 x19 x20 x10 (wz k) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_tramp_sysm_plan) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz B) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz k) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_RET_TAKE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros KR BR MI CW RG K. unfold SA28_RET_TAKE, SA28_RET_PLAN in *. do 6 zstep. replace (Z.land k 255) with k by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity). exact K. Qed.

Lemma sa28_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (B : Z) (w : word) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= B < 2^47 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (B+112) [C8 w] -> rng RNG (B+112) 8 ->
  (evtF psegsAUS RNG Q (MS (mkR (wz SA28_RET_REP) x2 x3 x4 x5 x6 x7 x8 (wz B) x27 (wz SA28_REP_PLAN) x22 x21 w x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz B) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_RET_PLAN) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros BR MI CW RG K. unfold SA28_RET_PLAN, SA28_RET_REP, SA28_REP_PLAN in *. do 7 zstep. exact K. Qed.

Lemma sa28_s3 : forall (Q : machine_state -> Prop) (RNG : footprint)  (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  
  (evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA28_RET_REP) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA28_RET_REP, SAU_DEPI in *. do 2 zstep. exact K. Qed.
