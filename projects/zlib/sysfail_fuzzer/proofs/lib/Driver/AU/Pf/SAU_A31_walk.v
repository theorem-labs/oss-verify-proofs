(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition SA31_RET_UNLINK := (addr! (AddrAUS.f_dsl_step + 0x16dc)).
Definition SA31_RET_NFDS := (addr! (AddrAUS.f_dsl_step + 0x16e8)).
Definition SA31_RET_NOTE := (addr! (AddrAUS.f_dsl_step + 0x1700)).
Definition skip31A (r : Z) := if r =? 0 then 0 else 1.

Lemma sa31_s0 : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) 
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAUS RNG Q (MS (mkR (wz SA31_RET_UNLINK) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz AddrAUS.f_tramp_sysm_unlink) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz (SAU_ARM_ENTRY 31%N)) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. change (SAU_ARM_ENTRY 31%N) with (addr! (AddrAUS.f_dsl_step + 0x16d8)). zrun_toA K. Qed.

Lemma sa31_s1 : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (r : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evtF psegsAUS RNG Q (MS (mkR (wz SA31_RET_NFDS) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz r) (wz (skip31A r)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz AddrAUS.f_tramp_sysm_nfds) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz SA31_RET_UNLINK) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros [-> | ->] K; unfold SA31_RET_UNLINK; zrun_toA K. Qed.

Lemma sa31_s2 : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) 
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAUS RNG Q (MS (mkR (wz SA31_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz AddrAUS.d___str__85) x21 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz SA31_RET_NFDS) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros K. unfold SA31_RET_NFDS. zrun_toA K. Qed.

Lemma sa31_s3 : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (b : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  b = 0 \/ b = 1 ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (2*b)) (wz b) x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz b) x23 x24 x25 x26 x27 x28 x29 x30 x31)
      FR (wz SA31_RET_NOTE) fc None m (seg_rom psegsAUS)).
Proof. intros until x31. intros [-> | ->] K; unfold SA31_RET_NOTE; zrun_toA K. Qed.
