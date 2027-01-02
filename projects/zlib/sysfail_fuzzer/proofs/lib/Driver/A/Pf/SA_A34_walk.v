(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition A34_ENTRY := (addr! (AddrAS.f_dsl_step + 0x994)).
Definition A34_HGET := (addr! (AddrAS.f_dsl_step + 0x9a8)).
Definition A34_SETUP := (addr! (AddrAS.f_dsl_step + 0x998)).
Definition A34_ARGS := (addr! (AddrAS.f_dsl_step + 0x3d3c)).
Definition A34_NOTE := (addr! (AddrAS.f_dsl_step + 0x3d54)).
Definition A34_READ := (addr! (AddrAS.f_dsl_step + 0x3d38)).
Lemma A34_entry : SA_ARM_ENTRY 34%N = A34_ENTRY. Proof. reflexivity. Qed.

Lemma sa34_entry : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (sp : Z) (old : word)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAS.img_hi <= sp -> sp + 224 < 2^64 ->
  rng RNG (sp+112) 8 -> rw_cells psegsAS m (sp+112) [C8 old] -> mem_inv psegsAS m ->
  (forall m', rw_cells psegsAS m' (sp+112) [C8 (wz 0)] -> munch [(sp+112,sp+120)] m m' ->
      wmono psegsAS m m' -> mem_inv psegsAS m' -> evtF psegsAS RNG Q (MS (mkR (wz A34_HGET) (wz sp) x3 x4 x5 x6 x7 x8 (wz sp) x20 (wz 6) (wz (sp+112)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (SA_ARM_ENTRY 34%N)) fc None m (seg_rom psegsAS)).
Proof. intros until x31. intros SL SH RG C MI K. rewrite A34_entry; unfold A34_ENTRY, A34_HGET in *.
  pose proof (munch_refl [(sp+112,sp+120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  do 5 zstep. eapply K; eassumption. Qed.

Lemma sa34_skip : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) 
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A34_HGET) fc None m (seg_rom psegsAS)).
Proof. intros until x31. intros K. unfold A34_HGET. zstep. try (brF_t H). zrun_toA K. Qed.

Lemma sa34_note_args : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) 
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAS RNG Q (MS (mkR (wz A34_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz AddrAS.d___str__87) x12 x21 x23 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A34_ARGS) fc None m (seg_rom psegsAS)).
Proof. intros until x31. intros K. unfold A34_ARGS. zrun_toA K. Qed.

Lemma sa34_finish : forall (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (r : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = -1 ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if r =? 0 then 0 else 1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz A34_NOTE) fc None m (seg_rom psegsAS)).
Proof. intros until x31. intros [-> | ->] K; unfold A34_NOTE; zrun_toA K. Qed.
