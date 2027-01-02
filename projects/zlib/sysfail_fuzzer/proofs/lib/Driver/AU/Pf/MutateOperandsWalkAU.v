(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateInputWalkAU MutateCopyWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Definition mask_return : Z := addr! (AddrAUS.f_dsl_step + 0x8c8).

Section Operands.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (R : footprint) (m : word -> option byte)
  (F : bvmap 5 word) (fc : bv 32).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.

Lemma read_mask (s1 n len off raw_mode : Z) (vm old48 old56 old88 : word) :
  0 < n < 2^64 -> 0 <= len < 65536 -> 0 <= off < 65536 -> 0 <= raw_mode < 256 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 112) [C8 (wz n)] ->
  rw_cells psegsAUS m (s1 + 48) [C8 old48; C8 old56] ->
  rw_cells psegsAUS m (s1 + 88) [C8 old88] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 48) 72 ->
  rng R AddrAUS.a_dsl_step_7 8 ->
  (forall m', mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (s1 + 48) [C8 (wz len); C8 (wz n)] ->
     rw_cells psegsAUS m' (s1 + 88) [C8 vm] ->
     munch [(s1 + 48, s1 + 64); (s1 + 88, s1 + 96)] m m' -> wmono psegsAUS m m' ->
     forall a1 a2 : word,
     evtF psegsAUS R Q (MS (mkR (wz mask_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm a1 a2 x13 x14 x15 x16 x17 x18 x19 x20
             x21 (wz (off mod n)) (wz n) (wz (raw_mode mod 3)) x25 x26 vm x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_u8) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz len) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 (wz off) (wz n) (wz raw_mode) x25 x26 vm x28 x29 x30 x31)
        F (wz MutateInputWalkAU.length_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros N LEN OFF MODE MI SIZE INPUT VM HIGH TOP STACK IMAGE K.
  pose proof (munch_refl [(s1 + 48, s1 + 64); (s1 + 88, s1 + 96)] m) as KEEP.
  pose proof (wmono_refl psegsAUS m) as MONO.
  unfold MutateInputWalkAU.length_return. do 4 zstep. brF_t nonzero.
  do 8 zstep. rewrite MutateCopyWalkAU.remainder by lia. do 3 zstep.
  match goal with |- context [wz ?result] =>
    lazymatch result with context [raw_mode] => idtac end;
    let expr := eval pattern raw_mode in result in
    lazymatch expr with ?f raw_mode =>
      pose proof (byte_cases (fun r => f r =? r mod 3)
        ltac:(vm_compute; reflexivity) raw_mode MODE) as normalized;
      cbv beta in normalized; apply Z.eqb_eq in normalized; rewrite normalized
    end
  end. apply K; assumption.
Qed.

Lemma dispatch (s1 mode : Z) (raw_mask old : word) :
  0 <= mode < 3 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 80) [C8 old] ->
  HIGHMEM_LO <= s1 -> s1 + 88 <= 2^64 -> rng R (s1 + 80) 8 ->
  (forall m', mem_inv psegsAUS m' -> rw_cells psegsAUS m' (s1 + 80) [C8 (wz mode)] ->
     munch [(s1 + 80, s1 + 88)] m m' -> wmono psegsAUS m m' ->
     evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz 1) (wz 65536) x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 (wz mode) x25 x26 raw_mask x28 x29 x30 x31)
        F (wz (if mode =? 1 then MutateInputWalkAU.truncate_entry
               else MutateInputWalkAU.check_length)) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) raw_mask x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 (wz mode) x25 x26 x27 x28 x29 x30 x31)
        F (wz mask_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros MODE MI OLD HIGH TOP STACK K.
  pose proof (munch_refl [(s1 + 80, s1 + 88)] m) as KEEP. pose proof (wmono_refl psegsAUS m) as MONO.
  unfold mask_return. do 5 zstep. assert (mode = 0 \/ mode = 1 \/ mode = 2) as [-> | [-> | ->]] by lia.
  - brF_f normal. zstep. apply K; assumption.
  - brF_t prefix. apply K; assumption.
  - brF_f normal. zstep. apply K; assumption.
Qed.
End Operands.
