(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateInputWalkAU MutateOutputWalkAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

Definition copy_return : Z := addr! (AddrAUS.f_dsl_step + 0x3524).
Definition flip_entry : Z := addr! (AddrAUS.f_dsl_step + 0x3548).
Definition fill_entry : Z := addr! (AddrAUS.f_dsl_step + 0x3b64).
Definition restore_vm : Z := addr! (AddrAUS.f_dsl_step + 0x3b90).
Definition fill_return : Z := addr! (AddrAUS.f_dsl_step + 0x3b8c).

Section Copy.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (R : footprint) (m : word -> option byte)
  (F : bvmap 5 word) (fc : bv 32).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.

Lemma remainder (x y : Z) : 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (wz x) (wz y) = wz (x mod y).
Proof.
  intros X Y. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)).
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma allocation_granted (s1 dst n len raw wanted : Z) (src : word) :
  0 < dst < 2^64 -> 0 < n < 2^64 -> 0 <= len < 65536 ->
  0 <= raw < 256 -> 0 < wanted <= 65536 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 48) [C8 (wz len)] ->
  rw_cells psegsAUS m (s1 + 56) [C8 (wz n)] ->
  HIGHMEM_LO <= s1 -> s1 + 64 <= 2^64 -> rng R (s1 + 48) 16 ->
  evtF psegsAUS R Q (MS (mkR (wz copy_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz dst) src (wz wanted) (wz (len mod n)) x14 x15 x16
             x17 x18 x19 x20 (wz (raw mod 255)) (wz dst) x23 (wz wanted)
             (wz (len mod n)) x26 (wz raw) x28 x29 x30 x31)
        F (wz AddrAUS.f___asan_memcpy) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz dst) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 (wz wanted)
             src x26 (wz raw) x28 x29 x30 x31)
        F (wz MutateInputWalkAU.alloc_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros DST N LEN RAW WANTED MI LENC NC HIGH TOP RANGE K.
  unfold MutateInputWalkAU.alloc_return. zstep. brF_f granted.
  do 4 zstep. rewrite remainder by lia.
  do 12 zstep. brF_f nonempty. do 5 zstep.
  lazymatch goal with |- context [Z.land ?input 65535] =>
    let expr := eval pattern raw in (Z.land input 65535) in
    lazymatch expr with ?f raw =>
      pose proof (byte_cases (fun r => f r =? r mod 255)
        ltac:(vm_compute; reflexivity) raw RAW) as mask;
      cbv beta in mask; apply Z.eqb_eq in mask; rewrite mask
    end
  end. exact K.
Qed.

Lemma after_copy (s1 mode length_minus_one mask_minus_one : Z) (dst offset old : word) :
  0 <= mode < 3 -> 0 <= length_minus_one < 65536 -> 0 <= mask_minus_one < 255 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 80) [C8 (wz mode)] ->
  rw_cells psegsAUS m (s1 + 40) [C8 old] ->
  HIGHMEM_LO <= s1 -> s1 + 88 <= 2^64 -> rng R (s1 + 40) 48 ->
  (forall m', mem_inv psegsAUS m' -> rw_cells psegsAUS m' (s1 + 40) [C8 dst] ->
     munch [(s1 + 40, s1 + 48)] m m' -> wmono psegsAUS m m' ->
     evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz 2) (wz mode) x12 (wz length_minus_one) x14 x15 x16
             x17 x18 x19 x20 (wz (mask_minus_one + 1)) dst offset x24
             (wz (length_minus_one + 1)) x26 offset x28 x29 x30 x31)
        F (wz (if mode =? 2 then fill_entry else if mode =? 0 then flip_entry else restore_vm))
          fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 (wz mask_minus_one) dst offset x24
             (wz length_minus_one) x26 x27 x28 x29 x30 x31)
        F (wz copy_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros MODE LEN MASK MI CELL OLD HIGH TOP RANGE K.
  pose proof (munch_refl [(s1 + 40, s1 + 48)] m) as keep.
  pose proof (wmono_refl psegsAUS m) as mono.
  unfold copy_return. do 8 zstep.
  assert (mode = 0 \/ mode = 1 \/ mode = 2) as [-> | [-> | ->]] by lia.
  - brF_f B. zstep. brF_f B'. apply K; assumption.
  - brF_f B. zstep. brF_t B'. apply K; assumption.
  - brF_t B. apply K; assumption.
Qed.

Lemma fill_call (s1 dst size offset len : Z) (vm : word) :
  0 <= dst -> dst + size <= 2^64 -> 0 <= offset < size -> size <= 65536 ->
  0 <= len < 65536 ->
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 88) [C8 vm] ->
  HIGHMEM_LO <= s1 -> s1 + 96 <= 2^64 -> rng R (s1 + 88) 8 ->
  evtF psegsAUS R Q (MS (mkR (wz fill_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm (wz (dst + offset)) (wz (Z.min (len + 1) (size - offset)))
             (wz len) x14 x15 x16 x17 x18 x19 x20 x21 (wz dst) vm (wz size)
             (wz (Z.min (len + 1) (size - offset))) x26 (wz offset) x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_fill) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 (wz len) x14 x15 x16
             x17 x18 x19 x20 x21 (wz dst) x23 (wz size)
             (wz (len + 1)) x26 (wz offset) x28 x29 x30 x31)
        F (wz fill_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros DST END OFFSET SIZE LEN MI CELL HIGH TOP RANGE K.
  unfold fill_entry. zstep. rewrite lxor_ones64 by lia. zstep. brF_f nowrap.
  zstep. zstep. destruct (Z_lt_ge_dec len (size - offset)).
  - brF_t short. rewrite Z.min_l in K by lia. do 5 zstep. exact K.
  - brF_f long. rewrite Z.min_r in K by lia. do 6 zstep. exact K.
Qed.

Lemma after_prefix (s1 : Z) (vm : word) :
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 88) [C8 vm] ->
  HIGHMEM_LO <= s1 -> s1 + 96 <= 2^64 -> rng R (s1 + 88) 8 ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 vm x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.note_join) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz restore_vm) fc None m (seg_rom psegsAUS)).
Proof. intros MI CELL HIGH TOP RANGE K. unfold restore_vm. zstep. exact K. Qed.

Lemma after_fill :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.note_join) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz fill_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. unfold fill_return. zstep. exact K. Qed.
End Copy.
