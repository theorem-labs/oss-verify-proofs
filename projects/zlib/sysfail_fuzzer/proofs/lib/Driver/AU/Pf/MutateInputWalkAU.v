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
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateOutputWalkAU.

Definition flag_return : Z := addr! (AddrAUS.f_dsl_step + 0x818).
Definition mode_return : Z := addr! (AddrAUS.f_dsl_step + 0x82c).
Definition lookup_return : Z := addr! (AddrAUS.f_dsl_step + 0x844).
Definition offset_return : Z := addr! (AddrAUS.f_dsl_step + 0x870).
Definition length_return : Z := addr! (AddrAUS.f_dsl_step + 0x888).
Definition alloc_return : Z := addr! (AddrAUS.f_dsl_step + 0x34cc).
Definition check_length : Z := addr! (AddrAUS.f_dsl_step + 0x34b4).
Definition truncate_entry : Z := addr! (AddrAUS.f_dsl_step + 0x8e0).

Section Walk.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (R : footprint) (m : word -> option byte)
  (F : bvmap 5 word) (fc : bv 32).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.

Lemma flag (vm : word) :
  evtF psegsAUS R Q (MS (mkR (wz flag_return) x2 x3 x4 x5 x6 x7 x8
             x9 vm x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_flag) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz (SAU_ARM_ENTRY 27)) fc None m (seg_rom psegsAUS)).
Proof. intros K. change (SAU_ARM_ENTRY 27) with (addr! (AddrAUS.f_dsl_step + 0x810)). do 2 zstep. exact K. Qed.

Lemma mode (vm : word) (mark : bool) :
  evtF psegsAUS R Q (MS (mkR (wz mode_return) x2 x3 x4 x5 x6 x7 x8
             x9 vm x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 (wz (Z.b2z mark + 1)) (wz (Z.b2z mark)) x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 (wz (Z.b2z mark)) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz flag_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. destruct mark; unfold flag_return; do 5 zstep; exact K. Qed.

Lemma missing :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 (wz 0) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 (wz 2) x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.epilogue) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 (wz 0) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz lookup_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. unfold lookup_return. do 2 zstep. brF_f B. zstep. exact K. Qed.

Lemma empty (s1 payload : Z) :
  0 < payload < 2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 112) [C8 (wz 0)] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 112) 8 ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz 0) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 (wz 2) x22 x23 x24
             (wz payload) x26 x27 x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.epilogue) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz payload) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz lookup_return) fc None m (seg_rom psegsAUS)).
Proof. intros HP MI C H S R0 K. pose proof (rw_cells_bound _ _ _ _ C) as CB. cbn [cells_size csize Nat.add] in CB. unfold lookup_return. do 2 zstep. brF_t B. try clear B. do 3 zstep. brF_f B0. zstep. exact K. Qed.

Lemma length_operand (s1 n : Z) (off vm : word) :
  0 < n < 2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 112) [C8 (wz n)] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 112) 8 ->
  evtF psegsAUS R Q (MS (mkR (wz length_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 off (wz n) x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) off x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 vm x28 x29 x30 x31)
        F (wz offset_return) fc None m (seg_rom psegsAUS)).
Proof. intros N MI C H S R0 K. pose proof (rw_cells_bound _ _ _ _ C) as CB. cbn [cells_size csize Nat.add] in CB. unfold offset_return. do 2 zstep. brF_t B. try clear B. do 3 zstep. exact K. Qed.

Lemma allocation_refused :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 (wz 0) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz MutateOutputWalkAU.epilogue) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 (wz 0) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz alloc_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. unfold alloc_return. zstep. brF_t B. exact K. Qed.

Lemma allocate_full (s1 n : Z) (vm off : word) :
  0 < n <= 65536 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 112) [C8 (wz n)] ->
  rw_cells psegsAUS m (s1 + 88) [C8 vm] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 88) 32 ->
  evtF psegsAUS R Q (MS (mkR (wz alloc_return) x2 x3 x4 x5 x6 x7 x8
            (wz s1) vm (wz n) x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 off off (wz n)
            x25 x26 x27 x28 x29 x30 x31)
       F (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
            (wz s1) x10 (wz 65536) x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 off x23 x24
            x25 x26 x27 x28 x29 x30 x31)
       F (wz check_length) fc None m (seg_rom psegsAUS)).
Proof. intros N MI SIZE VM HIGH TOP STACK K. unfold check_length.
  do 3 zstep. brF_f B. do 3 zstep. exact K.
Qed.

Lemma skip_oversize (s1 n : Z) (off : word) :
  65536 < n < 2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 112) [C8 (wz n)] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 112) 8 ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
            (wz s1) x10 (wz 65536) x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 off off (wz n)
            x25 x26 x27 x28 x29 x30 x31)
       F (wz MutateOutputWalkAU.epilogue) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
            (wz s1) x10 (wz 65536) x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 off x23 x24
            x25 x26 x27 x28 x29 x30 x31)
       F (wz check_length) fc None m (seg_rom psegsAUS)).
Proof. intros N MI SIZE HIGH TOP STACK K. unfold check_length. do 3 zstep. brF_t B. exact K. Qed.

Lemma allocate_prefix (s1 off : Z) (vm : word) :
  0 <= off < 65536 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 88) [C8 vm] ->
  HIGHMEM_LO <= s1 -> s1 + 96 <= 2^64 -> rng R (s1 + 88) 8 ->
  let prefix := if off =? 0 then 1 else off in
  evtF psegsAUS R Q (MS (mkR (wz alloc_return) x2 x3 x4 x5 x6 x7 x8
            (wz s1) vm (wz prefix) x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 (wz off) (wz off) (wz prefix)
            x25 x26 x27 x28 x29 x30 x31)
       F (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
            (wz s1) x10 x11 x12 x13 x14 x15 x16
            x17 x18 x19 x20 x21 (wz off) x23 x24
            x25 x26 x27 x28 x29 x30 x31)
       F (wz truncate_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros OFFSET MI VM HIGH TOP STACK prefix K. unfold truncate_entry, prefix in *.
  destruct (Z.eq_dec off 0) as [->|nz]; do 7 zstep; try exact K.
  assert ((off =? 0) = false) as different by now apply Z.eqb_neq.
  rewrite different in K. assert ((off <? 1) = false) as positive by (apply Z.ltb_ge; lia).
  rewrite positive. change (Z.b2z false) with 0. rewrite Z.add_0_r. exact K.
Qed.

Lemma lookup (s1 : Z) (vm mode_word kind old : word) :
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 112) [C8 old] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 112) 8 ->
  (forall m', mem_inv psegsAUS m' -> rw_cells psegsAUS m' (s1 + 112) [C8 (wz 0)] ->
     munch [(s1 + 112, s1 + 120)] m m' -> wmono psegsAUS m m' ->
     evtF psegsAUS R Q (MS (mkR (wz lookup_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm kind (wz (s1 + 112)) x13 x14 x15 x16
             x17 x18 x19 x20 x21 kind x23 mode_word
             x25 x26 vm x28 x29 x30 x31)
       F (wz AddrAUS.f_dsl_hget) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) mode_word x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 kind x23 x24
             x25 x26 vm x28 x29 x30 x31)
       F (wz mode_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros MI C H S R0 K. pose proof (rw_cells_bound _ _ _ _ C) as CB. cbn [cells_size csize Nat.add] in CB.
  pose proof (munch_refl [(s1 + 112,s1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold mode_return. do 6 zstep. apply K; assumption.
Qed.

Lemma offset_operand (s1 ptr n : Z) (vm kind flag_word k0 f0 : word) :
  0 < ptr < 2^64 -> 0 < n < 2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 112) [C8 (wz n)] ->
  rw_cells psegsAUS m (s1 + 64) [C8 k0; C8 f0] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 64) 56 ->
  (forall m', mem_inv psegsAUS m' -> rw_cells psegsAUS m' (s1 + 64) [C8 kind; C8 flag_word] ->
     munch [(s1 + 64, s1 + 80)] m m' -> wmono psegsAUS m m' ->
     evtF psegsAUS R Q (MS (mkR (wz offset_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 (wz 2) kind flag_word x24
             (wz ptr) x26 vm x28 x29 x30 x31)
       F (wz AddrAUS.f_dsl_u16) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) (wz ptr) x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 kind flag_word x24
             x25 x26 vm x28 x29 x30 x31)
       F (wz lookup_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros P N MI C CF H S R0 K.
  pose proof (rw_cells_bound _ _ _ _ C) as CB. pose proof (rw_cells_bound _ _ _ _ CF) as CFB.
  cbn [cells_size csize Nat.add] in CB,CFB.
  pose proof (munch_refl [(s1 + 64,s1 + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold lookup_return. do 2 zstep. brF_t B. clear B. do 3 zstep. brF_t B. clear B. do 4 zstep.
  apply K; assumption.
Qed.
End Walk.
