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

Definition note_return : Z := addr! (AddrAUS.f_dsl_step + 0x3be4).
Definition report_return : Z := addr! (AddrAUS.f_dsl_step + 0x3c04).
Definition insert_return : Z := addr! (AddrAUS.f_dsl_step + 0x3c18).
Definition epilogue : Z := addr! (AddrAUS.f_dsl_step + 0x3c1c).
Definition note_join : Z := addr! (AddrAUS.f_dsl_step + 0x3b94).
Definition note_with_kind_entry : Z := addr! (AddrAUS.f_dsl_step + 0x3b98).

Section Walk.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (R : footprint) (m : word -> option byte)
  (F : bvmap 5 word) (fc : bv 32).
Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.

Lemma note_with_kind (s1 mode count : Z) (compressed : bool) (kind size vm offset mask : word) :
  0 <= mode < 3 -> 0 <= count < 2^64 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 72) [C8 (wz (Z.b2z compressed))] ->
  rw_cells psegsAUS m (s1 + 80) [C8 (wz mode)] ->
  rw_cells psegsAUS m (s1 + 112) [C8 size] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 64) 56 ->
  evtF psegsAUS R Q (MS (mkR (wz note_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm (wz AddrAUS.d___str__78)
             (wz (if compressed then AddrAUS.d___str__79 else AddrAUS.d___str__80))
             (wz mode) size offset (wz (if mode =? 2 then count else 0))
             mask x18 x19 x20 mask kind vm x24
             (wz count) x26 offset x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 mask kind vm x24
             (wz count) x26 offset x28 x29 x30 x31)
        F (wz note_with_kind_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros MODE COUNT MI FLAG MODECELL SIZE HIGH TOP STACK K.
  unfold note_with_kind_entry. destruct compressed; cbn [Z.b2z] in *;
    [do 2 zstep; brF_f B; do 3 zstep | do 2 zstep; brF_t B; do 2 zstep].
  all: assert (mode = 0 \/ mode = 1 \/ mode = 2) as [-> | [-> | ->]] by lia;
       do 12 zstep; try exact K.
  all: lazymatch goal with |- context [Z.land ?all_bits ?n] =>
         change all_bits with (Z.ones 64); rewrite (Z.land_comm (Z.ones 64) n),
           Z.land_ones by lia; rewrite Z.mod_small by assumption; exact K
       end.
Qed.

Lemma note (s1 mode count : Z) (compressed : bool) (kind size vm offset mask : word) :
  0 <= mode < 3 -> 0 <= count < 2^64 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m (s1 + 64) [C8 kind] ->
  rw_cells psegsAUS m (s1 + 72) [C8 (wz (Z.b2z compressed))] ->
  rw_cells psegsAUS m (s1 + 80) [C8 (wz mode)] ->
  rw_cells psegsAUS m (s1 + 112) [C8 size] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 64) 56 ->
  evtF psegsAUS R Q (MS (mkR (wz note_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm (wz AddrAUS.d___str__78)
             (wz (if compressed then AddrAUS.d___str__79 else AddrAUS.d___str__80))
             (wz mode) size offset (wz (if mode =? 2 then count else 0))
             mask x18 x19 x20 mask kind vm x24
             (wz count) x26 offset x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 mask x22 vm x24
             (wz count) x26 offset x28 x29 x30 x31)
        F (wz note_join) fc None m (seg_rom psegsAUS)).
Proof.
  intros MODE COUNT MI KIND FLAG MODECELL SIZE HIGH TOP STACK K.
  unfold note_join. zstep. eapply note_with_kind; eassumption.
Qed.

Lemma report (s1 : Z) (vm copy len : word) :
  mem_inv psegsAUS m -> rw_cells psegsAUS m (s1 + 40) [C8 copy] ->
  HIGHMEM_LO <= s1 -> s1 + 120 <= 2^64 -> rng R (s1 + 40) 80 ->
  evtF psegsAUS R Q (MS (mkR (wz report_return) x2 x3 x4 x5 x6 x7 x8
             (wz s1) vm (wz AddrAUS.d___str__41) (wz 0) copy len x15 x16
             x17 x18 x19 x20 copy x22 vm len
             x25 x26 x27 x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             (wz s1) x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 vm len
             x25 x26 x27 x28 x29 x30 x31)
        F (wz note_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros MI C HS ST RS K. pose proof (rw_cells_bound _ _ _ _ C) as CB.
  cbn [cells_size csize Nat.add] in CB. unfold note_return. do 8 zstep. exact K.
Qed.

Lemma insert (vm kind copy len : word) :
  evtF psegsAUS R Q (MS (mkR (wz insert_return) x2 x3 x4 x5 x6 x7 x8
             x9 vm kind copy len x14 x15 x16
             x17 x18 x19 x20 copy kind vm len
             x25 x26 x27 x28 x29 x30 x31)
        F (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 copy kind vm len
             x25 x26 x27 x28 x29 x30 x31)
        F (wz report_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. unfold report_return. do 5 zstep. exact K. Qed.

Lemma finish :
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 (wz 0) x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz epilogue) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8
             x9 x10 x11 x12 x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24
             x25 x26 x27 x28 x29 x30 x31)
        F (wz insert_return) fc None m (seg_rom psegsAUS)).
Proof. intros K. unfold insert_return. zstep. exact K. Qed.
End Walk.
