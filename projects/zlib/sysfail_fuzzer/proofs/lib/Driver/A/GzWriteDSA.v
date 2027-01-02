(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
Open Scope Z_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

 
Definition prologue_at (pc frame : Z) : Prop :=
  option_map decode_any (fetch_word psegsAS (Z_to_bv 64 pc)) = Some (Some (OpImm ALU_ADD 2 2 (Z_to_bv 12 (- frame)), 4%Z)).

 
Definition GZINIT_FRAME_A : Z := 112.
Definition GZCOMP_FRAME_A : Z := 288.
Definition GZZERO_FRAME_A : Z := 144.
Definition GZWRITE_FRAME_A : Z := 160.
Definition GZWRITEF_FRAME_A : Z := 32.      
Definition GZVACATE_FRAME_A : Z := 80.
Definition GZFWRITE_FRAME_A : Z := 48.
Definition GZPUTC_FRAME_A : Z := 96.
Definition GZPUTS_FRAME_A : Z := 48.
Definition GZPRINTF_FRAME_A : Z := 128.
Definition GZVPRINTF_FRAME_A : Z := 128.

Lemma gz_init_prologue_A : prologue_at AddrAS.f_gz_init GZINIT_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_comp_prologue_A : prologue_at AddrAS.f_gz_comp GZCOMP_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_zero_prologue_A : prologue_at AddrAS.f_gz_zero GZZERO_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_write_prologue_A : prologue_at AddrAS.f_gz_write GZWRITE_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzwrite_prologue_A : prologue_at AddrAS.f_gzwrite GZWRITEF_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gz_vacate_prologue_A : prologue_at AddrAS.f_gz_vacate GZVACATE_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzfwrite_prologue_A : prologue_at AddrAS.f_gzfwrite GZFWRITE_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzputc_prologue_A : prologue_at AddrAS.f_gzputc GZPUTC_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzputs_prologue_A : prologue_at AddrAS.f_gzputs GZPUTS_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzprintf_prologue_A : prologue_at AddrAS.f_gzprintf GZPRINTF_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
Lemma gzvprintf_prologue_A : prologue_at AddrAS.f_gzvprintf GZVPRINTF_FRAME_A.
Proof. unfold prologue_at. vm_refl. Qed.
