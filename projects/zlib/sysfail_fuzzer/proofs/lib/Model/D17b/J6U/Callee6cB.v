(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6U Require Crc6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import Callee6c.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma crc32_null_run6j_of_6u : Crc6u.crc32_null_run6u -> forall ROM, crc32_null_run6j ROM.
Proof.
  intros H ROM mem regs usp ra H1 H2 H3 _ Hret A1 A2 A11.
  exact (H mem regs usp ra H1 H2 H3 Hret A1 A2 A11).
Qed.

Lemma crc32_run6j_of_6u : forall ROM, Crc6u.crc32_run6u ROM -> crc32_run6j ROM.
Proof.
  intros ROM H mem regs crc P d usp ra Hrdn Hc HP HPn Hn Hu1 Hu2 Hmap Hside HROM Hret A1 A2 A10 A11 A12.
  destruct (H mem regs crc P d usp ra Hrdn Hc HP HPn Hn Hu1 Hu2 Hmap Hside HROM Hret A1 A2 A10 A11 A12)
    as (regs' & mem' & Hms & B10 & B2 & Hfr & AG & Hg).
  exists regs', mem'. split; [exact Hms|]. split; [| split; [exact B2 | split; [exact Hfr | split; [exact AG | exact Hg]]]].
  rewrite B10. f_equal. rewrite CkZAgree.crc32_z_agree by exact (Crc6u.bytes_of_bZ d). reflexivity.
Qed.

 
Theorem crc32_null_run6j_ok : forall ROM, crc32_null_run6j ROM.
Proof. exact (crc32_null_run6j_of_6u Crc6u.crc32_null_run6u_ok). Qed.

Theorem crc32_run6j_rl : forall ROM, rom_local6u ROM -> crc32_run6j ROM.
Proof. intros ROM HRL. exact (crc32_run6j_of_6u ROM (Crc6u.crc32_run6u_rl ROM HRL)). Qed.
End FXG.
