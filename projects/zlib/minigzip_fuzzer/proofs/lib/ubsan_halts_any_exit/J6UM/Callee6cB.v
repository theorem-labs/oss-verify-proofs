(*        (E12 follow-up, 2026-10-30): J6U's crc32 contracts (Callee6c.crc32_run6j / crc32_null_run6j, the CRC / CRCN
   hypotheses of InflArms6 / Infl6C and CRC6 / CRCN6 of ICall6) from        's laid D6U/Crc6u. Its null contract has no
   ROM premise; its value is DeflateLz.crc32_upd, and J6U's is CkModel.crc32_z_model, which CkZAgree.crc32_z_agree turns
   into the same crc32_model. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Crc6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import Callee6c.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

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

(** the discharges: the null contract outright, the other one for a ROM predicate local to the image *)
Theorem crc32_null_run6j_ok : forall ROM, crc32_null_run6j ROM.
Proof. exact (crc32_null_run6j_of_6u Crc6u.crc32_null_run6u_ok). Qed.

Theorem crc32_run6j_rl : forall ROM, rom_local6u ROM -> crc32_run6j ROM.
Proof. intros ROM HRL. exact (crc32_run6j_of_6u ROM (Crc6u.crc32_run6u_rl ROM HRL)). Qed.
End FXG.
