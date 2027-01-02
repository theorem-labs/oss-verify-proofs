(*         (close-out census row B3, 2026-10-31): the P twin of J6U/Callee6cB. J6P's crc32 contracts
   (Callee6cp.crc32_run6pj / crc32_null_run6pj, the CRC / CRCN hypotheses of InflArms6p / InflHdArms6p and CRC6 of
   ICall6p and ZiInflCompHP.zi_inflate_p) from        's laid D6P/Crc6p. Its null contract has no ROM premise; its value
   is DeflateLz.crc32_upd, and J6P's is CkModel.crc32_z_model, which CkZAgree.crc32_z_agree turns into the same
   crc32_model. Both frames are 80 bytes. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Crc6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import Callee6cp.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Lemma crc32_null_run6pj_of_6p : Crc6p.crc32_null_run6p -> forall ROM, crc32_null_run6pj ROM.
Proof.
  intros H ROM mem regs usp ra H1 H2 H3 _ Hret A1 A2 A11.
  exact (H mem regs usp ra H1 H2 H3 Hret A1 A2 A11).
Qed.

Lemma crc32_run6pj_of_6p : forall ROM, Crc6p.crc32_run6p ROM -> crc32_run6pj ROM.
Proof.
  intros ROM H mem regs crc P d usp ra Hrdn Hc HP HPn Hn Hu1 Hu2 Hmap Hside HROM Hret A1 A2 A10 A11 A12.
  destruct (H mem regs crc P d usp ra Hrdn Hc HP HPn Hn Hu1 Hu2 Hmap Hside HROM Hret A1 A2 A10 A11 A12)
    as (regs' & mem' & Hms & B10 & B2 & Hfr & AG & Hg).
  exists regs', mem'. split; [exact Hms|]. split; [| split; [exact B2 | split; [exact Hfr | split; [exact AG | exact Hg]]]].
  rewrite B10. f_equal. rewrite CkZAgree.crc32_z_agree by exact (Crc6p.bytes_of_bZ d). reflexivity.
Qed.

(** the discharges: the null contract outright, the other one for a ROM predicate local to the image *)
Theorem crc32_null_run6pj_ok : forall ROM, crc32_null_run6pj ROM.
Proof. exact (crc32_null_run6pj_of_6p Crc6p.crc32_null_run6p_ok). Qed.

Theorem crc32_run6pj_rl : forall ROM, rom_local6p ROM -> crc32_run6pj ROM.
Proof. intros ROM HRL. exact (crc32_run6pj_of_6p ROM (Crc6p.crc32_run6p_rl ROM HRL)). Qed.
End FXG.
