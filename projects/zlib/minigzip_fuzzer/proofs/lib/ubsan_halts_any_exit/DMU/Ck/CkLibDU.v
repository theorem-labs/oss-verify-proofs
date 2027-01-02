(* RELOCATED Tgt_minigzip_fuzzer_ubsan -> Tgt_minigzip_fuzzer_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkTables CkModel.
(* pc-inflate U5 (b), 2026-11-04: minigzip-ubsan has no combine functions; their walks and record fields are dropped. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU.Ck Require Import CkStmtDU U0FuzzBase U0FuzzIface U0Fuzz_crc U0Fuzz_adler.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma img_okDU_img_ok : forall m, img_okDU m <-> img_ok m.
Proof. intros m. unfold img_okDU, img_ok, DU_RO_LO, DU_RO_HI, RO_LO, RO_HI. tauto. Qed.

Section FXG. Context {fx : PropExec.FPState}.
  Theorem ck_libDU_proof : ck_libDU.
  Proof.
    constructor.
    - intros regs m rom retw usp c adr len; intros; eapply u0_crc32_z; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_crc32_z_null; eauto.
    - intros regs m rom retw usp c adr v len; intros; eapply u0_crc32; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_crc32_null; eauto.
    - intros regs m rom retw usp a adr len; intros; eapply u0_adler32_z; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_adler32_z_null; eauto.
    - intros regs m rom retw usp a adr v len; intros; eapply u0_adler32; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_adler32_null; eauto.
  Qed.
End FXG.

(** the form pf's arm-26 theorem consumes *)
Theorem ck_libDU_all : forall fx, @ck_libDU fx.
Proof. intros fx. exact (@ck_libDU_proof fx). Qed.
