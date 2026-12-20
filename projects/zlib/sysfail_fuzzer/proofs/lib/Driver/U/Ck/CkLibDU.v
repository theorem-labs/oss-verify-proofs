(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate CkLibDU to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: use the linked CRC-32 contract. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Crc Require Ubsan.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
Require Import OSSVerify.zlib.sysfail_fuzzer.images.Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare Frame RefMemcpyLib FuzzMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require Import CkStmtDU U0FuzzBase U0FuzzIface U0Fuzz_crc U0Fuzz_adler U0Fuzz_adlc U0Fuzz_comb U0Fuzz_cop U0Fuzz_gen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma img_okDU_img_ok : forall m, img_okDU m <-> img_ok m.
Proof. intros m. unfold img_okDU, img_ok, DU_RO_LO, DU_RO_HI, RO_LO, RO_HI. tauto. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
  Theorem ck_libDU_proof : ck_libDU.
  Proof.
    constructor.
    - intros regs m rom retw usp c adr len; intros; eapply u0_crc32_z; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_crc32_z_null; eauto.
    - intros regs m rom retw usp c adr v len; intros; eapply Contracts.Crc.Ubsan.call; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_crc32_null; eauto.
    - intros regs m rom retw usp a adr len; intros; eapply u0_adler32_z; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_adler32_z_null; eauto.
    - intros regs m rom retw usp a adr v len; intros; eapply u0_adler32; eauto; apply img_okDU_img_ok; assumption.
    - intros regs m rom retw usp; intros; eapply u0_adler32_null; eauto.
    - intros regs m rom retw; intros; eapply u0_crc32_combine; eauto; try (apply img_okDU_img_ok; assumption).
    - intros regs m rom retw; intros; eapply u0_crc32_combine_gen; eauto; try (apply img_okDU_img_ok; assumption).
    - intros regs m rom retw; intros; eapply u0_crc32_combine_op; eauto; try (apply img_okDU_img_ok; assumption).
    - intros regs m rom retw; intros; eapply u0_adler32_combine; eauto; try (apply img_okDU_img_ok; assumption).
  Qed.
End FXG.

 
Theorem ck_libDU_all : forall fx, @ck_libDU fx.
Proof. intros fx. exact (@ck_libDU_proof fx). Qed.
