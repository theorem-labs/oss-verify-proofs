(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.zlib.sysfail_fuzzer Require Images.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.

Lemma image_plain : Images.plain = mkImage DPSImg.psegsS DPSImg.p_init_pc DPSImg.p_phdrs.
Proof. reflexivity. Qed.

Lemma image_ubsan : Images.ubsan = mkImage DUSImg.usegs DUSImg.u_init_pc DUSImg.u_phdrs.
Proof. reflexivity. Qed.

Lemma image_asan : Images.asan = mkImage DASImg.psegsAS DASImg.p_init_pc DASImg.p_phdrs.
Proof. reflexivity. Qed.

Lemma image_asan_ubsan :
  Images.asan_ubsan = mkImage DAUSImg.psegsAUS DAUSImg.p_init_pc DAUSImg.p_phdrs.
Proof. reflexivity. Qed.
