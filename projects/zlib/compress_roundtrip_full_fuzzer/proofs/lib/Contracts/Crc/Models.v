(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Fold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z Require ZChecksum.

Module Canon := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZChecksum.
Module Both := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Module U := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZChecksum.
Module H := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZChecksum.

Definition update (model : Z -> list Z -> Z) (crc : Z) (buf : list Z) :=
  model (Z.land crc 4294967295) buf.

(* Compare byte steps before expanding the iteration at eight bits. *)
Local Ltac same model fold step iterate :=
  assert (E : iterate = Canon.xtn) by reflexivity;
  assert (S : step = Canon.crc_step) by (unfold step, Canon.crc_step; rewrite E; reflexivity);
  assert (F : fold = Canon.crc_fold) by (unfold fold, Canon.crc_fold; rewrite S; reflexivity);
  unfold update, Fold.crc32_upd, model, Canon.crc32_model;
  rewrite F; reflexivity.

Lemma combined : update Both.crc32_model = Fold.crc32_upd.
Proof. same Both.crc32_model Both.crc_fold Both.crc_step Both.xtn. Qed.

Lemma ubsan : update U.crc32_model = Fold.crc32_upd.
Proof. same U.crc32_model U.crc_fold U.crc_step U.xtn. Qed.

Lemma halt : update H.crc32_model = Fold.crc32_upd.
Proof. same H.crc32_model H.crc_fold H.crc_step H.xtn. Qed.
