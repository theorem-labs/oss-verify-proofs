(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require CkModel.

Module Canon := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks.CkModel.
Module Both := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.
Module U := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks.CkModel.

(* Each replay library owns its model. Comparing the entire CRC reduces
   nested table lookups repeatedly, so share the equality at each fold. *)
Local Ltac compare_crc bytes one word last state phase model :=
  assert (B : Canon.crc_bytes = bytes) by reflexivity;
  assert (O : Canon.crc_word1 = one) by reflexivity;
  assert (W : Canon.crc_word = word) by
    (unfold Canon.crc_word, word; rewrite O; reflexivity);
  assert (L : Canon.braid_last = last) by
    (unfold Canon.braid_last, last; rewrite W; reflexivity);
  assert (S : Canon.braid_state = state) by reflexivity;
  assert (P : Canon.crc_braid_phase = phase) by
    (unfold Canon.crc_braid_phase, phase; rewrite B, L, S; reflexivity);
  unfold Canon.crc32_z_model, model; rewrite B, P; reflexivity.

Lemma combined : Canon.crc32_z_model = Both.crc32_z_model.
Proof.
  compare_crc Both.crc_bytes Both.crc_word1 Both.crc_word Both.braid_last
    Both.braid_state Both.crc_braid_phase Both.crc32_z_model.
Qed.

Lemma ubsan : Canon.crc32_z_model = U.crc32_z_model.
Proof.
  compare_crc U.crc_bytes U.crc_word1 U.crc_word U.braid_last
    U.braid_state U.crc_braid_phase U.crc32_z_model.
Qed.
