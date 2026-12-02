(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A05_walk_0 SA_A05_walk_1 SA_A05_walk_2.

Lemma sa5_u16_choice_cut : SA5_RET_U16C = SA5_CHOICE_ENTRY.
Proof. reflexivity. Qed.
Lemma sa5_choice_tune_cut : SA5_CHOICE_JOIN = SA5_JOIN.
Proof. reflexivity. Qed.
Lemma sa5_tune_note_cut : SA5_RET_TUNE = SA5_NOTE_ENTRY.
Proof. reflexivity. Qed.
