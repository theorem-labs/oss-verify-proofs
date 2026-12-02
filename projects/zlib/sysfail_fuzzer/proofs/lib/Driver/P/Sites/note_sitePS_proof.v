(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_sitePS.    

Theorem note_sitePS_proof {rc : runConstT} : note_sitePS_stmt.
Proof.
  unfold note_sitePS_stmt, note_sitePS_body.
  intros librep hp LR_FRAME LR_VM TW L LLINE LOUT.
  exact (P_fr_note.note_siteP librep hp LR_FRAME LR_VM TW L LLINE LOUT).
Qed.
