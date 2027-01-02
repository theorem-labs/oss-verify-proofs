(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require HnzWordA ZdDeflRepA.

Open Scope Z_scope.


 
Lemma hnz_input_cursor_add : forall m pv inp k n outp cap,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.zs_cursorsA
    m pv (inp mod 2^64 + k) n outp cap <->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.zs_cursorsA
    m pv (inp + k) n outp cap.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflRepA.zs_cursorsA.
  rewrite HnzWordA.hnz_input_word_add. reflexivity.
Qed.
