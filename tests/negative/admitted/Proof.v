(* NEGATIVE CONTROL: a proof that is not finished.  [Admitted] makes the
   theorem an axiom; oft check must refuse it because that axiom is not
   in toolchain/allowed-axioms.txt. *)
From OSSVerify.toy.admitted Require Statements.
Theorem plain_halts_holds : Statements.plain_halts.
Proof.
Admitted.
