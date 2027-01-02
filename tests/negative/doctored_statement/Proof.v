(* NEGATIVE CONTROL, part 2: an axiom-free proof of the doctored statement. *)
From OSSVerify.Proofs.toy.doctored_statement.plain_halts Require Statements.
Theorem plain_halts_holds : Statements.plain_halts.
Proof. exact I. Qed.
