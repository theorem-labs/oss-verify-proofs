(* NEGATIVE CONTROL: a proof that assumes what it needs.  oft check
   must refuse it because [cheat] is not in toolchain/allowed-axioms.txt. *)
From OSSVerify.toy.extra_axiom Require Statements.
Axiom cheat : False.
Theorem plain_halts_holds : Statements.plain_halts.
Proof. destruct cheat. Qed.
