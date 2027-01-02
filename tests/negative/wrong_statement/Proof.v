(* NEGATIVE CONTROL: a theorem of a DIFFERENT statement of the unit, under the
   name the claimed one expects.  oft check must refuse it because the wrapper
   it writes ascribes the theorem to the claimed statement's type, and
   plain_halts_may_fail is not plain_halts.  A wrapper that named the wrong
   statement would type-check and stop at the axioms, for another reason than
   claim.yaml's. *)
From OSSVerify.toy.wrong_statement Require Statements.
Theorem plain_halts_holds : Statements.plain_halts_may_fail.
Admitted.
