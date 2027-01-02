(* SymZh.v (shared walk): a callee lemma that each build proves on its own, as a section hypothesis of the caller's
   shared walk.
   The caller's shared file has each build's statement of the callee's lemma (mmapz_spec of module F_ammapz in
   ck/C7_12.v and ck/C8_13.v), with the section's variables for its literals and per-build names; the walk applies the
   hypothesis where a walk of one build applies the lemma, and each link gives its build's lemma.  [k] numbers the
   walk's callee hypotheses, so that a link knows which lemma proves which.  All of them are one hypothesis
   [ZHB : zhb (zhyp 0 S0 /\ zhyp 1 S1 /\ ..)], and each [ZH_<lemma> : Sk] a section Definition of its projection: in
   every proof's context one hypothesis, not 13 and their 13 names (lia's zify passes scan the context at every
   call). *)
Definition zhyp (k : nat) (P : Prop) : Prop := P.
Arguments zhyp : simpl never.
Definition zhb (P : Prop) : Prop := P.
Arguments zhb : simpl never.
