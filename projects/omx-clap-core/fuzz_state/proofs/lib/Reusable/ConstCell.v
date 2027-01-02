(* Theorem Labs, 2026-12: the value that a table of constant cells holds at one address. No released file is copied. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YG0f.
Definition aexp_eq_dec : forall a b : aexp, {a = b} + {a <> b}.
Proof. decide equality; first [apply Z.eq_dec | apply Nat.eq_dec]. Defined.
Definition aval_eq_dec : forall a b : aval, {a = b} + {a <> b}.
Proof. decide equality; first [apply aexp_eq_dec | apply Z.eq_dec]. Defined.
(* [c] is a cell of another address or width, or its value is [r]. *)
Definition cell_ok (a : aexp) (w : nat) (r : aval) (c : acell) : bool :=
if aexp_eq_dec (c_at c) a then if Nat.eqb (c_w c) w then if aval_eq_dec (c_val c) r then true else false else true else true.
(* One computation over the whole table [T] gives the value of each of its cells at address [a] and width [w]. *)
Lemma const_cell : forall (T : list acell) (a : aexp) (w : nat) (r v : aval),
forallb (cell_ok a w r) T = true -> In (ACell a w v) T -> v = r.
Proof.
intros T a w r v C H. pose proof (proj1 (forallb_forall _ _) C _ H) as K. unfold cell_ok in K. cbn [c_at c_w c_val] in K.
destruct (aexp_eq_dec a a) as [_|N]; [|exfalso; apply N; reflexivity]. rewrite Nat.eqb_refl in K.
destruct (aval_eq_dec v r) as [E|_]; [exact E | discriminate K].
Qed.
