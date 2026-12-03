(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Decidable.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzipGetsRejected.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsRejectedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsBufferedModelA GzipGetsOneModelA.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation pick d := (fst (GzipGetsOneModelA.Calc.hgetDA K_GZ d)).
Local Notation arg d := (GzipGetsOneModelA.Input.length_arg d).

Definition one (d:DS) := fst (arg d)=1%N /\ GzipGetsOneModelA.accepted_selection d.
Definition remaining (d:DS) :=
  let n:=Z.of_N (fst (arg d)) in
  exists i e g,pick d=Some (i,e) /\ h_p e=Some (ZO_gz g) /\ n<>0 /\ ~GzipGetsRejected.rejected g /\
    ~(n=1 /\ GzipBufferedGets.accepted g) /\ ~GzipGetsBufferedModelA.available n g.

Ltac decide_fields :=
  first [apply dec_and;decide_fields|apply dec_or;decide_fields|apply dec_not;decide_fields|
         match goal with
         | |- decidable (@eq Z ?x ?y) => destruct (Z.eq_dec x y);[now left|now right]
         | |- decidable (@eq bool ?x ?y) => destruct (Bool.bool_dec x y);[now left|now right]
         | |- decidable (?x < ?y) => destruct (Z_lt_dec x y);[now left|now right]
         | |- decidable (?x <= ?y) => destruct (Z_le_dec x y);[now left|now right]
         | |- decidable (In ?x ?xs) => destruct (in_dec Z.eq_dec x xs);[now left|now right]
         end].
Lemma available n g : decidable (GzipGetsBufferedModelA.available n g).
Proof. unfold GzipGetsBufferedModelA.available;decide_fields. Qed.
Lemma accepted g : decidable (GzipBufferedGets.accepted g).
Proof. unfold GzipBufferedGets.accepted;decide_fields. Qed.
Local Lemma rejected g : decidable (GzipGetsRejected.rejected g).
Proof. unfold GzipGetsRejected.rejected;decide_fields. Qed.

Lemma selected_in d i e : pick d=Some (i,e) -> In e (d_h d) /\ h_kind e=K_GZ.
Proof.
  intros chosen. pose proof (proj2 (GzipGetsOneModelA.selector d)) as table;rewrite chosen in table.
  destruct table as [_ selected]. pose proof (GzipGetsOneModelA.selected_kind d i e chosen) as kind;split;[|exact kind].
  destruct (GzEntA.gz_entA_nthN_in (d_h d) i h_empty) as [inside|empty];rewrite <-selected in *;[exact inside|].
  exfalso;rewrite empty in kind;discriminate kind.
Qed.

Lemma cases (d:DS) (typed:forall e,In e (d_h d) -> h_kind e=K_GZ -> exists g,h_p e=Some (ZO_gz g)) :
  (exists item,GzipGetsRejectedDispatch.early d item) \/ one d \/ GzipGetsBufferedModelA.selected d \/ remaining d.
Proof.
  destruct (pick d) as [[i e]|] eqn:selected;[|left;exists None;exact selected].
  destruct (selected_in d i e selected) as (inside & kind).
  destruct (typed e inside kind) as (g & payload).
  set (n:=Z.of_N (fst (arg d))).
  destruct (Z.eq_dec n 0) as [zero|nonzero];[left;exists (Some g),i,e;repeat split;auto;now left|].
  destruct (rejected g) as [reject|read];[left;exists (Some g),i,e;repeat split;auto;now right|].
  destruct (dec_and _ _ (ltac:(decide_fields):decidable (n=1)) (accepted g)) as [(one_byte & allowed)|different].
  - right;left;split;[unfold n in one_byte;lia|].
    intros j f h choice data. rewrite selected in choice;injection choice as <- <-.
    rewrite payload in data;injection data as <-;exact allowed.
  - right;right;destruct (available n g) as [ready|outside].
    + left;exists i,e,g;auto.
    + right;exists i,e,g;repeat split;assumption.
Qed.

Lemma disjoint d : remaining d -> ~GzipGetsRejectedDispatch.covered_early d /\ ~one d /\ ~GzipGetsBufferedModelA.selected d.
Proof.
  intros (i & e & g & chosen & payload & nz & read & other & short).
  split.
  - intros [zero|([x|] & start)];[rewrite zero in nz;contradiction| |congruence].
    destruct start as (j & f & sel & val & guard). rewrite chosen in sel;injection sel as <- <-.
    rewrite payload in val;injection val as <-. destruct guard;contradiction.
  - split.
    + intros (one_byte & valid);apply other;split;[now rewrite one_byte|exact (valid i e g chosen payload)].
    + intros (j & f & h & sel & val & ready). rewrite chosen in sel;injection sel as <- <-.
      rewrite payload in val;injection val as <-;contradiction.
Qed.

Ltac type_selected mem kinds :=
  intros e inside kind;
  let opened:=fresh "opened" in let heap:=fresh "heap" in let gz:=fresh "gz" in
  pose proof mem as (? & ? & ? & ? & opened);
  pose proof opened as (_ & _ & _ & _ & _ & _ & heap & _);
  pose proof (kinds _ _ _ _ _ _ heap inside) as (_ & _ & _ & _ & _ & _ & gz & _);
  exact (proj1 gz kind).
