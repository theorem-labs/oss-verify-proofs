(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
Open Scope Z_scope.

 
Definition IS_STRM : Z := AddrUS.o_inflate_state__strm.
Definition IS_WBITS : Z := AddrUS.o_inflate_state__wbits.
Definition IS_WINDOW : Z := AddrUS.o_inflate_state__window.
Definition IS_LENCODE : Z := AddrUS.o_inflate_state__lencode.
Definition IS_DISTCODE : Z := AddrUS.o_inflate_state__distcode.
Definition IS_NEXT : Z := AddrUS.o_inflate_state__next.
Definition IS_CODES : Z := AddrUS.o_inflate_state__codes.
Definition CODE_SIZE : Z := 4.                        
Definition ENOUGH : Z := ENOUGH_LENS + ENOUGH_DISTS.   

Definition codes_lo (S : Z) : Z := S + IS_CODES.
Definition codes_last (S : Z) : Z := S + IS_CODES + CODE_SIZE * (ENOUGH - 1).
Definition in_codes (S p : Z) : Prop := codes_lo S <= p <= codes_last S.

 
Definition rebase (S NB p : Z) : Z :=
  if (codes_lo S <=? p) && (p <=? codes_last S) then NB + IS_CODES + (p - codes_lo S) else p.

 
Definition rebase_issued_dist (S NB lp dp : Z) : Z :=
  if (codes_lo S <=? lp) && (lp <=? codes_last S) then NB + IS_CODES + (dp - codes_lo S) else dp.

Lemma rebase_in : forall S NB p, in_codes S p -> rebase S NB p = NB + IS_CODES + (p - codes_lo S).
Proof.
  intros S NB p [H1 H2]. unfold rebase.
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
Qed.

Lemma rebase_out : forall S NB p, ~ in_codes S p -> rebase S NB p = p.
Proof.
  intros S NB p H. unfold rebase, in_codes in *.
  destruct (Z.leb_spec (codes_lo S) p); destruct (Z.leb_spec p (codes_last S)); cbn; try reflexivity. lia.
Qed.

 
Definition cp_addr (S : Z) (c : codeptr) : Z :=
  match c with
  | CDyn o => S + IS_CODES + CODE_SIZE * o
  | CLenfix => AddrUS.d_inflate__fixedtables__lenfix
  | CDistfix => AddrUS.d_inflate__fixedtables__distfix
  end.

Definition cp_ok (c : codeptr) : Prop := match c with CDyn o => 0 <= o < ENOUGH | _ => True end.

 
Definition tables_below (S : Z) : Prop :=
  AddrUS.d_inflate__fixedtables__lenfix < codes_lo S /\ AddrUS.d_inflate__fixedtables__distfix < codes_lo S.



Theorem rebase_cp : forall S NB c, cp_ok c -> tables_below S -> rebase S NB (cp_addr S c) = cp_addr NB c.
Proof.
  intros S NB c OK [L D]. destruct c as [o| |]; cbn [cp_addr].
  - rewrite rebase_in.
    + unfold codes_lo. lia.
    + unfold in_codes, codes_lo, codes_last, cp_ok, ENOUGH, CODE_SIZE in *. lia.
  - apply rebase_out. unfold in_codes. lia.
  - apply rebase_out. unfold in_codes. lia.
Qed.

 
Lemma next_cp : forall S NB o, NB + IS_CODES + (cp_addr S (CDyn o) - codes_lo S) = cp_addr NB (CDyn o).
Proof. intros. cbn [cp_addr]. unfold codes_lo. lia. Qed.

 
 
Lemma in_codes_b : forall S p, in_codes S p <-> ((codes_lo S <=? p) && (p <=? codes_last S)) = true.
Proof. intros. unfold in_codes. rewrite andb_true_iff, !Z.leb_le. reflexivity. Qed.

Lemma issued_eq_02 : forall S NB lp dp, (in_codes S lp <-> in_codes S dp) -> rebase_issued_dist S NB lp dp = rebase S NB dp.
Proof.
  intros S NB lp dp IFF. unfold rebase_issued_dist, rebase.
  assert (E : ((codes_lo S <=? lp) && (lp <=? codes_last S)) = ((codes_lo S <=? dp) && (dp <=? codes_last S))).
  { destruct ((codes_lo S <=? lp) && (lp <=? codes_last S)) eqn:L;
      destruct ((codes_lo S <=? dp) && (dp <=? codes_last S)) eqn:D; try reflexivity.
    - rewrite <- in_codes_b in L. apply IFF in L. rewrite in_codes_b in L. congruence.
    - rewrite <- in_codes_b in D. apply IFF in D. rewrite in_codes_b in D. congruence. }
  rewrite E. destruct ((codes_lo S <=? dp) && (dp <=? codes_last S)); reflexivity.
Qed.



Theorem issued_classA : forall S NB o, cp_ok (CDyn o) -> tables_below S -> NB <> S ->
  rebase S NB (cp_addr S CDistfix) = cp_addr NB CDistfix
  /\ rebase_issued_dist S NB (cp_addr S (CDyn o)) (cp_addr S CDistfix) <> cp_addr NB CDistfix.
Proof.
  intros S NB o OK TB NE. split.
  - apply rebase_cp; [exact I | exact TB].
  - unfold rebase_issued_dist. cbn [cp_addr]. cbn [cp_ok] in OK.
    assert (C1 : (codes_lo S <=? S + IS_CODES + CODE_SIZE * o) = true)
      by (apply Z.leb_le; unfold codes_lo, CODE_SIZE; lia).
    assert (C2 : (S + IS_CODES + CODE_SIZE * o <=? codes_last S) = true)
      by (apply Z.leb_le; unfold codes_last, CODE_SIZE in *; lia).
    rewrite C1, C2. cbn [andb]. unfold codes_lo. lia.
Qed.
