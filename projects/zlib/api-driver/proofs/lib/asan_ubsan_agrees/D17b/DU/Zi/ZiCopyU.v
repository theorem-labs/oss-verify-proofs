(* inflateCopy on U, layer 2 of pc-inflate's plan (                          ): zlib patch 02's pointer rebase, in its
   own lemmas. Representation-free; addresses from the build's table AddrU (qualified names only, never Import).

   What the {02, 13, 14} code does (inflateCopy + 0x13c .. on the graded UBSan build, after the state memcpy): for each of
   the copy's lencode and distcode, if the source's pointer p lies in the source's codes[] (codes <= p <= codes + ENOUGH - 1,
   as element pointers) it stores copy->codes + (p - codes), else it keeps p (a static table: lenfix / distfix). The issued
   code moved distcode under lencode's test, which subtracts pointers into two objects when lencode is in codes[] and
   distcode is distfix (the class-A UBSan trap). *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only *)
Open Scope Z_scope.

(** ** The layout of struct inflate_state, from the table (M0 emits it from the twin's DWARF; identical in all four builds) *)
Definition IS_STRM : Z := AddrU.o_inflate_state__strm.
Definition IS_WBITS : Z := AddrU.o_inflate_state__wbits.
Definition IS_WINDOW : Z := AddrU.o_inflate_state__window.
Definition IS_LENCODE : Z := AddrU.o_inflate_state__lencode.
Definition IS_DISTCODE : Z := AddrU.o_inflate_state__distcode.
Definition IS_NEXT : Z := AddrU.o_inflate_state__next.
Definition IS_CODES : Z := AddrU.o_inflate_state__codes.
Definition CODE_SIZE : Z := 4.                       (** sizeof(code): op, bits (bytes), val (16 bits) *)
Definition ENOUGH : Z := ENOUGH_LENS + ENOUGH_DISTS.  (** 1444 *)

Definition codes_lo (S : Z) : Z := S + IS_CODES.
Definition codes_last (S : Z) : Z := S + IS_CODES + CODE_SIZE * (ENOUGH - 1).
Definition in_codes (S p : Z) : Prop := codes_lo S <= p <= codes_last S.

(** ** Patch 02: each of lencode / distcode is rebased iff it lies in the source's codes[] *)
Definition rebase (S NB p : Z) : Z :=
  if (codes_lo S <=? p) && (p <=? codes_last S) then NB + IS_CODES + (p - codes_lo S) else p.

(** the issued code: distcode moved under LENCODE's test *)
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

(** ** The model's symbolic code pointers, as addresses of a state block at S *)
Definition cp_addr (S : Z) (c : codeptr) : Z :=
  match c with
  | CDyn o => S + IS_CODES + CODE_SIZE * o
  | CLenfix => AddrU.d_inflate__fixedtables__lenfix
  | CDistfix => AddrU.d_inflate__fixedtables__distfix
  end.

Definition cp_ok (c : codeptr) : Prop := match c with CDyn o => 0 <= o < ENOUGH | _ => True end.

(** the static tables (in .rodata) lie below every state block's codes[] *)
Definition tables_below (S : Z) : Prop :=
  AddrU.d_inflate__fixedtables__lenfix < codes_lo S /\ AddrU.d_inflate__fixedtables__distfix < codes_lo S.

(** THE patch-02 law: the copy's pointer is the source's symbolic pointer, at the copy.  So inflateCopy_m, which copies
    the symbolic pointers as they are (InflateApi2), is exactly the patched code: lencode, distcode alike. *)
Theorem rebase_cp : forall S NB c, cp_ok c -> tables_below S -> rebase S NB (cp_addr S c) = cp_addr NB c.
Proof.
  intros S NB c OK [L D]. destruct c as [o| |]; cbn [cp_addr].
  - rewrite rebase_in.
    + unfold codes_lo. lia.
    + unfold in_codes, codes_lo, codes_last, cp_ok, ENOUGH, CODE_SIZE in *. lia.
  - apply rebase_out. unfold in_codes. lia.
  - apply rebase_out. unfold in_codes. lia.
Qed.

(** next is rebased unconditionally (copy->next = copy->codes + (state->next - state->codes)); next is always CDyn *)
Lemma next_cp : forall S NB o, NB + IS_CODES + (cp_addr S (CDyn o) - codes_lo S) = cp_addr NB (CDyn o).
Proof. intros. cbn [cp_addr]. unfold codes_lo. lia. Qed.

(** ** Issued vs patch 02 *)
(** they agree whenever lencode and distcode are on the same side of codes[] *)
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

(** and differ in exactly the class-A state: lencode in codes[] (a dynamic block's code-length code), distcode = distfix
    (left by the preceding fixed block). There patch 02 keeps distfix; the issued code computes a pointer from a
    difference of pointers into two objects (UB; the UBSan trap at issued inflateCopy). *)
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
