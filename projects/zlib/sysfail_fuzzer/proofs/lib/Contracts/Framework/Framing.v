(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Mutable.

Lemma join_right W P Q :
  apart W (support P) -> apart W (support Q) -> apart W (support (star P Q)).
Proof. intros A B x w [p|q]; [exact (A x w p)|exact (B x w q)]. Qed.

Lemma join_left P Q W :
  apart (support P) W -> apart (support Q) W -> apart (support (star P Q)) W.
Proof. intros A B x [p|q]; [exact (A x p)|exact (B x q)]. Qed.

Lemma join_holds P Q m :
  apart (support P) (support Q) -> holds P m -> holds Q m -> holds (star P Q) m.
Proof. intros D A B. exact (conj D (conj A B)). Qed.

(* Only decompose stars. Leave opaque assertions and region facts to the caller. *)
Ltac solve_frame :=
  first [assumption |
    lazymatch goal with
    | |- apart _ (support emp) => exact (fun _ _ x => x)
    | |- apart (support emp) _ => exact (fun _ x _ => x)
    | |- apart _ (support (star _ _)) => apply join_right; solve_frame
    | |- apart (support (star _ _)) _ => apply join_left; solve_frame
    | |- holds emp _ => exact I
    | |- holds (snapshot _ ?m) ?m => exact (fun _ _ => eq_refl)
    | |- holds (star _ _) _ => apply join_holds; solve_frame
    end].

Section Site.
Context {Q R : Type} (L : @Mutable.layout Q R).
Let M := Mutable.abi L.
Definition framed s q (P : ready M s q)
    (Source : apart (scratch M s) (support (borrow M s q)))
    (Read : holds (borrow M s q) (before M s))
    (Write : holds (Mutable.writable L s q) (before M s))
    F (Live : holds F (before M s))
    (Apart : apart (support (borrow M s q)) (support F))
    (Safe : apart (scratch M s) (support F)) : Mutable.site L q.
Proof.
  pose proof (join_right _ _ _ Source Safe) as D.
  refine (Mutable.Build_site L q s F P D _).
  apply join_holds.
  - intros x X. exact (D x (Mutable.covered L s q x X)).
  - exact Write.
  - exact (join_holds _ _ _ Apart Read Live).
Defined.
End Site.
