(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section PostR.
Context {St ptr DS IS Cl A : Type}.
Variable segs : list Segment.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

(** [gz_post] at the result [r], with any result relation true of [r] wherever the old one is. *)
Lemma gz_post_R : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) (R R' : A -> St -> mem -> word -> Prop) (r : A) (s' : St)
    (ms' : machine_state),
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms' ->
  (forall (m' : mem) (a0 : word), R r s' m' a0 -> R' r s' m' a0) ->
  gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R' r s' ms'.
Proof.
  intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms'
    (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & E & H1 & H2 & H3 & H4
     & HR) HRR.
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  exact (conj E (conj H1 (conj H2 (conj H3 (conj H4 (HRR _ _ HR)))))).
Qed.

End PostR.
