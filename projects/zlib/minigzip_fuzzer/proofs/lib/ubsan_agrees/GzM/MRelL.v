(** * GzM.MRelL — the related runs of Gz/GzLib (gz_open, gzbuffer, gzrewind, gzseek, gzoffset, gzclearerr)
      (lps-gzio-model, 2026-10-21; E0's SIM_CALL_SOUND) *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO.
Import ListNotations.
Local Open Scope Z_scope.

Ltac nrm_L E := unfold not_rw in E.

Section Lib.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).
Local Notation RGo := (RGo RD RI).







Lemma R_gzoffset64 : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 ->
  RM eq (gzoffset64 ops1 f1) (gzoffset64 ops2 f2).
Proof.
  intros f1 f2 H. unfold gzoffset64. destruct f1 as [g1|], f2 as [g2|]; try contradiction; cbn in H.
  - rwalk rc_O nrm_L; try rfin; rdone.
  - rwalk rc_O nrm_L; try rfin; rdone.
Qed.



End Lib.
