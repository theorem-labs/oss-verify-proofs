(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodesMF.
Import ListNotations.

Section WPathA.
Variable gnstep : node -> Model -> resp -> Model -> list event -> Prop.

Fixpoint wpathA {R} (t : itree node R) (mo : Model) (w : list bool) (tr : list event) (r : R) (mo' : Model)
    (w' : list bool) : Prop :=
  match t with
  | Ret r0 => r0 = r /\ mo' = mo /\ tr = [] /\ w' = w
  | Vis n k =>
      exists rsp mo1 evs tr', gnstep n mo rsp mo1 evs /\ tr = evs ++ tr' /\
        (if fs_refusable n mo then refused n mo rsp = hd false w /\ wpathA (k rsp) mo1 (tl w) tr' r mo' w'
         else wpathA (k rsp) mo1 w tr' r mo' w')
  | Pick k => exists bs, wpathA (k bs) mo w tr r mo' w'
  end.

Lemma wpathA_tpath : forall {R} (t : itree node R) mo w tr r mo' w',
  wpathA t mo w tr r mo' w' -> tpath gnstep t mo tr r mo'.
Proof.
  intros R t. induction t as [r0 | n k IH | k IH]; intros mo w tr r mo' w' H; cbn in H |- *.
  - destruct H as (E1 & E2 & E3 & _). split; [exact E1|]. split; [exact E2| exact E3].
  - destruct H as (rsp & mo1 & evs & tr' & Hs & -> & Hk). exists rsp, mo1, evs, tr'. split; [exact Hs|].
    split; [| reflexivity].
    destruct (fs_refusable n mo); [exact (IH rsp mo1 _ tr' r mo' w' (proj2 Hk)) | exact (IH rsp mo1 _ tr' r mo' w' Hk)].
  - destruct H as [bs H]. exists bs. exact (IH bs mo w tr r mo' w' H).
Qed.

(** Every path follows the word of its own refusal bits; what is left of a longer word is the longer word's tail. *)

End WPathA.
