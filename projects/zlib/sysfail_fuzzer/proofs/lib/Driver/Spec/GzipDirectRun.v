(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDirectFacts.
Local Open Scope Z_scope.

Definition changed (g g' : gzst) :=
  (GzqS.gzdirect_looks g = false /\ g' = g) \/
  (GzqS.gzdirect_looks g = true /\ exists before, GzipDirectFacts.kp55 g before /\ g' = GzReadM.gz_skip_have_m before).

Lemma mode g g' : changed g g' -> gz_mode g' = gz_mode g.
Proof.
  intros [[_ ->]|[_ [before [[same _] ->]]]]; [reflexivity|].
  rewrite GzipDirectFacts.skip_have_mode55. exact same.
Qed.

Lemma before_look g : GzqS.gzdirect_looks g = true -> gz_mode g = GZ_READ /\ gz_have g = 0.
Proof.
  unfold GzqS.gzdirect_looks. intro H. apply andb_prop in H as [H V]. apply andb_prop in H as [M _].
  split; now apply Z.eqb_eq.
Qed.

Lemma read_inputs g : (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g) ->
  GzReadRun.gz_msgok g ->
  (GzqS.gzdirect_looks g = true -> GzReadRun.gz_rinvE g) /\
  (GzqS.gzdirect_looks g = true -> GzipDirectFacts.kp55 g g).
Proof.
  intros RH msg. split; intro L; destruct (before_look g L) as [M H]; destruct (RH M) as [R W].
  - exact (conj (conj R H) msg).
  - apply GzipDirectFacts.kp55_self; [exact (proj2 (GzipDirectFacts.rhinv_have_le55 g R))|lia|exact W].
Qed.

Lemma bound steps g g' : 1 <= steps <= 65536 -> GzBoundS.gz_runU (steps - 1) g ->
  changed g g' -> (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g') -> GzBoundS.gz_runU steps g'.
Proof.
  intros S B C R. pose proof (mode g g' C) as M.
  destruct C as [[_ ->]|[L [before [K ->]]]].
  - apply GzipDirectFacts.gz_runU_same55; [lia|exact B].
  - destruct (before_look g L) as [MR H].
    pose proof (GzipDirectFacts.rhinv_have_le55 _ (R (eq_trans M MR))) as [have _].
    exact (GzipDirectFacts.gz_runU_look55 steps g before S B H K (proj2 have)).
Qed.
