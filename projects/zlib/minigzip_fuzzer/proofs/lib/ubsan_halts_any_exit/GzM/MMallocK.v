(** * GzM.MMallocK — the driver's malloc at a fixed ghost (         k1, #2049)

    GzM/MHarness's [h_malloc_k], word for word, in a text of its own.  Minigzip's harness pieces (MgP/MgHrun,
    MgHrunB, MgHrunM) take only this lemma of MHarness.  MHarness is gzio's harness: it opens and removes the
    RELATIVE name "           " ([GzH.GzioHarness.GZIO_NAME]), which the #2049 ghost keeps to [munr] (it resolves
    absolute names only: team-lead ruling (a), every gz-layer name of the minigzip harness is absolute).  With
    this text, MHarness (and with it MApiS, MLib, MOpen: no other importer) can leave minigzip's cones. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** The driver's malloc at a fixed ghost. *)
Lemma h_malloc_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (g_malloc n)
        (fun r s mo => match r with Some p => own_k (fst p :: X) F FS s mo | None => own_k X F FS s mo end).
Proof.
  intros X n F FS Hn. unfold g_malloc. eapply mspec_bind; [exact (g_raw_malloc_spec_k X n F FS Hn)|].
  intros [b|]; cbn beta iota.
  - unfold pick_z. eapply mspec_bind with (Q1 := fun _ s mo => own_k (b :: X) F FS s mo).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [[H _] _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

End WithCeiling.
