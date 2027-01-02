(** * MgEq.MgNoExit — S9's NOEXIT: one minigzip call issues no exit (       , 2026-11-03; MgEq/MgPDHarness's
      premise, gzio's GzM/MNoExit)

    [noexit_mg]: MgPDHarness's [noexit] of [mg_fuzz_one] at the plain record [gr_opsMg], every input and start state.
    The count is MgR/ECnt / ECntMg:        's H_ROOM walk (MgR/OCnt / OCntMg) generated with [NExit] in place of the
    opens ([                         ]), so the whole call has at most 0 exit nodes on any branch ([ec_mg_fuzz_one]);
    [noexit_of_ecnt] reads that as [noexit].  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgR Require Import ECnt ECntMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgPDHarness.

(** A tree with at most 0 exit nodes on every branch has none. *)
Lemma noexit_of_ecnt : forall {R} (t : itree node R), ecnt t 0 -> noexit t.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros H; cbn [ecnt noexit] in *.
  - exact I.
  - revert H. destruct (is_exitb n) eqn:E; intros H; [contradiction|]. split.
    + destruct n; cbn [is_exitb] in E; try discriminate E; exact I.
    + intros rsp. apply IH. exact (H rsp).
  - intros bs. apply IH. exact (H bs).
Qed.

(** NOEXIT at the plain record. *)
Theorem noexit_mg : forall {CE__ : Ceiling} (vsnprintf : list Z -> list gz_arg -> option (list Z)) gfuel d s,
  noexit (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d s).
Proof.
  intros CE__ vsnprintf gfuel d s. apply noexit_of_ecnt.
  exact (ec_mg_fuzz_one (gr_opsMg vsnprintf) (egok_grMg vsnprintf) gfuel gm_strerrorW d s).
Qed.
