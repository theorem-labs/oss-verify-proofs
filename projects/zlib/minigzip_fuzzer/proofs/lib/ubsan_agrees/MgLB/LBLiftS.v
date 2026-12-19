(** * MgLB.LBLiftS — the two lift rules of MgLB/LBLogicS through GzInst/GzSt's [lift], moved here verbatim
    (         h1, 2026-11-24) so that LBLogicS does not import GzSt. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LBLogicS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Lift.
Context {CE__ : Ceiling}.
Variable B : Z.

(** A [PState] spec is a [GSt] spec of its lift (the ghost is untouched), in either logic. *)
Lemma mspecL_lift : forall {A} (c : M PState A) (P : assn PState) (Q : A -> assn PState),
  mspecL B P c Q -> mspecL B (fun s mo => P (gs_p s) mo) (lift c) (fun a s mo => Q a (gs_p s) mo).
Proof.
  intros A c P Q H s mo HP. unfold lift. apply etwl_ebind.
  eapply etwl_mono; [exact (H (gs_p s) mo HP)|]. intros [a p] mo1 HQ. cbn in HQ |- *. exact HQ.
Qed.

Lemma mspecLS_lift : forall {A} (c : M PState A) (P : assn PState) (Q : A -> assn PState),
  mspecLS B P c Q -> mspecLS B (fun s mo => P (gs_p s) mo) (lift c) (fun a s mo => Q a (gs_p s) mo).
Proof.
  intros A c P Q H s mo HP. unfold lift. apply etwlS_ebind.
  eapply etwlS_mono; [exact (H (gs_p s) mo HP)|]. intros [a p] mo1 HQ. cbn in HQ |- *. exact HQ.
Qed.

End Lift.
