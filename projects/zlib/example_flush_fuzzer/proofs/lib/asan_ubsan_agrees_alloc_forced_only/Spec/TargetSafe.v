(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 17 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio ZApi ZHarness ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Section Leak.
Context {St ptr : Type}.
Variable own : list ptr -> assn St.
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.

Definition lown (X : list ptr) : assn St := fun s mo => exists Y, own (Y ++ X) s mo.

Lemma lown_of_own : forall X s mo, own X s mo -> lown X s mo.
Proof. intros X s mo H. exists []. exact H. Qed.

Lemma lown_perm : forall X Y s mo, Permutation X Y -> lown X s mo -> lown Y s mo.
Proof. intros X Y s mo HP [L H]. exists L. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

Lemma lown_leak : forall L X s mo, lown (L ++ X) s mo -> lown X s mo.
Proof. intros L X s mo [Y H]. exists (Y ++ L). rewrite <- app_assoc. exact H. Qed.
Lemma lown_leak1 : forall p X s mo, lown (p :: X) s mo -> lown X s mo.
Proof. intros p X. apply (lown_leak [p]). Qed.

End Leak.

Section TargetSafe.
Context {St ptr : Type}.
Variable za : zapiC.
Hypothesis ZOK : zapiC_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.

Variable own : list ptr -> assn St.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspec (own X) (raw_malloc n)
        (fun r s mo => match r with Some p => own (p :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p, mspec (own (p :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hleak : forall p X s mo, own (p :: X) s mo -> own X s mo.
Hypothesis Herr : forall X bs, zlength bs <= INTERNAL_BUFSIZ ->
  mspec (own X) (stderr_fprintf (St:=St) [bs]) (fun _ => own X).
Hypothesis Hfw : forall X bs, zlength bs <= INTERNAL_BUFSIZ ->
  mspec (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X, mspec (own X) (stdout_vprintf get_so set_so pieces_emit_0) (fun _ => own X).

Hypothesis Herrp : forall X ps, Forall (fun p => zlength p < 2^62) ps ->
  mspec (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X).
Hypothesis Hflush : forall X, mspec (own X) (stdout_exit_flush get_so set_so) (fun _ => own X).

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Let errp : list (list Z) -> Monad.M St unit := Target.err_pieces.
Let cbx : forall A : Type, Monad.M St A := Target.cb_exit get_so set_so.

Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].

Definition optl (p : option ptr) : list ptr := match p with Some q => [q] | None => [] end.

Definition blk5 (b : ptr * ptr * ptr * ptr * ptr) : list ptr :=
  let '(sp, wp, pp, hp, bp) := b in [bp; hp; pp; wp; sp].

End TargetSafe.
