(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout Vdso.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import Unforced LB_Logic.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MDriverMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import PDNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBDrv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** [node_noerr] and [no_enomemG] are the same fact. *)
Lemma tsafe_noerr_G : forall {R} (t : itree node R) mo, tsafe nstep node_noerr t mo -> tsafe nstep no_enomemG t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo H; cbn in *; [exact I| |].
  - destruct H as [Hn H]. split; [exact Hn|]. intros rsp mo' evs Hst. apply IH. exact (H rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.


Lemma lim_shipped_ok : KLIM + SMALLREQ <= ShippedBudgets.lim_source.
Proof. unfold ShippedBudgets.lim_source, source_alloc_limit, KLIM, SMALLREQ. lia. Qed.

Section Row.
Context {CE__ : Ceiling}.
Variable rstage : Z.
Variable run : Z -> list Z -> Monad.M GSt Z.
Hypothesis Hrun : run_LS_stmt run.

Theorem prog_run_no_enomemG : forall segs pc ph lim en inp,
  segs_ok segs -> KLIM + SMALLREQ <= lim ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  tsafe nstep nsafe (prog_run rstage run segs mo (in_argv inp)) mo ->
  tsafe nstep no_enomemG (prog_run rstage run segs mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hlim Hve Hvi Htop mo Hs.
  apply tsafe_noerr_G. exact (prog_run_noerr rstage run Hrun segs pc ph lim en inp Hsegs Hlim Hve Hvi Htop Hs).
Qed.

End Row.
