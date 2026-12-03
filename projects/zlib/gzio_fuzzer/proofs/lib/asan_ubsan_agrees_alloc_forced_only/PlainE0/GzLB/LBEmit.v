(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma emit_out_LS : forall X l, mspecLS LBUDGET (QIp X) (emit_out l) (fun _ => QIp X).
Proof.
  intros X l. unfold emit_out, QIp, QIg.
  apply (mspecLS_lift LBUDGET (emit_model l) (QI (map gpz X) Pstat_g) (fun _ => QI (map gpz X) Pstat_g)).
  unfold emit_model.
  destruct (list_eq_dec _ _ _); [| destruct (list_eq_dec _ _ _); [| apply mspecLS_munr]].
  all: apply mspecL_LS; apply (stdout_vprintf_L ps_so set_so_ps LBUDGET (QI (map gpz X) Pstat_g));
    [ intros s mo v H; exact (QI_set_so _ _ _ _ v H)
    | apply (writev_L LBUDGET _ (QI_live _ _))
    | apply (ioctl_L LBUDGET _ (QI_live _ _)) ].
Qed.

End WithCeiling.
