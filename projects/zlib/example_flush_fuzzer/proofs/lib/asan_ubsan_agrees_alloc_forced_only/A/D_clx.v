(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 24 lemmas that no proof uses are taken out; comments that say nothing about the
   proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CLXT.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Notation CLX := (CLX OUT_rep ERR_rep XENV LIB).

Definition CLX_FP (x : Z) : Prop := in_ranges IO_FP x \/ in_ranges XENV_FP x \/ in_ranges LIB_FP x \/ drv_cell x.

End CLXT.

Lemma CLX_io_ssp : forall (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep XENV LIB : mem -> Prop) so m,
  CLX OUT_rep ERR_rep XENV LIB so m -> drv_consts m -> io_ssp m.
Proof. intros OUT_rep ERR_rep XENV LIB so m (_ & _ & _ & _ & (g & G) & _) DC. exact (drv_ssp m g DC G). Qed.

Ltac io_ssp_tac AFD :=
  lazymatch goal with
  | |- io_ssp ?mm =>
      first [ assumption
            | match goal with H : ssp_cells mm |- _ => exact H end
            | match goal with H : CLX _ _ _ _ _ mm |- _ =>
                match goal with HA : ART _ _ mm |- _ => exact (CLX_io_ssp _ _ _ _ _ mm H (AFD _ mm HA)) end end
            | match goal with G : ro_cells asegs mm SSP_GUARD [C8 ?g] |- _ =>
                match goal with HA : ART _ _ mm |- _ => exact (drv_ssp mm g (AFD _ mm HA) G) end end ]
  end.
