(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInflateSource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import
  InflFr6a GzipBoundaryCtxAU GzipBoundaryEntryAU GzipBoundaryArmsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipBoundaryLoopAU.
Local Open Scope Z_scope.

Module L := GzipBoundaryLoopAU.

Section Decoder.
Context {fx : FPState}.
Definition length_entry m :=
  forall v rng w regs mem, GzipInflateSource.view w -> ictxA v -> IAFP v rng ->
  is_mode (w_s w) = m -> ENTRYA_L7 v w regs mem -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
  exists regs' mem' pc', mstepsF s6a_segs rng (mkst regs (zw (pca_arm m)) mem s6a_rom)
    (mkst regs' (zw pc') mem' s6a_rom) /\ arm_postA v w mem (dispatch ivar_16 (ca_flush v) w) regs' mem' pc'
    /\ res_frameN v w mem (dispatch ivar_16 (ca_flush v) w) mem'.

Definition table_entry
    (entry : icvA -> iw -> bvmap 5 word -> (word -> option byte) -> Prop)
    m (hp : icvA -> footprint -> (word -> option byte) -> Prop) :=
  forall v rng w regs mem, GzipInflateSource.view w -> ictxA v -> IAFP v rng ->
  is_mode (w_s w) = m -> entry v w regs mem -> pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
  hp v rng mem -> exists regs' mem' pc', mstepsF s6a_segs rng (mkst regs (zw (pca_arm m)) mem s6a_rom)
    (mkst regs' (zw pc') mem' s6a_rom) /\ arm_postA v w mem (dispatch ivar_16 (ca_flush v) w) regs' mem' pc'
    /\ hp v rng mem'.

Definition with_frame := table_entry ENTRYA_W.
Definition at_dispatch := table_entry ENTRYA.
Definition native_arm := L.arm_with (fun _ w => GzipInflateSource.view w).
Definition native_loop := L.loop_with (fun _ w => GzipInflateSource.view w).

Lemma from_length hp m : length_entry m -> native_arm hp m.
Proof.
  intros run v rng w regs mem input _ _ _ ctx fp mode entries inv.
  destruct (run v rng w regs mem input ctx fp mode
    (ENTRYA_L7_of v w regs mem (ENTRYA_L_of v w regs mem entries)) inv) as (r & m' & pc & steps & post & _).
  exists r, m', pc. exact (conj steps post).
Qed.

Lemma from_table hp m : at_dispatch m hp -> native_arm hp m.
Proof.
  intros run v rng w regs mem input _ resource _ ctx fp mode entries inv.
  destruct (run v rng w regs mem input ctx fp mode entries inv resource) as (r & m' & pc & steps & post & _).
  exists r, m', pc. exact (conj steps post).
Qed.

Lemma from_frame m hp : with_frame m hp -> at_dispatch m hp.
Proof.
  intros run v rng w regs mem input ctx fp mode entries.
  exact (run v rng w regs mem input ctx fp mode (ENTRYA_W_of v w regs mem entries)).
Qed.

Theorem run_loop hp :
  (forall m, HEAD <= m <= SYNC -> native_arm hp m) -> native_loop hp.
Proof.
  intros arms. apply L.prove_loop; [|exact arms]. intros v w w' tag _ inv input step.
  exact (GzipInflateSource.continue _ _ _ _ _ _ _ _ _ inv input step).
Qed.
End Decoder.
