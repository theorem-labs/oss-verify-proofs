(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: lemmas added for the revision. *)
(* Modified by Theorem Labs, 2026-12: taken from AsStartupCert1.v of this folder: the shape for CONFIG_RSEQ value 1 and its certificate, unchanged. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.boost_json.fuzz_parse.lib Require Top0Gc4.
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.boost_json.fuzz_parse.lib Require Import AxSymExec3 AsanPlanCore AsanPlan AsHSTab
  AsStartupPlan AsImages AsPlanImages AsStartup AsanPlanF AsPlanRegen AsStartupHS1.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache.

(* LPS 727298f3, design 1: the renumbered root plan, for CONFIG_RSEQ value 1 against that
   value's computed hand-off table; the result shape is computed, then checked hole-only. *)
Definition startup_shape_r1 : shape := Eval vm_compute in
  match root_check 1 HS1_asan_r1 with COk s => s | CErr _ _ _ => SHole 999 end.
Lemma startup_shape_holes_r1 : holes_only startup_shape_r1 = true.
Proof. vm_compute. reflexivity. Qed.

From Ltac2 Require Import Ltac2 Constr Std Control.
Ltac2 cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).

Lemma startup_cert_r1 :
  check ASEGS (mk_itab_ranges ASEGS startup_plan_xranges) ASAN_H NX0 AsanInit.LIMIT XN0 XE0 XB0 HS1_asan_r1
    CERT_KC0 CERT_BFUEL CERT_FUEL None (hinit 1) startup_plan_k = COk startup_shape_r1.
Proof. apply FC.check_of_f. cert_refl constr:(COk startup_shape_r1). Qed.
