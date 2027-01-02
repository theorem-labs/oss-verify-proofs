(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: changed HS_201; added T201_f, T201_t; taken in part from projects/jsoncons/fuzz_json_cursor/proofs/lib/Pm8HSK_201.v, lines 5-8, 13-19. *)
(* Modified by Theorem Labs, 2026-12: the tables of the run with CONFIG_RSEQ flag 1, cut from lib/Pm4HSK_201.v, lib/Pm4HSK_202.v and lib/Pm4HSK_1.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147, each from one run of collK. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.jsoncons.fuzz_json_encoder.images Require Import Asan.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK Pm4DefsK Pm4PlanK.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* The start-up runs with CONFIG_RSEQ flag 1, one after the other: root -> 201 -> 202 -> the main table. Each run
   starts from the state that the run before it hands off. R*: what the run gives; T*: its hand-off table; S*: the
   shape of its plan. Computed by Rocq from Pm4PlanK's plans: the stored body is the normal form [Eval vm_compute]
   produced. Pm4CertK_root.v, Pm4CertK_201.v and Pm4CertK_202_1.v check each table with [check]. *)
Definition Rroot_t : cres * list (nat * acs) := Eval vm_compute in collK 1 (asan0_init 1) planK_root.
Definition T201_t : list (nat * acs) := Eval vm_compute in snd Rroot_t.
Definition Sroot_t : shape := Eval vm_compute in shape_of (fst Rroot_t).
Definition R201_t : cres * list (nat * acs) := Eval vm_compute in collK 1 (tget T201_t 201) planK_201.
Definition T202_t : list (nat * acs) := Eval vm_compute in snd R201_t.
Definition S201_t : shape := Eval vm_compute in shape_of (fst R201_t).
Definition R202_t : cres * list (nat * acs) := Eval vm_compute in collK 1 (tget T202_t 202) planK_202.
Definition TM_t : list (nat * acs) := Eval vm_compute in snd R202_t.
Definition S202_t : shape := Eval vm_compute in shape_of (fst R202_t).
