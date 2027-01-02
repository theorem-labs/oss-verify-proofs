(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM05.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: three tactics are added, with a comment: lf_lia_nodiv and lf_lia_fast, which try
   lia without the equations of quotients and remainders, and lf_lia_div, this library's own lia under a name. *)
(* Modified by Theorem Labs, 2026-12: the class RunCeil, its lemmas, rc_inst, the tactics for BvWf and lf_lia_fast are
   taken from common/Reusable/YM05.v and YM05_fast.v; this file keeps its lia and its nia, which try the plain procedure
   last. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Common.Reusable Require Import YM03.
From OSSVerify.Common.Reusable Require Export YM05.
From OSSVerify.Common.Reusable Require YM05_fast.
(* Everything but lia and nia is common/Reusable/YM05.v's. *)
(* c-frame 2026-10-27: the last branch runs WITHOUT rc_inst, so a goal that rc_inst's
   instantiation of an [alloc_ceiling] evar makes unprovable still gets the plain
   decision procedure.  Tactic failure undoes rc_inst's unification, so this only adds
   successes (r-decbox: LLVMFuzzerTestOneInput_end.v:34 'No applicable tactic'). *)
Ltac lf_lia_div := first [ solve [ YM05_fast.lf_lia_div ] | lf_lia_orig ].
Ltac Lia.lia ::= lf_lia_div.
Ltac Lia.nia ::=
first [ solve [ rc_inst;
                tryif lf_arith_goal
                then first [ solve [lf_prune0; lf_nia_orig] | solve [lf_prune1; lf_nia_orig] | lf_nia_orig ]
                else first [ solve [lf_prune0; lf_nia_orig] | lf_nia_orig ] ]
      | lf_nia_orig ].
(* The faster lia of common/Reusable/YM05_fast.v; its comment says what it does. *)
Ltac lf_lia_fast := YM05_fast.lf_lia_fast.
