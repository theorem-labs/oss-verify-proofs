(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM05.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/libdiginet/fuzz_codec/proofs/lib/Reusable/YM05.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 c7a12c5aadac1e15923fe72c8cb3a1a006847e063c67c85ff206c0aa359e870b;
   its module paths are those of the shared proof library. *)
(* Modified by Theorem Labs, 2026-12: made from common/Reusable/YM05.v,
   SHA-256 82c150c0a53d6e24db66c903d72c94ee4f4b748fc204d51f18d375cc248ef7bb;
   lf_lia_div repeats the lia of that file, and lf_lia_nodiv, lf_lia_fast and the comment below are new. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
From Stdlib Require Import ZArith Lia Zify.
From OSSVerify.Common.Reusable Require YM03 YM05.
(* Three forms of lia for proofs with a long context. They stand in a file of their own, so that no file changes that
   loads YM05.v and does not want them. This file redefines no tactic itself, but it loads YM05.v and
   YM03.v: a file that has not loaded them before gets the lia, the nia and the solve_BvWf of YM05.v and the tauto of
   YM03.v with it.
   lia first turns the goal and every hypothesis into equations and comparisons of integers; the standard library calls
   this zify. One step of zify adds, for every quotient and every remainder that stands anywhere in the context, the
   equations and bounds that define it. With a hundred facts in the context, many of them with terms such as x / 8 or
   x mod 16, this step takes most of lia's time, and few goals need what it adds.
   - lf_lia_nodiv is lia without that step. Only lf_lia_fast uses it.
   - lf_lia_fast tries without that step first and calls the whole lia when this fails. A file takes it with
     Local Ltac Lia.lia ::= YM05_fast.lf_lia_fast.  It is not the lia of all files: it can use other hypotheses, so a
     lemma of a section could lose or gain an argument.
   - lf_lia_div is the lia of YM05.v under a name. A file goes back to it with
     Local Ltac Lia.lia ::= YM05_fast.lf_lia_div.  before a lemma that must keep its hypotheses.
   lf_lia_nodiv, and so lf_lia_fast too, names inner steps of the standard library's zify (zify_elim_let, zify_op,
   zify_iter_specs, zify_saturate). A new Rocq version can rename them; then these names must change as well. *)
Ltac lf_lia_nodiv := intros; Zify.zify_pre_hook; zify_elim_let; zify_op; zify_iter_specs; zify_saturate;
Zify.zify_post_hook; xlia zchecker.
Ltac lf_lia_fast :=
first [ solve [ YM05.rc_inst;
                first [ solve [YM03.lf_prune0; lf_lia_nodiv] | solve [YM03.lf_prune1; lf_lia_nodiv] | lf_lia_nodiv
                      | solve [YM03.lf_prune1; YM03.lf_lia_orig] | YM03.lf_lia_orig ] ]
      | (match goal with |- context [@YM05.alloc_ceiling ?e] => is_evar e end); YM03.lf_lia_orig ].
Ltac lf_lia_div :=
YM05.rc_inst;
tryif YM03.lf_arith_goal
then first [ solve [YM03.lf_prune0; YM03.lf_lia_orig] | solve [YM03.lf_prune1; YM03.lf_lia_orig] | YM03.lf_lia_orig ]
else first [ solve [YM03.lf_prune0; YM03.lf_lia_orig] | YM03.lf_lia_orig ].
