(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: zt_ins from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Tac.v line 810, flia and word_eq_tac from projects/msgpack-c/unpack_pack_fuzzer/proofs/lib/Lib/ZBridge.v lines 81 and 450, and the first alternative of lia from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/LiaTuning.v lines 201-202, at theorem-labs/oss-verify-proofs@07c9dc0b0c67, as the named tactics pgzbw_zt_ins (with a guard tactic, its first argument, run before the first two alternatives of its inside test), pgzbw_flia (with its linear-arithmetic call as an argument), pgzbw_weq and pgzbw_lia_p; module paths changed. *)

From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Tac LiaTuning.

Ltac pgzbw_lia_p :=
  zify_prune; first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ].
Ltac pgzbw_flia t := first [ assumption | slim; t | t ].
Ltac pgzbw_weq :=
  first [ exact eq_refl
        | f_equal; lia
        | apply Z_to_bv_eqm; Z.div_mod_to_equations; lia
        | apply bv_eq; rewrite ?Z_to_bv_unsigned; cbn; lia ].
Ltac pgzbw_zt_ins g Wq A sT k kfail :=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ g; lia | g; simpl_sizes; slia | cbn [inside]; simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.
