(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Tac.v lines 810-818 (zt_ins) and projects/msgpack-c/unpack_pack_fuzzer/proofs/lib/Lib/ZBridge.v line 81 (flia) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: zt_ins_g1 is zt_ins with the three alternatives of its inside test reordered (the cbn [inside] one first); flia_g1 is flia with the sp_lin guard before its two linear-arithmetic alternatives, which are swapped; sp_lin is new. *)

From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Tac.

Ltac sp_lin :=
  lazymatch goal with
  | |- context [Z.shiftl _ _] => fail
  | |- context [bv_swrap _ _] => fail
  | _ => idtac
  end.
Ltac flia_g1 := first [ assumption | sp_lin; first [ lia | slim; lia ] ].
Ltac zt_ins_g1 Wq A sT k kfail :=
  lazymatch goal with
  | I : zins Wq A sT |- _ => k I
  | _ : znot (zins Wq A sT) |- _ => kfail
  | _ => let I := fresh "zhI" in
         tryif assert (I : zins Wq A sT) by (unfold zins; first [ cbn [inside]; simpl_sizes; slia | lia | simpl_sizes; slia ])
         then (zh_settle I; k I)
         else (let N := fresh "zhN" in assert (N : znot (zins Wq A sT)) by exact I; zh_settle N; kfail)
  end.
