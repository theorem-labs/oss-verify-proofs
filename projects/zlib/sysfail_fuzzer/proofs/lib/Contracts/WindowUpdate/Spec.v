(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
Local Open Scope Z_scope.

Record request := input { initial : inflate_state; source : arr; stop : Z; count : Z }.

Definition valid q :=
  let s := initial q in
  0 <= is_wbits s <= 23 /\
  (is_wsize s = 0 \/ is_wsize s = 2 ^ is_wbits s) /\
  (0 <= is_wnext s /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s)) /\
  (0 <= is_whave s /\ (is_wsize s <> 0 -> is_whave s <= is_wsize s)) /\
  0 <= count q.

Definition model q := uw_core (initial q) (source q) (stop q) (count q).

(* After the allocation check the window is private. Output bytes are
   borrowed, and the caller recovers every frame outside the write set. *)
Definition updated q (install : inflate_state -> heap -> Prop) (writes : region) m n :=
  valid q /\ install (model q) n /\ Footprint.grows m n /\ Footprint.preserves writes m n.
