(* SPDX-License-Identifier: MIT *)
(* Copied from libreac/fuzz_pcap proofs/lib/SymAddr.v (symaddr only) for zlib/compress_roundtrip_full_fuzzer. *)
(* [symaddr e] is the address e names, a function, an object or a section of Symbols.v plus an offset, written as
   the numeral itself: [symaddr (Symbols.Plain.s_memcpy + 0x3c0)%Z] elaborates to 167984, the term the
   walks wrote by hand before.  So a proof sees the same term, and a rebuild that moves the function changes
   Symbols.v and not the proof.  The expected type picks the numeral's form: a [bv n] gets the form a bit vector
   literal elaborates to, an [N] its N numeral, anything else a Z.  Rocq refuses ltac:(...) in a match pattern: there,
   bind the address first ([let a := constr:(symaddr ...) in match ... with ... a ... end]). *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.zlib.compress_roundtrip_full_fuzzer Require Symbols.

Ltac symaddr_of e :=
  let v := eval vm_compute in (e)%Z in
  let T := lazymatch goal with |- ?T => T end in
  let T := eval hnf in T in
  lazymatch T with
  | bv ?n => exact (@BV n v (I <: BvWf n v))
  | N => let w := eval vm_compute in (Z.to_N v) in exact w
  | _ => exact v
  end.

Abbreviation symaddr e := (ltac:(symaddr_of e)) (only parsing).
