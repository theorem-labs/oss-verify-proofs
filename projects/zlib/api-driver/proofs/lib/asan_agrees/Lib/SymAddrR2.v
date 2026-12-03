(* SPDX-License-Identifier: MIT *)
(* [symaddr e] is the address e names (a symbol of SymR2P / SymR2U plus an offset), written as the numeral
   itself, so a proof sees the same term a hand-written numeral gave. The expected type picks the form:
   a [bv n] gets the bit-vector literal form, an [N] its N numeral, anything else a Z. Rocq refuses
   ltac:(...) in a match pattern. The form of SymAddr.v of projects/libreac/fuzz_pcap/proofs/lib. *)
From Stdlib Require Import ZArith NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.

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

(* [symaddr_as e T]: the same numeral, its form chosen by the type T written at the use (for a cast
   such as (_ : word), where the expected type is not known yet when the tactic runs). *)
Ltac symaddr_at e T :=
  let v := eval vm_compute in (e)%Z in
  let T := eval hnf in T in
  lazymatch T with
  | bv ?n => exact (@BV n v (I <: BvWf n v))
  | N => let w := eval vm_compute in (Z.to_N v) in exact w
  | _ => exact v
  end.

Abbreviation symaddr_as e T := (ltac:(symaddr_at e T)) (only parsing).
