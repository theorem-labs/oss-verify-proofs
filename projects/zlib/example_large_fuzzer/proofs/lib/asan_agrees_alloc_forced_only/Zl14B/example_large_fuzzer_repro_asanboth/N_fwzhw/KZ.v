(* SPDX-License-Identifier: MIT *)
(* helper: KReplay runner that rewrites one stale numeral in the decoded term *)
From Stdlib Require Import ZArith.
From Ltac2 Require Import Ltac2 Constr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 rec kr_zsub (src : constr) (dst : constr) (c : constr) : constr :=
  if Constr.equal c src then dst else Constr.Unsafe.map (fun x => kr_zsub src dst x) c.

Ltac2 kr_zfix_run (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let c := kr_zsub constr:(814564%Z) constr:(817016%Z) c in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (kr_zsub constr:(814564%Z) constr:(817016%Z) b))) (ph.(contents)).

