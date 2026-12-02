(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from KReplay.v of this library; its runner run_rw copies the body of KReplay.run1. *)
From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.

Ltac2 zrep_with (pairs : (constr * constr) list) (c : constr) : constr :=
  let rec lk (ps : (constr * constr) list) (c : constr) : constr option :=
    match ps with
    | [] => None
    | p :: rest => let (n, r) := p in if Constr.equal c n then Some r else lk rest c
    end in
  let rec go (c : constr) : constr :=
    match lk pairs c with
    | Some r => r
    | None =>
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args => Constr.Unsafe.make (Constr.Unsafe.App (go f) (Array.map go args))
    | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Lambda (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go body))
    | Constr.Unsafe.Prod b body => Constr.Unsafe.make (Constr.Unsafe.Prod (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go body))
    | Constr.Unsafe.LetIn b v body => Constr.Unsafe.make (Constr.Unsafe.LetIn (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go v) (go body))
    | Constr.Unsafe.Cast x k t => Constr.Unsafe.make (Constr.Unsafe.Cast (go x) k (go t))
    | Constr.Unsafe.Case ci (rt, rel) iv scr bl => Constr.Unsafe.make (Constr.Unsafe.Case ci (go rt, rel) iv (go scr) (Array.map go bl))
    | Constr.Unsafe.Fix idx i tl bl => Constr.Unsafe.make (Constr.Unsafe.Fix idx i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) tl) (Array.map go bl))
    | Constr.Unsafe.CoFix i tl bl => Constr.Unsafe.make (Constr.Unsafe.CoFix i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) tl) (Array.map go bl))
    | _ => c
    end
    end in
  go c.

Ltac2 run_rw (pairs : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let c := zrep_with pairs c in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (zrep_with pairs b))) (ph.(contents)).

Ltac2 pairs_d () : (constr * constr) list :=
  [(constr:(5952%Z), constr:(5968%Z)); (constr:(5952%positive), constr:(5968%positive)); (constr:(5952%N), constr:(5968%N))].
Ltac2 pairs_i () : (constr * constr) list :=
  [(constr:(7160%Z), constr:(7176%Z)); (constr:(7160%positive), constr:(7176%positive)); (constr:(7160%N), constr:(7176%N))].

Ltac2 kr_run_zd (tab : string) (secs : string list) (s : string) : unit := run_rw (pairs_d ()) tab secs s.
Ltac2 kr_run_zi (tab : string) (secs : string list) (s : string) : unit := run_rw (pairs_i ()) tab secs s.
