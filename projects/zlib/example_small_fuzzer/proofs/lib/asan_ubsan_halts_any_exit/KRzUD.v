(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: index the relocation pairs while retaining exact, first-match substitution. *)

From Ltac2 Require FMap FSet.
From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.

(* A proof can use hundreds of relocations. Index the positive literals
   once per replay. A collision still needs an exact match. *)
Ltac2 zrep_index (pairs : (constr * constr) list) :=
  let xo := constr:(xO) in
  let xi := constr:(xI) in
  let xh := constr:(xH) in
  let zp := constr:(Z.pos) in
  let np := constr:(N.pos) in
  let rec key c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Cast x _ _ => key x
    | Constr.Unsafe.App f args =>
        if Int.equal (Array.length args) 1 then
          if Constr.equal f xo then Int.mul 2 (key (Array.get args 0))
          else if Constr.equal f xi then Int.add 1 (Int.mul 2 (key (Array.get args 0)))
          else if Constr.equal f zp then key (Array.get args 0)
          else if Constr.equal f np then key (Array.get args 0)
          else 0
        else 0
    | _ => if Constr.equal c xh then 1 else 0
    end in
  let get m i := match FMap.find_opt i m with Some l => l | None => [] end in
  let rec index m ps :=
    match ps with
    | [] => m
    | h :: t =>
        let (a, _) := h in
        let i := key a in
        index (FMap.add i (h :: get m i) m) t
    end in
  let candidates :=
    if Int.le (List.length pairs) 8 then (fun _ => pairs)
    else
      let table := index (FMap.empty FSet.Tags.int_tag) (List.rev pairs) in
      fun c => get table (key c) in
  let rec lk (ps : (constr * constr) list) (c : constr) : constr option :=
    match ps with
    | [] => None
    | p :: rest => let (n, r) := p in if Constr.equal c n then Some r else lk rest c
    end in
  let rec go (c : constr) : constr :=
    match lk (candidates c) c with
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
  go.

Ltac2 zrep_with (pairs : (constr * constr) list) (c : constr) : constr :=
  zrep_index pairs c.

Ltac2 run_rw (pairs : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let relocate := zrep_index pairs in
  let c := relocate c in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (relocate b))) (ph.(contents)).

Ltac2 pairs_d () : (constr * constr) list :=
  [(constr:(5952%Z), constr:(5968%Z)); (constr:(5952%positive), constr:(5968%positive)); (constr:(5952%N), constr:(5968%N))].
Ltac2 pairs_i () : (constr * constr) list :=
  [(constr:(7160%Z), constr:(7176%Z)); (constr:(7160%positive), constr:(7176%positive)); (constr:(7160%N), constr:(7176%N))].

Ltac2 kr_run_zd (tab : string) (secs : string list) (s : string) : unit := run_rw (pairs_d ()) tab secs s.
Ltac2 kr_run_zi (tab : string) (secs : string list) (s : string) : unit := run_rw (pairs_i ()) tab secs s.
