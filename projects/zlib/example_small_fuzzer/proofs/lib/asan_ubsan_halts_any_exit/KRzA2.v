(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay KRzUD KRzA1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Step.

Ltac2 sadd_with (old : constr) (snew : constr) (c : constr) : constr :=
  let heads := [constr:(Z.add);
                constr:(OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.unsigned_Z_to_bv_add);
                constr:(OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.unsigned_Z_to_bv_add_r)] in
  let rec is_head (hs : constr list) (f : constr) : bool :=
    match hs with
    | [] => false
    | h :: t => if Constr.equal f h then true else is_head t f
    end in
  let fix_arg (a : constr) : constr := if Constr.equal a old then snew else a in
  let rec go (c : constr) : constr :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        let f2 := go f in
        let args2 := Array.map go args in
        if is_head heads f
        then Constr.Unsafe.make (Constr.Unsafe.App f2 (Array.map fix_arg args2))
        else Constr.Unsafe.make (Constr.Unsafe.App f2 args2)
    | Constr.Unsafe.Lambda b body => Constr.Unsafe.make (Constr.Unsafe.Lambda (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go body))
    | Constr.Unsafe.Prod b body => Constr.Unsafe.make (Constr.Unsafe.Prod (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go body))
    | Constr.Unsafe.LetIn b v body => Constr.Unsafe.make (Constr.Unsafe.LetIn (Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) (go v) (go body))
    | Constr.Unsafe.Cast x k t => Constr.Unsafe.make (Constr.Unsafe.Cast (go x) k (go t))
    | Constr.Unsafe.Case ci (rt, rel) iv scr bl => Constr.Unsafe.make (Constr.Unsafe.Case ci (go rt, rel) iv (go scr) (Array.map go bl))
    | Constr.Unsafe.Fix idx i tl bl => Constr.Unsafe.make (Constr.Unsafe.Fix idx i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) tl) (Array.map go bl))
    | Constr.Unsafe.CoFix i tl bl => Constr.Unsafe.make (Constr.Unsafe.CoFix i (Array.map (fun b => Binder.unsafe_make (Binder.name b) (Binder.relevance b) (go (Binder.type b))) tl) (Array.map go bl))
    | _ => c
    end in
  go c.

Ltac2 kr_run_zs (old : constr) (snew : constr) (ps : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  let pairs := List.flat_map KRzA1.expand ps in
  let tr := fun (c : constr) => KRzUD.zrep_with pairs (sadd_with old snew c) in
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  Std.exact_no_check (tr c);
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (tr b))) (ph.(contents)).


Ltac2 zp_decode (ps : (constr * constr) list) (secs : ident list) (s : string) : constr :=
  KRzUD.zrep_with (List.flat_map KRzA1.expand ps) (KReplay.decode secs s).
