(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from KReplay.v of this library; its runner run_rr copies the body of KReplay.run1. *)
From Ltac2 Require Import Ltac2 Constr.
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.

Ltac2 rec pos_to_int (p : constr) : int option :=
  match Constr.Unsafe.kind p with
  | Constr.Unsafe.App f args =>
      if Int.equal (Array.length args) 1 then
        if Constr.equal f constr:(xI) then
          match pos_to_int (Array.get args 0) with
          | Some n => if Int.lt n 1073741824 then Some (Int.add (Int.mul 2 n) 1) else None
          | None => None
          end
        else if Constr.equal f constr:(xO) then
          match pos_to_int (Array.get args 0) with
          | Some n => if Int.lt n 1073741824 then Some (Int.mul 2 n) else None
          | None => None
          end
        else None
      else None
  | _ => if Constr.equal p constr:(xH) then Some 1 else None
  end.

Ltac2 rec int_to_pos (n : int) : constr :=
  if Int.le n 1 then constr:(xH)
  else
    let q := int_to_pos (Int.asr n 1) in
    if Int.equal (Int.land n 1) 1
    then Constr.Unsafe.make (Constr.Unsafe.App constr:(xI) (Array.make 1 q))
    else Constr.Unsafe.make (Constr.Unsafe.App constr:(xO) (Array.make 1 q)).

Ltac2 rec shift_of (rs : (int * int * int) list) (v : int) : int option :=
  match rs with
  | [] => None
  | r :: rest =>
      let (lo, hi, d) := r in
      if Int.le lo v then (if Int.lt v hi then Some (Int.add v d) else shift_of rest v) else shift_of rest v
  end.

Ltac2 lit_pos (rs : (int * int * int) list) (p : constr) : constr option option :=
  match pos_to_int p with
  | Some v =>
      match shift_of rs v with
      | Some w => if Int.le 1 w then (if Int.equal w v then Some None else Some (Some (int_to_pos w))) else Some None
      | None => Some None
      end
  | None => None
  end.

Ltac2 rec any_ch (a : (constr * bool) array) (i : int) : bool :=
  if Int.le (Array.length a) i then false
  else (let (_, b) := Array.get a i in if b then true else any_ch a (Int.add i 1)).

Ltac2 fst_c (p : constr * bool) : constr := let (c, _) := p in c.

Ltac2 zrr (rs : (int * int * int) list) (pairs : (constr * constr) list) (c : constr) : constr :=
  let rec lk (ps : (constr * constr) list) (c : constr) : constr option :=
    match ps with
    | [] => None
    | p :: rest => let (n, r) := p in if Constr.equal c n then Some r else lk rest c
    end in
  let zpos := constr:(Zpos) in
  let npos := constr:(Npos) in
  let xi := constr:(xI) in
  let xo := constr:(xO) in
  let rec gob (b : binder) : binder * bool :=
    let (t, ch) := go (Binder.type b) in
    if ch then (Binder.unsafe_make (Binder.name b) (Binder.relevance b) t, true) else (b, false)
  with go (c : constr) : constr * bool :=
    match lk pairs c with
    | Some r => (r, true)
    | None =>
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f args =>
        let lit :=
          if Int.equal (Array.length args) 1 then
            if (if Constr.equal f zpos then true else Constr.equal f npos) then
              match lit_pos rs (Array.get args 0) with
              | Some (Some q) => Some (Some (Constr.Unsafe.make (Constr.Unsafe.App f (Array.make 1 q))))
              | Some None => Some None
              | None => None
              end
            else if (if Constr.equal f xi then true else Constr.equal f xo) then lit_pos rs c
            else None
          else None in
        match lit with
        | Some (Some q) => (q, true)
        | Some None => (c, false)
        | None =>
            let (f2, cf) := go f in
            let a2 := Array.map go args in
            if (if cf then true else any_ch a2 0)
            then (Constr.Unsafe.make (Constr.Unsafe.App f2 (Array.map fst_c a2)), true)
            else (c, false)
        end
    | Constr.Unsafe.Lambda b body =>
        let (b2, cb) := gob b in let (y, cy) := go body in
        if (if cb then true else cy) then (Constr.Unsafe.make (Constr.Unsafe.Lambda b2 y), true) else (c, false)
    | Constr.Unsafe.Prod b body =>
        let (b2, cb) := gob b in let (y, cy) := go body in
        if (if cb then true else cy) then (Constr.Unsafe.make (Constr.Unsafe.Prod b2 y), true) else (c, false)
    | Constr.Unsafe.LetIn b v body =>
        let (b2, cb) := gob b in let (v2, cv) := go v in let (y, cy) := go body in
        if (if cb then true else (if cv then true else cy)) then (Constr.Unsafe.make (Constr.Unsafe.LetIn b2 v2 y), true) else (c, false)
    | Constr.Unsafe.Cast x k t =>
        let (x2, cx) := go x in let (t2, ct) := go t in
        if (if cx then true else ct) then (Constr.Unsafe.make (Constr.Unsafe.Cast x2 k t2), true) else (c, false)
    | Constr.Unsafe.Case ci (rt, rel) iv scr bl =>
        let (rt2, crt) := go rt in let (s2, cs) := go scr in let b2 := Array.map go bl in
        if (if crt then true else (if cs then true else any_ch b2 0))
        then (Constr.Unsafe.make (Constr.Unsafe.Case ci (rt2, rel) iv s2 (Array.map fst_c b2)), true)
        else (c, false)
    | Constr.Unsafe.Fix idx i tl bl =>
        let t2 := Array.map gob tl in let b2 := Array.map go bl in
        let ct := Array.map (fun p => let (b, ch) := p in (Binder.type b, ch)) t2 in
        if (if any_ch ct 0 then true else any_ch b2 0)
        then (Constr.Unsafe.make (Constr.Unsafe.Fix idx i (Array.map (fun p => let (b, _) := p in b) t2) (Array.map fst_c b2)), true)
        else (c, false)
    | Constr.Unsafe.CoFix i tl bl =>
        let t2 := Array.map gob tl in let b2 := Array.map go bl in
        let ct := Array.map (fun p => let (b, ch) := p in (Binder.type b, ch)) t2 in
        if (if any_ch ct 0 then true else any_ch b2 0)
        then (Constr.Unsafe.make (Constr.Unsafe.CoFix i (Array.map (fun p => let (b, _) := p in b) t2) (Array.map fst_c b2)), true)
        else (c, false)
    | _ => (c, false)
    end
    end in
  fst_c (go c).

Ltac2 run_rr (rs : (int * int * int) list) (pairs : (constr * constr) list) (tab : string) (secs : string list) (s : string) : unit :=
  KReplay.kr_revert ();
  let ph := { contents := [] } in
  let c := KReplay.decode_ph (Some ph) tab (KReplay.kr_secs secs) s in
  let c := zrr rs pairs c in
  Std.exact_no_check c;
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check (zrr rs pairs b))) (ph.(contents)).
