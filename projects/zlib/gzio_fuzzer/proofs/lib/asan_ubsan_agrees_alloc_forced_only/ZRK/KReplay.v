(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the vDSO; the recorded proofs' decoder reads a vvar miss as Unmodeled). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/pix_orient_fuzzer/proofs/lib/KReplay.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 165 of its 633 lines of code are new or changed and 219 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/ZRK/KReplay.v of this fuzz target; 1 of its 633 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: added the LZ decoder (Module LZ, lz_vm, run1z and run1z_chk) from lines 653-734 of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/KReplay.v at theorem-labs/oss-verify-proofs@73915302927f, with one new branch in LZ.step that reads "!!" as one literal '!' and the check LZ.escape_check, and a Require of PrimInt63 and PrimString. *)
From Corelib Require PrimInt63 PrimString.
From Ltac2 Require Import Ltac2 Constr.
From Ltac2 Require Pstring.
From Ltac2 Require Proj.
Import Constr.Unsafe.

(* the 128 values of one raw character, as an enumeration: [match] on it is one indexed jump *)
Ltac2 Type op := [ O0 | O1 | O2 | O3 | O4 | O5 | O6 | O7 | O8 | O9 | O10 | O11 | O12 | O13 | O14 | O15 | O16 | O17 | O18 | O19 | O20 | O21 | O22 | O23 | O24 | O25 | O26 | O27 | O28 | O29 | O30 | O31 | O32 | O33 | O34 | O35 | O36 | O37 | O38 | O39 | O40 | O41 | O42 | O43 | O44 | O45 | O46 | O47 | O48 | O49 | O50 | O51 | O52 | O53 | O54 | O55 | O56 | O57 | O58 | O59 | O60 | O61 | O62 | O63 | O64 | O65 | O66 | O67 | O68 | O69 | O70 | O71 | O72 | O73 | O74 | O75 | O76 | O77 | O78 | O79 | O80 | O81 | O82 | O83 | O84 | O85 | O86 | O87 | O88 | O89 | O90 | O91 | O92 | O93 | O94 | O95 | O96 | O97 | O98 | O99 | O100 | O101 | O102 | O103 | O104 | O105 | O106 | O107 | O108 | O109 | O110 | O111 | O112 | O113 | O114 | O115 | O116 | O117 | O118 | O119 | O120 | O121 | O122 | O123 | O124 | O125 | O126 | O127 ].
(* the primitive String.get, typed so that its result (the character code) is usable as enum value / as array index *)
Ltac2 @external sgo : string -> int -> op := "rocq-runtime.plugins.ltac2" "string_get".
Ltac2 @external sgi : string -> int -> int := "rocq-runtime.plugins.ltac2" "string_get".

Ltac2 kr_fail (m : string) := Control.throw (Tactic_failure (Some (Message.of_string m))).

(* primitive projection node (main run E22): the blob names the projection by its compatibility CONSTANT *)
Ltac2 kr_proj (k : constr) (unf : bool) (irr : bool) (c : constr) : constr :=
  match kind k with
  | Constant cst _ =>
    (match Proj.of_constant cst with
     | Some pr => make (Proj (Proj.set_unfolded pr unf) (if irr then Binder.Irrelevant else Binder.Relevant) c)
     | None => kr_fail "KReplay: constant is not a primitive projection"
     end)
  | _ => kr_fail "KReplay: projection head is not a constant"
  end.

(* numbers: base 64, most significant digit first, digit = code - 48 *)
Ltac2 kr_num1 (s : string) (p : int) : int := Int.sub (sgi s p) 48.
Ltac2 kr_num2 (s : string) (p : int) : int :=
  Int.add (Int.lsl (Int.sub (sgi s p) 48) 6) (Int.sub (sgi s (Int.add p 1)) 48).
Ltac2 kr_num3 (s : string) (p : int) : int :=
  Int.add (Int.lsl (kr_num2 s p) 6) (Int.sub (sgi s (Int.add p 2)) 48).
Ltac2 kr_num4 (s : string) (p : int) : int :=
  Int.add (Int.lsl (kr_num2 s p) 12) (kr_num2 s (Int.add p 2)).
Ltac2 kr_num5 (s : string) (p : int) : int :=
  Int.add (Int.lsl (kr_num3 s p) 12) (kr_num2 s (Int.add p 3)).

Ltac2 kr_ident (s : string) (p : int) (n : int) : ident :=
  match Ident.of_string (String.sub s p n) with Some i => i | None => kr_fail "KReplay: bad identifier" end.

(* pop n operands: returns ([a_1; ..; a_n], rest) for a stack a_n :: .. :: a_1 :: rest *)
Ltac2 rec popn (n : int) (st : constr list) (acc : constr list) : constr list * constr list :=
  if Int.equal n 0 then (acc, st) else
    match st with
    | a :: r => popn (Int.sub n 1) r (a :: acc)
    | [] => kr_fail "KReplay: stack underflow"
    end.

(* hole arrays: [Rel k; ..; Rel 1] (down = true) or [Rel 1; ..; Rel k] *)
Ltac2 kr_holes (k : int) (down : bool) : constr array :=
  let a := Array.make k (make (Rel 1)) in
  let rec fill (i : int) :=
    if Int.ge i k then () else
      (Array.set a i (make (Rel (if down then Int.sub k i else Int.add i 1))); fill (Int.add i 1)) in
  fill 0; a.

Ltac2 kr_sort (c : int) : constr :=
  if Int.equal c 48 then 'Prop else if Int.equal c 49 then 'Set else if Int.equal c 50 then 'SProp
  else kr_fail "KReplay: bad sort".

Ltac2 kr_unknown (path : ident list) :=
  Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "KReplay: unknown global ")
    (List.fold_left (fun m i => Message.concat m (Message.concat (Message.of_string ".") (Message.of_ident i))) (Message.of_string "") path)))).

(* a global of the CURRENT library may live in a Section that is still open, whose name is then part of its absolute
   path (kernel names do not record sections): try the open sections, longest prefix first *)
Ltac2 kr_local (secs : ident list) (path : ident list) : Std.reference option :=
  let n := List.length path in
  let init := List.firstn (Int.sub n 1) path in
  let last := List.skipn (Int.sub n 1) path in
  let rec try_ (k : int) :=
    if Int.lt k 0 then None else
      match Env.get (List.append init (List.append (List.firstn k secs) last)) with
      | Some r => Some r
      | None => try_ (Int.sub k 1)
      end in
  try_ (List.length secs).

(* DECODER rule table (lookup-failure map): the replay tables of this library's texts spell the paths of
   the development tree they were recorded in; this library holds
   those texts at OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.<rest>, in rule order. When a lookup by the
   stored path finds nothing, the path is mapped by the rule table below and looked up again. A path that the stored
   lookup finds is never mapped. Nothing else changes; the kernel still checks every replayed term at Qed, so a wrong
   lookup is a build error, never a false proof. *)
Ltac2 kr_rules () : (ident list * ident list) list :=
  [([@RocqVerifyHarness; @AgentSubmission; @spec], [@OSSVerify; @Proofs; @zlib; @gzio_fuzzer; @lib; @asan_ubsan_agrees_alloc_forced_only; @zspec]);
   ([@RocqVerifyHarness; @AgentSubmission], [@OSSVerify; @Proofs; @zlib; @gzio_fuzzer; @lib; @asan_ubsan_agrees_alloc_forced_only])].
Ltac2 rec kr_strip (pre : ident list) (p : ident list) : ident list option :=
  match pre with
  | [] => Some p
  | x :: pre' =>
    match p with
    | [] => None
    | y :: p' => if Ident.equal x y then kr_strip pre' p' else None
    end
  end.
Ltac2 rec kr_map_with (rs : (ident list * ident list) list) (p : ident list) : ident list option :=
  match rs with
  | [] => None
  | r :: rs' =>
    let (o, n) := r in
    match kr_strip o p with
    | Some rest => Some (List.append n rest)
    | None => kr_map_with rs' p
    end
  end.
Ltac2 kr_map (p : ident list) : ident list option := kr_map_with (kr_rules ()) p.
Ltac2 kr_get (p : ident list) : Std.reference option :=
  match Env.get p with
  | Some r => Some r
  | None => match kr_map p with Some p2 => Env.get p2 | None => None end
  end.
Ltac2 kr_local_m (secs : ident list) (p : ident list) : Std.reference option :=
  match kr_local secs p with
  | Some r => Some r
  | None => match kr_map p with Some p2 => kr_local secs p2 | None => None end
  end.

(* GLOBAL: kind (C I K = other library, c i k = this library), ncomp, ncomp x (len chars), [i j for I K]  ->  constr *)
Ltac2 kr_global (soft : bool) (secs : ident list) (s : string) (p : int) : constr * int :=
  let k := sgi s p in
  let nc := Int.sub (sgi s (Int.add p 1)) 48 in
  let rec rpath (i : int) (q : int) : ident list * int :=
    if Int.equal i 0 then ([], q) else
      (let n := Int.sub (sgi s q) 48 in
       let id := kr_ident s (Int.add q 1) n in
       let (l, q') := rpath (Int.sub i 1) (Int.add q (Int.add n 1)) in
       (id :: l, q')) in
  let (path, q) := rpath nc (Int.add p 2) in
  let (k, r) :=
    if Int.lt k 96 then (k, kr_get path)
    else (Int.sub k 32, kr_local_m secs path) in
  let q' := if Int.equal k 67 (* C *) then q else Int.add q 2 in
  match r with
  | None => if soft then (make (Rel 1), q') else kr_unknown path
  | Some r =>
    if Int.equal k 67 (* C *) then (Env.instantiate r, q)
    else
      let i := Int.sub (sgi s q) 48 in
      let j := Int.sub (sgi s (Int.add q 1)) 48 in
      let ind0 := match r with Std.IndRef ind => ind | _ => kr_fail "KReplay: not an inductive" end in
      let ind := if Int.equal i 0 then ind0 else Ind.repr (Ind.get_block (Ind.data ind0) i) in
      if Int.equal k 73 (* I *) then (Env.instantiate (Std.IndRef ind), Int.add q 2)
      else (Env.instantiate (Std.ConstructRef (Ind.get_constructor (Ind.data ind) (Int.sub j 1))), Int.add q 2)
  end.

(* USORT: the sort Type@{l} of a level l, read off a term (the TYPE or the BODY of a witness) along a path of
   child moves: n, n x move (Prod/Lambda: 0 = binder type, 1 = body; LetIn 0/1/2; App 0 = head, k = argument k; Cast 0/1) *)
Ltac2 kr_usort (w : constr) (s : string) (p : int) : constr * int :=
  let n := Int.sub (sgi s p) 48 in
  let rec walk (c : constr) (i : int) (q : int) : constr :=
    if Int.equal i 0 then c else
      (let m := Int.sub (sgi s q) 48 in
       let c' := match kind c with
         | Prod b bd => if Int.equal m 0 then Binder.type b else bd
         | Lambda b bd => if Int.equal m 0 then Binder.type b else bd
         | LetIn b v bd => if Int.equal m 0 then Binder.type b else if Int.equal m 1 then v else bd
         | App f a => if Int.equal m 0 then f else Array.get a (Int.sub m 1)
         | Cast x _ t => if Int.equal m 0 then x else t
         | _ => c
         end in
       walk c' (Int.sub i 1) (Int.add q 1)) in
  let srt := walk w n (Int.add p 1) in
  (* a sort that cannot be found is replaced by [Rel 1]: a constraint on it is skipped, a term with it fails at Qed *)
  let srt := match kind srt with Sort _ => srt | _ => make (Rel 1) end in
  (srt, Int.add p (Int.add n 1)).

(* GSORT: a sort of the STATEMENT (a universe level created by the elaboration of the statement itself) = the k-th Sort node
   of the goal in DFS order (binder type, [value,] body; head, arguments; term, type); k = 2 digits *)
(* THE WALK of a statement / type / body (the extractor does the same walk on the stored term): binder type, [value,] body;
   head, arguments; term, type; Case: return clause (under its binders), scrutinee, branches (each under the binders of its
   constructor; the params of the inductive are not walked); Fix / CoFix: types, then bodies; Proj: the term *)
Ltac2 rec kr_peel_all (c : constr) : constr :=
  match kind c with
  | Lambda _ b => kr_peel_all b
  | _ => c
  end.
Ltac2 rec kr_peel (n : int) (c : constr) : constr :=
  if Int.equal n 0 then c else
    match kind c with
    | Lambda _ b => kr_peel (Int.sub n 1) b
    | LetIn _ _ b => kr_peel (Int.sub n 1) b
    | _ => c
    end.
(* the sub-terms of a node, in the order of the walk; leaves have none *)
Ltac2 kr_children (c : constr) : constr list :=
  match kind c with
  | Prod b bd => [Binder.type b; bd]
  | Lambda b bd => [Binder.type b; bd]
  | LetIn b v bd => [Binder.type b; v; bd]
  | App f a => f :: Array.to_list a
  | Cast x _ t => [x; t]
  | Case ci rc _ scr brs =>
    let (ret, _) := rc in
    let nd := Ind.constructor_ndecls (Ind.data (Constr.Unsafe.Case.inductive ci)) in
    let n := Array.length brs in
    let rec br (i : int) : constr list :=
      if Int.ge i n then [] else kr_peel (Array.get nd i) (Array.get brs i) :: br (Int.add i 1) in
    kr_peel_all ret :: scr :: br 0
  | Fix _ _ bis bds => List.append (List.map Binder.type (Array.to_list bis)) (Array.to_list bds)
  | CoFix _ bis bds => List.append (List.map Binder.type (Array.to_list bis)) (Array.to_list bds)
  | Proj _ _ x => [x]
  | _ => []
  end.
Ltac2 rec kr_dfs (c : constr) (k : int) : int * constr option :=
  match kind c with
  | Sort _ => if Int.equal k 0 then (0, Some c) else (Int.sub k 1, None)
  | _ =>
    let rec go (l : constr list) (k : int) : int * constr option :=
      match l with
      | [] => (k, None)
      | x :: l =>
        let (k, r) := kr_dfs x k in
        match r with Some _ => (k, r) | None => go l k end
      end in
    go (kr_children c) k
  end.
Ltac2 kr_gsort (s : string) (p : int) : constr * int :=
  match kr_dfs (Control.goal ()) (kr_num2 s p) with
  | (_, Some c) => (c, Int.add p 2)
  | _ => (make (Rel 1), Int.add p 2)
  end.

(* RSORT: the k-th Sort node, counted from the END in DFS order, of a term (the TYPE or BODY of a global of this library or
   of a section variable): the discharge of a section changes neither these nodes nor their order *)
Ltac2 rec kr_sorts (c : constr) (acc : constr list) : constr list :=
  match kind c with
  | Sort _ => c :: acc
  | _ => List.fold_left (fun acc x => kr_sorts x acc) acc (kr_children c)
  end.
Ltac2 rec kr_nth (l : constr list) (k : int) (d : constr) : constr :=
  match l with
  | [] => d
  | x :: l => if Int.equal k 0 then x else kr_nth l (Int.sub k 1) d
  end.
(* a sort that cannot be found is replaced by [Rel 1]: a constraint on it is skipped, a term with it fails at Qed *)
Ltac2 kr_rsort (w : constr) (k : int) : constr :=
  kr_nth (kr_sorts w []) k (make (Rel 1)).

(* LSORT: a sort of the type (flag 0) or body (flag 1) of a witness of THIS library, seen from inside a section:
   flag, length of the kernel name, path (n, n x move; '~' = none), index from the end (2 digits; "~~" = none).
   A witness declared in a section that is still OPEN (its absolute name is longer than its kernel name) has its type before
   discharge: only the index from the end is right; a witness that is discharged already is walked along the path. *)
Ltac2 kr_lsort (w : constr) (s : string) (p : int) : constr * int :=
  let dummy := make (Rel 1) in
  let body := Int.equal (sgi s p) 49 in
  let klen := Int.sub (sgi s (Int.add p 1)) 48 in
  let np := sgi s (Int.add p 2) in
  let (haspath, n) := if Int.equal np 126 then (false, 0) else (true, Int.sub np 48) in
  let pr := Int.add p (Int.add 3 n) in
  let hasrev := Bool.neg (Int.equal (sgi s pr) 126) in
  let q := Int.add pr 2 in
  let r := match kind w with
    | Constant c _ => Some (Std.ConstRef c)
    | Ind i _ => Some (Std.IndRef i)
    | Constructor c _ => Some (Std.ConstructRef c)
    | _ => None
    end in
  match r with
  | None => (dummy, q)
  | Some r =>
    let open_ := Int.gt (List.length (Env.path r)) klen in
    let t := if body then Std.eval_red w else Constr.type w in
    if open_ then
      (if hasrev then (kr_nth (kr_sorts t []) (kr_num2 s pr) dummy, q) else (dummy, q))
    else
      (if haspath then
         (let rec walk (c : constr) (i : int) (q : int) : constr :=
            if Int.equal i 0 then c else
              (let m := Int.sub (sgi s q) 48 in
               let c' := match kind c with
                 | Prod b bd => if Int.equal m 0 then Binder.type b else bd
                 | Lambda b bd => if Int.equal m 0 then Binder.type b else bd
                 | LetIn b v bd => if Int.equal m 0 then Binder.type b else if Int.equal m 1 then v else bd
                 | App f a => if Int.equal m 0 then f else Array.get a (Int.sub m 1)
                 | Cast x _ t => if Int.equal m 0 then x else t
                 | _ => c
                 end in
               walk c' (Int.sub i 1) (Int.add q 1)) in
          let srt := walk t n (Int.add p 3) in
          ((match kind srt with Sort _ => srt | _ => dummy end), q))
       else (dummy, q))
  end.

(* UNIVERSE CONSTRAINT a <= b / a < b between two sorts: the proof engine types a tiny term, which declares the constraint
   (it becomes global at Qed, as when the tactic script declared it); skipped when a sort was not found; a constraint
   that cannot be declared is ignored (either it is not needed or Qed fails, which the generator sees) *)
Ltac2 kr_ucon (strict : bool) (a : constr) (b : constr) : unit :=
  match kind a with
  | Sort _ =>
    (match kind b with
     | Sort _ =>
       let t := if strict then make (Cast a Cast.default b)
                else make (Lambda (Binder.unsafe_make None Binder.Relevant a) (make (Cast (make (Rel 1)) Cast.default b))) in
       (match Constr.Unsafe.check t with _ => () end)
     | _ => ()
     end)
  | _ => ()
  end.

(* annotation = 3 characters: flag (0 anonymous relevant, 1 named relevant, 2 anonymous irrelevant, 3 named irrelevant) + n2 slot *)
Ltac2 kr_ann (n2 : ident option array array) (s : string) (p : int) (ty : constr) : binder :=
  let f := Int.sub (sgi s p) 48 in
  let nm := if Int.equal (Int.land f 1) 0 then None else Array.get (Array.get n2 (sgi s (Int.add p 1))) (sgi s (Int.add p 2)) in
  Binder.unsafe_make nm (if Int.lt f 2 then Binder.Relevant else Binder.Irrelevant) ty.

(* wrap [body] in [n] lambdas whose annotations start at [p] (first = outermost); binder types are dummies *)
Ltac2 kr_wrap (n2 : ident option array array) (s : string) (p : int) (n : int) (dummy : constr) (body : constr) : constr :=
  let rec go (i : int) (body : constr) :=
    if Int.lt i 0 then body else go (Int.sub i 1) (make (Lambda (kr_ann n2 s (Int.add p (Int.mul 3 i)) dummy) body)) in
  go (Int.sub n 1) body.

(* BINDX: kind (0 Lambda 1 Prod 2 LetIn) + annotation; st = body ty [v] *)
Ltac2 kr_bindx (n2 : ident option array array) (s : string) (p : int) (st : constr list) : constr * constr list * int :=
  let k := Int.sub (sgi s p) 48 in
  match st with
  | b :: t :: r =>
    let bi := kr_ann n2 s (Int.add p 1) t in
    if Int.equal k 0 then (make (Lambda bi b), r, Int.add p 4)
    else if Int.equal k 1 then (make (Prod bi b), r, Int.add p 4)
    else match r with
         | v :: r => (make (LetIn bi v b), r, Int.add p 4)
         | [] => kr_fail "KReplay: stack underflow"
         end
  | _ => kr_fail "KReplay: stack underflow"
  end.

(* PLACEHOLDERS.  Ltac2's make (Case ..) normalises the return clause and every branch w.r.t. the evar map (Rocq's contract_case:
   a walk of the TREE, once per enclosing Case).  A big operand is therefore given as a fresh UNDEFINED evar (one step for that
   walk); the pair (evar, operand) is recorded and the evar is DEFINED to be the operand after the whole term is built
   (KReplay.run: outermost first).  Qed's own normalisation puts the operand in place: the stored term is the recorded one. *)
Ltac2 kr_hole (ph : (evar * constr) list ref option) (c : constr) : constr :=
  match ph with
  | None => c
  | Some ph =>
    let h := open_constr:(_ : Corelib.Init.Logic.True) in
    let h := match kind h with Cast h' _ _ => h' | _ => h end in
    match kind h with
    | Evar e _ => ph.(contents) := (e, c) :: ph.(contents); h
    | _ => kr_fail "KReplay: placeholder"
    end
  end.

(* CASE: npms (npms x flag) nn (nn x ann) rp pflag nbr(2) nbr x (nk flag (nk x ann)); flag: 0 = operand as it is, 1 = placeholder
   st = br_nbr .. br_1 scrut pred pm_npms .. pm_1 ind
   (Ltac2's make (Case ..) goes through contract_case, which only needs the binder NAMES and, in the type of the
   self binder, Ind params: the expanded lambdas are rebuilt with dummy binder types) *)
Ltac2 kr_case (ph : (evar * constr) list ref option) (n2 : ident option array array) (s : string) (p : int) (st : constr list) : constr * constr list * int :=
  let prop := 'Prop in
  let npm := Int.sub (sgi s p) 48 in
  let pf := Int.add p 1 in                         (* flags of the params *)
  let nn := Int.sub (sgi s (Int.add pf npm)) 48 in
  let pa := Int.add pf (Int.add npm 1) in          (* annotations of the return clause *)
  let prp := Int.add pa (Int.mul 3 nn) in          (* relevance of the return clause, flag of the return clause *)
  let rp := if Int.equal (sgi s prp) 48 then Binder.Relevant else Binder.Irrelevant in
  let pflag := sgi s (Int.add prp 1) in
  let nbr := kr_num2 s (Int.add prp 2) in
  let (brl, st) := popn nbr st [] in
  match st with
  | scr :: pbody :: st =>
    let (pml, st) := popn npm st [] in
    (match st with
     | indc :: st =>
       let ind := match kind indc with Ind i _ => i | _ => kr_fail "KReplay: case on a non-inductive" end in
       let nidx := Int.sub nn 1 in
       let pms := Array.of_list pml in
       let rec rpm (j : int) :=
         if Int.ge j npm then () else
           (let c := Array.get pms j in
            let c := if Int.equal (sgi s (Int.add pf j)) 48 then (if Int.equal nidx 0 then c else liftn nidx 1 c) else kr_hole ph c in
            Array.set pms j c; rpm (Int.add j 1)) in
       rpm 0;
       let selfty := if Int.equal npm 0 then indc else make (App indc pms) in
       let pbody := if Int.equal pflag 48 then pbody else kr_hole ph pbody in
       let retc := kr_wrap n2 s pa nidx prop (make (Lambda (kr_ann n2 s (Int.add pa (Int.mul 3 nidx)) selfty) pbody)) in
       let brs := Array.make nbr prop in
       let rec rbr (j : int) (q : int) (l : constr list) : int :=
         match l with
         | [] => q
         | bd :: l =>
           let nk := Int.sub (sgi s q) 48 in
           let bd := if Int.equal (sgi s (Int.add q 1)) 48 then bd else kr_hole ph bd in
           Array.set brs j (kr_wrap n2 s (Int.add q 2) nk prop bd);
           rbr (Int.add j 1) (Int.add q (Int.add 2 (Int.mul 3 nk))) l
         end in
       let q := rbr 0 (Int.add prp 4) brl in
       (make (Case (case ind) (retc, rp) NoInvert scr brs), st, q)
     | [] => kr_fail "KReplay: stack underflow"
     end)
  | _ => kr_fail "KReplay: stack underflow"
  end.

(* FIX: k i, k x (rec ann); st = body_k ty_k .. body_1 ty_1 *)
Ltac2 kr_fix (n2 : ident option array array) (s : string) (p : int) (st : constr list) : constr * constr list * int :=
  let prop := 'Prop in
  let k := Int.sub (sgi s p) 48 in
  let i := Int.sub (sgi s (Int.add p 1)) 48 in
  let (l, st) := popn (Int.mul 2 k) st [] in
  let recs := Array.make k 0 in
  let bis := Array.make k (Binder.unsafe_make None Binder.Relevant prop) in
  let bds := Array.make k prop in
  let rec rf (j : int) (q : int) (l : constr list) : int :=
    match l with
    | ty :: bd :: l =>
      Array.set recs j (kr_num2 s q);
      Array.set bis j (kr_ann n2 s (Int.add q 2) ty);
      Array.set bds j bd;
      rf (Int.add j 1) (Int.add q 5) l
    | _ => q
    end in
  let q := rf 0 (Int.add p 2) l in
  (make (Fix recs i bis bds), st, q).

(* UINT: 11 digits = lo (5 digits, 30 bits), mi (5 digits, 30 bits), hi (1 digit, 3 bits) *)
Ltac2 kr_uint (s : string) (p : int) : constr :=
  let lo := kr_num5 s p in
  let mi := kr_num5 s (Int.add p 5) in
  let hi := Int.sub (sgi s (Int.add p 10)) 48 in
  make (Uint63 (Uint63.of_int (Int.lor lo (Int.lor (Int.lsl mi 30) (Int.lsl hi 60))))).

(* STR: a primitive string = npieces (3 digits), pieces: 'r' len(2 digits) raw-characters | 'x' two digits (base 16) = one byte *)
Ltac2 kr_str (s : string) (p : int) : constr * int :=
  let n := kr_num3 s p in
  let rec pieces (i : int) (q : int) (acc : string list) : string list * int :=
    if Int.ge i n then (acc, q) else
      (if Int.equal (sgi s q) 114 (* r *) then
         (let l := kr_num2 s (Int.add q 1) in
          pieces (Int.add i 1) (Int.add q (Int.add 3 l)) (String.sub s (Int.add q 3) l :: acc))
       else
         (let b := String.make 1 (Char.of_int (Int.add (Int.lsl (Int.sub (sgi s (Int.add q 1)) 48) 4) (Int.sub (sgi s (Int.add q 2)) 48))) in
          pieces (Int.add i 1) (Int.add q 3) (b :: acc))) in
  let (l, q) := pieces 0 (Int.add p 3) [] in
  match Pstring.of_string (String.concat "" (List.rev l)) with
  | Some ps => (make (String ps), q)
  | None => kr_fail "KReplay: string too long"
  end.

Ltac2 decode_ph (ph : (evar * constr) list ref option) (tab : string) (secs : ident list) (s : string) : constr :=
  let ad := Int.add in
  let sg := sgo in
  let si := sgi in
  let ag := Array.get in
  let as_ := Array.set in
  let sb := substnl in
  let mk := make in
  let bm := Binder.unsafe_make in
  let rl := Binder.Relevant in
  let dummy := make (Rel 1) in
  let t1 := Array.make 128 dummy in
  let t2 := Array.make 128 t1 in
  let t3 := Array.make 128 t2 in
  let tt1 := Array.make 128 dummy in
  let tt2 := Array.make 128 tt1 in
  let n1 := Array.make 128 None in
  let n2 := Array.make 128 n1 in
  let ra := Array.make 128 t1 in
  let rb := Array.make 128 t1 in
  let fl () := kr_fail "KReplay: stack underflow" in
  let rec go (p : int) (st : constr list) : constr :=
    match sg s p with
    | O35 (* A1_S_1 '#' *) =>
      match st with a1 :: r => go (ad p 2) (sb [a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O36 (* A1_S_2 '$' *) =>
      match st with a1 :: r => go (ad p 3) (sb [a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O37 (* A1_1_1 '%' *) =>
      go (ad p 3) (sb [(ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O38 (* A1_1_2 '&' *) =>
      go (ad p 4) (sb [(ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O39 (* A2_SS_1 "'" *) =>
      match st with a2 :: a1 :: r => go (ad p 2) (sb [a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O43 (* A2_SS_2 '+' *) =>
      match st with a2 :: a1 :: r => go (ad p 3) (sb [a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O44 (* A2_1S_1 ',' *) =>
      match st with a2 :: r => go (ad p 3) (sb [a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O45 (* A2_1S_2 '-' *) =>
      match st with a2 :: r => go (ad p 4) (sb [a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O47 (* A2_S1_1 '/' *) =>
      match st with a1 :: r => go (ad p 3) (sb [(ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O48 (* A2_S1_2 '0' *) =>
      match st with a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O49 (* A2_11_1 '1' *) =>
      go (ad p 4) (sb [(ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O50 (* A2_11_2 '2' *) =>
      go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O51 (* A3_SSS_1 '3' *) =>
      match st with a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O52 (* A3_SSS_2 '4' *) =>
      match st with a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O53 (* A3_1SS_1 '5' *) =>
      match st with a3 :: a2 :: r => go (ad p 3) (sb [a3; a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O54 (* A3_1SS_2 '6' *) =>
      match st with a3 :: a2 :: r => go (ad p 4) (sb [a3; a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O55 (* A3_S1S_1 '7' *) =>
      match st with a3 :: a1 :: r => go (ad p 3) (sb [a3; (ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O56 (* A3_S1S_2 '8' *) =>
      match st with a3 :: a1 :: r => go (ad p 4) (sb [a3; (ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O57 (* A3_11S_1 '9' *) =>
      match st with a3 :: r => go (ad p 4) (sb [a3; (ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O58 (* A3_11S_2 ':' *) =>
      match st with a3 :: r => go (ad p 5) (sb [a3; (ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O59 (* A3_SS1_1 ';' *) =>
      match st with a2 :: a1 :: r => go (ad p 3) (sb [(ag t1 (si s (ad p 2))); a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O60 (* A3_SS1_2 '<' *) =>
      match st with a2 :: a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O61 (* A3_1S1_1 '=' *) =>
      match st with a2 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); a2; (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O62 (* A3_1S1_2 '>' *) =>
      match st with a2 :: r => go (ad p 5) (sb [(ag t1 (si s (ad p 4))); a2; (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O63 (* A3_S11_1 '?' *) =>
      match st with a1 :: r => go (ad p 4) (sb [(ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2))); a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O64 (* A3_S11_2 '@' *) =>
      match st with a1 :: r => go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3))); a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O65 (* A3_111_1 'A' *) =>
      go (ad p 5) (sb [(ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3))); (ag t1 (si s (ad p 2)))] 0 (ag tt1 (si s (ad p 1))) :: st)
    | O66 (* A3_111_2 'B' *) =>
      go (ad p 6) (sb [(ag t1 (si s (ad p 5))); (ag t1 (si s (ad p 4))); (ag t1 (si s (ad p 3)))] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O67 (* A4_S_1 'C' *) =>
      match st with a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O68 (* A5_S_1 'D' *) =>
      match st with a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O69 (* A6_S_1 'E' *) =>
      match st with a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O70 (* A7_S_1 'F' *) =>
      match st with a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a7; a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O71 (* A8_S_1 'G' *) =>
      match st with a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 2) (sb [a8; a7; a6; a5; a4; a3; a2; a1] 0 (ag tt1 (si s (ad p 1))) :: r) | _ => fl () end
    | O72 (* A4_S_2 'H' *) =>
      match st with a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O73 (* A5_S_2 'I' *) =>
      match st with a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O74 (* A6_S_2 'J' *) =>
      match st with a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O75 (* A7_S_2 'K' *) =>
      match st with a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a7; a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O76 (* A8_S_2 'L' *) =>
      match st with a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: r => go (ad p 3) (sb [a8; a7; a6; a5; a4; a3; a2; a1] 0 (ag (ag tt2 (si s (ad p 1))) (si s (ad p 2))) :: r) | _ => fl () end
    | O77 (* AN_1 'M' *) =>
      let (l, r) := popn (Int.sub (si s (ad p 1)) 48) st [] in go (ad p 3) (sb l 0 (ag tt1 (si s (ad p 2))) :: r)
    | O78 (* AN_2 'N' *) =>
      let (l, r) := popn (Int.sub (si s (ad p 1)) 48) st [] in go (ad p 4) (sb l 0 (ag (ag tt2 (si s (ad p 2))) (si s (ad p 3))) :: r)
    | O79 (* AG 'O' *) =>
      let k := Int.sub (si s (ad p 1)) 48 in let (l, r) := popn k st [] in match r with f :: r => go (ad p 2) (mk (App f (Array.of_list l)) :: r) | _ => fl () end
    | O80 (* PUSH1 'P' *) =>
      go (ad p 2) ((ag t1 (si s (ad p 1))) :: st)
    | O81 (* PUSH2 'Q' *) =>
      go (ad p 3) ((ag (ag t2 (si s (ad p 1))) (si s (ad p 2))) :: st)
    | O82 (* STORE1 'R' *) =>
      match st with a :: _ => as_ t1 (si s (ad p 1)) a; go (ad p 2) st | _ => fl () end
    | O83 (* STORE2 'S' *) =>
      match st with a :: _ => as_ (ag t2 (si s (ad p 1))) (si s (ad p 2)) a; go (ad p 3) st | _ => fl () end
    | O84 (* DROP 'T' *) =>
      match st with _ :: r => go (ad p 1) r | _ => fl () end
    | O85 (* LAM_A_S 'U' *) =>
      match st with b :: t :: r => go (ad p 1) (mk (Lambda (bm None rl t) b) :: r) | _ => fl () end
    | O86 (* LAM_A_1 'V' *) =>
      match st with b :: r => go (ad p 2) (mk (Lambda (bm None rl (ag t1 (si s (ad p 1)))) b) :: r) | _ => fl () end
    | O87 (* LAM_1_S 'W' *) =>
      match st with b :: t :: r => go (ad p 2) (mk (Lambda (bm (ag n1 (si s (ad p 1))) rl t) b) :: r) | _ => fl () end
    | O88 (* LAM_1_1 'X' *) =>
      match st with b :: r => go (ad p 3) (mk (Lambda (bm (ag n1 (si s (ad p 1))) rl (ag t1 (si s (ad p 2)))) b) :: r) | _ => fl () end
    | O89 (* LAM_2_S 'Y' *) =>
      match st with b :: t :: r => go (ad p 3) (mk (Lambda (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) b) :: r) | _ => fl () end
    | O90 (* LAM_2_1 'Z' *) =>
      match st with b :: r => go (ad p 4) (mk (Lambda (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl (ag t1 (si s (ad p 3)))) b) :: r) | _ => fl () end
    | O91 (* PRO_A_S '[' *) =>
      match st with b :: t :: r => go (ad p 1) (mk (Prod (bm None rl t) b) :: r) | _ => fl () end
    | O92 (* PRO_A_1 '\\' *) =>
      match st with b :: r => go (ad p 2) (mk (Prod (bm None rl (ag t1 (si s (ad p 1)))) b) :: r) | _ => fl () end
    | O93 (* PRO_1_S ']' *) =>
      match st with b :: t :: r => go (ad p 2) (mk (Prod (bm (ag n1 (si s (ad p 1))) rl t) b) :: r) | _ => fl () end
    | O94 (* PRO_1_1 '^' *) =>
      match st with b :: r => go (ad p 3) (mk (Prod (bm (ag n1 (si s (ad p 1))) rl (ag t1 (si s (ad p 2)))) b) :: r) | _ => fl () end
    | O95 (* PRO_2_S '_' *) =>
      match st with b :: t :: r => go (ad p 3) (mk (Prod (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) b) :: r) | _ => fl () end
    | O96 (* PRO_2_1 '`' *) =>
      match st with b :: r => go (ad p 4) (mk (Prod (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl (ag t1 (si s (ad p 3)))) b) :: r) | _ => fl () end
    | O97 (* LET_A 'a' *) =>
      match st with b :: t :: v :: r => go (ad p 1) (mk (LetIn (bm None rl t) v b) :: r) | _ => fl () end
    | O98 (* LET_1 'b' *) =>
      match st with b :: t :: v :: r => go (ad p 2) (mk (LetIn (bm (ag n1 (si s (ad p 1))) rl t) v b) :: r) | _ => fl () end
    | O99 (* LET_2 'c' *) =>
      match st with b :: t :: v :: r => go (ad p 3) (mk (LetIn (bm (ag (ag n2 (si s (ad p 1))) (si s (ad p 2))) rl t) v b) :: r) | _ => fl () end
    | O100 (* CAST_VM 'd' *) =>
      match st with t :: c :: r => go (ad p 1) (mk (Cast c Cast.vm t) :: r) | _ => fl () end
    | O101 (* CAST_DEF 'e' *) =>
      match st with t :: c :: r => go (ad p 1) (mk (Cast c Cast.default t) :: r) | _ => fl () end
    | O102 (* REL 'f' *) =>
      go (ad p 2) (mk (Rel (Int.sub (si s (ad p 1)) 47)) :: st)
    | O103 (* GREF 'g' *) =>
      let (c, _) := kr_global false secs tab (kr_num4 s (ad p 1)) in go (ad p 5) (c :: st)
    | O104 (* NAME1 'h' *) =>
      let n := Int.sub (si s (ad p 2)) 48 in as_ n1 (si s (ad p 1)) (Ident.of_string (String.sub s (ad p 3) n)); go (ad p (ad n 3)) st
    | O105 (* NAME2 'i' *) =>
      let n := Int.sub (si s (ad p 3)) 48 in as_ (ag n2 (si s (ad p 1))) (si s (ad p 2)) (Ident.of_string (String.sub s (ad p 4) n)); go (ad p (ad n 4)) st
    | O106 (* DEFT1 'j' *) =>
      match st with f :: _ => as_ tt1 (si s (ad p 2)) (mk (App f (ag ra (si s (ad p 1))))); go (ad p 3) st | _ => fl () end
    | O107 (* DEFT2 'k' *) =>
      match st with f :: _ => as_ (ag tt2 (si s (ad p 2))) (si s (ad p 3)) (mk (App f (ag ra (si s (ad p 1))))); go (ad p 4) st | _ => fl () end
    | O108 (* DEFR1 'l' *) =>
      match st with f :: _ => as_ tt1 (si s (ad p 2)) (mk (App f (ag rb (si s (ad p 1))))); go (ad p 3) st | _ => fl () end
    | O109 (* DEFR2 'm' *) =>
      match st with f :: _ => as_ (ag tt2 (si s (ad p 2))) (si s (ad p 3)) (mk (App f (ag rb (si s (ad p 1))))); go (ad p 4) st | _ => fl () end
    | O110 (* CASE 'n' *) =>
      let (c, r, q) := kr_case ph n2 s (ad p 1) st in go q (c :: r)
    | O111 (* END 'o' *) =>
      match st with a :: _ => a | _ => fl () end
    | O112 (* extended opcodes *) =>
      let p := ad p 1 in
      (match sg s p with
       | O35 (* ANW '#' *) =>
         let (l, r) := popn (kr_num2 s (ad p 1)) st [] in go (ad p 5) (sb l 0 (ag (ag tt2 (si s (ad p 3))) (si s (ad p 4))) :: r)
       | O36 (* AGW '$' *) =>
         let k := kr_num2 s (ad p 1) in let (l, r) := popn k st [] in match r with f :: r => go (ad p 3) (mk (App f (Array.of_list l)) :: r) | _ => fl () end
       | O37 (* ROW2 '%' *) =>
         as_ t2 (si s (ad p 1)) (Array.make 128 dummy); go (ad p 2) st
       | O38 (* TROW '&' *) =>
         as_ tt2 (si s (ad p 1)) (Array.make 128 dummy); go (ad p 2) st
       | O39 (* NROW "'" *) =>
         as_ n2 (si s (ad p 1)) (Array.make 128 None); go (ad p 2) st
       | O43 (* RELW '+' *) =>
         go (ad p 4) (mk (Rel (kr_num3 s (ad p 1))) :: st)
       | O44 (* VAR ',' *) =>
         let n := Int.sub (si s (ad p 1)) 48 in go (ad p (ad n 2)) (mk (Var (kr_ident s (ad p 2) n)) :: st)
       | O45 (* SORT '-' *) =>
         go (ad p 2) (kr_sort (si s (ad p 1)) :: st)
       | O47 (* GLOBAL '/' *) =>
         let (c, q) := kr_global false secs s (ad p 1) in go q (c :: st)
       | O48 (* GLOBALX '0' *) =>
         let (c, q) := kr_global true secs s (ad p 1) in go q (c :: st)
       | O49 (* GREFX '1' *) =>
         let (c, _) := kr_global true secs tab (kr_num4 s (ad p 1)) in go (ad p 5) (c :: st)
       | O50 (* GSORT '2' *) =>
         let (c, q) := kr_gsort s (ad p 1) in go q (c :: st)
       | O51 (* RSORT '3' *) =>
         match st with w :: r => go (ad p 3) (kr_rsort w (kr_num2 s (ad p 1)) :: r) | _ => fl () end
       | O52 (* TYPEOF '4' *) =>
         match st with w :: r => go (ad p 1) ((match kind w with Rel _ => w | _ => Constr.type w end) :: r) | _ => fl () end
       | O53 (* BODY '5' *) =>
         match st with w :: r => go (ad p 1) ((match kind w with Rel _ => w | _ => Std.eval_red w end) :: r) | _ => fl () end
       | O54 (* LSORT '6' *) =>
         match st with w :: r => let (c, q) := kr_lsort w s (ad p 1) in go q (c :: r) | _ => fl () end
       | O55 (* USORT '7' *) =>
         match st with w :: r => let (c, q) := kr_usort w s (ad p 1) in go q (c :: r) | _ => fl () end
       | O56 (* UCLE '8' *) =>
         match st with b :: a :: r => kr_ucon false a b; go (ad p 1) r | _ => fl () end
       | O57 (* UCLT '9' *) =>
         match st with b :: a :: r => kr_ucon true a b; go (ad p 1) r | _ => fl () end
       | O58 (* NAMEL ':' *) =>
         let n := kr_num2 s (ad p 3) in as_ (ag n2 (si s (ad p 1))) (si s (ad p 2)) (Ident.of_string (String.sub s (ad p 5) n)); go (ad p (ad n 5)) st
       | O59 (* RADEF ';' *) =>
         let k := Int.sub (si s (ad p 1)) 48 in as_ ra (si s (ad p 1)) (kr_holes k true); as_ rb (si s (ad p 1)) (kr_holes k false); go (ad p 2) st
       | O60 (* DEFRW '<' *) =>
         match st with f :: _ => as_ (ag tt2 (si s (ad p 3))) (si s (ad p 4)) (mk (App f (kr_holes (kr_num2 s (ad p 1)) false))); go (ad p 5) st | _ => fl () end
       | O61 (* TST1 '=' *) =>
         match st with a :: r => as_ tt1 (si s (ad p 1)) a; go (ad p 2) r | _ => fl () end
       | O62 (* TST2 '>' *) =>
         match st with a :: r => as_ (ag tt2 (si s (ad p 1))) (si s (ad p 2)) a; go (ad p 3) r | _ => fl () end
       | O63 (* FIX '?' *) =>
         let (c, r, q) := kr_fix n2 s (ad p 1) st in go q (c :: r)
       | O64 (* UINT '@' *) =>
         go (ad p 12) (kr_uint s (ad p 1) :: st)
       | O65 (* STR 'A' *) =>
         let (c, q) := kr_str s (ad p 1) in go q (c :: st)
       | O66 (* BINDX 'B' *) =>
         let (c, r, q) := kr_bindx n2 s (ad p 1) st in go q (c :: r)
       | O67 (* PROJ 'C' *) =>
         match st with c :: k :: r => go (ad p 3) (kr_proj k (Int.equal (si s (ad p 1)) 49) (Int.equal (si s (ad p 2)) 49) c :: r) | _ => fl () end
       | O68 (* ROW3A 'D' *) =>
         as_ t3 (si s (ad p 1)) (Array.make 128 t1); go (ad p 2) st
       | O69 (* ROW3B 'E' *) =>
         as_ (ag t3 (si s (ad p 1))) (si s (ad p 2)) (Array.make 128 dummy); go (ad p 3) st
       | O70 (* PUSH3 'F' *) =>
         go (ad p 4) ((ag (ag (ag t3 (si s (ad p 1))) (si s (ad p 2))) (si s (ad p 3))) :: st)
       | O71 (* STORE3 'G' *) =>
         match st with a :: _ => as_ (ag (ag t3 (si s (ad p 1))) (si s (ad p 2))) (si s (ad p 3)) a; go (ad p 4) st | _ => fl () end
       | _ => kr_fail "KReplay: bad extended opcode"
       end)
    | _ => kr_fail "KReplay: bad opcode"
    end in
  go 0 [].

(* STATEMENT BINDERS (`Lemma foo (k : nat) x (z := v) : P.`): Rocq has introduced them before the first tactic runs, while
   the recorded term is the CLOSED proof `fun k x (z := v) => BODY`.  Every hypothesis of the goal that is not a section
   variable is reverted first (context order), then the closed term is given: Qed stores the recorded term applied to the
   binders, under the binders (a beta-redex around THE recorded term; ptrcmp reports it as SAME-WRAP). *)
Ltac2 kr_is_secvar (id : ident) : bool :=
  List.exist (fun r => match r with Std.VarRef _ => true | _ => false end) (Env.expand [id]).
Ltac2 kr_revert () : unit :=
  match Control.hyps () with
  | [] => ()
  | hs =>
    let ids := List.fold_right (fun (id, _, _) acc => if kr_is_secvar id then acc else id :: acc) hs [] in
    match ids with [] => () | _ => Std.revert ids end
  end.

(* the term alone, without placeholders *)
Ltac2 decode (secs : ident list) (s : string) : constr := decode_ph None "" secs s.

Ltac2 kr_secs (secs : string list) : ident list :=
  List.map (fun x => match Ident.of_string x with Some i => i | None => kr_fail "KReplay: bad section name" end) secs.

(* THE REPLAY: the recorded term is given without any check by the proof engine; the kernel checks it at Qed.
   [tab] = the symbol table of the file (the P record `Ltac2 kr_t_<lib> () : string := ..`) *)
Ltac2 run1 (tab : string) (secs : string list) (s : string) : unit :=
  kr_revert ();
  let ph := { contents := [] } in
  let c := decode_ph (Some ph) tab (kr_secs secs) s in
  Std.exact_no_check c;
  (* placeholders: the list is in reverse order of creation = outermost first *)
  List.iter (fun (e, b) => Control.new_goal e; Control.enter (fun () => Std.exact_no_check b)) (ph.(contents)).
Ltac2 run (secs : string list) (s : string) : unit := run1 "" secs s.

(* CHECKED REPLAY (fallback when the kernel misses a universe constraint that the tactic script used to declare): the
   proof engine types the recorded term first, which collects and declares the universe constraints it needs *)
Ltac2 run1_chk (tab : string) (secs : string list) (s : string) : unit :=
  kr_revert ();
  let c := decode_ph None tab (kr_secs secs) s in
  match Constr.Unsafe.check c with
  | Val c => Std.exact_no_check c
  | Err e => Control.zero e
  end.
Ltac2 run_chk (secs : string list) (s : string) : unit := run1_chk "" secs s.

(* HOISTED SUB-TERM: a repeated closed sub-term of the file's proofs becomes a transparent constant, defined just
   before the first proof that uses it and decoded from its own blob with the file's symbol table:
   [Local Definition kr_h_7 := ltac2:(KReplay.hdef (kr_t_<lib>) ["<open sections>"] "<blob>").]
   [secs] = the sections open at the definition (earlier hoisted constants of this library may live in a still-open section).
   NO check by the proof engine (a typed [exact] would re-check VM casts inside the literal with the lazy conversion): the kernel
   types the body once when the Definition is registered (its type is inferred there), exactly like a replayed proof at Qed. *)
Ltac2 hdef (tab : string) (secs : string list) (s : string) : unit :=
  let c := decode_ph None tab (kr_secs secs) s in
  Std.exact_no_check c.

Module LZ.
Import PrimInt63 PrimString.
Local Open Scope uint63_scope.
Definition dval (c : int) : int :=
  if ltb c 40 then PrimInt63.sub c 35 else if ltb c 46 then PrimInt63.sub c 38 else PrimInt63.sub c 39.
Record st := St { sF : string; sM : string; sC : string }.
Definition total (s : st) : int := add (add (length (sF s)) (length (sM s))) (length (sC s)).
Definition part (x : string) (base pos len : int) : string :=
  let lx := length x in
  let lo := if ltb pos base then base else pos in
  let hi0 := add pos len in let hi1 := add base lx in
  let hi := if ltb hi0 hi1 then hi0 else hi1 in
  if leb hi lo then ""%pstring else PrimString.sub x (PrimInt63.sub lo base) (PrimInt63.sub hi lo).
Definition getrange (s : st) (pos len : int) : string :=
  let lF := length (sF s) in let lM := length (sM s) in
  cat (cat (part (sF s) 0 pos len) (part (sM s) lF pos len)) (part (sC s) (add lF lM) pos len).
Definition append (s : st) (p : string) : st :=
  let c := cat (sC s) p in
  if ltb (length c) 1024 then St (sF s) (sM s) c
  else let m := cat (sM s) c in
       if ltb (length m) 32768 then St (sF s) m ""%pstring else St (cat (sF s) m) ""%pstring ""%pstring.
Fixpoint expand (k : nat) (p : string) (len : int) : string :=
  match k with
  | O => PrimString.sub p 0 len
  | S k' => if leb len (length p) then PrimString.sub p 0 len else expand k' (cat p p) len
  end.
Fixpoint scan (fuel : nat) (z : string) (k : int) : int :=
  match fuel with
  | O => k
  | S f => if leb (length z) k then k else if PrimInt63.eqb (get z k) 33 then k else scan f z (add k 1)
  end.
Definition step (fuel : nat) (z : string) (i : int) (s : st) : int * st :=
  let c := get z i in
  if PrimInt63.eqb c 33 then
    if PrimInt63.eqb (get z (add i 1)) 33 then (add i 2, append s "!"%pstring) else (
    let d1 := dval (get z (add i 1)) in
    let d2 := dval (get z (add i 2)) in
    if ltb d1 76 then
      let d3 := dval (get z (add i 3)) in
      let len := add (dval (get z (add i 4))) 5 in
      let dist := add (add (mul d1 7744) (add (mul d2 88) d3)) 1 in
      let avail := if ltb dist len then dist else len in
      let p := expand 8 (getrange s (PrimInt63.sub (total s) dist) avail) len in
      (add i 5, append s p)
    else
      let len := add (dval (get z (add i 3))) 4 in
      let dist := add (add (mul (PrimInt63.sub d1 76) 88) d2) 1 in
      let avail := if ltb dist len then dist else len in
      let p := expand 8 (getrange s (PrimInt63.sub (total s) dist) avail) len in
      (add i 4, append s p))
  else
    let k := scan fuel z (add i 1) in
    (k, append s (PrimString.sub z i (PrimInt63.sub k i))).
Fixpoint inner (fuel : nat) (big : nat) (z : string) (i : int) (s : st) : int * st :=
  match fuel with
  | O => (i, s)
  | S f => if leb (length z) i then (i, s) else let r := step big z i s in inner f big z (fst r) (snd r)
  end.
Fixpoint outer (fuel : nat) (big : nat) (z : string) (i : int) (s : st) : st :=
  match fuel with
  | O => s
  | S f => if leb (length z) i then s else let r := inner big big z i s in outer f big z (fst r) (snd r)
  end.
Fixpoint unary (k : nat) (acc : nat) : nat := match k with O => acc | S k' => unary k' (S (S acc)) end.
Definition n4096 : nat := unary 32 (unary 32 (unary 32 (unary 32 (unary 32 (unary 32 (unary 32 O)))))).
Definition lz_inflate (z : string) : string :=
  let s := outer n4096 n4096 z 4 (St ""%pstring ""%pstring ""%pstring) in
  cat (cat (sF s) (sM s)) (sC s).
(* The "!!" escape, checked: this blob holds back-references and literal '!'s written "!!"; without the escape it does not give the text back. *)
Example escape_check : lz_inflate "##$SLZ check: a!!b!!!!c!!!!!!d!! !s<~!s<6"%pstring = "LZ check: a!b!!c!!!d! LZ check: a!b!!c!!!d! LZ check: a!b!!c!!!d! LZ check: a!b!!c!!!d! LZ check: a!b!!c!!!d! LZ check: a!b!!c!!!d! "%pstring.
Proof. vm_compute. reflexivity. Qed.
End LZ.

Ltac2 lz_vm (s : string) : string :=
  match Pstring.of_string s with
  | None => kr_fail "KReplay.lz: blob is not a valid primitive string"
  | Some ps =>
    let lit := Constr.Unsafe.make (Constr.Unsafe.String ps) in
    let c := Constr.Unsafe.make (Constr.Unsafe.App constr:(LZ.lz_inflate) (Array.make 1 lit)) in
    match Constr.Unsafe.kind (Std.eval_vm None c) with
    | Constr.Unsafe.String r => Pstring.to_string r
    | _ => kr_fail "KReplay.lz: the VM did not return a string literal"
    end
  end.
Ltac2 run1z (tab : string) (secs : string list) (s : string) : unit := run1 tab secs (lz_vm s).
Ltac2 run1z_chk (tab : string) (secs : string list) (s : string) : unit := run1_chk tab secs (lz_vm s).
