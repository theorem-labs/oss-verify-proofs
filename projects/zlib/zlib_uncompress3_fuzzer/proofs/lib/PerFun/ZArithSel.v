(* SPDX-License-Identifier: MIT *)
(* Shared tactics for linear arithmetic goals: a hypothesis selection that clears what the goal does not need before
   the solver runs, the dispatch that each file's own lia entry points call, and the clear that goes with each section
   lemma's `Proof using` line. Nothing here reads a machine state; the solver is Stdlib's micromega (xlia). *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ImgTop.
From Ltac2 Require Ltac2.
(* The selection. A hypothesis is a candidate when its type is an arithmetic atom (a comparison, or an equation in Z,
   nat, N, positive or bool), a conjunction of atoms ("plain"), or atoms under or/iff/not/-> ("logic"; skipped by the
   plain selection, as case splits are what makes the solver slow). From the goal's keys (its local variables, and the
   constants it holds in argument position; numerals are not walked) each round adds every candidate that holds a key,
   and its variables to the keys. A goal without a key takes the newest candidate, whose variables are then the first
   keys; a local definition whose name is reached adds its body's variables. Everything else is cleared. The variables
   of a term come from Rocq's own free-variable sets (Fresh.Free), and the test whether a candidate holds one of them is
   native too (closenl, then is_closed). Constants need a walk of the term (csts, up to [fuel] nodes), so a candidate is
   tested for them only when the goal side holds a constant. In tlia's selection ([follow]) what a round chooses is
   walked too, as its constants become keys for the next round. *)
Module GS4.
Import Ltac2.Ltac2.
Ltac2 kc (r : Std.reference) : constant := match r with Std.ConstRef k => k | _ => Control.throw Not_found end.
Ltac2 ki (r : Std.reference) : inductive := match r with Std.IndRef k => k | _ => Control.throw Not_found end.
Ltac2 kr (r : Std.reference) : constructor := match r with Std.ConstructRef k => k | _ => Control.throw Not_found end.
(* what a candidate's type is made of: r_k and r_i give the kind of a head (1 comparison; 2 not; 3 iff; 4 eq; 5 and; 6
   or; 7 True, False), r_num the types whose equations count, r_lit the constructors of numerals, r_S nat's
   successor *)
Ltac2 Type refs := { r_k : (constant, int) FMap.t; r_i : (inductive, int) FMap.t; r_num : inductive FSet.t;
                     r_lit : constructor FSet.t; r_S : constructor }.
Ltac2 mkrefs () : refs :=
  let k v l m := List.fold_left (fun s r => FMap.add (kc r) v s) m l in
  let i v l m := List.fold_left (fun s r => FMap.add (ki r) v s) m l in
  { r_k := k 1 [reference:(BinInt.Z.le); reference:(BinInt.Z.lt); reference:(BinInt.Z.ge); reference:(BinInt.Z.gt);
                reference:(Init.Peano.lt); reference:(Init.Peano.ge); reference:(Init.Peano.gt);
                reference:(BinNat.N.le); reference:(BinNat.N.lt); reference:(BinInt.Z.divide)]
             (k 2 [reference:(Init.Logic.not)]
               (k 3 [reference:(Init.Logic.iff)] (FMap.empty FSet.Tags.constant_tag)));
    r_i := i 1 [reference:(Init.Peano.le)] (i 4 [reference:(Init.Logic.eq)] (i 5 [reference:(Init.Logic.and)]
             (i 6 [reference:(Init.Logic.or)] (i 7 [reference:(Init.Logic.True); reference:(Init.Logic.False)]
               (FMap.empty FSet.Tags.inductive_tag)))));
    r_num := List.fold_left (fun s r => FSet.add (ki r) s) (FSet.empty FSet.Tags.inductive_tag)
               [reference:(BinNums.Z); reference:(Init.Datatypes.nat); reference:(BinNums.N);
                reference:(BinNums.positive); reference:(Init.Datatypes.bool)];
    r_lit := List.fold_left (fun s r => FSet.add (kr r) s) (FSet.empty FSet.Tags.constructor_tag)
               [reference:(BinNums.Zpos); reference:(BinNums.Zneg); reference:(BinNums.xI); reference:(BinNums.xO);
                reference:(BinNums.Npos)];
    r_S := kr reference:(Init.Datatypes.S) }.
(* 0: no atom; 1: plain (atoms, True, False under and); 2: logic (atoms under or/iff/not/->, or mixed with others) *)
Ltac2 rec cls (f : refs) (t : constr) : int :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
      let code := match Constr.Unsafe.kind h with
        | Constr.Unsafe.Constant c _ => FMap.find_opt c (f.(r_k))
        | Constr.Unsafe.Ind i _ => FMap.find_opt i (f.(r_i))
        | _ => None
        end in
      match code with
      | None => 0
      | Some code =>
          if Int.equal code 1 then 1
          else if Int.equal code 4 then
            match Constr.Unsafe.kind (Array.get args 0) with
            | Constr.Unsafe.Ind j _ => if FSet.mem j (f.(r_num)) then 1 else 0
            | _ => 0
            end
          else if Int.equal code 5 then
            let a := cls f (Array.get args 0) in
            let b := cls f (Array.get args 1) in
            if Int.equal a 1 then (if Int.equal b 1 then 1 else 2)
            else if Int.equal a 2 then 2 else if Int.equal b 0 then 0 else 2
          else if Int.equal code 2 then (if Int.equal (cls f (Array.get args 0)) 0 then 0 else 2)
          else if Int.equal (cls f (Array.get args 0)) 0 then
            (if Int.equal (cls f (Array.get args 1)) 0 then 0 else 2)
          else 2
      end
  | Constr.Unsafe.Prod b c =>
      if Constr.Unsafe.is_closed c then
        (if Int.equal (cls f (Constr.Binder.type b)) 0 then (if Int.equal (cls f c) 0 then 0 else 2) else 2)
      else 0
  | Constr.Unsafe.Ind i _ =>
      match FMap.find_opt i (f.(r_i)) with Some k => if Int.equal k 7 then 1 else 0 | None => 0 end
  | _ => 0
  end.
(* the constants in argument position of a term, up to [fuel] nodes; numerals are not walked *)
Ltac2 rec csts (f : refs) (fuel : int ref) (s : constant FSet.t ref) (head : bool) (t : constr) : unit :=
  if Int.le (Ref.get fuel) 0 then () else
  (Ref.set fuel (Int.sub (Ref.get fuel) 1);
   match Constr.Unsafe.kind t with
   | Constr.Unsafe.App h args =>
       match Constr.Unsafe.kind h with
       | Constr.Unsafe.Constant _ _ => Array.iter (csts f fuel s false) args
       | Constr.Unsafe.Constructor c _ =>
           if FSet.mem c (f.(r_lit)) then ()
           else if Constructor.equal c (f.(r_S)) then csts f fuel s false (Array.get args 0)
           else Array.iter (csts f fuel s false) args
       | _ => csts f fuel s true h; Array.iter (csts f fuel s false) args
       end
   | Constr.Unsafe.Constant c _ => if head then () else Ref.set s (FSet.add c (Ref.get s))
   | Constr.Unsafe.Prod b c => csts f fuel s false (Constr.Binder.type b); csts f fuel s false c
   | Constr.Unsafe.Lambda b c => csts f fuel s false (Constr.Binder.type b); csts f fuel s false c
   | Constr.Unsafe.Cast c _ _ => csts f fuel s head c
   | Constr.Unsafe.LetIn _ v c => csts f fuel s false v; csts f fuel s false c
   | Constr.Unsafe.Proj _ _ c => csts f fuel s false c
   | _ => ()
   end).
Ltac2 csts_of (f : refs) (fuel : int) (t : constr) : constant FSet.t :=
  let s := Ref.ref (FSet.empty FSet.Tags.constant_tag) in csts f (Ref.ref fuel) s false t; Ref.get s.

(* a set of variables answers one question here: is [id] in it (a fresh name for [id] is then another one) *)
Ltac2 mem (s : Fresh.Free.t) (id : ident) : bool := Bool.neg (Ident.equal (Fresh.fresh s id) id).
(* the keys; [follow]: also the constants of what a round adds become keys (tlia's selection) *)
Ltac2 Type keys := { k_follow : bool; mutable k_ids : Fresh.Free.t; mutable k_cs : constant FSet.t }.
Ltac2 add_keys (f : refs) (k : keys) (fuel : int) (t : constr) : unit :=
  k.(k_ids) := Fresh.Free.union (Fresh.Free.of_constr t) (k.(k_ids));
  if k.(k_follow) then k.(k_cs) := FSet.union (csts_of f fuel t) (k.(k_cs)) else ().
Ltac2 Type hrec := { h_id : ident; h_ty : constr; h_cls : int; mutable h_in : bool }.
Ltac2 Type lrec := { l_id : ident; l_body : constr; mutable l_done : bool }.
Ltac2 add_lets (f : refs) (lets : lrec list) (k : keys) : unit :=
  let step () := List.iter (fun (l : lrec) =>
    if l.(l_done) then () else if mem (k.(k_ids)) (l.(l_id)) then
      (l.(l_done) := true; add_keys f k 400 (l.(l_body))) else ()) lets in
  match lets with [] => () | _ :: _ => step (); step () end.

(* [names]: the variables that some candidate or the goal holds (all of them when there is a local definition) *)
Ltac2 rec rounds (f : refs) (names : ident list) (hs : hrec list) (lets : lrec list) (k : keys) (n : int) : unit :=
  if Int.le n 0 then () else
  let idl := List.filter (mem (k.(k_ids))) names in
  let cs := k.(k_cs) in
  let noid := List.is_empty idl in
  let nocs := FSet.is_empty cs in
  let grew := Ref.ref false in
  List.iter (fun h =>
    if h.(h_in) then () else
    let m := if (if noid then false else Bool.neg (Constr.Unsafe.is_closed (Constr.Unsafe.closenl idl 1 (h.(h_ty)))))
             then true
             else if nocs then false else Bool.neg (FSet.is_empty (FSet.inter (csts_of f 4000 (h.(h_ty))) cs)) in
    if m then
      (h.(h_in) := true; Ref.set grew true;
       (* the keys of what the last round adds would only serve a further round *)
       if Int.equal n 1 then () else add_keys f k 4000 (h.(h_ty)))
    else ()) hs;
  if Ref.get grew then (if Int.equal n 1 then () else (add_lets f lets k; rounds f names hs lets k (Int.sub n 1)))
  else ().

(* Clear what the selection leaves out.  [plain]: plain candidates only; [follow]: as in [keys]; [n]: rounds; [cap]:
   with more chosen logic hypotheses than this, fail (each disjunction doubles the solver's work). *)
Ltac2 keep (plain : bool) (follow : bool) (n : int) (cap : int) : unit :=
  let f := mkrefs () in
  let g := Control.goal () in
  let hy := Control.hyps () in
  let gs := Fresh.Free.of_constr g in
  (* a variable of the class imgTopT (the image's end) is no key: every range fact of a walk names it *)
  let zt := ki reference:(ImgTop.imgTopT) in
  let names := List.map_filter (fun (id, _, ty) => match Constr.Unsafe.kind ty with
    | Constr.Unsafe.Ind i _ => if Ind.equal i zt then None else Some id | _ => Some id end) hy in
  let cs := csts_of f 400 g in
  let nocs := FSet.is_empty cs in
  (* a comparison of closed terms that holds by computation needs no hypothesis; one that needs a hypothesis is left
     to a later try *)
  if (if plain then (if nocs then (if Constr.Unsafe.is_closed (Constr.Unsafe.closenl names 1 g) then
        match Constr.Unsafe.kind g with Constr.Unsafe.App _ _ => Int.equal (cls f g) 1 | _ => false end
        else false) else false) else false)
  then Std.clear names else
  let lets := Ref.ref [] in
  let hs := List.map_filter (fun (id, body, ty) =>
    match body with
    | Some b => Ref.set lets ({ l_id := id; l_body := b; l_done := false } :: Ref.get lets); None
    | None =>
        let c := cls f ty in
        if (if plain then Int.equal c 1 else Bool.neg (Int.equal c 0))
        then Some { h_id := id; h_ty := ty; h_cls := c; h_in := false } else None
    end) hy in
  let lets := Ref.get lets in
  let names := match lets with
    | [] => let all := List.fold_left (fun a h => Fresh.Free.union (Fresh.Free.of_constr (h.(h_ty))) a) gs hs in
            List.filter (mem all) names
    | _ :: _ => names
    end in
  let k := { k_follow := follow; k_ids := gs; k_cs := cs } in
  add_lets f lets k;
  (if (if nocs then Bool.neg (List.exist (mem (k.(k_ids))) names) else false) then
     match List.rev hs with
     | [] => ()
     | h :: _ => h.(h_in) := true; add_keys f k 4000 (h.(h_ty)); add_lets f lets k
     end
   else ());
  rounds f names hs lets k n;
  let nlog := List.fold_left (fun a h =>
    if h.(h_in) then (if Int.equal (h.(h_cls)) 2 then Int.add a 1 else a) else a) 0 hs in
  (* Two rounds (gs4_m2) that chose no logic hypothesis fail here, and gdisp goes on to its next try: gs4_p2, which
     gdisp tried just before, chose the same hypotheses, or, for a comparison of closed terms, none. *)
  if (if plain then false else if follow then false else if Int.equal n 2 then Int.equal nlog 0 else false)
  then Control.zero (Tactic_failure None) else
  if Int.lt cap nlog then Control.zero (Tactic_failure None) else
  (* kept: the chosen hypotheses, the goal's variables, and what their types and bodies hold, newest first *)
  let kept := Ref.ref (List.fold_left (fun a h => if h.(h_in) then Fresh.Free.add (h.(h_id)) a else a) gs hs) in
  let cl := List.fold_left (fun acc (id, body, ty) =>
    if mem (Ref.get kept) id then
      (Ref.set kept (Fresh.Free.union (Fresh.Free.of_constr ty) (Ref.get kept));
       match body with
       | Some b => Ref.set kept (Fresh.Free.union (Fresh.Free.of_constr b) (Ref.get kept))
       | None => ()
       end;
       acc)
    else id :: acc) [] (List.rev hy) in
  match cl with
  | [] => ()
  | _ :: _ =>
      (* a section variable may be needed by a constant that the occurrence test cannot see: then Rocq's own keep *)
      Control.once (fun () => Control.plus (fun () => Std.clear cl) (fun _ =>
        Std.keep (List.filter (mem (Ref.get kept)) (List.map (fun (id, _, _) => id) hy))))
  end.
(* p: plain candidates only; m: plain and logic, in any number; c: plain and up to four logic; t: as c, and the
   constants of what a round adds become keys *)
Ltac2 keep_p (n : int) : unit := Control.enter (fun () => keep true false n 0).
Ltac2 keep_m (n : int) : unit := Control.enter (fun () => keep false false n 1000).
Ltac2 keep_c (n : int) : unit := Control.enter (fun () => keep false false n 4).
Ltac2 keep_t (n : int) : unit := Control.enter (fun () => keep false true n 4).
End GS4.
(* the number is the rounds *)
Ltac gs4_p2 := ltac2:(GS4.keep_p 2).
Ltac gs4_p3 := ltac2:(GS4.keep_p 3).
Ltac gs4_p6 := ltac2:(GS4.keep_p 6).
Ltac gs4_m2 := ltac2:(GS4.keep_m 2).
Ltac gs4_m3 := ltac2:(GS4.keep_m 3).
Ltac gs4_c3 := ltac2:(GS4.keep_c 3).
Ltac gs4_t2 := ltac2:(GS4.keep_t 2).
Ltac gs4_t3 := ltac2:(GS4.keep_t 3).
(* zify without saturation, and the solver *)
Ltac gtail_lite := intros; Zify.zify_pre_hook; Zify.zify_elim_let; Zify.zify_op; Zify.zify_iter_specs;
  Zify.zify_post_hook; xlia zchecker.
(* Stdlib's own lia body (Stdlib.micromega.Lia), named once: the last try of gdisp and of gdisp_t_core *)
Ltac zs_lia_stdlib := Zify.zify; xlia zchecker.
(* lia with the plain selection only: the cheap first try *)
Ltac zs_lia_plain := gs4_p2; gtail_lite.
(* The dispatch of lia's entry points, cheapest try first: the plain hypotheses that two rounds reach; with them, the
   logic hypotheses that two rounds reach; the plain ones that six rounds reach (a chain of bounds through several
   variables); plain and logic ones of three rounds, with all of zify; then Stdlib's lia with every hypothesis.  The
   tries before the last one only clear hypotheses: what they prove follows from the context, and a goal that needs
   more reaches the last try.  So the order changes the time, not what can be proved.  The number of logic hypotheses
   is not limited: a goal that two memory ranges do not meet, over a region known by a disjunction, needs five or more,
   and lia with every hypothesis splits on all of them.  [orig], the entry point's own body, is not run: the entry
   points' bodies are clears followed by lia, and the last try does all that such a body can.  An entry point whose
   body does more than that must not come through here. *)
Ltac gdisp orig :=
  first [ zs_lia_plain
        | gs4_m2; gtail_lite
        | gs4_p6; gtail_lite
        | gs4_m3; zs_lia_stdlib
        | zs_lia_stdlib ].
(* The dispatch of StoreFast's tlia and LiaTier0U's tlia_u: the plain selection; then up to four logic hypotheses;
   then three rounds and all of zify on the shown hypotheses after [unhide] (StoreFast.sf_unhide); then fail, as
   tlia's own body ends.  With no try on the whole context at the end, the two later selections also follow the
   constants of what they add. *)
Ltac gdisp_t_core unhide orig :=
  first [ zs_lia_plain
        | gs4_t2; gtail_lite
        | unhide; gs4_t3; zs_lia_stdlib ].
(* With `Proof using <list>` on each section lemma (the list its proof uses), pin_clear clears the other section
   variables from the proof's context at its start, so that no tactic can use them and change the lemma's statement
   when the section closes (this Rocq has no "Proof Using Clear Unused" flag). A section definition (Let) stays when
   every hypothesis it mentions stays: a section lemma the proof applies may need it in the context, and a Let does
   not enter the closure. *)
Module PinC.
Import Ltac2.Ltac2.
Ltac2 mem_id (x : ident) (l : ident list) : bool := List.exist (fun y => Ident.equal x y) l.
Ltac2 occurs (h : ident) (t : constr) : bool := Bool.neg (Constr.Unsafe.is_closed (Constr.Unsafe.closenl [h] 1 t)).
Ltac2 rec keep_lets (all : (ident * constr option * constr) list) (hs : (ident * constr option * constr) list)
    (k : ident list) : ident list :=
  match hs with
  | [] => k
  | x :: rest =>
      match x with
      | (h, b, ty) =>
          if mem_id h k then keep_lets all rest k else
          match b with
          | Some body =>
              let bad := List.exist (fun y => match y with (h2, _, _) =>
                           if mem_id h2 k then false else Bool.or (occurs h2 body) (occurs h2 ty) end) all in
              if bad then keep_lets all rest k else keep_lets all rest (h :: k)
          | None => keep_lets all rest k
          end
      end
  end.
(* only section variables are cleared (a name the nametab gives as a variable); the lemma's own binders, which the
   statement introduces, stay *)
Ltac2 is_secvar (h : ident) : bool :=
  match Env.get [h] with
  | Some r => match r with Std.VarRef _ => true | _ => false end
  | None => false
  end.
(* the others are cleared newest first, one at a time; one the goal depends on (also through a section constant,
   which the occurrence test cannot see) cannot be cleared and stays *)
Ltac2 pin_clear (ids : ident list) : unit :=
  Control.enter (fun () =>
    let hs := Control.hyps () in
    let k := keep_lets hs hs ids in
    let cl := List.map (fun y => match y with (h, _, _) => h end)
                (List.filter (fun y => match y with (h, _, _) => Bool.and (Bool.neg (mem_id h k)) (is_secvar h) end) hs)
                  in
    List.iter (fun h => match Control.case (fun () => Std.clear [h]) with
                        | Val _ => ()
                        | Err _ => ()
                        end) (List.rev cl)).
End PinC.
