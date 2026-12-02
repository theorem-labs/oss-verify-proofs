(* [comment removed for export] *)
From Stdlib Require Import ZArith Lia.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.S1 Require Import PropExec.
(* [comment removed for export] *)
Global Unset Lia Cache. Global Unset Nia Cache. Global Unset Nra Cache.

Module LiaFastDeps.
Import Ltac2.Ltac2.
Ltac2 is_section_hyp (h : ident) : bool :=
  match Env.get [h] with
  | Some r => match r with Std.VarRef _ => true | _ => false end
  | None => false
  end.
Ltac2 deps () : unit :=
  Control.enter (fun () =>
    let hs := Control.hyps () in
    let (sec, loc) := List.partition (fun (p : ident * constr option * constr) => let (h, _, _) := p in is_section_hyp h) hs in
    match sec with
    | [] => ()
    | _ :: _ =>
      let locids := List.map (fun (p : ident * constr option * constr) => let (h, _, _) := p in h) loc in
      let x := Fresh.in_goal @liafast_dep in
      Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier x))) 'True
                    (Some (fun () => Std.clear locids; ltac1:(Zify.zify); exact I)));
      Std.clear [x]
    end).
(* [comment removed for export] *)
Ltac2 keep_section () : unit :=
  Control.enter (fun () =>
    let sec := List.filter (fun (p : ident * constr option * constr) => let (h, _, _) := p in is_section_hyp h) (Control.hyps ()) in
    Std.keep (List.map (fun (p : ident * constr option * constr) => let (h, _, _) := p in h) sec)).
End LiaFastDeps.
Ltac liafast_deps := idtac; ltac2:(LiaFastDeps.deps ()).
Ltac liafast_keep_section := idtac; ltac2:(LiaFastDeps.keep_section ()).

(* [comment removed for export] *)
Ltac lia_old :=
  tryif noncert_goal_has_var then (Zify.zify; xlia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xlia zchecker] | Zify.zify; xlia zchecker ].

Ltac liafast_clear_all := let X := fresh "liafast" in pose proof I as X; clear - X.
(* [comment removed for export] *)
Ltac liafast_is_nat_lit n := lazymatch n with O => idtac | S ?m => liafast_is_nat_lit m end.
Ltac liafast_fold_ofnat :=
  repeat match goal with
  | |- context [Z.of_nat ?n] =>
      liafast_is_nat_lit n;
      let z := eval vm_compute in (Z.of_nat n) in
      change (Z.of_nat n) with z
  end.
Ltac lia_fast :=
  tryif noncert_goal_has_var
  then first [ solve [ intros; liafast_deps; xlia zchecker ]
             | solve [ intros; liafast_deps; liafast_fold_ofnat; xlia zchecker ]
             | Zify.zify; xlia zchecker ]
  else first [ solve [ liafast_clear_all; liafast_fold_ofnat; xlia zchecker ]
             | solve [ liafast_clear_all; Zify.zify; xlia zchecker ]
             | solve [ noncert_clear_all; Zify.zify; xlia zchecker ]
             | Zify.zify; xlia zchecker ].
Ltac lia ::= lia_fast.
