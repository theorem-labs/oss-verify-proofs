(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, module paths for zlib/checksum_fuzzer *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). This change also deletes one of its test Goals; 4 duplicate tactics deleted (one copy of each is
   kept in asan_agrees_alloc_forced_only/PropExec.v); 4 references to a deleted copy re-pointed (lia_clear_all to
   noncert_clear_all, lia_closed_has_var to noncert_goal_has_var). *)
(* Modified by Theorem Labs, 2026-12: its redefinition of lia made Local; 1 Local redefinition of a
   tactic from Stdlib's Lia, so its proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LiaFast.v, SHA-256
   796953baf2c24c5c3f8a3a360423152ddf0df46ffdd4eb4c9d56dff7ebb95f11; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LiaFast.v, SHA-256
   8af2ca2f28c1d8a39a22d9b4b7067809a6cf7ffc81afc11f315c577c76a41335; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith Lia.
From Stdlib Require Import PreOmega.
From Ltac2 Require Ltac2.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import PropExec.
Local Ltac Lia.nia ::= nia_of_propexec.
Global Unset Lia Cache. Global Unset Nia Cache. Global Unset Nra Cache.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Module LiaFastDeps.
Import Ltac2.Ltac2.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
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
Ltac2 keep_section () : unit :=
  Control.enter (fun () =>
    let sec := List.filter (fun (p : ident * constr option * constr) => let (h, _, _) := p in is_section_hyp h) (Control.hyps ()) in
    Std.keep (List.map (fun (p : ident * constr option * constr) => let (h, _, _) := p in h) sec)).
End LiaFastDeps.
Ltac liafast_deps := idtac; ltac2:(LiaFastDeps.deps ()).
Ltac liafast_keep_section := idtac; ltac2:(LiaFastDeps.keep_section ()).
Ltac liafast_clear_all := let X := fresh "liafast" in pose proof I as X; clear - X.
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
Local Ltac lia ::= lia_fast.
Local Ltac lia ::= gdisp ltac:(lia_fast).
Ltac lia_mod := Z.to_euclidean_division_equations; lia.
Module LiaFastL2.
  Import Ltac2.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
  Ltac2 rec arith_prop (ty : constr) : bool :=
    lazy_match! ty with
    | ?a /\ ?b => Bool.and (arith_prop a) (arith_prop b)
    | ?a \/ ?b => Bool.and (arith_prop a) (arith_prop b)
    | ?a <-> ?b => Bool.and (arith_prop a) (arith_prop b)
    | ~ ?a => arith_prop a
    | ?a -> ?b => Bool.and (arith_prop a) (arith_prop b)
    | True => true
    | False => true
    | @eq Z _ _ => true
    | @eq nat _ _ => true
    | @eq N _ _ => true
    | @eq positive _ _ => true
    | @eq bool _ _ => true
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | N.le _ _ => true | N.lt _ _ => true | N.ge _ _ => true | N.gt _ _ => true
    | Z.divide _ _ => true
    | _ => false
    end.
  Ltac2 arith_hyp (h : ident * constr option * constr) : bool :=
    let (_, body, ty) := h in
    match body with
    | Some _ => true
    | None => arith_prop ty
    end.
  Ltac2 prune_arith_ctx1 () :=
    let hs := Control.hyps () in
    let ids := List.map (fun (h : ident * constr option * constr) => let (id, _, _) := h in id)
                 (List.filter arith_hyp hs) in
    Std.keep ids.
  Ltac2 prune_arith_ctx0 () := Control.enter prune_arith_ctx1.
  Ltac2 is_arith (t : constr) : bool :=
    lazy_match! t with
    | _ /\ _ => true | _ <-> _ => true | _ = _ => true | _ <> _ => true | ~ _ => true
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | N.le _ _ => true | N.lt _ _ => true | Pos.le _ _ => true | Pos.lt _ _ => true
    | _ \/ _ => true
    | Z => true | nat => true | N => true | positive => true
    | _ => false
    end.
  Ltac2 prune () :=
    List.iter (fun h => match h with (id, _, ty) =>
                 if is_arith ty then () else
                 match Control.case (fun () => Std.clear [id]) with
                 | Val _ => () | Err _ => () end end)
              (List.rev (Control.hyps ())).
End LiaFastL2.
Ltac prune_arith_ctx := ltac2:(LiaFastL2.prune_arith_ctx0 ()).
Ltac alia := prune_arith_ctx; lia.
Ltac ania := prune_arith_ctx; nia.
Ltac flia_prune1 := ltac2:(Ltac2.Control.enter LiaFastL2.prune).
Ltac flia_clear_mod0 := repeat match goal with H : (_ mod _ = 0)%Z |- _ => clear H end.
Ltac flia1 :=
  flia_prune1;
  first [ solve [flia_clear_mod0; Zify.zify; xlia zchecker]
        | lazymatch goal with
          | |- context [Z.modulo _ _] => Zify.zify; xlia zchecker
          | |- context [Z.div _ _] => Zify.zify; xlia zchecker
          end ].
Ltac flia_lin :=
  lazymatch goal with
  | |- context [Z.modulo _ _] => fail
  | |- context [Z.div _ _] => fail
  | _ => flia_prune1;
         repeat match goal with
                | H : context [Z.modulo _ _] |- _ => clear H
                | H : context [Z.div _ _] |- _ => clear H
                end;
         Zify.zify; xlia zchecker
  end.
Ltac flia_full1 := flia_prune1; Zify.zify; xlia zchecker.
Ltac flia2 := first [ solve [flia_lin] | flia_full1 ].
Ltac clia :=
  tryif noncert_goal_has_var then (Zify.zify; xlia zchecker)
  else first [ solve [noncert_clear_all; Zify.zify; xlia zchecker]
             | Zify.zify; xlia zchecker ].
Ltac is_zlit t :=
  lazymatch t with
  | Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac
  | Z.pow ?a ?b => is_zlit a; is_zlit b
  | Z.add ?a ?b => is_zlit a; is_zlit b
  | Z.sub ?a ?b => is_zlit a; is_zlit b
  | Z.mul ?a ?b => is_zlit a; is_zlit b
  | Z.opp ?a => is_zlit a
  | Z.of_nat ?n => is_nlit n
  end
with is_nlit t :=
  lazymatch t with
  | O => idtac | S ?n => is_nlit n
  | Nat.add ?a ?b => is_nlit a; is_nlit b
  end.
Ltac zlit :=
  lazymatch goal with
  | |- ?a /\ ?b => split; zlit
  | |- (?a <= ?b)%Z => is_zlit a; is_zlit b; apply (proj1 (Z.leb_le a b)); vm_compute; reflexivity
  | |- (?a < ?b)%Z => is_zlit a; is_zlit b; apply (proj1 (Z.ltb_lt a b)); vm_compute; reflexivity
  | |- (?a <= ?b)%nat => is_nlit a; is_nlit b; apply (proj1 (PeanoNat.Nat.leb_le a b)); vm_compute; reflexivity
  | |- (?a < ?b)%nat => is_nlit a; is_nlit b; apply (proj1 (PeanoNat.Nat.ltb_lt a b)); vm_compute; reflexivity
  | |- @eq Z ?a ?b => first [is_zlit a; is_zlit b; vm_compute; reflexivity | ring]
  end.
#[export] Hint Extern 9 (BvWf _ _) => solve_BvWf_fast : typeclass_instances.
Module LiaFastSelfTest.
  Local Open Scope Z_scope.
Local Ltac Lia.lia ::= gdisp ltac:(lia_noncert).
  Goal forall (x y : Z) (l : list Z) (b : bool),
    length l = 3%nat -> b = true -> 0 <= x -> x < y -> x < y + 1.
  Proof. intros. alia. Qed.
  Goal forall (x y : Z) (l : list Z), length l = 3%nat -> 0 <= x -> x < y -> x * x < y * y.
  Proof. intros. ania. Qed.
  Goal forall x : Z, 0 <= x -> x mod 4 = 0 -> exists q, x = 4 * q.
  Proof. intros x Hx Hm. exists (x / 4). lia_mod. Qed.
  Goal forall (x : Z) (l : list Z), length l = 2%nat -> 5 <= x -> x mod 8 = 0 -> 8 <= x.
  Proof. intros. flia2. Qed.
  Goal forall (x : Z) (l : list Z), length l = 2%nat -> 5 <= x -> x < 7 -> x <= 6.
  Proof. intros. flia_lin. Qed.
  Goal forall (x : Z), 5 <= x -> x mod 8 = 0 -> x / 8 >= 1.
  Proof. intros. flia1. Qed.
  Goal (2 ^ 17 + 20 <= 2 ^ 64)%Z /\ (5 < 41)%nat.
  Proof. zlit. Qed.
  Goal forall (x : Z) (H : x = 3), (1 <= 8)%Z.
  Proof. intros. clia. Qed.
  Goal forall (x : Z) (H : x = 3), (1 <= x)%Z.
  Proof. intros. clia. Qed.
  Goal BvWf 64%N 3%Z.
  Proof. solve_BvWf_fast. Qed.
  Goal BvWf 8%N 255%Z.
  Proof. typeclasses eauto. Qed.
End LiaFastSelfTest.
