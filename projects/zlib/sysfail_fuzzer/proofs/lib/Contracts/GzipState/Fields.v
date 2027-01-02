(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Resource Factor Handle Slice Conditional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Field.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.

(* Padding and the two cursor values remain existentially quantified in the
   representation. Neither offset depends on their values. *)
Definition project segs m p g have pad next pos fd path tail :
  Factor.factor
    (rw_cells segs m p
      (C4 have :: CB 4 pad :: C8 next :: C8 pos :: word32 (gz_mode g) ::
       C4 fd :: C8 path :: word32 (gz_size g) :: tail))
    (holds (fields segs p g) m).
Proof.
  refine (Conditional.iff_resource (view segs p g m) _).
  refine (Factor.pair (Slice.field segs m p
    [C4 have; CB 4 pad; C8 next; C8 pos; word32 (gz_mode g); C4 fd; C8 path]
    (word32 (gz_size g)) tail) _).
  cbn [Factor.rest Slice.field].
  exact (Factor.later _ (Slice.field segs m p [C4 have; CB 4 pad; C8 next; C8 pos]
    (word32 (gz_mode g)) [C4 fd; C8 path])).
Defined.

Ltac parts :=
  repeat lazymatch goal with
  | |- Factor.factor (exists _, _) _ => apply Field.exists_part; intro
  end;
  apply Factor.earlier;
  lazymatch goal with
  | |- Factor.factor (?Cells /\ ?P) (holds (Resource.footprint
         (Resource.Build_resource (fields ?segs ?p ?g) ?watch)) ?m) =>
    let found := constr:(ltac:(apply project) :
      Factor.factor Cells (holds (fields segs p g) m)) in
    let extra := constr:(ltac:(first [exact (Factor.empty _) | Factor.select_fact]) :
      Factor.factor P (holds watch m)) in
    exact (Factor.pair (Factor.later P found) (Factor.earlier _ extra))
  end.

Ltac writer handle rep :=
  apply Factor.later; unfold handle; apply Factor.earlier; apply Factor.later;
  unfold rep; parts.

Ltac returned rep Rep :=
  unfold rep in Rep;
  repeat match type of Rep with ex _ => destruct Rep as [? Rep] end;
  destruct Rep as [_ [Rep _]];
  let ty := type of Rep in
  lazymatch goal with
  | |- holds ?X ?m =>
    let f := constr:(ltac:(apply project) : Factor.factor ty (holds X m)) in
    exact (proj2 (proj1 (Factor.split_iff f) Rep))
  end.

Ltac after_write handle rep :=
  lazymatch goal with
  | K : context [handle] |- _ =>
      let H := fresh in destruct K as [_ [H _]]; returned rep H
  end.

Ltac extract rep :=
  let rec walk :=
    lazymatch goal with
    | |- Factor.factor (?X /\ ?Y) _ =>
       lazymatch X with
       | context [rep] => apply Factor.later; walk
       | _ => apply Factor.earlier; walk
       end
    | |- Factor.factor _ _ => unfold rep; parts
    end in walk.

Ltac recover rep :=
  lazymatch goal with
  | H : context [rep] |- _ =>
      let rec find R :=
        lazymatch type of R with
        | ?X /\ ?Y =>
          let G := fresh in
          lazymatch X with
          | context [rep] => destruct R as [G _]; find G
          | _ => destruct R as [_ G]; find G
          end
        | _ => returned rep R
        end in find H
  end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Leaf Operation Hooked.

(* Keep the signature, the native premises and the address of the stream
   explicit. Only unpack the ABI tuple and memory witnesses here. *)
Ltac bind_fields model abi segs addr stream regs pre check result :=
  refine (Spec.bind model abi segs addr check result _ _);
  [ let t := fresh "t" in intro t;
    change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (fields segs (addr t) (stream t)) (check t))) (Leaf.mem (regs t))))
  | let H := fresh "Post" in let ms := fresh "ms" in
    let args := fresh "args" in let t := fresh "t" in
    intros t [args ms] H;
    repeat (let ty := type of args in lazymatch eval hnf in ty with
           | prod _ _ => destruct args as [args ?]
           end);
    hnf in H; cbn [fst snd] in H; Operation.expose_memory H ms ].

Ltac direct model abi segs addr stream regs pre value :=
  bind_fields model abi segs addr stream regs pre (fun _ : Hooked.context abi => emp)
    (fun out : Hooked.response abi => value (fst (fst (fst out)))).

Ltac checked model abi segs addr stream regs pre value :=
  bind_fields model abi segs addr stream regs pre (fun t : Hooked.context abi => Handle.checked segs (addr t) 248)
    (fun out : Hooked.response abi => value (fst (fst (fst (fst out))))).
