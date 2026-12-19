(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Exec Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Factor Preserve Operation Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Allocator Require Import Spec.
Local Open Scope Z_scope.

Record site := here {
  world : dstate bptr DslZlibS.zt DslZlibS.zobj;
  process : PState; blocks : list block; r : registers;
  low : Z; aux : Z; count : Z; width : Z; errno : word
}.
Definition input t := allocate (count t) (width t) (d_sched32 (world t)) (d_alloc_n (world t)).

Section Direct.
Context {rc : runConstT}.
Variable segs : list Segment.
Variable client : list block -> Z -> Z -> Prop.
Variable writes : Z -> Prop.
Definition changes t := Preserve.footprint (client (blocks t) (bv_unsigned (x2 (r t)))) writes.
Variable initial : site -> machine_state.

(* A scheduled denial does not enter malloc. When it does enter, the
   underlying raw allocator specifies the continuation only for Some. *)
Definition granted (t : site) n (Q : bptr * PState * machine_state -> Prop) :=
  implM segs (raw_malloc n) (process t)
    (fun o st ms => match o with
    | None => True
    | Some p => evt segs (fun final => Q (p,st,final)) ms
    end) (initial t).
Definition denied (t : site) (_ : Z) Q := evt segs Q (initial t).

Lemma granted_mono t n Q Q' :
  granted t n Q -> (forall r, Q r -> Q' r) -> granted t n Q'.
Proof.
  intros Run K. eapply implM_mono; [exact Run|].
  intros [p|] st ms H; [eapply evt_mono; [exact H|intros final V; exact (K _ V)]|exact I].
Qed.

Definition path {R : Type} (run : site -> Z -> (R -> Prop) -> Prop) (after : R -> heap)
    (mono : forall t n Q Q', run t n Q -> (forall r, Q r -> Q' r) -> run t n Q')
    (pre : site -> Prop) (post : site -> R -> Prop)
    (keep : forall t r', post t r' -> modifies (changes t) (mem (r t)) (after r')) :
    Hooked.layout request Z :=
  {| Hooked.context := site; Hooked.response := R; Hooked.argument := input;
     Hooked.memory := fun t => mem (r t); Hooked.scratch := changes;
     Hooked.run := run; Hooked.valid := pre; Hooked.returns := post;
     Hooked.after := after; Hooked.mono := mono; Hooked.preserve := keep |}.

Definition refusal := path denied ms_mem (fun _ _ _ _ => evt_mono segs _ _ _).
Definition allocation := path granted (fun r => ms_mem (snd r)) granted_mono.
End Direct.

Ltac signature_at native t :=
  let s := constr:(r t) in
  at_arguments native (world t,process t,blocks t,mem s,
    x1 s,x2 s,x3 s,x4 s,x5 s,x6 s,x7 s,x8 s,x9 s,x10 s,
    x13 s,x14 s,x15 s,x16 s,x17 s,x18 s,x19 s,x20 s,x21 s,x22 s,x23 s,x24 s,x25 s,
    x26 s,x27 s,x28 s,x29 s,x30 s,x31 s,fr s,fc s,low t,aux t,count t,width t,errno t).

Ltac read_start ty :=
  split_statement ty ltac:(fun _ last => lazymatch last with | ?exec ?post ?ms => exact ms end).
Ltac read_denied ty final :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with | evt _ ?post _ => exact (post final) end).
Ltac read_granted ty result :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?exec ?post ?ms =>
        let returned := eval cbv beta iota in (post (Some (fst (fst result))) (snd (fst result)) ms) in
        lazymatch returned with | evt _ ?k _ => exact (k (snd result)) end
    end).
Ltac invoke contract d st bs lo ab n w e :=
  pack_premises ltac:(fun facts =>
    with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ contract (here d st bs rs lo ab n w e) facts))).

Ltac expose H ms :=
  hnf in H; cbn [fst snd] in H; Operation.expose_memory H ms.
Ltac frame keep :=
  intros t out H;
  first [destruct out as [[ptr st] ms]; expose H ms | expose H out];
  apply Preserve.preserve; intros a B C D;
  match goal with R : keep _ _ _ _ _ |- _ => exact (proj1 (R a B C D)) end.
Ltac supply valid pre :=
  intro t;
  cbn [Hooked.valid Hooked.argument Hooked.memory refusal allocation path input
    Resource.footprint Resource.own Resource.both Resource.payload Resource.watch
    schedule Handle.fields words counter mask holds emp];
  unfold valid, pre, VmRep.aef_cells; Factor.gather.
Ltac recover :=
  cbv zeta; intros t out H;
  first [destruct out as [[ptr st] ms]; expose H ms | expose H out];
  match goal with R : context [@VmRep.aef_cells] |- _ => exact (proj1 (proj2 R)) end.
