(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Release Require Spec.

Definition block := (AsanCtrl.aptr * Z * Z)%type.
Definition data := DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj.
Record site {Layout Frame : Type} := here {
  arena : Layout; range : footprint; world : data; process : PStateA;
  outer : list block; live : list block; frames : list Frame; r : registers;
  stack : Z; low : Z; key : N; target : block; rest : list ZHooksD.zev;
  final : unit * data -> PStateA -> footprint -> machine_state -> Prop
}.
Definition remaining {L B} (t : @site L B) :=
  LibBlkMapA.lremA (key t) (DState.d_blocks (world t)) (live t).

Record reply := returned {
  next_range : footprint; next_process : PStateA; after : heap;
  v5 : word; v6 : word; v7 : word; v10 : word; v11 : word; v12 : word;
  v13 : word; v14 : word; v15 : word; v16 : word; v17 : word;
  v28 : word; v29 : word; v30 : word; v31 : word
}.

Section Replay.
Context {L B : Type}.
Variable client : @site L B -> Z -> Prop.
Variable ready start : @site L B -> Prop.
Variable post resume : @site L B -> reply -> Prop.
Definition changes t := Preserve.footprint (client t) (fun _ => False).
Hypothesis keep : forall t out, post t out -> modifies (changes t) (mem (r t)) (after out).

(* The native proof consumes the head free event before invoking the rest
   of the trace. Return the frame at that intermediate state. *)
Definition image : Spec.layout.
Proof.
  refine {| Spec.block := block; Spec.site := @site L B; Spec.result := reply;
    Spec.memory := fun t => mem (r t); Spec.changes := changes; Spec.valid := ready;
    Spec.run := fun t Q => (forall out, Q out -> resume t out) -> start t;
    Spec.returns := post; Spec.after := after; Spec.target := target;
    Spec.live := live; Spec.remaining := remaining; Spec.keep := keep |}.
  intros t Q Q' Run K Next. exact (Run (fun x H => Next x (K x H))).
Defined.
End Replay.

Ltac args t :=
  let s := constr:(r t) in
  constr:((arena t,range t,world t,process t,outer t,live t,frames t,mem s,
    x1 s,x3 s,x5 s,x6 s,x7 s,x8 s,x9 s,x10 s,x12 s,
    x13 s,x14 s,x15 s,x16 s,x17 s,x18 s,x19 s,x20 s,x21 s,x22 s,x23 s,x24 s,x25 s,
    x26 s,x27 s,x28 s,x29 s,x30 s,x31 s,fr s,fc s,stack t,low t,key t,target t,rest t,final t)).

Ltac split native t consume :=
  let xs := args t in let ty := at_arguments native xs in
  let rec walk ty k :=
    lazymatch ty with
    | ?A -> (?B -> ?C -> ?D) =>
        let tail := constr:(B -> C -> D) in
        let step p c e := let pre := constr:(A /\ p) in k pre c e in walk tail step
    | ?A -> ?C -> ?E => k A C E
    end in walk ty consume.

Ltac at_return native t out consume :=
  split native t ltac:(fun pre k entry =>
    let ty := at_arguments k (next_range out,next_process out,after out,
      v5 out,v6 out,v7 out,v10 out,v11 out,v12 out,v13 out,v14 out,v15 out,v16 out,v17 out,
      v28 out,v29 out,v30 out,v31 out) in split_statement ty consume).

Ltac frame keep :=
  intros t out H; hnf in H; apply Preserve.preserve; intros a R C _;
  repeat match type of H with | _ /\ _ => destruct H as [? H] end;
  match goal with P : context [keep] |- _ => exact (proj1 (P a R C)) end.

Ltac run provider t valid k :=
  let rec specialize_data xs :=
    lazymatch xs with
    | (?prefix, ?x) => let f := specialize_data prefix in constr:(f x)
    | ?x => constr:(provider x)
    end in
  let rec feed term facts ty :=
    lazymatch ty with
    | _ -> ?B -> ?C -> ?D =>
        let h := fresh in destruct facts as [h facts];
        let term' := uconstr:(term h) in let tail := constr:(B -> C -> D) in feed term' facts tail
    | _ -> _ -> _ => refine (term facts _)
    end in
  let xs := args t in let term := specialize_data xs in let ty := type of term in feed term valid ty;
  intros rng st m a b c d e f g h i j l n o p q;
  pack_premises ltac:(fun H => exact (k (returned rng st m a b c d e f g h i j l n o p q) H)).

Ltac invoke C t :=
  let rec collect finish :=
    lazymatch goal with
    | |- _ -> _ -> _ -> _ =>
       let h := fresh in intros h;
       let step rest := let pair := uconstr:(conj h rest) in finish pair in collect step
    | |- _ -> _ -> _ =>
       let h := fresh in let K := fresh in intros h K;
       let facts := finish h in
       refine (Spec.lower _ C t facts _);
       intros out post; apply_premises K post
    end in
  collect ltac:(fun h => h).
