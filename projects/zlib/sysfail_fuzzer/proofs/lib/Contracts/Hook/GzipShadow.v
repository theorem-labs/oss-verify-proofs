(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow ShadowPoint.

Section Calls.
Context {rc : runConstT} {T A P B : Type}.
Variable segs : list Segment.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable resv : list (Z * Z).
Variable world : T -> DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj.
Variable range : T -> footprint.
Variable process : T -> PStateA.
Variable start : T -> machine_state.
Variable memory : T -> heap.
Variable select : T -> P -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B.
Variable input : T -> A.
Variable client writes : T -> Z -> Prop.
Variable pre : T -> Prop.
Variable post : T -> @Shadow.response B -> Prop.
Hypothesis keeps : forall t out, post t out ->
  modifies (Preserve.footprint (client t) (writes t)) (memory t) (ms_mem (snd out)).

Definition image : Hooked.layout A P.
Proof.
  refine {| Hooked.context := T; Hooked.response := @Shadow.response B;
    Hooked.argument := input; Hooked.memory := memory;
    Hooked.scratch := fun t => Preserve.footprint (client t) (writes t);
    Hooked.valid := pre; Hooked.returns := post;
    Hooked.run := fun t => ShadowPoint.run segs advance resv (select t)
      (world t) (range t) (process t) (start t);
    Hooked.after := fun out => ms_mem (snd out); Hooked.preserve := keeps |}.
  intros t p Q Q' Run K. unfold ShadowPoint.run in *.
  eapply implF_epost_mono; [exact Run|].
  intros [payload st] rng ms. exact (K (payload,st,rng,ms)).
Defined.
End Calls.

Ltac read_post ty out :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms => exact (k (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out))
    end).

Ltac read_start ty :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with | ?impl ?k ?ms => exact ms end).

Ltac specialize_at run args valid :=
  let rec supply xs :=
    lazymatch xs with
    | (?prefix, ?x) => let f := supply prefix in constr:(f x)
    | ?x => constr:(run x)
    end in
  let proof := supply args in apply_premises proof valid.
