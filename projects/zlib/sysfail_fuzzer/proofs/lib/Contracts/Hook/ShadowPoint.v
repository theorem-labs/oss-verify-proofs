(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Spatial Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow.

(* A caller can establish the contract at one concrete machine state, even
   when a callee proof needs bounds specific to that call. *)
Section Point.
Context {rc : runConstT} {A P B : Type}.
Variable segs : list Segment.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable resv : list (Z * Z).
Variable input : A.
Variable select : P -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B.
Variable d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj.
Variable R : footprint.
Variable s : PStateA.
Variable ms : machine_state.
Variable m : Spatial.heap.
Variable changes : Spatial.region.
Variable post : B * DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj ->
  PStateA -> footprint -> machine_state -> Prop.
Hypothesis keeps : forall v sx Rx mx, post v sx Rx mx -> Spatial.modifies changes m (ms_mem mx).

Definition run (p : P) (Q : @Shadow.response B -> Prop) : Prop :=
  implF segs (at_nodeA segs) advance R
    (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (select p) d s)
    (epostF (fun v Rx mx => Q (fst v, snd v, Rx, mx))) ms.

Definition image : Hooked.layout A P.
Proof.
  refine {| Hooked.context := unit; Hooked.response := @Shadow.response B;
    Hooked.argument := fun _ => input; Hooked.memory := fun _ => m;
    Hooked.scratch := fun _ => changes; Hooked.valid := fun _ => True;
    Hooked.run := fun _ => run; Hooked.after := fun out => ms_mem (snd out);
    Hooked.returns := fun _ out =>
      post (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out) |}.
  - intros _ p Q Q' Run K. unfold run in *.
    eapply implF_epost_mono; [exact Run|]. intros [payload st] rng mx.
    exact (K (payload, st, rng, mx)).
  - intros _ [[[v sx] Rx] mx]. exact (keeps v sx Rx mx).
Defined.

Theorem lift model :
  run (model input) (Hooked.returns image tt) -> Hooked.contract image model.
Proof. intros Execute. apply Hooked.lift. intros [] _. exact Execute. Qed.

Theorem lower model :
  Hooked.contract image model -> run (model input) (Hooked.returns image tt).
Proof. intros H. exact (Hooked.lower _ _ H tt I). Qed.
End Point.
