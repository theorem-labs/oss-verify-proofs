(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule Agreement Paths.
Open Scope Z_scope.

Section Hooks.
Context {A Layout Frame : Type}.
#[local] Abbreviation world := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation block := (AsanCtrl.aptr * Z * Z)%type.

Record site := pack {
  arena : Layout; range : footprint; initial_world : world; process : PStateA;
  blocks : list block; owned : list block; frames : list Frame;
  handles : Z -> option Z; regs : registers; low : Z; ptr : Z; argument : A
}.
Context {rc : runConstT} {B : Type}.
Variable segs : list Segment.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable RESV : list (Z * Z).
Definition response := (B * world * PStateA * footprint * machine_state)%type.
Definition execute (s : site) (start : machine_state)
    (p : zhooks zghost -> SM zghost B) (Q : response -> Prop) :=
  implF segs (at_nodeA segs) advance (range s)
    (zliftD (amallocD RESV) afreeD req_fa G0 p (initial_world s) (process s))
    (epostF (fun x rng ms => Q (fst x, snd x, rng, ms))) start.

Lemma execute_mono (s : site) start p Q Q' :
  execute s start p Q -> (forall r, Q r -> Q' r) -> execute s start p Q'.
Proof.
  intros Run K. unfold execute in *. eapply implF_epost_mono; [exact Run|].
  intros [payload st] rng ms. exact (K (payload, st, rng, ms)).
Qed.

Variable start : site -> machine_state.
Variable scratch : site -> region.
Variable pre : site -> Prop.
Variable post : site -> response -> Prop.
Variable frame : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).

Definition image : Hooked.layout A (Schedule.program B) :=
  {| Hooked.context := site; Hooked.response := response; Hooked.argument := argument;
     Hooked.memory := fun s => mem (regs s); Hooked.scratch := scratch; Hooked.valid := pre;
     Hooked.run := fun s => execute s (start s); Hooked.returns := post;
     Hooked.after := fun r => ms_mem (snd r);
     Hooked.mono := fun s => execute_mono s (start s); Hooked.preserve := frame |}.

Definition semantics : Agreement.interpreter image :=
  Paths.shadow image segs (amallocD RESV) afreeD
    (fun s => initial_world s) (fun s => process s) start advance (fun s => range s)
    (fun x t r m => (x,t,r,m)) (fun s p Q H => H).
End Hooks.
