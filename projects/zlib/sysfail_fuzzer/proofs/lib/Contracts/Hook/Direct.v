(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule Agreement Paths.
Open Scope Z_scope.

Section Hooks.
Context {A : Type}.
#[local] Abbreviation world := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Record site := pack {
  initial_world : world; process : PState; blocks : list block; owned : list block;
  handles : Z -> option Z; regs : registers; low : Z; aux : Z; ptr : Z; err : word; argument : A
}.
Definition owners s := LibBlkMap.bmap (d_blocks (initial_world s)) (owned s).

Context {rc : runConstT} {B : Type}.
Definition response := (B * world * PState * machine_state)%type.
Variable segs : list Segment.
Definition execute (s : site) (start : machine_state)
    (p : zhooks zghost -> SM zghost B) (Q : response -> Prop) :=
  implM segs (zliftD raw_malloc raw_free req_fa G0 p (initial_world s)) (process s)
    (fun payload st ms => Q (payload, st, ms)) start.

Lemma execute_mono (s : site) start p Q Q' :
  execute s start p Q -> (forall r, Q r -> Q' r) -> execute s start p Q'.
Proof.
  intros Run K. unfold execute in *. eapply implM_mono; [exact Run|].
  intros payload st ms. exact (K (payload, st, ms)).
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
  Paths.direct image segs raw_malloc raw_free
    (fun s => initial_world s) (fun s => process s) start
    (fun x t m => (x,t,m)) (fun s p Q H => H).
End Hooks.
