(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Direct.

Section Call.
Context {rc : runConstT} {T A P B : Type}.
Variable segs : list Segment.
Variable pc : Z.
Variable regs : T -> registers.
Variable world : T -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj.
Variable process : T -> PState.
Variable select : T -> P -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B.
Variable input : T -> A.
Variable client writes : T -> Z -> Prop.
Variable pre : T -> Prop.
Variable post : T -> @Direct.response B -> Prop.
Hypothesis keeps : forall t out, post t out ->
  modifies (Preserve.footprint (client t) (writes t)) (mem (regs t)) (ms_mem (snd out)).

Definition run (t : T) (p : P) (Q : @Direct.response B -> Prop) :=
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (select t p) (world t)) (process t)
    (fun v st ms => Q (v, st, ms)) (at_pc (seg_rom segs) (regs t) (Z_to_bv 64 pc) (x10 (regs t))).

Definition image : Hooked.layout A P.
Proof.
  refine {| Hooked.context := T; Hooked.response := @Direct.response B;
    Hooked.argument := input; Hooked.memory := fun t => mem (regs t);
    Hooked.scratch := fun t => Preserve.footprint (client t) (writes t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post;
    Hooked.after := fun out => ms_mem (snd out); Hooked.preserve := keeps |}.
  intros t p Q Q' Run K. eapply implM_mono; [exact Run|].
  intros v st ms. exact (K (v,st,ms)).
Defined.
End Call.

Ltac read_post ty out :=
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms => exact (k (fst (fst out)) (snd (fst out)) (snd out))
    end).
