(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import State RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule Agreement Execution.

Section Paths.
Context {A B St ptr T Handle : Type} (L : layout A (program B)).
Variable segs : list Segment.
Variable alloc : BinNums.Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable world : context L -> dstate ptr T Handle.
Variable state : context L -> St.
Variable start : context L -> machine_state.
Definition lifted s (p : program B) := zliftD alloc free req_fa G0 p (world s).

Section Direct.
Variable pack : B * dstate ptr T Handle -> St -> machine_state -> response L.
Definition direct (H : forall s p Q, run L s p Q ->
  Monad.implM segs (lifted s p) (state s) (fun a t m => Q (pack a t m)) (start s))
  : interpreter L.
Proof.
  refine {| settings := fun s => environment_of (world s);
            executes := fun s a g Q => direct_path alloc free (world s) a g segs
              (state s) (fun x t m => Q (pack x t m)) (start s) |}.
  intros s p a g Q R Run.
  exact (Execution.direct alloc free (world s) p a g segs (state s) _ (start s) R (H s p Q Run)).
Defined.
End Direct.

Section Shadow.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable range : context L -> footprint.
Variable pack : B * dstate ptr T Handle -> St -> footprint -> machine_state -> response L.
Definition shadow (H : forall s p Q, run L s p Q ->
  implF segs (at_nodeA segs) advance (range s) (lifted s p (state s))
    (epostF (fun x rng m => Q (pack (fst x) (snd x) rng m))) (start s))
  : interpreter L.
Proof.
  refine {| settings := fun s => environment_of (world s);
            executes := fun s a g Q => shadow_path alloc free (world s) a g segs advance
              (range s) (state s) (fun x t r m => Q (pack x t r m)) (start s) |}.
  intros s p a g Q R Run.
  exact (Execution.shadow alloc free (world s) p a g segs advance (range s) (state s)
    (fun x t r m => Q (pack x t r m)) (start s) R (H s p Q Run)).
Defined.
End Shadow.
End Paths.
