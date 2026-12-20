(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Factor Ports Resource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Inductive path := Dispatch | Read | Write.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Z.
Definition model k (g : GzStateS.gzst) : program :=
  match k with
  | Dispatch => fun h => GzCloseM.gzclose_m h g
  | Read => fun h => GzCloseM.gzclose_r_m h g
  | Write => fun h => GzCloseM.gzclose_w_m h g
  end.
Record layout := bind {
  machine : Hooked.layout GzStateS.gzst program;
  segments : list Segment;
  pointer : Hooked.context machine -> Z;
  monitor : Hooked.context machine -> assertion;
  initial : forall t, Factor.factor (Hooked.valid machine t)
    (holds (Resource.footprint (Resource.Build_resource
      (GzipState.Spec.fields segments (pointer t) (Hooked.argument machine t)) (monitor t)))
      (Hooked.memory machine t))
}.

(* The handle may be freed even if the final flush reports an error. *)
Definition ports L :=
  Ports.bind (machine L)
    {| Ports.supply := fun t => Resource.Build_resource
         (GzipState.Spec.fields (segments L) (pointer L t) (Hooked.argument (machine L) t))
         (monitor L t);
       Ports.receive := fun _ _ => emp;
       Ports.requirements := initial L;
       Ports.guarantee := fun _ _ _ => I;
       Ports.included := fun _ _ _ H => False_rect _ H |}.

Definition contract k (L : layout) := Ports.contract (ports L) (model k).
Definition call k (L : layout) := Ports.call (ports L) (model k).
Definition shared k {I : Type} (images : I -> layout) :=
  Ports.shared (model k) (fun i => ports (images i)).

Lemma released L t F r :
  Ports.finished (ports L) t F r -> holds F (Hooked.after (machine L) r).
Proof. intros [_ [_ [_ H]]]. exact H. Qed.

Lemma selects k g :
  match k with
  | Dispatch => True
  | Read => GzStateS.gz_mode g = GzStateS.GZ_READ
  | Write => GzStateS.gz_mode g = GzStateS.GZ_WRITE
  end -> model Dispatch g = model k g.
Proof.
  destruct k; cbn [model]; intro Mode; [reflexivity| |];
  unfold GzCloseM.gzclose_m; rewrite Mode; reflexivity.
Qed.
