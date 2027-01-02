(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Hooked Ports Resource Factor Handle Guard.
Import ListNotations.
Local Open Scope Z_scope.

Definition word32 z := C4 (Z_to_bv 64 z).
Definition fields segs p g :=
  star (Handle.fields segs (p + 40) [word32 (gz_size g)])
       (Handle.fields segs (p + 24) [word32 (gz_mode g)]).

Lemma view segs p g m :
  (rw_cells segs m (p + 40) [word32 (gz_size g)] /\
   rw_cells segs m (p + 24) [word32 (gz_mode g)]) <->
  holds (fields segs p g) m.
Proof.
  split; [intro H; split; [|exact H]|exact (@proj2 _ _)].
  intros x A B. change (p + 40 <= bv_unsigned x < p + 40 + 4) in A.
  change (p + 24 <= bv_unsigned x < p + 24 + 4) in B. lia.
Qed.

Section Handle.
Context {A P : Type} (stream : A -> gzst).

Record layout := bind {
  machine : Hooked.layout A P;
  image : list Segment;
  address : Hooked.context machine -> Z;
  monitor : Hooked.context machine -> assertion;
  returned : Hooked.response machine -> gzst;
  start : forall t, Factor.factor (Hooked.valid machine t)
    (holds (Resource.footprint (Resource.Build_resource
      (fields image (address t) (stream (Hooked.argument machine t))) (monitor t))) (Hooked.memory machine t));
  finish : forall t r, Hooked.returns machine t r ->
    holds (fields image (address t) (returned r)) (Hooked.after machine r)
}.

Definition ports (L : layout) : @Ports.layout A P :=
  Ports.bind (machine L)
    {| Ports.supply := fun t => Resource.Build_resource
         (fields (image L) (address L t) (stream (Hooked.argument (machine L) t))) (monitor L t);
       Ports.receive := fun t r => fields (image L) (address L t) (returned L r);
       Ports.requirements := start L; Ports.guarantee := finish L;
       Ports.included := fun _ _ _ H => H |}.

Lemma returned_fields (L : layout) t F r :
  Ports.finished (ports L) t F r ->
  let m := Hooked.after (machine L) r in
  rw_cells (image L) m (address L t + 40) [word32 (gz_size (returned L r))] /\
  rw_cells (image L) m (address L t + 24) [word32 (gz_mode (returned L r))] /\ holds F m.
Proof.
  intros [_ [_ [Own Frame]]].
  destruct (proj2 (view _ _ _ _) Own) as [Size Mode]. exact (conj Size (conj Mode Frame)).
Qed.

Definition restrict (L : layout) (extra : Hooked.context (machine L) -> Prop) : layout :=
  bind (Guard.restrict (machine L) extra) (image L) (address L) (monitor L) (returned L)
    (fun t => Factor.earlier (extra t) (start L t)) (finish L).
End Handle.
