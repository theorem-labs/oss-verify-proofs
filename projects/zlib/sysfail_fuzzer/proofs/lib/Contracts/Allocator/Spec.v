(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Resource Factor Handle.
Import ListNotations.
Local Open Scope Z_scope.

Record request := allocate { items : Z; size : Z; mask : Z; counter : Z }.
Definition bytes q := ZHooksD.req_zc (items q) (size q).
Definition next q := DslBytes.m32 (counter q + 1).
Definition words q n := [C4 (Z_to_bv 64 (mask q)); C4 (Z_to_bv 64 n)].
Definition schedule segs p q n := Handle.fields segs (p + 4) (words q n).

Record layout := bind {
  machine : Hooked.layout request Z;
  segments : list Segment;
  base : Z;
  supply : forall s, let q := Hooked.argument machine s in
    Factor.factor (Hooked.valid machine s)
      (holds (Resource.footprint (Resource.own (schedule segments base q (counter q)))) (Hooked.memory machine s));
  recover : forall s r, let q := Hooked.argument machine s in
    Hooked.returns machine s r -> holds (schedule segments base q (next q)) (Hooked.after machine r)
}.
Definition ports (L : layout) : @Ports.layout request Z :=
  let q := Hooked.argument (machine L) in
  let cell := schedule (segments L) (base L) in
  Ports.bind (machine L)
    {| Ports.supply := fun s => Resource.own (cell (q s) (counter (q s)));
       Ports.receive := fun s _ => cell (q s) (next (q s));
       Ports.requirements := supply L; Ports.guarantee := recover L;
       Ports.included := fun _ _ _ H => H |}.

Definition contract L := Ports.contract (ports L) bytes.
Definition shared {I : Type} (images : I -> layout) := Ports.shared bytes (fun i => ports (images i)).

(* Scheduled refusal is an allocation attempt too. A caller gets the new
   count and its own memory back on every normal return. *)
Theorem advance L (C : contract L) q (site : Ports.site (ports L) q) :
  let s := Ports.entry _ _ site in
  Hooked.run (machine L) s (bytes q)
    (fun r => let m := Hooked.after (machine L) r in
      Hooked.returns (machine L) s r /\
      rw_cells (segments L) m (base L + 4) (words q (next q)) /\ holds (Ports.live _ _ site) m).
Proof.
  destruct site as [s F Same Setup Disjoint Own]. subst q.
  eapply Hooked.mono; [exact (C s F Setup Disjoint Own)|].
  intros r [Post [_ [Cells Frame]]]. exact (conj Post (conj Cells Frame)).
Qed.
