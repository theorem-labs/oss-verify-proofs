(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzOpenM GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Resource Factor Spatial.

Inductive source := Path (bytes : list Z) | Descriptor (fd : Z).
Definition request := (source * list Z)%type.
Definition result := option GzStateS.gzst.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition model (q : request) : program :=
  match fst q with
  | Path path => fun h => GzOpenM.gzopen_m h path (snd q)
  | Descriptor fd => fun h => GzDopenM.gzdopen_m h fd (snd q)
  end.

Import ListNotations Spatial.
Local Open Scope Z_scope.

Definition characters (s : list Z) : assertion :=
  {| support := fun _ => False; holds := fun _ => Forall (fun b => 0 < b < 256) s;
     local := fun _ _ _ h => h |}.
Definition string_at I p s :=
  let bytes := Resource.points_to I p (s ++ [0]) in
  Resource.Build_resource (Resource.both (Resource.payload bytes) (characters s))
    (Resource.watch bytes).
(* The two strings can overlap. A descriptor has no pathname to read. *)
Definition strings I path mode (q : request) :=
  let bits := string_at I mode (snd q) in
  match fst q with
  | Descriptor _ => bits
  | Path name =>
    let file := string_at (Resource.direct (Resource.image I)) path name in
    Resource.Build_resource (Resource.both (Resource.payload file) (Resource.payload bits))
      (Resource.watch bits)
  end.

Record layout := bind {
  abi : Hooked.layout request program;
  filename : Hooked.context abi -> Z;
  flags : Hooked.context abi -> Z;
  access : Hooked.context abi -> Resource.interpretation;
  split : forall s, Factor.factor (Hooked.valid abi s)
    (holds (Resource.footprint
      (strings (access s) (filename s) (flags s) (Hooked.argument abi s)))
      (Hooked.memory abi s))
}.
Definition ports (L : layout) : @Ports.layout request program :=
  Ports.bind (abi L)
    {| Ports.supply := fun s => strings (access L s) (filename L s) (flags L s)
                                         (Hooked.argument (abi L) s);
       Ports.receive := fun _ _ => emp;
       Ports.requirements := split L; Ports.guarantee := fun _ _ _ => I;
       Ports.included := fun _ _ _ h => False_rect _ h |}.

Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).

Lemma valid_mode (L : layout) q (site : Ports.site (ports L) q) :
  Forall (fun b => 0 < b < 256) (snd q).
Proof.
  rewrite <- (Ports.same _ _ site).
  destruct (Ports.owns _ _ site) as [[_ [Data _]] _].
  cbn [ports Ports.supply Ports.resources Ports.machine] in Data |- *.
  unfold strings in Data.
  destruct (fst (Hooked.argument (abi L) (Ports.entry _ _ site))).
  - exact (proj2 (proj2 Data)).
  - exact (proj2 Data).
Qed.
