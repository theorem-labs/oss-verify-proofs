(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzOpenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Resource Factor Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec.

(* gzopen passes -1. gzdopen first allocates a name for its descriptor.
   gz_open reads both strings even when it receives an open descriptor. *)
Record request := open_file { name : list Z; descriptor : Z; mode : list Z }.
Definition model (q : request) : Spec.program :=
  fun h => GzOpenM.gz_open_m h (name q) (descriptor q) (mode q).

Definition inputs I p bits q :=
  Spec.strings I p bits (Spec.Path (name q),mode q).

Record layout := bind {
  abi : Hooked.layout request Spec.program;
  filename : Hooked.context abi -> Z;
  flags : Hooked.context abi -> Z;
  access : Hooked.context abi -> Resource.interpretation;
  split : forall s, Factor.factor (Hooked.valid abi s)
    (Spatial.holds (Resource.footprint
      (inputs (access s) (filename s) (flags s) (Hooked.argument abi s)))
      (Hooked.memory abi s))
}.

Definition ports (L : layout) : @Ports.layout request Spec.program :=
  Ports.bind (abi L)
    {| Ports.supply := fun s => inputs (access L s) (filename L s) (flags L s)
                                         (Hooked.argument (abi L) s);
       Ports.receive := fun _ _ => Spatial.emp;
       Ports.requirements := split L; Ports.guarantee := fun _ _ _ => I;
       Ports.included := fun _ _ _ h => False_rect _ h |}.

Definition contract L := Ports.contract (ports L) model.
Definition call L := Ports.call (ports L) model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
