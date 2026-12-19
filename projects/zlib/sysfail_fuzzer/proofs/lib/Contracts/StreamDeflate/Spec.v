(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Channel Ports.

Record input := args {
  header : gz_header; initial : deflate_state; stream : zstrm;
  bytes : list Z; capacity : Z; flush : Z
}.
Definition result := (deflate_state * ZRet)%type.
Definition model i :=
  DeflateGz.deflate_gm (header i) (initial i) (mkZCall (bytes i) (capacity i) (stream i))
    (flush i).
Definition layout := @Channel.layout input result bytes capacity.
Definition ports := @Channel.ports input result bytes capacity.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Channel.call bytes capacity L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).

Theorem agree {I : Type} (images : I -> layout)
    (proofs : forall i, contract (images i)) q
    (sites : forall i, Ports.site (ports (images i)) q) :
  exists r, r = model q /\ forall i,
    let L := ports (images i) in let s := Ports.entry _ _ (sites i) in
    Hooked.run (Ports.machine L) s r (Ports.finished L s (Ports.live _ _ (sites i))).
Proof. exists (model q). exact (conj eq_refl (shared images proofs q sites)). Qed.
