(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Channel Ports.

Record input := args { initial : inflate_state; stream : zstrm; bytes : list Z;
  capacity : Z; flush : Z; header : gz_header }.
Definition result := (inflate_state * ZRet * gz_header)%type.
Definition program := Schedule.program result.
Definition model i : program := fun hk =>
  InflateHead.inflate_hm ivar_16 hk (initial i) (mkZCall (bytes i) (capacity i) (stream i)) (flush i) (header i).
Definition layout := @Channel.layout input program bytes capacity.
Definition ports := @Channel.ports input program bytes capacity.
Definition contract (L : layout) := Ports.contract (ports L) model.
Definition call (L : layout) := Channel.call bytes capacity L model.
Definition shared {I : Type} (images : I -> layout) :=
  Ports.shared model (fun i => ports (images i)).
