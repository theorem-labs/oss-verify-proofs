(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
Local Open Scope Z_scope.

Definition header := Z -> Z -> Z -> Z -> Z -> Z -> Prop.

Definition start (fields : header) (state : assertion) (m : heap) ni ai no ao :=
  fields ni ai 0 no ao 0 /\ holds state m.

(* The public model records totals in bytes. Use the old total for the
   write offset and the new one for the next pointer. *)
Section Output.
Context {S : Type} (tin tout : S -> Z) (store : list Z -> Z -> list Z -> list Z)
  (state : S -> assertion) (fields : header) (written : list Z -> Prop)
  (m : heap) (old next : S) (src dst ai ao : Z) (out bytes : list Z).

Definition deflated :=
  fields (src + tin next) ai (tin next) (dst + tout next) ao (tout next) /\
  holds (state next) m /\ written (store out (tout old) bytes).

Definition inflated ni (rc ok : Z) :=
  fields ni ai (tin next) (dst + tout next) ao (tout next) /\
  (rc = ok -> ni = src + tin next) /\
  holds (state next) m /\ written (store out (tout old) bytes).
End Output.

Definition released {C : Type} (cells : list C -> Prop) (chunk : nat -> list byte -> C) :=
  exists j, cells [chunk 112%nat j].
