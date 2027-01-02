(* SPDX-License-Identifier: MIT *)
(* 2 modules, each named after the file that it was; other files name them AccessAndSpec.<module>: Spec, Access. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Contracts.Framework Require ProtectedAnd6More.

Module Spec.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import ProtectedAnd6More.Spatial.

Record input := { seed : Z; pointer : Z; contents : list Z }.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Open Scope Z_scope.
Definition span (q : input) : region :=
  fun w => pointer q <= bv_unsigned w < pointer q + Z.of_nat (length (contents q)).
Definition buffer (m : heap) (q : input) := snapshot (span q) m.

Lemma separate_stack q low high :
  (1 <= Z.of_nat (length (contents q)) ->
     pointer q + Z.of_nat (length (contents q)) <= low \/ high <= pointer q) ->
  apart (fun w => low <= bv_unsigned w < high) (span q).
Proof.
  unfold apart, span. intros D x S X.
  destruct (D ltac:(lia)); lia.
Qed.

Inductive width := Narrow | Wide.
Definition decode w (v : Z) :=
  match w with Narrow => v mod 2^32 | Wide => v end.
End Spec.

Module Access.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import ProtectedAnd6More.Spatial.
Import AccessAndSpec.Spec.

Record layout := {
  context : Type;
  memory : context -> heap;
  writes : context -> region;
  setup : context -> input -> Prop;
  interpret : context -> ProtectedAnd6More.Resource.interpretation;
  result : context -> Z -> heap -> Prop
}.

Section Interface.
Variable L : layout.
Definition block s q := ProtectedAnd6More.Resource.points_to (interpret L s) (pointer q) (contents q).
Definition abi := ProtectedAnd6More.Reader.machine (memory L) (writes L) (setup L) block (result L).
Definition lift := ProtectedAnd6More.Reader.lift (memory L) (writes L) (setup L) block (result L).
Definition call := ProtectedAnd6More.Reader.call (memory L) (writes L) (setup L) block (result L).
Definition run := ProtectedAnd6More.Reader.run (memory L) (writes L) (setup L) block (result L).
End Interface.
End Access.
