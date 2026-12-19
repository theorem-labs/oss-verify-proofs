(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Schedule.

Record input (S : Type) := args { initial : S; stream : zstrm }.
Arguments args {S}.
Arguments initial {S}.
Arguments stream {S}.
Definition result (S : Type) := (option S * Z)%type.
Definition program S := Schedule.program (result S).
Definition layout S := Hooked.layout (input S) (program S).
Definition copy {S} (op : zhooks ZHooksD.zghost -> S -> SM ZHooksD.zghost (result S))
    (i : input S) : program S := fun hk => op hk (initial i).
Definition model := @copy inflate_state Api14.inflateCopy14_m.
Definition contract (L : layout inflate_state) := Hooked.contract L model.
Definition call (L : layout inflate_state) := Hooked.call L model.
Definition shared {I : Type} := @Hooked.shared _ _ I model.
