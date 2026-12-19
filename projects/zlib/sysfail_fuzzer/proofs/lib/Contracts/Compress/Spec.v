(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.

(* The schedule and event identifiers describe logical calls. Each image
   can realize them with its own addresses and allocator state. *)
Record request := {
  source : list Z;
  capacity : Z;
  level : Z;
  tick : Z;
  schedule : Z;
  config : list Z
}.
Record result := {
  output : Z * list Z * Z;
  final : zghost
}.

Definition run (q : request) (r : result) :=
  Api14.compress2_14_m (hooksD req_zc G0) (capacity q) (source q) (level q)
    (mkG (tick q) (schedule q) (config q) nil) = Prog.MRet (output r, final r).

Lemma deterministic q r s : run q r -> run q s -> r = s.
Proof.
  destruct r, s. unfold run. intros R S. rewrite R in S.
  inversion S. reflexivity.
Qed.

Definition valid (q : request) :=
  (0 <= capacity q < 2^63)%Z /\ Forall (fun x => (0 <= x < 256)%Z) (source q).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Mutable.
Definition layout := @Mutable.layout request result.
Definition contract := Mutable.contract valid run.
