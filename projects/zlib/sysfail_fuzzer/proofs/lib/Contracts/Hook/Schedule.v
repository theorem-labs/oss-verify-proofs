(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.

Record environment := schedule { tick : Z; mask : Z; config : list Z }.
Definition initial e := mkG (tick e) (mask e) (config e) nil.
Definition program (A : Type) := ZIface.zhooks zghost -> ZIface.SM zghost A.
Definition evaluates {A} (body : program A) e a g :=
  body (hooksD req_fa G0) (initial e) = Prog.MRet (a, g).

Lemma deterministic {A} (p : program A) e a g b h :
  evaluates p e a g -> evaluates p e b h -> a = b /\ g = h.
Proof.
  unfold evaluates. intros Left Right. rewrite Left in Right. now injection Right.
Qed.
