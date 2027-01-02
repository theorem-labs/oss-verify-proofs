(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ClientDecide.v, SHA-256
   fce3b701d60133e0f13a132255f2a7dd984fce39284ac68aaf9c321ca4d03ab7 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Client.v, SHA-256
   280696d4777600390c2dfc1e47dff9d815dfd2179869084aec8cf4281947e070; 2 files joined in one, each a module with its old
   name; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* 2 modules, each named after the file that it was; other files name them ClientAndClientDecide.<module>:
   ClientDecide, Client. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.

Module ClientDecide.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition window_needed (data : list Z) : bool := true.
End ClientDecide.

Module Client.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ClientDecide.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition STATE_SIZE : Z := 7176.
Definition WINDOW_SIZE : Z := 32768.

Definition script (data : list Z) : list Z :=
  STATE_SIZE :: (if window_needed data then [WINDOW_SIZE] else []).

Definition CLIENT_MAX_REQS : nat := 2.
Definition CLIENT_REQ_MAX : Z := 32768.

Definition CLIENT_PRE : list Z := [STATE_SIZE].
Definition CLIENT_OPT : list Z := [WINDOW_SIZE].

Lemma client_ok :
  (length (CLIENT_PRE ++ CLIENT_OPT) <= CLIENT_MAX_REQS)%nat /\ Forall (fun n => 0 <= n <= CLIENT_REQ_MAX) (CLIENT_PRE ++ CLIENT_OPT).
Proof.
  unfold CLIENT_PRE, CLIENT_OPT, CLIENT_MAX_REQS, CLIENT_REQ_MAX, STATE_SIZE, WINDOW_SIZE. cbn [app length].
  split; [lia|]. repeat constructor; lia.
Qed.
End Client.
