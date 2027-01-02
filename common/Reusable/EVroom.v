(* copy of proofs/cgif/cgif_file_fuzzer/lib/EVroom.v, with the module paths of the shared proof library *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: made from projects/omx-clap-core/fuzz_preset/proofs/lib/Reusable/EVroom.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 89e3b734c8d0ca9daaacfc933636d4225ad1c2879e858d08da8a5d5ad8d53195;
   its module paths are those of the shared proof library, and 1 comment reworded. *)
(* The one fact about the VALUE of EV_MAX that the Allocate / Deallocate walk files use, image-free.

   YG06.mapped_user_bound bounds the mapped user part of a region by kUserMapSize * EV_MAX.  A walk step that places
   a chunk or a batch object of that part inside the region's 2^32 bytes needs that bound below the region's free
   array, at kFreeArrayOffset.  The step uses [ev_user_room] and does not unfold EV_MAX, so the step holds at every
   EV_MAX that satisfies [ev_user_room]: kUserMapSize * EV_MAX <= kFreeArrayOffset means EV_MAX <= 14336.
   cgif_file's EV_MAX is 8192 (kUserMapSize * EV_MAX = 2^31); fuzz_state's is 11776 (3087007744). *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Common.Reusable Require Import YG00.
Open Scope Z_scope.

Lemma ev_user_room : 0 < EV_MAX /\ kUserMapSize * EV_MAX <= kFreeArrayOffset.
Proof. unfold EV_MAX, kUserMapSize, kFreeArrayOffset. lia. Qed.
