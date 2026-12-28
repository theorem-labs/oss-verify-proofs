(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; lines that got too long are broken; a new comment says what the modules hold; the proofs are
   the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Adapter.v,
   sha256 e4ad81b82309e4881741b75854e97ffb7dd8ccf77674f23c417267181c630431;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Harness.v,
   sha256 c23ca4cc17a6ea0cd0409d7247e2b03ef9906e07b2c739d5651447c87094ae62. *)
(* 2 modules, each named after the file that it was; other files name them ProgramModel.<module>. What they hold:
   - the run of the target on one payload, a part of the program models in Spec/Prog.v and Spec/ProgA.v: Adapter;
   - the fuzz target's function in the program models, which returns 0: Harness. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module Adapter.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.
Open Scope mspec_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section Adapter.
Context {St ptr : Type}.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable fuzz_one : list Z -> M St Z.
Variable emit : Z -> M St unit.

Definition bad_upd (b rc : Z) : Z := if (rc =? 0) || (rc =? -1) then b else 1.

Lemma bad_upd_01 : forall b rc, 0 <= b <= 1 -> 0 <= bad_upd b rc <= 1.
Proof using . ltac2:(PinC.pin_clear []). intros b rc Hb. unfold bad_upd. destruct ((rc =? 0) || (rc =? -1)); lia. Qed.

Lemma bad_upd_0 : forall b, bad_upd b 0 = b.
Proof using . ltac2:(PinC.pin_clear []). intros b. reflexivity. Qed.

Fixpoint run_calls (n : nat) (payload : list Z) (b : Z) : M St Z :=
  match n with
  | O => mret b
  | S n' => rc' <- fuzz_one payload ;; emit rc' ;;; run_calls n' payload (bad_upd b rc')
  end.

Definition target_run (cfg : Z) (payload : list Z) : M St Z :=
  let calls := 1 + Z.land cfg 3 in
  let payload_len := zlength payload in
  a <- (if payload_len =? 0 then mret (Some None)
        else r <- drv_malloc payload_len ;;
             mret (match r with None => None | Some p => Some (Some p) end)) ;;
  match a with
  | None => mret 2
  | Some owned =>
      b <- run_calls (Z.to_nat calls) payload 0 ;;
      (match owned with Some p => drv_free p | None => mret tt end) ;;;
      mret (if b =? 0 then 0 else 78)
  end.

Definition target_alloc_init (bitmap : Z) : M St unit := mret tt.
Definition target_alloc_count : M St Z := mret 0.

End Adapter.
End Adapter.

Module Harness.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Harness.
Context {St : Type}.

Definition fuzz_one (data : list Z) : M St Z := mret 0.

End Harness.
End Harness.
