(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the process input's new fields; the new initial stack layout; the start-up taken per CONFIG_RSEQ value; the vDSO mapping; munmap can be refused; the mapping ledger's reserved ranges and mmap base). *)
(* Modified by Theorem Labs, 2026-11: made from projects/double-conversion/string_to_double_fuzzer/proofs/lib/AsanPlanCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 19 of its 28 lines of code are new or changed and 4012 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition acost (m : Z) : Z := if m =? TABLE then 3 else if m =? LENLENS then 3 else if m =? CODELENS then 2 else 0.

Lemma acost_range : forall m, 0 <= acost m <= 3.
Proof. intros m. unfold acost. destruct (m =? TABLE); [lia|]. destruct (m =? LENLENS); [lia|]. destruct (m =? CODELENS); lia. Qed.

Fixpoint lcost (flush : Z) (k : nat) (w : iw) : Z :=
  match k with
  | O => 0
  | S k' => acost (is_mode (w_s w))
            + match dispatch ivar_ref flush w with
              | ARun _ w' => lcost flush k' w'
              | ALeave _ => 0
              | ARet _ _ => 0
              end
  end.

Lemma lcost_nonneg : forall flush k w, 0 <= lcost flush k w.
Proof.
  intros flush k. induction k as [|k IH]; intros w; cbn [lcost]; [lia|].
  pose proof (acost_range (is_mode (w_s w))). destruct (dispatch ivar_ref flush w); [pose proof (IH w0); lia| lia| lia].
Qed.

Lemma lcost_S : forall flush k w, lcost flush (S k) w = acost (is_mode (w_s w)) + match dispatch ivar_ref flush w with ARun _ w' => lcost flush k w' | ALeave _ => 0 | ARet _ _ => 0 end.
Proof. reflexivity. Qed.

Definition LCOST_MAX : Z := 63.
Definition lcost_bound_stmt : Prop :=
  forall flush k w, WINV w -> ATY (w_s w) -> ir_have (w_r w) <= 1 -> ir_left (w_r w) <= 1 -> lcost flush k w <= LCOST_MAX.

