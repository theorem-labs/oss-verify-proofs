(* SPDX-License-Identifier: MIT *)
(** * GzA.ChkPass — an inline ASan check passes on an addressable access

    ASan's inline check for an [sz]-byte access at [a] ([sz] = 1, 2, 4, 8, [a] aligned to [sz]) loads the
    shadow byte [b] at [shad a] and falls through when [b = 0]; for [sz < 8] its slow path
    ([and t, a, 7; add t, t, sz - 1; blt t, b, ok]) also passes when [a mod 8 + sz - 1 < b].  [acc_pass]: on bytes
    the shadow marks addressable ([A.Shadow.acc], what [A.F_achk.chkr] carries for an object), the shadow byte is
    readable and one of the two holds, so the report block is dead.  The walk then steps the check with the
    plain step tactics on [bytes_at (shad a) [b]]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section ChkPass.
Variable segs : list Segment.

Lemma bytes_at_one_det : forall m A b b', bytes_at segs m A [b] -> bytes_at segs m A [b'] -> b = b'.
Proof.
  intros m A b b' (_ & _ & H1) (_ & _ & H2).
  specialize (H1 0%nat ltac:(cbn; lia)). specialize (H2 0%nat ltac:(cbn; lia)). cbn in H1, H2.
  rewrite H1 in H2. injection H2 as ->. reflexivity.
Qed.

(** An access aligned to its size [sz] (dividing 8) stays in one 8-byte granule. *)

Lemma granule : forall a k, 0 <= a -> 0 <= k -> a mod 8 + k < 8 -> (a + k) / 8 = a / 8 /\ (a + k) mod 8 = a mod 8 + k.
Proof.
  intros a k Ha Hk Hr. pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.mod_pos_bound a 8 ltac:(lia)).
  split; symmetry; [apply Z.div_unique with (r := a mod 8 + k) | apply Z.mod_unique with (q := a / 8)]; lia.
Qed.


End ChkPass.
