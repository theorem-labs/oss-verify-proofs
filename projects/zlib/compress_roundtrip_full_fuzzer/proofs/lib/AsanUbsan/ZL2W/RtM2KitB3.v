(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2KitB3.v from live ZL2W/RtM2KitA3.v, md5                                  *)
(** * ZL2W.RtM2KitB3 — (g-residue,           ;       's ASan composition): [acc] through a harness store, a call,
      and the owned blocks.  [acc] of a range reads only the range's shadow bytes, so it passes a store whose writes
      miss those bytes (acc_munch), and a call whose frame keeps them (acc_keep; r3: the keeping comes from
      RtM2ShB.sha_keep, LA2 + LA5, for a client range and a client footprint); law_sha_owned gives it on every owned block, hence on any range inside one (acc_in_owned). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).

Lemma acc_nil : forall (m : mem) a, acc psegs m a 0.
Proof. intros m a i Hi. lia. Qed.

(** a store whose writes miss the range's shadow bytes keeps [acc] *)
Lemma acc_munch : forall W (m m' : mem) a n, munch W m m' ->
  (forall i, 0 <= i < n -> disjoint_from W (shad (a + i)) 1) -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros W m m' a n MU D H i Hi. destruct (H i Hi) as [b [B OK]]. exists b. split; [| exact OK].
  eapply bytes_at_transport; [exact B| exact MU| exact (D i Hi)].
Qed.

(** the same, when every shadow byte of the range lies below lo (law_sha_place, r2) and every write at or above it *)
Lemma acc_munch_lo : forall W (m m' : mem) a n lo, munch W m m' ->
  (forall x, a <= x < a + n -> shad x < lo) -> Forall (fun iv => lo <= fst iv) W -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros W m m' a n lo MU HL HW H. eapply acc_munch; [exact MU| | exact H].
  intros i Hi. specialize (HL (a + i) ltac:(lia)). clear H MU. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
  inversion HW as [|? ? H1 H2]; subst. cbn [fst] in H1. split; [left; lia| exact (IH H2)].
Qed.

Section AccCall.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** a call that keeps a range's shadow keeps its [acc] (r3: the keeping comes from RtM2ShB.sha_keep) *)
Lemma acc_keep : forall (m m' : mem) a n,
  (forall x, a <= x < a + n -> m' (wa (shad x)) = m (wa (shad x))) -> acc psegs m a n -> acc psegs m' a n.
Proof.
  intros m m' a n LSF H i Hi. destruct (H i Hi) as [b [B OK]]. exists b. split; [| exact OK].
  eapply bytes_at_agree; [exact B|]. intros x Hx. cbn [length Z.of_nat] in Hx.
  assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
  rewrite <- XE. replace (bv_unsigned x) with (shad (a + i)) by lia.
  apply LSF. lia.
Qed.

(** ... and the one zero shadow byte of a kept byte's granule *)
Lemma zshR1_keep : forall (m m' : mem) a n x,
  (forall y, a <= y < a + n -> m' (wa (shad y)) = m (wa (shad y))) -> a <= x < a + n ->
  zshR psegs m x 1 -> zshR psegs m' x 1.
Proof.
  intros m m' a n x LSF Hx H. unfold zshR in *.
  eapply bytes_at_agree; [exact H|]. intros y Hy. cbn [length repeat Z.of_nat] in Hy.
  assert (YE : wa (bv_unsigned y) = y) by (unfold wa; apply Z_to_bv_bv_unsigned).
  rewrite <- YE. replace (bv_unsigned y) with (shad x) by lia.
  exact (LSF x Hx).
Qed.

(** r3: a store keeps [acc] of a client range when each write lies at or above lo (the range's shadow lies below)
    or inside a client block (LA5: the range's shadow is no client byte) *)
Lemma acc_munch_cl : forall c s m0 O sp tp lo W (m m' : mem) a n,
  law_sha_apart env client -> env c s m0 O sp tp lo -> client c s sp a n -> munch W m m' ->
  (forall x, a <= x < a + n -> shad x < lo) ->
  Forall (fun iv => lo <= fst iv \/ exists b k, client c s sp b k /\ b <= fst iv /\ snd iv <= b + k) W ->
  acc psegs m a n -> acc psegs m' a n.
Proof.
  intros c s m0 O sp tp lo W m m' a n LSA E CA MU HL HW H. eapply acc_munch; [exact MU| | exact H].
  intros i Hi. specialize (HL (a + i) ltac:(lia)). clear H MU.
  induction HW as [|[l h] W' HIV _ IH]; cbn [disjoint_from]; [exact I|].
  split; [| exact IH]. cbn [fst snd] in HIV. destruct HIV as [HIV|(b & k & CB & H1 & H2)]; [left; lia|].
  destruct (Z.le_gt_cases h (shad (a + i))) as [G|G]; [right; exact G|].
  destruct (Z.le_gt_cases (shad (a + i) + 1) l) as [G2|G2]; [left; exact G2|]. exfalso.
  exact (LSA c s m0 O sp tp lo a n b k (a + i) E CA CB ltac:(lia) ltac:(lia)).
Qed.

(** a range inside an owned block is addressable (law_sha_owned) *)
Lemma acc_in_owned : forall c s m O sp tp lo p k A n,
  law_sha_owned addr env -> env c s m O sp tp lo -> In (p, k) O -> addr p <= A -> A + n <= addr p + k ->
  acc psegs m A n.
Proof.
  intros c s m O sp tp lo p k A n LSO E HI H1 H2. pose proof (LSO _ _ _ _ _ _ _ E) as F.
  rewrite Forall_forall in F. pose proof (F _ HI) as HA. cbn [fst snd] in HA.
  eapply acc_sub; [exact HA| exact H1| exact H2].
Qed.

End AccCall.
