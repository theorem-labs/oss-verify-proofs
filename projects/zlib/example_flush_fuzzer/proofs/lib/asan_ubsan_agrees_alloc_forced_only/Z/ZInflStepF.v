(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate HarnessSmall RefInflateEqS RefInflateEqU ZTaintI ZApiInst ZInflRq ZSyncRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ICALLF from the widened ICALL and equal reqwrap / reqbits *)
Lemma ICALLF_of_ICALL : forall s1 s2, ICALL s1 s2 -> rq s2 = rq s1 -> ICALLF s1 s2.
Proof.
  intros s1 s2 (E & U & I1 & I2) RQ. unfold rq in RQ. injection RQ as R1 R2. unfold ICALLF.
  exact (conj E (conj U (conj I1 (conj I2 (conj R1 R2))))).
Qed.

Lemma ICALL_of_ICALLF : forall s1 s2, ICALLF s1 s2 -> ICALL s1 s2 /\ rq s2 = rq s1.
Proof.
  intros s1 s2 (E & U & I1 & I2 & R1 & R2). split; [exact (conj E (conj U (conj I1 I2)))|]. unfold rq. rewrite R1, R2. reflexivity.
Qed.

(** the step: two states related by ICALLF give the same ZRet and the same window ask, and related post states *)
Theorem ICALLF_step : forall s_a x zc gw ok flush, ICALLF s_a (iz_s x) -> ZC zc ->
  let r_a := inflate_p (wans_g gw ok) s_a zc flush in
  let r_c := inflate_p (wans ok) (iz_s x) zc flush in
  snd (fst r_a) = snd (fst r_c) /\ snd r_a = snd r_c /\ ICALLF (fst (fst r_a)) (fst (fst r_c)).
Proof.
  intros s_a x zc gw ok flush HF HZ. cbv zeta.
  destruct (ICALL_of_ICALLF _ _ HF) as (HI & RQ).
  destruct (IREL_step s_a x zc gw ok flush HI HZ) as (E1 & E2 & E3). cbv zeta in E1, E2, E3.
  split; [exact E1|]. split; [exact E2|].
  apply ICALLF_of_ICALL; [exact E3|].
  rewrite (inflate_p_rq (wans ok) (iz_s x) zc flush), (inflate_p_rq (wans_g gw ok) s_a zc flush). exact RQ.
Qed.
