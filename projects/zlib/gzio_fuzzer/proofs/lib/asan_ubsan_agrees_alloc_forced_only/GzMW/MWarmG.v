(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad STree Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WarmG.
Context {CE : Ceiling}.

(** The model state of [s] is warm, with the slots of the blocks [R] live. *)
Definition warm_gz (R : list gptr) (s : GSt) : Prop := warm (map (fun p => fst (fst p)) R) (ps_m (gs_p s)).

Lemma warm_raw_malloc : forall R p n, warm R (ps_m p) -> 1 <= n <= WARM_N -> Z.of_nat (length R) < WARM_L ->
  exists cs' slot, raw_malloc n p = Ret (Ok (Some (slot, fresh_off cs' slot n), set_m cs' p))
    /\ warm (slot :: R) cs' /\ ~ In slot R.
Proof.
  intros R p n W Hn HL. destruct (warm_cmalloc R (ps_m p) n W Hn HL) as (cs' & slot & Hc & W' & F').
  exists cs', slot. split; [| exact (conj W' F')].
  unfold raw_malloc. cbn -[cmalloc fresh_off]. rewrite Hc. cbn -[fresh_off]. reflexivity.
Qed.

Lemma warm_raw_free : forall R p b, warm R (ps_m p) -> In (fst b) R ->
  exists cs', raw_free b p = Ret (Ok (tt, set_m cs' p)) /\ warm (remove cptr_eq_dec (fst b) R) cs'.
Proof.
  intros R p b W Hin. destruct (warm_cfree R (ps_m p) (fst b) W Hin) as (cs' & Hc & W').
  exists cs'. split; [| exact W'].
  unfold raw_free. cbn -[cfree]. rewrite Hc. cbn. reflexivity.
Qed.

Lemma warm_g_malloc : forall R s n, warm_gz R s -> 1 <= n <= WARM_N -> Z.of_nat (length R) < WARM_L ->
  exists cs' slot,
    g_malloc n s = mbind pick_z (fun a => mret (Some ((slot, fresh_off cs' slot n), a))) (set_p (set_m cs' (gs_p s)) s)
    /\ (forall a, warm_gz (((slot, fresh_off cs' slot n), a) :: R) (set_p (set_m cs' (gs_p s)) s))
    /\ ~ In slot (map (fun p => fst (fst p)) R).
Proof.
  intros R s n W Hn HL. unfold warm_gz in W.
  assert (HL' : Z.of_nat (length (map (fun p : gptr => fst (fst p)) R)) < WARM_L) by (rewrite length_map; exact HL).
  destruct (warm_raw_malloc _ (gs_p s) n W Hn HL') as (cs' & slot & Hr & W' & F').
  exists cs', slot. split; [| split; [intros a; exact W' | exact F']].
  unfold g_malloc, lift. cbn -[raw_malloc pick_z fresh_off]. rewrite Hr. cbn -[pick_z fresh_off]. reflexivity.
Qed.

Lemma warm_g_free : forall R s p, warm_gz R s -> In p R ->
  exists cs', g_free (Some p) s = Ret (Ok (tt, set_p (set_m cs' (gs_p s)) s))
    /\ warm (remove cptr_eq_dec (fst (fst p)) (map (fun q => fst (fst q)) R)) cs'.
Proof.
  intros R s p W Hin. unfold warm_gz in W.
  assert (Hin' : In (fst (fst p)) (map (fun q : gptr => fst (fst q)) R))
    by (apply in_map_iff; exists p; split; [reflexivity | exact Hin]).
  destruct (warm_raw_free _ (gs_p s) (fst p) W Hin') as (cs' & Hr & W').
  exists cs'. split; [| exact W'].
  unfold g_free, lift. cbn -[raw_free]. rewrite Hr. cbn. reflexivity.
Qed.

End WarmG.
