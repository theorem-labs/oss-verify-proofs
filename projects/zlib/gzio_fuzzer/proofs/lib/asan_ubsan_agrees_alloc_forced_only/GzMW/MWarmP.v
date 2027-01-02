(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad STree Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOkP MOkPP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm MWarmG MWarmU.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WarmP.
Context {CE : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

Lemma warm_prog_malloc : forall (R : list gptr) (s0 : GSt) (n : Z),
  warm_gz R s0 -> Z.of_nat (length R) < WARM_L -> 1 <= n <= WARM_N -> forall mo, progf ns (g_malloc n s0) mo.
Proof.
  intros R s0 n W HL Hn mo. destruct (warm_g_malloc R s0 n W Hn HL) as (cs' & slot & E & _ & _).
  rewrite E. unfold mbind, pick_z, mpick, mret, ebind. cbn [bind progf]. intros bs. exact I.
Qed.

Lemma warm_prog_free : forall (R : list gptr) (s0 : GSt) (p : gptr),
  warm_gz R s0 -> In p R -> forall mo, progf ns (g_free (Some p) s0) mo.
Proof.
  intros R s0 p W Hin mo. destruct (warm_g_free R s0 p W Hin) as (cs' & E & _). rewrite E. exact I.
Qed.

Lemma warm_u_malloc_wP : forall (R : list gptr) (s0 : GSt) (n : Z),
  warm_gz R s0 -> Z.of_nat (length R) < WARM_L -> 1 <= n <= WARM_N ->
  ospecP ns (fun s _ => s = s0) (g_malloc n)
    (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R) /\ warm_gz (p :: R) s).
Proof.
  intros R s0 n W HL Hn. apply ospecP_of; [exact (warm_u_malloc_w ns R s0 n W HL Hn)|].
  intros s mo Es. cbv beta in Es. subst s. exact (warm_prog_malloc R s0 n W HL Hn mo).
Qed.

Lemma warm_u_malloc_w10P : forall (R : list gptr) (s0 : GSt) (n : Z),
  warm_gz R s0 -> (length R <= 10)%nat -> 1 <= n <= WARM_N ->
  ospecP ns (fun s _ => s = s0) (g_malloc n)
    (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R) /\ warm_gz (p :: R) s).
Proof.
  intros R s0 n W HL Hn. apply (warm_u_malloc_wP R s0 n W); [unfold WARM_L; lia | exact Hn].
Qed.

Lemma warm_u_free_wP : forall (R : list gptr) (s0 : GSt) (p : gptr),
  warm_gz R s0 -> In p R ->
  ospecP ns (fun s _ => s = s0) (g_free (Some p))
    (fun _ s _ => warm (remove cptr_eq_dec (fst (fst p)) (map (fun q => fst (fst q)) R)) (ps_m (gs_p s))).
Proof.
  intros R s0 p W Hin. apply ospecP_of; [exact (warm_u_free_w ns R s0 p W Hin)|].
  intros s mo Es. cbv beta in Es. subst s. exact (warm_prog_free R s0 p W Hin mo).
Qed.

End WarmP.
