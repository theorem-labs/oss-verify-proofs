(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad STree Malloc Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOkP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm MWarmG.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WarmU.
Context {CE : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** [pick_z] keeps the state. *)
Lemma ospec_pick_z : forall (s1 : GSt), ospec ns (fun s _ => s = s1) pick_z (fun _ s _ => s = s1).
Proof.
  intros s1. unfold pick_z. apply ospec_bind with (Q1 := fun _ s _ => s = s1).
  - apply ospec_pick. intros s mo bs E. exact E.
  - intros bs. apply ospec_ret. intros s mo E. exact E.
Qed.

Lemma warm_u_malloc_w : forall (R : list gptr) (s0 : GSt) (n : Z),
  warm_gz R s0 -> Z.of_nat (length R) < WARM_L -> 1 <= n <= WARM_N ->
  ospec ns (fun s _ => s = s0) (g_malloc n)
    (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R) /\ warm_gz (p :: R) s).
Proof.
  intros R s0 n W HL Hn s mo tr r s' mo' Hs Hp. cbv beta in Hs. subst s.
  destruct (warm_g_malloc R s0 n W Hn HL) as (cs' & slot & E & W' & F).
  rewrite E in Hp.
  set (s1 := set_p (set_m cs' (gs_p s0)) s0) in *.
  assert (H : ospec ns (fun s _ => s = s1) (mbind pick_z (fun a => mret (Some ((slot, fresh_off cs' slot n), a))))
                (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R)
                              /\ warm_gz (p :: R) s)).
  { apply ospec_bind with (Q1 := fun _ s _ => s = s1); [exact (ospec_pick_z s1)|].
    intros a. apply ospec_ret. intros s mo2 Es. cbv beta in Es. subst s.
    exists ((slot, fresh_off cs' slot n), a). split; [reflexivity | split; [exact F | exact (W' a)]]. }
  exact (H s1 mo tr r s' mo' eq_refl Hp).
Qed.

(** At the gz layer's room bound. *)
Lemma warm_u_malloc_w10 : forall (R : list gptr) (s0 : GSt) (n : Z),
  warm_gz R s0 -> (length R <= 10)%nat -> 1 <= n <= WARM_N ->
  ospec ns (fun s _ => s = s0) (g_malloc n)
    (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) (map (fun q => fst (fst q)) R) /\ warm_gz (p :: R) s).
Proof.
  intros R s0 n W HL Hn. apply (warm_u_malloc_w R s0 n W); [unfold WARM_L; lia | exact Hn].
Qed.

(** free of a live block: no node, and the end state is warm without its slot. *)
Lemma warm_u_free_w : forall (R : list gptr) (s0 : GSt) (p : gptr),
  warm_gz R s0 -> In p R ->
  ospec ns (fun s _ => s = s0) (g_free (Some p))
    (fun _ s _ => warm (remove cptr_eq_dec (fst (fst p)) (map (fun q => fst (fst q)) R)) (ps_m (gs_p s))).
Proof.
  intros R s0 p W Hin s mo tr r s' mo' Hs Hp. cbv beta in Hs. subst s.
  destruct (warm_g_free R s0 p W Hin) as (cs' & E & W').
  rewrite E in Hp. cbn in Hp. destruct Hp as (E2 & -> & ->). injection E2 as <- <-.
  exact W'.
Qed.

End WarmU.
