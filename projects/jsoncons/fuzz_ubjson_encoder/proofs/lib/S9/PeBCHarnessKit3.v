(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import base list.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.L5Defs S8.L5Core S8.L5KnA S8.L5LazyA S9.L5DefsAB0 S9.asan.L5CoreAB0S9.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PmLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmStatics S8.PmStaticsA S8.HeapIfaceAEx S8.PmSpecs S9.PmSpecsA S9.PeSpecsAb.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module PEBHK3.

Lemma lb_remove_mid p c (pre post : list (Z * Z)) :
  NoDup (map fst (pre ++ (p, c) :: post)) -> lb_remove p (pre ++ (p, c) :: post) = pre ++ post.
Proof.
  induction pre as [|a pre IH]; cbn [app map lb_remove fst]; intros ND.
  - rewrite Z.eqb_refl. reflexivity.
  - inversion ND as [|x0 l0 NI0 ND0]. subst.
    destruct (Z.eqb (fst a) p) eqn:EQ.
    + apply Z.eqb_eq in EQ. exfalso. apply NI0. rewrite EQ, map_app. apply elem_of_app. right. cbn [map fst]. constructor.
    + f_equal. apply IH. exact ND0.
Qed.
Lemma lb_remove_at p c (l pre post : list (Z * Z)) :
  l = pre ++ (p, c) :: post -> NoDup (map fst l) -> lb_remove p l = pre ++ post.
Proof. intros -> ND. exact (lb_remove_mid p c pre post ND). Qed.

Lemma nodup_mid_notin p c (pre post : list (Z * Z)) m :
  NoDup (map fst (pre ++ (p, c) :: post)) -> ~ In (p, m) pre /\ ~ In (p, m) post.
Proof.
  induction pre as [|a pre IH]; cbn [app map fst]; intros ND.
  - inversion ND as [|x0 l0 NI0 ND0]. subst. split; [intros []|]. intros Hin. apply NI0. apply list_elem_of_In. rewrite in_map_iff. exists (p, m). split; [reflexivity| exact Hin].
  - inversion ND as [|x0 l0 NI0 ND0]. subst. destruct (IH ND0) as [IH1 IH2]. split; [| exact IH2].
    intros [E|Hin]; [| exact (IH1 Hin)]. apply NI0. subst a. cbn [fst]. rewrite map_app. apply elem_of_app. right. cbn [map fst]. constructor.
Qed.

Lemma scA_cr0 L : PMSPA.scA L PMSP.cr0 = PMSPA.cr0.
Proof. unfold PMSPA.scA, PMSP.cr0, PMSPA.cr0. cbn [fst snd]. rewrite Z.mul_0_r. reflexivity. Qed.

End PEBHK3.
