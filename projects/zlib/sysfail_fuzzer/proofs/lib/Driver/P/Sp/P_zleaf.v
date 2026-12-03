(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma tleaf_bind : forall {A B} (t : itree node A) (f : A -> itree node B) r,
  RDriver_facts.tleaf (ITree.bind node t f) r -> exists x, RDriver_facts.tleaf t x /\ RDriver_facts.tleaf (f x) r.
Proof.
  intros A B t. induction t as [x|n k IH]; intros f r H; cbn [ITree.bind RDriver_facts.tleaf] in H.
  - exists x. split; [reflexivity| exact H].
  - destruct H as (rsp & H). destruct (IH rsp f r H) as (x & H1 & H2). exists x. split; [| exact H2]. exists rsp. exact H1.
Qed.
Lemma tleaf_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) y,
  RDriver_facts.tleaf (ebind t f) (Ok y) -> exists x, RDriver_facts.tleaf t (Ok x) /\ RDriver_facts.tleaf (f x) (Ok y).
Proof.
  intros A B t f y H. unfold ebind in H. destruct (tleaf_bind _ _ _ H) as ([|x] & H1 & H2); cbn in H2; [discriminate H2|].
  exists x. split; assumption.
Qed.

 
Lemma zliftD_leaf : forall {A} (req garb : Z -> Z -> Z) (mz : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (d : DS) s r s',
  RDriver_facts.tleaf (ZHooksD.zliftD raw_malloc raw_free req garb mz d s) (Ok (r, s')) ->
  exists g, mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (fst r, g).
Proof.
  intros A req garb mz d s r s' H. unfold ZHooksD.zliftD, bindD, getD, mbind, mret in H. cbn [ebind ITree.bind fst snd] in H.
  destruct (mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| | | ] eqn:E;
    try (unfold unrD, munr in H; cbn in H; discriminate H).
  exists g. unfold bindD, mbind in H.
  destruct (tleaf_ebind _ _ _ H) as ([[u1 d1] s1] & _ & H2). cbn [fst snd] in H2.
  destruct (tleaf_ebind _ _ _ H2) as ([[u2 d2] s2] & _ & H3). cbn [fst snd] in H3.
  unfold retD, mret in H3. cbn in H3. injection H3 as <- _. reflexivity.
Qed.

Print Assumptions zliftD_leaf.
