(*           for        (claim               ;    )            (api r2          UBSAN, lps         ): D17b/DU/Sp/U_zleaf.v, the r2 DU
   port: the 11-15 D17b/DU/Sp/U_zleaf.v statements (package        , read through the replay filter) with the plain-tactic
   proofs of D17b/DP/Sp/P_zleaf.v (              , "text-identical but for DP.RDriver_facts"). One edit: D17b.DP.RDriver_facts
   -> D17b.DU.RDriver_facts (         's DU port). Same names (   ): tleaf_bind, tleaf_ebind, zliftD_leaf. *)
(* unit-d (P revision 3,           ): the P twin of        's               (text-identical but for DP.RDriver_facts). With
   RDriver_facts.implM_leaves (which adds [mleaf c s r s'] to any implM post), [zliftD_leaf] turns the leaf of a
   [ZHooksD.zliftD .. mz] call into the pure equation [mz (hooksD req garb) (mkG ..) = Prog.MRet (fst r, g)], so a model
   lemma about [mz] (ZiHdKept.inflate_hm_bufs_kept, the keeps-gzhead / is_head lemmas) applies at the arm. Shared by
   arm 20 (U_infpush) and unit-d's rev3 re-file sites (            's        ask). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState Malloc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the leaves of a bind / an exception bind *)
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

(** the call's result is the first component of the model function's MRet on the D-state's ghost *)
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
