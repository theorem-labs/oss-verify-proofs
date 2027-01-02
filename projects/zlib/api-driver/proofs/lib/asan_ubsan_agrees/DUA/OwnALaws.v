(*                (J3 (a),           ): DUA/PairA.own_a_laws at DUA/OwnA's OWN_A (r4,          's j3r4): the side-2
   ownership keeps the kernel model running and invariant, ignores the stdout model, and does not depend on the order
   of the owned blocks (prim_sizesA under a permutation). NEW. *)
From Stdlib Require Import ZArith List Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv RSim PTotal AsanCtrl
  AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA PairA OwnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Lemma prim_sizesA_perm : forall X Y, Permutation X Y -> prim_sizesA X = prim_sizesA Y.
Proof. intros X Y HP. unfold prim_sizesA. induction HP; cbn [fold_right]; lia. Qed.

Section OwnALawsS. Context {rc : runConstT}.
Variable RESV : list (Z * Z).
Variables (PRIM_CAP ALLOC_CAP CNT_CAP : Z).

Theorem own_a_laws_inst : own_a_laws (OWN_A RESV PRIM_CAP ALLOC_CAP CNT_CAP).
Proof using .
  unfold own_a_laws. split; [|split].
  - intros X s mo H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & Hm & Hh & _). split; assumption.
  - intros X s mo v H. exact H.
  - intros X Y s mo HP H. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split; [rewrite <- (prim_sizesA_perm X Y HP); exact H6|].
    split; [exact H7|]. split; [exact H8|]. split; [exact H9|]. split; [exact H10|].
    split; [intros p n Hin; apply H11; eapply Permutation_in; [apply Permutation_sym; exact HP | exact Hin]|].
    split; [intros p ch Hl; eapply Permutation_in; [exact HP | exact (H12 p ch Hl)]|].
    split; [eapply Permutation_NoDup; [apply Permutation_map; exact HP | exact H13]|].
    eapply Permutation_Forall; [exact HP | exact H14].
Qed.
End OwnALawsS.
