(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Lemma sbind_mret : forall {G A B} (m : ZIface.SM G A) (k : A -> ZIface.SM G B) (gh : G) (b : B) (gh' : G),
  ZIface.sbind m k gh = Prog.MRet (b, gh') -> exists a gh1, m gh = Prog.MRet (a, gh1) /\ k a gh1 = Prog.MRet (b, gh').
Proof.
  intros G A B m k gh b gh' H. unfold ZIface.sbind in H.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E; cbn [Prog.mbind fst snd] in H; try discriminate.
  exists a, gh1. split; [reflexivity| exact H].
Qed.

Lemma sret_mret : forall {G A} (a b : A) (gh gh' : G), ZIface.sret a gh = Prog.MRet (b, gh') -> b = a /\ gh' = gh.
Proof. intros G A a b gh gh' H. unfold ZIface.sret in H. injection H as E1 E2. split; congruence. Qed.

Local Ltac sb H := apply sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

Lemma gz_init_res : forall {G} (hk : ZHooksS.gzhooks G) gzerr (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk gzerr g gh = Prog.MRet (a, gh') -> fst a = 0 \/ fst a = -1.
Proof.
  intros G hk gzerr g gh a gh' H. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply sret_mret in H. destruct H as [-> _]. left. reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply sret_mret in H. destruct H as [-> _]. left. reflexivity.
           ++ sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
        -- sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
      * sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
  - sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
Qed.
