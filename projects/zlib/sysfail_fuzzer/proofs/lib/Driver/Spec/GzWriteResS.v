(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface ModelRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).

 
Definition zero_res_stmt : Prop :=
  forall g gh rg gh', gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh = Prog.MRet (rg, gh') ->
    fst rg = 0 \/ fst rg = -1.
Definition comp_res_stmt : Prop :=
  forall g flush gh rg gh', gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g flush gh = Prog.MRet (rg, gh') ->
    fst rg = 0 \/ fst rg = -1.

 
Lemma mall_bind_any : forall {A B} (Q : B -> Prop) (m : Prog.M A) (f : A -> Prog.M B),
  (forall a, ModelRel.mall Q (f a)) -> ModelRel.mall Q (Prog.mbind m f).
Proof.
  intros A B Q m f H. induction m as [a|bs k IH|c|k IH]; cbn.
  - apply H.
  - exact IH.
  - exact I.
  - intro b. apply IH.
Qed.

Lemma mall_bind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (m : Prog.M A) (f : A -> Prog.M B),
  ModelRel.mall P m -> (forall a, P a -> ModelRel.mall Q (f a)) -> ModelRel.mall Q (Prog.mbind m f).
Proof.
  intros A B P Q m f Hm H. induction m as [a|bs k IH|c|k IH]; cbn in *.
  - apply H, Hm.
  - apply IH, Hm.
  - exact I.
  - intro b. apply IH, Hm.
Qed.

Lemma sbind_any : forall {St A B} (Q : B * St -> Prop) (m : ZIface.SM St A) (f : A -> ZIface.SM St B) (s : St),
  (forall a s', ModelRel.mall Q (f a s')) -> ModelRel.mall Q (ZIface.sbind m f s).
Proof.
  intros St A B Q m f s H. unfold ZIface.sbind. apply mall_bind_any. intros [a s']. exact (H a s').
Qed.

Lemma sbind_post : forall {St A B} (P : A * St -> Prop) (Q : B * St -> Prop) (m : ZIface.SM St A)
  (f : A -> ZIface.SM St B) (s : St),
  ModelRel.mall P (m s) -> (forall a s', P (a, s') -> ModelRel.mall Q (f a s')) -> ModelRel.mall Q (ZIface.sbind m f s).
Proof.
  intros St A B P Q m f s Hm H. unfold ZIface.sbind. apply (mall_bind P); [exact Hm|].
  intros [a s'] Ha. exact (H a s' Ha).
Qed.

Section Res.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
  Variable gzerr_m : gzst -> Z -> option (list Z) -> ZIface.SM G gzst.
  Variable strerror_m : Z -> list Z.

  Definition res3 (p : Z * gzst * list Z * G) : Prop := fst (fst (fst p)) = 0 \/ fst (fst (fst p)) = -1.
  Definition res2 (p : Z * gzst * G) : Prop := fst (fst p) = 0 \/ fst (fst p) = -1.

  Local Ltac res_go :=
    repeat match goal with
    | |- ModelRel.mall _ (ZIface.sbind _ _ _) => apply sbind_any; intros ? ?
    | |- ModelRel.mall _ (ZIface.sret _ _) => unfold ZIface.sret; cbn [ModelRel.mall]; cbv [res3 res2 fst]; lia
    | |- context [match ?x with _ => _ end] => destruct x
    | |- _ => progress cbv beta iota zeta
    end.

  Lemma comp_tail_res : forall g ext flush s,
    ModelRel.mall res3 (gz_comp_tail hk gzerr_m strerror_m g ext flush s).
  Proof. intros g ext flush s. unfold gz_comp_tail. res_go. Qed.

  Lemma comp_x_res : forall g ext flush s,
    ModelRel.mall res3 (gz_comp_x hk gzerr_m strerror_m g ext flush s).
  Proof. intros g ext flush s. unfold gz_comp_x. res_go. all: apply comp_tail_res. Qed.

  Lemma comp_m_res : forall g flush s,
    ModelRel.mall res2 (gz_comp_m hk gzerr_m strerror_m g flush s).
  Proof.
    intros g flush s. unfold gz_comp_m. apply (sbind_post res3); [apply comp_x_res|].
    intros [[r g1] e1] s1 Hr. cbv beta iota. unfold ZIface.sret. cbn [ModelRel.mall].
    cbv [res3 res2 fst] in *. exact Hr.
  Qed.

  Lemma zero_loop_res : forall fuel first g s,
    ModelRel.mall res2 (zero_loop hk gzerr_m strerror_m fuel first g s).
  Proof.
    induction fuel as [|f IH]; intros first g s; cbn [zero_loop].
    - res_go.
    - res_go. all: apply IH.
  Qed.

  Lemma zero_m_res : forall g s,
    ModelRel.mall res2 (gz_zero_m hk gzerr_m strerror_m g s).
  Proof. intros g s. unfold gz_zero_m. res_go. all: apply zero_loop_res. Qed.
End Res.

Lemma mall_ret_eq : forall {A} (Q : A -> Prop) (m : Prog.M A) x, ModelRel.mall Q m -> m = Prog.MRet x -> Q x.
Proof. intros A Q m x H E. subst m. exact H. Qed.

Theorem gz_zero_m_res : zero_res_stmt.
Proof.
  intros g gh rg gh' E.
  exact (mall_ret_eq _ _ _ (zero_m_res HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh) E).
Qed.

Theorem gz_comp_m_res : comp_res_stmt.
Proof.
  intros g flush gh rg gh' E.
  exact (mall_ret_eq _ _ _ (comp_m_res HK (GzErrorS.gz_error_h HK) StrError.strerror_m g flush gh) E).
Qed.
