(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzReadCP0.
Import ListNotations.
Open Scope Z_scope.

Definition skj_eq (g' g : gzst) : Prop :=
  gz_size g' = gz_size g /\ gz_junk g' = gz_junk g /\ gz_out g' = gz_out g /\ gz_have g' = gz_have g.

Ltac skj_close E :=
  let Ea := fresh "Ea" in let Eb := fresh "Eb" in let Ec := fresh "Ec" in let Ed := fresh "Ed" in
  destruct E as (Ea & Eb & Ec & Ed);
  repeat split; first [rewrite Ea; reflexivity | rewrite Eb; reflexivity | rewrite Ec; reflexivity
                       | rewrite Ed; reflexivity].

Lemma gz_error_m_skj : forall g e m a, skj_eq (gz_error_m g e m a) g.
Proof.
  intros g e m a. unfold skj_eq, gz_error_m.
  destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; cbn; repeat split.
Qed.

Lemma gz_error_h_skj : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> skj_eq g' g.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR) eqn:EM.
    + apply GzReadCP0.sret_mret in H as (-> & _). apply gz_error_m_skj.
    + apply GzReadCP0.sbind_mret in H as (r & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      apply gz_error_m_skj.
  - apply GzReadCP0.sret_mret in H as (-> & _). apply gz_error_m_skj.
Qed.

Section KeepS.
  Variable strerror_m : Z -> list Z.
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_load_skj : forall {G} (hk : ZHooksS.gzhooks G) g len s r s',
    gz_load_m strerror_m err hk g len s = MRet (r, s') -> skj_eq (snd r) g.
  Proof.
    intros G hk g len s r s' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & s2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & s3 & _ & H).
      destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). unfold skj_eq. cbn. repeat split.
        * apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          apply gz_error_h_skj in E2. unfold skj_eq in *. cbn. skj_close E2.
      + apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        apply gz_error_h_skj in E2. unfold skj_eq in *. cbn. skj_close E2.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); unfold skj_eq; cbn; repeat split.
  Qed.

  Lemma gz_avail_skj : forall {G} (hk : ZHooksS.gzhooks G) g s r s',
    gz_avail_m strerror_m err hk g s = MRet (r, s') -> skj_eq (snd r) g.
  Proof.
    intros G hk g s r s' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
    { apply GzReadCP0.sret_mret in H as (-> & _). unfold skj_eq. cbn. repeat split. }
    destruct (negb (gz_eof g =? 0)).
    { apply GzReadCP0.sret_mret in H as (-> & _). unfold skj_eq. cbn. repeat split. }
    destruct (gz_in g) as [[bi ii]|].
    2: { apply GzReadCP0.sret_mret in H as (-> & _). unfold skj_eq. cbn. repeat split. }
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
    apply gz_load_skj in E1. unfold skj_eq in *. cbn in E1.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; skj_close E1.
  Qed.
End KeepS.
