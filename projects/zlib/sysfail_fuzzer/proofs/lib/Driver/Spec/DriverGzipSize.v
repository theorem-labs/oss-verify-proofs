(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzGetsM GzRdOpsM.
Local Open Scope Z_scope.

Definition shape g := SZ0 g /\ 0 < gz_want g.

Section Size.
  Variable garb : Z -> Z -> Z.
  Variable f : nat.
  Local Notation hk := (ZHooksS.hooksS garb).
  Local Notation msg := StrError.strerror_m.
  Local Notation fail := (@GzErrorS.gz_error_h).
  Local Notation look := (fun G => @GzReadFuel.rd_look msg G).
  Local Notation dec := (fun G => @GzReadFuel.rd_decomp msg f G).

  Ltac size_leaf := unfold shape in *; rcl.
  Ltac size_case := match goal with
    | |- pk _ (if ?b then _ else _) => destruct b
    | |- pk _ (ZIface.sret _) => apply pk_ret; size_leaf
    end.
  Lemma clear g : shape g -> pk shape (GzRdOpsM.gz_again_clear fail hk g).
  Proof.
    intros S. unfold GzRdOpsM.gz_again_clear. destruct (negb (gz_again g =? 0)).
    - eapply pk_mono; [apply er_fr4|]. intros g1 H. size_leaf.
    - apply pk_ret; exact S.
  Qed.

  Lemma fread fuel skip fetch size items g : shape g ->
    pk (fun r => shape (snd r)) (GzRdOpsM.gzfread_m msg fail look dec hk fuel skip fetch size items g).
  Proof.
    intros [size0 want]. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear, shape.
    repeat stepRr. all: rcl.
  Qed.

  Lemma getc fuel skip fetch g : shape g ->
    pk (fun r => shape (snd r)) (GzRdOpsM.gzgetc_m msg fail look dec hk fuel skip fetch g).
  Proof.
    intros S. unfold GzRdOpsM.gzgetc_m. repeat size_case.
    eapply pk_bind; [apply clear; exact S|]. intros g1 S1. repeat size_case.
    eapply pk_bind; [apply read_sz; apply S1|]. intros [bytes g2] R.
    destruct bytes; apply pk_ret; cbn [snd] in *; unfold szr in R; destruct R as (H & W & _); exact (conj H W).
  Qed.

  Lemma getc_macro fuel skip fetch g : shape g ->
    pk (fun r => shape (snd r)) (GzRdOpsM.gzgetc_macro_m msg fail look dec hk fuel skip fetch g).
  Proof. intros S. unfold GzRdOpsM.gzgetc_macro_m. destruct (negb (gz_have g =? 0)); [apply pk_ret; exact S|now apply getc]. Qed.

  Lemma ungetc skip fetch c g : shape g ->
    pk (fun r => shape (snd r)) (GzRdOpsM.gzungetc_m msg fail look dec hk skip fetch c g).
  Proof.
    intros S. unfold GzRdOpsM.gzungetc_m. repeat size_case.
    eapply pk_bind with (P1:=shape).
    - repeat size_case. eapply pk_bind; [apply look_sz; apply S|]. intros [r g1] S1. apply pk_ret. size_leaf.
    - intros g1 S1. repeat size_case. eapply pk_bind; [apply clear; exact S1|]. intros g2 S2.
      eapply pk_bind with (P1:=fun r => shape (snd r)).
      + repeat size_case. eapply pk_mono; [apply skip_sz; apply S2|]. intros r Sr. size_leaf.
      + intros [r g3] S3. cbn [snd] in *. repeat size_case.
        eapply pk_bind; [apply er_fr4|]. intros g4 H. apply pk_ret. size_leaf.
  Qed.

  Lemma gets_loop fuel fetch len acc g : shape g ->
    pk (fun r => shape (snd r)) (GzGetsM.gzgets_loop msg fail look dec hk fuel fetch len acc g).
  Proof.
    revert len acc g. induction fuel as [|fuel IH]; intros len acc g S; cbn [GzGetsM.gzgets_loop].
    - apply pk_ret. exact S.
    - eapply pk_bind with (P1:=fun r => shape (snd r)).
      + destruct (gz_have g =? 0); [|apply pk_ret; exact S].
        eapply pk_mono; [apply fetch_sz; apply S|]. intros r Sr. size_leaf.
      + intros [r g1] S1. cbn [snd] in S1. cbv beta iota zeta. repeat size_case.
        destruct (GzGetsM.eol_index _ _) as [i|]; cbv beta iota zeta; repeat size_case; apply IH; exact S1.
  Qed.

  Lemma gets skip fetch len g : shape g ->
    pk (fun r => shape (snd r)) (GzGetsM.gzgets_m msg fail look dec hk skip fetch len g).
  Proof.
    intros S. unfold GzGetsM.gzgets_m. repeat size_case. eapply pk_bind with (P1:=shape).
    - destruct (negb (gz_again g =? 0)); [|apply pk_ret; exact S].
      eapply pk_mono; [apply er_fr4|]. intros g1 H. size_leaf.
    - intros g1 S1. eapply pk_bind with (P1:=fun r => shape (snd r)).
      + destruct (negb (gz_skip g1 =? 0)); [|apply pk_ret; exact S1].
        eapply pk_mono; [apply skip_sz; apply S1|]. intros r Sr. size_leaf.
      + intros [r g2] S2. cbn [snd] in *. cbv beta iota zeta. repeat size_case.
        eapply pk_bind with (P1:=fun r => shape (snd r)).
        * destruct (len-1 =? 0); [apply pk_ret; exact S2|apply gets_loop; exact S2].
        * intros [bytes g3] S3. cbv beta iota. repeat size_case.
  Qed.
End Size.
