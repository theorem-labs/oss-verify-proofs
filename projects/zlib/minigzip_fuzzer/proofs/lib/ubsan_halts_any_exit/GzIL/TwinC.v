(*         2026-11-02 (HNE-2 plain P5, gzio; image-free): the walk's state facts on srepS's twin (
   item 6, M2). gzio's zri holds the model state s; memory holds an exact twin t with InflateIeq.SEQ s t, and
   J6P/ICall6p runs on t. SEQ pins the live fields, and srepS's isk_rangesS bounds the rest; the code tables are read
   below is_next only, where SEQ pins the codes (GzIL/TwinA). So UIc, WCL and LXS4 cross to the twin. UIc_SEQ /
   WCL_SEQ follow ZiInflCarP.CAR_SEQ's proof; LXS4_SEQ is DP/Zi/ZiInflLiftP's. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateGarbBase InflateInv InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq InflateInvC InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRepS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require FlInf6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzIL Require Import TwinA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma isk_rangesW_of_S : forall s, IRepS.isk_rangesS s -> isk_rangesW s.
Proof. intros s H. exact H. Qed.

(** **          the walk's three state facts on the twin *)
Lemma iset_head0 : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Lemma UIc_SEQ : forall s t, InflateInvC.UIc s -> InflateIeq.SEQ s t -> IRepS.isk_rangesS t -> is_head s = 0 ->
  InflateInvC.UIc t.
Proof.
  intros s t ((SR & BH & WN) & SI & B39 & CK) SQ RG H0.
  pose proof SQ as SQ'. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ'.
  destruct SQ' as (EC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AWN & _).
  pose proof EC as EC'. unfold InflateIeq.icoreq in EC'.
  injection EC' as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                   Elc Edc Enext Esane Eback Eself.
  assert (H1 : is_head t = 0) by congruence.
  rewrite <- (iset_head0 s H0) in SR, SI. rewrite <- (iset_head0 t H1).
  split; [| split; [| split]].
  - split; [| split].
    + exact (SRNGq_SEQ s t SR EC AWN (isk_rangesW_of_S t RG)).
    + hsimpl. rewrite Ebits, Ehold. exact BH.
    + hsimpl. rewrite Ewblk, AWN, Ewbits, Ewsize. exact WN.
  - exact (sinv_SEQ s t SI SQ).
  - hsimpl. rewrite Ebits. exact B39.
  - unfold cks, ck_adl. intros; exact I.
Qed.

Lemma WCL_SEQ : forall s t, WCL s -> InflateIeq.SEQ s t -> WCL t.
Proof.
  intros s t WC SQ. destruct SQ as (EC & _). unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold WCL in *. rewrite Ewbits, Ewrap, Emode, Ewblk. exact WC.
Qed.

Lemma LXS4_SEQ : forall s1 s2, FlInf6p.LXS4 s1 -> InflateIeq.icoreq s2 = InflateIeq.icoreq s1 -> FlInf6p.LXS4 s2.
Proof.
  intros s1 s2 L EC. unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold FlInf6p.LXS4 in *. rewrite Emode, Ewrap, Ewbits, Eflags, Ehd, Eback. exact L.
Qed.

(** UI with bits <= 39 is UIc (                       ) *)
Lemma UIc_of_UI : forall s, InflateInvCall.UI s -> is_bits s <= 39 -> InflateInvC.UIc s.
Proof. intros s (U & SI & _ & CK) B. exact (conj U (conj SI (conj B CK))). Qed.
