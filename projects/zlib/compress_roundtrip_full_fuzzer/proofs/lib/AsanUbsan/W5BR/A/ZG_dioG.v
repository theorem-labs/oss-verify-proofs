(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BR/A/ZG_dioG.v from W5AR/A/ZG_dioG.v, stage md5                                  *)
(** * W5BR.A.ZG_dioG — A/ZG_drep's input / output separation record at every deflateInit2 geometry
      (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 6's first layer)

    [dio_sepAG I L WS HS LB nin nout lo sp] is A/ZG_drep's [dio_sep] with the window / prev / head / pending sizes as
    arguments (2 WS, 2 WS, 2 HS, 4 LB bytes), as W5R/P/Z_drepG's [dio_sepG] is for the plain image; the input
    facts stay under [0 < nin] (gzio's io_in).  [dio_sep_AG]: A/ZG_drep's record is the instance at 32768 / 32768 /
    16384.  Accessors [iog_*] take the old names' shapes.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow Asan.A.ZG_dview
  Asan.A.ZG_drep Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition io_inpAG (L : dlay) (WS HS LB : Z) (nin nout lo sp : Z) : Prop :=
  0 < dl_NI L /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp
  /\ apart (dl_NI L) nin (dl_NO L) nout
  /\ apart (dl_NI L) nin (dl_As L) DS_SIZE /\ apart (dl_NI L) nin (dl_Aw L) (2 * WS)
  /\ apart (dl_NI L) nin (dl_Ap L) (2 * WS) /\ apart (dl_NI L) nin (dl_Ah L) (2 * HS)
  /\ apart (dl_NI L) nin (dl_Ab L) (4 * LB) /\ apart (dl_NI L) nin (dl_S L) 112.

Record dio_sepAG (I : dimg) (L : dlay) (WS HS LB : Z) (nin nout lo sp : Z) : Prop := mkDioAG {
  iog_in : 0 <= nin /\ (0 < nin -> io_inpAG L WS HS LB nin nout lo sp);
  iog_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  iog_img : dl_NO L + nout <= 0x10000 \/ di_top I <= dl_NO L;
  iog_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  iog_ow : apart (dl_NO L) nout (dl_Aw L) (2 * WS);
  iog_op : apart (dl_NO L) nout (dl_Ap L) (2 * WS);  iog_oh : apart (dl_NO L) nout (dl_Ah L) (2 * HS);
  iog_ob : apart (dl_NO L) nout (dl_Ab L) (4 * LB);  iog_oS : apart (dl_NO L) nout (dl_S L) 112;
  iog_zo : sh_apart (dl_S L) (dl_NO L) nout
}.

(** A/ZG_drep's record is the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma dio_sep_AG : forall I L nin nout lo sp, dio_sep I L nin nout lo sp <-> dio_sepAG I L 32768 32768 16384 nin nout lo sp.
Proof.
  intros I L nin nout lo sp. split; intros []; constructor; assumption.
Qed.

Section DioInG.
Variables (I : dimg) (L : dlay) (WS HS LB nin nout lo sp : Z).
Hypothesis IO : dio_sepAG I L WS HS LB nin nout lo sp.

Lemma iog_nin : 0 <= nin.
Proof using IO. exact (proj1 (iog_in _ _ _ _ _ _ _ _ _ IO)). Qed.
Lemma iog_ni : 0 < nin -> 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp.
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [N H]. destruct (H P) as (A & B & C & _). tauto. Qed.
Lemma iog_io : 0 < nin -> apart (dl_NI L) nin (dl_NO L) nout.
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & X & _). exact X. Qed.
Lemma iog_is : 0 < nin -> apart (dl_NI L) nin (dl_As L) DS_SIZE.
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & X & _). exact X. Qed.
Lemma iog_iw : 0 < nin -> apart (dl_NI L) nin (dl_Aw L) (2 * WS).
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma iog_ip : 0 < nin -> apart (dl_NI L) nin (dl_Ap L) (2 * WS).
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma iog_ih : 0 < nin -> apart (dl_NI L) nin (dl_Ah L) (2 * HS).
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma iog_ib : 0 < nin -> apart (dl_NI L) nin (dl_Ab L) (4 * LB).
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. Qed.
Lemma iog_iS : 0 < nin -> apart (dl_NI L) nin (dl_S L) 112.
Proof using IO. intros P. destruct (iog_in _ _ _ _ _ _ _ _ _ IO) as [_ H]. destruct (H P) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. Qed.

(** The input-side facts in a form that needs no [0 < nin] (A/ZG_drep's io_*0). *)
Lemma iog_ni0 : nin = 0 \/ (0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp).
Proof using IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right]. apply iog_ni. pose proof iog_nin. lia. Qed.
Lemma iog_io0 : nin = 0 \/ apart (dl_NI L) nin (dl_NO L) nout.
Proof using IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right]. apply iog_io. pose proof iog_nin. lia. Qed.
Lemma iog_iw0 : nin = 0 \/ apart (dl_NI L) nin (dl_Aw L) (2 * WS).
Proof using IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right]. apply iog_iw. pose proof iog_nin. lia. Qed.
Lemma iog_is0 : nin = 0 \/ apart (dl_NI L) nin (dl_As L) DS_SIZE.
Proof using IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right]. apply iog_is. pose proof iog_nin. lia. Qed.
Lemma iog_iS0 : nin = 0 \/ apart (dl_NI L) nin (dl_S L) 112.
Proof using IO. destruct (Z.eq_dec nin 0) as [E|E]; [left; exact E|right]. apply iog_iS. pose proof iog_nin. lia. Qed.
End DioInG.

(** A/ZG_drep's [dio_full] at the sizes: with input to read, the record field by field in the old order. *)
Record dio_fullAG (I : dimg) (L : dlay) (WS HS LB : Z) (nin nout lo sp : Z) : Prop := mkDioFAG {
  fig_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= 2^47 /\ io_low L nin lo sp;
  fig_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  fig_img : dl_NO L + nout <= 0x10000 \/ di_top I <= dl_NO L;
  fig_io : apart (dl_NI L) nin (dl_NO L) nout;
  fig_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  fig_iw : apart (dl_NI L) nin (dl_Aw L) (2 * WS);
  fig_ip : apart (dl_NI L) nin (dl_Ap L) (2 * WS);  fig_ih : apart (dl_NI L) nin (dl_Ah L) (2 * HS);
  fig_ib : apart (dl_NI L) nin (dl_Ab L) (4 * LB);  fig_iS : apart (dl_NI L) nin (dl_S L) 112;
  fig_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  fig_ow : apart (dl_NO L) nout (dl_Aw L) (2 * WS);
  fig_op : apart (dl_NO L) nout (dl_Ap L) (2 * WS);  fig_oh : apart (dl_NO L) nout (dl_Ah L) (2 * HS);
  fig_ob : apart (dl_NO L) nout (dl_Ab L) (4 * LB);  fig_oS : apart (dl_NO L) nout (dl_S L) 112;
  fig_zo : sh_apart (dl_S L) (dl_NO L) nout
}.

Lemma dio_fullAG_of : forall I L WS HS LB nin nout lo sp, dio_sepAG I L WS HS LB nin nout lo sp -> 0 < nin ->
  dio_fullAG I L WS HS LB nin nout lo sp.
Proof.
  intros I L WS HS LB nin nout lo sp IO P. pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO P) as A. destruct IO as [[N H] B C D E F G Hh J K].
  destruct (H P) as (_ & _ & _ & X1 & X2 & X3 & X4 & X5 & X6 & X7). constructor; assumption.
Qed.

(** A/ZG_dkit's [io_openA] over [dio_sepAG]. *)
Ltac io_openAG IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  first [ pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO ltac:(lia)) as a | pose proof (iog_nin _ _ _ _ _ _ _ _ _ IO) as a ];
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as b.

(** A/ZG_dkit's [zsep_io] over [dio_sepAG], and the [slia] override with it ahead of ZG_dkitG's [zsepAG]. *)
Ltac zsep_withIOG IO f :=
  let X := fresh "SEP" in
  first [ pose proof (f _ _ _ _ _ _ _ _ _ IO ltac:(lia)) as X | pose proof (f _ _ _ _ _ _ _ _ _ IO) as X ];
  unfold_ds_sizes_in X; lia.
Ltac zsep_ioG :=
  lazymatch goal with
  | IO : dio_sepAG ?I ?L _ _ _ _ _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => zsep_withIOG IO iog_io
          | |- context [dl_As L] => zsep_withIOG IO iog_os
          | |- context [dl_Aw L] => zsep_withIOG IO iog_ow
          | |- context [dl_Ap L] => zsep_withIOG IO iog_op
          | |- context [dl_Ah L] => zsep_withIOG IO iog_oh
          | |- context [dl_Ab L] => zsep_withIOG IO iog_ob
          | |- context [dl_S L] => zsep_withIOG IO iog_oS
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_withIOG IO iog_is
          | |- context [dl_Aw L] => zsep_withIOG IO iog_iw
          | |- context [dl_Ap L] => zsep_withIOG IO iog_ip
          | |- context [dl_Ah L] => zsep_withIOG IO iog_ih
          | |- context [dl_Ab L] => zsep_withIOG IO iog_ib
          | |- context [dl_S L] => zsep_withIOG IO iog_iS
          end
      end
  end.

Ltac slia_W5AR_A_ZG_dioG :=
  first [ exact I | lia | solve [ geo_facts; lia ]
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | solve [ geo_facts; lia ] | zsep_ioG | zsepAG ] ] ].
Ltac slia_W5BR_A_ZG_dioG := slia_W5AR_A_ZG_dioG.
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= slia_W5BR_A_ZG_dioG.

(** A callee runs at a lower stack pointer. *)
Lemma dio_sepAG_lower : forall I L WS HS LB nin nout lo sp sp', sp' <= sp ->
  dio_sepAG I L WS HS LB nin nout lo sp -> dio_sepAG I L WS HS LB nin nout lo sp'.
Proof.
  intros I L WS HS LB nin nout lo sp sp' Hs H. destruct H as [IN]. constructor; try assumption.
  destruct IN as [N F]. split; [exact N|]. intros P. destruct (F P) as (A & B & C & R).
  split; [exact A|]. split; [exact B|]. split; [unfold io_low in *; lia| exact R].
Qed.
