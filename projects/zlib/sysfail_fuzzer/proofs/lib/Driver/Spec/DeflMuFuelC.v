(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWokC GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuL2C DeflMuKeepC.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition DLOOP_FUEL_C : Prop :=
  forall g ext flush, GzWriteRun.gz_wokwc g -> 8 <= gz_size g -> gz_direct g = 0 -> 0 <= flush <= 5 ->
    0 <= gz_avail_in g < 2 ^ 32 ->
    length (GzWrite_m.in_src g ext) = Z.to_nat (gz_avail_in g) ->
    Forall (fun b => 0 <= b < 256) (GzWrite_m.in_src g ext) ->
    DeflMuL2C.fl_endsx flush (GzWrite_m.dfuel g) g ext = true.

Lemma Wc_of_wokwc : forall g ext, GzWriteRun.gz_wokwc g -> 8 <= gz_size g -> gz_direct g = 0 ->
  0 <= gz_avail_in g < 2 ^ 32 ->
  length (GzWrite_m.in_src g ext) = Z.to_nat (gz_avail_in g) ->
  Forall (fun b => 0 <= b < 256) (GzWrite_m.in_src g ext) ->
  DeflMuKeepC.Wc g ext.
Proof.
  intros g ext (WC & XA & XB & XC) S8 DZ AI LEN BIN.
  pose proof WC as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  assert (NZ : gz_size g <> 0) by lia.
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & NI & D1 & D0).
  destruct (D0 DZ) as (bo & os & z & ds & q & EO & LO & BO & ES & GH0 & WS & LBS & HD & ENO & N0 & NQ & QS & AO).
  destruct (XB z ds ES) as (CK & DV).
  unfold DeflMuKeepC.Wc.
  split; [lia|].
  split. { exists z, ds. split; [exact ES|]. split; [exact DV|]. split; [exact CK|]. split; [exact GH0|].
           split; [exact WS | exact LBS]. }
  split; [lia|]. split; [exact AI|].
  split.
  { intros q' E.
    destruct NI as [(a & Ea)|[(A0 & q0 & Eq & Q0)|(q0 & Eq & Q0 & _ & _)]].
    - rewrite E in Ea. discriminate Ea.
    - rewrite E in Eq. injection Eq as <-. lia.
    - rewrite E in Eq. injection Eq as <-. lia. }
  split.
  { unfold zlength. rewrite LEN. rewrite Z2Nat.id by lia. reflexivity. }
  exact BIN.
Qed.

 
Theorem dloop_fuel_c : DLOOP_FUEL_C.
Proof.
  intros g ext flush WW S8 DZ HF AI LEN BIN.
  exact (DeflMuKeepC.dloop_fuel_wc flush HF g ext (Wc_of_wokwc g ext WW S8 DZ AI LEN BIN)).
Qed.
