(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Deflate Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzDinvFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflMuL2C DeflMuKeepC.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition comp_g0 (g : gzst) : gzst := if gz_reset g =? 0 then g else gz_set_reset 0 (reset_strm g).

 
Definition comp_fl_endsx (flush : Z) (fuel : nat) (g : gzst) (ext : list Z) : bool := DeflMuL2C.fl_endsx flush fuel g ext.

 
Lemma comp_g0_fields : forall g,
  gz_size (comp_g0 g) = gz_size g /\ gz_avail_out (comp_g0 g) = gz_avail_out g /\ gz_avail_in (comp_g0 g) = gz_avail_in g
  /\ gz_next_in (comp_g0 g) = gz_next_in g /\ gz_in (comp_g0 g) = gz_in g /\ gz_direct (comp_g0 g) = gz_direct g.
Proof.
  intros g. unfold comp_g0, reset_strm. destruct (gz_reset g =? 0); [repeat split|].
  destruct (gz_strm g) as [|z ds|z st]; [| destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) |];
    destruct g; repeat split; reflexivity.
Qed.

Lemma comp_g0_in_src : forall g ext, in_src (comp_g0 g) ext = in_src g ext.
Proof.
  intros g ext. destruct (comp_g0_fields g) as (_ & _ & EA & EN & EI & _). unfold in_src. rewrite EA, EN, EI. reflexivity.
Qed.

 
Lemma comp_g0_strm : forall g z ds, gz_strm g = GzDef z ds -> GzDinvFacts.gz_dinv z ds ->
  Deflate.deflateStateCheck ds = false -> DeflateState.ds_gzhead ds = 0 ->
  DeflateState.ds_w_size ds = 32768 -> DeflateState.ds_lit_bufsize ds = 16384 ->
  exists z' ds', gz_strm (comp_g0 g) = GzDef z' ds' /\ GzDinvFacts.gz_dinv z' ds' /\ Deflate.deflateStateCheck ds' = false
    /\ DeflateState.ds_gzhead ds' = 0 /\ DeflateState.ds_w_size ds' = 32768 /\ DeflateState.ds_lit_bufsize ds' = 16384.
Proof.
  intros g z ds ES DV CK GH EW EL. unfold comp_g0.
  destruct (gz_reset g =? 0).
  - exists z, ds. split; [exact ES|]. split; [exact DV|]. split; [exact CK|]. split; [exact GH|].
    split; [exact EW | exact EL].
  - unfold reset_strm. rewrite ES.
    destruct (GzDinvFacts.reset14m_keep z ds DV GH CK) as (DV' & GH' & CK' & _ & _).
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn [fst snd] in DV', GH', CK'.
    destruct (GzCompRunPf.reset14m_wcfg ds (mkZCall [] 0 z) ds' zr ER) as (EW' & EL').
    exists (zr_strm zr), ds'. destruct g; cbn.
    split; [reflexivity|]. split; [exact DV'|]. split; [exact CK'|]. split; [exact GH'|].
    split; [lia | lia].
Qed.

 
Theorem comp_fl_endsx_g0 : forall (flush : Z) (g : gzst) (q : Z), 0 <= flush <= 5 -> GzWriteRun.gz_wokwc g ->
  gz_size g <> 0 -> gz_direct g = 0 ->
  (gz_next_in g = GpBuf q \/ (gz_next_in g = GpAt 0 /\ gz_avail_in g = 0 /\ q = 0)) ->
  comp_fl_endsx flush (dfuel (comp_g0 g)) (comp_g0 g) [] = true.
Proof.
  intros flush g q HF (WC & XA & XB & XC) NZ DZ NIQ.
  pose proof WC as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & NI & D1 & D0).
  destruct (D0 DZ) as (bo & os & z & ds & qo & EO & LO & BO & ES & GH0 & WS & LBS & HD & ENO & N0 & NQ & QS & AO).
  destruct (XB z ds ES) as (CK & DV).
  destruct (comp_g0_fields g) as (FS & FO & FA & FN' & FI & FD).
  destruct (comp_g0_strm g z ds ES DV CK GH0 WS LBS) as (z' & ds' & ES' & DV' & CK' & GH' & WS' & LBS').
   
  assert (QB : forall q', gz_next_in g = GpBuf q' -> 0 <= q' /\ 0 <= gz_avail_in g /\ q' + gz_avail_in g <= 2 * gz_want g).
  { intros q' E.
    destruct NI as [(a & Ea)|[(A0 & q0 & Eq & Q0)|(q0 & Eq & Q0 & AP & QBB)]].
    - rewrite E in Ea. discriminate Ea.
    - rewrite E in Eq. injection Eq as <-. lia.
    - rewrite E in Eq. injection Eq as <-. lia. }
  assert (AIN : 0 <= gz_avail_in g <= 2 * gz_want g).
  { destruct NIQ as [E|(_ & A0 & _)]; [destruct (QB q E) as (Q1 & Q2 & Q3); lia | lia]. }
  assert (LEN : zlength (in_src g []) = gz_avail_in g /\ Forall (fun b => 0 <= b < 256) (in_src g [])).
  { unfold in_src. destruct NIQ as [E|(E & A0 & _)].
    - rewrite E, EI. cbn [buf_bytes]. destruct (QB q E) as (Q1 & Q2 & Q3).
      unfold zfirst, zskip. unfold zlen, byte_list in LI, BI. split.
      + unfold zlength. rewrite length_firstn, length_skipn. clear - LI Q1 Q2 Q3. lia.
      + apply GzCompRunPf.Forall_firstn_c. apply GzCompRunPf.Forall_skipn_c. exact BI.
    - rewrite E, A0. cbn. split; [reflexivity| constructor]. }
  assert (WCG : DeflMuKeepC.Wc (comp_g0 g) []).
  { unfold DeflMuKeepC.Wc. rewrite FS, FO, FA, FN', comp_g0_in_src.
    split; [lia|].
    split; [exists z', ds'; split; [exact ES'|]; split; [exact DV'|]; split; [exact CK'|]; split; [exact GH'|];
            split; [exact WS' | exact LBS']|].
    split; [lia|]. split; [lia|].
    split; [intros q' E; exact (proj1 (QB q' E))|].
    exact LEN. }
  exact (DeflMuKeepC.dloop_fuel_wc flush HF (comp_g0 g) [] WCG).
Qed.



Theorem comp_fl_endsx_gx : forall (flush : Z) (g : gzst) (ext : list Z), 0 <= flush <= 5 -> GzWriteRun.gz_wokwc g ->
  gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_in g < 2 ^ 32 ->
  length (in_src g ext) = Z.to_nat (gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (in_src g ext) ->
  comp_fl_endsx flush (dfuel (comp_g0 g)) (comp_g0 g) ext = true.
Proof.
  intros flush g ext HF (WC & XA & XB & XC) NZ DZ AI LEN BIN.
  pose proof WC as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & (bi & bs & EI & LI & BI) & NI & D1 & D0).
  destruct (D0 DZ) as (bo & os & z & ds & qo & EO & LO & BO & ES & GH0 & WS & LBS & HD & ENO & N0 & NQ & QS & AO).
  destruct (XB z ds ES) as (CK & DV).
  destruct (comp_g0_fields g) as (FS & FO & FA & FN' & FI & FD).
  destruct (comp_g0_strm g z ds ES DV CK GH0 WS LBS) as (z' & ds' & ES' & DV' & CK' & GH' & WS' & LBS').
  assert (Q0 : forall q', gz_next_in g = GpBuf q' -> 0 <= q').
  { intros q' E.
    destruct NI as [(a & Ea)|[(A0 & q0 & Eq & Q0)|(q0 & Eq & Q0 & AP & QBB)]].
    - rewrite E in Ea. discriminate Ea.
    - rewrite E in Eq. injection Eq as <-. lia.
    - rewrite E in Eq. injection Eq as <-. lia. }
  assert (WCG : DeflMuKeepC.Wc (comp_g0 g) ext).
  { unfold DeflMuKeepC.Wc. rewrite FS, FO, FA, FN', comp_g0_in_src.
    split; [lia|].
    split; [exists z', ds'; split; [exact ES'|]; split; [exact DV'|]; split; [exact CK'|]; split; [exact GH'|];
            split; [exact WS' | exact LBS']|].
    split; [lia|]. split; [exact AI|].
    split; [exact Q0|].
    split; [unfold zlength; rewrite LEN; rewrite Z2Nat.id by lia; reflexivity | exact BIN]. }
  exact (DeflMuKeepC.dloop_fuel_wc flush HF (comp_g0 g) ext WCG).
Qed.

 
Theorem comp_fl_endsx_ok : forall (flush : Z) (g : gzst) (q : Z), 0 <= flush <= 5 -> GzWriteRun.gz_wokwc g ->
  gz_size g <> 0 -> gz_direct g = 0 ->
  (gz_next_in g = GpBuf q \/ (gz_next_in g = GpAt 0 /\ gz_avail_in g = 0 /\ q = 0)) ->
  negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH) = false ->
  comp_fl_endsx flush (dfuel (comp_g0 g)) (comp_g0 g) [] = true.
Proof. intros flush g q HF WW NZ DZ NIQ _. exact (comp_fl_endsx_g0 flush g q HF WW NZ DZ NIQ). Qed.

 
Theorem comp_fl_endsx_okx : forall (flush : Z) (g : gzst) (ext : list Z), 0 <= flush <= 5 -> GzWriteRun.gz_wokwc g ->
  gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_in g < 2 ^ 32 ->
  negb (gz_reset g =? 0) && (gz_avail_in g =? 0) && (flush =? ZW_NO_FLUSH) = false ->
  length (in_src g ext) = Z.to_nat (gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (in_src g ext) ->
  comp_fl_endsx flush (dfuel (comp_g0 g)) (comp_g0 g) ext = true.
Proof. intros flush g ext HF WW NZ DZ AI _ LEN BIN. exact (comp_fl_endsx_gx flush g ext HF WW NZ DZ AI LEN BIN). Qed.
