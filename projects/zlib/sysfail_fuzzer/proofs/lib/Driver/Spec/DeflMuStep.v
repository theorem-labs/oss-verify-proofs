(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateGz GzHeader DeflateHdrpDef RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts GzWriteRun GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Lemma wok_ao_nn : forall g, gz_wok g -> gz_size g <> 0 -> gz_direct g = 0 -> 0 <= gz_avail_out g.
Proof.
  intros g W NZ DZ. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (_ & _ & _ & _ & D0).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & QS & AOq).
  clear -QS AOq. lia.
Qed.

 
Lemma wok_in_src_len : forall g, gz_wok g -> gz_size g <> 0 -> zlength (in_src g []) = gz_avail_in g.
Proof.
  intros g W NZ. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & (b & bs & EI & LI & _) & INC & _ & _).
  unfold in_src, zlength, zfirst, zskip, buf_bytes. rewrite EI. unfold zlen in LI.
  destruct INC as [(A0 & [NI | (q & NI & Q1)]) | (q & NI & Q0 & A1 & Q2)]; rewrite NI.
  - rewrite A0. reflexivity.
  - rewrite A0. reflexivity.
  - rewrite length_firstn, length_skipn. clear -SZ LI Q0 A1 Q2. lia.
Qed.

 
Lemma wok_call : forall g, GzWriteRun.gz_wokw g /\ 8 <= gz_size g /\ gz_direct g = 0 -> exists z ds, gz_strm g = GzDef z ds /\ GzDinvFacts.gz_dinv z ds /\ RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z) /\ zlength (in_src g []) = gz_avail_in g.
Proof.
  intros g (WW & S8 & DZ).
  pose proof WW as (W & XA & XB & XC).
  assert (NZ : gz_size g <> 0) by (clear -S8; lia).
  pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (_ & _ & _ & _ & D0).
  destruct (D0 DZ) as (bo & os & z & ds & q & _ & _ & _ & ES & _).
  destruct (XB z ds ES) as (CK & DV).
  exists z, ds. split; [exact ES|]. split; [exact DV|]. split.
  - apply (GzDinvFacts.gz_dinv_call g [] z ds W ES DV); [apply Forall_nil | reflexivity].
  - exact (wok_in_src_len g W NZ).
Qed.

Lemma defl_step_glue : forall g flush, GzWriteRun.gz_wokw g -> 8 <= gz_size g -> gz_direct g = 0 -> 0 <= flush <= 5 ->
  0 < gz_avail_out g ->
  let '(g', _, rc, made) := defl_step g [] flush in rc <> ZW_STREAM_ERROR ->
  exists z ds, gz_strm g = GzDef z ds
    /\ GzDinvFacts.gz_dinv z ds /\ DeflateState.ds_gzhead ds = 0
    /\ RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z)
    /\ zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush))
       <> Z_STREAM_ERROR
    /\ made = zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                         (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
    /\ gz_strm g' = GzDef (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                         (mkZCall (in_src g []) (gz_avail_out g) z) flush)))
                         (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                 (mkZCall (in_src g []) (gz_avail_out g) z) flush))
    /\ gz_avail_in g' = gz_avail_in g - zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds
                                                          (mkZCall (in_src g []) (gz_avail_out g) z) flush))
    /\ gz_avail_out g' = gz_avail_out g - made
    /\ GzWriteRun.gz_wokw g' /\ gz_size g' = gz_size g /\ gz_direct g' = gz_direct g
    /\ 0 <= gz_avail_out g'
    /\ zlength (in_src g []) = gz_avail_in g
    /\ zlength (in_src g' []) = gz_avail_in g'.
Proof.
  intros g flush WW S8 DZ FL AO.
  destruct (defl_step g [] flush) as [[[g' ext'] rc] made] eqn:ED. cbv beta iota zeta. intros NE.
  destruct (GzCompRunPf.ds_keep g flush g' ext' rc made WW FL ED) as [(WW' & _ & CR) _].
  destruct CR as (_ & Fsize & _ & _ & _ & Fdir & _).
  pose proof WW as (W & XA & XB & XC).
  assert (NZ : gz_size g <> 0) by (clear -S8; lia).
  assert (NZ' : gz_size g' <> 0) by (rewrite Fsize; exact NZ).
  assert (DZ' : gz_direct g' = 0) by (rewrite Fdir; exact DZ).
  pose proof (wok_ao_nn g' (proj1 WW') NZ' DZ') as AO'.
  pose proof (wok_in_src_len g W NZ) as IS.
  pose proof (wok_in_src_len g' (proj1 WW') NZ') as IS'.
  unfold defl_step in ED. destruct (gz_strm g) as [|z ds|z st] eqn:ES.
  1,3: injection ED as _ _ E3 _; subst rc; exfalso; exact (NE eq_refl).
  destruct (XB z ds eq_refl) as (CK & DV).
  pose proof W as (MD & W1 & W2 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (ZN NZ) as (SZ & _ & _ & _ & D0).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & EO & LO & BO & ES0 & GH0 & WS & LB & HD & ENO & N0 & NQ & QS & AOq).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0.
  assert (ZC : RefDeflateRel.zcall_ok (mkZCall (in_src g []) (gz_avail_out g) z))
    by (apply (GzDinvFacts.gz_dinv_call g [] z ds W ES DV); [apply Forall_nil | reflexivity]).
  exists z, ds. split; [reflexivity|]. split; [exact DV|]. split; [exact GH0|]. split; [exact ZC|].
  destruct (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall (in_src g []) (gz_avail_out g) z) flush)
    as [ds' zr] eqn:EG.
  cbn [fst snd].
  unfold in_adv in ED. cbv beta iota zeta in ED.
  injection ED as Eg _ Erc Emade.
  split; [rewrite Erc; cbv [Z_STREAM_ERROR]; cbv [ZW_STREAM_ERROR] in NE; exact NE|].
  split; [rewrite <- Emade; reflexivity|].
  split; [rewrite <- Eg; reflexivity|].
  split; [rewrite <- Eg; reflexivity|].
  split; [rewrite <- Eg, <- Emade; reflexivity|].
  split; [exact WW'|]. split; [exact Fsize|]. split; [exact Fdir|].
  split; [exact AO'|]. split; [exact IS | exact IS'].
Qed.
