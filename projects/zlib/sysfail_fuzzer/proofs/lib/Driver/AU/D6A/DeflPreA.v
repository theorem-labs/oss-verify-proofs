(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free
  Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflChainA_M.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition trl_okA (ds : deflate_state) (f : Z) (X : deflate_state) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  f = 4 ->
  -2 <= ds_wrap X <= 2
  /\ 0 <= ds_pending X /\ ds_pending X + 4 <= PBL /\ 0 <= cs_adler (ds_strm X) < 2 ^ 32
  /\ (f = 4 -> 0 < ds_wrap X ->
        fp_pre6 PBL (trl_stg X)
        /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63
        /\ 0 <= cs_total_in (ds_strm X)
        /\ (ds_wrap X = 2 -> ds_pending X + 8 <= PBL /\ cs_total_in (ds_strm X) < 2 ^ 64)).

 
Lemma bsafe_of_dsafe6h : forall CSAFE ds f, dsafe6h CSAFE ds f -> G4h ds f -> bsafe_f CSAFE ds f (X4g ds f).
Proof using .
  intros CSAFE ds f HS HG4.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  pose proof (proj1 (proj1 HG4)) as HG3.
  unfold bsafe_f.
  split; [exact Hf|]. split; [exact (Hai4 HG3)|]. split; [exact (Hlk4 HG3)|]. split; [exact (Hst4 HG3)|].
  split; [exact (Hlv4 HG3)|]. split; [exact (Hsg4 HG3)|].
  split; [exact (Hblk HG4)|].
  intros HG7. exact (Htl (conj HG4 HG7)).
Qed.

 
Lemma blk_trl : forall CSAFE ds f Y Y', bsafe_f CSAFE ds f Y -> deflate_blocks Y f = (Y', None) -> trl_okA ds f Y'.
Proof using .
  intros CSAFE ds f Y Y' HB E. unfold trl_okA. cbv zeta. intros Ef.
  destruct HB as (Hf & _ & _ & _ & _ & _ & Hblk & Htl).
  assert (Hbd : blocks_cond Y f = true -> BSf f Y = block_done -> f <> 4).
  { intros Hc Hb. exact (proj2 (proj1 (proj2 (proj2 (Hblk Hc)) Hb))). }
  assert (HG7 : G7f f Y /\ Y' = X7f f Y).
  { rewrite deflate_blocks_eq in E. unfold G7f, X7f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6x_G.X6f, X5f.
    destruct (blocks_cond Y f) eqn:Ebc.
    - unfold blocks_body in E. unfold BSf in Hbd |- *.
      destruct (run_compress_func Y f) as [s bs] eqn:Er. cbn [fst snd] in Hbd |- *.
      destruct bs; cbn in E; try discriminate E.
      + exfalso. exact (Hbd eq_refl eq_refl Ef).
      + injection E as <-. split; [right; split; reflexivity | reflexivity].
    - injection E as <-. split; [left; split; [reflexivity | lia] | reflexivity]. }
  destruct HG7 as [HG7 ->]. exact (Htl HG7).
Qed.



Section Props.
Variables (CSAFE : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation G := (ds_gzhead ds).

 
Definition P_INIT1A (X : deflate_state) : Prop :=
  ds_wrap X = 1 /\ 9 <= ds_w_bits X <= 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
  /\ 0 <= ds_strstart X < 2 ^ 31 /\ ds_pending X = 0 /\ 0 <= cs_adler (ds_strm X) < 2 ^ 32
  /\ 2 <= PBL /\ fp_pre6 PBL (hdr_stg X)
  /\ 0 <= ds_pending (flush_pending (hdr_stg X)) < 2 ^ 63 /\ ds_status (flush_pending (hdr_stg X)) = BUSY_STATE.

 
Definition P_GZNA (X : deflate_state) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ ds_pending X = 0
  /\ 10 <= PBL /\ fp_pre6 PBL (gzip_s3_spec X)
  /\ 0 <= ds_pending (flush_pending (gzip_s3_spec X)) < 2 ^ 63
  /\ ds_status (flush_pending (gzip_s3_spec X)) = BUSY_STATE.

 
Definition P_GZRA (X : deflate_state) : Prop :=
  ds_gzhead X = G /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4 /\ ds_pending X = 0 /\ 12 <= PBL
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X (ds_pending X).

 
Definition P_EXA (X : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X (ds_pending X) /\ hext_okx gzh (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_NAMEA (X : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_name gzh) (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_COMA (X : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_comment gzh) (ds_gzindex X) /\ ds_gzhead X = G.
Definition P_HCRCA (X : deflate_state) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X (ds_pending X) /\ ds_gzhead X = G.

 
Definition P_STA (X : deflate_state) : Prop := 0 <= ds_status X < 2 ^ 31.

 
Definition P_BLKA (X : deflate_state) : Prop := bsafe_f CSAFE ds f X.
Definition P_TRLA (X : deflate_state) : Prop := trl_okA ds f X.

 
Definition Q_HDRA (X X' : deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X' (ds_pending X') /\ ds_gzhead X' = ds_gzhead X /\ ds_gzindex X' = 0.
 
Definition Q_COMA (X X' : deflate_state) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6x_2.SI ds X' (ds_pending X') /\ ds_gzhead X' = ds_gzhead X.

End Props.

End FXG.
