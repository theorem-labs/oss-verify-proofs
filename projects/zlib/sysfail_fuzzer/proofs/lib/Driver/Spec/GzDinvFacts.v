(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzDinvFacts to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflatePost.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import OverlayFBS DeflateInvKeep DeflateInv DeflInvTally.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz RefDeflateRel RefDeflatePost DeflInvCore
  DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvStep DeflateApi2 Api14 AdlerModel DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdRdiRkBaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzWrite_m.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInitLib DeflInvInit.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZDefKeepG.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateParams.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHzNewU ZdRdiBlkDefU ZdHzPswU ZdRdiPswU ZdRdiStrmU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdPhDeflU ZdRdiLz0eU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiLf2U ZdRdiSymLoU ZdDeqParamsU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



Notation gz_dinv4 := GzDinvDef.gz_dinv4 (only parsing).



Notation gz_dinv := GzDinvDef.gz_dinv (only parsing).

Lemma gz_dinv_4 : forall z ds, gz_dinv z ds -> gz_dinv4 z ds.
Proof. intros z ds (A & B & C & D & _). split; [exact A|]. split; [exact B|]. split; [exact C | exact D]. Qed.

Lemma gz_dinv_of_4 : forall z ds, gz_dinv4 z ds -> ZdRdiDefU.r_lz0s ds -> ZdHzNewU.HZ14 ds ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds -> gz_dinv z ds.
Proof.
  intros z ds (A & B & C & D) L H K.
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|]. split; [exact L|]. split; [exact H | exact K].
Qed.

 
Lemma DI_status : forall s, DI s ->
    ds_status s <> EXTRA_STATE /\ ds_status s <> NAME_STATE /\ ds_status s <> COMMENT_STATE /\ ds_status s <> HCRC_STATE.
Proof.
  intros s (C & I). pose proof (di_live _ _ _ _ I) as (L1 & L2 & L3 & L4).
  replace (ds_status (zin s)) with (ds_status s) in L1, L2, L3, L4 by (destruct s; reflexivity).
  repeat split; assumption.
Qed.

Lemma zlength_cs_output : forall st, zlength (cs_output st) = zlength (cs_out_rev st).
Proof.
  intros st. unfold cs_output, zlength. rewrite rev_append_rev, app_nil_r, length_rev. reflexivity.
Qed.

 
Lemma DI_bits : forall s, DI s ->
  ds_block_start s <= ds_strstart s /\ 0 <= ds_lookahead s /\ (ds_level s = 0 -> ds_sym_next s = 0)
  /\ (ds_match_available s <> 0 -> ZdRdiDefU.r_slowlz s)
  /\ (ZdRdiDefU.r_slowlz s -> MIN_MATCH <= ds_match_length s -> ds_match_length s <= ds_lookahead s + 1)
  /\ (ds_level s = 0 -> ds_lookahead s = 0)
  /\ 0 <= ds_strstart s /\ ds_strstart s + ds_lookahead s <= 2 * ds_w_size s.
Proof.
  intros s (C & I).
  pose proof (di_bs _ _ _ _ I) as B. pose proof (di_look _ _ _ _ I) as LA. pose proof (di_sn0 _ _ _ _ I) as SN.
  pose proof (di_maslow _ _ _ _ I) as MS. pose proof (di_slow _ _ _ _ I eq_refl) as SL.
  pose proof (di_look0 _ _ _ _ I) as L0. pose proof (di_str _ _ _ _ I) as ST. pose proof (di_sl _ _ _ _ I) as SW.
  assert (EZ : ds_block_start (zin s) = ds_block_start s /\ ds_strstart (zin s) = ds_strstart s
               /\ ds_lookahead (zin s) = ds_lookahead s /\ ds_level (zin s) = ds_level s
               /\ ds_sym_next (zin s) = ds_sym_next s /\ ds_match_available (zin s) = ds_match_available s
               /\ ds_match_length (zin s) = ds_match_length s /\ ds_strategy (zin s) = ds_strategy s
               /\ ds_w_size (zin s) = ds_w_size s)
    by (destruct s; repeat split).
  destruct EZ as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  unfold lz_strat in MS, SL.
  rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9 in B, LA, SN, MS, SL, L0, ST, SW.
  unfold ZdRdiDefU.r_slowlz, lz_strat.
  split; [exact B|]. split; [exact LA|]. split; [exact SN|]. split; [exact MS|].
  split; [intros (L4 & LZ) M; exact (proj2 (proj2 (SL L4 LZ M)))|].
  split; [exact L0|]. split; [exact ST | exact SW].
Qed.

 
Lemma gz_dinv4_deflate : forall (z : zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao flush : Z),
    gz_dinv4 z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
    gz_dinv4 (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)))
            (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
    /\ GzWrite_m.zlen (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))) <= ao
    /\ 0 <= zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
         <= GzWrite_m.zlen inp.
Proof.
  intros z ds inp ao flush (DI0 & LB & AD & ZB) G0 ZC HF.
  destruct (DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null gz_header_zero ds (mkZCall inp ao z) flush G0 N1 N2 N3 N4).
  cbn [fst snd].
  pose proof (deflate_DI ds (mkZCall inp ao z) flush LB (DI_dwf ds DI0) DI0 ZC HF AD) as (OK & R).
  cbv zeta in R. destruct R as (DI1 & AD1).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & DK & ZP).
  set (S1 := fst (deflate_core (set_strm ds (cstrm_of_call (mkZCall inp ao z))) flush)) in *.
  set (RC := snd (deflate_core (set_strm ds (cstrm_of_call (mkZCall inp ao z))) flush)) in *.
  destruct DK as (_ & _ & _ & _ & _ & _ & _ & Elit).
  unfold zpost_ok in ZP. cbn [zc_input zc_avail_out zc_strm] in ZP.
  destruct ZP as ((NI0 & AI0 & NIA) & (AO0 & AOE) & _ & (TI & TO & _ & DT) & _ & _).
  unfold DADLER2 in AD1.
  unfold zret_of_cs, zstrm_of_cs. cbn [zr_strm zr_output zr_consumed zs_adler zs_total_in zs_total_out zs_data_type].
  unfold gz_dinv4, GzWrite_m.zlen.
  pose proof (zlength_cs_output (ds_strm S1)) as Eo. unfold zlength in Eo, NIA, AOE.
  split; [| split].
  - split; [exact DI1|]. split; [rewrite Elit; exact LB|]. split; [exact AD1|]. split; [exact TI|]. split; [exact TO | exact DT].
  - lia.
  - lia.
Qed.

 
Lemma gz_new_deflate : forall (z : zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao flush : Z),
    gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
    ZdRdiDefU.r_lz0s (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
    /\ ZdHzNewU.HZ14 (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
                     (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk
         (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)).
Proof.
  intros z ds inp ao flush DV G0 ZC HF.
  pose proof DV as (DI0 & LB & AD & ZB & LZ & HZ & (LF & SY)).
  destruct (DI_status ds DI0) as (N1 & N2 & N3 & N4).
  destruct (DI_bits ds DI0) as (Bs & _ & _ & Ms & _).
  pose proof (gz_dinv4_deflate z ds inp ao flush (gz_dinv_4 z ds DV) G0 ZC HF) as ((DI1 & _) & _).
  destruct (DI_bits _ DI1) as (_ & _ & _ & _ & Sl1 & _).
  split; [| split].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiLz0eU.lz0s_deflate_gm _ _ _ _ LZ Bs Ms Sl1).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdPhDeflU.hz14_deflate_null;
      [exact (ZcHwlU.DREL_refl_DI ds DI0) | exact HZ | exact LB | | exact G0 | exact N1 | exact N2 | exact N3 | exact N4].
    split; [exact (DI_dwf ds DI0)|]. split; [exact ZC|]. split; [exact HF|]. split; [exact AD | exact DI0].
  - split.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiLf2U.lf2_deflate_gm _ _ _ _ (proj1 HF) LF).
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiSymLoU.symlo_deflate_gm _ _ _ _ Bs SY).
Qed.

 
Lemma gz_dinv_deflate : forall (z : zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao flush : Z),
    gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
    gz_dinv (zr_strm (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush)))
            (fst (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
    /\ GzWrite_m.zlen (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))) <= ao
    /\ 0 <= zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) flush))
         <= GzWrite_m.zlen inp.
Proof.
  intros z ds inp ao flush DV G0 ZC HF.
  destruct (gz_dinv4_deflate z ds inp ao flush (gz_dinv_4 z ds DV) G0 ZC HF) as (DV4 & LO & LC).
  destruct (gz_new_deflate z ds inp ao flush DV G0 ZC HF) as (LZ & HZ & BK).
  split; [exact (gz_dinv_of_4 _ _ DV4 LZ HZ BK)|]. split; [exact LO | exact LC].
Qed.

 
Lemma rk_strm_fields : forall s, deflateStateCheck s = false ->
  cs_total_in (ds_strm (fst (deflateResetKeep s))) = 0 /\ cs_total_out (ds_strm (fst (deflateResetKeep s))) = 0
  /\ cs_data_type (ds_strm (fst (deflateResetKeep s))) = Z_UNKNOWN.
Proof.
  intros s CK. unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
  destruct (ds_wrap s <? 0); dsr; cbn; repeat split; reflexivity.
Qed.

 
Lemma gz_dinv4_reset : forall (z : zstrm) (ds : DeflateState.deflate_state),
    gz_dinv4 z ds -> DeflateState.ds_gzhead ds = 0 -> Deflate.deflateStateCheck ds = false ->
    gz_dinv4 (zr_strm (snd (Api14.deflateReset14_m ds (mkZCall [] 0 z)))) (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))).
Proof.
  intros z ds (DI0 & LB & _ & _) G0 CK.
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  set (s := set_strm ds st).
  pose proof (rk_u8a_call z) as U. fold st in U.
  assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
  pose proof (rs_key ds st CK U (or_introl DI0)) as (DIR & CR). fold s in DIR, CR.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.resetkeep14_eq s CKs) as EQ.
  pose proof (rk_fields s CKs) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                   & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in Elb, Ewr.
  pose proof (rk_strm_fields s CKs) as (Eti & Eto & Edt).
  pose proof (rk_adler ds z CK) as EA.
  unfold DeflateApi2.deflateResetKeep_m in EA. fold st in EA. fold s in EA.
  assert (EK : deflateResetKeep s = (fst (deflateResetKeep s), Z_OK))
    by (rewrite (Api14.deflateResetKeep_prefix s CKs); reflexivity).
  rewrite EK in EA. cbv beta iota in EA. cbn [fst snd] in EA.
  set (k := fst (deflateResetKeep s)) in *.
  assert (E14 : Api14.deflateReset14_m ds (mkZCall [] 0 z)
                = (set_matches (set_gzhead (lm_init k) 0) 0,
                   zret_of_cs (ds_strm (set_matches (set_gzhead (lm_init k) 0) 0)) Z_OK)).
  { unfold Api14.deflateReset14_m, Api14.deflateReset14. fold st. fold s. rewrite EQ.
    rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.lm_init14_eq k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.rk14_mt s) (ds_strstart s mod 2 ^ 32)). reflexivity. }
  pose proof (lm_fields k) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  cbv zeta in Llb, Lwr, Lstrm.
  unfold zret_of_cs, zstrm_of_cs in EA. cbn [zr_strm zs_adler] in EA.
  assert (Es : ds_lit_bufsize s = ds_lit_bufsize ds) by reflexivity.
  

  revert DIR CR Lstrm Llb Lwr E14. generalize (lm_init k). intros L DIR CR Lstrm Llb Lwr E14.
  assert (DIg : DI (set_gzhead L 0))
    by (split; [exact CR | apply DeflInvStep.dinv_zin, dinv_set_gzhead, DIR]).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.DI_set_matches14 _ 0 DIg ltac:(lia)) as DIT.
  assert (ES : ds_strm (set_matches (set_gzhead L 0) 0) = ds_strm L) by (destruct L; reflexivity).
  assert (EL : ds_lit_bufsize (set_matches (set_gzhead L 0) 0) = ds_lit_bufsize L) by (destruct L; reflexivity).
  assert (EW : ds_wrap (set_matches (set_gzhead L 0) 0) = ds_wrap L) by (destruct L; reflexivity).
  rewrite E14. cbn [fst snd].
  set (T := set_matches (set_gzhead L 0) 0) in *. clearbody T.
  unfold gz_dinv4, zret_of_cs, zstrm_of_cs. cbn [zr_strm zs_adler zs_total_in zs_total_out zs_data_type].
  rewrite ES, EL, EW, Lstrm, Llb, Lwr, Elb, Ewr, Es.
  split; [exact DIT|].
  split; [exact LB|].
  split.
  - rewrite EA. destruct (rk_wrap (ds_wrap ds) =? 2) eqn:E2.
    + apply Z.eqb_eq in E2. rewrite E2. unfold DeflateLz.crc32_init. split; [lia | intros X; discriminate X].
    + unfold DeflateLz.adler32_init. split; [lia | intros _; exact AdlerModel.adler_canon_1].
  - rewrite Eti, Eto, Edt. unfold Z_UNKNOWN. lia.
Qed.

 
Lemma reset_new : forall (z : zstrm) (ds : DeflateState.deflate_state),
    DeflateInv.DI ds -> Deflate.deflateStateCheck ds = false ->
    ZdRdiDefU.r_lz0s (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)))
    /\ ZdHzNewU.HZ14 (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))) (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))).
Proof.
  intros z ds DI0 CK.
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  set (s := set_strm ds st).
  assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.resetkeep14_eq s CKs) as EQ.
  pose proof (rk_fields s CKs) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                   & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  set (k := fst (deflateResetKeep s)) in *.
  assert (E14 : fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)) = set_matches (set_gzhead (lm_init k) 0) 0).
  { unfold Api14.deflateReset14_m, Api14.deflateReset14. fold st. fold s. rewrite EQ.
    rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.lm_init14_eq k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.rk14_mt s)
                  (ds_strstart s mod 2 ^ 32)). reflexivity. }
  assert (HLk : arr_len (ds_head k) = ds_hash_size k).
  { rewrite Ehd, Ehs. unfold s. dsr. exact (cf_hl _ (proj1 DI0)). }
  pose proof (lm_fields k) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  revert E14 Lml Lpl Lma Lla Lhd Lhs. generalize (lm_init k). intros L E14 Lml Lpl Lma Lla Lhd Lhs.
  rewrite E14.
  assert (F : ds_match_length (set_matches (set_gzhead L 0) 0) = ds_match_length L
              /\ ds_prev_length (set_matches (set_gzhead L 0) 0) = ds_prev_length L
              /\ ds_match_available (set_matches (set_gzhead L 0) 0) = ds_match_available L
              /\ ds_lookahead (set_matches (set_gzhead L 0) 0) = ds_lookahead L
              /\ ds_head (set_matches (set_gzhead L 0) 0) = ds_head L
              /\ ds_hash_size (set_matches (set_gzhead L 0) 0) = ds_hash_size L
              /\ ds_matches (set_matches (set_gzhead L 0) 0) = 0)
    by (destruct L; repeat split).
  destruct F as (Fml & Fpl & Fma & Fla & Fhd & Fhs & Fmt).
  split.
  - unfold ZdRdiDefU.r_lz0s. rewrite Fml, Fpl, Fma, Fla, Lml, Lpl, Lma, Lla. unfold MIN_MATCH.
    split; [right; lia|]. split; [right; lia|]. split; [intros _; lia|].
    split; [intros X; exfalso; exact (X eq_refl) | intros X; lia].
  - apply ZdHzNewU.HZ14_empty0; [exact Fmt | | rewrite Fla; exact Lla].
    intros h Hh. rewrite Fhd, Lhd. rewrite Fhs, Lhs in Hh.
    change (ds_head (clear_hash k)) with (ZdRdiPswU.clrh k).
    exact (ZdRdiPswU.clrh_get k h HLk Hh).
Qed.

 
Lemma gz_dinv_reset : forall (z : zstrm) (ds : DeflateState.deflate_state),
    gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> Deflate.deflateStateCheck ds = false ->
    gz_dinv (zr_strm (snd (Api14.deflateReset14_m ds (mkZCall [] 0 z)))) (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))).
Proof.
  intros z ds DV G0 CK.
  pose proof DV as (DI0 & _ & _ & _ & _ & _ & BK).
  destruct (reset_new z ds DI0 CK) as (LZ & HZ).
  apply gz_dinv_of_4; [exact (gz_dinv4_reset z ds (gz_dinv_4 z ds DV) G0 CK) | exact LZ | exact HZ |].
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) BK).
Qed.

 
Lemma Forall_firstn_h : forall (A : Type) (P : A -> Prop) n (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros [|a l] H; cbn; try constructor.
  inversion H; subst. assumption. apply IH. inversion H; subst. assumption.
Qed.
Lemma Forall_skipn_h : forall (A : Type) (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros [|a l] H; cbn; try assumption; try constructor.
  apply IH. inversion H; subst. assumption.
Qed.
Lemma length_firstn_le_h : forall (A : Type) n (l : list A), (length (firstn n l) <= length l)%nat.
Proof. intros A n l. rewrite length_firstn. lia. Qed.
Lemma length_skipn_le_h : forall (A : Type) n (l : list A), (length (skipn n l) <= length l)%nat.
Proof. intros A n l. rewrite length_skipn. lia. Qed.

 
Lemma gz_dinv_call : forall (g : GzStateS.gzst) (ext : list Z) (z : zstrm) (ds : DeflateState.deflate_state),
    GzWrite_m.gz_wok g -> GzStateS.gz_strm g = GzStateS.GzDef z ds -> gz_dinv z ds ->
    GzWrite_m.byte_list ext -> GzWrite_m.zlen ext < 2 ^ 31 ->
    RefDeflateRel.zcall_ok (mkZCall (GzWrite_m.in_src g ext) (GzStateS.gz_avail_out g) z).
Proof.
  intros g ext z ds WOK HS (_ & _ & (A0 & _) & (TI & TO & DT) & _) BX LX.
  unfold GzWrite_m.gz_wok in WOK.
  destruct WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  assert (NZ : GzStateS.gz_size g <> 0).
  { intros E. destruct (S0 E) as (_ & _ & E2 & _). rewrite HS in E2. discriminate E2. }
  destruct (SN NZ) as (Esz & (bi & bs & Ein & Lbs & Bbs) & _ & D1 & D0).
  assert (DZ : GzStateS.gz_direct g = 0).
  { destruct Di as [Di|Di]; [exact Di|]. destruct (D1 Di) as (_ & E2). rewrite HS in E2. discriminate E2. }
  destruct (D0 DZ) as (bo & os & z' & ds' & q & _ & _ & _ & _ & _ & _ & _ & Q0 & Q1 & Q2 & Eao).
  unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input].
  split; [split; [exact TI| split; [exact TO| split; [lia | exact DT]]]|].
  unfold GzWrite_m.in_src, GzWrite_m.zfirst, GzWrite_m.zskip.
  unfold GzWrite_m.byte_list, GzWrite_m.zlen in *.
  split; [lia|].
  destruct (GzStateS.gz_next_in g) as [q'|a'].
  - rewrite Ein. cbn [GzWrite_m.buf_bytes]. split.
    + unfold zlength.
      pose proof (length_firstn_le_h _ (Z.to_nat (GzStateS.gz_avail_in g)) (skipn (Z.to_nat q') bs)) as L1.
      pose proof (length_skipn_le_h _ (Z.to_nat q') bs) as L2. lia.
    + apply Forall_firstn_h. apply Forall_skipn_h. exact Bbs.
  - split.
    + unfold zlength. pose proof (length_firstn_le_h _ (Z.to_nat (GzStateS.gz_avail_in g)) ext) as L1. lia.
    + apply Forall_firstn_h. exact BX.
Qed.

 
Lemma mbind_ret_inv : forall (A B : Type) (m : M A) (f : A -> M B) (b : B),
    mbind m f = MRet b -> exists a, m = MRet a /\ f a = MRet b.
Proof.
  intros A B m f b H. destruct m as [a | bs k | c | k]; cbn in H; [exists a; split; [reflexivity | exact H] | discriminate H ..].
Qed.

Lemma sbind_ret_inv : forall (St A B : Type) (m : SM St A) (f : A -> SM St B) (s : St) (b : B) (s' : St),
    sbind m f s = MRet (b, s') -> exists a s1, m s = MRet (a, s1) /\ f a s1 = MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold sbind in H. apply mbind_ret_inv in H as ([a s1] & E1 & E2).
  exists a, s1. split; [exact E1 | exact E2].
Qed.

 
Lemma init_state_dinv4 : forall (L : DeflateState.deflate_state),
    DI L -> ds_gzhead L = 0 -> ds_lit_bufsize L = Z.shiftl 1 (8 + 6) -> ds_wrap L = 2 ->
    zs_total_in (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 -> zs_total_out (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 ->
    zs_adler (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 ->
    zs_data_type (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = Z_UNKNOWN ->
    gz_dinv4 (zr_strm (zret_of_cs (ds_strm (set_matches (set_gzhead L 0) 0)) Z_OK))
                           (set_matches (set_gzhead L 0) 0).
Proof.
  intros L DIL Lgz Llb Lwr Zti Zto Zad Zdt.
  assert (DIg : DI (set_gzhead L 0)) by (rewrite <- Lgz, set_gzhead_same; exact DIL).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.DI_set_matches14 _ 0 DIg ltac:(lia)) as DIT.
  assert (ES : ds_strm (set_matches (set_gzhead L 0) 0) = ds_strm L) by (destruct L; reflexivity).
  assert (EL : ds_lit_bufsize (set_matches (set_gzhead L 0) 0) = ds_lit_bufsize L) by (destruct L; reflexivity).
  assert (EW : ds_wrap (set_matches (set_gzhead L 0) 0) = ds_wrap L) by (destruct L; reflexivity).
  rewrite ES. unfold gz_dinv4. rewrite EL, EW, Zti, Zto, Zad, Zdt, Llb, Lwr.
  split; [exact DIT|]. split; [cbv; discriminate|]. split; [split; [lia | intros X; discriminate X]|].
  unfold Z_UNKNOWN. lia.
Qed.

 
Lemma fill_set_zero : forall (a : arr) n h, arr_len a = n -> 0 <= h < n ->
  arr_get (arr_fill (arr_set a (n - 1) 0) 0 (n - 1) 0) h = 0.
Proof.
  intros a n h L Hh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, L.
  destruct (Z.ltb_spec h (0 + Z.max 0 (n - 1))) as [Lt|Ge].
  - replace ((0 <=? h) && true && ((0 <=? h) && (h <? n))) with true; [reflexivity|].
    symmetry. repeat (apply andb_true_iff; split); try apply Z.leb_le; try apply Z.ltb_lt; lia.
  - replace ((0 <=? h) && false && ((0 <=? h) && (h <? n))) with false by (rewrite andb_false_r; reflexivity).
    replace h with (n - 1) by lia. rewrite arr_get_set_same by lia. reflexivity.
Qed.

 
Lemma slm_new : forall (gw gp gh gb : Z -> Z) (b0 bw bp bh bb : blk) (cs : cstrm) (wrp wb9 lv strat : Z),
    DI (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8) ->
    ZdRdiDefU.r_lz0s (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    /\ ZdHzNewU.HZ14 (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
                     (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk
         (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    /\ ds_matches (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8) = 0.
Proof.
  intros gw gp gh gb b0 bw bp bh bb cs wrp wb9 lv strat DIL.
  pose proof (DeflInitLib.scalars_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    as (Sss & Sla & _ & Sbs & _ & _ & _ & _ & Sml & Spl & Sma & Smt & Ssn & _).
  pose proof (DeflInitLib.arrs_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ahd).
  pose proof (DeflInitLib.sizes_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8) as (_ & Shs & _).
  set (L := DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8) in *.
  split; [| split; [| split]].
  - unfold ZdRdiDefU.r_lz0s. rewrite Sml, Spl, Sma, Sla. unfold MIN_MATCH.
    split; [right; lia|]. split; [right; lia|]. split; [intros _; lia|].
    split; [intros X; exfalso; exact (X eq_refl) | intros X; lia].
  - apply ZdHzNewU.HZ14_empty0; [exact Smt | | exact Sla].
    pose proof (cf_hl _ (proj1 DIL)) as HL. rewrite Ahd, Shs, arr_len_fill, arr_len_set in HL.
    intros h Hh. rewrite Shs in Hh. rewrite Ahd. exact (fill_set_zero _ _ h HL Hh).
  - split.
    + intros _. rewrite Sss, Sbs, Sla. split; reflexivity.
    + intros _ N. exfalso. exact (N Ssn).
  - exact Smt.
Qed.



Lemma init_state_dinv : forall (L : DeflateState.deflate_state),
    DI L -> ds_gzhead L = 0 -> ds_lit_bufsize L = Z.shiftl 1 (8 + 6) -> ds_wrap L = 2 ->
    zs_total_in (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 -> zs_total_out (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 ->
    zs_adler (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = 0 ->
    zs_data_type (zr_strm (zret_of_cs (ds_strm L) Z_OK)) = Z_UNKNOWN ->
    ZdRdiDefU.r_lz0s L -> ZdHzNewU.HZ14 L L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk L -> ds_matches L = 0 ->
    gz_dinv (zr_strm (zret_of_cs (ds_strm (set_matches (set_gzhead L 0) 0)) Z_OK))
                           (set_matches (set_gzhead L 0) 0).
Proof.
  intros L DIL Lgz Llb Lwr Zti Zto Zad Zdt LZ HZ BK MT.
  apply gz_dinv_of_4; [exact (init_state_dinv4 L DIL Lgz Llb Lwr Zti Zto Zad Zdt) | exact LZ | | exact BK].
  apply (ZdHzNewU.HZ14_by L L); [exact HZ | unfold ZdHzNewU.hz14f; rewrite MT; reflexivity | reflexivity].
Qed.



Local Strategy expand [DeflInitLib.sLM DeflInitLib.sTI DeflInitLib.sRK DeflInitLib.sIF DeflInitLib.sI5 DeflInitLib.sI1].
Local Strategy 1000 [s_fin s_pb s_lbs s_hd s_prv s_win s_setup].

 
Lemma body_inv : forall (St : Type) (hk : zhooks St) (zc : ZCall) (level strategy : Z) (s s' : St)
    (ds : DeflateState.deflate_state) (zr : ZRet),
    Api14.deflateInit2_14_m hk zc level 8 31 8 strategy s = MRet ((Some ds, zr), s') ->
    0 <= di_level level <= 9 /\ 0 <= strategy <= 4
    /\ exists b0 rw rp rh rb s5,
         Api14.dinit14_k5 hk (cs_init zc) (di_level level) 8 strategy
           (s_pb (s_lbs (s_hd (s_prv (s_win (s_setup (fun _ => 0) b0 (cs_init zc) (di_wrap 31) (di_wb9 31) 8) rw) rp) rh) 8) rb)
           s5 = MRet ((Some ds, zr), s').
Proof.
  intros St hk zc level strategy s s' ds zr H.
  unfold Api14.deflateInit2_14_m in H.
  destruct (di_bad level 8 31 8 strategy) eqn:DB; [unfold sret in H; discriminate H|].
  unfold di_bad, di_chk in DB. rewrite !Bool.orb_false_iff in DB.
  destruct DB as (_ & (((((((((_ & _) & _) & _) & _) & L0) & L9) & S0) & S4) & _)).
  apply Z.ltb_ge in L0. apply Z.ltb_ge in L9. apply Z.ltb_ge in S0. apply Z.ltb_ge in S4. unfold Z_FIXED in S4.
  split; [lia|]. split; [lia|].
  unfold Api14.dinit14_body in H.
  apply sbind_ret_inv in H as (r0 & s1 & _ & H).
  destruct r0 as [[b0 g0']|]; [| unfold sret in H; discriminate H].
  unfold Api14.dinit14_k1 in H. apply sbind_ret_inv in H as (rw & s2 & _ & H).
  unfold Api14.dinit14_k2 in H. apply sbind_ret_inv in H as (rp & s3 & _ & H).
  unfold Api14.dinit14_k3 in H. apply sbind_ret_inv in H as (rh & s4 & _ & H).
  unfold Api14.dinit14_k4 in H. apply sbind_ret_inv in H as (rb & s5 & _ & H).
  exists b0, rw, rp, rh, rb, s5. exact H.
Qed.

 
Lemma k5_inv : forall (St : Type) (hk : zhooks St) (cs : cstrm) (lvl strategy : Z) (s1 : DeflateState.deflate_state)
    (rw rp rh rb : option (blk * (Z -> Z))) (s s' : St) (ds : DeflateState.deflate_state) (zr : ZRet),
    Api14.dinit14_k5 hk cs lvl 8 strategy (s_pb (s_lbs (s_hd (s_prv (s_win s1 rw) rp) rh) 8) rb) s = MRet ((Some ds, zr), s') ->
    exists gw gp gh gb bw bp bh bb rc,
      rw = Some (bw, gw) /\ rp = Some (bp, gp) /\ rh = Some (bh, gh) /\ rb = Some (bb, gb)
      /\ Api14.deflateReset14 (s_fin (s_pb (s_lbs (s_hd (s_prv (s_win s1 rw) rp) rh) 8) rb) lvl strategy 8) = (ds, rc)
      /\ zr = zret_of_cs (ds_strm ds) rc.
Proof.
  intros St hk cs lvl strategy s1 rw rp rh rb s s' ds zr H.
  unfold Api14.dinit14_k5 in H.
  rewrite DeflInitLib.s5_window_blk, DeflInitLib.s5_prev_blk, DeflInitLib.s5_head_blk, DeflInitLib.s5_pending_buf_blk in H.
  destruct rw as [[bw gw]|]; [| cbn [option_map fst] in H; cbv zeta in H; apply sbind_ret_inv in H as (? & ? & _ & H);
                                 unfold sret in H; discriminate H].
  destruct rp as [[bp gp]|]; [| cbn [option_map fst] in H; cbv zeta in H; apply sbind_ret_inv in H as (? & ? & _ & H);
                                 unfold sret in H; discriminate H].
  destruct rh as [[bh gh]|]; [| cbn [option_map fst] in H; cbv zeta in H; apply sbind_ret_inv in H as (? & ? & _ & H);
                                 unfold sret in H; discriminate H].
  destruct rb as [[bb gb]|]; [| cbn [option_map fst] in H; cbv zeta in H; apply sbind_ret_inv in H as (? & ? & _ & H);
                                 unfold sret in H; discriminate H].
  cbn [option_map fst] in H.
  match type of H with context [Api14.deflateReset14 ?Y] => destruct (Api14.deflateReset14 Y) as [s0 rc] eqn:ER end.
  unfold sret in H. injection H as E1 E2 _. subst s0 zr.
  exists gw, gp, gh, gb, bw, bp, bh, bb, rc. repeat split.
Qed.

 
Lemma init_run_inv : forall (St : Type) (hk : zhooks St) (zc : ZCall) (level strategy : Z) (s s' : St)
    (ds : DeflateState.deflate_state) (zr : ZRet),
    Api14.deflateInit2_14_m hk zc level 8 31 8 strategy s = MRet ((Some ds, zr), s') ->
    0 <= di_level level <= 9 /\ 0 <= strategy <= 4
    /\ exists gw gp gh gb b0 bw bp bh bb rc,
         Api14.deflateReset14
           (s_fin (s_pb (s_lbs (s_hd (s_prv (s_win (s_setup (fun _ => 0) b0 (cs_init zc) (di_wrap 31) (di_wb9 31) 8)
              (Some (bw, gw))) (Some (bp, gp))) (Some (bh, gh))) 8) (Some (bb, gb))) (di_level level) strategy 8)
         = (ds, rc)
         /\ zr = zret_of_cs (ds_strm ds) rc.
Proof.
  intros St hk zc level strategy s s' ds zr H.
  destruct (body_inv St hk zc level strategy s s' ds zr H) as (LV & ST & b0 & rw & rp & rh & rb & s5 & H5).
  split; [exact LV|]. split; [exact ST|].
  destruct (k5_inv St hk (cs_init zc) (di_level level) strategy _ rw rp rh rb s5 s' ds zr H5)
    as (gw & gp & gh & gb & bw & bp & bh & bb & rc & -> & -> & -> & -> & ER & EZ).
  exists gw, gp, gh, gb, b0, bw, bp, bh, bb, rc. split; [exact ER | exact EZ].
Qed.

 
Lemma init_reset_eq : forall (gw gp gh gb : Z -> Z) (b0 bw bp bh bb : blk) (cs : cstrm) (wrp wb9 lv strat : Z),
    0 <= wrp <= 2 ->
    Api14.deflateReset14
      (s_fin (s_pb (s_lbs (s_hd (s_prv (s_win (s_setup (fun _ => 0) b0 cs wrp wb9 8) (Some (bw, gw))) (Some (bp, gp)))
         (Some (bh, gh))) 8) (Some (bb, gb))) lv strat 8)
    = (set_matches (set_gzhead (DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8) 0) 0, Z_OK).
Proof.
  intros gw gp gh gb b0 bw bp bh bb cs wrp wb9 lv strat Hw.
  match goal with |- Api14.deflateReset14 ?Y = _ => remember Y as X eqn:HX end.
  assert (CK : deflateStateCheck X = false) by (rewrite HX; unfold deflateStateCheck; reflexivity).
  pose proof (DeflInitLib.deflateReset_sIF (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8 Hw) as DR.
  unfold DeflInitLib.sIF, DeflInitLib.sI5, DeflInitLib.sI1 in DR. rewrite <- HX in DR.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.resetkeep14_eq X CK) as EQ.
  pose proof (reset_fst X CK) as R1.
  set (k := fst (deflateResetKeep X)) in *.
  assert (ELM : lm_init k = DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb cs wrp wb9 8 lv strat 8)
    by (rewrite R1 in DR; injection DR as DR; exact DR).
  unfold Api14.deflateReset14. rewrite EQ.
  rewrite <- ELM, <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.lm_init14_eq k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRows14U.rk14_mt X) (ds_strstart X mod 2 ^ 32)). reflexivity.
Qed.

Lemma gz_dinv_init : forall (St : Type) (hk : zhooks St) (zc : ZCall) (level strategy : Z) (s s' : St)
    (ds : DeflateState.deflate_state) (zr : ZRet),
    Api14.deflateInit2_14_m hk zc level 8 31 8 strategy s = MRet ((Some ds, zr), s') ->
    gz_dinv (zr_strm zr) ds.
Proof.
  intros St hk zc level strategy s s' ds zr H.
  destruct (init_run_inv St hk zc level strategy s s' ds zr H)
    as (LV & ST & gw & gp & gh & gb & b0 & bw & bp & bh & bb & rc & ER & EZ).
  assert (W2 : di_wrap 31 = 2) by reflexivity.
  assert (WB : di_wb9 31 = 15) by reflexivity.
  rewrite (init_reset_eq gw gp gh gb b0 bw bp bh bb (cs_init zc) (di_wrap 31) (di_wb9 31) (di_level level) strategy
             ltac:(rewrite W2; lia)) in ER.
  injection ER as Eds Erc. subst zr. rewrite <- Eds, <- Erc.
  set (SLM := DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (cs_init zc) (di_wrap 31) (di_wb9 31) 8 (di_level level)
                strategy 8).
  pose proof (DeflInitLib.sizes_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (cs_init zc) (di_wrap 31) (di_wb9 31) 8
                (di_level level) strategy 8) as (_ & _ & Llb & _ & _ & _ & _ & _ & Lwr & _ & Lgz & _).
  fold SLM in Llb, Lwr, Lgz.
  assert (DIL : DI SLM).
  { apply DeflInvInit.DI_LM; [rewrite WB; lia | lia | exact LV | exact ST | reflexivity | rewrite W2; lia]. }
  assert (ZC : cs_next_in (cs_init zc) = 0 /\ cs_out_rev (cs_init zc) = []) by (destruct zc; split; reflexivity).
  pose proof (DeflInitLib.zret_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (cs_init zc) (di_wrap 31) (di_wb9 31) 8
                (di_level level) strategy 8 Z_OK (proj1 ZC) (proj2 ZC)) as (_ & _ & _ & Zti & Zto & Zad & Zdt).
  fold SLM in Zti, Zto, Zad, Zdt.
  unfold DeflInitLib.rk_adler' in Zad. rewrite W2 in Zad, Lwr. cbn [Z.eqb] in Zad.
  destruct (slm_new gw gp gh gb b0 bw bp bh bb (cs_init zc) (di_wrap 31) (di_wb9 31) (di_level level) strategy DIL)
    as (LZ & HZ & BK & MT).
  exact (init_state_dinv SLM DIL Lgz Llb Lwr Zti Zto Zad Zdt LZ HZ BK MT).
Qed.

 
 

 
Lemma HDRP_of_DI : forall s, DI s -> DeflateHdrpDef.HDRP gz_header_zero s.
Proof.
  intros s DI0. pose proof (DI_status s DI0) as (N1 & N2 & N3 & N4).
  destruct DI0 as (C & I). pose proof (di_gz _ _ _ _ I) as GZ.
  replace (ds_status (zin s)) with (ds_status s) in GZ by (destruct s; reflexivity).
  replace (ds_wrap (zin s)) with (ds_wrap s) in GZ by (destruct s; reflexivity).
  unfold DeflateHdrpDef.HDRP.
  split; [intros [H|[H|[H|[H|H]]]]; [exact (GZ H) | contradiction | contradiction | contradiction | contradiction]|].
  split; [intros [H|[H|[H|H]]]; contradiction|].
  split; [intros H; contradiction|]. split; intros H; contradiction.
Qed.

 
Lemma gz_out_bytes : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao flush : Z),
  gz_dinv z ds -> ds_gzhead ds = 0 -> zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
  GzWrite_m.byte_list (zr_output (snd (deflate_gm gz_header_zero ds (mkZCall inp ao z) flush))).
Proof.
  intros z ds inp ao flush (DI0 & LB & AD & ZB & _) G0 ZC HF.
  destruct (DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null gz_header_zero ds (mkZCall inp ao z) flush G0 N1 N2 N3 N4).
  cbn [fst snd].
  pose proof (deflate_DI ds (mkZCall inp ao z) flush LB (DI_dwf ds DI0) DI0 ZC HF AD) as (OK & _).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & _ & ZP).
  unfold zpost_ok in ZP. destruct ZP as (_ & _ & _ & _ & FB & _).
  unfold zret_of_cs, zstrm_of_cs. cbn [zr_output].
  unfold GzWrite_m.byte_list, cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev. exact FB.
Qed.

 
Lemma defl_gm_keep : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao flush : Z) ds' zr,
  gz_dinv z ds -> ds_gzhead ds = 0 -> deflateStateCheck ds = false ->
  zcall_ok (mkZCall inp ao z) -> 0 <= flush < 16 ->
  deflate_gm gz_header_zero ds (mkZCall inp ao z) flush = (ds', zr) ->
  gz_dinv (zr_strm zr) ds' /\ ds_gzhead ds' = 0 /\ deflateStateCheck ds' = false
  /\ DeflateHdrpDef.HDRP gz_header_zero ds' /\ GzStateS.gz_def_blks ds' = GzStateS.gz_def_blks ds
  /\ GzWrite_m.zlen (zr_output zr) <= ao /\ 0 <= zr_consumed zr <= GzWrite_m.zlen inp
  /\ GzWrite_m.byte_list (zr_output zr).
Proof.
  intros z ds inp ao flush ds' zr DV G0 CK ZC HF EG.
  pose proof (gz_dinv_deflate z ds inp ao flush DV G0 ZC HF) as (DV' & LO & LC).
  pose proof (gz_out_bytes z ds inp ao flush DV G0 ZC HF) as BO.
  rewrite EG in DV', LO, LC, BO. cbn [fst snd] in DV', LO, LC, BO.
  pose proof (ZtKeepD.dgm_gzhead _ _ _ _ _ _ EG) as GH.
  pose proof (ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ EG CK) as (BK & CK').
  split; [exact DV'|]. split; [rewrite GH; exact G0|]. split; [exact CK'|].
  split; [apply HDRP_of_DI; exact (proj1 DV')|].
  split.
  { unfold DeflInvBk.bk in BK. injection BK as E1 E2 E3 E4 E5 _ _ _.
    unfold GzStateS.gz_def_blks. rewrite E1, E2, E3, E4, E5. reflexivity. }
  split; [exact LO|]. split; [exact LC | exact BO].
Qed.

 
Lemma lm_init14_fields_c : forall s,
  ds_status (Api14.lm_init14 s) = ds_status s /\ ds_wrap (Api14.lm_init14 s) = ds_wrap s
  /\ ds_gzhead (Api14.lm_init14 s) = ds_gzhead s /\ GzStateS.gz_def_blks (Api14.lm_init14 s) = GzStateS.gz_def_blks s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c].
  repeat split; reflexivity.
Qed.

Lemma resetkeep14_any : forall s, deflateStateCheck s = false ->
  snd (Api14.deflateResetKeep14 s) = Z_OK
  /\ (ds_status (fst (Api14.deflateResetKeep14 s)) = GZIP_STATE
      \/ ds_status (fst (Api14.deflateResetKeep14 s)) = INIT_STATE)
  /\ ds_gzhead (fst (Api14.deflateResetKeep14 s)) = 0
  /\ GzStateS.gz_def_blks (fst (Api14.deflateResetKeep14 s)) = GzStateS.gz_def_blks s.
Proof.
  intros s CK. unfold Api14.deflateResetKeep14. rewrite CK. unfold Api14.rk_prefix. cbv zeta.
  split; [reflexivity|].
  split; [| split; [cbn; reflexivity | cbn; destruct (ds_wrap s <? 0); reflexivity]].
  cbn. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [left; reflexivity | right; reflexivity].
Qed.

Lemma reset14m_fields : forall ds zc, deflateStateCheck ds = false ->
  (ds_status (fst (Api14.deflateReset14_m ds zc)) = GZIP_STATE
   \/ ds_status (fst (Api14.deflateReset14_m ds zc)) = INIT_STATE)
  /\ ds_gzhead (fst (Api14.deflateReset14_m ds zc)) = 0
  /\ GzStateS.gz_def_blks (fst (Api14.deflateReset14_m ds zc)) = GzStateS.gz_def_blks ds.
Proof.
  intros ds zc CK. unfold Api14.deflateReset14_m.
  assert (CKs : deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false) by exact CK.
  pose proof (resetkeep14_any _ CKs) as (R1 & S1 & G1 & B1).
  unfold Api14.deflateReset14.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 r1].
  cbn [fst snd] in R1, S1, G1, B1. subst r1.
  rewrite Z.eqb_refl. cbv beta iota. cbn [fst].
  pose proof (lm_init14_fields_c s1) as (S2 & W2 & G2 & B2).
  rewrite S2, G2, B2. split; [exact S1|]. split; [exact G1|]. rewrite B1. reflexivity.
Qed.

Lemma reset14m_keep : forall (z : zstrm) (ds : deflate_state),
  gz_dinv z ds -> ds_gzhead ds = 0 -> deflateStateCheck ds = false ->
  gz_dinv (zr_strm (snd (Api14.deflateReset14_m ds (mkZCall [] 0 z)))) (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)))
  /\ ds_gzhead (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))) = 0
  /\ deflateStateCheck (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))) = false
  /\ DeflateHdrpDef.HDRP gz_header_zero (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)))
  /\ GzStateS.gz_def_blks (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z))) = GzStateS.gz_def_blks ds.
Proof.
  intros z ds DV G0 CK.
  pose proof (gz_dinv_reset z ds DV G0 CK) as DV'.
  pose proof (reset14m_fields ds (mkZCall [] 0 z) CK) as (ST & GH & BL).
  split; [exact DV'|]. split; [exact GH|].
  split; [unfold deflateStateCheck; cbv zeta; destruct ST as [ST|ST]; rewrite ST; reflexivity|].
  split; [apply HDRP_of_DI; exact (proj1 DV') | exact BL].
Qed.

 



 
Lemma strm_params_switch : forall s lv st, ds_strm (DeflateParams.deflateParams_switch s lv st) = ds_strm s.
Proof.
  intros s lv st. unfold DeflateParams.deflateParams_switch.
  destruct (negb (ds_level s =? lv)); [|reflexivity].
  destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.

 
Lemma pcore_strm : forall gzh s0 lv st,
  ds_strm (fst (deflateParams_pcore gzh s0 lv st)) = ds_strm s0
  \/ ds_strm (fst (deflateParams_pcore gzh s0 lv st)) = ds_strm (fst (deflate_core_g gzh s0 Z_BLOCK)).
Proof.
  intros gzh s0 lv st. unfold deflateParams_pcore.
  destruct (deflateStateCheck s0); [left; reflexivity|]. cbv zeta.
  destruct (_ || _ || _ || _); [left; reflexivity|].
  destruct (_ && _).
  - destruct (deflate_core_g gzh s0 Z_BLOCK) as [s1 err] eqn:E. cbv beta iota.
    destruct (err =? Z_STREAM_ERROR); [right; reflexivity|].
    destruct (_ || _); [right; reflexivity|]. right. cbn [fst]. apply strm_params_switch.
  - left. cbn [fst]. apply strm_params_switch.
Qed.

 
Lemma gz_params_out_bytes : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao lv st : Z),
  gz_dinv z ds -> ds_gzhead ds = 0 -> zcall_ok (mkZCall inp ao z) ->
  GzWrite_m.byte_list (zr_output (snd (deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st))).
Proof.
  intros z ds inp ao lv st (DI0 & LB & AD & ZB & _) G0 ZC.
  destruct (DI_status ds DI0) as (N1 & N2 & N3 & N4).
  pose proof (deflate_DI ds (mkZCall inp ao z) Z_BLOCK LB (DI_dwf ds DI0) DI0 ZC ltac:(unfold Z_BLOCK; lia) AD) as (OK & _).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & _ & ZP).
  unfold zpost_ok in ZP. destruct ZP as (_ & _ & _ & _ & FB & _).
  unfold deflateParams_pm. cbv zeta.
  pose proof (pcore_strm gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st) as PO.
  destruct (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st) as [s1 rc].
  cbn [fst snd] in PO |- *.
  unfold zret_of_cs, zstrm_of_cs. cbn [zr_output].
  unfold GzWrite_m.byte_list, cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev.
  destruct PO as [E|E]; rewrite E.
  - cbn. constructor.
  - rewrite (ZdDeflGzU.deflate_core_g_null gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) Z_BLOCK
               G0 N1 N2 N3 N4).
    exact FB.
Qed.

 
Lemma wok_gzhead : forall (g : GzStateS.gzst) (z : zstrm) (ds : deflate_state),
  GzWrite_m.gz_wok g -> GzStateS.gz_strm g = GzStateS.GzDef z ds -> ds_gzhead ds = 0.
Proof.
  intros g z ds W ES.
  destruct W as (_ & _ & _ & DR & _ & _ & _ & _ & Z0 & ZN).
  assert (NZ : GzStateS.gz_size g <> 0) by (intros E; destruct (Z0 E) as (_ & _ & E2 & _); rewrite ES in E2; discriminate E2).
  destruct (ZN NZ) as (_ & _ & _ & D1 & D0).
  assert (DZ : GzStateS.gz_direct g = 0)
    by (destruct DR as [DR|DR]; [exact DR | destruct (D1 DR) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (_ & _ & z0 & ds0 & _ & _ & _ & _ & ES0 & GH & _).
  rewrite ES in ES0. injection ES0 as E1 E2. subst z0 ds0. exact GH.
Qed.

 
Lemma HDGM_h : forall (g : GzStateS.gzst) (ext : list Z) (z : zstrm) (ds : deflate_state) (flush : Z),
  GzWrite_m.gz_wok g -> GzStateS.gz_strm g = GzStateS.GzDef z ds -> gz_dinv z ds ->
  GzWrite_m.byte_list ext -> GzWrite_m.zlen ext < 2 ^ 31 -> 0 <= flush < 16 ->
  Forall (fun c => 0 <= c < 256)
    (zr_output (snd (deflate_gm gz_header_zero ds (mkZCall (GzWrite_m.in_src g ext) (GzStateS.gz_avail_out g) z) flush))).
Proof.
  intros g ext z ds flush W ES DV BX LX HF.
  apply gz_out_bytes; [exact DV | exact (wok_gzhead g z ds W ES) | exact (gz_dinv_call g ext z ds W ES DV BX LX) | exact HF].
Qed.

 
Lemma HDPM_h : forall (g : GzStateS.gzst) (ext : list Z) (z : zstrm) (ds : deflate_state) (lv st : Z),
  GzWrite_m.gz_wok g -> GzStateS.gz_strm g = GzStateS.GzDef z ds -> gz_dinv z ds ->
  GzWrite_m.byte_list ext -> GzWrite_m.zlen ext < 2 ^ 31 ->
  Forall (fun c => 0 <= c < 256)
    (zr_output (snd (deflateParams_pm gz_header_zero ds (mkZCall (GzWrite_m.in_src g ext) (GzStateS.gz_avail_out g) z)
                       lv st))).
Proof.
  intros g ext z ds lv st W ES DV BX LX.
  apply gz_params_out_bytes; [exact DV | exact (wok_gzhead g z ds W ES) | exact (gz_dinv_call g ext z ds W ES DV BX LX)].
Qed.

 



Lemma lb_params_switch : forall s lv st, ds_lit_bufsize (DeflateParams.deflateParams_switch s lv st) = ds_lit_bufsize s.
Proof.
  intros s lv st. unfold DeflateParams.deflateParams_switch.
  destruct (negb (ds_level s =? lv)); [|reflexivity].
  destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.

Lemma dshape0_DI : forall s, DI s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeqParamsU.dshape0 s.
Proof.
  intros s DI0. pose proof DI0 as [C I].
  pose proof (cf_hl _ C) as HL. pose proof (cf_pl _ C) as PL.
  pose proof (cf_hsize _ C) as HS. pose proof (cf_wsize _ C) as WS.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_wbits _ C) as WB.
  destruct (DI_bits s DI0) as (_ & La & _ & _ & _ & _ & Ss & Sl).
  assert (WSP : 0 < ds_w_size s) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  assert (HSP : 0 < ds_hash_size s) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (W15 : ds_w_size s <= 32768) by (rewrite WS; change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeqParamsU.dshape0.
  split; [exact HL|]. split; [exact PL|]. split; [exact WSP|]. split; [lia|]. lia.
Qed.

 
Lemma swcc_of : forall s l st, DI s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.r_symlo s ->
  ((negb (st =? ds_strategy s) || negb (DeflateParams.cfg_func l =? DeflateParams.cfg_func (ds_level s))) = true ->
     ds_strstart s = ds_block_start s /\ ds_lookahead s = 0) ->
  ZdRdiPswU.swcc s l st.
Proof.
  intros s l st DI0 SY H CH. destruct (H CH) as (E1 & E2). split; [exact E1|]. split; [exact E2|].
  intros _. destruct (DI_bits s DI0) as (_ & _ & Sn & _).
  destruct (Z.eq_dec (ds_level s) 0) as [L0|L0]; [exact (Sn L0)|].
  destruct (Z.eq_dec (ds_sym_next s) 0) as [S0|S0]; [exact S0|]. exfalso. pose proof (SY L0 S0). lia.
Qed.

 
Lemma switch_keep : forall (zz : zstrm) (s : DeflateState.deflate_state) (l st : Z),
  gz_dinv zz s -> 0 <= l <= 9 -> 0 <= st <= Z_FIXED -> ZdRdiPswU.swcc s l st ->
  gz_dinv zz (DeflateParams.deflateParams_switch s l st).
Proof.
  intros zz s l st DV LR SR CC. pose proof DV as (DI0 & LB & AD & ZB & LZ & HZ & (LF & SY)).
  pose proof (ZdRdiPswU.sw_keep s l st)
    as (KL & KS & KG & KW & KST & KSS & KBS & KLA & KHW & KWS & KML & KPL & KMA & KP & KBV & KBB & KSN).
  destruct (DI_bits s DI0) as (_ & _ & Sn & _ & _ & L0 & _).
  pose proof (cf_level _ (proj1 DI0)) as LvR.
  split.
  { apply ZdHzPswU.DI_switch14; [exact DI0 | exact (ZdHzPswU.hz1v_of_hz14 s s HZ) | exact LZ | exact LR | exact SR | exact CC]. }
  split; [rewrite lb_params_switch; exact LB|].
  split; [rewrite KW; exact AD|].
  split; [exact ZB|].
  split.
  { unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite KML, KPL, KLA, KMA, KBS, KSS, KL, KS.
    pose proof LZ as (LZ1 & LZ2 & LZ3 & LZ4 & LZ5). unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in LZ3.
    split; [exact LZ1|]. split; [exact LZ2|]. split; [| split; [exact LZ4| exact LZ5]].
    intros [LA|NS]; [exact (LZ3 (or_introl LA))|].
    destruct (ZdRdiPswU.sw_cases s l st LvR LZ LR CC) as [(_ & _ & _ & ML & PL & _)|(EST & _ & _ & E2)].
    - split; [exact ML|]. unfold MIN_MATCH in *. lia.
    - apply LZ3. right. intros (L4 & LS). apply NS. split; [exact (proj2 E2 L4)| rewrite EST; exact LS]. }
  split.
  { exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeqParamsU.switch_rel14 s s l st (ZcHwlU.DREL_refl_DI s DI0) HZ
                    (dshape0_DI s DI0) (fun E _ => L0 E))). }
  split.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiLf2U.lf2_params_switch s l st LF).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiSymLoU.symlo_params_switch s l st Sn SY).
Qed.

 
Definition gz_dinv_st (s : DeflateState.deflate_state) : Prop := gz_dinv (zstrm_of_cs (ds_strm s)) s.

 
Lemma entry_dinv_st : forall (z : zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao : Z),
  gz_dinv z ds -> gz_dinv_st (set_strm ds (cstrm_of_call (mkZCall inp ao z))).
Proof.
  intros z ds inp ao (DI0 & LB & AD & ZB & LZ & HZ & BK). unfold gz_dinv_st.
  split; [exact (ZdRdiStrmU.DI_set_strm ds _ DI0)|].
  split; [exact LB|]. split; [exact AD|]. split; [exact ZB|]. split; [exact LZ|]. split; [exact HZ | exact BK].
Qed.

 
Lemma pcore_dinv_st : forall (s0 : DeflateState.deflate_state) (lv st : Z),
  gz_dinv_st s0 -> gz_dinv_st (fst (deflate_core_g gz_header_zero s0 Z_BLOCK)) ->
  gz_dinv_st (fst (deflateParams_pcore gz_header_zero s0 lv st)).
Proof.
  intros s0 lv st D0 D1. unfold deflateParams_pcore.
  destruct (deflateStateCheck s0); [exact D0|]. cbv zeta.
  generalize (if lv =? Z_DEFAULT_COMPRESSION then 6 else lv). intros l.
  destruct ((l <? 0) || (9 <? l) || (st <? 0) || (Z_FIXED <? st)) eqn:RG; [exact D0|].
  rewrite !Bool.orb_false_iff in RG. destruct RG as (((R1 & R2) & R3) & R4).
  apply Z.ltb_ge in R1. apply Z.ltb_ge in R2. apply Z.ltb_ge in R3. apply Z.ltb_ge in R4.
  assert (LR : 0 <= l <= 9) by lia. assert (SR : 0 <= st <= Z_FIXED) by lia.
  match goal with |- context [if ?c then _ else (s0, None)] => destruct c eqn:FL end.
  - destruct (deflate_core_g gz_header_zero s0 Z_BLOCK) as [s1 err] eqn:ED.
    try rewrite ED in D1. cbn [fst] in D1. cbv beta iota.
    destruct (err =? Z_STREAM_ERROR); [exact D1|].
    match goal with |- context [if ?c then (s1, Some Z_BUF_ERROR) else _] => destruct c eqn:BE end; [exact D1|].
    cbn [fst]. apply Bool.orb_false_iff in BE. destruct BE as [_ BE]. apply Bool.negb_false_iff, Z.eqb_eq in BE.
    unfold gz_dinv_st. rewrite strm_params_switch. apply switch_keep; [exact D1 | exact LR | exact SR |].
    pose proof D1 as (DI1 & _ & _ & _ & _ & _ & (_ & SY1)).
    apply swcc_of; [exact DI1 | exact SY1 |]. intros _.
    destruct (DI_bits s1 DI1) as (Bs & La & _). lia.
  - cbn [fst]. unfold gz_dinv_st. rewrite strm_params_switch. apply switch_keep; [exact D0 | exact LR | exact SR |].
    pose proof D0 as (DI0 & _ & _ & _ & _ & _ & (LF0 & SY0)).
    apply swcc_of; [exact DI0 | exact SY0 |]. intros CH.
    rewrite (Z.eqb_sym (DeflateParams.cfg_func l)) in CH. rewrite CH in FL. cbn [andb] in FL.
    apply Bool.negb_false_iff, Z.eqb_eq in FL. exact (LF0 FL).
Qed.

 
Lemma gm_split : forall gzh ds zc f, DeflateGz.deflate_gm gzh ds zc f
  = (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f),
     zret_of_cs (ds_strm (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)))
                (snd (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f))).
Proof. intros gzh ds zc f. unfold DeflateGz.deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

 
Lemma gz_dinv_params : forall (z : zstrm) (ds : DeflateState.deflate_state) (inp : list Z) (ao lv st : Z),
  gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) ->
  gz_dinv (zr_strm (snd (deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st)))
          (fst (deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st)).
Proof.
  intros z ds inp ao lv st DV G0 ZC.
  pose proof (gz_dinv_deflate z ds inp ao Z_BLOCK DV G0 ZC ltac:(unfold Z_BLOCK; lia)) as (DV1 & _ & _).
  rewrite gm_split in DV1. cbn [fst snd] in DV1.
  assert (EP : deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st
     = (fst (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st),
        zret_of_cs (ds_strm (fst (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st)))
                   (snd (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st))))
    by (unfold deflateParams_pm; cbv zeta; destruct (deflateParams_pcore _ _ lv st); reflexivity).
  rewrite EP. cbn [fst snd].
  apply (pcore_dinv_st (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st); [apply entry_dinv_st; exact DV | exact DV1].
Qed.

 



 
Lemma switch_fields : forall s lv st,
  ds_gzhead (DeflateParams.deflateParams_switch s lv st) = ds_gzhead s
  /\ deflateStateCheck (DeflateParams.deflateParams_switch s lv st) = deflateStateCheck s
  /\ GzStateS.gz_def_blks (DeflateParams.deflateParams_switch s lv st) = GzStateS.gz_def_blks s.
Proof.
  intros s lv st. unfold DeflateParams.deflateParams_switch.
  destruct (negb (ds_level s =? lv)); [| split; [reflexivity | split; reflexivity]].
  destruct (configuration_table lv) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|];
    (split; [reflexivity | split; reflexivity]).
Qed.

 
Lemma pcore_keep : forall gzh s0 lv st, deflateStateCheck s0 = false ->
  ds_gzhead (fst (deflate_core_g gzh s0 Z_BLOCK)) = ds_gzhead s0 ->
  ds_gzhead (fst (deflateParams_pcore gzh s0 lv st)) = ds_gzhead s0
  /\ deflateStateCheck (fst (deflateParams_pcore gzh s0 lv st)) = false
  /\ GzStateS.gz_def_blks (fst (deflateParams_pcore gzh s0 lv st)) = GzStateS.gz_def_blks s0.
Proof.
  intros gzh s0 lv st CK HG.
  pose proof (ZDefKeepG.deflate_core_g_gk gzh s0 Z_BLOCK CK) as (B1 & D1).
  assert (BL1 : GzStateS.gz_def_blks (fst (deflate_core_g gzh s0 Z_BLOCK)) = GzStateS.gz_def_blks s0).
  { unfold DeflInvBk.bk in B1. injection B1 as E1 E2 E3 E4 E5 _ _ _.
    unfold GzStateS.gz_def_blks. rewrite E1, E2, E3, E4, E5. reflexivity. }
  unfold deflateParams_pcore. rewrite CK. cbv iota zeta.
  generalize (if lv =? Z_DEFAULT_COMPRESSION then 6 else lv). intros l.
  destruct ((l <? 0) || (9 <? l) || (st <? 0) || (Z_FIXED <? st)).
  { cbn [fst]. split; [reflexivity|]. split; [exact CK | reflexivity]. }
  match goal with |- context [if ?c then _ else (s0, None)] => destruct c end.
  - destruct (deflate_core_g gzh s0 Z_BLOCK) as [s1 err] eqn:ED.
    try rewrite ED in HG. try rewrite ED in D1. try rewrite ED in BL1. cbn [fst] in HG, D1, BL1. cbv beta iota.
    destruct (err =? Z_STREAM_ERROR).
    { cbn [fst]. split; [exact HG|]. split; [exact D1 | exact BL1]. }
    match goal with |- context [if ?c then (s1, Some Z_BUF_ERROR) else _] => destruct c end.
    { cbn [fst]. split; [exact HG|]. split; [exact D1 | exact BL1]. }
    cbn [fst]. destruct (switch_fields s1 l st) as (G2 & S2 & K2).
    split; [rewrite G2; exact HG|]. split; [rewrite S2; exact D1 | rewrite K2; exact BL1].
  - cbn [fst]. destruct (switch_fields s0 l st) as (G2 & S2 & K2).
    split; [exact G2|]. split; [rewrite S2; exact CK | exact K2].
Qed.



Lemma deflateParams_pm_keep : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao lv st : Z) ds' zr,
  gz_dinv z ds -> ds_gzhead ds = 0 -> deflateStateCheck ds = false ->
  zcall_ok (mkZCall inp ao z) ->
  deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st = (ds', zr) ->
  gz_dinv (zr_strm zr) ds' /\ ds_gzhead ds' = 0 /\ deflateStateCheck ds' = false
  /\ DeflateHdrpDef.HDRP gz_header_zero ds' /\ GzStateS.gz_def_blks ds' = GzStateS.gz_def_blks ds
  /\ GzWrite_m.zlen (zr_output zr) <= ao /\ 0 <= zr_consumed zr <= GzWrite_m.zlen inp
  /\ GzWrite_m.byte_list (zr_output zr).
Proof.
  intros z ds inp ao lv st ds' zr DV G0 CK ZC EP.
  pose proof (gz_dinv_params z ds inp ao lv st DV G0 ZC) as DV'.
  pose proof (gz_params_out_bytes z ds inp ao lv st DV G0 ZC) as BO.
  pose proof (gz_dinv_deflate z ds inp ao Z_BLOCK DV G0 ZC ltac:(unfold Z_BLOCK; lia)) as (_ & LO & LC).
  rewrite gm_split in LO, LC. cbn [fst snd] in LO, LC.
  pose proof (ZtKeepD.dgm_gzhead _ _ _ _ _ _ (gm_split gz_header_zero ds (mkZCall inp ao z) Z_BLOCK)) as HG.
  pose proof (pcore_keep gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st CK HG) as (GH & CK' & BL).
  pose proof (pcore_strm gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st) as PS.
  assert (EQ : deflateParams_pm gz_header_zero ds (mkZCall inp ao z) lv st
     = (fst (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st),
        zret_of_cs (ds_strm (fst (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st)))
                   (snd (deflateParams_pcore gz_header_zero (set_strm ds (cstrm_of_call (mkZCall inp ao z))) lv st))))
    by (unfold deflateParams_pm; cbv zeta; destruct (deflateParams_pcore _ _ lv st); reflexivity).
  rewrite EQ in DV', BO, EP. cbn [fst snd] in DV', BO.
  injection EP as E1 E2. subst ds' zr.
  split; [exact DV'|]. split; [rewrite GH; exact G0|]. split; [exact CK'|].
  split; [apply HDRP_of_DI; exact (proj1 DV')|]. split; [exact BL|].
  unfold zret_of_cs in LO, LC, BO |- *. cbn [zr_output zr_consumed] in LO, LC, BO |- *.
  split; [| split; [| exact BO]].
  - destruct PS as [E|E]; rewrite E; [| exact LO].
    destruct ZC as (_ & (AO & _) & _). cbn in AO |- *. try unfold GzWrite_m.zlen. cbn. lia.
  - destruct PS as [E|E]; rewrite E; [| exact LC].
    cbn. try unfold GzWrite_m.zlen. lia.
Qed.
