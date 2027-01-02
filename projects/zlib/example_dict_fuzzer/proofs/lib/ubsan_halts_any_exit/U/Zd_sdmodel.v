(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_defl_iface Zgp_defl_iface Zd_sdkit Zd_sdfill Zd_sdloop.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChkAdl AdlerModel DeflateState DeflateLz Deflate DeflateSafe FillWinModel LmatchModel RefDeflateRel RefDeflSafeG RefDeflSafeW RefDeflSafeLW RefDeflSafeLW0 RefDeflSafeI5 RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZSetDictFrameD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma sdi_run_wf : forall k ws hs s str, fw_wf ws hs s -> 0 <= str -> fw_wf ws hs (sdi_run k s str).
Proof.
  induction k as [|k IH]; intros ws hs s str FW Hstr; cbn [sdi_run]; [exact FW|].
  apply IH; [apply sdi_next_wf; [exact FW| exact Hstr]| lia].
Qed.

Lemma sd_trip_run : forall s, 3 <= ds_lookahead s ->
  sd_trip s = set_lookahead (set_strstart (sdi_run (Z.to_nat (ds_lookahead s - 2)) s (ds_strstart s)) (ds_strstart s + (ds_lookahead s - 2))) 2.
Proof.
  intros s H. unfold sd_trip, MIN_MATCH. change (3 - 1) with 2. cbv zeta.
  destruct (setdict_inner_run (Z.to_nat (ds_lookahead s - 2)) s (ds_strstart s) (ds_lookahead s - 2) eq_refl ltac:(lia)) as [E1 E2].
  rewrite E1, E2. reflexivity.
Qed.

Lemma sd_trip_set_oa : forall s o a, sd_trip (set_oa s o a) = set_oa (sd_trip s) o a.
Proof.
  intros s o a. unfold sd_trip. cbv zeta. rewrite (oa_lookahead o a s), (oa_strstart o a s), setdict_inner_set_oa.
  destruct (setdict_inner _ s _ _) as [s1 str]. cbn [fst snd]. rewrite oa_set_strstart, oa_set_lookahead. reflexivity.
Qed.

Section SDM.
  Variables (L : dlay) (sa : deflate_state) (z : zstrm) (DD no lo ao : Z) (dict : list Z).
  Notation ws := (dl_ws L).
  Notation hs := (dl_hs L).
  Notation len := (zlength dict).
  Notation adler' := (adler32_z_spec (zs_adler z) DD (to_bytes dict)).
  Notation d0 := (sd_d0 sa dict no lo ao z adler').

  Definition sd_cs0 : cstrm := cstrm_of_call (zc_none z).
  Definition sd_s4M : deflate_state := sd_s4 (sd_s2 (set_strm sa sd_cs0) dict) dict.
  Definition sd_Tm : deflate_state := setdict_outer (Z.to_nat (len + 2)) (fill_window sd_s4M).

  Definition sd_saved : cstrm := ds_strm (sd_s2 (set_strm sa sd_cs0) dict).

  Definition sd_TwM : deflate_state := if 3 <=? len then fill_window (sd_trip (fill_window d0)) else fill_window d0.

  Hypothesis DWF : dwf sa.
  Hypothesis Ews : ds_w_size sa = ws.
  Hypothesis Ehs : ds_hash_size sa = hs.
  Hypothesis WR1 : ds_wrap sa = 1.
  Hypothesis ST42 : ds_status sa = INIT_STATE.
  Hypothesis LA0 : ds_lookahead sa = 0.
  Hypothesis HIH : 0 <= ds_ins_h sa < 65536.
  Hypothesis HHW : ds_high_water sa <= ds_window_size sa.
  Hypothesis ZOK : zstrm_okP z.
  Hypothesis DRG : Forall (fun c => 0 <= c < 256) dict.
  Hypothesis DLEN : len < 256.
  Hypothesis D0 : 0 < DD.

  Lemma sd_d0_oa : d0 = set_oa sd_s4M (outj no lo) ao.
  Proof using D0 DRG ZOK WR1.
    clear DWF Ews Ehs ST42 LA0 HIH HHW DLEN.
    destruct ZOK as (Rti & Rto & Rad & Rdt).
    unfold sd_d0, sd_cs, sd_s4M, sd_s4, sd_s2, sd_cs0, set_oa, cstrm_of_call, zc_none.
    cbn [zc_input zc_avail_out zc_strm]. change (zlength []) with 0.
    dsred. rewrite WR1. cbn [Z.eqb Pos.eqb]. dsred.
    rewrite (sd_adler_upd (zs_adler z) DD dict ltac:(lia) D0 DRG). reflexivity.
  Qed.

  Lemma sd_trip_factsW : forall X1, fw_wf ws hs X1 -> 3 <= ds_lookahead X1 -> cs_avail_in (ds_strm X1) = 0 -> ds_wrap X1 = 0 ->
    let X2 := sd_trip X1 in let X3 := fill_window X2 in
    fw_wf ws hs X2 /\ ds_lookahead X2 = 2 /\ ds_strm X2 = ds_strm X1 /\ ds_wrap X2 = 0
    /\ fw_wf ws hs X3 /\ ds_lookahead X3 = 2 /\ cs_avail_in (ds_strm X3) = 0.
  Proof using.
    intros X1 FW1 H3 EAI1 EW1. cbv zeta.
    clear DWF Ews Ehs WR1 ST42 LA0 HIH HHW ZOK DRG DLEN D0.
    pose proof (wf_ins _ _ _ FW1) as Wins. pose proof (wf_sl _ _ _ FW1) as Wsl. pose proof (wf_look _ _ _ FW1) as Wlook. pose proof (wf_wsr _ _ _ FW1) as Wwsr.
    rewrite (sd_trip_run X1) by lia.
    pose proof (sdi_run_wf (Z.to_nat (ds_lookahead X1 - 2)) ws hs X1 (ds_strstart X1) FW1 ltac:(lia)) as FWr.
    destruct (sdi_run_shape (Z.to_nat (ds_lookahead X1 - 2)) X1 (ds_strstart X1)) as (pv & hd & ih & ES & Lp & Lh).
    rewrite ES in FWr |- *.
    assert (FW2 : fw_wf ws hs (set_lookahead (set_strstart (set_head (set_prev (set_ins_h X1 ih) pv) hd) (ds_strstart X1 + (ds_lookahead X1 - 2))) 2)).
    { destruct FWr; constructor; dsred; first [assumption| lia]. }
    pose proof (fill_window_facts ws hs _ FW2 ltac:(dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as FF2.
    cbv zeta in FF2. destruct FF2 as (FW3 & _ & _ & LK3 & AI3 & _). revert LK3 AI3. dsred. rewrite EAI1. intros LK3 AI3.
    pose proof (wf_ai _ _ _ FW3) as RAI3.
    split; [exact FW2|]. split; [reflexivity|]. split; [reflexivity|]. split; [dsred; exact EW1|]. split; [exact FW3|]. split; lia.
  Qed.

  Lemma sd_walk_facts :
    let X1 := fill_window d0 in
    fw_wf ws hs d0 /\ fw_wf ws hs X1 /\ ds_lookahead X1 = len /\ cs_avail_in (ds_strm X1) = 0 /\ ds_wrap X1 = 0
    /\ cs_input (ds_strm X1) = arr_of_list dict /\ 0 <= ds_ins_h X1 < 65536.
  Proof using D0 DLEN DRG ZOK HHW HIH LA0 Ehs Ews DWF.
    clear WR1 ST42.
    cbv zeta. pose proof (zlength_nonneg dict) as DL0.
    pose proof (sd_d0_fw_wf L sa z DD no lo ao dict DWF Ews Ehs ZOK DRG DLEN D0) as FW0.
    destruct (sd_d0_misc sa z DD no lo ao dict DRG) as (W0 & AI0 & LK0 & TIE0).
    assert (X00 : FWX0 d0) by (constructor; unfold sd_d0, sd_cs; dsred; [exact HIH| exact HHW]).
    pose proof (fill_window_facts ws hs _ FW0 ltac:(rewrite LK0, LA0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as FF1.
    cbv zeta in FF1. destruct FF1 as (FW1 & FC1 & FK1 & LK1 & AI1 & AZ1).
    rewrite ?LK0, ?LA0 in LK1. rewrite ?LK0, ?LA0, ?AI0 in AI1. rewrite ?LK0, ?LA0 in AZ1.
    pose proof (wf_ai _ _ _ FW1) as RAI1.
    assert (ELK1 : ds_lookahead (fill_window d0) = len) by (unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in AZ1; lia).
    assert (EAI1 : cs_avail_in (ds_strm (fill_window d0)) = 0) by lia.
    pose proof (fill_window_FWX0 ws hs _ FW0 X00 ltac:(rewrite LK0, LA0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as X01.
    destruct FC1 as (FCi & FCw & _ & _). rewrite W0 in FCw. rewrite (proj1 TIE0) in FCi.
    split; [exact FW0|]. split; [exact FW1|]. split; [exact ELK1|]. split; [exact EAI1|]. split; [exact FCw|]. split; [exact FCi|].
    exact (fx0_insh _ X01).
  Qed.

  Lemma sd_bs_facts : ds_strstart d0 - ds_block_start d0 = ds_strstart sa - ds_block_start sa
    /\ ds_strstart (fill_window d0) - ds_block_start (fill_window d0) = ds_strstart sa - ds_block_start sa.
  Proof using.
    clear DWF Ews Ehs WR1 ST42 LA0 HIH HHW ZOK DRG DLEN D0.
    destruct (fwG_fields d0 (fill_window d0) (fwG_fill_window d0)) as (_ & E & _).
    assert (E0 : ds_strstart d0 - ds_block_start d0 = ds_strstart sa - ds_block_start sa) by (unfold sd_d0, sd_cs; dsred; reflexivity).
    lia.
  Qed.

  Lemma sd_trip_bs : forall X1, 3 <= ds_lookahead X1 -> ds_block_start (sd_trip X1) = ds_block_start X1.
  Proof using.
    clear DWF Ews Ehs WR1 ST42 LA0 HIH HHW ZOK DRG DLEN D0. intros X1 H3.
    rewrite (sd_trip_run X1) by lia.
    destruct (sdi_run_shape (Z.to_nat (ds_lookahead X1 - 2)) X1 (ds_strstart X1)) as (pv & hd & ih & ES & _ & _). rewrite ES. reflexivity.
  Qed.

  Lemma sd_model_run : deflateSetDictionary_m sa (zc_none z) dict = sd_fin 1 sd_saved sd_Tm.
  Proof using DLEN LA0 ST42 WR1 DWF.
    clear Ews Ehs HIH HHW ZOK DRG D0.
    pose proof (zlength_nonneg dict) as DL0. pose proof (dwf_sizes _ DWF) as (Sw & _).
    rewrite sdm_unfold. cbv zeta. fold sd_cs0.
    assert (CHK : deflateStateCheck (set_strm sa sd_cs0) = false).
    { unfold deflateStateCheck. change (ds_status (set_strm sa sd_cs0)) with (ds_status sa). rewrite ST42. reflexivity. }
    rewrite CHK.
    assert (BAD : sd_bad (set_strm sa sd_cs0) = false).
    { unfold sd_bad. change (ds_wrap (set_strm sa sd_cs0)) with (ds_wrap sa). change (ds_status (set_strm sa sd_cs0)) with (ds_status sa).
      change (ds_lookahead (set_strm sa sd_cs0)) with (ds_lookahead sa). rewrite WR1, ST42, LA0. reflexivity. }
    rewrite BAD. change (ds_wrap (set_strm sa sd_cs0)) with (ds_wrap sa). rewrite WR1.
    unfold sd_split.
    replace (ds_w_size (sd_s2 (set_strm sa sd_cs0) dict)) with (ds_w_size sa) by (unfold sd_s2; destruct (_ =? 1); reflexivity).
    replace (ds_w_size sa <=? len) with false by (symmetry; apply Z.leb_gt; lia).
    unfold sd_tail, sd_Tm, sd_s4M, sd_saved. reflexivity.
  Qed.

  Lemma sd_model_bad : deflateStateCheck sa = false -> ds_status sa <> INIT_STATE \/ ds_lookahead sa <> 0 ->
    deflateSetDictionary_m sa (zc_none z) dict = (set_strm sa sd_cs0, zret_of_cs sd_cs0 Z_STREAM_ERROR).
  Proof using WR1.
    clear DWF Ews Ehs ST42 LA0 HIH HHW ZOK DRG DLEN D0.
    intros CHK BAD. rewrite sdm_unfold. cbv zeta. fold sd_cs0.
    assert (CHK' : deflateStateCheck (set_strm sa sd_cs0) = false).
    { unfold deflateStateCheck in CHK |- *. change (ds_status (set_strm sa sd_cs0)) with (ds_status sa). exact CHK. }
    rewrite CHK'.
    assert (BAD' : sd_bad (set_strm sa sd_cs0) = true).
    { unfold sd_bad. change (ds_wrap (set_strm sa sd_cs0)) with (ds_wrap sa). change (ds_status (set_strm sa sd_cs0)) with (ds_status sa).
      change (ds_lookahead (set_strm sa sd_cs0)) with (ds_lookahead sa). rewrite WR1. cbn [Z.eqb Pos.eqb orb andb].
      destruct BAD as [B|B].
      - rewrite (proj2 (Z.eqb_neq _ _) B). cbn. reflexivity.
      - destruct (ds_status sa =? INIT_STATE); cbn; [| reflexivity]. rewrite (proj2 (Z.eqb_neq _ _) B). reflexivity. }
    rewrite BAD'. reflexivity.
  Qed.

  Lemma sd_model_oa : sd_TwM = set_oa sd_Tm (outj no lo) ao.
  Proof using D0 DLEN DRG ZOK HHW HIH LA0 WR1 Ehs Ews DWF L.
    clear ST42.
    pose proof (zlength_nonneg dict) as DL0.
    destruct sd_walk_facts as (FW0 & FW1 & ELK1 & EAI1 & EW1 & FCi & IH1).
    unfold sd_TwM, sd_Tm.
    replace (Z.to_nat (len + 2)) with (S (Z.to_nat (len + 1))) by lia. rewrite setdict_outer_S'. change MIN_MATCH with 3.
    pose proof ELK1 as ELK1'.
    rewrite sd_d0_oa in ELK1' |- *. rewrite !fill_window_set_oa in ELK1' |- *. rewrite (oa_lookahead (outj no lo) ao) in ELK1'. rewrite ELK1'.
    destruct (Z.leb_spec 3 len) as [H3|H3]; [| reflexivity].
    destruct (sd_trip_factsW (fill_window d0) FW1 ltac:(lia) EAI1 EW1) as (_ & _ & _ & _ & _ & LK3 & _).
    rewrite sd_d0_oa, fill_window_set_oa, sd_trip_set_oa, fill_window_set_oa in LK3. rewrite sd_trip_set_oa, fill_window_set_oa.
    rewrite (oa_lookahead (outj no lo) ao) in LK3.
    rewrite (setdict_outer_exit (Z.to_nat (len + 1))) by (rewrite LK3; unfold MIN_MATCH; lia). reflexivity.
  Qed.

  Lemma sd_model_strm :
    cs_out_rev (ds_strm sd_Tm) = [] /\ cs_avail_out (ds_strm sd_Tm) = 0 /\ cs_total_out (ds_strm sd_Tm) = zs_total_out z
    /\ cs_msg (ds_strm sd_Tm) = zs_msg z /\ cs_data_type (ds_strm sd_Tm) = zs_data_type z
    /\ cs_adler (ds_strm sd_Tm) = adler' /\ cs_input (ds_strm sd_Tm) = arr_of_list dict.
  Proof using D0 DRG ZOK WR1.
    clear DWF Ews Ehs ST42 LA0 HIH HHW DLEN.
    destruct ZOK as (Rti & Rto & Rad & Rdt).
    assert (K : CSK0 sd_s4M sd_Tm).
    { unfold sd_Tm. apply setdict_outer_CSK0. apply fill_window_CSK0. apply CSK0_refl.
      unfold sd_s4M, sd_s4, sd_s2. dsred. reflexivity. }
    destruct K as [K _]. rewrite K. unfold csput0. cbn [cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler cs_input].
    unfold sd_s4M, sd_s4, sd_s2, sd_cs0. change (ds_wrap (set_strm sa (cstrm_of_call (zc_none z)))) with (ds_wrap sa). rewrite WR1. cbn [Z.eqb Pos.eqb].
    dsred. unfold cstrm_of_call, zc_none. cbn [zc_input zc_avail_out zc_strm cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler cs_input cset_adler].
    rewrite (sd_adler_upd (zs_adler z) DD dict ltac:(lia) D0 DRG). repeat split; reflexivity.
  Qed.

  Lemma sd_model_strmW :
    cs_out_rev (ds_strm sd_TwM) = outj no lo /\ cs_avail_out (ds_strm sd_TwM) = ao /\ cs_total_out (ds_strm sd_TwM) = zs_total_out z
    /\ cs_msg (ds_strm sd_TwM) = zs_msg z /\ cs_data_type (ds_strm sd_TwM) = zs_data_type z /\ cs_adler (ds_strm sd_TwM) = adler'
    /\ cs_total_in (ds_strm sd_TwM) = cs_total_in (ds_strm sd_Tm).
  Proof using D0 DLEN DRG ZOK HHW HIH LA0 WR1 Ehs Ews DWF L.
    clear ST42.
    rewrite sd_model_oa. destruct sd_model_strm as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    unfold set_oa. dsred. rewrite E3, E4, E5, E6. repeat split; reflexivity.
  Qed.
End SDM.
