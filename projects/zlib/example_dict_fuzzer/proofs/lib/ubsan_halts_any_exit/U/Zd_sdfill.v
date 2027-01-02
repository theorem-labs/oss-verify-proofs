(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd
  asan_agrees_alloc_forced_only.P.Startup_glue asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface Zp_slow_kit Zgp_defl_iface Zg_adler32_iface Zgp_dend2 Zd_zrd Zd_h_iface Zd_sdkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChkAdl DeflateState DeflateLz Deflate DeflateSafe FillWinModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeI5 RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZApiInstD
  ZTaint ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflPatD AdlerModel ZSetDictFrameD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma zb8_to_bytes : forall l, zb8 l = to_bytes l.
Proof. intros l. reflexivity. Qed.
Lemma bZ_to_bytes' : forall l, Forall (fun c => 0 <= c < 256) l -> bZ (to_bytes l) = l.
Proof.
  induction l as [|c l IH]; intros H; [reflexivity|]. inversion H; subst.
  unfold bZ, to_bytes in *. cbn [map]. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  rewrite Z.mod_small by lia. f_equal. exact (IH ltac:(assumption)).
Qed.
Lemma to_bytes_length' : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.

Lemma sd_adler_upd : forall adler DD dict, 0 <= adler -> 0 < DD -> Forall (fun c => 0 <= c < 256) dict ->
  adler32_z_spec adler DD (to_bytes dict) = adler32_upd adler dict.
Proof.
  intros adler DD dict Ha HD Hd. rewrite (adler32_z_spec_upd adler DD (to_bytes dict) Ha ltac:(lia)). rewrite (bZ_to_bytes' dict Hd). reflexivity.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma DST_newA : forall (m m1 : mem) (L : dlay) (s : deflate_state) (w : Z),
  DST m L s ->
  agree_on (dl_As L + 212) (dl_As L + 5968) m m1 ->
  agree_on (dl_Aw L) (dl_Aw L + 2 * dl_ws L) m m1 ->
  agree_on (dl_Ap L) (dl_Ap L + 2 * dl_ws L) m m1 ->
  agree_on (dl_Ah L) (dl_Ah L + 2 * dl_hs L) m m1 ->
  agree_on (dl_Ab L) (dl_Ab L + dl_lb L * 4) m m1 ->
  dsA m1 L (set_wrap s w) ->
  DST m1 L (set_wrap s w).
Proof using.
  intros m m1 L s w ST AGs AGw AGp AGh AGb GA1.
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. clear HA.
  assert (HB1 : dsB m1 L s) by (eapply dsB_agree; [exact HB| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (HC1 : dsC m1 L s) by (eapply dsC_agree; [exact HC| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (HD1 : dsD m1 L s) by (eapply dsD_agree; [exact HD| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hlt1 : dlt m1 L s) by (eapply dlt_agree; [exact Hlt| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hdt1 : ddt m1 L s) by (eapply ddt_agree; [exact Hdt| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hbt1 : dbt m1 L s) by (eapply dbt_agree; [exact Hbt| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hblc1 : dblc m1 L s) by (eapply dblc_agree; [exact Hblc| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hheap1 : dheap m1 L s) by (eapply dheap_agree; [exact Hheap| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hdep1 : ddep m1 L s) by (eapply ddep_agree; [exact Hdep| eapply agree_on_sub; [exact AGs| lia| lia]]).
  assert (Hwin1 : dwin m1 L s) by (eapply dwin_agree; [exact Hwin| exact AGw]).
  assert (Hprev1 : dprev m1 L s) by (eapply dprev_agree; [exact Hprev| exact AGp]).
  assert (Hhead1 : dhead m1 L s) by (eapply dhead_agree; [exact Hhead| exact AGh]).
  assert (Hpend1 : dpend m1 L s) by (eapply dpend_agree; [exact Hpend| exact AGb]).
  clear HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend AGs AGw AGp AGh AGb.
  destruct s. constructor; cbn in *;
    [ exact GA1| exact HB1| exact HC1| exact HD1| exact Hlt1| exact Hdt1| exact Hbt1| exact Hblc1| exact Hheap1| exact Hdep1
    | exact Hwin1| exact Hprev1| exact Hhead1| exact Hpend1| | exact Hlay].
  destruct Hlens; constructor; cbn in *; assumption.
Qed.

Lemma sd_agrees : forall W (m m1 : mem) (L : dlay),
  dlay_ok L -> munch W m m1 -> wmono usegs m m1 ->
  disjoint_from W (dl_As L + 212) 5756 -> disjoint_from W (dl_Aw L) (2 * dl_ws L) -> disjoint_from W (dl_Ap L) (2 * dl_ws L) ->
  disjoint_from W (dl_Ah L) (2 * dl_hs L) -> disjoint_from W (dl_Ab L) (dl_lb L * 4) ->
  agree_on (dl_As L + 212) (dl_As L + 5968) m m1 /\ agree_on (dl_Aw L) (dl_Aw L + 2 * dl_ws L) m m1 /\ agree_on (dl_Ap L) (dl_Ap L + 2 * dl_ws L) m m1
  /\ agree_on (dl_Ah L) (dl_Ah L + 2 * dl_hs L) m m1 /\ agree_on (dl_Ab L) (dl_Ab L + dl_lb L * 4) m m1.
Proof using.
  intros W m m1 L LAY MU WM D0 D1 D2 D3 D4. pose proof (dlay_ranges _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  split; [replace (dl_As L + 5968) with (dl_As L + 212 + 5756) by lia; apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D0]|].
  split; [apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D1]|].
  split; [apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D2]|].
  split; [apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D3]| apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D4]].
Qed.

Definition sd_d0 (sa : deflate_state) (dict : list Z) (no lo ao : Z) (z : zstrm) (adler' : Z) : deflate_state :=
  set_strm (set_wrap sa 0) (sd_cs dict no lo ao z adler').

Lemma sd_drep1 : forall (m : mem) (L : dlay) (sa : deflate_state) (z : zstrm) (DD no lo ao adler' : Z) (dict : list Z)
    (p1 p2 p3 : list byte) (resv : word),
  DST m L (set_wrap sa 0) ->
  rw_cells usegs m (dl_S L) (zs_pub DD (zlength dict) (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
  rw_cells usegs m (dl_S L + 48) (zs_priv_cells L (zs_msg z) (zs_data_type z) adler' p3 resv) ->
  DREP m (dl_iop L DD lo) (sd_d0 sa dict no lo ao z adler').
Proof using.
  intros until resv. intros ST PUB ZQ. unfold sd_d0.
  split.
  -
    exists p1, p2, p3, resv.
    assert (ZS : rw_cells usegs m (dl_S L) (zs_pub DD (zlength dict) (zs_total_in z) no ao (zs_total_out z) p1 p2
                                             ++ zs_priv_cells L (zs_msg z) (zs_data_type z) adler' p3 resv)).
    { apply (proj2 (Startup_glue.rw_cells_app usegs m (dl_S L) _ _)). split; [exact PUB|].
      lazymatch goal with |- rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 by reflexivity end. exact ZQ. }
    unfold dl_iop, zs_call_cells, zs_priv_cells, sd_cs. unfold zs_pub, zs_priv_cells in ZS.
    cbn [dl_S dl_As dl_NI dl_NO ds_strm set_strm set_wrap cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler app] in ZS |- *.
    rewrite outj_cell. rewrite Z.add_0_r. exact ZS.
  -
    apply DST_iop. apply DST_strm. exact ST.
Qed.

Section D0facts.
  Variables (L : dlay) (sa : deflate_state) (z : zstrm) (DD no lo ao : Z) (dict : list Z).
  Notation len := (zlength dict).
  Notation adler' := (adler32_z_spec (zs_adler z) DD (to_bytes dict)).
  Hypothesis DWF : dwf sa.
  Hypothesis Ews : ds_w_size sa = dl_ws L.
  Hypothesis Ehs : ds_hash_size sa = dl_hs L.
  Hypothesis ZOK : zstrm_okP z.
  Hypothesis DRG : Forall (fun c => 0 <= c < 256) dict.
  Hypothesis DLEN : len < 256.
  Hypothesis D0 : 0 < DD.

  Lemma sd_adler_range : 0 <= adler' < 2 ^ 64.
  Proof using D0 DRG ZOK.
    destruct ZOK as (_ & _ & Rad & _). rewrite (sd_adler_upd (zs_adler z) DD dict ltac:(lia) D0 DRG).
    apply adler32_upd_range. intros b Hb. rewrite Forall_forall in DRG. exact (DRG b Hb).
  Qed.

  Lemma sd_d0_fw_wf : fw_wf (dl_ws L) (dl_hs L) (sd_d0 sa dict no lo ao z adler').
  Proof using D0 DLEN DRG ZOK Ehs Ews DWF.
    pose proof (zlength_nonneg dict) as L0. destruct ZOK as (Rti & Rto & Rad & Rdt). pose proof sd_adler_range as RA.
    rewrite <- Ews, <- Ehs.
    change (ds_w_size sa) with (ds_w_size (sd_d0 sa dict no lo ao z adler')).
    change (ds_hash_size sa) with (ds_hash_size (sd_d0 sa dict no lo ao z adler')).
    apply dwf_fw_wf; unfold sd_d0, sd_cs; dsred; cbn [cs_next_in cs_avail_in cs_input cs_total_in cs_adler].
    - apply dwf_set_strm. apply dwf_set_wrap; [lia| exact DWF].
    - lia.
    - lia.
    - lia.
    - rewrite arr_len_of_list. lia.
    - exact Rti.
    - exact RA.
    - intros i Hi. rewrite arr_len_of_list in Hi. apply bytes_okP_get; [exact DRG| exact Hi].
  Qed.

  Lemma sd_d0_misc : ds_wrap (sd_d0 sa dict no lo ao z adler') = 0 /\ cs_avail_in (ds_strm (sd_d0 sa dict no lo ao z adler')) = len
    /\ ds_lookahead (sd_d0 sa dict no lo ao z adler') = ds_lookahead sa /\ din_tie dict (sd_d0 sa dict no lo ao z adler').
  Proof using DRG.
    unfold sd_d0, sd_cs, din_tie. dsred. cbn [cs_avail_in cs_input]. repeat split; try reflexivity. exact DRG.
  Qed.
End D0facts.

Definition sd_finP (T : deflate_state) : deflate_state :=
  set_wrap (set_match_available (set_match_length (set_prev_length (set_lookahead (set_insert (set_block_start
    (set_strstart T (ds_strstart T + ds_lookahead T)) (ds_strstart T + ds_lookahead T)) (ds_lookahead T)) 0) 2) 2) 0) 1.

Definition sd_rest (saved cur : cstrm) : cstrm :=
  cset_input (cset_next_in (cset_avail_in cur (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved).

Lemma sd_fin_finP : forall saved T, fst (sd_fin 1 saved T) = set_strm (sd_finP T) (sd_rest saved (ds_strm T)).
Proof using. intros saved T. unfold sd_fin, sd_finP, sd_rest, MIN_MATCH. destruct T. reflexivity. Qed.

Lemma sd_fin_rc : forall saved T, snd (sd_fin 1 saved T) = zret_of_cs (sd_rest saved (ds_strm T)) Z_OK.
Proof using. intros saved T. unfold sd_fin, sd_rest. destruct T. reflexivity. Qed.

Lemma sd_finP_oa : forall T o a, sd_finP (set_oa T o a) = set_oa (sd_finP T) o a.
Proof using. intros T o a. unfold sd_finP, set_oa. destruct T. reflexivity. Qed.

Lemma DST_oa_back : forall m L T o a, DST m L (set_oa T o a) -> DST m L T.
Proof using. intros m L T o a H. unfold set_oa in H. exact (DST_strm_back _ _ _ _ H). Qed.

End WithCeiling0.
