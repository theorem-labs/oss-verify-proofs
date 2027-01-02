(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim ZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_zrd Zgp_defl_path3 Zgp_defl_pathi3 Zgp_dinit_model2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflateTaintCall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZTaint
  HarnessSmall HarnessDict ZApiInstD ZTaintD ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflPatD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZDeflCallD
  ZSetDictOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling}.

Definition zr_dD : mem -> Z -> list block -> dstream -> Prop := zr_d PAT3.

Lemma zr_dD_intro : forall m L sa b x, DREPq m L sa (dz_z x) -> DREL sa x -> PAT3 sa -> dlay_ceil L -> zstrm_okP (dz_z x) ->
  zr_dD m (dl_S L) (zd_blocks b L) x.
Proof. intros m L sa b x H1 H2 H3 H4 H5. exact (zr_d_intro PAT3 m L sa b x H1 H2 H3 H4 H5). Qed.

Lemma DREL_CF4 : forall sa x, DREL sa x -> BoundFw.CF4 sa = BoundFw.CF4 (dz_s x).
Proof.
  intros sa x DR. unfold BoundFw.CF4.
  rewrite (DREL_cleanD sa x ds_level DR ltac:(reflexivity)), (DREL_cleanD sa x ds_strategy DR ltac:(reflexivity)),
          (DREL_cleanD sa x ds_wrap DR ltac:(reflexivity)), (DREL_cleanD sa x ds_status DR ltac:(reflexivity)). reflexivity.
Qed.
Lemma DREL_PAT3 : forall sa x, DREL sa x -> (PAT3 sa <-> PAT3 (dz_s x)).
Proof.
  intros sa x DR. pose proof (DREL_CF4 sa x DR) as E. split; intros P.
  - exact (PAT3_CF4 _ _ (eq_sym E) P).
  - exact (PAT3_CF4 _ _ E P).
Qed.

Lemma zr_dD_facts : forall m S LBz x, zr_dD m S LBz x ->
  exists L sa b, LBz = zd_blocks b L /\ dl_S L = S /\ DREPq m L sa (dz_z x) /\ DREL sa x /\ PAT3 sa /\ dlay_ceil L /\ zstrm_okP (dz_z x)
    /\ DD sa /\ dreach sa /\ dwf sa /\ PAT3 (dz_s x) /\ clean sa = clean (dz_s x)
    /\ ds_w_size sa = dl_ws L /\ ds_hash_size sa = dl_hs L /\ ds_lit_bufsize sa = dl_lb L /\ ds_level sa <> 0.
Proof.
  intros m S LBz x (L & sa & b & E1 & E2 & DQ & DR & PT & DC & ZO). exists L, sa, b.
  destruct (DREL_factsD sa x DR) as (R & D & _ & EC). pose proof (proj1 D) as W.
  pose proof (st_lens _ _ _ _ (proj2 DQ)) as LN.
  pose proof (df_wl _ W) as L1. pose proof (df_hl _ W) as L2. pose proof (df_bl _ W) as L3.
  rewrite (ln_win _ _ LN) in L1. rewrite (ln_head _ _ LN) in L2. rewrite (ln_pend _ _ LN) in L3.
  split; [exact E1|]. split; [exact E2|]. split; [exact DQ|]. split; [exact DR|]. split; [exact PT|]. split; [exact DC|]. split; [exact ZO|].
  split; [exact D|]. split; [exact R|]. split; [exact W|]. split; [exact (proj1 (DREL_PAT3 sa x DR) PT)|]. split; [exact EC|].
  split; [lia|]. split; [lia|]. split; [lia| exact (p3_lv _ PT)].
Qed.

Lemma dzD_init_scalars : forall p, 0 <= p < 256 -> dz_z (zdd_init p) = zsG.
Proof. intros p Hp. unfold zdd_init. cbn [dz_z]. rewrite (dzD_of p Hp). apply dinitD_zs. Qed.

Lemma zsG_okP : zstrm_okP zsG.
Proof. unfold zsG, zstrm_okP. cbn. lia. Qed.

Theorem zr_dD_init : forall m L b (G : N -> Z -> Z) p, 0 <= p < 256 ->
  DREPq m L (dinit2G_of G (dwbits p) (dmem p) (dlevel p) (dstrat p)) zsG -> dlay_ceil L ->
  zr_dD m (dl_S L) (zd_blocks b L) (zdd_init p).
Proof.
  intros m L b G p Hp HQ HC.
  change (dinit2G_of G (dwbits p) (dmem p) (dlevel p) (dstrat p)) with (dinitD_of G p) in HQ.
  apply (zr_dD_intro m L (dinitD_of G p) b (zdd_init p)).
  - rewrite (dzD_init_scalars p Hp). exact HQ.
  - exact (DREL_initD G p Hp).
  - exact (PAT3_dinitD G p Hp).
  - exact HC.
  - rewrite (dzD_init_scalars p Hp). exact zsG_okP.
Qed.

Theorem zr_dD_setdict : forall sa x dict, DREL sa x -> PAT3 sa -> ds_wrap (dz_s x) = 1 -> zstrm_okP (dz_z x) -> bytes_okP dict -> zlength dict < 256 ->
  let r_a := deflateSetDictionary_m sa (zc_none (dz_z x)) dict in
  let '(x', rc) := zdd_setdict x dict in
  DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x' /\ zr_rc (snd r_a) = rc
  /\ PAT3 (fst r_a) /\ zstrm_okP (dz_z x').
Proof.
  intros sa x dict DR PT Wx ZO Hb Hl. cbv zeta. pose proof (zlength_nonneg dict) as Hl0.
  destruct (DREL_factsD sa x DR) as (R & D & _ & EC).
  assert (PTx : PAT3 (dz_s x)) by (exact (proj1 (DREL_PAT3 sa x DR) PT)).
  assert (Hlv : ds_level (dz_s x) <> 0) by (exact (p3_lv _ PTx)).
  pose proof (DREL_setdictD sa x dict DR Hlv ZO Hb Hl) as X. cbv zeta in X.
  assert (Dx : DD (dz_s x)) by (exact (dreach_DD _ (DREL_dreach2 sa x DR))).
  assert (Hws : zlength dict < ds_w_size (dz_s x)) by (pose proof (dwf_sizes _ (proj1 Dx)) as (Sw & _); lia).
  pose proof (zdd_setdict_zok x dict ZO Hb Wx Hws) as ZO'.
  pose proof (setdict_PAT3 sa (zc_none (dz_z x)) dict D ZO Hb ltac:(lia) PT) as PT'.
  destruct (zdd_setdict x dict) as [x' rc]. destruct X as (DR' & EZ & ERC).
  split; [exact DR'|]. split; [exact EZ|]. split; [exact ERC|]. split; [exact PT'| exact ZO'].
Qed.

Lemma zr_dD_check : forall sa, PAT3 sa -> deflateStateCheck sa = false.
Proof.
  intros sa PT. unfold deflateStateCheck. destruct (p3_st _ PT) as [E|[E|E]]; rewrite E; reflexivity.
Qed.
Lemma zr_dD_dend2 : forall sa x, DREL sa x -> PAT3 sa ->
  deflateStateCheck sa = false /\ (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else Z_OK) = dend_rc (dz_s x).
Proof.
  intros sa x DR PT. split; [exact (zr_dD_check sa PT)|].
  unfold dend_rc. rewrite (zr_dD_check (dz_s x) (proj1 (DREL_PAT3 sa x DR) PT)).
  rewrite (DREL_cleanD sa x ds_status DR ltac:(reflexivity)). reflexivity.
Qed.

End WithCeiling0.

Section PURE_DD.
  Context {CE__ : Ceiling}.
  Variables (L : dlay) (sa : deflate_state) (inp : list Z) (x : dstream) (ao flush : Z).
  Hypothesis DR : DREL sa x.
  Hypothesis PT : PAT3 sa.
  Hypothesis ZOK : zstrm_okP (dz_z x).
  Hypothesis WS : ds_w_size sa = dl_ws L.
  Hypothesis HS : ds_hash_size sa = dl_hs L.
  Hypothesis LBS : ds_lit_bufsize sa = dl_lb L.
  Hypothesis HIL : zlength inp < 2 ^ 31.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.
  Hypothesis HD : Forall (fun c => 0 <= c < 256) inp.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH.

  Definition czcD : ZCall := mkZCall inp ao (dz_z x).
  Definition cd0D : deflate_state := set_strm sa (cstrm_of_call czcD).

  Lemma czcD_wf : dcall_wf czcD.
  Proof.
    unfold dcall_wf, czcD. cbn [zc_strm zc_avail_out zc_input]. split; [exact ZOK|]. split; [lia|]. split; [lia|]. exact HD.
  Qed.

  Lemma HFL3D : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Proof. destruct HFL as [F|F]; [left| right; left]; exact F. Qed.

  Lemma cd0D_DD : DD sa.
  Proof. destruct (DREL_factsD sa x DR) as (_ & D & _). exact D. Qed.

  Lemma czcD_path : defl_pathg3 inp flush (deflate_core cd0D flush) (dl_ws L) (dl_hs L) (dl_lb L) cd0D.
  Proof.
    exact (defl_pathD_intro3 sa czcD flush cd0D_DD czcD_wf PT (dl_ws L) (dl_hs L) (dl_lb L) WS HS LBS HFL3D HIL (proj2 HAO)).
  Qed.

  Lemma czcD_SV : SV (cstrm_of_call czcD) (fst (deflate_core cd0D flush)) /\ PAT3 (fst (deflate_core cd0D flush)).
  Proof.
    destruct (deflate_core_PAT3 sa czcD flush cd0D_DD czcD_wf PT (dl_ws L) (dl_hs L) (dl_lb L) WS HS LBS HFL3D HIL (proj2 HAO)) as [PF ST].
    split; [exact (proj2 (proj1 ST))|exact PF].
  Qed.

  Lemma zdd_call_facts :
    let sF := fst (deflate_core cd0D flush) in let cF := ds_strm sF in
    let '(x', consumed, bs, rc) := zdd_deflate inp x ao flush in
    DREL sF x' /\ PAT3 sF /\ zstrm_okP (dz_z x')
    /\ rc = snd (deflate_core cd0D flush) /\ bs = rev (cs_out_rev cF)
    /\ zs_total_in (dz_z x') = cs_total_in cF /\ zs_total_out (dz_z x') = cs_total_out cF
    /\ zs_msg (dz_z x') = cs_msg cF /\ zs_data_type (dz_z x') = cs_data_type cF /\ zs_adler (dz_z x') = cs_adler cF
    /\ 0 <= cs_next_in cF <= zlength inp /\ cs_avail_in cF = zlength inp - cs_next_in cF /\ consumed = cs_next_in cF
    /\ cs_avail_out cF = ao - Z.of_nat (length (cs_out_rev cF))
    /\ zlength bs = Z.of_nat (length (cs_out_rev cF)) /\ Z.of_nat (length (cs_out_rev cF)) <= ao
    /\ Forall (fun c => 0 <= c < 256) bs.
  Proof.
    cbv zeta. pose proof czcD_wf as Hzc.
    pose proof (DREL_zdd sa inp x ao flush DR Hzc HFL) as ZD. cbv zeta in ZD. fold czcD in ZD.
    destruct (zdd_deflate inp x ao flush) as [[[x' consumed] bs] rc].
    destruct czcD_SV as [SVF PATF].
    unfold deflate_m in ZD. fold cd0D in ZD.
    destruct (deflate_core cd0D flush) as [sF rcF] eqn:EC. cbn [fst snd] in *.
    destruct ZD as (DR' & EZ & ECO & EBS & ERC).
    unfold zret_of_cs in EZ, ECO, EBS, ERC. cbn [zr_strm zr_consumed zr_output zr_rc] in EZ, ECO, EBS, ERC.
    pose proof (sv_inlen _ _ SVF) as I1. pose proof (sv_nin _ _ SVF) as I2. pose proof (sv_ain _ _ SVF) as I3.
    pose proof (sv_out _ _ SVF) as O1. pose proof (sv_aout _ _ SVF) as O2. pose proof (sv_tout _ _ SVF) as O3.
    pose proof (sv_tin _ _ SVF) as T1. pose proof (sv_outb _ _ SVF) as OB.
    assert (IL : arr_len (cs_input (cstrm_of_call czcD)) = zlength inp) by (cbn [cstrm_of_call cs_input]; rewrite arr_len_of_list; reflexivity).
    rewrite IL in I1.
    assert (EO0 : cs_out_rev (cstrm_of_call czcD) = [] /\ cs_avail_out (cstrm_of_call czcD) = ao /\ cs_total_out (cstrm_of_call czcD) = zs_total_out (dz_z x))
      by (unfold czcD; cbn; repeat split; reflexivity).
    destruct EO0 as (EO1 & EO2 & EO3). rewrite EO1, EO2 in O1. rewrite EO1, EO3 in O3. cbn [zlen length Z.of_nat] in O1, O3. rewrite Z.sub_0_r in O3.
    assert (LBSb : zlength bs = Z.of_nat (length (cs_out_rev (ds_strm sF)))).
    { rewrite EBS. unfold cs_output. rewrite rev_append_rev, app_nil_r. unfold zlength. rewrite length_rev. reflexivity. }
    unfold zlen in O1, O3. cbn [length Z.of_nat] in O1.
    split; [exact DR'|]. split; [exact PATF|].
    split. { rewrite <- EZ. unfold zstrm_okP, zstrm_of_cs. cbn [zs_total_in zs_total_out zs_adler zs_data_type].
             split; [exact T1|]. split; [rewrite O3; apply wrap64_range|]. split; [exact (sv_adler _ _ SVF)| exact (sv_dt _ _ SVF)]. }
    split; [exact ERC|].
    split; [rewrite EBS; unfold cs_output; rewrite rev_append_rev, app_nil_r; reflexivity|].
    rewrite <- EZ. unfold zstrm_of_cs. cbn [zs_total_in zs_total_out zs_msg zs_data_type zs_adler].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [lia|]. split; [lia|]. split; [exact ECO|]. split; [lia|]. split; [exact LBSb|]. split; [lia|].
    rewrite EBS. unfold cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev. exact OB.
  Qed.
End PURE_DD.
