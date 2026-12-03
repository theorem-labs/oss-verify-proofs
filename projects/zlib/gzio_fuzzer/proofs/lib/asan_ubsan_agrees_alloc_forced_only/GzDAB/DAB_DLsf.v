(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 100 of its 135 lines of code are new or changed and 670 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_DLsf.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel SendModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_cf_s5 Br_cf Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_PathBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_Q2 DAB_DCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation LSF := DAB_Q2.LSF.

Lemma LSF_slf : forall s v, LSF (set_last_flush s v) = LSF s. Proof. reflexivity. Qed.
Lemma LSF_ss : forall s v, LSF (set_status s v) = LSF s. Proof. reflexivity. Qed.
Lemma LSF_sw : forall s v, LSF (set_wrap s v) = LSF s. Proof. reflexivity. Qed.
Lemma LSF_fp : forall s, LSF (flush_pending s) = LSF s. Proof. intros s. exact (proj1 (DAB_Q2.LSF_flush_pending s)). Qed.
Lemma LSF_of_CF : forall a b, CF b = CF a -> LSF b = LSF a.
Proof. intros a b E. destruct (CF_fields _ _ E) as (L & S & _). unfold DAB_Q2.LSF. rewrite L, S. reflexivity. Qed.
Lemma LSF_bdone : forall s flush, LSF (bdone_st s flush) = LSF s. Proof. intros s flush. exact (LSF_of_CF _ _ (CF_bdone s flush)). Qed.
Lemma LSF_err : forall s e, LSF (fst (err_return s e)) = LSF s. Proof. intros s e. unfold err_return. reflexivity. Qed.
Lemma LSF_trailer : forall s, LSF (trailer_st s) = LSF s.
Proof. intros s. pose proof (PF_trailer s) as E. unfold PF in E. unfold DAB_Q2.LSF. congruence. Qed.
Lemma LSF_gzhdr : forall s, LSF (gzhdr_st s) = LSF s.
Proof. intros s. rewrite gzhdr_st_eq. exact (DAB_Q2.LSF_gzhdr s). Qed.

Section LsfG4.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Local Abbreviation P2 := (P2g4 c0 s0).

  Lemma LS_fin : forall X, LSF (fst (dc_fin X flush)) = LSF X.
  Proof.
    intros X. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)); [reflexivity|].
    destruct (ds_wrap X <=? 0); [reflexivity|].
    rewrite deflate_trailer_eq. cbv zeta.
    destruct (0 <? ds_wrap (flush_pending (trailer_st X))); cbn [fst];
      rewrite ?LSF_sw, LSF_fp, LSF_trailer; reflexivity.
  Qed.

  Lemma LS_blocks : forall X, P2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    LSF (fst (deflate_blocks X flush)) = LSF X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite (deflate_blocks_unfold4 flush X).
    destruct (blk_cond X flush) eqn:Hcond; [|reflexivity].
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond.
      rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g4 inp flush c0 s0 HC0 HFL HAO HIN HIL HIB HWS HHS HLBS X PP Hp Hst0) as (_ & ECF & _).
    revert ECF. generalize (run_compress_func X flush). intros [s1 bst] ECF. cbn [fst] in ECF. cbv beta iota zeta.
    pose proof (LSF_of_CF _ _ ECF) as LS1.
    repeat (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst];
      rewrite ?LSF_slf, ?LSF_fp, ?LSF_bdone, ?LSF_ss; exact LS1.
  Qed.

  Lemma LS_dcblocks : forall X, P2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    LSF (fst (dc_blocks X flush)) = LSF X.
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    pose proof (LS_blocks X PP Hp Hfin) as LB.
    revert LB. destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd]. intros LB.
    destruct r7 as [rc|]; [exact LB|]. rewrite LS_fin. exact LB.
  Qed.

  Lemma LS_dcgz : forall X, P2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    LSF (fst (dc_gz X flush)) = LSF X.
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) GZIP_STATE) as [E|E].
    2:{ unfold dc_gz. replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E).
        exact (LS_dcblocks X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _ & _ & _ & Wrz).
    assert (Pz : PATG4 (flush_pending (gzhdr_st X))).
    { constructor; [left; rewrite Wrz; exact (PATG4_wrap_live X P ltac:(rewrite E; discriminate)) | right; left; exact Stz]. }
    assert (LZ : LSF (flush_pending (gzhdr_st X)) = LSF X) by (rewrite LSF_fp, LSF_gzhdr; reflexivity).
    rewrite (dc_gz_gzip X flush E). cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - rewrite (LS_dcblocks _ (conj HSz Pz) P0 ltac:(intros C; rewrite Stz in C; discriminate C)). exact LZ.
    - rewrite LSF_slf. exact LZ.
  Qed.

  Lemma LS_dcbody : forall X, P2 X -> ds_pending X = 0 -> LSF (fst (dc_body X flush)) = LSF X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof (PATG4_init X P) as NI. unfold dc_body.
    replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply LSF_err|].
    rewrite (dc_hdr_gz4 X flush NI).
    apply LS_dcgz; [exact PP | exact Hp|].
    intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem lsf_core : P2 s0 -> LSF (fst (deflate_core s0 flush)) = LSF s0.
  Proof.
    intros PP0. pose proof (Hfl5b flush HFL) as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [reflexivity|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply LSF_err|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply LSF_err|].
    pose proof (P2g4_slf c0 s0 s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + rewrite LSF_err. apply LSF_slf.
      + rewrite (LS_dcbody _ PP1 P0). apply LSF_slf.
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2g4_fp c0 s0 HC0 _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + rewrite LSF_slf, LSF_fp. apply LSF_slf.
      + rewrite (LS_dcbody _ PPf ltac:(destruct Hor as [Z0|Z0]; [exact Z0 | contradiction])), LSF_fp. apply LSF_slf.
  Qed.
End LsfG4.

(** ** DLSF: GzBInst/GzDeflB's hypothesis at [dinv := dinvq], with DCORE's premises *)

Lemma dinvq_lsf : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  DAB_Q2.slow_walk (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))
  = DAB_Q2.slow_walk (DeflateState.set_strm x (cstrm_of_call zc)).
Proof.
  intros x zc flush [HI _] HZ HF HL HA.
  pose proof (lsf_core (zc_input zc) flush (cstrm_of_call zc) (DeflateState.set_strm x (cstrm_of_call zc))
                (DAB_DCore.br_HC0 zc HZ) eq_refl (DAB_DCore.br_D0 x zc HI HZ) HF HA eq_refl HL (DAB_DCore.br_HIB zc HZ)
                (DAB_DCore.br_HWS x zc HI) (DAB_DCore.br_HHS x zc HI) (DAB_DCore.br_HLBS x zc HI)
                (DAB_DCore.br_P2g x zc HI HZ)) as E.
  unfold DAB_Q2.LSF in E. unfold DAB_Q2.slow_walk. injection E as E1 E2. rewrite E1, E2. reflexivity.
Qed.
