(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 142 of its 181 lines of code are new or changed and 666 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_DCore.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel SendModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_cf_s5 Br_cf Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_PathBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require QZ_Core.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_AICore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** [P2g4] kept by deflate_core (GzDA/Br_path's [PathProofG4], second half) *)

Section CoreG4.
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

  (** the invariant kept, stage by stage over [Z_defl_path]'s decomposition of deflate_core *)
  Lemma P2g4_fin : forall X, P2 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    P2 (fst (dc_fin X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [exact PP|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [exact PP|].
    destruct PP as [HS P].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 X flush HS Hp (Hfl5b flush HFL) Hfin) Hf Hw) as HT.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    assert (Pt : PATG4 (flush_pending (trailer_st X)))
      by (apply (PATG4_CF _ _ (CF_flush_pending (trailer_st X))); exact (PATG4_PF _ _ (PF_trailer X) P)).
    assert (St : ds_status (flush_pending (trailer_st X)) = FINISH_STATE).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & _ & (E1 & _) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & _ & (E2 & _) & _). rewrite E1, E2. exact (Hfin Hf). }
    assert (Wt : ds_wrap (flush_pending (trailer_st X)) = 2).
    { destruct (PATG4_wrap2 _ Pt) as [W|W]; [exact W|].
      pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & (_ & _ & _ & _ & _ & _ & _ & E1) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E2) & _). rewrite E1, E2 in W. lia. }
    revert Pt St Wt. generalize (flush_pending (trailer_st X)). intros s8 Pt St Wt.
    rewrite Wt. change (0 <? 2) with true. cbv iota. cbn [fst]. intros HT.
    split; [exact HT | exact (PATG4_wrapneg s8 Pt St Wt)].
  Qed.

  Lemma P2g4_dcblocks : forall X, P2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2 (fst (dc_blocks X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    destruct (P2g4_blocks inp flush c0 s0 HC0 HFL HAO HIN HIL HIB HWS HHS HLBS X PP Hp Hfin) as [PP7 Hr7].
    cbv zeta in PP7, Hr7.
    destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    exact (P2g4_fin s7 PP7 Hp7 Hfin7).
  Qed.

  Lemma P2g4_dcgz : forall X, P2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2 (fst (dc_gz X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) GZIP_STATE) as [E|E].
    2:{ unfold dc_gz. replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E).
        exact (P2g4_dcblocks X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _ & _ & _ & Wrz).
    assert (Pz : PATG4 (flush_pending (gzhdr_st X))).
    { constructor; [left; rewrite Wrz; exact (PATG4_wrap_live X P ltac:(rewrite E; discriminate)) | right; left; exact Stz]. }
    rewrite (dc_gz_gzip X flush E). cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - apply P2g4_dcblocks; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2g4_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2g4_dcbody : forall X, P2 X -> ds_pending X = 0 -> P2 (fst (dc_body X flush)).
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof (PATG4_init X P) as NI. unfold dc_body.
    replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply P2g4_err; exact PP|].
    rewrite (dc_hdr_gz4 X flush NI).
    apply P2g4_dcgz; [exact PP | exact Hp|].
    intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem patg4_core : P2 s0 -> P2 (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof (Hfl5b flush HFL) as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g4_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g4_err; exact PP0|].
    pose proof (P2g4_slf c0 s0 s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + pose proof (P2g4_err c0 s0 _ Z_BUF_ERROR PP1) as PE. revert PE.
        destruct (err_return (set_last_flush s0 flush) Z_BUF_ERROR) as [s' rc']. intros PE. exact PE.
      + apply P2g4_dcbody; [exact PP1 | exact P0].
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2g4_fp c0 s0 HC0 _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + apply P2g4_slf; [exact PPf | lia].
      + apply P2g4_dcbody; [exact PPf | destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]].
  Qed.
End CoreG4.

(** the stream fields of a [DOK] state are in range for the next call ([dcall_wf]'s [zstrm_okP]) *)
Lemma DOK_zstrm : forall X, DOK X -> zstrm_okP (zstrm_of_cs (ds_strm X)).
Proof.
  intros X D. split; [exact (ok_tin _ D)|]. split; [exact (ok_tout _ D)|]. split; [exact (ok_adler _ D) | exact (ok_dt _ D)].
Qed.

(** deflate's return code is an int ([DAB_AICore.rc4_core]: one of four values) *)
Lemma rc_int_core : forall s flush, - 2 ^ 31 <= snd (deflate_core s flush) < 2 ^ 31.
Proof.
  intros s flush. pose proof (DAB_AICore.rc4_core s flush) as R. unfold DAB_AICore.RC4 in R.
  destruct R as [E|[E|[E|E]]]; rewrite E;
    try unfold Z_BUF_ERROR; try unfold Z_STREAM_ERROR; try unfold Z_OK; try unfold Z_STREAM_END; lia.
Qed.

(** ** One deflate() call from the invariant kept between calls (GzDA/DA_PathBr's [Call]) *)

Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  (** the state deflate() sees: the persistent state with the call's stream fields *)
  Let d0 := DeflateState.set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  Lemma br_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc HZC). Qed.
  Lemma br_DC0 : DC c0 d0.
  Proof. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.
  Lemma br_D0 : dwf d0. Proof. exact (proj1 (proj1 br_DC0)). Qed.
  Lemma br_HIB : Forall (fun b => 0 <= b < 256) (zc_input zc). Proof. exact (proj2 (proj2 (proj2 HZC))). Qed.
  Lemma br_HWS : ds_w_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 HINV))). Qed.
  Lemma br_HHS : ds_hash_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 (proj2 HINV)))). Qed.
  Lemma br_HLBS : ds_lit_bufsize d0 = 16384. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))). Qed.
  Lemma br_P2g : P2g4 c0 d0 d0.
  Proof. split; [split; [exact br_DC0 | reflexivity] | apply PATG4_set_strm; exact (proj1 (proj2 HINV))]. Qed.

  (** deflate keeps [dinv], the kit's [ST] of the call, and the call facts of [dpost_ok] (next_in / avail_in
      against the input, the output accounting, the return code an int) *)
  Theorem deflate_core_dinv :
    dinv (fst (deflate_core d0 flush)) /\ ST c0 d0 (fst (deflate_core d0 flush))
    /\ dpost_ok dwf d0 (fst (deflate_core d0 flush)) (snd (deflate_core d0 flush)).
  Proof.
    pose proof (patg4_core (zc_input zc) flush c0 d0 br_HC0 eq_refl br_D0 HFL HAO eq_refl HIL br_HIB br_HWS br_HHS
                  br_HLBS br_P2g) as [HS P].
    pose proof HS as [HDC HK]. destruct (KV_fields _ _ HK) as (Kw & Kh & Kl & _).
    pose proof (ST_DOK c0 d0 br_HC0 _ HS) as DK.
    split; [|split; [exact HS|]].
    - split; [exact (proj1 HDC)|]. split; [exact P|].
      split; [rewrite Kw; exact br_HWS|]. split; [rewrite Kh; exact br_HHS|]. split; [rewrite Kl; exact br_HLBS|].
      exact (DOK_zstrm _ DK).
    - apply (ST_dpost c0 d0 br_HC0 eq_refl br_D0); [exact HS | exact (rc_int_core d0 flush)].
  Qed.

  (** with K3 ([GzDA.QZ_Core]), deflate keeps [dinvq] *)
  Theorem deflate_core_dinvq : QZ ds -> dinvq (fst (deflate_core d0 flush)).
  Proof.
    intros HQ. split; [exact (proj1 deflate_core_dinv)|].
    exact (QZ_Core.core_QZ_call ds zc flush HINV HQ HZC HFL HIL HAO).
  Qed.
End Call.

(** ** DCORE: GzBInst/GzDeflB's hypothesis at [dinv := dinvq] (GzDA/Br_dpq's [dinvq_core]) *)

Lemma dinvq_core : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  dinvq x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros ds zc flush [HI HQ] HZ HF HL HA. cbv zeta.
  pose proof (deflate_core_dinvq ds zc flush HI HZ HF HL HA HQ) as DQ.
  destruct (deflate_core_dinv ds zc flush HI HZ HF HL HA) as (_ & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact DQ|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1 | exact RC].
Qed.
