(* GzUW.UW_Br_dinvq (U-B2 row 16 path cone, learnings-courier, 2026-10-22): the tail of plain GzDA/Br_dpq (origin
   99cedb3c8c), the instance's facts at [dinvq] in DSpecsI's shapes, with U imports.  Split from Br_dpq because these need
   no K2 (row 6), unlike Br_dpq's ParamsQ section. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  DeflateOverlay FillWinModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeL1 RefDeflSafeI3 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Path4 UW_DA_PathBr UW_Br_qz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The instance's other facts at [dinvq], in [GzW.DSpecsI]'s shapes (its [dinv_st] .. [dinv_core], and
    [DA_PathBr.dinv_reset]), so that its switch from [dinv] to [dinvq] changes names only *)

Lemma dinvq_st : forall x, dinvq x -> ds_status x = 57 \/ ds_status x = 113 \/ ds_status x = 666.
Proof. intros x ((_ & P & _) & _). exact (PATG4_st x P). Qed.

Lemma dinvq_ok : forall x, dinvq x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Proof.
  intros x (((W & _) & _ & WS & HS & _) & _).
  split; [exact (df_status _ W)|]. split; [exact (df_wrap _ W)|]. split; [exact (df_level _ W)|]. split; assumption.
Qed.

Lemma dinvq_zok : forall x, dinvq x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & _ & _ & _ & Z) & _). exact Z. Qed.

Lemma dinvq_path : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  defl_pathg4 (zc_input zc) flush (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)
              (DeflateState.set_strm ds (cstrm_of_call zc)).
Proof. intros ds zc flush HI HZ HF HL HA. exact (defl_pathg4_intro ds zc flush (proj1 HI) HZ HF HL HA). Qed.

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
  pose proof (deflate_core_dinvq ds zc flush HI HQ HZ HF HL HA) as DQ.
  destruct (deflate_core_dinv ds zc flush HI HZ HF HL HA) as (_ & _ & DP).
  unfold dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & N1 & N2 & O1 & A1 & _ & RC & _).
  change (ds_strm (DeflateState.set_strm ds (cstrm_of_call zc))) with (cstrm_of_call zc) in N1, N2, O1.
  change (cs_input (cstrm_of_call zc)) with (arr_of_list (zc_input zc)) in N1, N2.
  change (cs_out_rev (cstrm_of_call zc)) with (@nil Z) in O1.
  change (cs_avail_out (cstrm_of_call zc)) with (zc_avail_out zc) in O1.
  rewrite arr_len_of_list in N1, N2. cbn [length Z.of_nat] in O1.
  split; [exact DQ|]. split; [exact N1|]. split; [exact N2|]. split; [lia|]. split; [exact A1 | exact RC].
Qed.

Lemma dinvq_reset_q : forall ds, dinvq ds -> dinvq (fst (deflateReset ds)).
Proof. intros ds [HI _]. exact (dinvq_reset ds HI). Qed.
