(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_AICore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dinvq_zok : forall x, dinvq x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. intros x ((_ & _ & _ & _ & _ & Z) & _). exact Z. Qed.

Lemma dinvq_fld : forall x, dinvq x ->
  ds_sym_end x = 49149 /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Proof.
  intros x (((W & X) & _ & _ & _ & LB & _) & _).
  split; [rewrite (df_symend _ W), LB; reflexivity|].
  split; [exact (df_look _ W)|].
  split; [rewrite (dx_sn _ X); pose proof (dx_nsym _ X); lia|].
  destruct (dx_ma _ X) as [E|E]; rewrite E; lia.
Qed.

Lemma dinvq_live : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status ds <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Proof. intros ds zc flush HI HZ HF HL HA. exact (DAB_AICore.ai_live ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_fin_all_in : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Proof. intros ds zc flush HI HZ HF HL HA. exact (DAB_AICore.ai_fin_all_in ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_no_se : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) <> Z_STREAM_ERROR.
Proof. intros ds zc flush HI HZ HF HL HA. exact (DAB_AICore.ai_no_stream_error ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_rc4 : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_OK \/ rc = Z_STREAM_END.
Proof. intros ds zc flush _ _ _ _ _. exact (DAB_AICore.rc4_core _ flush). Qed.

Lemma dinvq_all_in : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) in
  (rc = Z_OK \/ rc = Z_STREAM_END) -> Z.of_nat (length (cs_out_rev (ds_strm x1))) < zc_avail_out zc ->
  cs_next_in (ds_strm x1) = zlength (zc_input zc).
Proof. intros ds zc flush HI HZ HF HL HA. exact (DAB_AICore.ai_all_in ds zc flush (proj1 HI) HZ HF HL HA). Qed.

Lemma dinvq_buf_error : forall ds zc flush, dinvq ds -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm ds (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Proof. intros ds zc flush HI HZ HF HL HA. exact (DAB_AICore.ai_buf_error ds zc flush (proj1 HI) HZ HF HL HA). Qed.
