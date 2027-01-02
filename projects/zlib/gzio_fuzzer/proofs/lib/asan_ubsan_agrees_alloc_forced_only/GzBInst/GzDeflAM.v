(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require DAB_Dinvq DAB_DCore DAB_DPath DAB_DLsf DAB_Q2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma m_dzok : forall x, dinvq x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Proof. exact DAB_Dinvq.dinvq_zok. Qed.

Lemma m_dfld : forall x, dinvq x ->
  ds_sym_end x = 49149 /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Proof. exact DAB_Dinvq.dinvq_fld. Qed.

Lemma m_dcore : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  dinvq x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof. exact DAB_DCore.dinvq_core. Qed.

Lemma m_dlive : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status x <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Proof. exact DAB_Dinvq.dinvq_live. Qed.

Lemma m_dfin : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status x <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Proof. exact DAB_Dinvq.dinvq_fin_all_in. Qed.

Lemma m_drc : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status x <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR.
Proof.
  intros x zc flush HI HZ HF HL HA HS.
  pose proof (DAB_Dinvq.dinvq_no_se x zc flush HI HZ HF HL HA HS) as NSE.
  destruct (DAB_Dinvq.dinvq_rc4 x zc flush HI HZ HF HL HA) as [E|[E|[E|E]]].
  - right; right; exact E.
  - contradiction.
  - left; exact E.
  - right; left; exact E.
Qed.

Lemma m_dall : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  (snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
   \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END) ->
  Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)))))
    < zc_avail_out zc ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Proof. exact DAB_Dinvq.dinvq_all_in. Qed.

Lemma m_dbuf : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status x <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Proof. exact DAB_Dinvq.dinvq_buf_error. Qed.

Lemma m_dpath : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  defl_pathgA4 (zc_input zc) flush (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)
               (DeflateState.set_strm x (cstrm_of_call zc)).
Proof. intros x zc flush HI. exact (DAB_DPath.dpath_A4 x zc flush (proj1 HI)). Qed.

Lemma m_dlsf : forall x zc flush, dinvq x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  DAB_Q2.slow_walk (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))
  = DAB_Q2.slow_walk (DeflateState.set_strm x (cstrm_of_call zc)).
Proof. exact DAB_DLsf.dinvq_lsf. Qed.
