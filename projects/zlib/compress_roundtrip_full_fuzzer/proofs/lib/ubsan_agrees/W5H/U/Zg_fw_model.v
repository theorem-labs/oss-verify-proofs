(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(** * W5H.U.Zg_fw_model — the wrap-2 (W5G) twin of W5V.U.Zg_fw_model on the UBSan round-trip image: only the items W5G's change reaches (               ); statements AND proofs from live                     (model only; the U statements are the plain ones) (                  ,          ).  NEW. *)

(* W5V (                  , the UBSan bridge): copy of                     md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_fw_model.v, source md5                                  *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition rbn_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := ds_strm s in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  let st2 := if ds_wrap s =? 1 then cset_adler st1 (adler32_upd (cs_adler st) l)
             else if ds_wrap s =? 2 then cset_adler st1 (crc32_upd (cs_adler st) l) else st1 in
  cset_total_in (cset_next_in st2 (cs_next_in st + n)) (wrap64 (cs_total_in st + n)).

Lemma read_buf_eqn_any : forall s off more n, n = rb_len s more -> 0 < n ->
  read_buf s (RB_window off) more
  = (set_strm (set_window s (arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)))
              (rbn_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof.
  intros s off more n En Pn. unfold read_buf, rbn_strm. unfold rb_len in En. cbv zeta. rewrite <- En.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  dsred. destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity.
Qed.

Lemma read_buf_eqn : forall s off more n, n = rb_len s more -> 0 < n -> ds_wrap s <> 2 ->
  read_buf s (RB_window off) more
  = (set_strm (set_window s (arr_upd (ds_window s) off (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)))
              (rbn_strm s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n), n).
Proof. intros s off more n En Pn _. apply read_buf_eqn_any; assumption. Qed.

Lemma fwB_gn_any : forall s1 more n, cs_avail_in (ds_strm s1) <> 0 -> n = rb_len s1 more -> 0 < n ->
  fwB s1 more
  = fw_insert (set_lookahead
      (set_strm (set_window s1 (arr_upd (ds_window s1) (ds_strstart s1 + ds_lookahead s1) (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n)))
                (rbn_strm s1 (arr_slice (cs_input (ds_strm s1)) (cs_next_in (ds_strm s1)) n) n))
      (ds_lookahead s1 + n)).
Proof.
  intros s1 more n A En Pn. rewrite (fwB_pos s1 more A). rewrite (read_buf_eqn_any s1 _ more n En Pn). cbn [fst snd]. dsred. reflexivity.
Qed.

Definition rbn_adler (s : deflate_state) (l : list Z) : Z :=
  if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) l
  else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) l else cs_adler (ds_strm s).

Lemma rbn_cells : forall L s l n p1 p2 p3 resv,
  zs_call_cells L (rbn_strm s l n) p1 p2 p3 resv =
  [C8 (Z_to_bv 64 (dl_NI L + (cs_next_in (ds_strm s) + n))); C4 (Z_to_bv 64 (cs_avail_in (ds_strm s) - n)); CB 4 p1;
   C8 (Z_to_bv 64 (wrap64 (cs_total_in (ds_strm s) + n)));
   C8 (Z_to_bv 64 (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm s))))); C4 (Z_to_bv 64 (cs_avail_out (ds_strm s))); CB 4 p2;
   C8 (Z_to_bv 64 (cs_total_out (ds_strm s)));
   C8 (Z_to_bv 64 (msg_ptr (cs_msg (ds_strm s)))); C8 (Z_to_bv 64 (dl_As L)); C8 (Z_to_bv 64 Z_ZCALLOC); C8 (Z_to_bv 64 Z_ZCFREE); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (cs_data_type (ds_strm s))); CB 4 p3; C8 (Z_to_bv 64 (rbn_adler s l)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, rbn_strm, rbn_adler. destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)]; reflexivity.
Qed.

