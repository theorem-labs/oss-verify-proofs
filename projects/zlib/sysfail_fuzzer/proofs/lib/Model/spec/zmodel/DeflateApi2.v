(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflateApi2 to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/Deflate.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface GzHeader DeflateState Trees DeflateLz Deflate.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.



Definition deflateGetDictionary_m (s : deflate_state) : Z * list Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, [])
  else
    let len := Z.min (ds_strstart s + ds_lookahead s) (ds_w_size s) in
    (Z_OK, arr_slice (ds_window s) (ds_strstart s + ds_lookahead s - len) len).



Definition deflatePending_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else (Z_OK, ds_pending s, ds_bi_valid s).



Definition deflatePending14_m (s : deflate_state) : Z * Z * Z :=
  if deflateStateCheck s then (Z_STREAM_ERROR, 0, 0)
  else if negb (wrap32 (ds_pending s) =? ds_pending s) then (Z_BUF_ERROR, 4294967295, ds_bi_valid s)
  else (Z_OK, ds_pending s, ds_bi_valid s).

Lemma deflatePending_m_14 : forall s, 0 <= ds_pending s < 2^32 -> deflatePending_m s = deflatePending14_m s.
Proof.
  intros s P. unfold deflatePending_m, deflatePending14_m.
  destruct (deflateStateCheck s); [reflexivity|].
  rewrite wrap32_mod, (Z.mod_small (ds_pending s)) by lia. rewrite Z.eqb_refl. reflexivity.
Qed.



Lemma cfg_eta : forall l, configuration_table l =
  (fst (fst (fst (configuration_table l))), snd (fst (fst (configuration_table l))),
   snd (fst (configuration_table l)), snd (configuration_table l)).
Proof. intros l. destruct (configuration_table l) as [[[a b] c] d]. reflexivity. Qed.



Definition deflateTune_m (s : deflate_state) (good lazy nice chain : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else
    let s := set_good_match s (wrap32 good) in
    let s := set_max_lazy_match s (wrap32 lazy) in
    let s := set_nice_match s nice in
    let s := set_max_chain_length s (wrap32 chain) in
    (s, Z_OK).



Fixpoint deflatePrime_loop (fuel : nat) (s : deflate_state) (bits value : Z) : deflate_state :=
  match fuel with
  | O => s
  | S f =>
      let put := if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s in
      let s := set_bi_buf s (Z.lor (ds_bi_buf s)
                                   (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) (ds_bi_valid s)))) in
      let s := set_bi_valid s (ds_bi_valid s + put) in
      let s := tr_flush_bits s in
      if bits - put =? 0 then s else deflatePrime_loop f s (bits - put) (Z.shiftr value put)
  end.



Definition deflatePrime_m (s : deflate_state) (bits value : Z) : deflate_state * Z :=
  if deflateStateCheck s then (s, Z_STREAM_ERROR)
  else if (bits <? 0) || (16 <? bits) || (ds_lit_bufsize s <? ds_pending_out s + Z.shiftr (Buf_size + 7) 3)
  then (s, Z_BUF_ERROR)
  else (deflatePrime_loop 20%nat s bits value, Z_OK).

 
Definition deflateReset_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateReset (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).

Definition deflateResetKeep_m (s : deflate_state) (zc : ZCall) : deflate_state * ZRet :=
  let '(s, rc) := deflateResetKeep (set_strm s (cstrm_of_call zc)) in
  (s, zret_of_cs (ds_strm s) rc).



Definition deflateSetHeader_m (s : deflate_state) (hid : Z) : deflate_state * Z :=
  if deflateStateCheck s || negb (ds_wrap s =? 2) then (s, Z_STREAM_ERROR)
  else (set_gzhead s hid, Z_OK).



Fixpoint zstrlen (l : list Z) : nat :=
  match l with [] => O | c :: r => if c =? 0 then O else S (zstrlen r) end.



Definition gz_strlen1 (o : option (list Z)) : Z :=
  match o with
  | Some l => Z.of_nat (zstrlen l) + 1
  | None => 0
  end.



Definition SAT64 : Z := 18446744073709551615.
Definition sat_add64 (b k : Z) : Z := if Z.ltb (wrap64 (b + k)) b then SAT64 else wrap64 (b + k).
Definition sat_bound64 (sourceLen v : Z) : Z := if Z.ltb (wrap64 v) sourceLen then SAT64 else wrap64 v.

Definition deflateBound_gm (gzh : gz_header) (s : deflate_state) (sourceLen : Z) : Z :=
  let fixedlen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 3 + Z.shiftr sourceLen 8 + Z.shiftr sourceLen 9 + 4) in
  let storelen :=
    sat_bound64 sourceLen (sourceLen + Z.shiftr sourceLen 5 + Z.shiftr sourceLen 7 + Z.shiftr sourceLen 11 + 7) in
  if deflateStateCheck s then sat_add64 (if Z.ltb storelen fixedlen then fixedlen else storelen) 18
  else
    let w := Z.abs (ds_wrap s) in
    let wraplen :=
      if Z.eqb w 0 then 0
      else if Z.eqb w 1 then 6 + (if negb (Z.eqb (ds_strstart s) 0) then 4 else 0)
      else if Z.eqb w 2 then
        if ds_gzhead s =? 0 then 18
        else 18 + (match gzh_extra gzh with Some _ => wrap32 (2 + wrap32 (gzh_extra_len gzh)) | None => 0 end)
                + gz_strlen1 (gzh_name gzh) + gz_strlen1 (gzh_comment gzh)
                + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
      else 18 in
    if negb (Z.eqb (ds_w_bits s) 15) || negb (Z.eqb (ds_hash_bits s) (8 + 7)) then
      sat_add64 (if Z.leb (ds_w_bits s) (ds_hash_bits s) && negb (Z.eqb (ds_level s) 0)
                 then fixedlen else storelen) wraplen
    else
      sat_bound64 sourceLen
        (sourceLen + Z.shiftr sourceLen 12 + Z.shiftr sourceLen 14 + Z.shiftr sourceLen 25 + 13 - 6 + wraplen).



Lemma compressBound_m_sat : forall n, 0 <= n < 2^63 ->
  compressBound_m n = sat_bound64 n (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13).
Proof.
  intros n N. unfold compressBound_m, sat_bound64. rewrite wrap64_mod.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (A : 0 <= n / 2^12 < 2^52) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  assert (B : 0 <= n / 2^14 < 2^50) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  assert (C : 0 <= n / 2^25 < 2^39) by (split; [apply Z.div_pos| apply Z.div_lt_upper_bound]; lia).
  rewrite Z.mod_small by lia.
  match goal with |- _ = (if Z.ltb ?a ?b then _ else _) => destruct (Z.ltb_spec a b); [lia| reflexivity] end.
Qed.



Section WithHooks.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition deflateCopy_m (s : deflate_state) : SM St (option deflate_state * Z) :=
    if deflateStateCheck s then sret (None, Z_STREAM_ERROR)
    else
      do r0 <- zalloc hooks 1 SIZEOF_deflate_state ;
      match r0 with
      | None => sret (None, Z_MEM_ERROR)
      | Some (b0, _) =>
          do rw <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rp <- zalloc hooks (wrap32 (ds_w_size s)) 2 ;
          do rh <- zalloc hooks (wrap32 (ds_hash_size s)) 2 ;
          do rb <- zalloc hooks (wrap32 (ds_lit_bufsize s)) LIT_BUFS ;
          match rw, rp, rh, rb with
          | Some (bw, _), Some (bp, _), Some (bh, _), Some (bb, _) =>
              let d := set_self_blk s b0 in
              let d := set_window_blk d (Some bw) in
              let d := set_prev_blk d (Some bp) in
              let d := set_head_blk d (Some bh) in
              let d := set_pending_buf_blk d (Some bb) in
              sret (Some d, Z_OK)
          | _, _, _, _ =>
              try_free hooks (option_map fst rb) ;;
              try_free hooks (option_map fst rh) ;;
              try_free hooks (option_map fst rp) ;;
              try_free hooks (option_map fst rw) ;;
              zfree hooks b0 ;;
              sret (None, Z_MEM_ERROR)
          end
      end.
End WithHooks.
