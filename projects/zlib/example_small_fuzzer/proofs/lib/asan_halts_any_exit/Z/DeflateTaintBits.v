(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintBits.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 1088 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintBits () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel3INV00C47Corelib4Init5Logic8eq_ind_rK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_headI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModel3shmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<FillWinModelCslide_hash_loop_getK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel5iv_hlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel8iv_hsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel8iv_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_prevC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz:slide_hashC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel5iv_plC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9put_shortC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8put_byteC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel@INV_set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel>INV_set_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits=INV_put_shortC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits<INV_put_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees8bi_flushI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel3REL00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits<rel_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits:rel_bi_bufC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits2BxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel@rel_set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?DeflateTaintRel>rel_set_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits=put_short_relC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBitsAput_short_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits<put_byte_relC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits@put_byte_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits?bi_buf_put_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBitsAbi_valid_put_byteC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits;rel_Bx_sameC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z@DeflateTaintBits@bi_flush_pendingI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9bi_windup".

Module DeflateTaintLz.



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma land_wmask v : 0 <= Z.land v 32767 <= 32767.
Proof. apply land_mask_range. lia. Qed.

Lemma update_hash_rel W C B bnd ms pm s1 s2 h c : REL W C B bnd ms pm s1 s2 -> update_hash s2 h c = update_hash s1 h c.
Proof. intros R. unfold update_hash. rel_fields R. reflexivity. Qed.

Lemma update_hash_range15 s h c : INV s -> 0 <= update_hash s h c < 32768.
Proof. intros I. unfold update_hash. rewrite (iv_hmask s I). pose proof (land_mask_range (Z.lxor (wrap32 (Z.shiftl h (ds_hash_shift s))) c) 32767). lia. Qed.

Lemma cv_mono (C C' : Z -> Prop) bnd bnd' v : cv C bnd v -> (forall p, C p -> C' p) -> bnd <= bnd' -> cv C' bnd' v.
Proof. intros [A Bq] HC Hb. split; [exact A|]. destruct Bq as [Bq|[B1 B2]]; [left; exact Bq|right; split; [lia|apply HC; exact B2]]. Qed.



Lemma INV_insert_string s str : INV s -> INV (fst (insert_string s str)).
Proof.
  intros I. unfold insert_string. cbn [fst].
  pose proof (update_hash_range15 s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) I) as Hh.
  set (h := update_hash s _ _) in *. clearbody h.
  destruct I; constructor; dsr; try assumption; try (rewrite ?arr_len_set; assumption).
Qed.

Lemma insert_string_rel W C B bnd ms pm s1 s2 str :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  0 <= str <= bnd -> str < 65536 -> W (str + 2) -> str + 2 < 65536 ->
  snd (insert_string s1 str) = snd (insert_string s2 str)
  /\ REL W (fun p => C p \/ p = Z.land str 32767) B bnd ms pm (fst (insert_string s1 str)) (fst (insert_string s2 str))
  /\ cv C bnd (snd (insert_string s1 str)).
Proof.
  intros R I1 I2 Hs H16 Hw Hw2. unfold insert_string. cbn [fst snd]. dsr.
  assert (EW : arr_get (ds_window s2) (str + (MIN_MATCH - 1)) = arr_get (ds_window s1) (str + (MIN_MATCH - 1))).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [rewrite (iv_wl s1 I1); unfold MIN_MATCH; lia | unfold MIN_MATCH; replace (str + (3 - 1)) with (str + 2) by lia; exact Hw]. }
  rewrite EW. rewrite (update_hash_rel _ _ _ _ _ _ _ _ _ _ R). rel_fields R.
  set (h := update_hash s1 (ds_ins_h s1) _).
  assert (Hh : 0 <= h < 32768) by (unfold h; apply update_hash_range15; exact I1).
  dsr.
  assert (EH : arr_get (ds_head s2) h = arr_get (ds_head s1) h).
  { symmetry. apply (aeq_get _ _ _ _ (r_head _ _ _ _ _ _ _ _ R)); [rewrite (iv_hl s1 I1); lia | exact I]. }
  rewrite EH. set (mh := arr_get (ds_head s1) h). rewrite (iv_wmask s1 I1).
  split; [reflexivity|].
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  assert (CVmh : cv C bnd mh) by (unfold mh; apply CH; exact Hh).
  refine (conj _ CVmh).
  assert (CVW : forall v, cv C bnd v -> cv (fun p => C p \/ p = Z.land str 32767) bnd v) by (intros v Hv; eapply cv_mono; [exact Hv|intros; left; assumption|lia]).
  eapply rel_set_head.
  - eapply rel_set_prev; [apply rel_set_ins_h; exact R | exact (aeq_set C _ _ (Z.land str 32767) mh (r_prev _ _ _ _ _ _ _ _ R)) |].
    split; dsr.
    + intros h' Hh'. apply CVW. apply CH. exact Hh'.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (iv_pl s1 I1).
        destruct ((Z.land str 32767 =? p) && _); apply CVW; assumption.
      * pose proof (land_wmask str). split; [lia|]. rewrite arr_get_set_same by (rewrite (iv_pl s1 I1); lia). apply CVW. exact CVmh.
  - eapply aeq_mono; [apply aeq_set; exact (r_head _ _ _ _ _ _ _ _ R)|]. intros; left; exact I.
  - dsr. exact (aeq_set C _ _ (Z.land str 32767) mh (r_prev _ _ _ _ _ _ _ _ R)).
  - split; dsr.
    + intros h' Hh'. rewrite arr_get_set. unfold arr_inb. rewrite (iv_hl s1 I1).
      destruct ((h =? h') && _); [|apply CVW; apply CH; exact Hh'].
      unfold cv. rewrite wrap16_id by lia. pose proof (land_wmask str). split; [lia|]. right. split; [lia|]. right. reflexivity.
    + intros p [Cp| ->].
      * destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite arr_get_set. unfold arr_inb. rewrite (iv_pl s1 I1).
        destruct ((Z.land str 32767 =? p) && _); apply CVW; assumption.
      * pose proof (land_wmask str). split; [lia|]. rewrite arr_get_set_same by (rewrite (iv_pl s1 I1); lia). apply CVW. exact CVmh.
Qed.



Lemma clear_hash_get s h : INV s ->
  arr_get (ds_head (clear_hash s)) h = if (0 <=? h) && (h <? 32768) then 0 else arr_get (ds_head s) h.
Proof.
  intros I. unfold clear_hash. dsr. rewrite (iv_hsize s I). rewrite arr_get_fill, arr_get_set. unfold arr_inb. rewrite arr_len_set, (iv_hl s I). unfold NIL.
  destruct (Z.leb_spec 0 h), (Z.ltb_spec h (0 + Z.max 0 (32768 - 1))), (Z.ltb_spec h 32768), (Z.eqb_spec (32768 - 1) h), (Z.leb_spec 0 (32768-1)), (Z.ltb_spec (32768-1) 32768); cbn [andb]; try reflexivity; lia.
Qed.
Lemma INV_clear_hash s : INV s -> INV (clear_hash s).
Proof.
  intros I. pose proof (clear_hash_get s) as G. unfold clear_hash in *. dsr. rewrite (iv_hsize s I) in *.
  pose proof (arr_len_fill (arr_set (ds_head s) (32768 - 1) NIL) 0 (32768 - 1) 0) as L. rewrite arr_len_set, (iv_hl s I) in L.
  set (a := arr_fill _ 0 (32768 - 1) 0) in *. clearbody a.
  destruct I; constructor; dsr; try assumption.
Qed.
Lemma clear_hash_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> REL W C B bnd ms pm (clear_hash s1) (clear_hash s2).
Proof.
  intros R I1 I2. pose proof (clear_hash_get s1) as G1. unfold clear_hash in *. dsr. rel_fields R. rewrite (iv_hsize s1 I1) in *.
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  pose proof (aeq_fill _ _ _ 0 (32768 - 1) 0 (aeq_set_keep _ _ _ (32768 - 1) NIL (r_head _ _ _ _ _ _ _ _ R))) as AH.
  set (a1 := arr_fill (arr_set (ds_head s1) (32768 - 1) NIL) 0 (32768 - 1) 0) in *. clearbody a1.
  set (a2 := arr_fill (arr_set (ds_head s2) (32768 - 1) NIL) 0 (32768 - 1) 0) in *. clearbody a2.
  assert (E : forall s x y, set_head (set_head s x) y = set_head s y) by (intros; reflexivity). rewrite !E.
  eapply rel_set_head; [exact R | eapply aeq_mono; [exact AH|intros; left; exact I] | dsr; exact (r_prev _ _ _ _ _ _ _ _ R) |].
  split; dsr; [|exact CP]. intros h Hh. rewrite (G1 h I1). replace ((0 <=? h) && (h <? 32768)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  split; [lia|left; reflexivity].
Qed.



Lemma nth_range (l : list Z) k d : (forall x, In x l -> 0 <= x < 256) -> 0 <= d < 256 -> 0 <= nth k l d < 256.
Proof. intros H Hd. destruct (nth_in_or_default k l d) as [I| ->]; [apply H; exact I|exact Hd]. Qed.

Lemma read_buf_len s dst n : 0 <= n -> 0 <= cs_avail_in (ds_strm s) ->
  0 <= snd (read_buf s dst n) <= n /\ snd (read_buf s dst n) <= cs_avail_in (ds_strm s)
  /\ cs_avail_in (ds_strm (fst (read_buf s dst n))) = cs_avail_in (ds_strm s) - snd (read_buf s dst n).
Proof.
  intros Hn Ha. unfold read_buf, cs_emit. cbv zeta.
  set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
  assert (Hl : 0 <= len <= n /\ len <= cs_avail_in (ds_strm s)) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  destruct (Z.eqb_spec len 0); [cbn [fst snd]; lia|].
  destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; dsr; lia.
Qed.

Lemma INV_read_buf s dst n : INV s -> 0 <= n -> INV (fst (read_buf s dst n)).
Proof.
  intros I Hn. pose proof (read_buf_len s dst n Hn (iv_ain s I)) as (L1 & L2 & L3).
  revert L1 L2 L3. unfold read_buf, cs_emit. cbv zeta.
  set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
  destruct (Z.eqb_spec len 0); [cbn [fst snd]; intros; exact I|].
  set (bytes := arr_slice _ _ len).
  destruct dst; dsr; destruct (ds_wrap s =? 1); [|destruct (ds_wrap s =? 2)| |destruct (ds_wrap s =? 2)]; dsr; intros L1 L2 L3;
  destruct I; constructor; dsr; try assumption; try (rewrite ?arr_len_upd; assumption); try lia.
Qed.

Lemma read_buf_window_rel W C B bnd ms pm s1 s2 off n :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> 0 <= n ->
  let r1 := read_buf s1 (RB_window off) n in let r2 := read_buf s2 (RB_window off) n in
  snd r1 = snd r2 /\ ds_strm (fst r1) = ds_strm (fst r2)
  /\ REL (fun i => W i \/ off <= i < off + snd r1) C B bnd ms pm (fst r1) (fst r2).
Proof.
  intros R I1 Hn. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  unfold read_buf, cs_emit. cbv zeta. dsr. rel_fields R.
  set (len := if n <? cs_avail_in (ds_strm s1) then n else cs_avail_in (ds_strm s1)).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - cbn [fst snd]. split; [reflexivity|]. split; [rel_fields R; reflexivity|].
    eapply rel_weaken; [exact R| intros i [Hi|Hi]; [exact Hi|lia] | auto | lia].
  - cbn [fst snd]. dsr. set (bytes := arr_slice _ _ len).
    pose proof (iv_ain s1 I1) as AIN.
    assert (Hlen : 0 <= len <= n) by (unfold len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s1))); lia).
    split; [reflexivity|]. split; [reflexivity|].
    assert (BL : zlength bytes = len) by (unfold bytes; rewrite arr_slice_length; lia).
    set (st' := cset_total_in _ _). clearbody st'.
    apply rel_set_strm. eapply rel_set_window; [exact R|].
    eapply aeq_mono; [apply aeq_upd; exact (r_win _ _ _ _ _ _ _ _ R)|]. intros i [Hi|Hi]; [left; exact Hi|right; rewrite BL; exact Hi].
Qed.



Lemma shm_eq v : 0 <= v < 65536 -> shm 32768 v = (if 32768 <=? v then v - 32768 else 0).
Proof. intros Hv. unfold shm, NIL. destruct (Z.leb_spec 32768 v); rewrite wrap16_id by lia; reflexivity. Qed.

Lemma land_sub_wsize v : 32768 <= v < 65536 -> Z.land (v - 32768) 32767 = Z.land v 32767.
Proof.
  intros Hv. change 32767 with (Z.ones 15). rewrite !Z.land_ones by lia. change (2 ^ 15) with 32768.
  replace v with ((v - 32768) + 1 * 32768) at 2 by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma cv_shm C bnd v : cv C bnd v -> cv C (bnd - 32768) (shm 32768 v).
Proof.
  intros [A Bq]. rewrite shm_eq by exact A. destruct (Z.leb_spec 32768 v).
  - split; [lia|]. destruct Bq as [->|[B1 B2]]; [lia|]. right. split; [lia|]. rewrite land_sub_wsize by lia. exact B2.
  - split; [lia|]. left. reflexivity.
Qed.


Lemma slide_hash_get_head s i : INV s ->
  arr_get (ds_head (slide_hash s)) i = if (0 <=? i) && (i <? 32768) then shm 32768 (arr_get (ds_head s) i) else arr_get (ds_head s) i.
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p'2g0000g001TS10g0022f1O1g003OS11Q10g003mg004KS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g0050O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S13Q10g005US14Q10g005oS15Q10g007ES16g008fS17g009FS18f3O1O1g00:gS19f3O1Q18f3O1f0O4f2O3g00<CS1:Q10g00<cS1;g00=AS1<g00=^S1=f2O2g00><S1>f2Q13O2O2g00>YS1?Q13Q15Q10Q19f3O1f2O3S1@O2Q1@n0100000020000S1AO3i201zpB0120Q11Q10Q13Q10Q14Q10Q15Q10Q16Q17f0O1Q19f3O1f0Q13O4f2O3Q1AO3pB0120g00@1Q17Q13O1S1BQ19f2O1Q13f1Q13g00AYS1CQ10g00B3Q1BO1O2Q11Q10Q13Q10g00BSS1DQ13f0O2pB0120g00Bog00COS1EO1g00D;Q1EO1g00D[Q10O1g00E9Q10O1g00EWg00F;S1FQ10O1g00Ffg00GES1GQ1Gg00GeS1Hg00HEQ10g00I0Q10Q13O2S1Ig00ISQ1IO4g00J:O7g00JZQ1FQ10O1Q1HO2g00K<f0f2Q1CQ1:g00KnS1JO2Q14Q1:g00LNf0f2O2Q1JO3dg00M:Q10Q1=f1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123Q1DQ13Q13O2f0i247__arithpB2124g00MYQ10Q19f2O1O2g00Nof2f0O2O6O7Q18f2O1g00PLf2f0O2O6g00QlS1Kf2O1g00SJf2f0O2O6Q14Q10Q15Q10Q19g00Tjg00VGf2Q16Q17Q18f2O1O1Q19f2O1Q18f2O1Q1Kf2O1O4O2S1LQ16Q17Q1Kf2O1O1g00WdQ1LO1Q1Kf2O1Q1Kf2O1O4O2O1f1O3Q1:Q10Q1;Q1<Q1=f1O2Q1>f1Q13O2O2Q1?Q13Q15Q10Q19f2O1f1O3S1MO2Q1Mn0100000020000S1NO3S1OeQ1OeQ14Q10Q15Q10Q19g00Y@f2O1O1f1O3Q1NO3ei251IpB0125i261ipB0126i271spB0127o").
Qed.
Lemma slide_hash_get_prev s i : INV s ->
  arr_get (ds_prev (slide_hash s)) i = if (0 <=? i) && (i <? 32768) then shm 32768 (arr_get (ds_prev s) i) else arr_get (ds_prev s) i.
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p'2g0000g001TS10g0022f1O1g003OS11Q10g003mg004KS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g0050O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S13Q10g005US14Q10g005oS15Q10g007ES16g008fS17f0O1g00WdS18f3O1f0f0O4f2O3g00<CS19Q10g00<cS1:g00=AS1;g00=^S1<f2O2g00><S1=f2Q13O2O2g00>YS1>Q13Q15Q10Q18f3O1f2O3S1?O2Q1?n0100000020000O3i201zpB0120g00@1Q17Q13O1S1@Q18f2O1Q13f1Q13g00AYS1AQ10g00B3Q1@O1O2Q11Q10Q13Q10g00BSS1BQ13f0O2pB0120g00Bog00COS1CO1g00D;Q1CO1g00D[Q10O1g00E9Q10O1g00EWg00F;S1DQ10O1g00Ffg00GES1EQ1Eg00GeS1Fg00HEQ10g00I0Q10Q13O2S1Gg00ISQ1GO4g00J:O7g00JZQ1DQ10O1Q1FO2g00K<f0f2Q1AQ19g00KnS1HO2Q14Q19g00LNf0f2O2Q1HO3dg00M:Q10Q1<f1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123Q1BQ13Q13O2f0i247__arithpB2124g00MYQ10Q18f2O1O2g00Z\f2f0O2O6O7g00QlS1If2O1g00SJf2f0O2O6Q14Q10Q15Q10Q18g00Tjg00VGf2Q16Q17g009FS1Jf2O1O1g00:gf2O1Q1Jf2O1Q1If2O1O4O2S1KQ16Q17Q1If2O1O1Q18Q1KO1Q1If2O1Q1If2O1O4O2O1f1O3Q19Q10Q1:Q1;Q1<f1O2Q1=f1Q13O2O2Q1>Q13Q15Q10Q18f2O1f1O3S1LO2Q1Ln0100000020000S1MO3S1NeQ1NeQ14Q10Q15Q10Q18g00Y@f2O1O1f1O3Q1MO3ei251IpB0125i261ipB0126i271spB0127o").
Qed.

Lemma INV_slide_hash s : INV s -> INV (slide_hash s).
Proof.
  intros I. pose proof (fun i => slide_hash_get_head s i I) as GH. pose proof (fun i => slide_hash_get_prev s i I) as GP.
  unfold slide_hash in *. dsr. rewrite (iv_wsize s I), (iv_hsize s I) in *.
  pose proof (slide_hash_loop_len (Z.to_nat 32768) (ds_head s) 32768 32768) as LH.
  pose proof (slide_hash_loop_len (Z.to_nat 32768) (ds_prev s) 32768 32768) as LP.
  set (H' := slide_hash_loop (Z.to_nat 32768) (ds_head s) 32768 32768) in *. clearbody H'.
  set (P' := slide_hash_loop (Z.to_nat 32768) (ds_prev s) 32768 32768) in *. clearbody P'.
  destruct I; constructor; dsr; try assumption; try (rewrite ?LH, ?LP; assumption).
Qed.

Lemma slide_hash_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> REL W C B (bnd - 32768) ms pm (slide_hash s1) (slide_hash s2).
Proof.
  intros R I1 I2. pose proof (fun i => slide_hash_get_head s1 i I1) as GH1. pose proof (fun i => slide_hash_get_prev s1 i I1) as GP1.
  unfold slide_hash in *. dsr. rel_fields R. rewrite (iv_wsize s1 I1), (iv_hsize s1 I1) in *.
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP].
  pose proof (aeq_slide _ _ _ 32768 32768 (r_head _ _ _ _ _ _ _ _ R) ltac:(rewrite (iv_hl s1 I1); reflexivity) ltac:(lia)) as AH.
  pose proof (aeq_slide _ _ _ 32768 32768 (r_prev _ _ _ _ _ _ _ _ R) ltac:(rewrite (iv_pl s1 I1); reflexivity) ltac:(lia)) as AP.
  
  set (H1' := slide_hash_loop (Z.to_nat 32768) (ds_head s1) 32768 32768) in *. clearbody H1'.
  set (H2' := slide_hash_loop (Z.to_nat 32768) (ds_head s2) 32768 32768) in *. clearbody H2'.
  set (P1' := slide_hash_loop (Z.to_nat 32768) (ds_prev s1) 32768 32768) in *. clearbody P1'.
  set (P2' := slide_hash_loop (Z.to_nat 32768) (ds_prev s2) 32768 32768) in *. clearbody P2'.
  assert (CHh : forall h, 0 <= h < 32768 -> cv C (bnd - 32768) (arr_get H1' h)).
  { intros h Hh. rewrite (GH1 h). replace ((0 <=? h) && (h <? 32768)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cv_shm. apply CH. exact Hh. }
  assert (CPp : forall p, C p -> 0 <= p < 32768 /\ cv C (bnd - 32768) (arr_get P1' p)).
  { intros p Cp. destruct (CP p Cp) as [Rp CVp]. split; [exact Rp|]. rewrite (GP1 p).
    replace ((0 <=? p) && (p <? 32768)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    apply cv_shm. exact CVp. }
  eapply rel_set_prev; [eapply rel_set_head; [exact R | exact AH | dsr; exact (r_prev _ _ _ _ _ _ _ _ R) | ] | exact AP | ].
  - split; dsr; [|exact CP]. intros h Hh. eapply cv_mono; [apply CHh; exact Hh|auto|lia].
  - split; dsr; [exact CHh|exact CPp].
Qed.



Lemma fill_window_insert_step f s str :
  fill_window_insert (S f) s str =
  if negb (ds_insert s =? 0) then
    let s' := set_insert (fst (insert_string s str)) (ds_insert (fst (insert_string s str)) - 1) in
    if ds_lookahead s' + ds_insert s' <? MIN_MATCH then s' else fill_window_insert f s' (str + 1)
  else s.
Proof. reflexivity. Qed.

Lemma INV_fill_window_insert : forall f s str, INV s -> INV (fill_window_insert f s str).
Proof.
  induction f as [|f IH]; intros s str I; [exact I|]. rewrite fill_window_insert_step.
  destruct (Z.eqb_spec (ds_insert s) 0) as [Z0|NZ]; cbn [negb]; [exact I|].
  pose proof (INV_insert_string s str I) as I'. pose proof (iv_ins _ I') as II.
  assert (Ei : ds_insert (fst (insert_string s str)) = ds_insert s) by (unfold insert_string; dsr; reflexivity).
  set (s' := fst (insert_string s str)) in *. clearbody s'.
  pose proof (INV_set_insert s' (ds_insert s' - 1) ltac:(rewrite Ei in *; lia) I') as I''.
  cbv zeta. destruct (_ <? _); [exact I''|apply IH; exact I''].
Qed.

Lemma fill_window_insert_rel : forall f W C B bnd ms pm s1 s2 str K,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> str + ds_insert s1 = K -> 0 <= str -> K - 1 <= bnd -> K <= ds_strstart s1 ->
  (forall i, 0 <= i < K + ds_lookahead s1 -> W i) -> MIN_MATCH <= ds_lookahead s1 + ds_insert s1 ->
  exists C', (forall p, C p -> C' p)
    /\ REL W C' B bnd ms pm (fill_window_insert f s1 str) (fill_window_insert f s2 str).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 str K R I1 I2 HK Hs Kb Kss HW HL.
  - exists C. split; [auto|]. exact R.
  - rewrite !fill_window_insert_step.
    rel_fields R. destruct (Z.eqb_spec (ds_insert s1) 0) as [Z0|NZ]; cbn [negb].
    + exists C. split; [auto|]. exact R.
    + pose proof (iv_ins s1 I1) as II. pose proof (iv_sl s1 I1) as SL. unfold MIN_MATCH in HL.
      destruct (insert_string_rel W C B bnd ms pm s1 s2 str R I1 I2 ltac:(lia) ltac:(lia) ltac:(apply HW; lia) ltac:(lia)) as (_ & R1 & _).
      pose proof (INV_insert_string s1 str I1) as I1'. pose proof (INV_insert_string s2 str I2) as I2'.
      set (s1' := fst (insert_string s1 str)) in *. set (s2' := fst (insert_string s2 str)) in *.
      assert (E1 : ds_insert s1' = ds_insert s1 /\ ds_lookahead s1' = ds_lookahead s1 /\ ds_strstart s1' = ds_strstart s1) by (subst s1'; unfold insert_string; dsr; repeat split; reflexivity).
      assert (E2 : ds_insert s2' = ds_insert s1 /\ ds_strstart s2' = ds_strstart s1) by (subst s2'; unfold insert_string; dsr; rel_fields R; repeat split; reflexivity).
      clearbody s1' s2'. destruct E1 as (Ei & El & Es). destruct E2 as (Ei2 & Es2).
      cbv zeta. dsr. rel_fields R1. rewrite Ei, El.
      pose proof (rel_set_insert _ _ _ _ _ _ s1' s2' (ds_insert s1 - 1) R1) as R2.
      pose proof (INV_set_insert s1' (ds_insert s1 - 1) ltac:(lia) I1') as I1''.
      pose proof (INV_set_insert s2' (ds_insert s1 - 1) ltac:(lia) I2') as I2''.
      destruct (Z.ltb_spec (ds_lookahead s1 + (ds_insert s1 - 1)) MIN_MATCH).
      * exists (fun p => C p \/ p = Z.land str 32767). split; [auto|]. exact R2.
      * destruct (IH W _ B bnd ms pm _ _ (str + 1) K R2 I1'' I2'') as (C' & HC' & R3); try (dsr; rewrite ?Ei, ?El, ?Es; unfold MIN_MATCH in *; lia).
        { intros i Hi. apply HW. dsr. rewrite El in Hi. lia. }
        exists C'. split; [intros p Cp; apply HC'; left; exact Cp|]. exact R3.
Qed.



Lemma INV_fill_window_high s : INV s -> INV (fill_window_high s).
Proof.
  intros I. pose proof (iv_hw s I) as Hhw. pose proof (iv_sl s I) as Hsl. pose proof (iv_ss s I). pose proof (iv_look s I).
  unfold fill_window_high. rewrite (iv_wsz s I). cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) 65536) as [L1|L1]; [|exact I].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2].
  - set (init := if WIN_INIT <? 65536 - (ds_strstart s + ds_lookahead s) then WIN_INIT else 65536 - (ds_strstart s + ds_lookahead s)).
    assert (Hi : 0 <= init <= 65536 - (ds_strstart s + ds_lookahead s)) by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (65536 - (ds_strstart s + ds_lookahead s))); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_strstart s + ds_lookahead s) init 0) as L. rewrite (iv_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INV_set_high_water; [dsr; lia|]. destruct I; constructor; dsr; assumption.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + WIN_INIT)) as [L3|L3]; [|exact I].
    set (init := if 65536 - ds_high_water s <? ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s then 65536 - ds_high_water s else ds_strstart s + ds_lookahead s + WIN_INIT - ds_high_water s).
    assert (Hi : 0 <= init <= 65536 - ds_high_water s) by (unfold init, WIN_INIT, MAX_MATCH in *; destruct (Z.ltb_spec (65536 - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
    rewrite (wrap32_id init) by lia.
    pose proof (arr_len_fill (ds_window s) (ds_high_water s) init 0) as L. rewrite (iv_wl s I) in L.
    set (a1 := arr_fill (ds_window s) _ init 0) in *. clearbody a1.
    apply INV_set_high_water; [dsr; lia|]. destruct I; constructor; dsr; assumption.
Qed.

Lemma fill_window_high_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  exists W', (forall i, i < WHI (fill_window_high s1) -> W' i)
    /\ REL W' C B bnd ms pm (fill_window_high s1) (fill_window_high s2).
Proof.
  intros R I1 I2 HW.
  pose proof (iv_hw s1 I1) as Hhw. pose proof (iv_sl s1 I1) as Hsl. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1).
  unfold fill_window_high. rel_fields R. rewrite (iv_wsz s1 I1). cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s1) 65536) as [L1|L1].
  2:{ exists W. split; [exact HW|exact R]. }
  destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1)) as [L2|L2].
  - set (init := if WIN_INIT <? 65536 - (ds_strstart s1 + ds_lookahead s1) then WIN_INIT else 65536 - (ds_strstart s1 + ds_lookahead s1)).
    assert (Hi : 0 <= init <= 65536 - (ds_strstart s1 + ds_lookahead s1)) by (unfold init, WIN_INIT, MAX_MATCH; destruct (Z.ltb_spec 258 (65536 - (ds_strstart s1 + ds_lookahead s1))); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + init). split.
    + intros i Hiw. unfold WHI in *. dsr. destruct (Z_lt_le_dec i (ds_strstart s1 + ds_lookahead s1)); [left; apply HW; lia|right; lia].
    + apply rel_set_high_water.
      pose proof (aeq_fill W _ _ (ds_strstart s1 + ds_lookahead s1) init 0 (r_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1. set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply rel_set_window; [exact R|exact AW].
  - destruct (Z.ltb_spec (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + WIN_INIT)) as [L3|L3].
    2:{ exists W. split; [exact HW|exact R]. }
    set (init := if 65536 - ds_high_water s1 <? ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1 then 65536 - ds_high_water s1 else ds_strstart s1 + ds_lookahead s1 + WIN_INIT - ds_high_water s1).
    assert (Hi : 0 <= init <= 65536 - ds_high_water s1) by (unfold init, WIN_INIT, MAX_MATCH in *; destruct (Z.ltb_spec (65536 - ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + 258 - ds_high_water s1)); lia).
    rewrite (wrap32_id init) by lia.
    exists (fun i => W i \/ ds_high_water s1 <= i < ds_high_water s1 + init). dsr. rel_fields R. split.
    + intros i Hiw. unfold WHI in *. dsr. destruct (Z_lt_le_dec i (ds_high_water s1)); [left; apply HW; lia|right; lia].
    + apply rel_set_high_water.
      pose proof (aeq_fill W _ _ (ds_high_water s1) init 0 (r_win _ _ _ _ _ _ _ _ R)) as AW.
      set (a1 := arr_fill (ds_window s1) _ init 0) in *. clearbody a1. set (a2 := arr_fill (ds_window s2) _ init 0) in *. clearbody a2.
      eapply rel_set_window; [exact R|exact AW].
Qed.



Definition fws (s : deflate_state) (wsize : Z) : deflate_state * Z :=
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  if Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then
    let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
    let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in
    let s := set_strstart s (ds_strstart s - wsize) in
    let s := set_block_start s (ds_block_start s - wsize) in
    let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
    let s := slide_hash s in
    (s, wrap32 (more + wsize))
  else (s, more).

Definition fwr (s : deflate_state) (more : Z) : deflate_state * bool :=
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    let s := set_lookahead s (ds_lookahead s + n) in
    let s :=
      if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str
      else s in
    (s, false).

Lemma fill_window_body_eq s w : fill_window_body s w = (let '(s1, more) := fws s w in fwr s1 more).
Proof. unfold fill_window_body, fws, fwr. destruct (Z.leb _ _); reflexivity. Qed.


Definition fws_s4 (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start (set_window s A) m) (ds_strstart s - 32768)) (ds_block_start s - 32768).
Definition fws_pre (s : deflate_state) (A : arr) (m : Z) : deflate_state :=
  if ds_strstart s - 32768 <? ds_insert s then set_insert (fws_s4 s A m) (ds_strstart s - 32768) else fws_s4 s A m.

Lemma fws_pre_facts s A m : INV s -> arr_len A = 65536 -> 32768 <= ds_strstart s ->
  let s5 := fws_pre s A m in
  INV s5 /\ ds_strstart s5 = ds_strstart s - 32768 /\ ds_lookahead s5 = ds_lookahead s /\ ds_high_water s5 = ds_high_water s
  /\ ds_level s5 = ds_level s /\ ds_strm s5 = ds_strm s /\ ds_block_start s5 = ds_block_start s - 32768
  /\ ds_window s5 = A /\ ds_match_start s5 = m /\ ds_prev s5 = ds_prev s /\ ds_head s5 = ds_head s.
Proof.
  intros I LA SS. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I). pose proof (iv_ins s I).
  unfold fws_pre, fws_s4. dsr. destruct (Z.ltb_spec (ds_strstart s - 32768) (ds_insert s)); dsr;
      (split; [destruct I; constructor; dsr; first [assumption | lia] | repeat split; reflexivity]).
Qed.

Lemma fws_eq s : INV s -> fws s 32768 =
  if 65274 <=? ds_strstart s then
    (slide_hash (fws_pre s (arr_blit (ds_window s) 0 (ds_window s) 32768 (ds_strstart s + ds_lookahead s - 32768)) (wrap32 (ds_match_start s - 32768))),
     98304 - (ds_strstart s + ds_lookahead s))
  else (s, 65536 - (ds_strstart s + ds_lookahead s)).
Proof.
  intros I. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I).
  unfold fws. rewrite (iv_wsz s I), (iv_wsize s I). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH.
  rewrite (wrap32_id (65536 - ds_lookahead s - ds_strstart s)) by lia.
  change (32768 + (32768 - (258 + 3 + 1))) with 65274.
  destruct (Z.leb_spec 65274 (ds_strstart s)) as [SL|SL]; [|f_equal; lia].
  rewrite (wrap32_id (32768 - _)) by lia. rewrite (wrap32_id (_ + 32768)) by lia.
  unfold fws_pre, fws_s4. dsr.
  replace (32768 - (65536 - ds_lookahead s - ds_strstart s)) with (ds_strstart s + ds_lookahead s - 32768) by lia.
  f_equal. lia.
Qed.


Lemma fws_facts s : INV s ->
  let s' := fst (fws s 32768) in let more := snd (fws s 32768) in
  INV s' /\ more = 65536 - (ds_strstart s' + ds_lookahead s') /\ ds_lookahead s' = ds_lookahead s
  /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s /\ ds_strm s' = ds_strm s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ (ds_strstart s' = ds_strstart s \/ (ds_strstart s' = ds_strstart s - 32768 /\ 65274 <= ds_strstart s)).
Proof.
  intros I. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I).
  rewrite (fws_eq s I). destruct (Z.leb_spec 65274 (ds_strstart s)) as [SL|SL]; cbv zeta; cbn [fst snd].
  2:{ split; [exact I|]. repeat split; try reflexivity; try lia. }
  set (A := arr_blit _ 0 _ 32768 _). assert (LA : arr_len A = 65536) by (unfold A; rewrite arr_len_blit; apply (iv_wl s I)). clearbody A.
  set (m := wrap32 _). clearbody m.
  destruct (fws_pre_facts s A m I LA ltac:(lia)) as (I5 & E1 & E2 & E3 & E4 & E5 & E6 & _).
  set (s5 := fws_pre s A m) in *. clearbody s5.
  split; [apply INV_slide_hash; exact I5|].
  unfold slide_hash. dsr. rewrite E1, E2, E3, E4, E5, E6. repeat split; try reflexivity; try lia.
Qed.

Lemma fws_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  snd (fws s1 32768) = snd (fws s2 32768)
  /\ REL W C B (bnd - (ds_strstart s1 - ds_strstart (fst (fws s1 32768)))) ms pm (fst (fws s1 32768)) (fst (fws s2 32768))
  /\ WHI (fst (fws s1 32768)) <= WHI s1.
Proof.
  intros R I1 I2 HW. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_hw s1 I1).
  rewrite (fws_eq s1 I1), (fws_eq s2 I2). rel_fields R.
  destruct (Z.leb_spec 65274 (ds_strstart s1)) as [SL|SL]; cbn [fst snd].
  2:{ split; [reflexivity|]. split; [|lia]. replace (bnd - (ds_strstart s1 - ds_strstart s1)) with bnd by lia. exact R. }
  split; [reflexivity|].
  pose proof (aeq_blit_self W (ds_window s1) (ds_window s2) 0 32768 (ds_strstart s1 + ds_lookahead s1 - 32768) (r_win _ _ _ _ _ _ _ _ R)
                ltac:(lia) ltac:(lia) ltac:(rewrite (iv_wl s1 I1); lia)) as AW.
  specialize (AW ltac:(intros k Hk; apply HW; unfold WHI; lia)).
  set (A1 := arr_blit (ds_window s1) 0 _ 32768 _) in *. assert (LA1 : arr_len A1 = 65536) by (unfold A1; rewrite arr_len_blit; apply (iv_wl s1 I1)). clearbody A1.
  set (A2 := arr_blit (ds_window s2) 0 _ 32768 _) in *. assert (LA2 : arr_len A2 = 65536) by (unfold A2; rewrite arr_len_blit; apply (iv_wl s2 I2)). clearbody A2.
  assert (R5 : REL W C B bnd ms pm (fws_pre s1 A1 (wrap32 (ds_match_start s1 - 32768))) (fws_pre s2 A2 (wrap32 (ds_match_start s2 - 32768)))).
  { unfold fws_pre, fws_s4. rel_fields R. destruct (Z.ltb_spec (ds_strstart s1 - 32768) (ds_insert s1)).
    all: try apply rel_set_insert; apply rel_set_block_start; apply rel_set_strstart.
    all: apply rel_set_match_start; [|intros Hms; rewrite (r_ms _ _ _ _ _ _ _ _ R Hms); reflexivity].
    all: eapply rel_set_window; [exact R|]; eapply aeq_mono; [exact AW|]; intros i Wi; left; exact Wi. }
  destruct (fws_pre_facts s1 A1 (wrap32 (ds_match_start s1 - 32768)) I1 LA1 ltac:(lia)) as (I51 & E1 & E2 & E3 & _).
  destruct (fws_pre_facts s2 A2 (wrap32 (ds_match_start s2 - 32768)) I2 LA2 ltac:(rel_fields R; lia)) as (I52 & _).
  set (s51 := fws_pre s1 A1 _) in *. clearbody s51. set (s52 := fws_pre s2 A2 _) in *. clearbody s52.
  pose proof (slide_hash_rel _ _ _ _ _ _ _ _ R5 I51 I52) as R6.
  assert (Ess : ds_strstart (slide_hash s51) = ds_strstart s1 - 32768) by (unfold slide_hash; dsr; exact E1).
  rewrite Ess. replace (bnd - (ds_strstart s1 - (ds_strstart s1 - 32768))) with (bnd - 32768) by lia.
  split; [exact R6|]. unfold WHI, slide_hash. dsr. rewrite E1, E2, E3. lia.
Qed.


Definition lzk (s : deflate_state) : Z * Z * Z * Z * Z * cstrm :=
  (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s, ds_strm s).

Lemma fill_window_insert_lzk : forall f s str, lzk (fill_window_insert f s str) = lzk s.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.

Lemma fwr_facts s more : INV s -> more = 65536 - (ds_strstart s + ds_lookahead s) ->
  let s' := fst (fwr s more) in
  INV s' /\ ds_strstart s' = ds_strstart s /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' = ds_block_start s
  /\ ds_lookahead s <= ds_lookahead s' /\ ds_strstart s' + ds_lookahead s' <= 65536
  /\ 0 <= cs_avail_in (ds_strm s') /\ ds_lookahead s' + cs_avail_in (ds_strm s') = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ (snd (fwr s more) = true <-> cs_avail_in (ds_strm s) = 0).
Proof.
  intros I Hm. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I). pose proof (iv_ain s I) as AIN.
  unfold fwr. destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [exact I|]. repeat split; try reflexivity; try lia. }
  pose proof (read_buf_len s (RB_window (ds_strstart s + ds_lookahead s)) more ltac:(lia) AIN) as (L1 & L2 & L3).
  pose proof (INV_read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more I ltac:(lia)) as I'.
  assert (Er : lzk (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)) =
              (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s, ds_strm (fst (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more)))).
  { unfold read_buf, lzk. destruct (_ =? 0); [reflexivity|]. dsr. reflexivity. }
  destruct (read_buf s _ more) as [s' n]. cbn [fst snd] in *.
  unfold lzk in Er.
  pose proof (f_equal (fun p => snd (fst p)) Er) as Ebs. pose proof (f_equal (fun p => snd (fst (fst p))) Er) as Elv.
  pose proof (f_equal (fun p => snd (fst (fst (fst p)))) Er) as Ehw. pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) Er) as Elk.
  pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) Er) as Ess. cbn [fst snd] in Ebs, Elv, Ehw, Elk, Ess. clear Er.
  pose proof (INV_set_lookahead s' (ds_lookahead s' + n) ltac:(lia) ltac:(lia) I') as I''.
  match goal with |- INV ?x /\ _ => set (s'' := x) end.
  assert (F : INV s'' /\ lzk s'' = lzk (set_lookahead s' (ds_lookahead s' + n))).
  { subst s''. match goal with |- context [if ?c then _ else _] => destruct c end; [|split; [exact I''|reflexivity]].
    rewrite fill_window_insert_lzk. split; [|reflexivity].
    apply INV_fill_window_insert. apply INV_set_ins_h, INV_set_ins_h. exact I''. }
  clearbody s''. destruct F as [F1 F2]. unfold lzk in F2.
  pose proof (f_equal (fun p => snd p) F2) as Est'. pose proof (f_equal (fun p => snd (fst p)) F2) as Ebs'.
  pose proof (f_equal (fun p => snd (fst (fst p))) F2) as Elv'. pose proof (f_equal (fun p => snd (fst (fst (fst p)))) F2) as Ehw'.
  pose proof (f_equal (fun p => snd (fst (fst (fst (fst p))))) F2) as Elk'. pose proof (f_equal (fun p => fst (fst (fst (fst (fst p))))) F2) as Ess'.
  cbn [fst snd] in Est', Ebs', Elv', Ehw', Elk', Ess'. clear F2.
  split; [exact F1|]. dsr. rewrite Est', Ebs', Elv', Ehw', Elk', Ess', Ebs, Elv, Ehw, Ess, Elk, L3.
  repeat split; try reflexivity; try lia.
Qed.

Lemma rel_bnd_up W C B bnd bnd' ms pm s1 s2 : REL W C B bnd ms pm s1 s2 -> bnd <= bnd' -> REL W C B bnd' ms pm s1 s2.
Proof.
  intros R Hb. eapply rel_rebnd; [exact R|]. destruct (r_chain _ _ _ _ _ _ _ _ R) as [CH CP]. split.
  - intros h Hh. eapply cv_mono; [apply CH; exact Hh|auto|exact Hb].
  - intros p Cp. destruct (CP p Cp) as [A X]. split; [exact A|]. eapply cv_mono; [exact X|auto|exact Hb].
Qed.

Definition lz5 (s : deflate_state) : Z * Z * Z * Z * Z :=
  (ds_strstart s, ds_lookahead s, ds_high_water s, ds_level s, ds_block_start s).
Lemma lz5_eqt s' a b c d e : lz5 s' = (a, b, c, d, e) ->
  ds_strstart s' = a /\ ds_lookahead s' = b /\ ds_high_water s' = c /\ ds_level s' = d /\ ds_block_start s' = e.
Proof.
  intros E. unfold lz5 in E.
  pose proof (f_equal (fun p => snd p) E). pose proof (f_equal (fun p => snd (fst p)) E).
  pose proof (f_equal (fun p => snd (fst (fst p))) E). pose proof (f_equal (fun p => snd (fst (fst (fst p)))) E).
  pose proof (f_equal (fun p => fst (fst (fst (fst p)))) E). cbn [fst snd] in *. repeat split; assumption.
Qed.
Lemma lz5_eq s s' : lz5 s' = lz5 s ->
  ds_strstart s' = ds_strstart s /\ ds_lookahead s' = ds_lookahead s /\ ds_high_water s' = ds_high_water s
  /\ ds_level s' = ds_level s /\ ds_block_start s' = ds_block_start s.
Proof.
  intros E. unfold lz5 in E.
  pose proof (f_equal (fun p => snd p) E). pose proof (f_equal (fun p => snd (fst p)) E).
  pose proof (f_equal (fun p => snd (fst (fst p))) E). pose proof (f_equal (fun p => snd (fst (fst (fst p)))) E).
  pose proof (f_equal (fun p => fst (fst (fst (fst p)))) E). cbn [fst snd] in *. repeat split; assumption.
Qed.
Lemma read_buf_lz5 s dst k : lz5 (fst (read_buf s dst k)) = lz5 s.
Proof. unfold read_buf, lz5. destruct (_ =? 0); [reflexivity|]. destruct dst; dsr; reflexivity. Qed.
Lemma read_buf_insert s dst k : ds_insert (fst (read_buf s dst k)) = ds_insert s.
Proof. unfold read_buf. destruct (_ =? 0); [reflexivity|]. destruct dst; dsr; reflexivity. Qed.
Lemma insert_string_lz5 s str : lz5 (fst (insert_string s str)) = lz5 s.
Proof. reflexivity. Qed.
Lemma fill_window_insert_lz5 f s str : lz5 (fill_window_insert f s str) = lz5 s.
Proof.
  revert s str. induction f as [|f IH]; intros s str; [reflexivity|]. rewrite fill_window_insert_step.
  destruct (negb _); [|reflexivity]. cbv zeta. destruct (_ <? _); [|rewrite IH]; unfold insert_string; reflexivity.
Qed.

Lemma fwr_rel W C B bnd ms pm s1 s2 more :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) ->
  more = 65536 - (ds_strstart s1 + ds_lookahead s1) -> bnd <= ds_strstart s1 ->
  snd (fwr s1 more) = snd (fwr s2 more)
  /\ exists W' C', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fwr s1 more)) -> W' i)
     /\ REL W' C' B (Z.max bnd (ds_strstart s1 - 1)) ms pm (fst (fwr s1 more)) (fst (fwr s2 more)).
Proof.
  intros R I1 I2 HW Hm Hb. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_ins s1 I1).
  pose proof (rel_bnd_up _ _ _ bnd (Z.max bnd (ds_strstart s1 - 1)) _ _ _ _ R ltac:(lia)) as R0.
  unfold fwr. rel_fields R.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0]; cbv zeta; cbn [fst snd].
  { split; [reflexivity|]. exists W, C. split; [auto|]. split; [exact HW|exact R0]. }
  destruct (read_buf_window_rel _ _ _ _ _ _ _ _ (ds_strstart s1 + ds_lookahead s1) more R0 I1 ltac:(lia)) as (En & Est & R1).
  pose proof (INV_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I1 ltac:(lia)) as I1'.
  pose proof (INV_read_buf s2 (RB_window (ds_strstart s1 + ds_lookahead s1)) more I2 ltac:(lia)) as I2'.
  pose proof (read_buf_len s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more ltac:(lia) (iv_ain s1 I1)) as (L1 & L2 & L3).
  pose proof (lz5_eq _ _ (read_buf_lz5 s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more)) as (Ess & Elk & Ehw & Elv & Ebs).
  pose proof (read_buf_insert s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more) as Eins.
  destruct (read_buf s1 _ more) as [s1' n]. destruct (read_buf s2 _ more) as [s2' n2]. cbn [fst snd] in *. subst n2.
  split; [reflexivity|].
  set (W' := fun i => W i \/ ds_strstart s1 + ds_lookahead s1 <= i < ds_strstart s1 + ds_lookahead s1 + n) in R1.
  assert (HW' : forall i, i < Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1 + n) -> W' i).
  { intros i Hi. subst W'. cbv beta. destruct (Z_lt_le_dec i (Z.max (ds_high_water s1) (ds_strstart s1 + ds_lookahead s1))); [left; apply HW; unfold WHI; lia|right; lia]. }
  pose proof (rel_set_lookahead _ _ _ _ _ _ _ _ (ds_lookahead s1' + n) R1) as R2.
  pose proof (INV_set_lookahead s1' (ds_lookahead s1' + n) ltac:(lia) ltac:(lia) I1') as I1''.
  pose proof (INV_set_lookahead s2' (ds_lookahead s1' + n) ltac:(lia) ltac:(rel_fields R1; lia) I2') as I2''.
  dsr. rel_fields R1. rewrite Elk, Ess, Eins in *.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1 + n + ds_insert s1)) as [G|G].
  2:{ exists W', C. split; [auto|]. split; [unfold WHI; dsr; rewrite ?Ehw, ?Ess, ?Elk; intros i Hi; apply HW'; lia|exact R2]. }
  unfold MIN_MATCH in G.
  assert (EW0 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1) = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1)).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R1)); [rewrite (iv_wl _ I1'); lia|]. apply HW'. lia. }
  assert (EW1 : arr_get (ds_window s2') (ds_strstart s1 - ds_insert s1 + 1) = arr_get (ds_window s1') (ds_strstart s1 - ds_insert s1 + 1)).
  { symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R1)); [rewrite (iv_wl _ I1'); lia|]. apply HW'. lia. }
  rewrite EW0, EW1.
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h ?a ?x) _) _] =>
    pose proof (rel_set_ins_h _ _ _ _ _ _ _ _ x R2) as R3;
    pose proof (INV_set_ins_h _ x I1'') as I13; pose proof (INV_set_ins_h _ x I2'') as I23 end.
  rewrite (update_hash_rel _ _ _ _ _ _ _ _ _ _ R3).
  match goal with |- context [fill_window_insert _ (set_ins_h (set_ins_h (set_lookahead s1' ?l) ?x) ?y) _] =>
    pose proof (rel_set_ins_h _ _ _ _ _ _ _ _ y R3) as R4;
    pose proof (INV_set_ins_h _ y I13) as I14; pose proof (INV_set_ins_h _ y I23) as I24 end.
  match goal with |- context [fill_window_insert ?f ?a (ds_strstart s1 - ds_insert s1)] =>
    destruct (fill_window_insert_rel f W' C B (Z.max bnd (ds_strstart s1 - 1)) ms pm _ _ (ds_strstart s1 - ds_insert s1) (ds_strstart s1) R4 I14 I24)
      as (C' & HC' & R5); try (dsr; unfold MIN_MATCH in *; lia);
    [dsr; intros i Hi; apply HW'; lia|];
    pose proof (lz5_eq _ _ (fill_window_insert_lz5 f a (ds_strstart s1 - ds_insert s1))) as (Fss & Flk & Fhw & Flv & Fbs)
  end.
  exists W', C'. split; [exact HC'|]. split; [|exact R5].
  unfold WHI. rewrite Fss, Flk, Fhw. dsr. rewrite ?Ehw. intros i Hi; apply HW'; lia.
Qed.


Lemma fill_window_body_facts s : INV s ->
  let s' := fst (fill_window_body s 32768) in
  INV s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_strstart s' + ds_lookahead s' <= 65536.
Proof.
  intros I. rewrite fill_window_body_eq.
  pose proof (fws_facts s I) as (I1 & Em & Elk & Ehw & Elv & Est & Ebs & Ess).
  destruct (fws s 32768) as [s1 more]. cbn [fst snd] in *.
  pose proof (fwr_facts s1 more I1 Em) as (I2 & Ess2 & Ehw2 & Elv2 & Ebs2 & _ & SL & _).
  cbv zeta. set (s2 := fst (fwr s1 more)) in *. clearbody s2.
  split; [exact I2|]. rewrite Ehw2, Elv2, Ebs2, Ess2, Ehw, Elv. repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_body_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  snd (fill_window_body s1 32768) = snd (fill_window_body s2 32768)
  /\ exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fst (fill_window_body s1 32768)) -> W' i)
     /\ bnd' <= ds_strstart (fst (fill_window_body s1 32768))
     /\ REL W' C' B bnd' ms pm (fst (fill_window_body s1 32768)) (fst (fill_window_body s2 32768)).
Proof.
  intros R I1 I2 HW Hb. rewrite !fill_window_body_eq.
  pose proof (fws_facts s1 I1) as (I1' & Em & Elk & Ehw & Elv & Est & Ebs & Ess).
  pose proof (fws_facts s2 I2) as (I2' & _).
  pose proof (fws_rel _ _ _ _ _ _ _ _ R I1 I2 HW) as (Emore & R1 & WH1).
  destruct (fws s1 32768) as [s1' more]. destruct (fws s2 32768) as [s2' more2]. cbn [fst snd] in *. subst more2.
  assert (HW1 : forall i, i < WHI s1' -> W i) by (intros i Hi; apply HW; lia).
  assert (Hb1 : bnd - (ds_strstart s1 - ds_strstart s1') <= ds_strstart s1') by lia.
  pose proof (fwr_rel _ _ _ _ _ _ _ _ more R1 I1' I2' HW1 Em Hb1) as (Ebrk & W' & C' & HC' & HW' & R2).
  pose proof (fwr_facts s1' more I1' Em) as (_ & Ess2 & _).
  cbv zeta. split; [exact Ebrk|]. exists W', C', (Z.max (bnd - (ds_strstart s1 - ds_strstart s1')) (ds_strstart s1' - 1)).
  split; [exact HC'|]. split; [exact HW'|]. split; [rewrite Ess2; lia|exact R2].
Qed.

Lemma fill_window_loop_facts f : forall s, INV s ->
  let s' := fill_window_loop f s 32768 in
  INV s' /\ ds_high_water s' = ds_high_water s /\ ds_level s' = ds_level s
  /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s.
Proof.
  induction f as [|f IH]; intros s I; cbn [fill_window_loop].
  - split; [exact I|]. repeat split; reflexivity.
  - pose proof (fill_window_body_facts s I) as (I1 & Ehw & Elv & Ebs & _).
    destruct (fill_window_body s 32768) as [s1 brk]. cbn [fst] in *.
    destruct brk; [split; [exact I1|repeat split; assumption]|].
    destruct (_ && _); [|split; [exact I1|repeat split; assumption]].
    destruct (IH s1 I1) as (I2 & Ehw2 & Elv2 & Ebs2). cbv zeta. rewrite Ehw2, Elv2, Ebs2. split; [exact I2|repeat split; assumption].
Qed.

Lemma fill_window_loop_rel f : forall W C B bnd ms pm s1 s2,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window_loop f s1 32768) -> W' i)
     /\ bnd' <= ds_strstart (fill_window_loop f s1 32768)
     /\ REL W' C' B bnd' ms pm (fill_window_loop f s1 32768) (fill_window_loop f s2 32768).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 R I1 I2 HW Hb; cbn [fill_window_loop].
  - exists W, C, bnd. split; [auto|]. split; [exact HW|]. split; [exact Hb|exact R].
  - pose proof (fill_window_body_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (Ebrk & W' & C' & bnd' & HC' & HW' & Hb' & R1).
    pose proof (fill_window_body_facts s1 I1) as (I1' & _). pose proof (fill_window_body_facts s2 I2) as (I2' & _).
    destruct (fill_window_body s1 32768) as [s1' brk]. destruct (fill_window_body s2 32768) as [s2' brk2]. cbn [fst snd] in *. subst brk2.
    destruct brk; [exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]|].
    rel_fields R1. destruct (_ && _); [|exists W', C', bnd'; split; [exact HC'|]; split; [exact HW'|]; split; [exact Hb'|exact R1]].
    destruct (IH _ _ _ _ _ _ _ _ R1 I1' I2' HW' Hb') as (W'' & C'' & bnd'' & HC'' & HW'' & Hb'' & R2).
    exists W'', C'', bnd''. split; [intros p Cp; apply HC'', HC', Cp|]. split; [exact HW''|]. split; [exact Hb''|exact R2].
Qed.


Lemma fill_window_high_facts s : INV s ->
  let s' := fill_window_high s in
  INV s' /\ lz5 s' = (ds_strstart s, ds_lookahead s, ds_high_water s', ds_level s, ds_block_start s)
  /\ ds_high_water s <= ds_high_water s' /\ Z.min (ds_strstart s + ds_lookahead s + 258) 65536 <= ds_high_water s'.
Proof.
  intros I. split; [apply INV_fill_window_high; exact I|].
  pose proof (iv_hw s I) as Hhw. pose proof (iv_sl s I) as Hsl. pose proof (iv_ss s I). pose proof (iv_look s I).
  unfold fill_window_high, lz5. rewrite (iv_wsz s I). unfold WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) 65536) as [L1|L1]; [|dsr; repeat split; try reflexivity; lia].
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [L2|L2]; dsr.
  - destruct (Z.ltb_spec 258 (65536 - (ds_strstart s + ds_lookahead s))); repeat split; try reflexivity; lia.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [L3|L3]; dsr; [|repeat split; try reflexivity; lia].
    destruct (Z.ltb_spec (65536 - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_facts s : INV s ->
  let s' := fill_window s in
  INV s' /\ ds_level s' = ds_level s /\ ds_block_start s' - ds_strstart s' = ds_block_start s - ds_strstart s
  /\ ds_high_water s <= ds_high_water s'
  /\ Z.min (ds_strstart s' + ds_lookahead s' + 258) 65536 <= ds_high_water s'.
Proof.
  intros I. unfold fill_window. rewrite (iv_wsize s I).
  pose proof (fill_window_loop_facts 263 s I) as (I1 & Ehw & Elv & Ebs).
  set (s1 := fill_window_loop 263 s 32768) in *. clearbody s1.
  pose proof (fill_window_high_facts s1 I1) as (I2 & E5 & Hhw & Hmin).
  apply lz5_eqt in E5. destruct E5 as (Ess2 & Elk2 & _ & Elv2 & Ebs2). cbv zeta.
  split; [exact I2|]. rewrite Elv2, Ebs2, Ess2, Elk2, Elv, Ebs. repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> (forall i, i < WHI s1 -> W i) -> bnd <= ds_strstart s1 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ (forall i, i < WHI (fill_window s1) -> W' i)
     /\ bnd' <= ds_strstart (fill_window s1)
     /\ REL W' C' B bnd' ms pm (fill_window s1) (fill_window s2).
Proof.
  intros R I1 I2 HW Hb. unfold fill_window. rel_fields R. rewrite (iv_wsize s1 I1).
  pose proof (fill_window_loop_rel 263 _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R1).
  pose proof (fill_window_loop_facts 263 s1 I1) as (I1' & _). pose proof (fill_window_loop_facts 263 s2 I2) as (I2' & _).
  set (s1' := fill_window_loop 263 s1 32768) in *. clearbody s1'. set (s2' := fill_window_loop 263 s2 32768) in *. clearbody s2'.
  pose proof (fill_window_high_rel _ _ _ _ _ _ _ _ R1 I1' I2' HW') as (W'' & HW'' & R2).
  pose proof (fill_window_high_facts s1' I1') as (_ & E5 & _). apply lz5_eqt in E5. destruct E5 as (Ess & _).
  exists W'', C', bnd'. split; [exact HC'|]. split; [exact HW''|]. split; [rewrite Ess; exact Hb'|exact R2].
Qed.



Section LM.
  Variable w1 : arr.
Variable w2 : arr.
  
  Variable lim : Z.
  Hypothesis WEQ : forall i, 0 <= i <= lim -> arr_get w2 i = arr_get w1 i.

  Lemma lm_cmpk_rel k : forall scan mtch,
    0 <= scan -> 0 <= mtch -> scan + Z.of_nat k <= lim -> mtch + Z.of_nat k <= lim ->
    lm_cmpk k w2 scan mtch = lm_cmpk k w1 scan mtch
    /\ (let '(scan', mtch', ok) := lm_cmpk k w1 scan mtch in
        scan < scan' <= scan + Z.of_nat k /\ mtch' - mtch = scan' - scan /\ (ok = true -> scan' = scan + Z.of_nat k) \/ (k = 0%nat /\ scan' = scan /\ mtch' = mtch)).
  Proof.
    induction k as [|k IH]; intros scan mtch Hs Hm Ls Lm; cbn [lm_cmpk].
    - split; [reflexivity|]. right. repeat split; reflexivity.
    - rewrite !WEQ by lia. destruct (Z.eqb _ _).
      + destruct (IH (scan + 1) (mtch + 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [E F]. rewrite E. split; [reflexivity|].
        destruct (lm_cmpk k w1 (scan + 1) (mtch + 1)) as [[scan' mtch'] ok]. left.
        destruct F as [(F1 & F2 & F3)|(F1 & F2 & F3)]; [|subst; cbn; lia]. repeat split; try lia. intros Hok. rewrite (F3 Hok). lia.
      + split; [reflexivity|]. left. repeat split; try lia. all: intros X; discriminate X.
  Qed.

  Lemma lm_cmp_loop_rel f : forall scan mtch strend,
    0 <= scan < strend -> 0 <= mtch -> (strend - scan) mod 8 = 0 -> strend <= lim -> mtch + (strend - scan) <= lim ->
    lm_cmp_loop f w2 scan mtch strend = lm_cmp_loop f w1 scan mtch strend
    /\ scan <= lm_cmp_loop f w1 scan mtch strend <= strend.
  Proof.
    induction f as [|f IH]; intros scan mtch strend Hs Hm M8 Ls Lm; cbn [lm_cmp_loop]; [split; [reflexivity|lia]|].
    assert (D : scan + 8 <= strend) by (Z.to_euclidean_division_equations; lia).
    destruct (lm_cmpk_rel 8 scan mtch ltac:(lia) ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as [E F]. rewrite E.
    destruct (lm_cmpk 8 w1 scan mtch) as [[scan' mtch'] ok].
    destruct F as [(F1 & F2 & F3)|(F1 & _)]; [|discriminate F1].
    destruct ok; cbn [andb].
    - specialize (F3 eq_refl). cbn in F3. destruct (Z.ltb_spec scan' strend).
      + destruct (IH scan' mtch' strend ltac:(lia) ltac:(lia) ltac:(subst scan'; Z.to_euclidean_division_equations; lia) Ls ltac:(lia)) as [E2 B2].
        rewrite E2. split; [reflexivity|lia].
      + split; [reflexivity|lia].
    - split; [reflexivity|cbn in F1; lia].
  Qed.
End LM.

Definition lmb_out (r : deflate_state * Z * Z * Z * Z * Z * bool) : Z * Z * Z * Z * Z * bool :=
  let '(s, b, e1, e, c, ch, k) := r in (b, e1, e, c, ch, k).
Definition lmb_st (r : deflate_state * Z * Z * Z * Z * Z * bool) : deflate_state :=
  let '(s, b, e1, e, c, ch, k) := r in s.

Lemma window_eq_upto W C B bnd ms pm s1 s2 lim :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> (forall i, 0 <= i <= lim -> W i) -> lim < 65536 ->
  forall i, 0 <= i <= lim -> arr_get (ds_window s2) i = arr_get (ds_window s1) i.
Proof.
  intros R I1 HW Hl i Hi. symmetry. apply (aeq_get _ _ _ _ (r_win _ _ _ _ _ _ _ _ R)); [rewrite (iv_wl s1 I1); lia|apply HW; lia].
Qed.

Lemma longest_match_body_rel W C B bnd ms pm s1 s2 cur chain best nice limit se1 se :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cv C bnd cur -> cur <> 0 -> 1 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_body s1 cur chain best nice limit se1 se in
  let r2 := longest_match_body s2 cur chain best nice limit se1 se in
  lmb_out r1 = lmb_out r2
  /\ exists ms', (ms = true -> ms' = true)
     /\ REL W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
     /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
     /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
         1 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true) /\ (cont = true -> cv C bnd cur' /\ cur' <> 0)).
Proof.
  intros R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg.
  pose proof (iv_ss s1 I1) as SS0. destruct Hcv as [Rg [->|[Cle Cc]]]; [exfalso; exact (Hc0 eq_refl)|].
  pose proof (window_eq_upto _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  assert (EP : arr_get (ds_prev s2) (Z.land cur 32767) = arr_get (ds_prev s1) (Z.land cur 32767)).
  { symmetry. pose proof (land_wmask cur). apply (aeq_get _ _ _ _ (r_prev _ _ _ _ _ _ _ _ R)); [rewrite (iv_pl s1 I1); lia|exact Cc]. }
  pose proof (r_chain _ _ _ _ _ _ _ _ R) as [CH CP]. destruct (CP _ Cc) as [_ CVn].
  pose proof (iv_wmask s1 I1) as M1. pose proof (iv_wmask s2 I2) as M2.
  unfold longest_match_body. rel_fields R. unfold MAX_MATCH.
  rewrite !(WE (cur + best)), !(WE (cur + best - 1)), !(WE cur), !(WE (cur + 1)), !(WE (ds_strstart s1)), !(WE (ds_strstart s1 + 1)) by lia.
  destruct (lm_cmp_loop_rel (ds_window s1) (ds_window s2) (ds_strstart s1 + 258) WE 33 (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)
              ltac:(lia) ltac:(lia) ltac:(replace (ds_strstart s1 + 258 - (ds_strstart s1 + 2)) with 256 by lia; reflexivity) ltac:(lia) ltac:(lia)) as [EL BL].
  rewrite !EL. set (scan' := lm_cmp_loop 33 (ds_window s1) (ds_strstart s1 + 2) (cur + 2) (ds_strstart s1 + 258)) in *. clearbody scan'.
  
  assert (TAIL : forall ms1 t1 t2 b e1 e,
    REL W C B bnd ms1 pm t1 t2 -> (ms = true -> ms1 = true) -> ds_prev t1 = ds_prev s1 -> ds_prev t2 = ds_prev s2 ->
    ds_w_mask t1 = 32767 -> ds_w_mask t2 = 32767 ->
    ((t1 = s1 /\ t2 = s2) \/ (t1 = set_match_start s1 cur /\ t2 = set_match_start s2 cur)) ->
    1 <= b <= 258 -> (MIN_MATCH <= b -> ms1 = true) ->
    let r1 := (let cur_match := arr_get (ds_prev t1) (Z.land cur (ds_w_mask t1)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t1, b, e1, e, cur_match, chain_length, true) else (t1, b, e1, e, cur_match, chain_length, false)
               else (t1, b, e1, e, cur_match, chain, false)) in
    let r2 := (let cur_match := arr_get (ds_prev t2) (Z.land cur (ds_w_mask t2)) in
               if limit <? cur_match then let chain_length := wrap32 (chain - 1) in
                 if negb (chain_length =? 0) then (t2, b, e1, e, cur_match, chain_length, true) else (t2, b, e1, e, cur_match, chain_length, false)
               else (t2, b, e1, e, cur_match, chain, false)) in
    lmb_out r1 = lmb_out r2 /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (lmb_st r1) (lmb_st r2)
      /\ ((lmb_st r1 = s1 /\ lmb_st r2 = s2) \/ (lmb_st r1 = set_match_start s1 cur /\ lmb_st r2 = set_match_start s2 cur))
      /\ (let '(best', e1', e', cur', ch', cont) := lmb_out r1 in
          1 <= best' <= 258 /\ (MIN_MATCH <= best' -> ms' = true) /\ (cont = true -> cv C bnd cur' /\ cur' <> 0))).
  { intros ms1 t1 t2 b e1 e RT Hms P1 P2 W1 W2 HT Hb' Hg'. cbv zeta. rewrite P1, P2, W1, W2, EP.
    set (nx := arr_get (ds_prev s1) (Z.land cur 32767)) in *.
    destruct (Z.ltb_spec limit nx); [destruct (negb _)|]; cbn [lmb_out lmb_st];
      (split; [reflexivity|]); exists ms1; (split; [exact Hms|]); (split; [exact RT|]); (split; [exact HT|]);
      (split; [exact Hb'|]); (split; [exact Hg'|]); intros X; try discriminate X; split; [exact CVn|lia]. }
  match goal with |- context [if ?c then (s1, best, se1, se, false) else _] => destruct c eqn:Ec end.
  - cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
  - destruct (Z.ltb_spec best (258 - (ds_strstart s1 + 258 - scan'))) as [LT|LT].
    + rewrite !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')) - 1)), !(WE (ds_strstart s1 + (258 - (ds_strstart s1 + 258 - scan')))) by lia.
      assert (R' : REL W C B bnd true pm (set_match_start s1 cur) (set_match_start s2 cur)).
      { eapply rel_flags; [apply rel_set_match_start; [exact R|reflexivity] | dsr; reflexivity | dsr; exact (r_pm _ _ _ _ _ _ _ _ R) | reflexivity | dsr; exact (r_g2 _ _ _ _ _ _ _ _ R) | reflexivity]. }
      destruct (Z.leb_spec nice (258 - (ds_strstart s1 + 258 - scan'))); cbv iota beta.
      * cbn [lmb_out lmb_st]. split; [reflexivity|]. exists true. split; [auto|]. split; [exact R'|]. split; [right; split; reflexivity|].
        split; [lia|]. split; [reflexivity|]. intros X; discriminate X.
      * apply (TAIL true); auto; try reflexivity; try lia.
    + cbv iota beta. apply (TAIL ms); auto; left; split; reflexivity.
Qed.


Lemma longest_match_loop_rel f : forall W C B bnd ms pm s1 s2 cur chain best nice limit se1 se,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> 0 <= limit -> cv C bnd cur -> cur <> 0 -> 1 <= best <= 258 ->
  (MIN_MATCH <= best -> ms = true) ->
  let r1 := longest_match_loop f s1 cur chain best nice limit se1 se in
  let r2 := longest_match_loop f s2 cur chain best nice limit se1 se in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (fst r1) (fst r2)
     /\ INV (fst r1) /\ INV (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 1 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true).
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg; cbn [longest_match_loop].
  - cbn [fst snd]. split; [reflexivity|]. exists ms. split; [auto|]. split; [exact R|]. split; [exact I1|]. split; [exact I2|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Hbest|exact Hg].
  - pose proof (longest_match_body_rel _ _ _ _ _ _ _ _ cur chain best nice limit se1 se R I1 I2 HW Hss Hb Hlim Hcv Hc0 Hbest Hg) as BR.
    cbv zeta in BR. destruct BR as (Eo & ms' & Hms' & R' & ST & INVS).
    destruct (longest_match_body s1 cur chain best nice limit se1 se) as [[[[[[t1 b1] e11] e1'] c1] ch1] k1].
    destruct (longest_match_body s2 cur chain best nice limit se1 se) as [[[[[[t2 b2] e12] e2'] c2] ch2] k2].
    cbn [lmb_out lmb_st] in *. injection Eo; intros <- <- <- <- <- <-. destruct INVS as (Hb1 & Hg1 & Hk).
    assert (TF : INV t1 /\ INV t2 /\ lz5 t1 = lz5 s1 /\ clean t1 = clean s1 /\ ds_strstart t1 = ds_strstart s1).
    { destruct ST as [[-> ->]|[-> ->]]; [split; [exact I1|]; split; [exact I2|]; repeat split; reflexivity|].
      split; [apply INV_set_match_start; exact I1|]. split; [apply INV_set_match_start; exact I2|]. repeat split; reflexivity. }
    destruct TF as (J1 & J2 & L5 & CL & Ess).
    destruct k1.
    + destruct (Hk eq_refl) as [Hcv' Hc0'].
      destruct (IH W C B bnd ms' pm t1 t2 c1 ch1 b1 nice limit e11 e1' R' J1 J2 ltac:(rewrite Ess; exact HW) ltac:(rewrite Ess; exact Hss) ltac:(rewrite Ess; exact Hb) Hlim Hcv' Hc0' Hb1 Hg1)
        as (Eo2 & ms'' & Hms'' & R'' & K1 & K2 & L5' & CL' & Hb2 & Hg2).
      split; [exact Eo2|]. exists ms''. split; [auto|]. split; [exact R''|]. split; [exact K1|]. split; [exact K2|].
      split; [rewrite L5'; exact L5|]. split; [rewrite CL'; exact CL|]. split; [exact Hb2|exact Hg2].
    + cbn [fst snd]. split; [reflexivity|]. exists ms'. split; [exact Hms'|]. split; [exact R'|]. split; [exact J1|]. split; [exact J2|].
      split; [exact L5|]. split; [exact CL|]. split; [exact Hb1|exact Hg1].
Qed.

Lemma longest_match_rel W C B bnd ms pm s1 s2 cur :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, 0 <= i <= ds_strstart s1 + 258 -> W i) -> ds_strstart s1 + 258 < 65536 ->
  bnd <= ds_strstart s1 -> cv C bnd cur -> cur <> 0 -> 1 <= ds_prev_length s1 ->
  let r1 := longest_match s1 cur in let r2 := longest_match s2 cur in
  snd r1 = snd r2
  /\ exists ms', (ms = true -> ms' = true) /\ REL W C B bnd ms' pm (fst r1) (fst r2)
     /\ INV (fst r1) /\ INV (fst r2) /\ lz5 (fst r1) = lz5 s1 /\ clean (fst r1) = clean s1
     /\ 0 <= snd r1 <= 258 /\ (MIN_MATCH <= snd r1 -> ms' = true) /\ snd r1 <= ds_lookahead s1.
Proof.
  intros R I1 I2 HW Hss Hb Hcv Hc0 Hpl1.
  pose proof (iv_pvl s1 I1) as PL. pose proof (iv_ss s1 I1). pose proof (iv_look s1 I1).
  pose proof (window_eq_upto _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW Hss) as WE.
  unfold longest_match. rel_fields R. rewrite (iv_wsize s1 I1). unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL.
  rewrite !(WE (ds_strstart s1 + ds_prev_length s1 - 1)), !(WE (ds_strstart s1 + ds_prev_length s1)) by lia.
  set (limit := if 32768 - (258 + 3 + 1) <? ds_strstart s1 then ds_strstart s1 - (32768 - (258 + 3 + 1)) else 0).
  assert (Hlim : 0 <= limit) by (subst limit; destruct (Z.ltb_spec (32768 - (258 + 3 + 1)) (ds_strstart s1)); lia).
  clearbody limit.
  set (chain := if ds_good_match s1 <=? ds_prev_length s1 then Z.shiftr (ds_max_chain_length s1) 2 else ds_max_chain_length s1). clearbody chain.
  set (nice := if ds_lookahead s1 <? ds_nice_match s1 then ds_lookahead s1 else ds_nice_match s1). clearbody nice.
  pose proof (longest_match_loop_rel (Z.to_nat chain) _ _ _ _ _ _ _ _ cur chain (ds_prev_length s1) nice limit
                (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1 - 1)) (arr_get (ds_window s1) (ds_strstart s1 + ds_prev_length s1))
                R I1 I2 HW Hss Hb Hlim Hcv Hc0 ltac:(lia) ltac:(intros Hp; exact (r_g3 _ _ _ _ _ _ _ _ R (r_g2 _ _ _ _ _ _ _ _ R Hp)))) as LR.
  cbv zeta in LR. destruct LR as (Eo & ms' & Hms' & R' & J1 & J2 & L5 & CL & Hb' & Hg').
  destruct (longest_match_loop _ s1 _ _ _ _ _ _ _) as [t1 b1]. destruct (longest_match_loop _ s2 _ _ _ _ _ _ _) as [t2 b2].
  cbn [fst snd] in *. subst b2.
  pose proof (lz5_eq _ _ L5) as (_ & Elk & _). rel_fields R'. rewrite Elk.
  destruct (Z.leb_spec b1 (ds_lookahead s1)); cbn [fst snd].
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). split; [lia|]. split; [exact Hg'|lia].
  - split; [reflexivity|]. exists ms'. repeat (split; [assumption|]). split; [lia|]. split; [intros Hl; apply Hg'; unfold MIN_MATCH; lia|lia].
Qed.
End DeflateTaintLz.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Definition Bx (B : Z -> Prop) (lo hi : Z) : Z -> Prop := fun i => B i \/ lo <= i < hi.

Lemma Bx_mono (B B' : Z -> Prop) lo hi lo' hi' i :
  (B i -> B' i) -> lo' <= lo -> hi <= hi' -> Bx B lo hi i -> Bx B' lo' hi' i.
Proof. unfold Bx. intros HB Hl Hh [X|X]; [left; auto|right; lia]. Qed.

Lemma rel_Bx_merge W C B bnd ms pm s1 s2 lo mid hi :
  REL W C (Bx (Bx B lo mid) mid hi) bnd ms pm s1 s2 -> lo <= mid <= hi -> REL W C (Bx B lo hi) bnd ms pm s1 s2.
Proof.
  intros R H. eapply rel_weaken; [exact R|intros i X; exact X| |lia].
  intros i. unfold Bx. intros [X|X]; [left; left; exact X|].
  destruct (Z_lt_le_dec i mid); [left; right; lia | right; lia].
Qed.
Lemma rel_Bx_same W C B bnd ms pm s1 s2 lo :
  REL W C B bnd ms pm s1 s2 -> REL W C (Bx B lo lo) bnd ms pm s1 s2.
Proof. intros R. eapply rel_weaken; [exact R|intros i X; exact X| |lia]. unfold Bx. intros i [X|X]; [exact X|lia]. Qed.


Section RelFacts.
  Variable W : Z -> Prop.
Variable C : Z -> Prop.
Variable B : Z -> Prop.
Variable bnd : Z.
Variable ms : bool.
Variable pm : bool.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
  Hypothesis R : REL W C B bnd ms pm s1 s2.
  Let EC := r_clean _ _ _ _ _ _ _ _ R.
  Lemma rel_pending : ds_pending s2 = ds_pending s1. Proof. symmetry. apply (clean_eq_fieldT ds_pending _ _ EC). reflexivity. Qed.
  Lemma rel_pending_out : ds_pending_out s2 = ds_pending_out s1. Proof. symmetry. apply (clean_eq_fieldT ds_pending_out _ _ EC). reflexivity. Qed.
  Lemma rel_bi_buf : ds_bi_buf s2 = ds_bi_buf s1. Proof. symmetry. apply (clean_eq_fieldT ds_bi_buf _ _ EC). reflexivity. Qed.
  Lemma rel_bi_valid : ds_bi_valid s2 = ds_bi_valid s1. Proof. symmetry. apply (clean_eq_fieldT ds_bi_valid _ _ EC). reflexivity. Qed.
  Lemma rel_sym_next : ds_sym_next s2 = ds_sym_next s1. Proof. symmetry. apply (clean_eq_fieldT ds_sym_next _ _ EC). reflexivity. Qed.
  Lemma rel_lbs : ds_lit_bufsize s2 = ds_lit_bufsize s1. Proof. symmetry. apply (clean_eq_fieldT ds_lit_bufsize _ _ EC). reflexivity. Qed.
  Lemma rel_strm : ds_strm s2 = ds_strm s1. Proof. symmetry. apply (clean_eq_fieldT ds_strm _ _ EC). reflexivity. Qed.
  Lemma rel_level : ds_level s2 = ds_level s1. Proof. symmetry. apply (clean_eq_fieldT ds_level _ _ EC). reflexivity. Qed.
  Lemma rel_strstart : ds_strstart s2 = ds_strstart s1. Proof. symmetry. apply (clean_eq_fieldT ds_strstart _ _ EC). reflexivity. Qed.
  Lemma rel_lookahead : ds_lookahead s2 = ds_lookahead s1. Proof. symmetry. apply (clean_eq_fieldT ds_lookahead _ _ EC). reflexivity. Qed.
  Lemma rel_status : ds_status s2 = ds_status s1. Proof. symmetry. apply (clean_eq_fieldT ds_status _ _ EC). reflexivity. Qed.
  Lemma rel_wrap : ds_wrap s2 = ds_wrap s1. Proof. symmetry. apply (clean_eq_fieldT ds_wrap _ _ EC). reflexivity. Qed.
  Lemma rel_last_flush : ds_last_flush s2 = ds_last_flush s1. Proof. symmetry. apply (clean_eq_fieldT ds_last_flush _ _ EC). reflexivity. Qed.
  Lemma rel_block_start : ds_block_start s2 = ds_block_start s1. Proof. symmetry. apply (clean_eq_fieldT ds_block_start _ _ EC). reflexivity. Qed.
  Lemma rel_match_length : ds_match_length s2 = ds_match_length s1. Proof. symmetry. apply (clean_eq_fieldT ds_match_length _ _ EC). reflexivity. Qed.
  Lemma rel_prev_length : ds_prev_length s2 = ds_prev_length s1. Proof. symmetry. apply (clean_eq_fieldT ds_prev_length _ _ EC). reflexivity. Qed.
  Lemma rel_insert : ds_insert s2 = ds_insert s1. Proof. symmetry. apply (clean_eq_fieldT ds_insert _ _ EC). reflexivity. Qed.
  Lemma rel_match_available : ds_match_available s2 = ds_match_available s1. Proof. symmetry. apply (clean_eq_fieldT ds_match_available _ _ EC). reflexivity. Qed.
End RelFacts.





Lemma put_byte_pending s c : ds_pending (put_byte s c) = ds_pending s + 1.
Proof. reflexivity. Qed.
Lemma put_short_pending s w : ds_pending (put_short s w) = ds_pending s + 2.
Proof. unfold put_short. rewrite !put_byte_pending. lia. Qed.
Lemma bi_valid_put_byte s c : ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma bi_buf_put_byte s c : ds_bi_buf (put_byte s c) = ds_bi_buf s. Proof. reflexivity. Qed.
Lemma bi_valid_put_short s w : ds_bi_valid (put_short s w) = ds_bi_valid s. Proof. reflexivity. Qed.
Lemma bi_buf_put_short s w : ds_bi_buf (put_short s w) = ds_bi_buf s. Proof. reflexivity. Qed.
Lemma clean_put_byte s c : clean (put_byte s c) = set_pending (clean s) (ds_pending s + 1).
Proof. reflexivity. Qed.

Lemma INV_put_byte s c : INV s -> INV (put_byte s c).
Proof.
  intros I. pose proof (iv_pend s I). unfold put_byte. apply INV_set_pending; [dsr; lia|dsr; lia|].
  destruct I; constructor; dsr; try assumption. rewrite arr_len_set. assumption.
Qed.
Lemma INV_put_short s w : INV s -> INV (put_short s w).
Proof. intros I. unfold put_short. apply INV_put_byte, INV_put_byte, I. Qed.

Lemma put_byte_rel W C B bnd ms pm s1 s2 c :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (put_byte s1 c))) bnd ms pm (put_byte s1 c) (put_byte s2 c).
Proof.
  intros R. rewrite put_byte_pending. pose proof (rel_pending _ _ _ _ _ _ _ _ R) as Ep.
  unfold put_byte. dsr. rewrite Ep. apply rel_set_pending.
  eapply rel_set_pending_buf; [exact R|].
  eapply aeq_mono; [exact (aeq_set B _ _ (ds_pending s1) (wrap8 c) (r_pb _ _ _ _ _ _ _ _ R))|].
  unfold Bx. intros i [X|X]; [left; exact X|right; lia].
Qed.

Lemma put_short_rel W C B bnd ms pm s1 s2 w :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (put_short s1 w))) bnd ms pm (put_short s1 w) (put_short s2 w).
Proof.
  intros R. rewrite put_short_pending. unfold put_short.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.land w 255) R) as R1.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.shiftr (wrap16 w) 8) R1) as R2.
  rewrite !put_byte_pending in R2. apply (rel_Bx_merge _ _ _ _ _ _ _ _ _ (ds_pending s1 + 1)); [|lia].
  replace (ds_pending s1 + 2) with (ds_pending s1 + 1 + 1) by lia. exact R2.
Qed.


Ltac bnorm := dsr; rewrite ?bi_valid_put_short, ?bi_buf_put_short, ?bi_valid_put_byte, ?bi_buf_put_byte,
                           ?put_short_pending, ?put_byte_pending in *; dsr.





Lemma send_bits_pending s v l :
  ds_pending (send_bits s v l) = (if Z.ltb (Buf_size - l) (ds_bi_valid s) then ds_pending s + 2 else ds_pending s).
Proof. unfold send_bits. destruct (Z.ltb _ _); bnorm; reflexivity. Qed.
Lemma INV_send_bits s v l : INV s -> INV (send_bits s v l).
Proof. intros I. unfold send_bits. destruct (Z.ltb _ _); repeat first [apply INV_set_bi_valid | apply INV_set_bi_buf | apply INV_put_short]; exact I. Qed.
Lemma send_bits_rel W C B bnd ms pm s1 s2 v l :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (send_bits s1 v l))) bnd ms pm (send_bits s1 v l) (send_bits s2 v l).
Proof.
  intros R. pose proof (rel_bi_valid _ _ _ _ _ _ _ _ R) as Ev. pose proof (rel_bi_buf _ _ _ _ _ _ _ _ R) as Eb.
  rewrite send_bits_pending. unfold send_bits. rewrite Ev, Eb.
  destruct (Z.ltb (Buf_size - l) (ds_bi_valid s1)); bnorm; rewrite ?Ev, ?Eb.
  - apply rel_set_bi_valid. apply rel_set_bi_buf.
    match goal with |- REL _ _ _ _ _ _ (put_short (set_bi_buf s1 ?x) _) _ =>
      pose proof (put_short_rel _ _ _ _ _ _ _ _ x (rel_set_bi_buf _ _ _ _ _ _ _ _ x R)) as R1 end.
    rewrite put_short_pending in R1. dsr. exact R1.
  - apply rel_Bx_same. apply rel_set_bi_valid. apply rel_set_bi_buf. exact R.
Qed.

Lemma bi_flush_pending s :
  ds_pending (bi_flush s) = (if Z.eqb (ds_bi_valid s) 16 then ds_pending s + 2 else if Z.leb 8 (ds_bi_valid s) then ds_pending s + 1 else ds_pending s).
Proof. unfold bi_flush. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; bnorm; reflexivity. Qed.
Lemma bi_flush_pending_le s : ds_pending s <= ds_pending (bi_flush s) <= ds_pending s + 2.
Proof. rewrite bi_flush_pending. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; lia. Qed.
Lemma INV_bi_flush s : INV s -> INV (bi_flush s).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p'2g0000S10g0022S11f0O1g00\9g00\VS12f1O1g003mS13g004KS14Q14Q14Q14g0050O1O1O1S15O1O1O2g00<CS16Q16Q11Q16Q10f0g00^6S17g00_WS18g00a6S19f3g00bMS1:f3O1O2g00=^S1;O2Q1;O2Q16Q10g00=AS1<Q13Q15O1S1=Q12f3O1O2Q17Q18g00ckS1>f3Q1:f3O1O2S1?g00eHS1@Q1:Q1?O1Q1=O2S1AO2S1Bg00ehS1CQ12Q1BO1Q1=O2S1DO2f3n0100000020100n0100000020001O1f0g00fES1EQ18Q19f2Q1:f2O1O2S1FQ1;O2Q1;g00gmS1GQ1FQ1;g00iSf2Q1:f2O1f1O3O3O3Q1<Q1=Q12f2O1O2Q16Q16Q11Q16Q10f0Q17Q18Q1>f4Q1:f4O1O2S1HQ1@Q1:Q1HO1Q1=O2O2S1IQ1CQ12Q1IO1Q1=O2O2f4n0100000020100O1f0Q1EQ1BQ1DQ1GQ1?Q1Ag00k9f3Q1:f3O1f2O3O3O3f2i201bn0112001020100pB2120n0112001020001pB2120Q11g00l^f1O1O1ei211IpB0121i221spB0122o").
Qed.
Lemma bi_flush_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (bi_flush s1) (bi_flush s2).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p%2p'2g001TS10p-0pB1000Q10p-0pB1000Q10p-0pB1000Q10g00<CS11Q11g0000S12Q12g00n4S13f7f6f5f4f3f2f1f0O8g00oQf8f7f6f5f4f3f2f1f0O9g005US14Q10g00\VS15f1O1Q15f2O1O3g0116f9f8f7f6f5f4f3f2f1O9Q14Q10g00bMS16f2O1Q16f3O1O3g003OS17Q10Q11Q10g00\9S18Q15f4O1g003mS19g004KS1:Q1:Q1:Q1:g0050S1;O1O1O1S1<O1O1S1=O2S1>g012YS1?g0136S1@f4O1Q19Q1:Q1;O1O1S1AO2Q11Q10g00=AS1BQ19Q1<O1S1CQ15f4O1O2Q1?Q1@f4O1Q19Q1;O1O2Q1@f4O1n0100000020000n0100000020000S1DQ10Q13f;f:g014US1Ef9Q1@f5O1f0O3f8f7f6g00l^S1Ff5O1Q1Ff4O1O8i201zpB0120Q17Q10Q15f4O1Q10Q13f;f:Q1Ef9Q1@f5O1Q11Q10Q18Q15f5O1Q1=O2S1GQ1?Q1@f5O1Q1AO2S1HQ11Q10Q1BQ1CQ15f5O1O2S1IQ1?Q1@f5O1Q19Q1;O1O2Q1@f5O1n0100000020000n0100000020000O3S1Jf8f7f6Q11Q12Q1Gg00^6S1Kg00_WS1Lg00a6S1Mf5Q16f5O1O2S1Ng00=^S1OO2S1PQ1OO2S1QQ11Q12Q1IQ1KQ1Lg00ckS1Rf5Q16f5O1O2S1Sg00eHS1TQ16Q1SO1Q1CO2O2S1Ug00ehS1VQ15Q1UO1Q1CO2O2f5n0100000020100n0100000020001S1WQ11Q12Q18f0Q1=O2Q1KQ1LQ1Mf4Q16f4O1O2Q1OO2Q1OO2Q11Q12Q1BQ1Cf0O2Q1KQ1LQ1Rf4Q16f4O1O2S1XQ1TQ16Q1XO1Q1CO2O2S1YQ1VQ15Q1YO1Q1CO2O2f4n0100000020100n0100000020001O8pB0120Q17Q10Q16f4O1Q10Q13f;f:Q1Jf8f7f6Q1WQ11Q12Q1GQ1KQ1LQ1Mf4f0O2Q1OO2Q1OO2Q11Q12Q1IQ1KQ1LQ1Rf4f0O2S1ZQ1TQ16Q1ZO1Q1CO2O2S1[Q1VQ15Q1[O1Q1CO2O2f4n0100000020000n0100000020001O8pB0120Q1>Q11Q11Q13f<f;Q1Ef:Q1@f6O1Q11Q10f0Q1?Q1@f6O1Q1AO2S1\Q11Q10Q1BQ1CQ15f6O1O2S1]Q1?Q1@f6O1Q19Q1;O1O2S1^Q1@f6O1n0100000020000n0100000020000O3f9f8f7Q11Q12f0Q1KQ1LQ1Mf6Q16f6O1O2S1_Q1OO2Q1OO2Q11Q12Q1]Q1KQ1LQ1Rf6Q16f6O1O2S1`Q1TQ16Q1`O1S1aQ1CO2O2S1bQ1VQ15Q1bO1Q1CO2O2S1cf6n0100000020100n0100000020001Q11Q12f0Q1KQ1LQ1Mf5Q16f6O1O2S1dQ1OO2Q1OO2Q11Q12Q1]Q1KQ1LQ1Rf5Q16f6O1O2S1eQ1TQ16Q1eO1S1fQ1CO2O2S1gQ1VQ15Q1gO1Q1CO2O2S1hf5n0100000020100n0100000020001O8f0g0160S1if;f:Q1Ef9Q1@f5O1Q1HO3S1jf8f7f6Q1PQ1LQ1Mf4Q16f5O1O2S1kQ1OO2S1lQ1Og017XS1mf;f:Q1jf8f7f6Q1NQ1kQ1Og019>f;f:f9f8f7f6f5f4Q16f5O1f3O:Q13f;f:Q1Ef9Q1@f5O1Q1@Q1NO1O3f8f7f6Q1NQ1kO8g01:dS1nQ10Q1@Q1_O1Q10Q13f=f<Q1Ef;Q1@f7O1f0O3f:f9f8Q1Mf7Q16f7O1O2Q1Mf6Q16f7O1O2O8pB0120f0Q1\g01;@f6Q16f6O1O2O6Q13f<f;Q1Ef:Q1@f6O1Q1\O3f9f8f7Q1_Q1dO8f0i212R1pB2121pB2121O:O:Q13f;f:Q1jf8f7f6Q1QQ1KQ1lQ1OO2O8S1oeQ1oeQ1oeQ1oeQ1IQ11Q11Q13f=f<Q1Ef;Q1@f7O1Q11Q10f0Q1?Q1@f7O1Q19Q1;O1O2S1pQ1@f7O1n0100000020000O3f:f9f8Q11Q12f0Q1KQ1LQ1Rf7Q16f7O1O2S1qQ1TQ16Q1qO1Q1CO2O2S1rQ1VQ15Q1rO1Q1CO2O2f7n0100000020100Q11Q12f0Q1KQ1LQ1Rf6Q16f7O1O2S1sQ1TQ16Q1sO1Q1CO2O2S1tQ1VQ15Q1tO1Q1CO2O2f6n0100000020100O8f0Q17Q10Q15f6O1Q10Q13f=f<Q1Ef;Q1@f7O1Q1pO3S1uf:f9f8Q1KQ1rQ1Vf0Q1CO2S1vO2Q1KQ1tQ1VQ15Q1sO1Q1CO2O2O8pB0120Q17Q10Q15f5O1Q10Q13f=f<Q1uf:f9f8Q1KQ1rQ1VQ15f7O1Q1CO2S1wO2Q1KQ1tQ1vO2O8pB0120Q17Q10Q16f6O1Q10Q13f=f<Q1uf:f9f8Q1KQ1LQ1qQ1Tf0Q1CO2S1xO2Q1wO2Q1KQ1tQ1VQ15f6O1Q1CO2S1yO2O8pB0120Q17Q10Q16f5O1Q10Q13f=f<Q1uf:f9f8Q1KQ1LQ1qQ1TQ16f7O1Q1CO2O2Q1wO2S1zQ1KQ1LQ1sQ1xO2S1{Q1yO2O8pB0120Q17Q10Q15f6O1Q10Q13f=f<Q1uf:f9f8Q1zQ1KQ1LQ1sQ1TQ16f6O1Q1CO2S1|O2Q1vO2O8pB0120Q17Q10Q16f6O1Q10Q13f=f<Q1uf:f9f8Q1zQ1KQ1{Q1wO2O8pB0120Q1if<f;Q1Ef:Q1@f6O1Q1^O3S1}f9f8f7Q1LQ1`Q1|O2S1~Q1LQ1eQ1|O2Q1yQ1mf<f;Q1}f9f8f7Q1`Q1eQ1|g01<jf<f;f:f9f8f7f6f5Q16f6O1f4O:Q13f<f;Q1Ef:Q1@f6O1Q1@Q1`O1O3f9f8f7Q1`Q1eO8Q1nQ10Q1@Q1qO1Q10Q13f>f=Q1Ef<Q1@f8O1f0O3f;f:f9Q1Rf8Q16f8O1O2Q1Rf7Q16f8O1O2O8pB0120f0Q1pg01>Of7Q16f7O1O2O6Q13f=f<Q1uf:f9f8Q1qQ1sO8f0pB2121pB2121O:O:Q16f5O1f2O6Q15f5O1f3O6Q13f<f;Q1}f9f8f7Q1KQ1~Q1yO2Q1KQ1LQ1eQ1TQ16f5O1Q1CO2O2Q1VQ15f5O1Q1CO2O2O8S20eQ20eQ1fg01@8S21f5Q16f6O1O2O6Q1aQ21f6Q16f6O1O2O6Q15Q1eO1g01A`S22f5Q16f6O1O2O6Q15Q1`O1Q22f6Q16f6O1O2O6Q13f<f;Q1}f9f8f7Q1cQ1hO8S23eQ23eg01CJf<f;f:f9f8f7f6f5Q1@f6O1f4O:Q13f<f;Q1Ef:Q1@f6O1Q1@f6O1O3f9f8f7f6f5O8S24eQ24eQ24eQ24ei221bn0112201020101pB2122n0112201020101pB2122Q16f3O1f0O6Q15f3O1f1O6Q13f:f9Q1Ef8Q1@f4O1Q1DO3f7f6f5Q1Ff4O1Q1Ff3O1O8eQ1@Q1Ff4O1O1g01Dnf4O1O6i232EbpB2123i242EvpB2124i251RpB0125i262s2pB0126i272s1pB0127i282pmpB0128i292mspB0129i2:3bndpB012:i2;1BpB012;i2<1CpB012<i2=1WpB012=o").
Qed.

Lemma bi_flush_frame s : exists p bb bv, bi_flush s = set_bi_valid (set_bi_buf (set_pending (set_pending_buf s (ds_pending_buf (bi_flush s))) p) bb) bv
  /\ p = ds_pending (bi_flush s).
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p%2p'2g0000S10g00\9g00\VS11f0O1g003mS12g004KS13Q13Q13Q13g0050S14O1O1O1S15O1O1O2g00<CS16Q16g01FWS17g001TS18Q18Q17Q18Q18Q17Q18Q18g01G1S19g005US1:Q10Q16Q10f3g00^6S1;g00_WS1<g01GLS1=g01HlS1>Q1=Q1>f5g01JPS1?Q18g01KfS1@f5O1g0136S1Af5O1g01MIS1Bg01N]S1Cg00bMS1Df5O1Q12g01O;S1EQ1EQ1EQ1EQ1EQ1EQ1EQ14O1O1O1O1O1O1O1O1S1FO2O1O4O2S1Gg012YS1HQ1AQ1GO1Q12Q14O1O2O2S1IQ1?Q18Q1@Q1IO1Q1AQ1IO1Q1Bg00eHS1Jg01O`S1KQ1Df5O1O1Q12Q15O1S1LO2O1O4O2S1MQ1HQ1AQ1MO1Q12Q14O1O2O2g00=^S1NO2Q1NO2Q16Q10g00=AS1OQ1LQ11f5O1O2Q1;Q1<Q1=Q1>f5Q1?Q18Q1@f5O1Q1Af5O1Q1BQ1Df5O1O1O4O2S1PQ1HQ1AQ1PO1Q12Q14O1O2O2S1QQ1JQ1DQ1QO1Q1LO2O2S1Rg00ehS1SQ11Q1RO1Q1LO2O2S1Tf5n0100000020100n0100000020101S1UQ1;Q1<Q1=Q1>f5Q1@Q1UO1O2f2O2f1O2f0O2O3Q1:Q18f2Q1AQ1UO1O3O2i202bvpB0120O2i212bbpB0121O2i221ppB0122O2f0g01Q5S1VQ18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>Q1=Q1>f4Q1?Q18Q1@f4O1Q1Af4O1Q1BQ1CQ1Df4O1Q1FO2O1O4S1WO2S1XQ1HQ1Af4O1Q12Q14O1O2S1YO2Q1?Q18Q1WQ1YQ1BQ1JQ1KQ1Df4O1O1Q1LO2O1S1ZO4S1[O2Q1HQ1YQ12Q14O1O2S1\O2Q1NO2Q1NO2Q1;Q1<Q1=Q1>f4Q1[O2f2O2f1O2f0O2O3Q1:Q18f2Q1\O3O2pB0120O2pB0121O2pB0122Q1HQ1HQ1Af1O1Q12Q14O1O2S1]Q12Q14O1O2S1^Q1VQ18Q18Q17Q18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>Q1=Q1>f3Q1?Q18Q1@f3O1Q1Af3O1Q1BQ1CQ1Df3O1Q1FO2O1O4S1_O2Q1HQ1Af3O1Q12Q14O1O2S1`O2Q1?Q18Q1_Q1`Q1BQ1JQ1KQ1Df3O1O1Q1LO2O1O4S1aO2Q1HQ1`Q12Q14O1O2S1bO2Q1NO2Q1NO2Q1;Q1<Q1=Q1>f3Q1aO2Q1bO2f1O2f0O2O3Q1:Q18Q1bQ1bO3O2pB0120O2pB0121Q1NQ1VQ18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>Q1=Q1>f2Q1?Q18Q1@f2O1Q1Af2O1Q1BQ1CQ1Df2O1Q1FO2O1O4S1cO2Q1HQ1Af2O1Q12Q14O1O2S1dO2Q1?Q18Q1cQ1dQ1BQ1JQ1KQ1Df2O1O1Q1LO2O1O4S1eO2Q1HQ1dQ12Q14O1O2S1fO2Q1NO2Q1NO2Q1;Q1<Q1=Q1>f2Q1eO2Q1fO2Q1NO2f0O2O3Q1:Q18Q1fQ1fO3O2pB0120Q1Ng01QOS1gQ1:Q10Q1;Q1<Q1=Q1>Q1=Q1>f1Q1?Q18Q1@f1O1Q1Af1O1Q1BQ1CQ1Df1O1Q1FO2O1O4S1hO2Q1]O2Q1?Q18Q1hQ1]Q1BQ1JQ1KQ1Df1O1O1Q1LO2O1O4S1iO2Q1^O2Q1NO2Q1NO2Q1;Q1<Q1=Q1>f1Q1iO2Q1^O2Q1NO2Q1NO2S1jO3Q1:Q18Q1^Q1^O3g00AYS1kQ10Q1jO2Q1kQ18Q1^O2O4O4O4O4Q17Q18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>Q1=Q1XQ1HQ1AQ1XO1Q12Q14O1O2O2S1lQ1?Q18Q1@Q1lO1Q1AQ1lO1Q1ZO4O2S1mQ1HQ1AQ1mO1Q12Q14O1O2O2Q1NO2Q1NO2S1nQ1;Q1<Q1=Q1>f4Q1@Q1nO1O2f2O2f1O2f0O2O3Q1:Q18f2Q1AQ1nO1O3O2pB0120O2pB0121O2pB0122O2S1oeQ1oeQ1OQ1LQ11f1O1O2Q16Q16Q17Q18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10Q16Q10f3Q1;Q1<Q1=Q1>f6Q1?Q18Q1@f6O1Q1Af6O1Q1BQ1Df6O1O1O4O2S1pQ1HQ1AQ1pO1Q12Q14O1O2O2S1qQ1JQ1DQ1qO1Q1LO2O2S1rQ1SQ11Q1rO1Q1LO2O2f6n0100000020100S1sQ1;Q1<Q1=Q1>f6Q1@Q1sO1O2f2O2f1O2f0O2O3Q1:Q18f2Q1AQ1sO1O3O2pB0120O2pB0121O2pB0122O2f0Q1VQ18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10Q1;Q1<Q1=Q1PQ1HQ1Af5O1Q12Q14O1O2S1tO2Q1JQ1Df5O1Q1LO2O2Q1SQ11f5O1Q1LO2O2Q1;Q1<Q1=Q1Pf2O2f1O2f0O2O3Q1:Q18f2Q1tO3O2pB0120O2pB0121O2pB0122Q1dQ1VQ18Q18Q17Q18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>f4Q1?Q18Q1@f4O1Q1Af4O1Q1BQ1Df4O1O1O4O2Q1YO2S1uQ1JQ1Df4O1Q1LO2O2Q1SQ11f4O1Q1LO2O2Q1;Q1<Q1uf1O2f0O2O3Q1:Q18Q1YQ1YO3O2pB0120O2pB0121Q1JQ1Df2O1Q1LO2S1vQ1VQ18Q18Q19Q1:Q10Q1;Q1<Q1=Q1>f3Q1?Q18Q1@f3O1Q1Af3O1Q1BQ1Df3O1O1O4O2Q1`O2Q1JQ1Df3O1Q1LO2O2S1wQ1SQ11f3O1Q1LO2O2Q1;Q1wf0O2O3Q1:Q18Q1`Q1`O3O2pB0120Q1SQ11f2O1Q1LO2S1xQ1gQ1:Q10Q1;Q1<Q1=Q1>f2Q1?Q18Q1@f2O1Q1Af2O1Q1BQ1Df2O1O1O4O2Q1dO2Q1vO2Q1xO2S1yQ1yO3Q1:Q18Q1dQ1dO3Q1kQ10Q1yO2Q1kQ18Q1dO2O4O4O4O4Q17Q18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10Q1TQ1;Q1<Q1=Q1>f5Q1@Q1TO1O2f2O2f1O2f0O2O3Q1:Q18f2Q1AQ1TO1O3O2pB0120O2pB0121O2pB0122O2S1zeQ1zeQ1VQ18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10f5Q1;Q1<Q1=Q1>f5Q1@f5O1O2f2O2f1O2f0O2O3Q1:Q18f2Q1Af5O1O3O2pB0120O2pB0121O2pB0122S1{Q1Af2O1Q1VQ18Q18Q17Q18Q18Q19Q1:Q10f4Q1;Q1<Q1=Q1>f4Q1@f4O1O2Q1Af4O1O2f1O2f0O2O3Q1:Q18Q1Af4O1Q1Af4O1O3O2pB0120O2pB0121Q1Df2O1Q1VQ18Q18Q19Q1:Q10f3Q1;Q1<Q1=Q1>f3Q1@f3O1O2Q1Af3O1O2Q1Df3O1O2f0O2O3Q1:Q18Q1Af3O1Q1Af3O1O3O2pB0120Q11f2O1Q1gQ1:Q10f2Q1;Q1<Q1=Q1>f2Q1@f2O1O2Q1Af2O1O2Q1Df2O1O2Q11f2O1O2O3Q1:Q18Q1Af2O1Q1Af2O1O3Q10Q1:Q10f0Q1;Q1<Q1=Q1>f0Q1@f0O1O2Q1Af0O1O2Q1Df0O1O2Q11f0O1O2O3f2Q18g01QjS1|Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1|Q18Q1|Q1|Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1|Q1|Q1|Q1|Q1|Q1|Q18Q18Q18Q1|Q1|Q18Q18Q1|Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18g01S<S1}g01TMS1~Q1}O1Q1~Q1}O1Q1~Q1}O1Q1~Q1}O1g01ToQ1kQ10Q1;Q1<Q1=Q1>g01VKfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OrS20Q1@Q20O1O2Q1AQ20O1O2Q1DQ20O1O2Q11Q20O1O2O2i237ds_strmpB0123i24Bds_pending_buf_blkpB0124i25;ds_head_blkpB0125i26;ds_prev_blkpB0126i27=ds_window_blkpB0127i28;ds_self_blkpB0128i29=ds_high_waterpB0129i2:;ds_bi_validpB012:i2;9ds_bi_bufpB012;i2<9ds_insertpB012<i2=:ds_matchespB012=i2>=ds_static_lenpB012>i2?:ds_opt_lenpB012?i2@:ds_sym_endpB012@i2A;ds_sym_nextpB012Ai2B>ds_lit_bufsizepB012Bi2C8ds_depthpB012Ci2D;ds_heap_maxpB012Di2E;ds_heap_lenpB012Ei2F7ds_heappB012Fi2G;ds_bl_countpB012Gi2H>ds_bl_max_codepB012Hi2I=ds_d_max_codepB012Ii2J=ds_l_max_codepB012Ji2K=ds_bl_tree_dlpB012Ki2L=ds_bl_tree_fcpB012Li2M?ds_dyn_dtree_dlpB012Mi2N?ds_dyn_dtree_fcpB012Ni2O?ds_dyn_ltree_dlpB012Oi2P?ds_dyn_ltree_fcpB012Pi2Q=ds_nice_matchpB012Qi2R=ds_good_matchpB012Ri2S;ds_strategypB012Si2T8ds_levelpB012Ti2UAds_max_lazy_matchpB012Ui2VCds_max_chain_lengthpB012Vi2W>ds_prev_lengthpB012Wi2X<ds_lookaheadpB012Xi2Y>ds_match_startpB012Yi2Z;ds_strstartpB012Zi2[Bds_match_availablepB012[i2\=ds_prev_matchpB012\i2]?ds_match_lengthpB012]i2^>ds_block_startpB012^i2_=ds_hash_shiftpB012_i2`<ds_hash_maskpB012`i2a<ds_hash_bitspB012ai2b<ds_hash_sizepB012bi2c8ds_ins_hpB012ci2d7ds_headpB012di2e7ds_prevpB012ei2f>ds_window_sizepB012fi2g9ds_windowpB012gi2h9ds_w_maskpB012hi2i9ds_w_bitspB012ii2j9ds_w_sizepB012ji2k=ds_last_flushpB012ki2l9ds_methodpB012li2m:ds_gzindexpB012mi2n9ds_gzheadpB012ni2o7ds_wrappB012oi2p:ds_pendingpB012pi2q>ds_pending_outpB012qi2rCds_pending_buf_sizepB012ri2s>ds_pending_bufpB012si2t9ds_statuspB012tfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Ori2u1dn0112u0001r112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123Q1kQ18Q1Af2O1O2O4O4O4O4Q17Q18Q1{O2S21eQ21ei2v1bn0112v01020101pB212vn0112v01020101pB212vQ17Q18Q18Q17Q18Q18Q17Q18Q18Q19Q1:Q10g00l^S22f3O1Q1;Q1<Q1=Q1>f3Q1@Q22f3O1O1O2f2O2f1O2f0O2O3Q1:Q18f2Q1AQ22f3O1O1O3O2pB0120O2pB0121O2pB0122O2ei2w1spB012wo").
Qed.

Lemma bi_windup_pending s :
  ds_pending (bi_windup s) = (if Z.ltb 8 (ds_bi_valid s) then ds_pending s + 2 else if Z.ltb 0 (ds_bi_valid s) then ds_pending s + 1 else ds_pending s).
Proof. unfold bi_windup. destruct (Z.ltb 8 _); [|destruct (Z.ltb 0 _)]; bnorm; reflexivity. Qed.
Lemma INV_bi_windup s : INV s -> INV (bi_windup s).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintBits ()) [] "p%1p'2g0000S10g0022S11f0O1g00><S12g003mg004KS13Q13Q13g0050O1O1O1O1g00\VS14f1O1O2g00<CS15Q15Q11g00^6S16g00_WS17Q15Q10f0g00a6S18f3g00bMS19f3O1O2Q15Q10Q12g00=^S1:Q14f3O1O2g00ckS1;f3Q19f3O1O2S1<f3n0100000020000n0100000020000Q1:O2Q1:O2O1f0g00fES1=Q17Q18f2Q19f2O1O2S1>Q1:O2Q1:g00gmS1?Q1>Q1:g00iSf2Q19f2O1f1O3O3O3Q12Q1:Q14f2O1O2Q15Q15Q11Q16Q17Q15Q10f0Q1;f4Q19f4O1O2f4n0100000020000Q1:O2Q1:O2O1f0Q1=Q17Q1<Q1:O2Q1:Q1?Q1<Q1:g00k9f3Q19f3O1f2O3O3O3Q1=Q17f3Q1:O2Q1:Q1?f3Q1:f2O3O3i201bn0112000020000pB2120n0112000020001pB2120Q11g01Wof1O1O1ei211IpB0121i221spB0122o").
Qed.
Lemma bi_windup_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_windup s1))) bnd ms pm (bi_windup s1) (bi_windup s2).
Proof.
  intros R. pose proof (rel_bi_valid _ _ _ _ _ _ _ _ R) as Ev. pose proof (rel_bi_buf _ _ _ _ _ _ _ _ R) as Eb.
  rewrite bi_windup_pending. unfold bi_windup. rewrite Ev, Eb.
  destruct (Z.ltb 8 (ds_bi_valid s1)); [|destruct (Z.ltb 0 (ds_bi_valid s1))]; bnorm; rewrite ?Ev, ?Eb.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_short_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_short_pending in R1. exact R1.
  - apply rel_set_bi_valid. apply rel_set_bi_buf. pose proof (put_byte_rel _ _ _ _ _ _ _ _ (ds_bi_buf s1) R) as R1. rewrite put_byte_pending in R1. exact R1.
  - apply rel_Bx_same. apply rel_set_bi_valid. apply rel_set_bi_buf. exact R.
Qed.





Lemma arr_slice_length' (a : arr) ofs n : 0 <= n -> zlength (arr_slice a ofs n) = n.
Proof. intros Hn. rewrite arr_slice_length; lia. Qed.
Lemma zlength_rev_append {A} (l r : list A) : zlength (List.rev_append l r) = zlength l + zlength r.
Proof. rewrite List.rev_append_rev, zlength_app. unfold zlength. rewrite List.length_rev. lia. Qed.


Definition lzv (s : deflate_state) :=
  (ds_status s, ds_pending_buf_size s, ds_pending_out s, ds_wrap s, ds_gzhead s, ds_gzindex s, ds_method s, ds_last_flush s,
   (ds_w_size s, ds_w_bits s, ds_w_mask s, ds_window s, ds_window_size s, ds_prev s, ds_head s, ds_ins_h s,
   (ds_hash_size s, ds_hash_bits s, ds_hash_mask s, ds_hash_shift s, ds_block_start s, ds_match_length s, ds_prev_match s, ds_match_available s,
   (ds_strstart s, ds_match_start s, ds_lookahead s, ds_prev_length s, ds_max_chain_length s, ds_max_lazy_match s, ds_level s, ds_strategy s,
   (ds_good_match s, ds_nice_match s, ds_lit_bufsize s, ds_sym_end s, ds_insert s, ds_high_water s,
   (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s)))))).

Lemma keeps_lzv : keeps lzv true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_pending_out : keeps ds_pending_out true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.



Lemma lzv_fields a b : lzv b = lzv a ->
  ds_status b = ds_status a /\ ds_pending_buf_size b = ds_pending_buf_size a /\ ds_pending_out b = ds_pending_out a /\ ds_wrap b = ds_wrap a /\ ds_gzhead b = ds_gzhead a /\ ds_gzindex b = ds_gzindex a /\ ds_method b = ds_method a /\ ds_last_flush b = ds_last_flush a /\ ds_w_size b = ds_w_size a /\ ds_w_bits b = ds_w_bits a /\ ds_w_mask b = ds_w_mask a /\ ds_window b = ds_window a /\ ds_window_size b = ds_window_size a /\ ds_prev b = ds_prev a /\ ds_head b = ds_head a /\ ds_ins_h b = ds_ins_h a /\ ds_hash_size b = ds_hash_size a /\ ds_hash_bits b = ds_hash_bits a /\ ds_hash_mask b = ds_hash_mask a /\ ds_hash_shift b = ds_hash_shift a /\ ds_block_start b = ds_block_start a /\ ds_match_length b = ds_match_length a /\ ds_prev_match b = ds_prev_match a /\ ds_match_available b = ds_match_available a /\ ds_strstart b = ds_strstart a /\ ds_match_start b = ds_match_start a /\ ds_lookahead b = ds_lookahead a /\ ds_prev_length b = ds_prev_length a /\ ds_max_chain_length b = ds_max_chain_length a /\ ds_max_lazy_match b = ds_max_lazy_match a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a /\ ds_good_match b = ds_good_match a /\ ds_nice_match b = ds_nice_match a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_sym_end b = ds_sym_end a /\ ds_insert b = ds_insert a /\ ds_high_water b = ds_high_water a /\ ds_self_blk b = ds_self_blk a /\ ds_window_blk b = ds_window_blk a /\ ds_prev_blk b = ds_prev_blk a /\ ds_head_blk b = ds_head_blk a /\ ds_pending_buf_blk b = ds_pending_buf_blk a.
Proof.
  intros E. unfold lzv in E.
  repeat match goal with H : (_, _) = (_, _) |- _ => apply pair_equal_spec in H; destruct H as [H ?] end.
  repeat split; assumption.
Qed.


Ltac lzv_rw E :=
  let H := fresh in pose proof (lzv_fields _ _ E) as H;
  repeat match type of H with _ /\ _ => let H1 := fresh in destruct H as [H1 H]; rewrite ?H1 in *; clear H1 end;
  rewrite ?H in *; clear H.

Lemma bi_flush_len s : arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s).
Proof. unfold bi_flush, put_short, put_byte. destruct (Z.eqb _ _); [|destruct (Z.leb _ _)]; dsr; rewrite ?arr_len_set; reflexivity. Qed.

Lemma flush_pending_shape s : 0 <= cs_avail_out (ds_strm s) -> 0 <= ds_pending s -> ds_pending s + 2 < 2 ^ 32 ->
  let s' := bi_flush s in
  let len := Z.min (cs_avail_out (ds_strm s)) (ds_pending s') in
  exists po st,
    flush_pending s = set_pending_out (set_pending (set_strm s' st) (ds_pending s' - len)) po
    /\ cs_input st = cs_input (ds_strm s) /\ cs_next_in st = cs_next_in (ds_strm s) /\ cs_avail_in st = cs_avail_in (ds_strm s)
    /\ cs_avail_out st = cs_avail_out (ds_strm s) - len
    /\ zlength (cs_out_rev st) = zlength (cs_out_rev (ds_strm s)) + len
    /\ 0 <= len <= ds_pending s'
    /\ ((ds_pending s' - len = 0 /\ po = 0) \/ (ds_pending s' - len <> 0 /\ len = cs_avail_out (ds_strm s) /\ po = ds_pending_out s + len) \/ (len = 0 /\ po = ds_pending_out s))
    /\ (len <> 0 -> cs_out_rev st = List.rev_append (arr_slice (ds_pending_buf s') (ds_pending_out s) len) (cs_out_rev (ds_strm s))).
Proof.
  intros A0 P0 P32. pose proof (bi_flush_pending_le s) as Hp1.
  cbv zeta. unfold flush_pending, tr_flush_bits.
  pose proof (k_bi_flush ds_strm true true keeps_strm eq_refl s) as Est.
  pose proof (k_bi_flush ds_pending_out true true keeps_pending_out eq_refl s) as Epo.
  set (s' := bi_flush s) in *. clearbody s'. rewrite Est, Epo. set (p1 := ds_pending s') in *.
  rewrite (wrap32_id p1) by lia.
  set (len := if cs_avail_out (ds_strm s) <? p1 then cs_avail_out (ds_strm s) else p1).
  assert (Hlen : len = Z.min (cs_avail_out (ds_strm s)) p1) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) p1); lia).
  clearbody len. rewrite <- Hlen.
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - exists (ds_pending_out s), (ds_strm s). rewrite L0, Z.sub_0_r.
    split; [subst p1; rewrite <- Est, <- Epo; destruct s'; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros X; exfalso; exact (X eq_refl).
  - unfold cs_emit. dsr. subst p1. destruct (Z.eqb_spec (ds_pending s' - len) 0) as [Z0|Z0]; dsr.
    + eexists 0, _. split; [destruct s'; reflexivity|]. dsr. rewrite zlength_rev_append, arr_slice_length' by lia.
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros _; reflexivity.
    + eexists (ds_pending_out s + len), _. split; [destruct s'; reflexivity|]. dsr. rewrite zlength_rev_append, arr_slice_length' by lia.
      repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia. all: intros _; reflexivity.
Qed.

Lemma INV_upd3 s st p po :
  INV s -> 0 <= cs_avail_in st -> 0 <= cs_avail_out st -> 0 <= p -> (p = 0 -> po = 0) ->
  INV (set_pending_out (set_pending (set_strm s st) p) po).
Proof. intros I A1 A2 P1 P2. destruct I; constructor; dsr; solve [assumption | lia]. Qed.

Lemma INV_flush_pending s : INV s -> ds_pending s + 2 < 2 ^ 32 -> INV (flush_pending s).
Proof.
  intros I P32. pose proof (iv_aout s I) as A0. pose proof (iv_pend s I) as P0. pose proof (iv_ain s I) as AI.
  pose proof (flush_pending_shape s A0 P0 P32) as SH. cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen & Hpo & _).
  rewrite E. pose proof (INV_bi_flush s I) as I'. pose proof (bi_flush_pending_le s) as BL. pose proof (iv_po s I) as PO.
  set (s' := bi_flush s) in *. clearbody s'.
  apply INV_upd3; [exact I'|rewrite Ea; exact AI|rewrite Eo; lia|lia|intros Hp; lia].
Qed.

Lemma rel_upd3 W C B bnd ms pm s1 s2 st p po :
  REL W C B bnd ms pm s1 s2 ->
  REL W C B bnd ms pm (set_pending_out (set_pending (set_strm s1 st) p) po) (set_pending_out (set_pending (set_strm s2 st) p) po).
Proof. intros R. apply rel_set_pending_out, rel_set_pending, rel_set_strm, R. Qed.


Lemma flush_pending_rel W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending (bi_flush s1) <= arr_len (ds_pending_buf s1) ->
  (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i) ->
  (ds_pending_out s1 = 0 \/ ds_pending (bi_flush s1) = ds_pending s1) ->
  REL W C (Bx B (ds_pending s1) (ds_pending (bi_flush s1))) bnd ms pm (flush_pending s1) (flush_pending s2)
  /\ INV (flush_pending s1) /\ INV (flush_pending s2).
Proof.
  intros R I1 I2 PO0 HL PB PZ.
  pose proof (iv_bl s1 I1) as BL1. rewrite BL1 in HL. pose proof (bi_flush_pending_le s1) as PL0.
  assert (P32 : ds_pending s1 + 2 < 2 ^ 32) by lia.
  split; [|split; apply INV_flush_pending; try assumption; rewrite ?(rel_pending _ _ _ _ _ _ _ _ R); exact P32].
  pose proof (bi_flush_rel _ _ _ _ _ _ _ _ R) as R'. pose proof (INV_bi_flush s1 I1) as I1'. pose proof (INV_bi_flush s2 I2) as I2'.
  pose proof (bi_flush_pending_le s1) as PL1.
  pose proof (k_bi_flush ds_strm true true keeps_strm eq_refl s1) as Est.
  pose proof (k_bi_flush ds_pending_out true true keeps_pending_out eq_refl s1) as Epo.
  pose proof (bi_flush_len s1) as Ebl.
  unfold flush_pending, tr_flush_bits.
  set (s1' := bi_flush s1) in *. clearbody s1'. set (s2' := bi_flush s2) in *. clearbody s2'.
  rel_fields R'. rewrite Est, Epo in *.
  pose proof (iv_aout s1 I1) as A0. pose proof (iv_pend s1 I1) as P0.
  rewrite (wrap32_id (ds_pending s1')) by lia.
  set (len := if cs_avail_out (ds_strm s1) <? ds_pending s1' then cs_avail_out (ds_strm s1) else ds_pending s1').
  assert (Hlen : len = Z.min (cs_avail_out (ds_strm s1)) (ds_pending s1')) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (ds_pending s1')); lia).
  clearbody len.
  destruct (Z.eqb_spec len 0) as [L0|L0]; [exact R'|].
  assert (ES : arr_slice (ds_pending_buf s2') (ds_pending_out s1) len = arr_slice (ds_pending_buf s1') (ds_pending_out s1) len).
  { symmetry. apply (aeq_slice _ _ _ _ _ (r_pb _ _ _ _ _ _ _ _ R')); try lia; try (rewrite Ebl, BL1; lia).
    intros k Hk. unfold Bx. destruct PZ as [PO|PE].
    - rewrite PO in *. destruct (Z_lt_le_dec (0 + k) (ds_pending s1)); [left; apply PB; lia|right; lia].
    - left. apply PB. lia. }
  rewrite ES. unfold cs_emit. dsr. rel_fields R'.
  destruct (Z.eqb_spec (ds_pending s1' - len) 0); dsr; rel_fields R'.
  - match goal with |- REL _ _ _ _ _ _ (set_pending_out (set_pending (set_strm (set_pending_out s1' ?a) ?st) ?p) ?po) _ =>
      pose proof (rel_upd3 _ _ _ _ _ _ _ _ st p po (rel_set_pending_out _ _ _ _ _ _ _ _ a R')) as RR end.
    exact RR.
  - match goal with |- REL _ _ _ _ _ _ (set_pending (set_strm (set_pending_out s1' ?a) ?st) ?p) _ =>
      pose proof (rel_set_pending _ _ _ _ _ _ _ _ p (rel_set_strm _ _ _ _ _ _ _ _ st (rel_set_pending_out _ _ _ _ _ _ _ _ a R'))) as RR end.
    exact RR.
Qed.

Lemma putShortMSB_rel W C B bnd ms pm s1 s2 b :
  REL W C B bnd ms pm s1 s2 ->
  REL W C (Bx B (ds_pending s1) (ds_pending (putShortMSB s1 b))) bnd ms pm (putShortMSB s1 b) (putShortMSB s2 b).
Proof.
  intros R. unfold putShortMSB.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.shiftr b 8) R) as R1.
  pose proof (put_byte_rel _ _ _ _ _ _ _ _ (Z.land b 255) R1) as R2.
  rewrite !put_byte_pending in *. apply (rel_Bx_merge _ _ _ _ _ _ _ _ _ (ds_pending s1 + 1)); [exact R2|lia].
Qed.
Lemma INV_putShortMSB s b : INV s -> INV (putShortMSB s b).
Proof. intros I. unfold putShortMSB. apply INV_put_byte, INV_put_byte, I. Qed.
Lemma putShortMSB_pending s b : ds_pending (putShortMSB s b) = ds_pending s + 2.
Proof. unfold putShortMSB. rewrite !put_byte_pending. lia. Qed.
