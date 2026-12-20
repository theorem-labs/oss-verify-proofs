(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeS3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2501 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflate1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflate2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateUpdw_run.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateInit_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateUpdw_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflate_runA () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5icall00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5iregs00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_avail_outC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_wrapC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:RefUpdWin19updw_coreK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState?icset_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState>icset_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_total_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_avail_inC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<ic_total_outC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;InflateArmsBUPDATE_CHECK_bytesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface9arr_sliceC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9ic_outbufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;ic_next_outK47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_checkC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_totalC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState?icset_data_typeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;icset_adlerC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflate_runA6Proofs8dt_modelI47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflate_runA6Proofs6lv_preC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:iset_wsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5shl32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wbitsI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState;iset_windowC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9is_windowC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_wnextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_whaveC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8is_flagsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_lastC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7is_modeK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState:icrc32_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState<iadler32_updC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4TYPEC47Corelib4Init9Datatypes3orbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState4LEN_C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState5COPY_C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflate_runA6Proofs7bk_updwC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflate_runA6Proofs<lv_pre_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma zlength_slice : forall (a : arr) n, 0 <= n -> zlength (arr_slice a 0 n) = n.
Proof. intros a n Hn. rewrite arr_slice_length. lia. Qed.

Lemma bytes_ok_slice : forall (a : arr) n,
  (forall i, 0 <= i < n -> 0 <= arr_get a i < 256) -> bytes_ok (arr_slice a 0 n).
Proof.
  intros a n Hb. unfold bytes_ok. rewrite Forall_forall. intros x Hin.
  apply In_nth with (d := 0) in Hin. destruct Hin as (k & Hk & <-).
  pose proof (arr_slice_length a 0 n) as HL. unfold zlength in HL.
  pose proof (arr_slice_nth a 0 n (Z.of_nat k) 0 ltac:(lia)) as E. unfold ZIface.znth in E.
  rewrite (proj2 (Z.ltb_ge (Z.of_nat k) 0)) in E by lia. rewrite Nat2Z.id in E. rewrite E. apply Hb. lia.
Qed.

Lemma arr_get_of_list : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = ZIface.znth 0 l i.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb, arr_make. rewrite arr_len_init.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; rewrite !andb_true_iff; rewrite !Z.leb_le, !Z.ltb_lt; lia).
  unfold ZIface.znth. rewrite (proj2 (Z.ltb_ge i 0)) by lia. rewrite Z.sub_0_r. reflexivity.
Qed.


Lemma iwf_set_holdbits : forall st h b, 0 <= b < 64 -> 0 <= h < 2 ^ b -> iwf st -> iwf (iset_bits (iset_hold st h) b).
Proof.
  intros st h b Hb Hh H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.
Lemma iwf_set_total : forall st v, 0 <= v < 2 ^ 64 -> iwf st -> iwf (iset_total st v).
Proof.
  intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.
Lemma iwf_set_check : forall st v, 0 <= v < 2 ^ 64 -> iwf st -> iwf (iset_check st v).
Proof.
  intros st v Hv H. unfold iwf, iwfx in *. destruct st; cbn -[Z.pow Z.le Z.lt Z.add Z.sub Z.mul Z.opp arr_get arr_len HEAD SYNC] in *.
  decompose [and] H. repeat apply conj; first [assumption | lia].
Qed.


Definition s_entry (st : inflate_state) : inflate_state :=
  if is_mode st =? TYPE then iset_mode st TYPEDO else st.
Definition W0 (st : inflate_state) (zc : ZCall) : iw :=
  mkW (s_entry st) (icall_of_zcall zc)
      (mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold st) (is_bits st)
            (zlength (zc_input zc)) (zc_avail_out zc) Z_OK).

Lemma s_entry_facts : forall st,
  is_hold (s_entry st) = is_hold st /\ is_bits (s_entry st) = is_bits st /\ is_wsize (s_entry st) = is_wsize st
  /\ is_window (s_entry st) = is_window st /\ is_window_blk (s_entry st) = is_window_blk st
  /\ is_wbits (s_entry st) = is_wbits st /\ is_self_blk (s_entry st) = is_self_blk st
  /\ is_lens (s_entry st) = is_lens st /\ is_work (s_entry st) = is_work st /\ is_codes (s_entry st) = is_codes st
  /\ is_mode (s_entry st) = (if is_mode st =? TYPE then TYPEDO else is_mode st)
  /\ (iwf st -> iwf (s_entry st)).
Proof.
  intros st. unfold s_entry. destruct (Z.eqb_spec (is_mode st) TYPE) as [E|E].
  - repeat (split; [reflexivity|]). apply iwf_set_mode. unfold TYPEDO, HEAD, SYNC; lia.
  - repeat (split; [reflexivity|]). intros H; exact H.
Qed.

Section Model.

  
  Context {St : Type} (hooks : zhooks St).
  Lemma inflate_m_W0 : forall st zc flush,
    inflateStateCheck st = false ->
    inflate_m ivar_ref hooks st zc flush
    = (let '(stop, w) := inf_loop ivar_ref flush (W0 st zc) in
       match stop with
       | SRet rc => sret (w_s w, zret_of_icall (w_c w) rc)
       | SLeave => inf_leave hooks flush w
       end).
  Proof.
    intros st zc flush Hc. unfold inflate_m. rewrite Hc. unfold W0, s_entry.
    destruct (is_mode st =? TYPE); reflexivity.
  Qed.
End Model.









Section ZS2.
Variable strm : Z.
Variable S : Z.
Variable fa : Z.
Variable ff : Z.
Hypothesis Hstrm : 0 <= strm /\ strm + 112 <= 2 ^ 63.
End ZS2.


Definition boxP (P : Prop) : Prop := P.


Ltac inl_tac := cbn; repeat (first [ left; reflexivity | right ]).

Section Proofs.
  Variable arm_ok : Z -> iw -> bool.

  
  Definition WNof (st : inflate_state) : Z := match is_window_blk st with Some _ => 2 ^ is_wbits st | None => 0 end.

  
  Hypothesis HSAFE : forall st zc flush,
    iwf st -> zstrm_ok (zc_strm zc) -> 0 <= zc_avail_out zc < 2 ^ 32 -> zlength (zc_input zc) < 2 ^ 32 ->
    bytes_ok (zc_input zc) -> 0 <= flush < 16 ->
    loop_ok arm_ok flush (W0 st zc) = true.

  Local Ltac dcs15 tac :=
    let r := fresh "rg" in let Hr := fresh "Hrg" in
    intros r Hr; cbn in Hr;
    destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]]; tac.

  
  
  

  
  Definition dt_model (s : inflate_state) : Z :=
    is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
    + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).
  
  Definition ret_model (flush in_ out : Z) (r : iregs) : Z :=
    if (((in_ =? 0) && (out =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  
  Definition lv_fin (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
    let in_ := wrap32 (ir_in r - ic_avail_in c) in
    let out := wrap32 (ir_out r - ic_avail_out c) in
    let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
    let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
    let s := iset_total s (wrap64 (is_total s + out)) in
    let '(s, c) :=
      if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
        let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
        (iset_check s v, icset_adler c v)
      else (s, c) in
    (s, zret_of_icall (icset_data_type c (dt_model s)) (ret_model flush in_ out r)).
  Definition s_rest (s : inflate_state) (r : iregs) : inflate_state := iset_bits (iset_hold s (ir_hold r)) (ir_bits r).
  Definition c_rest (c : icall) (r : iregs) : icall :=
    icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r).
  
  Definition lv_cond (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : bool :=
    negb (is_wsize s =? 0) || (negb (wrap32 (ir_out r - ic_avail_out c) =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

  
  Definition lv_pre (s : inflate_state) (c : icall) (r : iregs) : inflate_state * icall :=
    let in_ := wrap32 (ir_in r - ic_avail_in c) in
    let out := wrap32 (ir_out r - ic_avail_out c) in
    let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
    let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
    let s := iset_total s (wrap64 (is_total s + out)) in
    let '(s, c) :=
      if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
        let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
        (iset_check s v, icset_adler c v)
      else (s, c) in
    (s, icset_data_type c (dt_model s)).
  
  
  Definition lv_mem (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
    (iset_mode (fst (lv_pre s c r)) MEM, zret_of_icall (snd (lv_pre s c r)) Z_MEM_ERROR).

  Lemma lv_fin_pre : forall flush s c r,
    lv_fin flush s c r
    = (fst (lv_pre s c r), zret_of_icall (snd (lv_pre s c r)) (ret_model flush (wrap32 (ir_in r - ic_avail_in c)) (wrap32 (ir_out r - ic_avail_out c)) r)).
  Proof.
    intros. unfold lv_fin, lv_pre. cbv zeta.
    lazymatch goal with |- (let '(a, b) := (if ?cnd then _ else _) in _) = _ => destruct cnd; reflexivity end.
  Qed.

  
  Lemma lv_pre_fields : forall s c r,
    is_wsize (fst (lv_pre s c r)) = is_wsize s /\ is_mode (fst (lv_pre s c r)) = is_mode s
    /\ is_window_blk (fst (lv_pre s c r)) = is_window_blk s /\ is_wbits (fst (lv_pre s c r)) = is_wbits s
    /\ ic_outbuf (snd (lv_pre s c r)) = ic_outbuf c /\ ic_next_out (snd (lv_pre s c r)) = ic_next_out c.
  Proof.
    intros. unfold lv_pre. cbv zeta.
    lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd]; repeat split; reflexivity.
  Qed.

  
  Local Ltac saccA :=
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
         is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
         is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
         is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
         iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
         iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset
         iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
         iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
         ic_data_type ic_msg
         icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
         icset_adler icset_data_type icset_msg fst snd].

  
  Lemma updw_core_comm : forall (f : inflate_state -> inflate_state),
    (forall x, is_wsize (f x) = is_wsize x) -> (forall x, is_wnext (f x) = is_wnext x) -> (forall x, is_whave (f x) = is_whave x) ->
    (forall x, is_window (f x) = is_window x) -> (forall x, is_wbits (f x) = is_wbits x) ->
    (forall x v, f (iset_wsize x v) = iset_wsize (f x) v) -> (forall x v, f (iset_wnext x v) = iset_wnext (f x) v) ->
    (forall x v, f (iset_whave x v) = iset_whave (f x) v) -> (forall x v, f (iset_window x v) = iset_window (f x) v) ->
    forall s src e copy, f (updw_core s src e copy) = updw_core (f s) src e copy.
  Proof.
    intros f R1 R2 R3 R4 R5 C1 C2 C3 C4 s src e copy. unfold updw_core.
    assert (EA : RefUpdWin1.sA (f s) = f (RefUpdWin1.sA s)).
    { unfold RefUpdWin1.sA. rewrite R1, R5. destruct (is_wsize s =? 0); [rewrite C3, C2, C1|]; reflexivity. }
    rewrite EA. set (x := RefUpdWin1.sA s). clearbody x. cbv zeta.
    Local Ltac norm_f R1 R2 R3 R4 C2 C3 C4 := saccA; rewrite ?R1, ?R2, ?R3, ?R4; rewrite ?C3, ?C2, ?C4; saccA; rewrite ?R1, ?R2, ?R3, ?R4.
    norm_f R1 R2 R3 R4 C2 C3 C4.
    destruct (is_wsize x <=? copy); [norm_f R1 R2 R3 R4 C2 C3 C4; reflexivity|].
    norm_f R1 R2 R3 R4 C2 C3 C4.
    repeat (match goal with |- context [if ?cnd then _ else _] =>
              lazymatch cnd with context [if _ then _ else _] => fail | _ => destruct cnd end end; norm_f R1 R2 R3 R4 C2 C3 C4); reflexivity.
  Qed.

  Lemma bk_updw : forall (b : bool) t v s src e copy,
    (if b then iset_check (iset_total (updw_core s src e copy) t) v else iset_total (updw_core s src e copy) t)
    = updw_core (if b then iset_check (iset_total s t) v else iset_total s t) src e copy.
  Proof.
    intros b t v s src e copy. destruct b.
    - apply (updw_core_comm (fun x => iset_check (iset_total x t) v)); intros; destruct x; reflexivity.
    - apply (updw_core_comm (fun x => iset_total x t)); intros; destruct x; reflexivity.
  Qed.
  Lemma bk_fresh : forall (b : bool) t v s wb w,
    (if b then iset_check (iset_total (iset_window (iset_window_blk s wb) w) t) v else iset_total (iset_window (iset_window_blk s wb) w) t)
    = iset_window (iset_window_blk (if b then iset_check (iset_total s t) v else iset_total s t) wb) w.
  Proof. intros b t v s wb w. destruct b; destruct s; reflexivity. Qed.

  Lemma lv_pre_shape : forall s c r,
    lv_pre s c r
    = (let out := wrap32 (ir_out r - ic_avail_out c) in
       let b := negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) in
       let t := wrap64 (is_total s + out) in
       let c2 := icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (ir_in r - ic_avail_in c)))) (wrap64 (ic_total_out c + out)) in
       let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
       ((if b then iset_check (iset_total s t) v else iset_total s t),
        icset_data_type (if b then icset_adler c2 v else c2) (dt_model s))).
  Proof.
    intros. unfold lv_pre. cbv zeta. saccA.
    destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out c) =? 0)); cbn [fst snd]; reflexivity.
  Qed.

  Lemma lv_pre_updw : forall s c r src e copy,
    lv_pre (updw_core s src e copy) c r = (updw_core (fst (lv_pre s c r)) src e copy, snd (lv_pre s c r)).
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflate_runA ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000S10g001TS11g0030g004Lg005^S12Q12g006<S13g006ZQ10Q11O2S14g007:S15g008OS16g008lS17f3O1g00:GS18f4O1O2O1S19Q12g00;hS1:g00<FS1;g00<dS1<g00=AS1=g00=_S1>g00?;S1?f6f3f2f1O4S1@O1S1Ag00@WS1Bg00A5S1CQ1Cg00AZS1DO1O1S1EO1S1FO2g00B?S1GO2O1Q1;Q1<f0Q1GO2O1S1HO2g00B]S1Ig00C=S1Jg00DRS1Kg00DoS1LQ1?f7f4f3f2O4S1MO1S1Nf1O2O1Q12g00FLS1Og00H0S1Pf7Q1JQ1Kg00ISS1Qf7O1Q15Q16g00K3S1Rf6O1g00LMS1Sf7O1O2O1O2O1O2Q1JQ1Kg00MmS1Tf7O1f2O2O1O2S1UQ11g00ONS1VQ1?f9f6f5f4O4S1Wg00Q4S1XQ1WO1S1Yg00RQS1ZQ12g00SiS1[f8O1Q16g00UGS1\f8O1f3O2f3O4S1]O3Q12g00VgS1^Q10Q11Q1IQ10f3g00WGS1_g00XfS1`Q1?f:f7f6f5O4S1af2O2S1bf0O2Q1bi201bn0112000020000g00ZES1cQ1IQ11f3g00[iS1df1f0O2f1n0112000020000S1eg00]IS1fQ1aO1O2O4i211vpB2121i222c2pB2122i231tpB2123pB2120i243outpB2124S1gQ14g00_0S1hQ14f0Q1^Q10Q11Q1?g00_JS1iQ10Q11g00_gS1jf6f5f4O3S1kO3f3f2f1O4g00aLS1lQ10Q11Q1kO3O4O3i251ppB0125Q13Q14Q19Q12Q1:Q1;Q1<Q1=Q1>f6O1Q1FO2Q1GO2O1Q1HO2Q1IQ1JQ1KQ1Lf7O1f1O2O1Q12Q1UQ11Q1Vf9Q1Xf9O1Q1]O3Q12Q1^Q10Q11Q1IQ10f3Q1_Q1`f:f2O2S1mf0O2Q1mn0112000020000Q1cQ1eQ1ff:O1O2O4pB2121pB2122pB2123pB2120pB2124S1nQ14Q1hQ14Q15Q16Q17f4O1Q18f5O1O2O1Q12Q1:Q1;Q1<Q1=Q1>Q1MO1Q1FO2Q1GO2O1S1oQ1HO2Q1IQ1JQ1KQ1LQ1?f8f5f4f3O4S1pO1f1O2O1Q12Q1OQ1Pf8Q1JQ1KQ1Qf8O1Q15Q16Q1Rf7O1Q1Sf8O1O2O1O2O1O2Q1JQ1KQ1Tf8O1f2O2O1O2Q11Q1VQ1aQ1XQ1aO1S1qQ1ZQ12Q1[f9O1Q16Q1\f9O1f3O2f3O4O3Q12Q1^Q10Q11Q1IQ10f3Q1_Q1`Q1?f;f8f7f6O4S1rf2O2S1sf0O2Q1sn0112000020000Q1cQ1eQ1fQ1rO1S1tO2O4pB2121pB2122pB2123pB2120pB2124Q1^Q10Q11Q1?Q1iQ10Q11f0O3f3f2f1O4Q1lQ10Q11f0O3O4O3pB0125g00aig00bFS1uQ1IQ10Q1<Q1uf5O1Q1GO2g00ccS1vg00eBS1wg00faS1xf5g00h@S1yQ1BQ1DO1g00iTS1zf5O1O2O2Q1GO2Q1GO2f5n0100000020000S1{O1S1|f0O2S1}Q1IQ1Ig00k1S1~Q1hQ12Q1>Q1IQ10f0Q1vQ1wg00kLS20Q1IQ10Q1<Q1uf7O1Q1GO2S21Q1vQ1wQ1xf7Q1yQ1BQ1DO1Q1zf7O1O2O2Q1GO2Q1GO2S22f7n0100000020000S23g00llS24Q12g00nCS25Q23O1S26Q1Gf4Q16f3Q1uQ23O1S27O2Q27O6O2Q1GO2Q27O2Q1IQ10Q1;Q1<Q15Q16f2Q1IQ12g00oaS28f2Q15Q16Q27g010>S29Q23O1S2:O2O1S2;O2f2Q2;n0100000020000S2<O2O1S2=Q1GO2O1Q1vQ1wQ20Q20Q23Q24Q12Q26Q2:f4Q16f3f2O2Q2<O6S2>O2S2?Q24Q12Q2>Q1Gf4Q16f3Q2=O2Q2=O6O2Q2=O2Q27O2Q1IQ10Q28g011[S2@Q1IQ10Q1<Q15Q1KQ2:Q2<O2O1S2AQ27O2Q1wQ1wQ2?Q2AO2S2BQ1GO2Q2Bn0100000020101S2CO1S2DQ1uQ2CO1O2S2EQ1vQ2CQ15Q1KQ2DQ2<O2O1O2Q2Cn0100000020101n0100000020101n0100000020101S2FO1Q1>f7O1O3Q1~Q1hQ12Q1XQ2FO1Q1Xf7O1O3Q1~Q1hQ12g0138S2GQ2FO1Q2Gf7O1O3Q1~Q1hQ12Q1LQ2FO1Q1Lf7O1O3Q1~Q1hQ12g014US2HQ2FO1Q2Hf7O1O3Q1~Q1hQ12g0161S2IQ2FO1Q2If7O1O3Q1hQ12g017MS2JQ2FO1Q2Jf7O1O3O2O2O2O2O2O2f0Q1<Q1uf6O1Q1GO2S2KQ1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ20Q1IQ10f0Q1vQ1wQ1xf8Q1yQ1BQ1DO1Q1zf8O1O2O2Q1GO2Q1GO2S2Lf8n0100000020000S2MQ24Q12Q25Q2MO1Q1Gf5Q16f4Q1uQ2MO1S2NO2Q2NO6O2Q1GO2Q2NO2S2OO1Q1>f8O1O3Q1~Q1hQ12Q1XQ2OO1Q1Xf8O1O3Q1~Q1hQ12Q2GQ2OO1Q2Gf8O1O3Q1~Q1hQ12Q1LQ2OO1Q1Lf8O1O3Q1~Q1hQ12Q2HQ2OO1Q2Hf8O1O3Q1~Q1hQ12Q2IQ2OO1Q2If8O1O3Q1hQ12Q2JQ2OO1Q2Jf8O1O3O2O2O2O2O2O2f0g018iS2PQ1hQ12Q1>f7O1Q1>f7O1O3Q1~Q1hQ12Q1Xf7O1Q1Xf7O1O3S2QQ1~Q1hQ12Q2Gf7O1Q2Gf7O1O3S2RQ1~Q1hQ12Q1Lf7O1Q1Lf7O1O3S2SQ1~Q1hQ12Q2Hf7O1Q2Hf7O1O3S2TQ1~Q1hQ12Q2If7O1Q2If7O1O3S2UQ1hQ12Q2Jf7O1Q2Jf7O1O3S2VO2S2WO2S2XO2S2YO2S2ZO2g019DS2[Q12Q1>f7O1O2Q2PQ2QQ2ZQ2[Q12Q1Xf7O1O2Q2PQ2RQ2YQ2[Q12Q2Gf7O1O2Q2PQ2SQ2XQ2[Q12Q1Lf7O1O2Q2PQ2TQ2WQ2[Q12Q2Hf7O1O2Q2PQ2UQ2VQ2[Q12Q2If7O1O2Q2[Q12Q2Jf7O1O2O4O4O4O4O4O4S2\Q1~Q1hQ12Q1>Q1vQ1wQ20Q22Q24Q12Q25Q22O1Q1Gf4Q16f3Q1uQ22O1S2]O2Q2]O6O2Q1GO2Q2]O2S2^O1Q1>f7O1O3Q1~Q1hQ12Q1XQ2^O1Q1Xf7O1O3Q1~Q1hQ12Q2GQ2^O1Q2Gf7O1O3Q1~Q1hQ12Q1LQ2^O1Q1Lf7O1O3Q1~Q1hQ12Q2HQ2^O1Q2Hf7O1O3Q1~Q1hQ12Q2IQ2^O1Q2If7O1O3Q1hQ12Q2JQ2^O1Q2Jf7O1O3O2O2O2O2O2O2eQ2\Q1~Q1hQ12Q1>Q1vQ1wQ20f7Q24Q12Q25f7O1Q1Gf4Q16f3Q1uf7O1O2Q1uf7O1O6O2Q1GO2Q1uf7O1O2S2_O1Q1>f7O1O3Q1~Q1hQ12Q1XQ2_O1Q1Xf7O1O3Q1~Q1hQ12Q2GQ2_O1Q2Gf7O1O3Q1~Q1hQ12Q1LQ2_O1Q1Lf7O1O3Q1~Q1hQ12Q2HQ2_O1Q2Hf7O1O3Q1~Q1hQ12Q2IQ2_O1Q2If7O1O3Q1hQ12Q2JQ2_O1Q2Jf7O1O3O2O2O2O2O2O2en0112001020101pB2120Q1;Q1<Q15Q16f1Q1IQ12Q28f1Q15Q16Q1uQ1IQ10Q2KQ1vQ1wQ1xf6Q1yQ1BQ1DO1Q1zf6O1O2O2Q1GO2Q1GO2f6n0100000020000S2`O1Q29Q2`O1O2O1S2aO2f1Q2an0100000020000O2O1Q1GO2O1Q1IQ1IQ1~Q1hQ12Q1>Q1IQ10f0Q1vQ1wQ20Q20Q1IQ10Q1<Q1uf8O1Q1GO2Q2Lf8n0100000020000S2bQ24Q12Q25Q2bO1Q29Q2bO1S2cf5Q16f4f3O2Q1IQ12Q28f3Q15Q16Q1uQ2bO1S2dQ2cO2O1S2eO2f3Q2en0100000020000S2fO6S2gO2S2hQ24Q12Q2gQ1Gf5Q16f4Q15Q16f3Q2fO2O1S2iO2Q2iO6O2Q2iO2Q2dO2Q1IQ10Q28Q2@Q1IQ10Q1<Q15Q1KQ2cQ2fO2O1S2jQ2dO2S2kQ1wQ1wQ2hQ2jO2S2lQ1GO2Q2ln0100000020101S2mO1S2nQ1uQ2mO1O2Q1vQ2mQ15Q1KQ2nQ2fO2O1O2Q2mn0100000020101n0100000020101S2oO1Q1>f8O1O3Q1~Q1hQ12Q1XQ2oO1Q1Xf8O1O3Q1~Q1hQ12Q2GQ2oO1Q2Gf8O1O3Q1~Q1hQ12Q1LQ2oO1Q1Lf8O1O3Q1~Q1hQ12Q2HQ2oO1Q2Hf8O1O3Q1~Q1hQ12Q2IQ2oO1Q2If8O1O3Q1hQ12Q2JQ2oO1Q2Jf8O1O3O2O2O2O2O2O2f0Q21Q1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ20Q20Q1IQ10f0Q1vQ1wQ1xf9Q1yQ1BQ1DO1Q1zf9O1O2O2Q1GO2Q1GO2S2pf9n0100000020000S2qQ24Q12Q25Q2qO1Q29Q2qO1S2rf6Q16f5f4O2S2sQ1IQ12Q28f4Q15Q16Q1uQ2qO1S2tQ2rO2O1S2uO2f4Q2un0100000020000S2vO6S2wO2Q24Q12Q2wQ1Gf6Q16f5Q15Q16f4Q2vO2O1S2xO2Q2xO6O2Q2xO2Q2tO2S2yO1Q1>f9O1O3Q1~Q1hQ12Q1XQ2yO1Q1Xf9O1O3Q1~Q1hQ12Q2GQ2yO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ2yO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ2yO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ2yO1Q2If9O1O3Q1hQ12Q2JQ2yO1Q2Jf9O1O3O2O2O2O2O2O2f0Q28f3Q15Q16Q1uQ2LO1Q29Q2LO1O2O1O2Q1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ20Q20Q1vQ1wQ1xf:Q1yQ1BQ1DO1Q1zf:O1O2O2Q1GO2Q1GO2S2zQ24Q12Q25Q2zO1Q29Q2zO1S2{f7Q16f6f5O2S2|Q1IQ12f0f5Q15Q16Q1uQ2zO1S2}Q2{O2O1S2~n0100000020000S30O6S31O2Q24Q12Q31Q1Gf7Q16f6Q15Q16f5Q30O2O1S32O2Q32O6O2Q32O2Q2}O2S33O1Q1>f:O1O3Q1~Q1hQ12Q1XQ33O1Q1Xf:O1O3Q1~Q1hQ12Q2GQ33O1Q2Gf:O1O3Q1~Q1hQ12Q1LQ33O1Q1Lf:O1O3Q1~Q1hQ12Q2HQ33O1Q2Hf:O1O3Q1~Q1hQ12Q2IQ33O1Q2If:O1O3Q1hQ12Q2JQ33O1Q2Jf:O1O3O2O2O2O2O2O2f0Q2PQ1hQ12Q1>f9O1Q1>f9O1O3Q1~Q1hQ12Q1Xf9O1Q1Xf9O1O3S34Q1~Q1hQ12Q2Gf9O1Q2Gf9O1O3S35Q1~Q1hQ12Q1Lf9O1Q1Lf9O1O3S36Q1~Q1hQ12Q2Hf9O1Q2Hf9O1O3S37Q1~Q1hQ12Q2If9O1Q2If9O1O3S38Q1hQ12Q2Jf9O1Q2Jf9O1O3S39O2S3:O2S3;O2S3<O2S3=O2Q2[Q12Q1>f9O1O2Q2PQ34Q3=Q2[Q12Q1Xf9O1O2Q2PQ35Q3<Q2[Q12Q2Gf9O1O2Q2PQ36Q3;Q2[Q12Q1Lf9O1O2Q2PQ37Q3:Q2[Q12Q2Hf9O1O2Q2PQ38Q39Q2[Q12Q2If9O1O2Q2[Q12Q2Jf9O1O2O4O4O4O4O4O4S3>Q1~Q1hQ12Q1>Q1vQ1wQ20Q20Q2pQ24Q12Q25Q2pO1S3?Q29Q2pO1S3@f6Q2sf4O6S3AO2Q24Q12Q3AQ1Gf6Q16f5Q15Q16f4f4O2O1S3BO2S3CQ3BO6O2Q3BO2Q1uQ2pO1S3DO2S3EO1Q1>f9O1O3Q1~Q1hQ12Q1XQ3EO1Q1Xf9O1O3Q1~Q1hQ12Q2GQ3EO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ3EO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ3EO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ3EO1Q2If9O1O3Q1hQ12Q2JQ3EO1Q2Jf9O1O3O2O2O2O2O2O2eQ3>Q1~Q1hQ12Q1>Q1vQ1wQ20Q20Q2pQ24Q12Q3?Q3@f6Q2sQ15Q16Q3DQ3@O2O1S3FO6S3GO2Q24Q12Q3GQ1Gf6Q16f5Q15Q16f4Q3FO2O1S3HO2Q3HO6O2Q3HO2Q3DO2S3IO1Q1>f9O1O3Q1~Q1hQ12Q1XQ3IO1Q1Xf9O1O3Q1~Q1hQ12Q2GQ3IO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ3IO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ3IO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ3IO1Q2If9O1O3Q1hQ12Q2JQ3IO1Q2Jf9O1O3O2O2O2O2O2O2en0112001020101pB2120Q28f3Q15Q16Q1uf8O1Q29f8O1O2O1O2Q1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ20Q20f:Q24Q12Q25f:O1Q29f:O1f7Q2|Q1IQ12f0f5Q15Q16Q1uf:O1Q29f:O1O2O1S3Jn0100000020000S3KO6S3LO2Q24Q12Q3LQ1Gf7Q16f6Q15Q16f5Q3KO2O1S3MO2Q3MO6O2Q3MO2Q1uf:O1O2S3NO1Q1>f:O1O3Q1~Q1hQ12Q1XQ3NO1Q1Xf:O1O3Q1~Q1hQ12Q2GQ3NO1Q2Gf:O1O3Q1~Q1hQ12Q1LQ3NO1Q1Lf:O1O3Q1~Q1hQ12Q2HQ3NO1Q2Hf:O1O3Q1~Q1hQ12Q2IQ3NO1Q2If:O1O3Q1hQ12Q2JQ3NO1Q2Jf:O1O3O2O2O2O2O2O2f0Q3>Q1~Q1hQ12Q1>Q1vQ1wQ20Q20f9Q24Q12Q25f9O1Q29f9O1f6Q2sf4O6S3OO2Q24Q12Q3OQ1Gf6Q3CQ3BO6O2Q3BO2Q1uf9O1O2S3PO1Q1>f9O1O3Q1~Q1hQ12Q1XQ3PO1Q1Xf9O1O3Q1~Q1hQ12Q2GQ3PO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ3PO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ3PO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ3PO1Q2If9O1O3Q1hQ12Q2JQ3PO1Q2Jf9O1O3O2O2O2O2O2O2eQ3>Q1~Q1hQ12Q1>Q1vQ1wQ20Q20f9Q24Q12Q25f9O1Q29f9O1f6Q2sQ15Q16Q1uf9O1Q29f9O1O2O1S3QO6S3RO2Q24Q12Q3RQ1Gf6Q16f5Q15Q16f4Q3QO2O1S3SO2Q3SO6O2Q3SO2Q1uf9O1O2S3TO1Q1>f9O1O3Q1~Q1hQ12Q1XQ3TO1Q1Xf9O1O3Q1~Q1hQ12Q2GQ3TO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ3TO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ3TO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ3TO1Q2If9O1O3Q1hQ12Q2JQ3TO1Q2Jf9O1O3O2O2O2O2O2O2en0112001020101pB2120n0112001020101pB2120Q2EQ1IQ1IQ1~Q1hQ12Q1>Q1IQ10f0Q1vQ1IQ10Q1<Q15Q1KQ29Q1IQ10Q1<Q1uf9O1Q1GO2S3UQ2pf9n0100000020000S3VO1S3WQ1IQ12Q28f4Q15Q16Q1uQ3VO1S3XQ3WO2O1S3YO2f4Q3Yn0100000020000S3ZO2O1S3[Q3XO2Q1wQ1wQ20Q3VQ24Q12Q25Q3VO1Q3Wf6Q2sQ3ZO6O2Q3[O2S3\Q1GO2Q3\n0100000020101S3]Q15Q1KQ2@Q3]O1Q3ZO2O1O2Q3]n0100000020101S3^O1Q1>f9O1O3Q1~Q1hQ12Q1XQ3^O1Q1Xf9O1O3Q1~Q1hQ12Q2GQ3^O1Q2Gf9O1O3Q1~Q1hQ12Q1LQ3^O1Q1Lf9O1O3Q1~Q1hQ12Q2HQ3^O1Q2Hf9O1O3Q1~Q1hQ12Q2IQ3^O1Q2If9O1O3Q1hQ12Q2JQ3^O1Q2Jf9O1O3O2O2O2O2O2O2f0Q2kQ1IQ1IQ1~Q1hQ12Q1>Q1vQ1IQ10f0Q1wQ1wQ20Q1IQ10Q1<Q1uf:O1Q1GO2Q2zf:n0100000020000S3_Q24Q12Q25Q3_O1Q29Q3_O1S3`f7Q2|Q1IQ12Q28f5Q15Q16Q1uQ3_O1Q3`O2O1S3aO2f5Q3an0100000020000S3bO6O2Q15Q1KQ3`Q3bO2O1O2S3cQ1GO2Q3cn0100000020101S3dQ15Q1KQ2@Q3dO1Q3bO2O1O2S3eO1Q1>f:O1O3Q1~Q1hQ12Q1XQ3eO1Q1Xf:O1O3Q1~Q1hQ12Q2GQ3eO1Q2Gf:O1O3Q1~Q1hQ12Q1LQ3eO1Q1Lf:O1O3Q1~Q1hQ12Q2HQ3eO1Q2Hf:O1O3Q1~Q1hQ12Q2IQ3eO1Q2If:O1O3Q1hQ12Q2JQ3eO1Q2Jf:O1O3O2O2O2O2O2O2f0Q3UQ1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ1wQ20Q1IQ10f0Q1vQ1wQ1xf;Q1yQ1BQ1DO1Q1zf;O1O2O2Q1GO2Q1GO2S3ff;n0100000020000S3gQ24Q12Q25Q3gO1Q29Q3gO1S3hf8Q16f7f6O2S3iQ1IQ12Q28f6Q15Q16Q1uQ3gO1Q3hO2O1S3jO2f6Q3jn0100000020000S3kO6O2Q15Q1KQ3hQ3kO2O1O2S3lQ1GO2S3mQ15Q1KQ2@Q3mO1Q3kO2O1O2S3nO1Q1>f;O1O3Q1~Q1hQ12Q1XQ3nO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ3nO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ3nO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ3nO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ3nO1Q2If;O1O3Q1hQ12Q2JQ3nO1Q2Jf;O1O3O2O2O2O2O2O2f0Q28f5Q2~O2S3oQ1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ1wQ20Q1vQ1wQ1xf<Q1yQ1BQ1DO1Q1zf<O1O2O2Q1GO2Q1GO2S3pQ24Q12Q25Q3pO1Q29Q3pO1S3qf9Q16f8f7O2S3rQ1IQ12f0f7Q15Q16Q1uQ3pO1Q3qO2O1n0100000020000S3sO6O2Q15Q1KQ3qQ3sO2O1O2S3tQ1GO2S3uQ15Q1KQ2@Q3uO1Q3sO2O1O2S3vO1Q1>f<O1O3Q1~Q1hQ12Q1XQ3vO1Q1Xf<O1O3Q1~Q1hQ12Q2GQ3vO1Q2Gf<O1O3Q1~Q1hQ12Q1LQ3vO1Q1Lf<O1O3Q1~Q1hQ12Q2HQ3vO1Q2Hf<O1O3Q1~Q1hQ12Q2IQ3vO1Q2If<O1O3Q1hQ12Q2JQ3vO1Q2Jf<O1O3O2O2O2O2O2O2f0Q2PQ1hQ12Q1>f;O1Q1>f;O1O3Q1~Q1hQ12Q1Xf;O1Q1Xf;O1O3S3wQ1~Q1hQ12Q2Gf;O1Q2Gf;O1O3S3xQ1~Q1hQ12Q1Lf;O1Q1Lf;O1O3S3yQ1~Q1hQ12Q2Hf;O1Q2Hf;O1O3S3zQ1~Q1hQ12Q2If;O1Q2If;O1O3S3{Q1hQ12Q2Jf;O1Q2Jf;O1O3S3|O2S3}O2S3~O2S40O2S41O2Q2[Q12Q1>f;O1O2Q2PQ3wQ41Q2[Q12Q1Xf;O1O2Q2PQ3xQ40Q2[Q12Q2Gf;O1O2Q2PQ3yQ3~Q2[Q12Q1Lf;O1O2Q2PQ3zQ3}Q2[Q12Q2Hf;O1O2Q2PQ3{Q3|Q2[Q12Q2If;O1O2Q2[Q12Q2Jf;O1O2O4O4O4O4O4O4S42Q1~Q1hQ12Q1>Q1vQ1wQ1wQ20Q3fQ24Q12Q25Q3fO1S43Q29Q3fO1S44f8Q3if6O6O2Q15Q1KQ44f6O2O1O2S45Q1GO2S46Q15Q1KQ2@Q46O1f6O2O1O2S47O1Q1>f;O1O3Q1~Q1hQ12Q1XQ47O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ47O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ47O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ47O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ47O1Q2If;O1O3Q1hQ12Q2JQ47O1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q1vQ1wQ1wQ20Q3fQ24Q12Q43Q44f8Q3iQ15Q16Q1uQ3fO1Q44O2O1S48O6O2Q15Q1KQ44Q48O2O1O2S49Q1GO2S4:Q15Q1KQ2@Q4:O1Q48O2O1O2S4;O1Q1>f;O1O3Q1~Q1hQ12Q1XQ4;O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4;O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4;O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4;O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4;O1Q2If;O1O3Q1hQ12Q2JQ4;O1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120Q28f5Q3JO2S4<Q1IQ1IQ1~Q1hQ12Q1>Q1vQ1wQ1wQ20f<Q24Q12Q25f<O1Q29f<O1f9Q3rQ1IQ12f0f7Q15Q16Q1uf<O1Q29f<O1O2O1n0100000020000S4=O6O2Q15Q1KQ29f<O1Q4=O2O1O2S4>Q1GO2S4?Q15Q1KQ2@Q4?O1Q4=O2O1O2S4@O1Q1>f<O1O3Q1~Q1hQ12Q1XQ4@O1Q1Xf<O1O3Q1~Q1hQ12Q2GQ4@O1Q2Gf<O1O3Q1~Q1hQ12Q1LQ4@O1Q1Lf<O1O3Q1~Q1hQ12Q2HQ4@O1Q2Hf<O1O3Q1~Q1hQ12Q2IQ4@O1Q2If<O1O3Q1hQ12Q2JQ4@O1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q1vQ1wQ1wQ20f;Q24Q12Q25f;O1Q29f;O1f8Q3if6O6O2Q15Q1KQ29f;O1f6O2O1O2S4AQ1GO2S4BQ15Q1KQ2@Q4BO1f6O2O1O2S4CO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4CO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4CO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4CO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4CO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4CO1Q2If;O1O3Q1hQ12Q2JQ4CO1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q1vQ1wQ1wQ20f;Q24Q12Q25f;O1Q29f;O1f8Q3iQ15Q16Q1uf;O1Q29f;O1O2O1S4DO6O2Q15Q1KQ29f;O1Q4DO2O1O2S4EQ1GO2S4FQ15Q1KQ2@Q4FO1Q4DO2O1O2S4GO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4GO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4GO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4GO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4GO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4GO1Q2If;O1O3Q1hQ12Q2JQ4GO1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120n0112001020101pB2120Q3UQ1IQ1IQ1~Q1hQ12Q1>Q1vQ3lQ15Q1KQ2@Q3lO1Q3kO2O1O2S4HO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4HO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4HO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4HO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4HO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4HO1Q2If;O1O3Q1hQ12Q2JQ4HO1Q2Jf;O1O3O2O2O2O2O2O2f0Q3oQ1IQ1IQ1~Q1hQ12Q1>Q1vQ3tQ15Q1KQ2@Q3tO1Q3sO2O1O2S4IO1Q1>f<O1O3Q1~Q1hQ12Q1XQ4IO1Q1Xf<O1O3Q1~Q1hQ12Q2GQ4IO1Q2Gf<O1O3Q1~Q1hQ12Q1LQ4IO1Q1Lf<O1O3Q1~Q1hQ12Q2HQ4IO1Q2Hf<O1O3Q1~Q1hQ12Q2IQ4IO1Q2If<O1O3Q1hQ12Q2JQ4IO1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q1vQ45Q15Q1KQ2@Q45O1f6O2O1O2S4JO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4JO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4JO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4JO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4JO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4JO1Q2If;O1O3Q1hQ12Q2JQ4JO1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q1vQ49Q15Q1KQ2@Q49O1Q48O2O1O2S4KO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4KO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4KO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4KO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4KO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4KO1Q2If;O1O3Q1hQ12Q2JQ4KO1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120Q4<Q1IQ1IQ1~Q1hQ12Q1>Q1vQ4>Q15Q1KQ2@Q4>O1Q4=O2O1O2S4LO1Q1>f<O1O3Q1~Q1hQ12Q1XQ4LO1Q1Xf<O1O3Q1~Q1hQ12Q2GQ4LO1Q2Gf<O1O3Q1~Q1hQ12Q1LQ4LO1Q1Lf<O1O3Q1~Q1hQ12Q2HQ4LO1Q2Hf<O1O3Q1~Q1hQ12Q2IQ4LO1Q2If<O1O3Q1hQ12Q2JQ4LO1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q1vQ4AQ15Q1KQ2@Q4AO1f6O2O1O2S4MO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4MO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4MO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4MO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4MO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4MO1Q2If;O1O3Q1hQ12Q2JQ4MO1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q1vQ4EQ15Q1KQ2@Q4EO1Q4DO2O1O2S4NO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4NO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4NO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4NO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4NO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4NO1Q2If;O1O3Q1hQ12Q2JQ4NO1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120n0112001020101pB2120n0112001020101pB2120Q2kQ1IQ1IQ1~Q1hQ12Q1>Q3dO1Q1>f:O1O3Q1~Q1hQ12Q1XQ3dO1Q1Xf:O1O3Q1~Q1hQ12Q2GQ3dO1Q2Gf:O1O3Q1~Q1hQ12Q1LQ3dO1Q1Lf:O1O3Q1~Q1hQ12Q2HQ3dO1Q2Hf:O1O3Q1~Q1hQ12Q2IQ3dO1Q2If:O1O3Q1hQ12Q2JQ3dO1Q2Jf:O1O3O2O2O2O2O2O2f0Q3UQ1IQ1IQ1~Q1hQ12Q1>Q3mO1Q1>f;O1O3Q1~Q1hQ12Q1XQ3mO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ3mO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ3mO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ3mO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ3mO1Q2If;O1O3Q1hQ12Q2JQ3mO1Q2Jf;O1O3O2O2O2O2O2O2f0Q3oQ1IQ1IQ1~Q1hQ12Q1>Q3uO1Q1>f<O1O3Q1~Q1hQ12Q1XQ3uO1Q1Xf<O1O3Q1~Q1hQ12Q2GQ3uO1Q2Gf<O1O3Q1~Q1hQ12Q1LQ3uO1Q1Lf<O1O3Q1~Q1hQ12Q2HQ3uO1Q2Hf<O1O3Q1~Q1hQ12Q2IQ3uO1Q2If<O1O3Q1hQ12Q2JQ3uO1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q46O1Q1>f;O1O3Q1~Q1hQ12Q1XQ46O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ46O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ46O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ46O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ46O1Q2If;O1O3Q1hQ12Q2JQ46O1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q4:O1Q1>f;O1O3Q1~Q1hQ12Q1XQ4:O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4:O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4:O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4:O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4:O1Q2If;O1O3Q1hQ12Q2JQ4:O1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120Q4<Q1IQ1IQ1~Q1hQ12Q1>Q4?O1Q1>f<O1O3Q1~Q1hQ12Q1XQ4?O1Q1Xf<O1O3Q1~Q1hQ12Q2GQ4?O1Q2Gf<O1O3Q1~Q1hQ12Q1LQ4?O1Q1Lf<O1O3Q1~Q1hQ12Q2HQ4?O1Q2Hf<O1O3Q1~Q1hQ12Q2IQ4?O1Q2If<O1O3Q1hQ12Q2JQ4?O1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q4BO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4BO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4BO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4BO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4BO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4BO1Q2If;O1O3Q1hQ12Q2JQ4BO1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q4FO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4FO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4FO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4FO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4FO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4FO1Q2If;O1O3Q1hQ12Q2JQ4FO1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120n0112001020101pB2120Q3UQ1IQ1IQ1~Q1hQ12Q1>Q3lO1Q1>f;O1O3Q1~Q1hQ12Q1XQ3lO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ3lO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ3lO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ3lO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ3lO1Q2If;O1O3Q1hQ12Q2JQ3lO1Q2Jf;O1O3O2O2O2O2O2O2f0Q3oQ1IQ1IQ1~Q1hQ12Q1>Q3tO1Q1>f<O1O3Q1~Q1hQ12Q1XQ3tO1Q1Xf<O1O3Q1~Q1hQ12Q2GQ3tO1Q2Gf<O1O3Q1~Q1hQ12Q1LQ3tO1Q1Lf<O1O3Q1~Q1hQ12Q2HQ3tO1Q2Hf<O1O3Q1~Q1hQ12Q2IQ3tO1Q2If<O1O3Q1hQ12Q2JQ3tO1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q45O1Q1>f;O1O3Q1~Q1hQ12Q1XQ45O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ45O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ45O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ45O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ45O1Q2If;O1O3Q1hQ12Q2JQ45O1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q49O1Q1>f;O1O3Q1~Q1hQ12Q1XQ49O1Q1Xf;O1O3Q1~Q1hQ12Q2GQ49O1Q2Gf;O1O3Q1~Q1hQ12Q1LQ49O1Q1Lf;O1O3Q1~Q1hQ12Q2HQ49O1Q2Hf;O1O3Q1~Q1hQ12Q2IQ49O1Q2If;O1O3Q1hQ12Q2JQ49O1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120Q4<Q1IQ1IQ1~Q1hQ12Q1>Q4>O1Q1>f<O1O3Q1~Q1hQ12Q1XQ4>O1Q1Xf<O1O3Q1~Q1hQ12Q2GQ4>O1Q2Gf<O1O3Q1~Q1hQ12Q1LQ4>O1Q1Lf<O1O3Q1~Q1hQ12Q2HQ4>O1Q2Hf<O1O3Q1~Q1hQ12Q2IQ4>O1Q2If<O1O3Q1hQ12Q2JQ4>O1Q2Jf<O1O3O2O2O2O2O2O2f0Q42Q1~Q1hQ12Q1>Q4AO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4AO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4AO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4AO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4AO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4AO1Q2If;O1O3Q1hQ12Q2JQ4AO1Q2Jf;O1O3O2O2O2O2O2O2eQ42Q1~Q1hQ12Q1>Q4EO1Q1>f;O1O3Q1~Q1hQ12Q1XQ4EO1Q1Xf;O1O3Q1~Q1hQ12Q2GQ4EO1Q2Gf;O1O3Q1~Q1hQ12Q1LQ4EO1Q1Lf;O1O3Q1~Q1hQ12Q2HQ4EO1Q2Hf;O1O3Q1~Q1hQ12Q2IQ4EO1Q2If;O1O3Q1hQ12Q2JQ4EO1Q2Jf;O1O3O2O2O2O2O2O2en0112001020101pB2120n0112001020101pB2120n0112001020101pB2120n0112001020101pB2120n0112001020101pB2120n0112001020101pB2120Q1~Q1hQ12Q1>Q1IQ10Q1}Q1vQ1wQ20Q1{Q24Q12Q25Q1{O1S4OQ1Gf2Q16f1Q1|O2Q1|O6O2S4PQ1GO2Q1uQ4PO1O2Q1IQ10Q1;Q1<Q15Q16f0Q1IQ12Q28f0Q15Q16Q1|Q29Q1{O1S4QO2O1S4RO2f0Q4Rn0100000020000S4SO2O1S4TQ1GO2O1Q1vQ1wQ20Q20Q1{Q24Q12Q4OQ4Qf2Q16f1f0O2Q4SO6O2S4UQ24Q12Q25Q4UO1Q1Gf2Q16f1Q4TO2Q4TO6O2S4VQ4TO2Q1uQ4VO1O2Q1IQ10Q28Q2@Q1IQ10Q1<Q29Q1wQ4UQ15Q1KQ29Q4UO1Q4SO2O1O2S4WO1Q1uQ4WO1O2Q1wQ4WQ1GO2Q4Wn0100000020101S4XO1S4YQ1uQ4XO1O2Q1vQ4XQ15Q1KQ4YQ4SO2O1O2Q4Xn0100000020101n0100000020101n0100000020101S4ZO1Q1>f5O1O3Q1~Q1hQ12Q1XQ4ZO1Q1Xf5O1O3Q1~Q1hQ12Q2GQ4ZO1Q2Gf5O1O3Q1~Q1hQ12Q1LQ4ZO1Q1Lf5O1O3Q1~Q1hQ12Q2HQ4ZO1Q2Hf5O1O3Q1~Q1hQ12Q2IQ4ZO1Q2If5O1O3Q1hQ12Q2JQ4ZO1Q2Jf5O1O3O2O2O2O2O2O2eQ1~Q1hQ12Q1>Q1?f5f2f1f0O4S4[O1S4\Q1>f5O1O3Q1~Q1hQ12Q1XQ4[O1S4]Q1Xf5O1O3Q1~Q1hQ12Q2GQ4[O1Q2Gf5O1O3Q1~Q1hQ12Q1LQ4[O1S4^Q1Lf5O1O3Q1~Q1hQ12Q2HQ4[O1Q2Hf5O1O3Q1~Q1hQ12Q2IQ4[O1Q2If5O1O3Q1hQ12Q2JQ4[O1Q2Jf5O1O3O2O2O2O2O2O2S4_eQ4_Q1~Q1hQ12Q1AQ1>f6O1O3Q1~Q1hQ12Q1XQ1@O1Q1Xf6O1O3Q1~Q1hQ12Q2GQ1@O1Q2Gf6O1O3Q1~Q1hQ12Q1LQ1@O1Q1Lf6O1O3Q1~Q1hQ12Q2HQ1@O1Q2Hf6O1O3Q1~Q1hQ12Q2IQ1@O1Q2If6O1O3Q1hQ12Q2JQ1@O1Q2Jf6O1O3O2O2O2O2O2Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1oQ1;Q1<Q15Q16Q17f5O1Q18f6O1O2O1S4`Q1GO2O1S4aO2S4bQ1_Q1`Q1MQ1JQ1KQ1NQ4`O2O1O2S4cQ1VQ1MQ1XQ1MO1Q1ZQ12Q1[f6O1Q16Q1\f6O1Q4`O2Q4`O4S4dO3S4eO2Q4cn0112000020100Q1cQ1IQ11Q4bQ1dQ1OQ1Pf6Q1JQ1KQ1Qf6O1Q15Q16Q1Rf5O1Q1Sf6O1O2O1O2O1O2Q1JQ1KQ1Tf6O1Q4`O2O1O2S4fQ4eO2Q4fn0112000020100Q1fQ1MO1O2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>f7O1Q1FO2Q1GO2O1Q4aO2S4gQ1_Q1`f7Q1JQ1KQ1Lf7O1Q4`O2O1O2S4hQ1Vf7Q1Xf7O1Q4dO3S4iO2Q4hn0112000020000f4f3f2O4Q1cQ1IQ11Q4gQ1dQ4fQ4iO2Q4fn0112000020100Q1ff7O1O2O4O3f0Q1hQ12Q1>Q1pO1Q1>f8O1O3Q1~Q1hQ12Q1YQ1Xf9O1O3Q1~Q1hQ12Q2GQ1WO1Q2Gf9O1O3Q1~Q1hQ12Q1LQ1WO1Q1Lf9O1O3Q1~Q1hQ12Q2HQ1WO1Q2Hf9O1O3Q1~Q1hQ12Q2IQ1WO1Q2If9O1O3Q1hQ12Q2JQ1WO1Q2Jf9O1O3O2O2O2O2O2Q1~Q1hQ12Q1qQ1Xf:O1O3Q1~Q1hQ12Q2GQ1aO1Q2Gf:O1O3Q1~Q1hQ12Q1LQ1aO1Q1Lf:O1O3Q1~Q1hQ12Q2HQ1aO1Q2Hf:O1O3Q1~Q1hQ12Q2IQ1aO1Q2If:O1O3Q1hQ12Q2JQ1aO1Q2Jf:O1O3O2O2O2O2Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>Q1rO1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17f9O1Q18f:O1O2O1S4jQ1GO2O1S4kO2S4lQ1_Q1`Q1rQ1JQ1KQ1LQ1rO1Q4jO2O1O2S4mQ1VQ1rQ1XQ1rO1Q1ZQ12Q1[f:O1Q16Q1\f:O1Q4jO2Q4jO4S4nO3S4oO2Q4mn0112000020100Q1cQ1IQ11Q4lQ1dQ1OQ1Pf:Q1JQ1KQ1Qf:O1Q15Q16Q1Rf9O1Q1Sf:O1O2O1O2O1O2Q1JQ1KQ1Tf:O1Q4jO2O1O2S4pQ4oO2Q4pn0112000020100Q1tO2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>f;O1Q1FO2Q1GO2O1Q4kO2S4qQ1_Q1`f;Q1JQ1KQ1Lf;O1Q4jO2O1O2S4rQ1Vf;Q1Xf;O1Q4nO3S4sO2Q4rn0112000020000f8f7f6O4Q1cQ1IQ11Q4qQ1dQ4pQ4sO2Q4pn0112000020100Q1ff;O1O2O4O3f0Q1hQ12Q1XQ1?f<f9f8f7O4O1Q1Xf<O1O3Q1~Q1hQ12Q2GQ1?f=f:f9f8O4S4tO1Q2Gf=O1O3Q1~Q1hQ12Q1LQ4tO1Q1Lf=O1O3Q1~Q1hQ12Q2HQ4tO1Q2Hf=O1O3Q1~Q1hQ12Q2IQ4tO1Q2If=O1O3Q1hQ12Q2JQ4tO1Q2Jf=O1O3O2O2O2O2Q1~Q1hQ12Q2GQ1?f>f;f:f9O4S4uO1Q2Gf>O1O3Q1~Q1hQ12Q1LQ4uO1Q1Lf>O1O3Q1~Q1hQ12Q2HQ4uO1Q2Hf>O1O3Q1~Q1hQ12Q2IQ4uO1Q2If>O1O3Q1hQ12Q2JQ4uO1Q2Jf>O1O3O2O2O2Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>Q1?f?f<f;f:O4S4vO1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17f=O1Q18f>O1O2O1S4wQ1GO2O1S4xO2S4yQ1_Q1`Q4vQ1JQ1KQ1LQ4vO1Q4wO2O1O2S4zQ1VQ4vQ1XQ4vO1Q1ZQ12Q1[f>O1Q16Q1\f>O1Q4wO2Q4wO4S4{O3S4|O2Q4zn0112000020100Q1cQ1IQ11Q4yQ1dQ1OQ1Pf>Q1JQ1KQ1Qf>O1Q15Q16Q1Rf=O1Q1Sf>O1O2O1O2O1O2Q1JQ1KQ1Tf>O1Q4wO2O1O2S4}Q4|O2Q4}n0112000020100Q1fQ4vO1O2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>f?O1Q1FO2Q1GO2O1Q4xO2S4~Q1_Q1`f?Q1JQ1KQ1Lf?O1Q4wO2O1O2S50Q1Vf?Q1Xf?O1Q4{O3S51O2Q50n0112000020000f<f;f:O4Q1cQ1IQ11Q4~Q1dQ4}Q51O2Q4}n0112000020100Q1ff?O1O2O4O3f0Q1hQ12Q2GQ1?f@f=f<f;O4O1Q2Gf@O1O3Q1~Q1hQ12Q1LQ1?fAf>f=f<O4S52O1Q1LfAO1O3Q1~Q1hQ12Q2HQ52O1Q2HfAO1O3Q1~Q1hQ12Q2IQ52O1Q2IfAO1O3Q1hQ12Q2JQ52O1Q2JfAO1O3O2O2O2Q1~Q1hQ12Q1LQ1?fBf?f>f=O4S53O1Q1LfBO1O3Q1~Q1hQ12Q2HQ53O1Q2HfBO1O3Q1~Q1hQ12Q2IQ53O1Q2IfBO1O3Q1hQ12Q2JQ53O1Q2JfBO1O3O2O2Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>Q1?fCf@f?f>O4S54O1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17fAO1Q18fBO1O2O1S55Q1GO2O1S56O2S57Q1_Q1`Q54Q1JQ1KQ1LQ54O1Q55O2O1O2S58Q1VQ54Q1XQ54O1Q1ZQ12Q1[fBO1Q16Q1\fBO1Q55O2Q55O4S59O3S5:O2Q58n0112000020100Q1cQ1IQ11Q57Q1dQ1OQ1PfBQ1JQ1KQ1QfBO1Q15Q16Q1RfAO1Q1SfBO1O2O1O2O1O2Q1JQ1KQ1TfBO1Q55O2O1O2S5;Q5:O2Q5;n0112000020100Q1fQ54O1O2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>fCO1Q1FO2Q1GO2O1Q56O2S5<Q1_Q1`fCQ1JQ1KQ1LfCO1Q55O2O1O2S5=Q1VfCQ1XfCO1Q59O3S5>O2Q5=n0112000020000f@f?f>O4Q1cQ1IQ11Q5<Q1dQ5;Q5>O2Q5;n0112000020100Q1ffCO1O2O4O3f0Q1hQ12Q1LQ1?fDfAf@f?O4O1Q1LfDO1O3Q1~Q1hQ12Q2HQ1?fEfBfAf@O4S5?O1Q2HfEO1O3Q1~Q1hQ12Q2IQ5?O1Q2IfEO1O3Q1hQ12Q2JQ5?O1Q2JfEO1O3O2O2Q1~Q1hQ12Q2HQ1?fFfCfBfAO4S5@O1Q2HfFO1O3Q1~Q1hQ12Q2IQ5@O1Q2IfFO1O3Q1hQ12Q2JQ5@O1Q2JfFO1O3O2Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>Q1?fGfDfCfBO4S5AO1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17fEO1Q18fFO1O2O1S5BQ1GO2O1S5CO2S5DQ1_Q1`Q5AQ1JQ1KQ1LQ5AO1Q5BO2O1O2S5EQ1VQ5AQ1XQ5AO1Q1ZQ12Q1[fFO1Q16Q1\fFO1Q5BO2Q5BO4S5FO3S5GO2Q5En0112000020100Q1cQ1IQ11Q5DQ1dQ1OQ1PfFQ1JQ1KQ1QfFO1Q15Q16Q1RfEO1Q1SfFO1O2O1O2O1O2Q1JQ1KQ1TfFO1Q5BO2O1O2S5HQ5GO2Q5Hn0112000020100Q1fQ5AO1O2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>fGO1Q1FO2Q1GO2O1Q5CO2S5IQ1_Q1`fGQ1JQ1KQ1LfGO1Q5BO2O1O2S5JQ1VfGQ1XfGO1Q5FO3S5KO2Q5Jn0112000020000fDfCfBO4Q1cQ1IQ11Q5IQ1dQ5HQ5KO2Q5Hn0112000020100Q1ffGO1O2O4O3f0Q1hQ12Q2HQ1?fHfEfDfCO4O1Q2HfHO1O3Q1~Q1hQ12Q2IQ1?fIfFfEfDO4S5LO1Q2IfIO1O3Q1hQ12Q2JQ5LO1Q2JfIO1O3O2Q1~Q1hQ12Q2IQ1?fJfGfFfEO4S5MO1Q2IfJO1O3Q1hQ12Q2JQ5MO1Q2JfJO1O3Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>Q1?fKfHfGfFO4S5NO1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17fIO1Q18fJO1O2O1S5OQ1GO2O1S5PO2S5QQ1_Q1`Q5NQ1JQ1KQ1LQ5NO1Q5OO2O1O2S5RQ1VQ5NQ1XQ5NO1Q1ZQ12Q1[fJO1Q16Q1\fJO1Q5OO2Q5OO4S5SO3S5TO2Q5Rn0112000020100Q1cQ1IQ11Q5QQ1dQ1OQ1PfJQ1JQ1KQ1QfJO1Q15Q16Q1RfIO1Q1SfJO1O2O1O2O1O2Q1JQ1KQ1TfJO1Q5OO2O1O2S5UQ5TO2Q5Un0112000020100Q1fQ5NO1O2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>fKO1Q1FO2Q1GO2O1Q5PO2S5VQ1_Q1`fKQ1JQ1KQ1LfKO1Q5OO2O1O2S5WQ1VfKQ1XfKO1Q5SO3S5XO2Q5Wn0112000020000fHfGfFO4Q1cQ1IQ11Q5VQ1dQ5UQ5XO2Q5Un0112000020100Q1ffKO1O2O4O3f0Q1hQ12Q2IQ1?fLfIfHfGO4O1Q2IfLO1O3Q1hQ12Q2JQ1?fMfJfIfHO4O1Q2JfMO1O3Q13Q12Q1>fNO1Q12Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=f0Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17fMO1Q18fNO1O2O1S5YQ1GO2O1S5ZO2S5[Q1_Q1`Q1?fOfLfKfJO4S5\Q1JQ1KQ1LQ5\O1Q5YO2O1O2S5]Q1IQ12Q1;Q1<Q2GQ5\O1Q1GO2O1S5^g019^S5_Q1XQ5\O1S5`Q1ZQ12Q1[fNO1Q16Q1\fNO1Q5YO2Q5YO4S5aO2g01;=S5bQ5`Q5aO2n0100000020000S5cO2Q5]n0112000020100Q1cQ1IQ11Q5[Q1dQ1OQ1PfNQ1JQ1KQ1QfNO1Q15Q16Q1RfMO1Q1SfNO1O2O1O2O1O2Q1JQ1KQ1TfNO1Q5YO2O1O2S5dQ5cO2Q5dn0112000020100Q1KQ1KQ1KQ2HQ5\O1Q1IQ12Q1;Q1<Q2IQ5\O1Q1GO2O1Q1BQ1CQ1CQ1CQ1CQ1EO1O1O1O1S5eO1S5fQ1Gn0100000020000S5gO2Q1IQ12Q1<Q2JQ5\O1S5hg01<^S5iO2Q1BQ1CQ5eO1S5jO1S5kQ1Gn0100000020000S5lO2Q1IQ12g01>7S5mQ1<Q5hg01>TS5nO2Q1<Q5hg01?mS5oO2O2Q1BQ1CQ5jO1O1S5pQ1Gn0100000020000S5qO2S5rO2O4Q1^Q10Q11Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>fOO1Q1FO2Q1GO2O1Q5ZO2S5sQ1_Q1`fOQ1JQ1KQ1LfOO1Q5YO2O1S5tO2S5uQ1IQ12Q1;Q1<Q2GfOO1Q1GO2O1Q5_Q1XfOO1Q5aO2S5vQ5bQ1XfOO1Q5aO2S5wn0100000020000S5xO2Q5un0112000020100fLfKfJO4Q1cQ1IQ11Q5sQ1dQ5dQ5xO2Q5dn0112000020100S5yQ1KQ1KQ1KQ2HfOO1Q1IQ12Q1;Q1<Q2IfOO1Q1GO2O1Q5fQ1Gn0100000020000O2S5zQ1IQ12Q1<Q2JfOO1Q5iO2Q5kQ1Gn0100000020000O2Q1IQ12Q5mQ1<Q2JfOO1Q5nO2Q1<Q2JfOO1Q5oO2O2Q5pQ1Gn0100000020000O2O2S5{O4S5|O3i261zpB0126Q13Q12Q1XfNO1Q12Q1hQ14Q1^Q10Q11Q1IQ10Q5sQ1_Q5]Q1IQ12Q5^Q5_f0Q5aO2Q5bf0Q5aO2n0100000020000S5}O2Q5]n0112000020100Q1cQ1IQ11Q5sQ1dQ5dQ5}O2Q5dn0112000020100Q5rO2O4Q5|O3pB0126Q13Q12Q2GfNO1Q12Q1hQ14Q1^Q10Q11Q1IQ10Q5sQ1_Q5]Q1IQ12Q1HQ5vQ5wn0100000020000S5~O2Q5]n0112000020100Q1cQ1IQ11Q5sQ1dQ5dQ5~O2Q5dn0112000020100Q5rO2O4Q5|O3pB0126Q13Q12Q1LfNO1Q12Q1hQ14Q1^Q10Q11Q1IQ10Q5sQ1_Q1`Q5\Q1JQ1Kf0Q5YO2O1O2S60Q5xO2Q60n0112000020100Q1cQ5yQ5rO2O4Q5|O3pB0126Q13Q12Q2HfNO1Q12Q1hQ14Q1^Q10Q11Q1IQ10Q5sQ1_Q1`Q5\Q5tO2S61Q5xO2Q61n0112000020100S62Q1cQ5yQ1KQ1KQ1Kf0Q5gO2Q5lO2Q5qO2O2O4Q5|O3pB0126Q13Q12Q2IfNO1Q12Q1hQ14Q1^Q10Q11Q62Q1cQ5yQ1KQ1KQ1KQ2HfOO1Q1IQ12Q1HQ5fQ1Gn0100000020000O2Q5lO2Q5qO2O2O4Q5|O3pB0126Q13Q12Q2JfNO1Q12Q1hQ14Q1^Q10Q11Q62Q1cQ5yQ1KQ1KQ5zQ1IQ12Q1<f0Q5iO2Q5kQ1Gn0100000020000O2Q1IQ12Q5mQ1<f0Q5nO2Q1<f0Q5oO2O2Q5pQ1Gn0100000020000O2O2O4Q5|O3pB0126Q13Q10Q1?Q1IQ10Q1:Q1;Q1<Q1=Q1>fNO1Q1FO2Q1GO2O1Q1;Q1<Q15Q16Q17fLO1Q18fMO1O2O1S63Q1GO2O1S64O2S65Q1_Q1`fNQ1JQ1KQ1LfNO1Q63O2O1S66O2S67Q1IQ12Q1;Q1<Q2GfNO1Q1GO2O1Q5_Q1XfNO1Q1ZQ12Q1[fMO1Q16Q1\fMO1Q63O2Q63O4S68O2Q5bQ1XfNO1Q68O2n0100000020000S69O2Q67n0112000020100fKfJfIO4S6:Q10Q1hQ14Q1^Q10Q11f0Q5{O4Q5|O3i271ipB0127Q2[Q14Q1^Q10Q11Q6:Q1cQ1IQ11Q65Q1dQ1OQ1PfMQ1JQ1KQ1QfMO1Q15Q16Q1RfLO1Q1SfMO1O2O1O2O1O2Q1JQ1KQ1TfMO1Q63O2O1O2S6;Q69O2Q6;n0112000020100Q1KQ1KQ1KQ2HfNO1Q1IQ12Q1;Q1<Q2IfNO1Q1GO2O1Q5fQ1Gn0100000020000O2Q1IQ12Q1<Q2JfNO1Q5iO2Q5kQ1Gn0100000020000O2Q1IQ12Q5mQ1<Q2JfNO1Q5nO2Q1<Q2JfNO1Q5oO2O2Q5pQ1Gn0100000020000O2O2O4O2Q1IQ10Q65Q1_Q1`Q1?fNfKfJfIO4S6<Q66O2S6=Q69O2Q6=n0112000020100g01AGQ65Q66Q69fNfKfJfIO7O6Q2JQ6<O1f0O6Q2IQ6<O1f1O6Q2HQ6<O1f5O6Q1LQ6<O1S6>f9O6Q2GQ6<O1f=O6Q1XQ6<O1S6?fAO6Q1>Q6<O1S6@fEO6Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q6@Q1FO2Q1GO2O1Q64O2S6AQ1_Q1`Q6<Q1JQ1KQ6>Q63O2O1O2S6BQ1VQ6<Q6?Q68O3S6CO2Q6Bn0112000020100Q1cQ1IQ11Q6AQ1dQ6;Q6CO2Q6;n0112000020100Q1fQ6<O1O2O4Q1^Q10Q11Q1?Q1IQ10Q65Q1_Q67Q1VfNQ1XfNO1Q68O3S6DO2Q67n0112000020000fKfJfIO4Q1cQ1IQ11Q65Q1dQ6;Q6DO2Q6;n0112000020100Q1ffNO1O2O4O3ei282F7pB0128i292F6pB0129f1f0O2n2001000010121000000i2:1HpB012:i2;2F5pB012;f1f0O2n2001000010121000000pB012:i2<2F4pB012<f1f0O2n2001000010121000000pB012:i2=2F3pB012=f1f0O2n2001000010121000000pB012:i2>2F2pB012>f1f0O2n2011000010121000000pB012:i2?2F1pB012?f1f0O2n2011000010121000000i2@1FpB212@Q1hQ14Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q4\Q1FO2Q1GO2O1Q1;Q1<Q19Q1GO2O1S6EO2S6FQ1_Q1`Q4[Q1JQ1KQ4^Q19O2O1O2S6GQ1VQ4[Q4]Q1ZQ12Q1[f4O1Q16Q1\f4O1Q19O2Q19O4S6HO3S6IO2Q6Gn0112000020100Q1cQ1IQ11Q6FQ1dQ1OQ1Pf4Q1JQ1KQ1Qf4O1Q15Q16Q1Rf3O1Q1Sf4O1O2O1O2O1O2Q1JQ1KQ1Tf4O1Q19O2O1O2S6JQ6IO2Q6Jn0112000020100Q1fQ4[O1O2O4Q1^Q10Q11Q1?Q1iQ10Q11Q1^Q10Q11Q1IQ10Q1:Q1;Q1<Q1=Q1>f5O1Q1FO2Q1GO2O1Q6EO2S6KQ1_Q1`f5Q1JQ1KQ1Lf5O1Q19O2O1O2S6LQ1Vf5Q1Xf5O1Q6HO3S6MO2Q6Ln0112000020000Q1cQ1IQ11Q6KQ1dQ6JQ6MO2Q6Jn0112000020100Q1ff5O1O2O4S6NO3f2f1f0O4Q1lQ10Q11Q6NO3O4O3eQ1hQ14Q1gQ1^Q10Q11Q1?Q1iQ10Q11Q1nO3f2f1f0O4Q1lQ10Q11Q1nO3O4O3eQ1jf5f4f3O3g01BmS6Of5f4f3O3O6Q1jQ4[f4f3O3Q6OQ4[f4f3O3O6i2A4copypB012Ai2B1epB012Bi2C3srcpB012Ci2D1rpB012Di2E1cpB012Ei2F1spB012Fo").
Qed.

  Lemma lv_pre_fresh : forall s c r wb w,
    lv_pre (iset_window (iset_window_blk s wb) w) c r
    = (iset_window (iset_window_blk (fst (lv_pre s c r)) wb) w, snd (lv_pre s c r)).
  Proof.
    intros. rewrite !lv_pre_shape. cbv zeta. cbn [fst snd]. unfold UPDATE_CHECK_bytes, dt_model. saccA. rewrite bk_fresh. reflexivity.
  Qed.

  
  
  
  Lemma inf_leave_eq0 : forall {St'} (hooks : zhooks St') flush s c r (g : St'),
    inf_leave hooks flush (mkW s c r) g
    = sbind (if lv_cond flush (s_rest s r) (c_rest c r) r
             then updatewindow hooks (fst (lv_pre (s_rest s r) (c_rest c r) r)) (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r))
                               (wrap32 (ir_out r - ic_avail_out (c_rest c r)))
             else sret (Some (fst (lv_pre (s_rest s r) (c_rest c r) r))))
            (fun so => match so with
                       | None => sret (lv_mem (s_rest s r) (c_rest c r) r)
                       | Some s' => sret (s', zret_of_icall (snd (lv_pre (s_rest s r) (c_rest c r) r))
                                                (ret_model flush (wrap32 (ir_in r - ic_avail_in (c_rest c r))) (wrap32 (ir_out r - ic_avail_out (c_rest c r))) r))
                       end) g.
  Proof.
    intros. unfold inf_leave, lv_mem, lv_pre, lv_cond, ret_model, dt_model. cbn [w_s w_c w_r RESTORE].
    change (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) with (s_rest s r).
    change (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) with (c_rest c r).
    cbv zeta.
    lazymatch goal with |- context [if negb (Z.land ?w 4 =? 0) && ?o then _ else _] => destruct (negb (Z.land w 4 =? 0) && o) end; reflexivity.
  Qed.

  Lemma inf_leave_eq : forall {St'} (hooks : zhooks St') flush s c r (g : St'),
    inf_leave hooks flush (mkW s c r) g
    = sbind (if lv_cond flush (s_rest s r) (c_rest c r) r
             then updatewindow hooks (s_rest s r) (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r)) (wrap32 (ir_out r - ic_avail_out (c_rest c r)))
             else sret (Some (s_rest s r)))
            (fun so => match so with
                       | None => sret (lv_mem (s_rest s r) (c_rest c r) r)
                       | Some s' => sret (lv_fin flush s' (c_rest c r) r)
                       end) g.
  Proof.
    intros. rewrite inf_leave_eq0.
    set (S0 := s_rest s r). set (C0 := c_rest c r).
    destruct (lv_pre_fields S0 C0 r) as (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (lv_cond flush S0 C0 r).
    2:{ unfold sbind, sret. cbn [mbind fst snd]. rewrite lv_fin_pre. reflexivity. }
    destruct (is_window_blk S0) as [b|] eqn:EB.
    - rewrite (updatewindow_some hooks (fst (lv_pre S0 C0 r)) _ _ _ b) by exact F3.
      rewrite (updatewindow_some hooks S0 _ _ _ b EB).
      unfold sbind, sret. cbn [mbind fst snd]. rewrite lv_fin_pre, lv_pre_updw. reflexivity.
    - rewrite !updatewindow_unfold. rewrite F3, EB, F4.
      rewrite !sbind_assoc.
      assert (SE : forall {A B} (m : SM St' A) (f f' : A -> SM St' B) g0, (forall a g1, f a g1 = f' a g1) -> sbind m f g0 = sbind m f' g0).
      { intros A B m f f' g0 H. unfold sbind. f_equal. extensionality p. destruct p. apply H. }
      apply SE. intros a g1. destruct a as [[b g']|].
      + rewrite !sbind_ret_l. rewrite !updw_body_eq. rewrite !sbind_ret_l.
        rewrite lv_fin_pre, lv_pre_updw, lv_pre_fresh. cbn [fst snd]. reflexivity.
      + rewrite !sbind_ret_l. reflexivity.
  Qed.

  Lemma c_rest_facts : forall c r,
    ic_next_in (c_rest c r) = ir_next r /\ ic_avail_in (c_rest c r) = ir_have r /\ ic_next_out (c_rest c r) = ir_put r
    /\ ic_avail_out (c_rest c r) = ir_left r /\ ic_outbuf (c_rest c r) = ic_outbuf c /\ ic_input (c_rest c r) = ic_input c
    /\ ic_total_in (c_rest c r) = ic_total_in c /\ ic_total_out (c_rest c r) = ic_total_out c /\ ic_adler (c_rest c r) = ic_adler c
    /\ ic_data_type (c_rest c r) = ic_data_type c /\ ic_msg (c_rest c r) = ic_msg c.
  Proof. intros. repeat split; reflexivity. Qed.
  Lemma s_rest_facts : forall s r,
    is_bits (s_rest s r) = ir_bits r /\ is_hold (s_rest s r) = ir_hold r /\ is_mode (s_rest s r) = is_mode s /\ is_wsize (s_rest s r) = is_wsize s
    /\ is_wrap (s_rest s r) = is_wrap s /\ is_flags (s_rest s r) = is_flags s /\ is_check (s_rest s r) = is_check s
    /\ is_window_blk (s_rest s r) = is_window_blk s /\ is_wbits (s_rest s r) = is_wbits s /\ is_self_blk (s_rest s r) = is_self_blk s
    /\ is_window (s_rest s r) = is_window s /\ is_lens (s_rest s r) = is_lens s /\ is_work (s_rest s r) = is_work s /\ is_codes (s_rest s r) = is_codes s
    /\ is_total (s_rest s r) = is_total s /\ is_last (s_rest s r) = is_last s.
  Proof. intros. repeat split; reflexivity. Qed.

  
  Definition lv_s2 (s : inflate_state) (out : Z) : inflate_state := iset_total s (wrap64 (is_total s + out)).
  Definition lv_c2 (c : icall) (in_ out : Z) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + in_))) (wrap64 (ic_total_out c + out)).

  Lemma lv_fin_nocheck : forall flush s c r in_ out,
    in_ = wrap32 (ir_in r - ic_avail_in c) -> out = wrap32 (ir_out r - ic_avail_out c) ->
    (Z.land (is_wrap s) 4 = 0 \/ out = 0) ->
    lv_fin flush s c r = (lv_s2 s out, zret_of_icall (icset_data_type (lv_c2 c in_ out) (dt_model (lv_s2 s out))) (ret_model flush in_ out r)).
  Proof.
    intros flush s c r in_ out -> -> Hc. unfold lv_fin, lv_s2, lv_c2.
    replace (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) with (is_wrap s) by (destruct s; reflexivity).
    destruct Hc as [Hc|Hc]; rewrite Hc, ?Z.eqb_refl; cbn [negb andb]; [| rewrite Bool.andb_false_r]; reflexivity.
  Qed.
  Lemma lv_fin_check : forall flush s c r in_ out,
    in_ = wrap32 (ir_in r - ic_avail_in c) -> out = wrap32 (ir_out r - ic_avail_out c) ->
    Z.land (is_wrap s) 4 <> 0 -> out <> 0 ->
    let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
    lv_fin flush s c r = (iset_check (lv_s2 s out) v,
                          zret_of_icall (icset_data_type (icset_adler (lv_c2 c in_ out) v) (dt_model (iset_check (lv_s2 s out) v))) (ret_model flush in_ out r)).
  Proof.
    intros flush s c r in_ out -> -> Hw Ho. unfold lv_fin, lv_s2, lv_c2. cbv zeta.
    replace (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) with (is_wrap s) by (destruct s; reflexivity).
    replace (is_check (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) with (is_check s) by (destruct s; reflexivity).
    replace (ic_outbuf (icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (ir_in r - ic_avail_in c)))) (wrap64 (ic_total_out c + wrap32 (ir_out r - ic_avail_out c)))))
      with (ic_outbuf c) by (destruct c; reflexivity).
    replace (ic_next_out (icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (ir_in r - ic_avail_in c)))) (wrap64 (ic_total_out c + wrap32 (ir_out r - ic_avail_out c)))))
      with (ic_next_out c) by (destruct c; reflexivity).
    rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Ho). cbn [negb andb].
    unfold UPDATE_CHECK_bytes.
    replace (is_flags (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) with (is_flags s) by (destruct s; reflexivity).
    reflexivity.
  Qed.

  
  
  

  Lemma iset_hold_bits_comm : forall s h b, iset_hold (iset_bits s b) h = iset_bits (iset_hold s h) b.
  Proof. intros s h b. destruct s. reflexivity. Qed.
  Lemma iset_mode_facts : forall s v,
    is_window_blk (iset_mode s v) = is_window_blk s /\ is_window (iset_mode s v) = is_window s
    /\ is_self_blk (iset_mode s v) = is_self_blk s /\ iblocks (iset_mode s v) = iblocks s
    /\ is_lens (iset_mode s v) = is_lens s /\ is_work (iset_mode s v) = is_work s /\ is_codes (iset_mode s v) = is_codes s
    /\ is_wbits (iset_mode s v) = is_wbits s.
  Proof. intros s v. destruct s. repeat split; reflexivity. Qed.

End Proofs.
