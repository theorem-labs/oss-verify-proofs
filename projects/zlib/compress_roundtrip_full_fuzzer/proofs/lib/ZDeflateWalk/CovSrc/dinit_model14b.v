(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: zlib 1.4 editions of deflateSetDictionary_m and deflateInit2_m, made from ZDeflate/Deflate.v and ZDeflate/RefDeflSafeI5b.v, with their bridges. *)
(** The zlib 1.4 editions deflateSetDictionary14_m and deflateInit2_m14 of the model, each with its bridge to the
    ZDeflate model.  Their model texts and copied proofs are those of ZDeflate/Deflate.v and
    ZDeflate/RefDeflSafeI5b.v, changed by counted substitutions. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateSafe RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.CovSrc Require Import drepg_form drepg_dinit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(** * 1. deflateSetDictionary *)

(** zlib 1.4 deflate.c (l.570-572) adds one reject case to the 1.3.1 test that the ZDeflate model states (Deflate.v
    l.180): wrap is 0 and strstart differs from block_start gives Z_STREAM_ERROR.  The text below is
    the ZDeflate deflateSetDictionary_m with that one disjunct added to the reject test; every other line is byte-equal. *)
Definition deflateSetDictionary14_m (s : deflate_state) (zc : ZCall) (dictionary : list Z)
  : deflate_state * ZRet :=
  let cs := cstrm_of_call zc in
  let s := set_strm s cs in
  let dictLength := zlength dictionary in
  if deflateStateCheck s then (s, zret_of_cs cs Z_STREAM_ERROR)
  else
    let wrap := ds_wrap s in
    if (wrap =? 2) || ((wrap =? 1) && negb (ds_status s =? INIT_STATE)) || negb (ds_lookahead s =? 0)
        || ((wrap =? 0) && negb (ds_strstart s =? ds_block_start s))
    then (s, zret_of_cs cs Z_STREAM_ERROR)
    else
      let s := if Z.eqb wrap 1
               then set_strm s (cset_adler (ds_strm s) (adler32_upd (cs_adler (ds_strm s)) dictionary))
               else s in
      let s := set_wrap s 0 in

      let '(s, dict) :=
        if Z.leb (ds_w_size s) dictLength then
          let s := if Z.eqb wrap 0 then
                     let s := clear_hash s in
                     let s := set_strstart s 0 in
                     let s := set_block_start s 0 in
                     set_insert s 0
                   else s in
          (s, zskipn (dictLength - ds_w_size s) dictionary)
        else (s, dictionary) in

      let saved := ds_strm s in
      let s := set_strm s (cset_avail_in (cset_next_in (cset_input saved (arr_of_list dict)) 0) (zlength dict)) in
      let s := fill_window s in
      let s := setdict_outer (Z.to_nat (zlength dict + 2)) s in
      let s := set_strstart s (ds_strstart s + ds_lookahead s) in
      let s := set_block_start s (ds_strstart s) in
      let s := set_insert s (ds_lookahead s) in
      let s := set_lookahead s 0 in
      let s := set_prev_length s (MIN_MATCH - 1) in
      let s := set_match_length s (MIN_MATCH - 1) in
      let s := set_match_available s 0 in

      let st := ds_strm s in
      let st := cset_input (cset_next_in (cset_avail_in st (cs_avail_in saved)) (cs_next_in saved)) (cs_input saved) in
      let s := set_strm s st in
      let s := set_wrap s wrap in
      (s, zret_of_cs (ds_strm s) Z_OK).

(** the added reject case, on the state after the strm store *)
Definition dm14_sd14_rej (s : deflate_state) : bool :=
  (ds_wrap s =? 0) && negb (ds_strstart s =? ds_block_start s).

(** the 1.4 call is the ZDeflate call unless the added case rejects *)
Lemma deflateSetDictionary14_m_wrap : forall s zc dictionary,
  deflateSetDictionary14_m s zc dictionary =
  if negb (deflateStateCheck (set_strm s (cstrm_of_call zc))) && dm14_sd14_rej (set_strm s (cstrm_of_call zc))
  then (set_strm s (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR)
  else deflateSetDictionary_m s zc dictionary.
Proof.
  intros s zc dictionary.
  unfold deflateSetDictionary14_m, deflateSetDictionary_m, dm14_sd14_rej. cbv zeta.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))); [reflexivity|].
  destruct ((ds_wrap (set_strm s (cstrm_of_call zc)) =? 0)
            && negb (ds_strstart (set_strm s (cstrm_of_call zc)) =? ds_block_start (set_strm s (cstrm_of_call zc)))).
  - rewrite Bool.orb_true_r. reflexivity.
  - rewrite Bool.orb_false_r. reflexivity.
Qed.

(** THE BRIDGE: equal to the ZDeflate model whenever wrap is nonzero or strstart equals block_start *)
Theorem deflateSetDictionary14_mb : forall s zc dictionary,
  ds_wrap s <> 0 \/ ds_strstart s = ds_block_start s ->
  deflateSetDictionary14_m s zc dictionary = deflateSetDictionary_m s zc dictionary.
Proof.
  intros s zc dictionary H. rewrite deflateSetDictionary14_m_wrap.
  assert (E : dm14_sd14_rej (set_strm s (cstrm_of_call zc)) = false).
  { unfold dm14_sd14_rej. cbn [ds_wrap ds_strstart ds_block_start set_strm].
    destruct H as [H | H].
    - apply Z.eqb_neq in H. rewrite H. reflexivity.
    - rewrite H, Z.eqb_refl. destruct (ds_wrap s =? 0); reflexivity. }
  rewrite E, Bool.andb_false_r. reflexivity.
Qed.

(** the added case does reject: a valid state with wrap 0 and strstart apart from block_start *)
Lemma deflateSetDictionary14_m_rej : forall s zc dictionary,
  deflateStateCheck (set_strm s (cstrm_of_call zc)) = false -> ds_wrap s = 0 -> ds_strstart s <> ds_block_start s ->
  deflateSetDictionary14_m s zc dictionary = (set_strm s (cstrm_of_call zc), zret_of_cs (cstrm_of_call zc) Z_STREAM_ERROR).
Proof.
  intros s zc dictionary Hc Hw Hs. rewrite deflateSetDictionary14_m_wrap, Hc.
  assert (E : dm14_sd14_rej (set_strm s (cstrm_of_call zc)) = true).
  { unfold dm14_sd14_rej. cbn [ds_wrap ds_strstart ds_block_start set_strm].
    rewrite Hw. apply Z.eqb_neq in Hs. rewrite Hs. reflexivity. }
  rewrite E. reflexivity.
Qed.

(** * 2. deflateInit2_ *)

(** zlib 1.4 deflate.c (l.440-444) zeroes the whole state block right after its allocation (zmemzero over
    sizeof(deflate_state)) and then stores strm.  The ZDeflate model builds the state with ds_of_oracle from the allocation
    oracle of that block; deflateInit2_m14 is the ZDeflate deflateInit2_m text with that one oracle replaced by
    dm14_init14_g, the zero oracle.  The zero covers the whole 1.4 block, including the
    two tail fields that the 1.3.1 layout, and so the ZDeflate record, lacks; lm_init's CLEAR_HASH stores 0 into one of them
    again, the value the zeroing left there.  The later steps (deflateReset = deflateResetKeep + lm_init) are the
    ZDeflate ones: a comparison of the two zlib versions found them equal on every ZDeflate record field, and the
    fields that differ are exactly the ones the ZDeflate state reads from the oracle. *)
Definition dm14_init14_g : Z -> Z := fun _ => 0.

Section WithHooks14.
  Context {St : Type}.
  Variable hooks : zhooks St.

  Definition deflateInit2_m14 (zc : ZCall) (level method windowBits memLevel strategy : Z)
    : SM St (option deflate_state * ZRet) :=

    let cs := cset_msg (cstrm_of_call zc) MSG_NULL in

    let level := if Z.eqb level Z_DEFAULT_COMPRESSION then 6 else level in

    let '(wrap, windowBits, bad) :=
      if Z.ltb windowBits 0 then (0, - windowBits, Z.ltb windowBits (-15))
      else if Z.ltb 15 windowBits then (2, windowBits - 16, false)
      else (1, windowBits, false) in
    if bad then sret (None, zret_of_cs cs Z_STREAM_ERROR)
    else if (memLevel <? 1) || (MAX_MEM_LEVEL <? memLevel) || negb (method =? Z_DEFLATED)
            || (windowBits <? 8) || (15 <? windowBits) || (level <? 0) || (9 <? level)
            || (strategy <? 0) || (Z_FIXED <? strategy) || ((windowBits =? 8) && negb (wrap =? 1))
    then sret (None, zret_of_cs cs Z_STREAM_ERROR)
    else
      let windowBits := if Z.eqb windowBits 8 then 9 else windowBits in

      do r0 <- zalloc hooks 1 SIZEOF_deflate_state ;
      match r0 with
      | None => sret (None, zret_of_cs cs Z_MEM_ERROR)
      | Some (b0, g0) =>
        let s := ds_of_oracle dm14_init14_g b0 cs in
        let s := set_status s INIT_STATE in
        let s := set_wrap s wrap in
        let s := set_gzhead s 0 in
        let s := set_w_bits s windowBits in
        let s := set_w_size s (Z.shiftl 1 windowBits) in
        let s := set_w_mask s (ds_w_size s - 1) in
        let s := set_hash_bits s (memLevel + 7) in
        let s := set_hash_size s (Z.shiftl 1 (ds_hash_bits s)) in
        let s := set_hash_mask s (ds_hash_size s - 1) in
        let s := set_hash_shift s ((ds_hash_bits s + MIN_MATCH - 1) / MIN_MATCH) in

        do rw <- zalloc hooks (ds_w_size s) 2 ;
        let s := match rw with
                 | Some (bw, gw) => set_window_blk (set_window s (blk_bytes gw (2 * ds_w_size s))) (Some bw)
                 | None => set_window_blk (set_window s (arr_make 0 0)) None
                 end in
        do rp <- zalloc hooks (ds_w_size s) 2 ;
        let s := match rp with
                 | Some (bp, gp) => set_prev_blk (set_prev s (blk_ush gp (ds_w_size s))) (Some bp)
                 | None => set_prev_blk (set_prev s (arr_make 0 0)) None
                 end in
        do rh <- zalloc hooks (ds_hash_size s) 2 ;
        let s := match rh with
                 | Some (bh, gh) => set_head_blk (set_head s (blk_ush gh (ds_hash_size s))) (Some bh)
                 | None => set_head_blk (set_head s (arr_make 0 0)) None
                 end in
        let s := set_high_water s 0 in
        let s := set_lit_bufsize s (Z.shiftl 1 (memLevel + 6)) in

        do rb <- zalloc hooks (ds_lit_bufsize s) LIT_BUFS ;
        let s := match rb with
                 | Some (bb, gb) => set_pending_buf_blk (set_pending_buf s (blk_bytes gb (ds_lit_bufsize s * 4))) (Some bb)
                 | None => set_pending_buf_blk (set_pending_buf s (arr_make 0 0)) None
                 end in
        let s := set_pending_buf_size s (ds_lit_bufsize s * 4) in

        match ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s with
        | Some _, Some _, Some _, Some _ =>
            let s := set_sym_end s ((ds_lit_bufsize s - 1) * 3) in
            let s := set_level s level in
            let s := set_strategy s strategy in
            let s := set_method s (wrap8 method) in
            let '(s, rc) := deflateReset s in
            sret (Some s, zret_of_cs (ds_strm s) rc)
        | _, _, _, _ =>
            let s := set_status s FINISH_STATE in
            let s := set_strm s (cset_msg (ds_strm s) (MSG_ERR Z_MEM_ERROR)) in
            do _ <- deflateEnd_core hooks s ;
            sret (None, zret_of_cs (ds_strm s) Z_MEM_ERROR)
        end
      end.
End WithHooks14.
Local Close Scope sm_scope.

(** the choice list of the dhooks model with its first allocation (the state block) reading 0 *)
Definition dm14_zfirst (chs : DCH) : DCH :=
  match chs with
  | Some (b0, _) :: t => Some (b0, dm14_init14_g) :: t
  | _ => chs
  end.

(** the agreeing fields (gzhead, matches, insert, block_start, lookahead, match_length,
    prev_length, match_available), the fields DSFg reads (dsf_same) and wrap, and status and strm *)
Definition dm14_di14_agree (s14 s42 : deflate_state) : Prop :=
  ds_gzhead s14 = ds_gzhead s42 /\ ds_matches s14 = ds_matches s42 /\ ds_insert s14 = ds_insert s42
  /\ ds_block_start s14 = ds_block_start s42 /\ ds_lookahead s14 = ds_lookahead s42
  /\ ds_match_length s14 = ds_match_length s42 /\ ds_prev_length s14 = ds_prev_length s42
  /\ ds_match_available s14 = ds_match_available s42
  /\ dsf_same s42 s14 /\ ds_wrap s14 = ds_wrap s42 /\ ds_status s14 = ds_status s42 /\ ds_strm s14 = ds_strm s42.

Section Run14.
  Variable zc : ZCall.
  Variable level : Z.
  Variable method : Z.
  Variable wb : Z.
  Variable meml : Z.
  Variable strategy : Z.

  (** the run of deflateInit2_m14 under dhooks: the ZDeflate Section Run text (RefDeflSafeI5b.v) with the
      state oracle zeroed *)
  Definition dm14_dbody (s5 : deflate_state) : option deflate_state * ZRet :=
    if all_some s5
    then (Some (fst (deflateReset (s_fin s5 (di_level level) strategy method))),
          zret_of_cs (ds_strm (fst (deflateReset (s_fin s5 (di_level level) strategy method))))
                     (snd (deflateReset (s_fin s5 (di_level level) strategy method))))
    else (None, zret_of_cs (ds_strm (s_fail s5)) Z_MEM_ERROR).

  Lemma dm14_dinit14_run_bad : forall chs, di_bad level method wb meml strategy = true ->
    dpure (deflateInit2_m14 dhooks zc level method wb meml strategy) chs = Some (None, zret_of_cs (cs_init zc) Z_STREAM_ERROR).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad.
    cbv delta [deflateInit2_m14]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota.
    lazymatch goal with |- dpure (if _ then _ else if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    apply Bool.orb_true_iff in Hbad. destruct ((wb <? 0) && (wb <? -15)) eqn:Hb0.
    - cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
    - destruct Hbad as [Hbad|Hbad]; [discriminate Hbad|]. rewrite Hbad. cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
  Qed.

  Lemma dm14_dinit14_run : forall chs, di_bad level method wb meml strategy = false ->
    dpure (deflateInit2_m14 dhooks zc level method wb meml strategy) chs =
    Some (match ohd chs with
          | None => (None, zret_of_cs (cs_init zc) Z_MEM_ERROR)
          | Some (b0, g0) =>
            dm14_dbody (S5og b0 dm14_init14_g (cs_init zc) (di_wrap wb) (di_wb9 wb) meml
                          (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs))))))
          end).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hchk].
    cbv delta [deflateInit2_m14]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota. rewrite Hb0.
    lazymatch goal with |- dpure (if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    rewrite Hchk. dpeel' wb9X.

    erewrite dpure_sbind' by apply dhooks_zalloc.
    destruct (ohd chs) as [[b0 g0]|].
    2: { cbv beta iota delta [dpure sret fst]. subst csX. reflexivity. }
    cbv beta iota.

    dpeel' s0'. dpeel' s1'. dpeel' s2'. dpeel' s3'. dpeel' s4'. dpeel' s5'. dpeel' s6'. dpeel' s7'. dpeel' s8'. dpeel' s9'. dpeel' s10'.
    replace s10' with (s_setup dm14_init14_g b0 csX (di_wrap wb) wb9X meml) by reflexivity. clear s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s11'.
    replace s11' with (s_win (s_setup dm14_init14_g b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) by reflexivity. clear s11'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s12'.
    replace s12' with (s_prv (s_win (s_setup dm14_init14_g b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) by reflexivity. clear s12'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s13'. dpeel' s14'. dpeel' s15'.
    replace s15' with (s_lbs (s_hd (s_prv (s_win (s_setup dm14_init14_g b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) (ohd (otl (otl (otl chs))))) meml) by reflexivity.
    clear s15' s14' s13'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s16'. dpeel' s17'.
    replace s17' with (S5og b0 dm14_init14_g csX (di_wrap wb) wb9X meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) by reflexivity.
    clear s17' s16'.
    subst csX lvX wb9X. change (cset_msg (cstrm_of_call zc) MSG_NULL) with (cs_init zc).
    change (if level =? Z_DEFAULT_COMPRESSION then 6 else level) with (di_level level).
    change (if di_wb wb =? 8 then 9 else di_wb wb) with (di_wb9 wb).

    remember (S5og b0 dm14_init14_g (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as S5 eqn:ES5.
    pose proof (S5og_proj b0 dm14_init14_g (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ.
    cbv zeta in PJ. rewrite <- ES5 in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
    unfold dm14_dbody, all_some. rewrite Ew, Ep, Eh, Eb.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map].
    1: { change (set_method (set_strategy (set_level (set_sym_end S5 ((ds_lit_bufsize S5 - 1) * 3)) (di_level level)) strategy) (wrap8 method))
           with (s_fin S5 (di_level level) strategy method).
         destruct (deflateReset (s_fin S5 (di_level level) strategy method)) as [s' rc'].
         cbv beta iota delta [dpure sret fst snd]. reflexivity. }
    all: change (set_strm (set_status S5 FINISH_STATE) (cset_msg (ds_strm (set_status S5 FINISH_STATE)) (MSG_ERR Z_MEM_ERROR))) with (s_fail S5);
         erewrite dpure_sbind' by apply dhooks_end; cbv beta iota delta [dpure sret fst]; reflexivity.
  Qed.

  (** THE BRIDGE, zfirst form: the 1.4 init is the ZDeflate init on the choice list whose state block reads 0, so every
      ZDeflate fact about a successful init (DR_init, dinit_some, dini_DSFg, ...) holds of the 1.4 init state *)
  Theorem dm14_dinit14_zfirst : forall chs,
    dpure (deflateInit2_m14 dhooks zc level method wb meml strategy) chs
    = dpure (deflateInit2_m dhooks zc level method wb meml strategy) (dm14_zfirst chs).
  Proof.
    intros chs. destruct (di_bad level method wb meml strategy) eqn:Hbad.
    - rewrite (dm14_dinit14_run_bad chs Hbad).
      rewrite (dinit_run_bad zc level method wb meml strategy (dm14_zfirst chs) Hbad). reflexivity.
    - rewrite (dm14_dinit14_run chs Hbad).
      rewrite (dinit_run zc level method wb meml strategy (dm14_zfirst chs) Hbad).
      destruct chs as [|[[b0 g0]|] t]; reflexivity.
  Qed.

  (** THE BRIDGE, field form: on the same choice list, a successful 1.4 init has a successful ZDeflate
      init beside it with the same return value, and the two states agree on the fields of dm14_di14_agree *)
  Theorem dm14_dinit14_agree : forall chs s14 zr,
    dpure (deflateInit2_m14 dhooks zc level method wb meml strategy) chs = Some (Some s14, zr) ->
    exists s42, dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s42, zr)
                /\ dm14_di14_agree s14 s42.
  Proof.
    intros chs s14 zr H.
    destruct (di_bad level method wb meml strategy) eqn:Hbad.
    { rewrite (dm14_dinit14_run_bad chs Hbad) in H. exfalso. apply some_pair_fst in H. cbn [fst] in H. discriminate H. }
    rewrite (dm14_dinit14_run chs Hbad) in H.
    rewrite (dinit_run zc level method wb meml strategy chs Hbad).
    destruct (ohd chs) as [[b0 g0]|]; [| exfalso; apply some_pair_fst in H; cbn [fst] in H; discriminate H].
    cbv beta iota in H |- *.
    pose proof (S5og_proj b0 dm14_init14_g (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs)))
                  (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ1.
    pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs)))
                  (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ2.
    cbv zeta in PJ1, PJ2. destruct PJ1 as (Ew1 & Ep1 & Eh1 & Eb1). destruct PJ2 as (Ew2 & Ep2 & Eh2 & Eb2).
    unfold dm14_dbody, all_some in H. unfold dinit_body, all_some.
    rewrite Ew1, Ep1, Eh1, Eb1 in H. rewrite Ew2, Ep2, Eh2, Eb2.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map] in H |- *.
    1: { change (S5og b0 dm14_init14_g (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb)))
           with (S5g b0 bw bp bh bb dm14_init14_g gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml) in H.
         change (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb)))
           with (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml).
         pose proof (di_wrap_range wb) as Hwr.
         rewrite (reset_S5g b0 bw bp bh bb dm14_init14_g gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml
                    (di_level level) strategy method) in H by lia.
         rewrite (reset_S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml
                    (di_level level) strategy method) by lia.
         cbn [fst snd] in H |- *.
         injection H as H1 H2. subst s14 zr.
         eexists. split; [reflexivity|].
         unfold dm14_di14_agree, dsf_same. repeat split; reflexivity. }
    all: exfalso; apply some_pair_fst in H; cbn [fst] in H; discriminate H.
  Qed.
End Run14.

(** "plus DSFg": the setting fields of a successful 1.4 init, through the zfirst bridge *)
Corollary dm14_dinit14_DSFg : forall zc level method wb ml strat chs s zr,
  dpure (deflateInit2_m14 dhooks zc level method wb ml strat) chs = Some (Some s, zr) ->
  dset_ok (dset_of_init level wb ml strat) /\ DSFg (dset_of_init level wb ml strat) s.
Proof.
  intros zc level method wb ml strat chs s zr H.
  rewrite dm14_dinit14_zfirst in H.
  exact (dini_DSFg zc level method wb ml strat (dm14_zfirst chs) s zr H).
Qed.

Print Assumptions deflateSetDictionary14_mb.

Print Assumptions deflateSetDictionary14_m_rej.

Print Assumptions dm14_dinit14_zfirst.

Print Assumptions dm14_dinit14_agree.

Print Assumptions dm14_dinit14_DSFg.
