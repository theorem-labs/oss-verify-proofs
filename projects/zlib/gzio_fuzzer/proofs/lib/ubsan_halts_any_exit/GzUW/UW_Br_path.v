(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 442 of its 710 lines of code are new or changed and 437 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(** * GzDA.Br_path: the widened path [DA_Stmt.defl_pathg4] from the invariant [P2g4], and the invariant kept

    Section PathProofG2 of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v, for gzio: [P2g4 s := ST s /\ PATG4 s], with the kit's
    model-level [ST] of a call (RefDeflSafeI4) and gzio's pattern [Br_pat.PATG4].  Beyond the source:
    - the gzip trailer at Z_FINISH ([fin_pathg4_ok], [GzW.DeflTop3.fin_path3], [GzW.DeflGzTrl.put_gztrl]);
    - all five block functions ([bf_g4]: huff_safe from [Hf_safe.huff_safe_intro], rle_safe from 
      [Rl_safe.rle_safe_intro]);
    - the block_done arm at flush 1, 2, 3, 5 ([DA_Model.bd_st], the kit's [bdone_facts]);
    - the gzip header ([body_pathg4_ok], the kit's [hdr_gzip]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel FlushBlockModel SendModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BoundFw BoundSlow BoundPat DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_defl_iface Z_defl_path Zg_defl_path Zg_fast_fe Zg_defl_path2 Zg_defl_pathi Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_GzTrl UW_DeflTop3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_GzHdrModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model Br_pat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Stmt UW_DA_Path4 UW_Hf_fe UW_Rl_fe UW_Hf_safe UW_Hf_feI UW_Rl_safe UW_Br_cf UW_Br_hrbs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UW_Br_path () := KReplay.lz_vm "#$HQI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C47Corelib4Init5Logic6eq_indC!tF_4GzUW=UW_GzHdrModel;gzhdr_chainI!tF72eq00!tDs8!tD%stK!tA;1!tAs>!u_-_stC:!t,c:UW_Br_path;Path!sk$G44P2g4!vh83and!vib1Z=RefDeflSafeI42STI!vFbDA6!u<%5PATG4!xZg;UW_DA_Path4;defl!vC$g4!uqb7!|B&<!|='core!vmo12DC!x$29Datatypes4prod00!sF,7Numbers7BinNums1Z!xKd5ZProg3blk!tU<6option!y^q22KV!vgrDI!svpSV00!sxjateRel3dwf!syl!uk'X00!#3^{:P2g4_factsC56Stdlib6ZArith6BinInt1Z2leK!z^?!#6S`!#:T1;cs_avail_in!s~o7ds_strm!u\>t!sB<3pow!uy@2!sD=8positive!sKI3!sKG!w8p<!w8+out!t#aU<Zg_!#7A'8din_tieg!t|pds_hash_size!t#o9ds_w_bits!t}slookahead!|6p!{6%start!u}u!v{s>ds_lit_buf!t%$!#4}z5Hfl5b!#9ko6sv_n!#4:p:cs_next!#59d!ty18sv_inlen!#4w<ad!zDc6ZIface7arr_le!v6p8cs_inp!#44b!tq'3arr!spi;arr_of_lis!tjj7zlength!sti?!wS&!trj!#@b05df_lf!#;E?3!xto=ds_last_flush!uAp7df_pend!#51rpending!#</d!#3-1!t%,!~0=mul!#U078!#U0$_r!#KB<bool!#Un3!sF,3or!#6Ib!#Ms&Ad!uM-Check!uG=ltb!|rjZ_BLOCKK!#N;@1!t<i>Z_STREAM_ERROR!vt<4andb!ut=eqb!yYo9ds_statu!#@dpFINISH_STATE!u`=neg!x9j8Z_!tA%!zNj:err_return!#8piZ_BUF!xi&!sx`U;Z!#Gi+7dc!#4_e!sy4body!syn3ole!#`t8or00!{R<6of_nat!yV<6!#;i%!t$73no!s_=3f!#;Ic;!{U'afe5fp_ok!#9&oset!#;&l9!t%&Lz=!su$!#9&'!s}_!#_Y4body!#_Yh!v{/8rank_errK!#:E@2!#i5;sy!#U'<6ltb_ge!sF34Znat5Nat2Z9is_nonne!#<Q<>pow_po!sN'!{P84True!{R>:pow!sf9!u_,:comparison!sp>7!sL%e!vN=list01I4!sg&9micromega:ZM!s1';!s|%!x&$!#b]-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr02!stD3Op2!tg8!sp21K!vbA!sF=!#gl&2!wk<8B!uI&C!z\@CZ!sT$Checker_sound!~~B1!sxA=!sx0C!zp<4f!#udb!#K:29df!#B`%!#tD73a!z5%!#<+92!#7kb!#q?'8PATG4_st!~'@!y6F3!z$I1!#4p;8eqb_spec!}c<7reflect!#zS99False_ind!x7+4Bool!s'$>andb_f!sH%ff!vx<1!#6?A!|_7!#6?:!}3E5Psatz06!sOK2!tl<3nat!sEC1!u2N1!x~@!#4$E5!#:I<eqb_neq!#`}{8P2g4_slf!#4AC!#OKi4Z_OK!#Qq=e!#S7j4RANK!vV|7!#rT$p!#5?i!#~t$@ST_!#EV0!}175proj!#n~o7ds_wrap!t==!#;bI5!w6|>!#Gb,!#Jic!#N9/8ole_strm!$2Xn5cstrm!$':r=blocks!#Jat7!$1l%!yko8ds_level!s{o!#qj%ategy!t{pcs_adler!s{o9ds_gzhea!#<S6=andb_true_iff!#N=<eqb_eq!#N]=eb_!#V:95False00!#=W7!#N,$1!t#Agt!tg?_d!#?g36Specif7sum!#dI%!}_m7ole_e!#nOb!~Z7e!#7mo2:OUTLE!$%b$!#:jaBoundFw3fwT!tqp@DC_!#X8l!t+35!uw$!syp8dx_core2!#3Trbi_vali!#o7{buf!v#p;!ys%trans!#nt;!sD%!|6mAfwT!yFo!t'0?!$>5-_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Lemma PATG4_ws : forall a b, ds_wrap b = ds_wrap a -> ds_status b = ds_status a -> PATG4 a -> PATG4 b.
Proof. intros a b Ew Es [P1 P2]. constructor; rewrite ?Ew, ?Es; assumption. Qed.

Lemma trailer_st_gz : forall X, ds_wrap X = 2 -> trailer_st X = put_gztrl X.
Proof. intros X W. unfold trailer_st. rewrite W. cbv iota zeta. apply gztrl_chain. Qed.

Lemma bd_st_bdone : forall X flush, bd_st X flush = bdone_st X flush.
Proof. intros X flush. reflexivity. Qed.

(** the block_done arm keeps the config fields (the kit's keeps framework, as the source's [CF_emit1]) *)
Lemma CF_tr_align : forall s, CF (tr_align s) = CF s.
Proof.
  intros s. unfold tr_align, send_code. cbv zeta.
  rewrite (k_bi_flush CF true true keeps_CF eq_refl), !(k_send_bits CF true true keeps_CF eq_refl). reflexivity.
Qed.

Lemma CF_bdone_align : forall s, CF (bdone_st s Z_PARTIAL_FLUSH) = CF s.
Proof. intros s. exact (CF_tr_align s). Qed.

Lemma CF_full_clear : forall T s, CF T = CF s ->
  CF (if ds_lookahead (clear_hash T) =? 0 then set_insert (set_block_start (set_strstart (clear_hash T) 0) 0) 0 else clear_hash T) = CF s.
Proof. intros T s E. rewrite clear_hash_eq. destruct (_ =? 0); exact E. Qed.

Lemma CF_bdone_noalign : forall s flush, flush <> Z_PARTIAL_FLUSH -> CF (bdone_st s flush) = CF s.
Proof.
  intros s flush NP. unfold bdone_st. replace (flush =? Z_PARTIAL_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NP).
  destruct (negb (flush =? Z_BLOCK)); [|reflexivity].
  cbv zeta. pose proof (k_tr_stored_block CF true true keeps_CF eq_refl s None 0 0) as E.
  set (T := tr_stored_block s None 0 0) in *. clearbody T.
  destruct (flush =? Z_FULL_FLUSH); [|exact E].
  exact (CF_full_clear T s E).
Qed.

Lemma CF_bdone : forall s flush, CF (bdone_st s flush) = CF s.
Proof.
  intros s flush. destruct (Z.eq_dec flush Z_PARTIAL_FLUSH) as [E1|NP].
  - rewrite E1. exact (CF_bdone_align s).
  - exact (CF_bdone_noalign s flush NP).
Qed.

Lemma PATG4_init : forall s, PATG4 s -> ds_status s <> INIT_STATE.
Proof. intros s P C. destruct (PATG4_st s P) as [E|[E|E]]; rewrite E in C; discriminate C. Qed.

(** the kit's gzip header state ([DeflateSafe.gzhdr_st], a chain of put_byte) is GzW's flat one *)
Lemma gzhdr_st_eq : forall s, gzhdr_st s = UW_GzHdrModel.gzhdr_st s.
Proof. ltac2:(KReplay.run1z (kr_t_UW_Br_path ()) [] "##$Cp%1p'2g0000S10g001LQ!s-%hf0O1!s2%3DQ10f!s0$^S11f1O1O3i201dpB0120g0057Q10Q11f0O1O2!s/&g005Q!s8$6i211s!sT$1o").
Qed.

Lemma fwT_gzhdr : forall s, fwT (gzhdr_st s) = fwT s.
Proof. intros s. rewrite gzhdr_st_eq. reflexivity. Qed.

Lemma dc_hdr_gz4 : forall X flush, ds_status X <> INIT_STATE -> dc_hdr X flush = dc_gz X flush.
Proof.
  intros X flush E1. unfold dc_hdr.
  replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1). reflexivity.
Qed.

Lemma dc_hdr_skip4 : forall X flush, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
Proof.
  intros X flush E1 E2. rewrite (dc_hdr_gz4 X flush E1). unfold dc_gz.
  replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
Qed.

Lemma dc_gz_gzip : forall X flush, ds_status X = GZIP_STATE ->
  dc_gz X flush =
    (let X5 := flush_pending (gzhdr_st X) in
     if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush).
Proof.
  intros X flush E. unfold dc_gz. rewrite E. change (GZIP_STATE =? GZIP_STATE) with true. cbv iota.
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); reflexivity.
Qed.

Section PathProofG4.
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
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g4 (s : deflate_state) : Prop := ST s /\ PATG4 s.

  Lemma P2g4_slf : forall s v, P2g4 s -> - 2 <= v <= 5 -> P2g4 (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG4_slf s v P)]. Qed.
  Lemma P2g4_err : forall s e, P2g4 s -> P2g4 (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG4_err s e P)]. Qed.
  Lemma P2g4_fp : forall s, P2g4 s -> P2g4 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG4_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g4_facts : forall X, P2g4 X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = 32768 /\ ds_w_bits X = 15 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = 32768 /\ ds_lit_bufsize X = 16384.
  Proof.
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : ds_w_bits X = 15) by (symmetry; apply pow2_inj_small; [lia | lia | exact E1]).
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.

  (** the end of deflate(): Z_OK, Z_STREAM_END on a finished gzip stream, or the gzip trailer *)
  Lemma fin_pathg4_ok : forall X, P2g4 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_path3 flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    destruct (P2g4_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    unfold fin_path3, dc_fin.
    destruct (Z.eq_dec flush Z_FINISH) as [F4|NF4].
    2:{ replace (negb (flush =? Z_FINISH)) with true by (symmetry; destruct (Z.eqb_spec flush Z_FINISH); [contradiction| reflexivity]). cbv iota.
        split; [apply ole_strm; reflexivity|]. split; [exact RW|].
        split; [intros _; reflexivity|]. split; [intros F4; contradiction|]. split; [intros F4; contradiction|]. intros F4; contradiction. }
    rewrite F4. change (negb (Z_FINISH =? Z_FINISH)) with false. cbv iota.
    destruct (PATG4_wrap2 X P) as [W|W].
    -
      replace (ds_wrap X <=? 0) with false by (rewrite W; reflexivity).
      destruct (trailer_facts c0 X H Hp) as ((H1 & Po1 & P1) & K1 & O1 & St1 & Wr1 & Lk1).
      rewrite (trailer_st_gz X W) in *.
      assert (HS1 : ST (put_gztrl X)) by (split; [exact H1| rewrite K1; exact K]).
      destruct (ST_flush_pending c0 s0 HC0 (put_gztrl X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
      destruct (DC_flush_pending c0 (put_gztrl X) HC0w H1) as (_ & _ & O2 & _).
      pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2. pose proof (dwf_sizes _ D2) as Sz2.
      pose proof (sv_adler _ _ V) as RAD. pose proof (sv_tin _ _ V) as RTI.
      rewrite (gzip_trailer_eq X W). cbv zeta.
      split.
      { apply (ole_step _ X (flush_pending (put_gztrl X))); [exact (OUTLE_trans _ _ _ O1 O2) | rewrite fwT_flush_pending; reflexivity|].
        generalize (flush_pending (put_gztrl X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
      split; [exact RW|].
      split; [intros C; contradiction|].
      split; [intros _ WN; rewrite W in WN; lia|].
      split; [intros _ _ WN2; exfalso; exact (WN2 W)|].
      intros _ _. cbv zeta.
      split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact RTI|]. split; [exact LBS|]. split; [exact RAO|].
      split; [exact Hfp|].
      split; [rewrite Wr2, Wr1; exact W|]. split; [lia|].
      assert (W2' : 0 < ds_wrap (flush_pending (put_gztrl X))) by (rewrite Wr2, Wr1, W; lia).
      revert W2'. generalize (flush_pending (put_gztrl X)). intros s2 W2'.
      replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
      rewrite pending_set_wrap.
      split; [apply ole_strm; apply strm_set_wrap|]. split.
      + intros E. rewrite E. reflexivity.
      + intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
    -
      replace (ds_wrap X <=? 0) with true by (rewrite W; reflexivity). cbv iota.
      split; [apply ole_strm; reflexivity|]. split; [exact RW|]. split; [intros C; contradiction|].
      split; [intros _ _; reflexivity|]. split; [intros _ WP; rewrite W in WP; lia|]. intros _ W2; rewrite W in W2; discriminate W2.
  Qed.

  (** the block function: its post, its config fields, its block_done flushes, and the safety premises *)
  Lemma bf_g4 : forall X, P2g4 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := run_compress_func X flush in
    BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
    /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
    /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
        fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
    /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
        slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (_ & _ & _ & HSZ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | unfold Z_BLOCK in HFL; lia]).
    (* the trip invariants (FTI / HTI / RTI / STI) at X itself: the block function's start state *)
    assert (TI0 : forall m, dmode X = m ->
              DC c0 X /\ KV X = KV X /\ ds_pending X = 0 /\ dmode X = m /\ ds_status X <> FINISH_STATE /\ OUTLE X X)
      by (intros m Mm; split; [exact H|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact Mm|];
          split; [exact Hst0| apply OUTLE_refl]).
    cbv zeta. rewrite run_compress_func_dmode.
    pose proof (dmode_range X) as Hm. pose proof (df_level _ D) as Lv.
    assert (DM : (dmode X = 0 <-> ds_level X = 0)
                 /\ (dmode X = 1 <-> ds_level X <> 0 /\ ds_strategy X = Z_HUFFMAN_ONLY)
                 /\ (dmode X = 2 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X = Z_RLE)
                 /\ (dmode X = 3 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X <> Z_RLE /\ ds_level X <= 3)
                 /\ (dmode X = 4 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X <> Z_RLE /\ 3 < ds_level X)).
    { unfold dmode, Z_HUFFMAN_ONLY, Z_RLE.
      destruct (Z.eqb_spec (ds_level X) 0); [lia|].
      destruct (Z.eqb_spec (ds_strategy X) 2); [lia|].
      destruct (Z.eqb_spec (ds_strategy X) 3); [lia|].
      destruct (Z.leb_spec (ds_level X) 3); lia. }
    destruct DM as (DM0 & DM1 & DM2 & DM3 & DM4).
    destruct (Z.eq_dec (dmode X) 0) as [M|M].
    { rewrite M. destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [exact POST|]. split; [apply CF_stored|]. split; [intros BD; exact (sto_bstate X flush BD)|].
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. reflexivity. }
      apply DM0 in M. split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia|].
      split; [intros C; exfalso; lia| intros C; exfalso; lia]. }
    destruct (Z.eq_dec (dmode X) 1) as [M1|M1].
    { rewrite M1. destruct (huff_bf_spec FB_CALL_ok c0 X flush PRE M1) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_huff|]. split; [intros BD; exact (huff_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM1 M1) as [L0 SH].
      split; [intros C; contradiction|].
      split; [intros _ _; split; [exact (huff_safe_intro c0 X flush PRE M1 WS HSZ)
                                | split; [exact (hbs_ok_intro c0 X flush PRE M1)
                                         | exact (huff_fe_intro c0 X flush PRE M1)]]|].
      split; [intros _ SR; exfalso; unfold Z_HUFFMAN_ONLY, Z_RLE in *; lia|].
      split; [intros _ N; contradiction| intros _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. split; [intros BD; exact (rle_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM2 M2) as (L0 & NH & SR).
      split; [intros C; contradiction|].
      split; [intros _ SH; contradiction|].
      split; [intros _ _; split; [exact (rle_safe_intro c0 X flush PRE M2 WS HSZ)
                                | split; [exact (rbs_ok_intro c0 X flush PRE M2)
                                         | exact (rle_fe_intro c0 X flush PRE M2)]]|].
      split; [intros _ _ N; contradiction| intros _ _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 3) as [M3|M3].
    { replace (dmode X) with 3 by exact (eq_sym M3).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M3) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_fast|]. split; [intros BD; exact (fast_bstate X flush SAFE BD)|].
      destruct (proj1 DM3 M3) as (L0 & NH & NR & L3).
      split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
      split; [intros _ _ _; split; [exact SAFE| split; [exact (fbs_of_FTI c0 X flush HC0 (lz_fuel X) X (TI0 3 M3))
                                                    | exact (fast_fe_of_FTI c0 X flush HC0 X (TI0 3 M3))]]
             | intros C; exfalso; lia]. }
    assert (M4 : dmode X = 4) by lia.
    replace (match dmode X with 0 => deflate_stored X flush | 1 => deflate_huff X flush | 2 => deflate_rle X flush
             | 3 => deflate_fast X flush | _ => deflate_slow X flush end) with (deflate_slow X flush) by (rewrite M4; reflexivity).
    destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M4) as [SAFE POST].
    pose proof (slow_frames_any c0 X flush FB_CALL_ok PRE M4) as [ECF BD].
    split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
    destruct (proj1 DM4 M4) as (L0 & NH & NR & L4).
    split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
    split; [intros C; exfalso; lia| intros _ _ _; split; [exact SAFE| split; [exact (sbs_of_STI c0 X flush HC0 (lz_fuel X) X (TI0 4 M4))
                                                                         | exact (slow_fe_of_STI c0 X flush HC0 X (TI0 4 M4))]]].
  Qed.

  Lemma deflate_blocks_unfold4 : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := bdone_st s flush in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
  Proof. intros X. reflexivity. Qed.

  Lemma Hfl5b : 0 <= flush <= 5.
  Proof. unfold Z_BLOCK in HFL. lia. Qed.

  (** the invariant through deflate_blocks *)
  Lemma P2g4_blocks : forall X, P2g4 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g4 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold4.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g4 X PP Hp Hst0) as (POST & ECF & BD & _).
    revert POST ECF BD. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG4_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG4 (set_status s1 FINISH_STATE)) by (apply PATG4_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g4_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG4_CF _ _ (CF_bdone s1 flush) P1) as Pb.
      destruct (P2g4_fp _ (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g4_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]|].
        intros F4. exfalso. exact (NF4 F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g4_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
      + split; [exact (conj HS2 PP2) | intros E; discriminate E].
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      assert (Pd2 : ds_pending (set_status s1 FINISH_STATE) = ds_pending s1) by reflexivity.
      assert (St2 : ds_status (set_status s1 FINISH_STATE) = FINISH_STATE) by reflexivity.
      revert HS2 P1f Pd2 St2. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2 Pd2 St2.
      cbn [fst snd]. split; [exact (conj HS2 PP2)|]. intros _. split; [rewrite Pd2; exact (Pfd eq_refl) | intros _; exact St2].
  Qed.

  (** deflate_blocks' block_done arm, for [blocks_pathg4]: bd_ok, and the result after flush_pending *)
  Lemma bd_arm4 : forall s1 (R : deflate_state * Z), P2g4 s1 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    flush <> Z_FINISH ->
    R = (let '(s, r) := if Z.eqb (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0
                        then (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), Some Z_OK)
                        else (flush_pending (bdone_st s1 flush), None) in
         match r with Some rc => (s, rc) | None => dc_fin s flush end) ->
    ole R s1
    /\ (bd_ok s1 flush /\ fp_ok (bd_st s1 flush) /\ ds_lit_bufsize (bd_st s1 flush) = 16384
        /\ ole R (flush_pending (bd_st s1 flush))
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) < 2^31
        /\ (cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bd_st s1 flush)) (-1), 0))
        /\ (cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) <> 0 -> fin_path3 flush R (flush_pending (bd_st s1 flush)))).
  Proof.
    intros s1 R PP1 Hp1 Hma1 NF4 ER. rewrite (bd_st_bdone s1 flush).
    assert (E0 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), 0)).
    { intros A. rewrite ER, A. reflexivity. }
    assert (E1 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 -> R = dc_fin (flush_pending (bdone_st s1 flush)) flush).
    { intros A. rewrite ER. replace (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. }
    clear ER.
    pose proof PP1 as [HS1 P1]. pose proof HS1 as [H1 K1]. pose proof H1 as [[D1 _] _].
    destruct (P2g4_facts s1 PP1) as (_ & _ & _ & HSZ1 & _ & RLA1 & _ & _ & LBS1).
    destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _ & _ & R1 & R2).
    assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2; exact K1]).
    pose proof (PATG4_CF _ _ (CF_bdone s1 flush) P1) as Pb.
    destruct (ST_flush_pending c0 s0 HC0 _ HSb) as (_ & Hfp & Hor & _).
    destruct (P2g4_fp _ (conj HSb Pb)) as [PPf _].
    destruct (P2g4_facts _ (conj HSb Pb)) as (_ & _ & _ & _ & _ & _ & _ & _ & LBSb).
    destruct (P2g4_facts _ PPf) as (_ & RAOf & _).
    destruct (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as (_ & _ & O2 & _).
    assert (O12 : OUTLE s1 (flush_pending (bdone_st s1 flush))) by exact (OUTLE_trans _ _ _ (OUTLE_strm _ _ B3) O2).
    assert (F12 : fwT (flush_pending (bdone_st s1 flush)) = fwT s1)
      by (rewrite fwT_flush_pending; exact (fwT_of_CF _ _ (CF_bdone s1 flush))).
    assert (BDOK : bd_ok s1 flush).
    { pose proof (df_bi _ D1) as Bi. rewrite LBS1 in R1, R2. unfold bd_ok, BINV.
      split; [intros F; split; [lia | specialize (R1 F); lia]|].
      split; [intros F1 F2; split; [lia | specialize (R2 F1 F2); lia]|].
      intros _. split; [exact HSZ1 | exact RLA1]. }
    assert (FP : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 ->
                 fin_path3 flush R (flush_pending (bdone_st s1 flush))).
    { intros A. rewrite (E1 A). apply (fin_pathg4_ok _ PPf); [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction] | intros F; contradiction]. }
    assert (OL3 : ole R (flush_pending (bdone_st s1 flush))).
    { destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [A|A].
      - rewrite (E0 A). apply ole_strm. reflexivity.
      - exact (proj1 (FP A)). }
    split; [exact (ole_step _ s1 _ O12 F12 OL3)|].
    split; [exact BDOK|]. split; [exact Hfp|]. split; [exact LBSb|]. split; [exact OL3|]. split; [exact RAOf|].
    split; [exact E0 | exact FP].
  Qed.

  Lemma blocks_pathg4_ok : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathg4 inp flush (dc_blocks X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (PATG4_st _ P) as [E|[E|E]]; rewrite E; lia).
    pose proof (P2g4_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathg4, dc_blocks.
    rewrite deflate_blocks_unfold4 in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathg4_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|]. split; [destruct (pg4_wrap _ P) as [W|[W _]]; lia|]. split; [destruct (pg4_wrap _ P) as [W|[W _]]; lia|].
        split; [intros HH; discriminate HH| intros _; exact FP]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g4 X PP Hp Hst0) as (POST & ECF & BD & SAFE0 & SAFEH & SAFER & SAFEF & SAFE4).
    pose proof (df_level _ D) as LV. pose proof (df_strategy _ D) as SG. unfold Z_FIXED in SG.
    revert POST ECF BD PB. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG4_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2g4_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & _ & _ & _ & _ & _ & LBS1).
    split.
    { apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
        exact (proj1 (bd_arm4 s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl)).
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathg4_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [destruct (pg4_wrap _ P) as [W|[W _]]; lia|]. split; [destruct (pg4_wrap _ P) as [W|[W _]]; lia|]. (* 1.4: wrap facts *)
    split; [|intros HH; discriminate HH]. intros _.
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFEH|]. split; [exact SAFER|]. split; [exact SAFEF|]. split; [exact SAFE4|].
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      pose proof (bd_arm4 s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl) as [OL1 BA].
      split; [exact OL1|]. split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      intros _. exact BA.
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathg4_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  (** the body of deflate() after the pending flush: status 666, 113, or the gzip header (57); 42 is out *)
  Lemma body_pathg4_ok : forall X, P2g4 X -> ds_pending X = 0 -> body_pathg4 inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    pose proof (PATG4_st X P) as HST3.
    assert (HST : ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) by (right; exact HST3).
    pose proof (PATG4_init X P) as NI.
    assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false)
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    unfold body_pathg4, dc_body. rewrite E4. rewrite <- (gzhdr_st_eq X).
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip4 X flush ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathg4_ok X PP Hp (fun _ => A0)) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ C; contradiction|]. split; [intros _ _; exact BP|].
        split; [intros C; rewrite E6 in C; discriminate C|]. split; [intros C; rewrite E6 in C; discriminate C|].
        intros C; rewrite E6 in C; discriminate C.
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with true
          by (rewrite E6; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN); reflexivity).
        split; [apply (ole_err X Z_BUF_ERROR Z_BUF_ERROR)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ _; reflexivity|]. split; [intros _ C; contradiction|].
        split; [intros C; rewrite E6 in C; discriminate C|]. split; [intros C; rewrite E6 in C; discriminate C|].
        intros C; rewrite E6 in C; discriminate C.
    - replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
        by (replace (ds_status X =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N6); reflexivity).
      destruct (Z.eq_dec (ds_status X) 113) as [E1|N1].
      + rewrite (dc_hdr_skip4 X flush ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathg4_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros _; exact BP|]. split; [intros C; rewrite E1 in C; discriminate C|].
        intros C; rewrite E1 in C; discriminate C.
      +
        assert (E : ds_status X = GZIP_STATE) by (destruct HST3 as [E|[E|E]]; [exact E | contradiction | contradiction]).
        destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
        destruct (gzhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
        destruct (DC_flush_pending c0 (gzhdr_st X) HC0w H1) as (_ & _ & O2 & _).
        assert (Pz : PATG4 (flush_pending (gzhdr_st X))).
        { constructor; [left; rewrite Wrz; exact (PATG4_wrap_live X P ltac:(rewrite E; discriminate)) | right; left; exact Stz]. }
        destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
        pose proof (df_level _ D) as RLV. pose proof (df_strategy _ D) as RSG. unfold Z_FIXED in RSG. pose proof (df_gzhead _ D) as RGZ.
        rewrite (dc_hdr_gz4 X flush NI), (dc_gz_gzip X flush E). cbv zeta.
        assert (BPK : ds_pending (flush_pending (gzhdr_st X)) = 0 ->
                      blocks_pathg4 inp flush (dc_blocks (flush_pending (gzhdr_st X)) flush) (flush_pending (gzhdr_st X))).
        { intros P0. apply (blocks_pathg4_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
        assert (FW5 : fwT (flush_pending (gzhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_gzhdr).
        revert O2 Stz RP5 BPK FW5. generalize (flush_pending (gzhdr_st X)). intros X5 O2 Stz RP5 BPK FW5.
        assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
        { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
          - exact (proj1 (BPK P0)).
          - apply ole_strm. reflexivity. }
        split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
        split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros C; exfalso; exact (NI C)|].
        intros _.
        split; [exact RGZ|]. split; [exact RLV|]. split; [exact RSG|].
        split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact FPOK|].
        split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
        split.
        * intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
        * intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathg4_ok : P2g4 s0 -> defl_pathg4 inp flush (deflate_core s0 flush) s0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_UW_Br_path ()) [] "#&mTp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0070S10p,2s0O1f0Q!s2+g008NS1!s-$iS12p,2c!sB%!sG%3S13g00:9S14!sY,;Jp,3inpp,5flushg00<d!s\&!s8%O2S15!sW%4S16f0Q13Q!si+f1!s5$1g00>8S17!tD,O2S18g003DS19g00?HS1:Q!s%$g00?hS1;Q1;O2!s'$S1<Q!sD'!sG%@FS1=g00AOS1>Q1=O1O2Q!s0@O2S1?g00B1S1@!tm&Q!s0+O3S1AQ!u6%8Q1Af1!s-$1g00CAS1B!v1,DQ!u;1C!s\&!sI'!s[%EcS1D!s[,G6S1E!sG+CQ16pB1000f0Q!sM+Q!sH/g00HH!s5$fCO2Q1!s}&IlS1Fg00JHS1Gg00JfS1Hg00L>S1I!uA'1S1JO2g00MRS1KQ1Jg00MnS1Lg00NKS1Mg00NiS1Ng00ONS1O!sZ%PQ!s@$P3S1QQ!s%,!sD&RO1S1SO1S1TO1S1UO2S1V!vt%W!tm%Q1FQ!tc$PXS1XQ!t^0YO2Q1KQ1YQ!s['Z!uG%R1!yw'!vm&[!sp$9Q1;g00SF!v0+MQ1N!s%O!u,&\O1S1]O1!s4%^!s/%!s$,S1_O1S1`O1S1aO3S1b!tM/T_S1c!tP/!uv$dO3S1e!uj2V5S1f!ug'!ub%!s5'!ui+g!sZ2WNS1h!sZ1h!sZ3i!t^/X!sy,!t{$j!s@+Z<S1k!tx/!uM$lO3S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1t!yx&WQ1t!{4&!s1%1Q1ZQ1s!s:&!s1%1Q1[Q1r!s:&!s1%1Q1bQ1q!s:&!s1%1Q1eQ1p!s:&!s1%1Q1gQ1o!s:&!s1%1Q1iQ1n!s:&!s1%1Q1jQ1m!s:&jQ1mg00[W!v[+!#4'-uQ1F!s6'!uq$Q!xn/vO1S1wO2!{v$]6!}q,fRO3!wP+^JS1x!zp1yO2S1zg00_a!s[-SO3!w:+a7S1{Q1yQ1JO2S1|g00aTS1}!sD%bbS1~!s`$O1O2O3g001LS20g00d7S21Q!sD+Q2!xP&Q1|Q!se$f0O2O3i201apB0120f0g00eAS22!|<%O1p,3HINO6!s`2Q!sH,O2S23O3Q20!s>$3!sM$!sS&f0O3i211z!t,$1!t,$fSQ1;!sc&2S24g00ga!ss+!t7-24!uD$i7!v1%X!yS&Fg00jJS25!wE-26g00jhS27!{M-FQ!s5+Q!wa%S28g00l!#6@$fY!sw'!wb%mWS29!se+S2:!sC/o2S2;!sC-<!s@${Q!sX+Q!sE0=g010IS2>Q!|<1\O1S2?!tY%@O2S2A!tR%2:Q2!#8d%!s1&1Q2<Q2@!s:&!s1$!w#%!sw-;!uZ$=Q2>f0Q!s}%!w-'Q1lf?O6!sG+Q1l!sH$S2BO2g010fS2C!#;$$00S2D!#;D$2Eg011DS2FQ!s1%dS2GQ2Gg012AS2!#8v$O1g013ZS2Ig0147S2J!|4-2KO2Q2I!|6,GO2S2LO2S2Mg015ES2NQ!t=$!sr$g015eS2OO4S2PQ!tE'7:S2Qg017XS2Rg0185S2S!tJ,9KS2TO2S2Ug01:dS2VQ2R!#>w+1;BS2WO2S2XO1S2YO2S2Zg01<QS2[!sl$Q2OO2S2\!t?%Q2RQ1Y!tx&]Q!sJ&g01=cS2^O2S2_Q1:!u'$>Q1;O1!ts%?!#?s$!ur,!sE%Q2Ef0Q!u['f2f0O4g01@HS2`f1!sT,i221ri232rcn10112200021012300S2ai241xi252s2n2001124000120125122S2bn010!s#$2!x2%c!s73d!s701Q2EQ11g01A[S2ef!#??'2f!s=%BjS2g!}4&!w5+!#;V&!#5B$vO1S2h!#:p%2iO3S2jQ!s[:Q!#;g&R!sT%k!s,%lO3!sX@!sN%O1S2m!#5Y&!t\;Q!sY'hO1S2n!#<]/2oO3S2p!|x%qO2S2r!#9p&!#;a$z!}w$|g01CDg01Cd!#4C/sO1S2t!sd%u!sY&2pg01DDS2v!te%!{J+2?O3S2wO1S2xO2S2yQ19Q2Ef1!xu+g01D]S2z!s4%Q2\O3Q26O4S2{O3!#C#$Q2vQ2yO1S2|Q!#;U%1Q28!tJ'<!~$$;!u~2`!ub%}!tw%~!sS$m!s+$!#6B$!{<$3S30!t`&2!t`+Q!t[,_O3Q25!xK%31O4S32!tc/30O1S33!tT$!up&!tW/!t-$4O1S35!y]%E:S36g01FKS37!|12S38O1S39!wK'FQ1GQ2Sg01GfS3:Q!sE%;O1S3<!#@7$3<!#Bp0!xh%T!xZ03=!uv$3>!tr$ef3Q3;!#8%%!u}%XQ1IQ!s}%?O1S3@!u,&A!v5&4!v5,37Q3;!v,$OO1O2S3BQ1GO4S3C!v20AO1S3Dg01I=S3E!#L%0f4Q3;O4!sT%O2!s$%!sb&34!vC%JW!v84F!t[5!wj,[Q38Q2^O2S3GO3Q!wm%H!ta0FO1S3IQ!t\78!t\,!s-3!tn1!s6,i261ppB0126Q2CQ2Fg01KkS3JQ2!tw%FQ3JQ2GQ2Gf0Q!#8D$L!#?3$71b!s_$7g01LKS3KQ2FQ2IQ1w!ue/LQ3J!wc$;!wo&!sK$f1f0O2Q3JO3Q1Ff1f!xG$M!u]&1Ff0f1O2!sU,2!s5$3J!v$'S3NQ3M!sF,3f2!sF0g01Lg!t3%f0n20!#5w&12!s-%0i281y!u5$8!s+$4S3O!tu&3NpB1!s>$1!s>$Pf0!uJ-g01MGQ2sO1S3Q!{@'tO2S3Rg01MlQ1PQ1UO2S3SQ1KQ1GQ1PO2S3T!sR&1U!#Hh%GQ1V!wV'S3U!s/'V!sN'!s\$Wg01NTS3Xg01O0!t&%f1O3pB!u;%92H!#CX$9S3YQ3WQ3X!sf'!t'+!u>$9S3Zf1g0057S3[g01OTg01P:!t9'O2Q3TeO1S3\Q3Up-0!#4|$P[S3]g01Q;S3^O1g01QgS3_Q!s3&RGS3`Q1;f!|Q$ag01ReS3bQ1;!sE$SCS3cg01SgS3d!s;'TRS3eg01U1S3fQ3fg01UQS3gg01V1S3hQ!sQ&Q3eQ!sG$Q!sB%US3i!sB7f3O6S3jg01W9S3k!se:W]S3l!uJ%XHS3m!xZ$OO2S3ng01XkS3og01YRS3p!sA$wO2O4g01Z5S3qO7S3rO7S3sg01ZUS3tQ3fO1Q3rO8g01[7!tC,gO2S3ug01[Yf0f2Q3[!|b%\KS3v!{8'g01\kf0!zr%vO3dg01]W!tF$Gf1O3O4S3wi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!x|$=i2>4__p!s4%>!x=%Q11f1!|j$!#GL&3x!}3$!s5$!yB-=!s+$>f0Q1u!#3e'EO3i2?7__arith!tB$?i2@6__sat5!s6$@i2A!s6%4!s6$A!s<'B4cstr!s4$BO3i2C2H0!s4$CO4!#3k+3L!#J{$!#3y%!#4,2Q3Jf0!#4,'!#4$$Q!#3{%L!sf$OQ3Pf0!#Ei,Q3QQ3RQ3SQ3VQ3YQ3ZQ!{E-Q3]!{-$Q!{6&Q3aQ!zz&Q3c!y^7Q!z\9Q!z49Q!z/$Q!yg&GO2S3yQ3oQ3nO4Q!yk%zQ3jO7Q!yf+zO8Q3uQ3w!xc%!xW%!xN%!xF%!x>2!~J%f0O2S3{!#60$!s7$!}E$|!xA9!#R:+2JO2S3}!s6'p,3HFLO3!xJ%!x&%!x6/!x-'!x$52!x$DQ3!t:$~!#Q?$!x''[!x'$GQ3~!sF$!xK$f0O6!t0%Q3!s3/!sy5!#:',eQ!#Kz-^6!s2$fcO2!#Pu$!s_&M!tt31Q2e!tQ$Ef0Q2PQ!#Gp2!#G`%!sO$!#E,,!#DX$!#D,&!sg&1!sg7Q!#C~-!#Cv3!#CO-!#CA&!st&2!st8!#C7,!#C/$35!s+$9!s+$>!uG03!sh9!#Ag%!#AI&!sS&4!sS7S40Q!#AE,3D!#?Z3Q40!#A9AQ!#@}&!sQ$!#@W+!#@O5!sH$!#@PU!#?j'_MS4!woAd!wV$S4!#<d&43!w\Ld!wC-S44!wF@d!w,$S45!w01d!vlC!s_%!uw+S46O2S47O2S48O2S49!tM':!v{32d!v{$S4;!sI'<!w%82d!w%-S4=O2S4>!s4'?O2S4@!s4'AO2S4BO2S4CO2S4DO2S4EO2S4F!sH'GO2S4HO2S4IO2S4Jg01_hS4KQ2jQ2qg01`BS4L!}A%pO2O3Q4!w_$4If^Q4!wd$4H!#7I:!#Da&!#7L3g01aTS4M!sA$`Q1;f2O2S4Nf1!s5&3O2O4!#7oC!#7X=g01b2S4O!t0$nQ!#>j%!#\q%2O3S4Pg01bU!s@'!#iI%2S4Q!#8#%!#7w+!tL:z!sH,h!sH<!#9K>4PQ3oQ!t?+O7O8!#91Bi2D4__x!|>%Di2E4__x!#71$E!w4,!#M`%{!#HO$f2O3Q3!|1%FQ1Gf2!#9Y%{f2f3O2f4!}H,!s++!#9d&D!s+$Ef0Q2tQ1JQ1yfAfDO5!#9V@Q41Q43Q4G!}n$1Q2pQ2xQ42f0!s1&2CQ1;Q2o!t|&2FQ3vQ2QQ2Rf0Q2TO2Q2Y!#9['1g01c<S4!#[}'Q2WO2S4Sg01c^S4TQ!#U91WO3S4UQ2XO2S4VQ2XQ2FQ4TQ4U!t;2Q2o!t<$S4WQ2Vf1!y2%f1Q4Ug01dAS4X!sX0!sM$Q3v!sN&4f0O1O2i2F1F!tx$Ff0O1Q2vQ4UO1S4Y!#;d&!s`+J!#sz$!sS,i2G1ei2H1nn102127!#\J,G1012H!vp$7!s+$2!#YS+f1!#;\+vQ2Z!#;\+vQ2F!#8f/0Q2\Q!#\_2!#:s%!#=Y'EQ2{O2Q2Z!#=D+i2I2F4!sJ$Ii2J2E6!s2$J!#NP$!#NN'1012!t$&!sF$CQ2|!#CY&Z!#=;%!#=>$!t}%2Q!sg%S4Z!#PI$!#\O$2Ff!#Ob$S4[!s6&1!s6&\O2S4]!#4`&^Q2gQ4\!sJ&0!sJ$!#Pt+Q!#Pt$S4_!sc&`!s^'aQ4]!sL,!#Pz5d`!tg'b!#P}:K2b!x&%Ki2L2b!#Hh$L!uX&4a!|:$K!s+$Lf0Q2UQ2YQ4R!#^Q,!{A$!zo'!s>13S4cQ2UO2!s^$!zn%c!ub/Q2Y!uJ&dO2f1Q4cQ4K!xr,!vj$4dQ4SQ!{Z8!{F%!sh&e!{J$!z]&3JO2S4f!{$-4YQ!{`+!zu&!s_&gf9Q4!~/&!{f$4O1!{6/!{+71!{+2O3i2M1E!s[$M!|@+cO1g01eB!uH'J!uH,f!zi&M!t061!|67!#F^7Z!#Dh4!#COI1!|P8!#CON2!sh9!#CO83!sS7S4h!#COCh!#COLh!#COCh!#COI0127Q4!vjGc!#B]/i!vT@c!v;6c!#BZCc!uwL2c!uwC2c!uw>S4jO2S4kO2S4lO2S4mO2f\!|$$8Q4mf=!s1$~Q4l!#AR@g01e\Q3^g01f<g01fhS4n!s>%gQS4o!s1%h:S4pQ!s%$g01hYS4q!#d~%2Q!sU$Q!sP$!sH$q!s<%!s6%qO2O3O3g01i8O2!#Bd&O3!#S4'4M!t0%idS4rQ1;O1f!s;&!s+1Nf2Q!sG&O4S4s!s51t!s5/!#C>`Q!#C9%!#Bt']!#Bt$uQ3nO3Q3og01jBQ!#TA+lO2!s1&2?!ud$!#CDT!ttV!#U[$4u!t<4!#D8X3nQ3o!u='}!#Fz$!#D@'!#VMGD!yf%!#C^%!#eo$2BO2Q3|!#C|%3O2S4vQ11Q4vQ1Ff3!t8%!#D#2!#D,1f0!#{|6f8f:f>!#D4F1mQ4kfCQ41Q4iQ4jQ30!#D'%1GQ!#D'%!#5N%!#D'$1GO2Q2_Q!#v12!#3B%0121!#@?%32O2Q1Yf0O6i2N2A!#?e$NQ33!#?e&]Q!#i,5R!#=|&w!#?e%!#p6%f2f1O3S4xO1S4y!~E'z!sF,1f0O3S4{O!sq-!#?S%|!#;d%}!s]'~Q4y!sL,!#?S5je!tU&50!#?S8!uC$!#iM&5!#~~$;Q4~!#iM/52f0!#s?$!#gv$!#;:3]!#;:4!#:D=1!w?9!#:D8!wl8S53!#7KB53!#7KK53!#7KB53!#7K9!#VM%kFS54!#qt/fy!#b/=!#b2\s!#3UC!~x=!#j084O6S55!#3bE!#c>D26O2!#c;/Q3r!#P|F!s+$>i2O4__p!vs%OS56!vG-x!wv$|f3!#wi%FQ26!#Pn%f2!#hp%!#3a9>!s+$OS57f0Q3}!#hu-I!#cL%!#3fAO4Q10Q38O1Q4!{>:!$+92!{j$!s:/O2S58Q2VQ2R!#{o02S59O1Q2FQ58Q2RQ!#y~$!#}&'!sx&3Bg01lhS5:!#<6$mJS5;O2S5<O4!sQ3;Q3t!tB%4!|C3=!t6'Q!#QN%1J!tR&>g01nUS5?g01o2S5@!vC'O1Q5@!$5J+O1S5AO2S5BO2S5CQ2YO2S5D!uc';Q58Q3G!ta1f1Q!u-$f0O2O4i2P1s!$-<2P123S5E!uA38!uA,S5F!uD3G!#dn2a!$/;75H!#3a45H!#3ECH!#3ELH!#3ECH!#3E5Q35!#97%59Q3JQ51Q52f0!y50!#6m859!#6m5!zOE!z?$f0O1Q5=Q!v\J!vY5!t$=1!t$PS5I!wJDI!wJ8!#6r$20>Q38!~c%1!}W$;O1S5J!$2g,;!s:&K!$'a$5LQ3!zz$M!sZ%5JQ5M!vZG5=!u:<N!yr6N!uNDN!uN6S5Of0!tb%g021_!$RA-3HC0Q38g023=S5PQ!$R_-Q38O3S5QQ14!$/Q$5Rf7O3O5!v5$!sO0;O3S5S!uh,!ut%!#`>&Q5K!#`?$5K!vY$!sr$T!ti%U!sL$!vt$3<Q2S!sD&VO3!s?+g023XS5W!w:$Q5W!sI&X!sI-Q1f!sD%1f!sD$!$72'1HQ3?O1Q1HQ1I!s_&YO1S5ZO3S5[!vA'O2S5\O2S5]!x/&SQ5]Q!vV%!s1$!uP%5\!s:%!s1%4LQ3;g024lQ5S!vC$;O1f:O3O2!yA,3<Q2lO3S5^!s:1mO3S5_!s7-oO3S5`O2S5a!sf%5^Q5aQ3>f0Q5^!#bN&l!#D9%3{Q1Kf0Q!$3S$!#E+$S5b!#Nj;!#>O2!#L[%!#>T+h!#JaZ!#=7%lO2S5c!#=4'!s^?5cg025GS5d!sc&3=O2S5e!#JR'!#=j:!yg,2lO2Q1KQ2l!ux&f0!#<X@Q3<!#aN$!#ZP'5a!w'$_Q5`!w'&_!w''mQ!vh~!vhDmO2S5f!vhIfQ5dQ!vXQm!vX&m!vX]`!#it+!vG~!vGDoO2S5g!vGIg!vGUo!vG&o!vG[!#M',211000!s'$!sF$C!sF=i2Q1o!sx$QQ3>Q3Dg025nS5hQ3;f<!zr$LQ3AQ5Lf;Q5Lf0i2R2X!s}%R!wf$3AQ4XQ5Lf2!#lL$!sA,!t@000!s3&O3i2S2A!sN%S!#]-8`Q3!#n]'O2!#9[,Q2D!vR-Sf!$ZR'!s2%!vZ&!$Bj+1XQ1If1O1!$Bl%O1!t<7f2!t;,f2!t:+4!#9V&!t@/2!t@-2!t@+S5iQ!#@?@R!tZ&2!#ER$j!#F-%k!#DY27f2!$B@+Q!#G>4f2!#G=:!#=r9!#?@'!v/$!tG%3S5l!#A=A!t~'3!vZ'2S5m!t{53!$D=,5n!t~73!t~RS5o!$Ck+5nQ1GO4!#?l'2vQ5l!x375of3!#?p-S5pO2f6Q41Q5iQ5pf1Q4R!ut&2Q4TQ5lQ5kO2Q5mQ!#lg$!yG/4!yG+!xD@!$L3+!v/,6!v//q!v/76!x/S6O!$H~2f6!to+S5r!x8@f!#NA37f7!tr/s!tr77!w{Tt!w{-s!$J5$5u!w~0rO1S5v!x%6tf7!x%/f!ua15!ua-wQ4!#Yu$!t9+qQ5;O4S5x!vD'!v,+!t]/!sJ%yQ!t`,S5zQ!t[8yf7O4S5{!sM'|O2g027VQ5xf6Q3[g028jS5}!wL'!$'i%5zQ5|Q5r!#_R%5uO2i2T2_HpB012TQ5vQ4XQ5!$#I$1O2i2U1C!sB$UO4O!#y+$S!#r:&5w!#TQ$2eQ2`f6!#4K,6O2S5~!u^1`f7!sH,S60!u\$S61!u8&62!u_860!w<,S63O2Q5PQ!t%%!$W$,f6O1Q2iO3S64!s>5lO3S65!s>5mO3S66!s;2oO3S67!#F}$!#6S/1H!{8+S68!#6[$68!$kB%Q11Q67!#7w,!sS$7!y&,69!#b>%!v$$8!v$/:!xr,!$P;,f!$P:$!$P7%!x~'!zf&!t<%69g02:>S6;!vS3:f!#R]'!sX-6Q!sP5!v}-!sJ$4Q3:g02;ZS6<!u6&2D!#7>,Wf8!$Wa%O!#Jo$!{l+c!s@%d!s;&!$eM'2<mS6=f8!#:/$FQ!s2%!$[s&\O1S6>O1S6!$e$$6@!sd2>BS6A!sd%S6B!sg$A!tR0!wn4h!t:'K!s2&!wj-!#;f%;!sw'C!s;'{!s;&!$]4,O!$WA%6DO2Q2}!#54/k!sR%!yp$E!u$2?ZS6FQ1I!t2$1S6G!yB&GQ1LQ1P!t0$^!tM%H!u45X!s`-I!s`&I!$r@&6JQ11Q36Q6<!sJ%!ta,!}M'!{;$K!sz02;!#?g,!s2$Q!tH%S6LQ!#9/$6:f!$AC&!$[f+f0!z|+MO1S6N!{#,9!{#/O!{#,37f1!#>V,1GO4S6P!#6^'6M!zA6Of1!#TK36Q!s1'!s$1i2V2X!#av$V!sz'5!zq$03^S6R!zq5g02@oS6S!ww%!#;q%!y|+!yh0!$kD$!s=$!y-82hO1S6T!x|-!xj%!w\,R!w\&!u55!u%/!s>/!$33%3Q41Q62Q63Q5rQ4XQ61f1!#F#,UQ5vf5f1O!$,r$T!#730!$%r,1!$%r&!$&|34O4i2W3BPK!s_$Wi2X4RST!t-%X!s+$5Q3!#ov%!sZ$W!s+$Xi2Y3_H!#Gr$Yi2Z4FPO!sj%Z!$2R'1100!$2R5!t{%!sL?2120i2[3Hor!sS$[i2\3PP!$-4$\!$3Z>2120Q!#_pM!$-m$!#^oM6U!#\[46U!#\[B!s\%!{62eQ59!$6@-]2PN!uX$]Q34!#v70!#co,!uA=2Rf!#Fk$!uHRV!#dhB6V!#dh10121Q5DQ2F!$2t$f0O2S6W!tp$FQ5Df0O3S6XQ2FQ6X!u4Ff2Q5EQ!#h'2!u#<Y!u#DY!u#0i2^3ER!$6j$^f!#wx&5DQ3vO3S6ZQ4!tp?5E!tW<[!tWD[!tW$S6\!sK'F!#zo&H!vg&TQ3I!~:$\f0Q2!$;E04Z!tq$!s7+f!$\+$S6!$:;%f1!s6&^!$-&'6_Q11Q6^!sG&0!sG$O!$;9&4_!sW&!$;0%Q6`!t',3!t;%6]!ss'g02BE!$e&%!#Ro-!#zV0!~T%LS6a!u5&6_!$:z-S6bf0Q5CQ2Yf2!uB-Q5C!tZ&c!s7&2Y!s7&dO2S6e!u>$cQ6dQ3Ff0!s1&6aQ!sv%>Q5B!sv2>!se&f!s7'B!s7&g!#7>%fQ6g!ss&!s1$4!#=P'J!#:p%h!su$FQ!#q10AO2S6iQ4YO2S6jQ!$#K14w!vV%4x!wI'kQ4{!sC'|!tR&l!w7'l!tB%f3f2O3S6m!w1,f!w1?i2_1m!w0$_!s+$H!tU&6k!w,$!w9%Hf0!uB%f!$:t'Q41Q!u2$!u,35?!$#{%6n!y{&F!$$p$!u<'o!$kn$!sI$p!s[,!$%<$6q!uN&r!uN'rQ1F!$%3$!uH+CF!ySD!uC2o!uC2!wN2f1O3S6s!uP'U!%%o$!||+1!$J>&!#5c$0Q2WO2O!|2%i2`!sL%!t?$`f7Q2Wf0!$G>'!#xc%W!sY&S6t!v3%!#r?$6t!{A%p-0f!uO$fS6uQ3Xn01127!#4^&!t$$Gg02DCS6vQ3v!t-$6u!~<$u!vg%w!#8;&a2E!wh%!$l<$FQ4Ye!#<|$b2E!~x%bi2c2E!#=r$c!#;;10!#;;1^!s~%!sR$!sx%^!sX=S6x!s[/!#O9$d2NR!s_$d!#?'%!#3I%Q5D!$-o$6y!#5~/2`Q3!#Kx/z!$W8$6{!#5f>z!#7?,!sr$1Q6hQ6jQ6{f0!s1&1!zp'!s:%i!$E8%6{Q!#5u'4^Q4aQ4`!$J-+3!$D0%[!#x$'4b!#4cF|!s{&4^!#4c0}!#4c':O3S6~!t8+Q5C!v-%70Q4dO2S71Q2gQ!s4$!xU$Q70Q6|Q!sh%>Q5B!zt$72!sh->!sh&3!#4X,!s7$4O2S75!sv$3Q74!sv&3!}r,4zQ4~Q4}Q2vQ6mO!#S-%Q50!ub>!$2w&76!sn&4z!$2w/77!#3='!tx$8!t'$hO1S79!zz'f?!#EL$212c!z%-cf0O1Q74!#3c26n!wU%1K!$x8%7:!#3]%7;Q1K!$x;/6q!us&<!uC&7<Q1K!$Vm$!#3Q'D_!#3QC!u]+=!t\&7;!u]1>Q6sQ1KQ5A!#3^/O2S7?!$mOA!$2F5!$A%/!$AE%2!s<03a!$@y-!$A,0S7@!sT,!sd,t!$AIc!$AC'6>!uQ%AQ3o!$]i+!s<'B!$A1J!t:?7BQ5dQ7A!sr355!$?oJ!s+$!$oD';Q6pQ7:f!#WK/!$2d,!$\N$>S7Cf0Q6u!#8l3@f5O5S7D!t6$!#n;;!s+$b!{'-b!#n@>!#6Z1^f0O1S7E!$SC84eQ6u!ts$a!$S:$!#9S'3vO!$Rt%7F!|b&9!#_3$!#7Y,!$SV+g!#9o%!#Kg&!#9t+Q3XQ6u!#9o6Q6v!$v0$6Q6uQ!#9`&!t,%S7G!t0,!$\':f2O1!s[$!#P'%!sa%!v;IO2i2e2R!$BS$ei2f2R!sf%f!#:W>012Ci2g2R!#;'$g!sRCQ3IQ5hQ38f5f4O!t;%T!#:M&!v2&1020101f0!uC&!to%7Q!#MZJQ1G!#M[U7!$3EC7!$3E0e!$GG,0O6i2h2P!u\%hO!$4H$!$:AJ!u/+5T!u/-2!$8r05Z!#mS$5B!$d]%!#N/6!uaJI!#R`47!$2eC7I!$71K7I!vjDI!$CP7e!vV<2b!u&52b!$UyCb!u&L2b!$UyCb!u&9i2i3PP!zj%iQ2]!#Uh-j2A!#Uh$jO4!s$'!$eM1k2N!$^[$k!sG+11Q2rQ4JO2S7J!#kQ&!%^q$O2S7KQ7J!sJ+Q7Kf0!s1&1!$qc%!s:%!s1%1!$ql&!sN%!s1$1!$kv&!s:$!s1$g02E?S7L!$c+-oO2g02E_S7MQ2pQ2vQ2pO1S7NO2Q!s9%7N!s}&pQ7L!vG,?!sG&wQ2x!s1-!sR&w!$m=/6u!$m=&f0f5O1i2l2C!#4$$li2m2C!#3`$m!#3`5!s-%!#3`&2|eQ2|f7!#7%$!$a#&4E!v'&!s1$1!$ZP$D!tX&!s1$1!$ZY$C!s:&!s1$1!$R%$B!sb&!s1$11Q44Q4A!vS&!s1%L!%J}'7OQ7MQ30Q33O2S7P!s4+!sV%!$Rg$2EQ32!z+$!#^H$6S7Qg02F?S7R!$8l$2^Q31O3Q2d!#ay%!$&B$N!#:T$SQ33f3!uX%@!t`$:Q4?!t`&!s1%L!$FW27T!tY$4Q35O2S7U!s4+!tg&4!sw'!|y$4<Q4=!sw&!s1$!#[k$6WQ!#[T'7!#Y~%S7Vf1Q6Z!#U%+CQ2Yf1O3Q6eQ!#Kh0Q3F!uv'HQ!uj$GRS7WQ3H!$<+&g02HfQ38!s%$[Q5}Q5YO2O3S7XQ3[!#fp$J>S7Y!$:7$7ZO2S7[Q7R!%Au$!vT$O6Q2df5!vV%i2n2RK!tM$n!#9V$S7\Q6y!#K{0u!#K{5u!#K{'6|Q6}Q6~Q!#JA;Q72Q!#If676Q77Q78Q!#HP':fl!#HP@7=Q!#F`$!#FKc!#Ek2s!#F;0f2Q7@!#E|g2nO2S7]Q3o!#Ds5!#EgWAQ5dQ7]!#EgbQ7CQ!#Du&i2o!%:A$8!s6$oi2p!s6%!#A\$!%<J$!$3L$!#E1e!#E-8!%3@0Q2QQ2UQ2V!$1F%!$wX<10!%3MQ!t%,4!t%<!$k^,7^!$o4C!sx,5!sx=!$[{7!s`,6!s`;S7_!#?^C_!#?^L_!#?^C_Q!%3wLQ!v<A!tg%!un@7!un=`!unD`!un<S7a!uq4`!uqD`!uq>Q!sx5!uA28!uA=!#Ap-S7c!tL9!#As6Q!sS:!tI29!z6=!#\y+!#Ng&f9!#Nf%!#O/'i2q3RK2!s3$qi2r3RK1!s3$ri2s3PG!s@%si2t3PG!s@%ti2u3PGO!s3$ui2v4EBUF!s4$vi2w3PO!#;J$wi2x4PERR!s4$x!#PA$!~J:Q!%+w$!va9d!~NV7!%:?/7e!zj@d!#Ii5!%:<C7d!zA>f!zA4d!xv0g!xv9!%:,/7h!sv,i!s1,j!}@5eQ7jQ7fQ7iQ7gQ7hQ!#T4'A!y6%pB!#T4'q!s+$!#yo$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!#Td'!x$<J!x$=k!x$Wk!x$0l!x$@k!x$6k!x$Dk!x$>m!x$4k!x$0n!x$9k!x$0o!sv,p!s1,q!x$5lQ7qQ7mQ7pQ7nQ7oQ!#Wp%!wlX!$%I:S7rfofnfSfRfKfJfCfBf2O9pB!#X[X!sR$e!s+$!#XMC!s+$!#XGFeQ3IQ7W!#O0&Q38Q7XQ7[Q5P!#OG$Q38!$0{%!$:1&5V!$:]$7s!s:1lO3S7t!s:1mO3S7u!s7-oO3S7v!wS%!zC$!$2W&5ZO2Q1KQ5Z!$5Y,7v!$2B+!#Vj$3S7wO1Q!%E7&!x>&!sQ%7w!$1h4!%E@%S7x!sW4uQ!s;'!s5$sQ3:Q6<!#I@%y!$9C2X!$9?8!sU$!$9@3Q6=!sn&zO2Q1FQ7zQ!$9'%7{!sO1A!sO&|O2S7}!sR$|!$8~=!sT&~!vK%7~!$8~35TO2S80!s7'{Q5TQ!$8d7!u0&lO3S81!tb1FQ5YO1S8!t#$KQ82Q!$8L8!sL%3!sL&3!$8H&8!~#%6Q!vd$11Q!$82$!$7g'2df!$7g%!$7M+dQ!$6yA2d!$6y585!~9,!s$/!|?$!$6s&7t!xH$R!vY%86!xH26!$c8$!$6n'!wg+!wT+!$6j+!vv3!$6^-!vc%!ur+!t6$!tn5!th/!s>/!$6Z&O6S87i2y3N!#P5%!%gC$!#beA!#4j-!~S'1!$4p9!sL$hf0O1Q35!tE%Q4!#8,$9Q48!#T/%!s1$!#8A$47!s:&!s1$11Q45Q46!#T=%5Q46g02KIS88p,2c0Q38p,4HC0wQ5PQ!&:w%Q38O2S89!w9$?Q1@!wR&:!&9^/8;Q5PQ5QQ5RQ!${y1p+02;!$]?;56Q!$wi4p+01K!$wl5!#Mk$!#Mw/O4O3O3!#]z$!u$+;O2S8<!y>'!u'%;O1Q8:O3S8=Q11g02LgQ38!sR&>!sR':!s%U<Q1!sj$?Q!&=q'!s'f!tQO8?Q21O2!s'G!t0,!s:71;O2O2g02N:S8!vR'!x_%!|o%!$mw%UQ!$m}+!#6a$T!}:&9Q2DQ3;Q38!~p+!sK'g02OPS8A!s}&A!s}-19Q21g02PhS8B!sF&B!sF-5[!#5Q&x!$mh%xQ5Y!}&$!}Z2S8CO2S8DO2S8EO2S8F!~8$<Q8!#`F%!s1%11Q8=Q8!#`F%!s1%11Q8>Q8!#`F%!s1&!#<L,;g02RC!#\@&;Q7Xf1O5g02S\Q1;Q7Y!u/%7ZQ7Zg02T!%zA$Q7[O6f>O6i2z3_H!#b[$zi2{!$mP&{!$@E>!#>N'Y!sLH!$A9=S8G!#3J,zi2|3OL!tP%|!#3}>!tPmi2}2P!tS%}!sR$]!#Ar'12P!$E$5P!sL$!#CQ%!#5qGj!sxH!#D?%!ulCi2~3_H!vA%~!usHz!x9~!x9-!ug'212k!sR$If0O1!%W~%2EQ2{Q7QQ!#g#'OQ26!#g#$7Q!%MR'3!%MR%6!sg,!vVDJ!#b7$N!#k5:!$JV+l!s+$!#k%K!#:g%!#k%~!#k%,OQ!#jk3!#i~FTQ!#iab7Vf1Q!#gYn!$#Z37rflfk!#K{~!#K{h8!t\%!#AV~!#AViQ!#AQ789Q!#A#A8!#A#TH!%9mJ!#A#%8FQ!#7z0!s+$!#7s~!#7s,!tF$!#7m~!#7mk!s+$!#7f~!#7f_i302N6pB0130!ulH!#Wh%!ulH!uFx!t@5f0O4i314RESTpB2131Q2M!%|e-5g02U!&9|2O6Q!#Pa$!&_P&!#WP$!%vy<15!#^XU15!%^gI15!#^U415!#^UB!s\%!#mbG15!#joB15Q!#mbL!s6,eQ16ei323Pd3!wE$2!ye$2i333Pd!s3%3!#7@Bi343Pd1!sS$4!sS?2!sS$53RLF!t;$5i362N2!s2$6!s+/i372N1!s2$7i383Hfl!s3$8i393LBS!t9$9i3:2W!s2%:!trE;3RS!sS%;!zs2!sS6<3RLA!sS$<!sSE=2WB!sR$=!sRE>3HSZ!sS$>!sSE?3TIE!sS$?!sSE@3RAO!sS$@!sSEA3RAI!sS$A!sS?2120i3B1V!sQ$Bi3C2XX!s2$Ci3D1D!s1$D!wBC!y%EE1K!sq$Ei3F1H!s1$F!s\EG1P!sQ$Gi3H2H!xJ%H!s]A3Fi3I2P!s^%Io").
Qed.

  (** the invariant kept, stage by stage over [Z_defl_path]'s decomposition of deflate_core *)
  Lemma P2g4_fin : forall X, P2g4 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    P2g4 (fst (dc_fin X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [exact PP|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [exact PP|].
    destruct PP as [HS P].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 X flush HS Hp Hfl5b Hfin) Hf Hw) as HT.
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

  Lemma P2g4_dcblocks : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g4 (fst (dc_blocks X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    destruct (P2g4_blocks X PP Hp Hfin) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    exact (P2g4_fin s7 PP7 Hp7 Hfin7).
  Qed.

  Lemma P2g4_dcgz : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g4 (fst (dc_gz X flush)).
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

  Lemma P2g4_dcbody : forall X, P2g4 X -> ds_pending X = 0 -> P2g4 (fst (dc_body X flush)).
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof (PATG4_init X P) as NI. unfold dc_body.
    replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply P2g4_err; exact PP|].
    rewrite (dc_hdr_gz4 X flush NI).
    apply P2g4_dcgz; [exact PP | exact Hp|].
    intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem patg4_core : P2g4 s0 -> P2g4 (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof Hfl5b as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g4_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g4_err; exact PP0|].
    pose proof (P2g4_slf s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + pose proof (P2g4_err _ Z_BUF_ERROR PP1) as PE. revert PE.
        destruct (err_return (set_last_flush s0 flush) Z_BUF_ERROR) as [s' rc']. intros PE. exact PE.
      + apply P2g4_dcbody; [exact PP1 | exact P0].
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2g4_fp _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + apply P2g4_slf; [exact PPf | lia].
      + apply P2g4_dcbody; [exact PPf | destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]].
  Qed.
End PathProofG4.

(** the stream fields of a [DOK] state are in range for the next call ([dcall_wf]'s [zstrm_okP]) *)
Lemma DOK_zstrm : forall X, DOK X -> zstrm_okP (zstrm_of_cs (ds_strm X)).
Proof.
  intros X D. split; [exact (ok_tin _ D)|]. split; [exact (ok_tout _ D)|]. split; [exact (ok_adler _ D) | exact (ok_dt _ D)].
Qed.

(** deflate's return code is Z_BUF_ERROR (-5), Z_STREAM_ERROR (-2), Z_OK (0) or Z_STREAM_END (1) *)
Local Ltac rc_leaf := cbn [snd err_return]; try unfold Z_OK; try unfold Z_STREAM_END; try unfold Z_BUF_ERROR;
  try unfold Z_STREAM_ERROR; lia.

Lemma rc_dc_fin : forall X flush, -5 <= snd (dc_fin X flush) <= 1.
Proof.
  intros X flush. unfold dc_fin.
  destruct (negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (ds_wrap X <=? 0); cbv iota; [rc_leaf|].
  rewrite deflate_trailer_eq. cbv zeta. destruct (negb (_ =? 0)); rc_leaf.
Qed.

Lemma rc_dc_blocks : forall X flush, -5 <= snd (dc_blocks X flush) <= 1.
Proof.
  intros X flush. unfold dc_blocks.
  assert (E : snd (deflate_blocks X flush) = None \/ snd (deflate_blocks X flush) = Some Z_OK).
  { rewrite (deflate_blocks_unfold4 flush X).
    destruct (blk_cond X flush); cbv iota; [|left; reflexivity].
    destruct (run_compress_func X flush) as [s b]. cbv iota zeta.
    destruct b; cbn [block_state_eqb orb]; cbv iota;
      repeat match goal with |- context [if ?c then _ else _] => destruct c; cbv iota end;
      cbn [snd]; first [left; reflexivity | right; reflexivity]. }
  destruct (deflate_blocks X flush) as [s r]. cbn [snd] in E.
  destruct E as [E|E]; subst r; cbv iota; [apply rc_dc_fin | rc_leaf].
Qed.

Lemma rc_dc_gz : forall X flush, -5 <= snd (dc_gz X flush) <= 1.
Proof.
  intros X flush. unfold dc_gz.
  destruct (ds_status X =? GZIP_STATE); cbv iota; [|apply rc_dc_blocks].
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_blocks].
Qed.

Lemma rc_dc_hdr : forall X flush, -5 <= snd (dc_hdr X flush) <= 1.
Proof.
  intros X flush. unfold dc_hdr.
  destruct (ds_status X =? INIT_STATE); cbv iota; [|apply rc_dc_gz].
  rewrite deflate_zlib_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_gz].
Qed.

Lemma rc_dc_body : forall X flush, -5 <= snd (dc_body X flush) <= 1.
Proof.
  intros X flush. unfold dc_body.
  destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)); cbv iota; [rc_leaf | apply rc_dc_hdr].
Qed.

Lemma rc_core : forall s flush, -5 <= snd (deflate_core s flush) <= 1.
Proof.
  intros s flush. rewrite deflate_core_eq.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); cbv iota; [rc_leaf|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (cs_avail_out (ds_strm s) =? 0); cbv iota; [rc_leaf|].
  unfold dc_pend. cbv zeta.
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)); cbv iota.
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); cbv iota; [rc_leaf | apply rc_dc_body].
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf | apply rc_dc_body].
Qed.
