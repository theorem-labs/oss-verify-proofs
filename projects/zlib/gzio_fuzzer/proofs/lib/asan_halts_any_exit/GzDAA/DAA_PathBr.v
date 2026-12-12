(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 301 of its 564 lines of code are new or changed and 442 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(** * GzDAA.DAA_PathBr: deflate()'s ASan path [DAA_Stmt4.defl_pathgA4] from the invariant [P2g4]

    The plain [GzDA.Br_path] (Section PathProofG2 of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v, for gzio) on the ASan path's names, so that DPATH needs
    none of the plain machine stack ([GzDA.DA_Stmt] and [GzW.DeflTop3] Require the plain deflate() proofs).  The
    two paths are twins: [DAA_Stmt4.fin_pathA3] / [body_pathgA4] / [defl_pathgA4] and [DAA_Run4.blocks_pathgA4]
    are [GzW.DeflTop3.fin_path3] / [GzDA.DA_Stmt.body_pathg4] / [defl_pathg4] / [blocks_pathg4] with GzWA's
    [put_gztrl] / [gzhdr_st], GzDAA/DAA_Model's [bd_ok] / [huff_safe] / [rle_safe] (equal to GzDA/DA_Model's by
    conversion, which [bf_g4] uses for [Hf_safe.huff_safe_intro] / [Rl_safe.rle_safe_intro]), the block_done arm
    [Z.DeflateSafe.bdone_st] for [DA_Model.bd_st], and the weaker input bound [0 <= next_in <= length inp].
    Proofs are Br_path's, renamed; [P2g4]'s preservation half ([patg4_core]) stays in Br_path. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel FlushBlockModel SendModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BoundFw BoundSlow BoundPat DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzWA Require Import WA_GzTrl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzWA Require WA_GzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require Import DAA_Model DAA_Stmt4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require DAA_Run4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Import Br_pat Br_cf_s5 Br_cf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Hf_safe Rl_safe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAA_PathBr () := KReplay.lz_vm "#$FIC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzDAA:DAA_PathBr;Path!sk$G44P2g4I47Corelib4Init5Logic3and00C9!tG]1Z=RefDeflSafeI42STI!su^4GzDA6Br_pat5PATG4!tma!v6%9DAA_Stmt4<defl_pathgA4!una7Deflate!sy$ate_core!vin12DC!w{82eq00!s@29Datatypes4prod!sF/7Numbers7BinNums1Z!x`c5ZProg3blk!tT<6option!yrp22KV!v~qDI!suoSV00!swiateRel3dwf!sxk!uh'X00!#3m{:P2g4_factsC56Stdlib6ZArith6BinInt1Z2leK!zX?1!xOa<!v\&State;cs_avail_in!s}n7ds_strm!uZ>t!sB<3pow!uw@2!sD=8positive!sKI3!sKG!w6o<!w6+out!s~`P<Zg_!#7P'8din_tieg!tzods_hash_size!s~n9ds_w_bits!t{rlookahead!|/o!{0%start!uzt!vwr>ds_lit_buf!t$$!#4sz5Hfl5b!#9]n6sv_n!#40o:cs_next!#5-c!tw18sv_inlen!#4l<ad!z>b6ZIface7arr_le!v3o8cs_inputC!#Aj66eq_in!u3i3arr!soh;arr_of_list!vuizlength!ssh?!wj&!tpi!#@i05df_lf!#;O?3!y2n=ds_last_flush!u?o7df_pend!#5@qpending!#<7c!#3>1!t$,!~A=mul!|P88!|P%_rI!w^o!s3%_state!#LC>bool00C!sF;3or!#7Za!#O4&Ad!tn-Check!vI=ltb!}miZ_BLOCKK!#O:@1!t;h>Z_STREAM_ERROR!vq<4andb!ur=eqb!zXn9ds!xr$u!#AmoFINISH_STATE!u^=neg!x5i8Z_!t@%!zHi:err_return!#9dhZ_BUF!xd&!sw_P;Z!#Hk+7dc!#5Wd!sx4body!sxm3ole!#Y@8or00!{J<6of_nat!yP<6!#<[%!t$73no!s_=3f!#<<b;!{N'afe5fp_ok!#9wnset!#;uk9!t$&Lz=!st$!#9w'!s|^!#`c3body!#`ch!vw/8rank_errK!#:5@2!#EH;sy!#U|<6ltb_ge!sF34Znat5Nat2Z9is_nonne!#=D<>pow_po!sN'!{K84True!{M>:pow!sf&K!|38eq01!#=0;:comparison!t2>7!sL%e!vh=list01I4!sg&9micromega:ZM!s1';!s|%!xC$!#>k>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr02!stD3Op2!tg8!sp21K!vbA!sF=!#hx&2!wk<8B!uI&C!z\@CZ!sT$Checker_sound!#3@A1!sxA=!sx0C!zp<4f!#R9c!#LD09df!#Bm%!~p83a!z4%!#<@92!tY_!#r_-8PATG4_st!#3=A!y]7!#3=:!z1E5Psatz06!sOK2!tl<3nat!sEC1!u2N1!#5%?3!sD@!}DF3!}DI1!#84;8eqb_spec!#5#;7reflect!#O13!yT%9False_ind!{S+4Bool!s'$>andb_f!sH%ff!z=<!u`F5!#:G<eqb_neq!#b>{8P2g4_slf!#4?C!#OUh4Z_OK!#Qy=e!#S>i4RANK!vT|7!#sa$p!#5;h!$$8$@ST_!#Ei0!yh75proj!#p4n7ds_wrap!t<=!#;\I5!w4|?!#Gv-!#Jzb!#NH/8ole_strm!#\3m5cstrm!$+Uf8DAA_Run4>blocks!#Jqf!#Kr2:fin!s~$A3!#Kpl7zhdr_s!#abn8ds_level!szn!#sv%ategy!tyocs_adler!#?^aWA8WA_GzHdr8g!vpu9ds_gzhea!#:{6=andb_true_iff!#PC<eqb_eq!#Pc=eb_!#X;95False00!#<#7!#P3$1!t#Agt!tg?_d!#>736Specif7sum!#f?%!#3Pk7ole_e!#q?a!#4J6e!#9[n2:OUTLE!$+^$!#<V`BoundFw3fwT!too@DC_!#Z7k!t'35!ut$!sxo8dx_core2!#4Eqbi_vali!#q~zbuf!u|o;!yl%trans!#qc;!sD%!|,lAfwT!y@n!t&0?!$A9-_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma PATG4_ws : forall a b, ds_wrap b = ds_wrap a -> ds_status b = ds_status a -> PATG4 a -> PATG4 b.
Proof. intros a b Ew Es [P1 P2]. constructor; rewrite ?Ew, ?Es; assumption. Qed.

Lemma trailer_st_gz : forall X, ds_wrap X = 2 -> trailer_st X = put_gztrl X.
Proof. intros X W. unfold trailer_st. rewrite W. cbv iota zeta. apply gztrl_chain. Qed.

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

Lemma gzhdr_st_eq : forall s, gzhdr_st s = WA_GzHdr.gzhdr_st s.
Proof.
  intros s. rewrite <- WA_GzHdr.gzhdr_chain_st. unfold gzhdr_st, WA_GzHdr.gzhdr_chain, WA_GzHdr.gz_xfl. reflexivity.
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
  Lemma fin_pathA3_ok : forall X, P2g4 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_pathA3 flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    destruct (P2g4_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    unfold fin_pathA3, dc_fin.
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
    /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
    /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
    /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
    /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (_ & _ & _ & HSZ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | unfold Z_BLOCK in HFL; lia]).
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
      split; [intros _ _; exact (Hf_safe.huff_safe_intro c0 X flush PRE M1 WS HSZ)|].
      split; [intros _ SR; exfalso; unfold Z_HUFFMAN_ONLY, Z_RLE in *; lia|].
      split; [intros _ N; contradiction| intros _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. split; [intros BD; exact (rle_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM2 M2) as (L0 & NH & SR).
      split; [intros C; contradiction|].
      split; [intros _ SH; contradiction|].
      split; [intros _ _; exact (Rl_safe.rle_safe_intro c0 X flush PRE M2 WS HSZ)|].
      split; [intros _ _ N; contradiction| intros _ _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 3) as [M3|M3].
    { replace (dmode X) with 3 by exact (eq_sym M3).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M3) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_fast|]. split; [intros BD; exact (fast_bstate X flush SAFE BD)|].
      destruct (proj1 DM3 M3) as (L0 & NH & NR & L3).
      split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
      split; [intros _ _ _; exact SAFE| intros C; exfalso; lia]. }
    assert (M4 : dmode X = 4) by lia.
    replace (match dmode X with 0 => deflate_stored X flush | 1 => deflate_huff X flush | 2 => deflate_rle X flush
             | 3 => deflate_fast X flush | _ => deflate_slow X flush end) with (deflate_slow X flush) by (rewrite M4; reflexivity).
    destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M4) as [SAFE POST].
    pose proof (slow_frames_any c0 X flush FB_CALL_ok PRE M4) as [ECF BD].
    split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
    destruct (proj1 DM4 M4) as (L0 & NH & NR & L4).
    split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
    split; [intros C; exfalso; lia| intros _ _ _; exact SAFE].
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

  (** deflate_blocks' block_done arm, for [DAA_Run4.blocks_pathgA4]: bd_ok, and the result after flush_pending *)
  Lemma bd_arm4 : forall s1 (R : deflate_state * Z), P2g4 s1 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    flush <> Z_FINISH ->
    R = (let '(s, r) := if Z.eqb (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0
                        then (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), Some Z_OK)
                        else (flush_pending (bdone_st s1 flush), None) in
         match r with Some rc => (s, rc) | None => dc_fin s flush end) ->
    ole R s1
    /\ (bd_ok s1 flush /\ fp_ok (bdone_st s1 flush) /\ ds_lit_bufsize (bdone_st s1 flush) = 16384
        /\ ole R (flush_pending (bdone_st s1 flush))
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) < 2^31
        /\ (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), 0))
        /\ (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 -> fin_pathA3 flush R (flush_pending (bdone_st s1 flush)))).
  Proof.
    intros s1 R PP1 Hp1 Hma1 NF4 ER.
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
                 fin_pathA3 flush R (flush_pending (bdone_st s1 flush))).
    { intros A. rewrite (E1 A). apply (fin_pathA3_ok _ PPf); [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction] | intros F; contradiction]. }
    assert (OL3 : ole R (flush_pending (bdone_st s1 flush))).
    { destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [A|A].
      - rewrite (E0 A). apply ole_strm. reflexivity.
      - exact (proj1 (FP A)). }
    split; [exact (ole_step _ s1 _ O12 F12 OL3)|].
    split; [exact BDOK|]. split; [exact Hfp|]. split; [exact LBSb|]. split; [exact OL3|]. split; [exact RAOf|].
    split; [exact E0 | exact FP].
  Qed.

  Lemma blocks_pathgA4_ok : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    DAA_Run4.blocks_pathgA4 inp flush (dc_blocks X flush) (fin_pathA3 flush (dc_blocks X flush)) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (PATG4_st _ P) as [E|[E|E]]; rewrite E; lia).
    pose proof (P2g4_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold DAA_Run4.blocks_pathgA4, dc_blocks.
    rewrite deflate_blocks_unfold4 in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathA3_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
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
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathA3_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|intros HH; discriminate HH]. intros _.
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFEH|]. split; [exact SAFER|]. split; [exact SAFEF|]. split; [exact SAFE4|].
    (* 1.4: DAA_Run4.blocks_pathgA4's wrap fact; PATG4 has wrap 2, or -2 at FINISH *)
    split; [pose proof P as [PW _]; destruct PW as [W|[W _]]; lia|].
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
      pose proof (fin_pathA3_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  (** the body of deflate() after the pending flush: status 666, 113, or the gzip header (57); 42 is out *)
  Lemma body_pathgA4_ok : forall X, P2g4 X -> ds_pending X = 0 -> body_pathgA4 inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    pose proof (PATG4_st X P) as HST3.
    assert (HST : ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) by (right; exact HST3).
    pose proof (PATG4_init X P) as NI.
    assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false)
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    unfold body_pathgA4, dc_body. rewrite E4. rewrite <- (gzhdr_st_eq X).
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip4 X flush ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathgA4_ok X PP Hp (fun _ => A0)) as BP.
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
        pose proof (blocks_pathgA4_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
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
                      DAA_Run4.blocks_pathgA4 inp flush (dc_blocks (flush_pending (gzhdr_st X)) flush)
                        (fin_pathA3 flush (dc_blocks (flush_pending (gzhdr_st X)) flush)) (flush_pending (gzhdr_st X))).
        { intros P0. apply (blocks_pathgA4_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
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

  Theorem defl_pathgA4_ok : P2g4 s0 -> defl_pathgA4 inp flush (deflate_core s0 flush) s0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_DAA_PathBr ()) [] "#&p[p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10p,2s0O1f0Q!s2+g001NS1!s-$iS12p,2c!sB%!sG%3S13g0038S14!sY,4Hp,3inpp,5flushg005a!s\&!s8%O2S15!sW%4S16f0Q13Q!si+f1!s5$1g0074S17!tD,O2S18g008CS19g008]S1:Q!s%$g009=S1;Q1;O2!s'$S1<Q!sD'!sG&[S1=g00:cS1>Q1=O1O2Q!s0@O2S1?g00;ES1@!tm&Q!s0+O3S1AQ!u6%8Q1Af1!s-$1g00<TS1B!v1,=c!u;1C!s\&!sI'!s[%?4S1D!s[,@FS1E!sG+CQ16pB1000f0Q!sM+Q!sH/g00AW!s5$fCO2Q1!s}&C;S1Fg00CWS1Gg00D5S1Hg00ELS1I!uA'1S1JO2g00F_S1KQ1Jg00G;S1Lg00GXS1Mg00H6S1Ng00H[S1O!sZ%PQ!s@$I@S1QQ!s%,!sD&RO1S1SO1S1TO1S1UO2S1VO2S1WO2S1X!tp%Q1FQ!tf$IeS1YQ!ta0ZO2Q1KQ1ZQ1V!wT%[!uJ%K=!yz'!vp&\!sp$9Q1;g00LQ!v3+MQ1N!s%O!u0&]O1S1^O1!s4%_!s/%!s$,S1`O1S1aO1S1bO3S1c!tM/MiS1d!tP/!uy$eO3S1f!uj2O>S1g!ug'!ub%!s5'!ui+h!sZ2PVS1i!sZ1i!sZ3j!t^/Qm!sE+!t{$k!s@+SBS1l!tx/!uM$mO3S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1u!y{&XQ1u!{7&!s1%1Q1[Q1t!s:&!s1%1Q1\Q1s!s:&!s1%1Q1cQ1r!s:&!s1%1Q1fQ1q!s:&!s1%1Q1hQ1p!s:&!s1%1Q1jQ1o!s:&!s1%1Q1kQ1n!s:&kQ1ng00T\!v[+!#4--vQ1F!s6'!uq$Q!xn/wO1S1xO2!{y$V;!}t,fRO3!wP+WNS1y!zp1zO2S1{g00Xd!s[-SO3!w:+Z9S1|Q1zQ1JO2S1}g00ZVS1~!sD%[cS20!s`$O1O2O3g00]7S21g00]SS22Q!sD+Q22!sz%Q1}Q!se$f0O2O3i201apB0120f0g00^\S23!|<%O1p,3HINO6!s`2Q!sH,O2S24O3Q21!s>$4!sM$!sS&f0O3i211z!t,$1!t,$_mQ1;!sc&2S25g00a:!ss+!t7-25!uD$bO!v1%X!yS&Fg00caS26!wE-27g00d?S28!{M-FQ!s5+Q!wa%S29g00eX!sw%Y!sw'!wb%flS2:!se+S2;!sC/hFS2<!sC-=!s@$|Q!sX+Q!sE0>g00i\S2?Q!|<1]O1S2@!tY%AO2S2B!tR%2;Q2B!zD%!s1&1Q2=Q2!#8{%!s1%!w#%!sw-;!uZ$>Q2?f0Q!s}%!w-'Q1mf?O6!sG+Q1m!sH$S2C!z`$j9S2D!#;'$jWS2E!#;G$2Fg00l2S2GQ!s1%RS2HQ2Hg00loS2!zu'g00nGS2Jg00ndS2K!|4-2LO2Q2J!|6,GO2S2MO2S2Ng0101S2OQ!t=$!sr$g010QS2PO4S2QQ!tE&11eS2Rg012CS2Sg012`S2T!tJ+145S2UO2S2Vg015MS2WQ2S!#>z+15kS2XO2S2YO1S2ZO2S2[g0179S2\!sl$Q2PO2S2]!t?%Q2SQ1Z!tx&^Q!sJ&g018JS2_O2S2`Q1:!u'$>Q1;O1!ts%9[!sN$!ur,!sE%Q2Ff0Q!u['f2f0O4g01:mS2af1!sT,i221ri232rcn10112200021012300S2bi241xi252s2n2001124000120125122S2cn010!s#$20000S2d!s73e!s701Q2FQ11g01<?S2ff!#?B'2g!s=%=MS2h!}4&!w5+!#;V&!#5B$wO1S2i!#:p%2jO3S2kQ!s[:Q!#;g&R!sT%l!s,%mO3!sX@!sN%O1S2n!#5Y&!t\;Q!sY'iO1S2o!#<]/2pO3S2q!|x%rO2S2s!#9p&!#;a${!}w$zg01=gg01>G!#4C/tO1S2u!sd%v!sY&2qg01>gS2w!te%!{J+2@O3S2xO1S2yO2S2zQ19Q2Ff1!xu+g01?@S2{!s4%Q2]O3Q27O4S2|O3!#C&$Q2wQ2zO1S2}Q!#;U%1Q29!tJ'=!~$$<!u~2a!ub%~!tw$30!sS$n!s+$!#6B$!{<$3S31!t`&2!t`+Q!t[,`O3Q26!xK%32O4S33!tc/31O1S34!tT$!up&!tW/!t-$5O1S36!y]%?]S37g01@mS38!|12S39O1S3:!wK'FQ1GQ2Tg01BGS3;Q!sE%<O1S3=!#@7$3=!#Bp0!xh%T!xZ03>!uv%?!tr$ff3Q3<!#8%%!u}%YQ1IQ!s}%@O1S3A!u,&B!v5&4!v5,38Q3<!v,$OO1O2S3CQ1GO4S3D!v20BO1S3Eg01C]S3F!#L+0f4Q3<O4!sT%O2!s$%!sb&35!vC%E6!v84G!t[5!wj,\Q39Q2_O2S3HO3Q!wm%I!ta0GO1S3JQ!t\79!t\,!s-3!tn1!s6,i261ppB0126Q2DQ2Gg01FIS3KQ2!tw%GQ3KQ2HQ2Hf0Q!#8D$M!#?3$71b!s_$7g01FiS3LQ2GQ2JQ1x!ue/MQ3K!wc$!#<U$!sx$2Jf1f0O2Q3KO3Q1Ff1f!xG$N!u]&1Ff0f1O2!sU,2!s5$3K!v$'S3OQ3N!sF,3f2!sF0g01GE!t3%f0n20!#5w&12!s-%0i281y!u5$8!s+$4S3P!tu&3OpB1!s>$1!s>$Qf0!uJ-g01GeQ2tO1S3R!{@'uO2S3Sg01HJQ1PQ1UO2S3TQ1KQ1GQ1PO2S3U!sR&1U!#Hh%GQ1V!wV'S3V!s/'W!sN'!s\$Xg01I2S3Yg01IN!t&%f1O3pB!u;%92H!#CX$9S3ZQ3XQ3Y!sf'!t'+!u>$9S3[f1g01J2S3\g01JLg01K2!t9'O2Q3UeO1S3]Q3Vp-0!#4|$KSS3^g01L3S3_O1g01L_S3`Q!s3&M?S3aQ1;f!|Q$bg01M]S3cQ1;!sE$N;S3dg01N_S3e!s;'OJS3fg01OiS3gQ3gg01PIS3hg01PiS3iQ!sQ&Q3fQ!sG$Q!sB$QMS3j!sB7f3O6S3kg01R1S3l!se:RUS3m!uJ%S@S3n!xZ$OO2S3og01ScS3pg01TJS3q!sA$xO2O4g01TmS3rO7S3sO7S3tg01UMS3uQ3gO1Q3sO8g01Uo!tC,!{Z$vg01VQf0f2Q3\!|b%WCS3w!{8'g01Wcf0!zr%wO!vB$XO!tF$Gf1O3O4S3xi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!x|$=i2>4__p!s4%>!x=%Q11f1!|j$!#GL&3y!}3$!s5$!yB-=!s+$>f0Q1v!#3e'EO3i2?7__arith!tB$?i2@6__sat5!s6$@i2A!s6%4!s6$A!s<'B4cstr!s4$BO3i2C2H0!s4$CO4!#3k+3M!#J{$!#3y%!#4,2Q3Kf0!#4,'!#4$$Q!#3{%M!sf$PQ3Qf0!#Ei,Q3RQ3SQ3TQ3WQ3ZQ3[Q!{E-Q3^!{-$Q!{6&Q3bQ!zz&Q3d!y^7Q!z\9Q!z49Q!z/$Q!yg&GO2S3zQ3pQ3oO4Q!yk%{Q3kO7Q!yf+{O8Q3vQ3x!xc%!xW%!xN%!xF%!x>2!~J%f0O2S3|!#60$!s7$!}E$}!xA9!#R:+2KO2S3~!s6'p,3HFLO3!xJ%!x&%!x6/!x-'!x$52!x$DQ3KO2S40!#Q?$!x''\!x'$HQ40!sF$!xK$f0O6!t0%Q3!s3/!sy5!#:',eQ!#Kz,1Xn!s2$fcO2!#Pu$!s_&N!tt31Q2f!tQ$Ff0Q2QQ!#Gp2!#G`%!sO$!#E,,!#DX$!#D,&!sg&1!sg7Q!#C~-!#Cv3!#CO-!#CA&!st&2!st8!#C7,!#C/$36!s+$:!s+$?!uG03!sh9!#Ag%!#AI&!sS&4!sS7S41Q!#AE,3E!#?Z3Q41!#A9AQ!#@}&!sQ$!#@W+!#@O5!sH$!#@PU!#?j'ZDS42!wo@e!wV$S4!#?'&44!w\Le!wC-S45!wF@e!w,$S46!w01e!vlC!s_%!uw+S47O2S48O2S49O2S4:!tM';!v{32e!v{$S4<!sI'=!w%82e!w%-S4>O2S4?!s4'@O2S4A!s4'BO2S4CO2S4DO2S4EO2S4FO2S4G!sH'HO2S4IO2S4JO2S4Kg01Z_S4LQ2kQ2rg01[9S4M!}A%pO2O3Q42Q1XQ4Jf^Q42Q2vQ4I!#7IA!s%$g01\JQ3_g01\jg01]VS4N!s>%^?S4O!s1&hS4PQ!s%$g01_GS4Q!#JX%2Q!sU$Q!sP$!sH$Q!s<%!s6%QO2O3O3g01_fO2!#8d&O3S4RQ!#@y+`RS4S!sV$S!t>%a0S4TQ1;O1f2!s;%Q!#AB$3O2f3Q!sB&O4O4f1!s4,!#9XC!#9A=g01aNS4U!t9$oQ!#@S$2iO2S4V!u6$b1!s;&!#^o&2S4W!#9c%!#9[+!tG:{!sHD!#;CVzQ3pQ4V!tS+!#CI85O6!tp/i!tp<!t:@o!t:$!ug'O7O8O8!#<?Bi2D4__x!#3L$Di2E4__x!#:?$E!#<[0!s%%!#Pw$|!#CC$f1O3Q3!#3H$FQ1Gf4O2f5!#bL,f3O2S4XQ1Ff3f4!#4l+!s+2!#=6&D!s+$E!#=B+WQ1JQ2uQ1zfAfDfcO7!#=3@Q42Q44Q4HQ2zQ11Q2qQ2yQ43f0!s1&2D!yJ$p!uB&2GQ3wQ2RQ2Sf0Q2UO2Q2Z!#=8'1g01bXS4Y!#3F+XO2S4Zg01c:S4[Q!#Xn1XO3S4\Q2YO2S4]Q2YQ2GQ4[Q4\!t;2Q2p!t<$S4^Q2Wf!}[$O3f1Q4\g01c]S4_!sX0!sM$Q3w!sN&4f0O1O2i2F1F!tx$Ff0O1Q2wQ4\O1S4`!#?A&!s`+K!#wZ$!sS,i2G1ei2H1nn102127!#`#,G1012H!vp$!w6%2!#]0+f1!#?9+wQ2[!#?9+wQ2G!#<C/0Q2]Q!#`<2!#>P%!#A6'FQ2|O2Q2[!#@y+i2I2F4!sJ$Ii2J2E6!s2$!#S:%!#R''1012!t$&!sF$CQ2}!#G6&[!#@p%!#@s$!t}%2R!sg%S4a!#S~$!#`+$2Gf!#S?$S4b!s6&1!s6&cO2S4d!#8=&eQ2hQ4c!sJ&0!sJ$!#TQ+R!#TQ$S4f!sc&g!s^'hQ4d!sL,!#TW5d<!tg'i!#TZ:K2b!x&%Ki2L2b!#LE$!ua%GQ4h!|?$K!s+$Lf0Q2VQ2ZQ4Y!#b-,!{A$!zo'!s>13S4jQ2VO2!s^$!zn%j!ub/Q2Z!uJ&kO2f1Q4jQ4L!xr,!vj$4kQ4ZQ!{Z8!{F%!sh&l!{J$!z]&!#G:$m!{$-4`Q!{`+!zu&!s_&nf9Q42!}|%!{f$4O1!{6/!{+71!{+2O3i2M1!#5,$M!|@+jO1g01d^!uH'K!uH,m!zi&M!t061!|67!#J;7[!#HE4!#G+I1!|P8!#G+N2!sh9!#G+83!sS7S4o!#G+Co!#G+Lo!#G+Co!#G+I0127Q42!vjFd!#F:/p!vT@d!v;6d!#F7Cd!uwL2d!uwC2d!uw>S4qO2S4rO2S4sO2S4tO2f\!|$$9Q4tf=Q42Q30Q4s!#E/:!#=_%!#Cb+!#CB%!#CR&!s6+!s+-!#C^$2O2f2!#CP+S4u!s51v!s5/!#Cp`Q!#Ck%!#CS$QQ1^!#CS$wQ3oO3Q3pg01e8Q!#V\+mO2!s1&2@O2O3!#C{l!#CdEw!t<4!#CG^!u=&~O2!#COO!s+$D!xL&1FQ1|!#h2%2CO2Q3}Q4XQ11Q!#Bk%!t-%!#BlAf0!#~56f8f:f>O5!#BhD1nQ4rfCQ42Q4pQ4qQ31!#B_%1GQ!#B_%!#4&%!#B_$1GO2Q2`Q!#xB2!}v&0121!#>s%33O2Q1Zf0O6i2N2A!#>A$NQ34!#>A&^Q!#k>5S!#<X&x!#>A%!#rG%f2f1O3S4yO1S4z!|y'{!sF,1f0O3S4|O!sq-!#>/%}!#:@%~!s]&50Q4z!sL,!#>/5e[!tU&51!#>/8!uC$!#k^&52!u=&50!#k^/53f0!#uP$!#j/$!#9n3^!#9n4!#8x=1!w?9!#8x8!wl8S54!#6#B54!#6#K54!#6#B5!#rP:!#X^%f<S55!#t,/fy!#Su=!#dC\t!#PHZ{!#Ov:4O6S5!#OyF!#eOD27O2!#eL/Q3s!#3X$!#e@Fi2O4__p!vs%OS57!vG-y!wv$}f3!#OW'27!{S$1Ff2!#k%%!#3a9>!s+$OS58f0Q3~!#k--I!#e]%!#3fAO4Q10Q39O1Q42!{>9!$-J2!{j$!s:/O2S59Q2WQ2S!#~$02S5:O!|H$59Q2SQ!#|7$!$#;'!sx&3Cg01g^S5!#ZB%h@S5<O2S5=O4!sQ3<Q3u!tB%4!|C3>!t6'R!#P&%1J!tR&?g01iJS5@g01igS5A!vC'O1Q5A!$7[+O1S5BO2S5CO2S5DQ2ZO2S5E!uc';Q59Q3H!ta1f1Q!u-$f0O2O4i2P1s!$0M2P123S5F!uA39!uA,S5G!uD3H!#g#2b!$1L75I!#3a45I!#3ECI!#3ELI!#3ECI!#3E5Q36!#97%5:Q3KQ52Q53f0!y50!#6m85:!#6m5!zOE!z?$f0O1Q5>Q!v\J!vY5!t$=1!t$PS5J!wJDJ!wJ8!#6r%k2Q39!~c%1!}W$<O1S5K!$4x,<!s:&L!$,r$5MQ3!zz$N!sZ%5KQ5N!vZG5>!u:<O!yr6O!uNDO!uN6S5Pf0!tb%g01lS!$TU-3HC0Q39g01n0S5QQ!$Ts-Q39O3S5RQ14!$1b$5Sf7O3O!zb$!sO1<O3S5T!uh,!ut%!#_#&Q5L!#u'$5L!vY$!sr$U!ti%V!sL$!vt$3=Q2T!sD&WO3!s?+g01nKS5X!w:$Q5X!sI&Y!sI-Q1g!sD%1g!sD$!$9C'1HQ3@O1Q1HQ1I!s_&ZO1S5[O3S5\!vA'O2S5]O2S5^!x/&TQ5^Q!vV%!s1$!uP%5]!s:%!s1%4MQ3<g01o^Q5T!vC$<O1f:O3O2!yA,3=Q2mO3S5_!s:1nO3S5`!s7-pO3S5aO2S5b!sf%5_Q5bQ3?f0Q5_!#a&&m!#D9%3|Q1Kf0Q!$5d$!#E+$S5c!#MF;!#>O2!#LQ%!#>T+!#g=[!#=7%mO2S5d!#=4'!s^?5dg0209S5e!sc&3>O2S5f!#JH'!#=j:!yg,2mO2Q1KQ2m!ux&f0!#<X@Q3=!#`&$!#Y+'5b!w'$`Q5a!w'&`!w''nQ!vh~!vhDnO2S5g!vhIgQ5eQ!vXQn!vX&n!vX]a!#hP+!vG~!vGDpO2S5h!vGIh!vGUp!vG&p!vG[!#M',211000!s'$!sF$C!sF=i2Q1o!sx$QQ3?Q3Eg020`S5iQ3<f<!zr$MQ3BQ5Mf;Q5Mf0i2R2X!s}%R!wf$3BQ4_Q5Mf2!#k$$!sA,!t@000!s3&O3i2S2A!sN%S!#[b8aQ3<!#C?'2!#9[,Q2E!vR-Tf!$\c'!s2%!vZ&!$D{+1YQ1If1O1!$D}%O1!t<7f2!t;,f2!t:+42Q!$D}3f2!t@-2!t@+S5jQ!#@?@S!tZ&2!#ER$k!#F-%l!#DY28f2!$DQ+Q!#G>4f2!#G=:!#=r9!#?@'!v/$!tG%3S5m!#A=A!t~'3!vZ'2S5n!t{53!$FN,5o!t~73!t~RS5p!$E|+5oQ1GO4!#?l'2wQ5m!x375pf3!#?p-S5qO2f6Q42Q5jQ5qf1Q4Y!ut&2Q4[Q5mQ5lO2Q5nQ!#kC$!yG/4!yG+!xD@!$ND+!v/,6!v//r!v/76!x/S6O!$K72f6!to+S5s!x8@f!#NA38f7!tr/t!tr77!w{Tu!w{-t!$LF$5v!w~0sO1S5w!x%6uf7!x%/f!ua15!ua-xQ42Q2f!t9-rQ5<O4S5y!vD'!v,+!t]/!sJ%zQ!t`,S5{Q!t[8zf7O4S5|!sM'}O2g022IQ5yf6Q3\g023\S5~!wL'!$,z%5{Q5}Q5s!#_R%5vO2i2T2_HpB012TQ5wQ4_Q5|f0!#zX$i2U1C!sB$UO4O!#w`$S!#pn&5x!#TQ$2fQ2af6!#4K,6O2S60!u^1af7!sH,S61!u\$S6!#it&63!u_861!w<,S64O2Q5QQ!t%%!$Y9,f6O1Q2jO3S65!s>5mO3S66!s>5nO3S67!s;2pO3S68!#F}$!#6S/1H!{8+S69!#6[$69!$mS%Q11Q68!#7w,!sS$7!y&,6:O!#ns'af8!v$/;!xr,!$RL,f8Q2_!w}$32!#3`+!zf&!t<%6:g024oS6<!vS3;g026IS6=!s9-O2f8O5!sm47Q!se51Q!s`/1O2f7!s`'!sZ$5Q3;g027`S6>!u[&2E!#7c,Xf8!$Z?%O!#K<$!|9+d!s@%e!s;&!$h''292S6?f8!#:T$FQ!s2%!$^Q&]O1S6@O1S6AO2O2S6B!sd2:FS6C!sd%S6D!sg$C!tR0!x;4i!t:'K!s2&!x7-!#<3%<!sw'!#=b'|!s;&!$_j,O!$Yw%6FO2Q2~!#5Y/l!sR%!z=$G!u$2;]S6!y:$8!se%I!yg&IQ1LQ1P!t0$_!tM%J!u45Y!s`-K!s`&K!$tv&6LQ11Q37Q6>!sJ%!ta,!#?e%!{`%M!sz02<!#@4,!s2$Q!tH%S6NQ!#9T$6;f!$Cy&!$^D+f0!{I+OO1S6P!{L,9!{L/Q!{L,38f1!#>{,1GO4S6R!#7''6O!zQ6Q!zQ0QO2f1!zQ'O!#Qc&6S!s1'!s$1i2V2X!#bS$!$VJ%Q66!{%%=1S6T!{%5g02>DS6U!x/%!#<N%!z4+!yx0!$n2$!s=$!y>82iO1S6V!y4-!xz%!wl,T!wl&!u55!u%/!s>/!$2D%3Q42Q63Q64Q5sQ4_Q62f1!#F\,UQ5wf5f1O!$,'$T!#7h0!$%',1!$%'&!$&534O4i2W3BPK!s_$Wi2X4RST!t-%X!s+$5Q3!$-d$!#^x$W!s+$Xi2Y3_H!#HO$Yi2Z4FPO!sj%Z!$1c'1100!$1c5!t{%!sL?2120i2[3Hor!sS$[i2\3PPf!s3$\!$2k>2120Q!#`MM!$,~$!#_LM6W!#]846W!#]8B!s\%!#]81eQ5:!$5Q-]2PN!uX$]Q35!#vl0!#dL,!uA=2Sf!#GH$!uHRX!#eEB6X!#eE10121Q5EQ2G!$2,$f0O2S6Y!tp$GQ5Ef0O3S6ZQ2GQ6Z!u4Ff2Q5FQ!#h`2!u#<[!u#D[!u#0i2^3ER!$5{$^f!#xU&5EQ3wO3S6\Q42!tp>5F!tW<]!tWD]!tW$S6^!sK'G!#{L&I!vg&TQ3J!~:$^f0Q2!$:V04a!tq$!s7+f!$^r$S6!$6#%f1!s6&`!$,;'6aQ11Q6`!sG&0!sG$O!$:J&4f!sW&b!#5~&b!t',3!t;%6_!ss'g02?Y!$gp%!#SL-!#{30!~T%LS6c!u5&6a!$:3-S6df0Q5DQ2Zf2!uB-Q5D!tZ&e!s7&2Z!s7&fO2S6g!u>$eQ6fQ3Gf0!s1&6cQ!sv%?Q5C!sv2?!se&!$=r%Q5C!s7&i!#7>%hQ6i!ss&!s1$4!%+Z'J!#;$%!%2@$FQ!#qf0BO2S6kQ4`O2S6lQ!$$$14x!vV%4y!wI'mQ4|!sC'}!tR&n!w7'n!tB%f3f2O3S6o!w1+@:!w1?i2_1!$;u$_!s+$H!tU&6m!w,$_!s+$Hf0!uB%f!$:,'Q42Q!u2$!u,35@!$$X%6p!y{&F!$%M$!u<'q!$n\$!sI$r!s[,!$%q$6s!uN&t!uN't!$I`$2!yS-@Z!ySD!uC2q!uC2!wN2f1O3S6u!uP'\!%+]$!||+1!$IO&!#5c$0Q2XO2O!|2%i2`!sL%!t?$`f7Q2Xf0!$FO'!#y@%X!sY&S6v!v3%!#rt$6v!{A%p-0f0g02A:S6wQ3Yn01127!#4^&!t$$Gg02AWS6xQ3w!t-$6w!~<$w!vg%y!#8;&a2E!wh%!$o&$FQ4`e!#<|$b2E!~x%bi2c2E!#=r$c!#;;10!#;;1^!s~%!sR$!sx%^!sX=S6z!s[/!#On$d2NR!s_$d!#?'%!$AL&5E!$/L$6{!#5~/2aQ3!#D//|!$Y~$6}!#5f>|!#7?,!sr$1Q6jQ6lQ6}f0!s1&11!zp&!s:%k!$DI%6}Q!#5u'4eQ4hQ4g!$I?+3!$CA%b!#x]'4i!#4cF~!s{&4e!#4c/70!#4c':O3S7!#QD&!#4f%KO3S72Q4kO2S73Q2hQ!s4$!xU$Q72Q6~Q!sh%?Q5C!zt$74!sh-?!sh&5!#4X,!s7$6O2S77!sv$5Q76!sv&5!}r,4{Q50Q4~Q2wQ6oO1!ub&51!ub>!$3T&78!sn&4{!$3T/79!#3='!tx$:!t'$jO1S7;!zz'f?!#EL$212c!z%-cf0O1Q76!#3c26p!wU%1K!$z~%7!$`+&7=Q1K!${%/6s!us&>!uC&7>Q1Kf2f3!#3Q,B3!#3QC!u]+?!t\&7=!u]1@Q6uQ1KQ5B!#3^/O2S7A!$_rD!#lG3!$Aa-!$^K1!$Aq%b!$AL-!$AX0S7B!sT,!sd,v!$Atc!$An'6@!uQ%CQ3p!$^Y+!s<'D!$A\J!t:?7DQ5eQ7C!sr356!$@BJ!s+$!$\U,6rQ7<f!~~&!s++!$[j0>S7Ef0Q6w!#8l3@f5O5S7F!t6$!#np;!s+$b!{'-b!#nu>!#6Z1^f0O1S7G!$RT84lQ6w!ts$a!$RK$!#9S'3wO!$R,%7H!|b&9!#_h$!#7Y,!$Rg+n!#9o%!#Kg&!#9t+Q3YQ6w!#9o6Q6x!$xv$6Q6wQ!#9`&!t,%S7I!t0,!$[<:f2O1!s[$!#P'%!sa%!v;IO2i2e2R!$C0$ei2f2R!sf%f!#:W>012Ci2g2R!#;'$g!sRCQ3JQ5iQ39f5f4O!t;%T!#:M&!v2&1020101f0!uC&!to%7Q!#MZJQ1G!#M[U7J!#J%B7J!#KZ/e!$G|,0O6i2h2P!u\%hO!$QZ<!u/@5U!u/-2!$9O05[!#n0$5C!$cn%!#N/6!uaJK!#R`47K!#R`B!s\%!$7fG7K!vjDK!$D,7e!vV<2c!u&52c!$U2Cc!u&L2c!$U2Cc!u&9i2i3PP!zj%iQ2^!#Uh-j2A!#Uh$jO4!s$'!$d^1k2N!$]l$k!sG+11Q2sQ4KO2S7L!#l-&e!$}g%S7MQ7L!sJ+Q7Mf0!s1&11!$tQ$!s:%!s1%11!$tZ%!sN%!s1$11!$k/%!s:$!s1$g02BSS7N!$b=-pO2g02C3S7OQ2qQ2wQ2qO1S7PO2Q!s9%7P!s}&qQ7N!vG,@!sG&xQ2y!s1-!sR&x!$lN/6w!$lN&f0f5O1i2l2C!#4$$li2m2C!#3`$m!#3`5!s-%!#3`&2}eQ2}f7!#7%$!$`8&4F!v'&!s1$11Q29Q4E!tX&!s1$11Q30Q4D!s:%!s1%11Q1nQ4C!sb&!s1$11Q45Q4B!vS&!s1%N!%Mk'7QQ7OQ31Q34O2S7R!s4+!s~&1Q2DQ2FQ33!z+$g!u+$6S7Sg02CSS7!w=%Q2_Q32O3Q2e!#ay%!$&w$N!#:T$UQ34f3!uX%A!t`$;Q4@!t`&!s1%N!$G427V!tY$5Q36O2S7W!s4+!tg&5!sw'!|y$4=Q4>!sw&!s1$!#[k$6YQ!#[T'7MpB112^S7Xf1Q6\!#U%+DQ2Zf1O3Q6gQ!#Kh0Q3G!uv'IQ!uj$DeS7YQ3I!$<a&g02F8Q39!s%$\Q5~Q5ZO2O3S7ZQ3\!#fp$GOS7[!$:l$7\O2S7]Q7T!%Dc$!vT$O6Q2ef5!vV%i2n2RK!tM$n!#9V$S7^Q6{!#K{0w!#K{5w!#K{'6~Q70Q71Q!#JA;Q74Q!#If678Q79Q7:Q!#HP':fl!#HP@7?Q!#F`$!#FKc!#Ek2u!#F;0f2Q7B!#E|g2oO2S7_Q3p!#Ds5!#EgWCQ5eQ7_!#EgbQ7EQ!#Du&i2o!%=/$8!s6$oi2p!s6%!#A\$!%?8$!$4%$!#E1e!#E-8!%6-0Q2RQ2VQ2W!$1{%!$vi<10!%6;Q!t%,4!t%<!$jo,7`!$nEC!sx,5!sx=!$\X7!s`,6!s`;S7a!#?^Ca!#?^La!#?^CaQ!%6eLQ!v<A!tg%!un@7!un=b!unDb!un<S7c!uq4b!uqDb!uq>Q!sx5!uA28!uA=!$o|-S7e!tL9!$p#6Q!sS:!tI29!z6=!#\y+!#Ng&f9!#Nf%!#O/'i2q3RK2!s3$qi2r3RK1!s3$ri2s3PG!s@%si2t3PG!s@%ti2u3PG!%Rj$ui2v4EBUF!s4$vi2w3PO!#\U$wi2x4PERR!s4$x!#PA$!~J:Q!%+0$!va9f!~NV7f!~$0g!zj@f!#Ii5f!zADf!zA>h!zA4f!xv0i!xv9f!w{-S7j!sv,k!s1,l!}@5gQ7lQ7hQ7kQ7iQ7jQ!#T4'A!y6%pB!#T4'q!s+$!#yo$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!#Td'!x$<K!x$=m!x$Wm!x$0n!x$@m!x$6m!x$Dm!x$>o!x$4m!x$0p!x$9m!x$0q!sv,r!s1,s!x$5nQ7sQ7oQ7rQ7pQ7qQ!#Wp%!wlX!$%I:S7tfofnfSfRfKfJfCfBf2O9pB!#X[X!sR$e!s+$!#XMC!s+$!#XGFeQ3JQ7Y!#O0&Q39Q7ZQ7]Q5Q!#OG$Q39!$13%!$:f&5W!$;:$7u!s:1mO3S7v!s:1nO3S7w!s7-pO3S7x!wS%!zC$!$2g&5[O2Q1KQ5[!$5i,7x!$2R+!#Vj$3S7yO1Q!%G}&!x>&!sQ%7y!$1x42e!$1x-2eO2S7zQ39O5S7{!sj4wQ!s;'!s5$uQ3;Q6>!#IS%|!$9f2Y!$9b8!sU$!$9c3Q6?!sn&}O2Q1FQ7}Q!$9N%7~!sO1C!sO%80O2S8!s<$80!$9I=!sT&!s?$KQ82!$9I35UO2S83!s7'|Q5UQ!$9/7!u0&mO3S84!tb1HQ5ZO1S85!t4&5Q!$8o8!sL%6!sL&6!$8k&8!#^h$7Q!vd$11Q!$8U$!$82'2ef!$82%!$7p+eQ!$7DA2eQ7z!$77588!~O,!s$/!|U$!$71&7v!xK$!$cj%89!xK26U!v'&!$7+%!wj+!wW+!$7$+!vy3!$6t-!vf%!uu+!t6$!tn5!th/!s>/!$6p&O6S8:i2y3N!#PK%!%jG$!#b{A!#5$-!~i'1!$5-9!sL$hf0O1Q36!tE%Q4!#8C$:Q49!#TE%!s1$!#8W$48!s:&!s1$11Q46Q47!#TS%6Q47g02HYS8!&0^$Q39p,4HC0wQ5QQ!&=~%Q39O2S8<!w9$?Q1@!wR&=!&<e/8>Q5QQ5RQ5SQ!$|l1p+02;!$^2;57Q!$x\4p+01K!$x_5!#N%$!#N5/O4O3O3!#^8$!u$+<O2S8?!y>'!u'%<O1Q8=O3S8@Q11g02J6Q39!sR&A!sR':!s%U<Q1;O2S8BQ!&@x'!s'f!tQO8BQ22O2!s'G!t0,!s:71;O2O2g02KHS8C!vR&!#5?$!|o%!$nj%VQ!$np+!#6d$U!}:&9Q2EQ3<Q39!~s+!sK'g02L]S8D!s}&D!s}-19Q22g02N4S8E!sF&E!sF-5\!#5T&y!$n[%yQ5Z!}&$!}Z2S8FO2S8GO2S8HO2S8I!~8$?Q8!#c9%!s1%11Q8@Q8G!s:&!s1$11Q8AQ8!#a+%!s1&!#<b,<g02ON!#\V&<Q7Zf1O5g02PfQ1;Q7[!u/%7\Q7\g02Q!uW%Q7]O6f>O6i2z3_H!#bq$zi2{!$nC&{!$@[>!#>d'Y!sLH!$AO=S8J!#3J,zi2|3OL!tP%|!#3}>!tPmi2}2PG!tS$}!sR$]!#B0'12P!$E>5P!sL$!#Cg%!#5qGj!sxH!#DU%!ulCi2~3_H!vA%~!usHz!x9~!x9-!ug'212k!sR$If0O1!%WM%2FQ2|Q7SQ!#g='PQ27!#g=$7Q!%Ly'3!%Ly%6!sg,!vVDJ!#bM$P!#kK:!$Jl+l!s+$!#k?K!#:g%!#k?~!#k?,QQ!#k%3!#j<FVQ!#iwb7Xf1Q!#gon!$#p37tflfk!#L9~!#L9h8!#eZ$!#AV~!#AViQ!#AQ78<Q!#A#A8!#A#TH!%:`J!#A#%8IQ!#7z0!s+$!#7s~!#7s,!tF$!#7m~!#7mk!s+$!#7f~!#7f_i302N6pB0130!ulH!#W~%!ulH!uFx!t@5f0O4i314RESTpB2131Q2N!&#i-5g02R`!|20!&#I$!$-V$!&bW%!#Wf$!%y}<15!#^nU15!%^6I15!#^k415!#^kB!s\%!#mxG15!#k,B15Q!#mxL!s6,eQ16ei323Pd3!wE$2!ye$2i333Pd!s3%3!#7@Bi343Pd1!sS$4!sS?2!sS$53RLF!t;$5i362N2!s2$6!s+/i372N1!s2$7i383Hfl!s3$8i393LBS!t9$9i3:2W!s2%:!trE;3RS!sS%;!zs2!sS6<3RLA!sS$<!sSE=2WB!sR$=!sRE>3HSZ!sS$>!sSE?3TIE!sS$?!sSE@3RAO!sS$@!sSEA3RAI!sS$A!sS?2120i3B1V!sQ$Bi3C2XX!s2$Ci3D1D!s1$D!wBC!y%EE1K!sq$Ei3F1H!s1$F!s\EG1P!sQ$Gi3H2H!xJ%H!s]A3Fi3I2P!s^%Io").
Qed.
End PathProofG4.
