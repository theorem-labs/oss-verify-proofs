(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 427 of its 695 lines of code are new or changed and 437 lines of the source are left out. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DeflGzTrl DeflTop3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzW Require DeflGzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model DA_Stmt Hf_safe Rl_safe Br_pat Br_cf_s5 Br_cf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Br_path () := KReplay.lz_vm "#$GYI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C47Corelib4Init5Logic6eq_indC!tF_3GzW9DeflGzHdr;gzhdr_chainI!tA72eq00!t?n8!t?%stK!t<;1!t<n>!uU-_stC:!t$^4GzDA7Br_path;Path!sh$G44P2g4!v[83and!v\b1Z=RefDeflSafeI42ST!z5`!u<$6!u<%5PATG4!tob!v5%DA_Stmt;defl!v?$g4!umb7!|+&<!|#'core!vio12DC!w|29Datatypes4prod00!sF,7Numbers7BinNums1Z!xGd5ZProg3blk!tU<6option!yZq22KV!vgrDI!svpSV00!sxjateRel3dwf!syl!uk'X00!#3Wx:P2g4_factsC56Stdlib6ZArith6BinInt1Z2leK!z[?!#6D`!#:;1;cs_avail_in!s~o7ds_strm!u\>t!sB<3pow!uy@2!sD=8positive!sKI3!sKG!w8p<!w8+out!t#aP<Zg_!#7>'8din_tieg!t|pds_hash_size!t#o9ds_w_bits!t}slookahead!|6p!{6%start!u}u!v{s>ds_lit_buf!t%$!#4zw5Hfl5b!#9eo6sv_n!#47p:cs_next!#56d!ty18sv_inlen!#4t<ad!zAc6ZIface7arr_le!v6p8cs_inp!#41b!tq'3arr!spi;arr_of_lis!tjj7zlength!sti?!wS&!trj!#@\05df_lf!#;B?3!xto=ds_last_flush!uAp7df_pend!#5-rpending!#<+d!#3-1!t%,!~0=mul!#Tl78!#Tl$_r!#K<<bool!#UR3!sF,3or!#6Ib!#Mm&Ad!uM-Check!uG=ltb!|rjZ_BLOCKK!#N5@1!t<i>Z_STREAM_ERROR!vt<4andb!ut=eqb!yYo9ds_statu!#@apFINISH_STATE!u`=neg!x9j8Z_!tA%!zNj:err_return!#8piZ_BUF!xi&!sx`P;Z!#Gf+7dc!#4_e!sy4body!syn3ole!#`]8or00!{R<6of_nat!yV<6!#;i%!t$73no!s_=3f!#;Ic;!{U'afe5fp_ok!#9&oset!#;&l9!t%&Lz=!su$!#9&'!s}_!#_O0body!#_Oh!vw/8rank_errK!#:A@2!#hm;sy!#T|<6ltb_ge!sF34Znat5Nat2Z9is_nonne!#<M<>pow_po!sN'!{L84True!{N>:pow!sf&!u_=list01I4!sj&9micromega:ZM!s1';!t#%!w;$!#ad-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr02!stD3Op2!tg8!sp21K!vbA!sF=!#fs&2!wk<8B!uI&C!z\@CZ!sT$Checker_sound!~7B1!sxA=!sx0C!zp<4f!#tUb!#JG29df!#Am%!#s?73a!z5%!#;992!#6xd!#pB%8PATG4_st!~'@!y6F3!z$I1!#4s;8eqb_spec!}c<7reflect!#yD99False_ind!x7+4Bool!s'$>andb_f!sH%ff!vx<1!#6?A!|_7!#6?:!}3E5Psatz06!sOK2!tl<3nat!sEC1!u2N1!x~@!#4$E5!xW<7eqb_neq!#`/x8P2g4_slf!#4>C!#NUi4Z_OK!#P{=e!#RAj4RANK!vSy7!#qX$p!#59i!#}q$@ST_!#D]0!}'75proj!#n&o7ds_wrap!t==!#;\I5!w3y>!#Fj,!#Imc!#M=/8ole_strm!$1@n5cstrm!$&4n=blocks!#Iet7!$0Z%!ydo8ds_level!s{o!#pg%ategy!t{pcs_adler!s{o9ds_gzhea!#<F6=andb_true_iff!#MA<eqb_eq!#Ma=eb_!#U:95False00!#=J7!#M1$1!t#Agt!#HGE7!u3?_d!#?~36Specif7sum!#cm%!~#m7ole_e!#msb!~z7e!#82o2:OUTLE!$%'$!#;+aBoundFw3fwT!tqp@DC_!#W\l!t+35!uw$!syp8dx_core2!#3xrbi_vali!#n[{buf!v#p;!ys%trans!#n@;!sD%!|6mAfwT!yFo!t'0?!$=S-_eq".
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
Lemma gzhdr_st_eq : forall s, gzhdr_st s = DeflGzHdr.gzhdr_st s.
Proof. ltac2:(KReplay.run1z (kr_t_Br_path ()) [] "##$Cp%1p'2g0000S10g001LQ!s-%hf0O1!s2%3?Q10f!s0$YS11f1O1O3i201dpB0120g004mQ10Q11f0O1O2!s/&g005G!s8$6i211s!sT$1o").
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
      split; [intros _ _; exact (huff_safe_intro c0 X flush PRE M1 WS HSZ)|].
      split; [intros _ SR; exfalso; unfold Z_HUFFMAN_ONLY, Z_RLE in *; lia|].
      split; [intros _ N; contradiction| intros _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. split; [intros BD; exact (rle_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM2 M2) as (L0 & NH & SR).
      split; [intros C; contradiction|].
      split; [intros _ SH; contradiction|].
      split; [intros _ _; exact (rle_safe_intro c0 X flush PRE M2 WS HSZ)|].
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
    ltac2:(KReplay.run1z (kr_t_Br_path ()) [] "#'$?p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g006aS10p,2s0O1f0Q!s2+g008<S1!s-$WS12p,2c!sB%!sG%3S13g009gS14!sY,;8p,3inpp,5flushg00<N!s\&!s8%O2S15!sW%4S16f0Q13Q!si+f1!s5$1g00=bS17!tD,O2S18g003?S19g00?2S1:Q!s%$g00?RS1;Q1;O2!s'$S1<Q!sD'!sG%@0S1=g00A9S1>Q1=O1O2Q!s0@O2S1?g00A[S1@!tm&Q!s0+O3S1AQ!u6%8Q1Af1!s-$1g00BkS1B!v1,D;!u;1C!s\&!sI'!s[%EMS1D!s[,F`S1E!sG+CQ16pB1000f0Q!sM+Q!sH/g00H2!s5$fCO2Q1!s}&ISS1Fg00IoS1Gg00JMS1Hg00KeS1I!uA'1S1JO2g00M9S1KQ1Jg00MUS1Lg00N2S1Mg00NPS1Ng00O5S1O!sZ%PQ!s@$OZS1QQ!s%,!sD&RO1S1SO1S1TO1S1UO2S1V!vt%W!tm%Q1FQ!tc$P?S1XQ!t^0YO2Q1KQ1YQ1VO2S1ZO2S1[!uJ%QX!yz'!vp&\!ss$9Q1;g00Rm!v3+MQ1N!s%O!u0&]O1S1^O1!s4%_!s/%!s$,S1`O1S1aO1S1bO3S1c!tM/TFS1d!tP/!uy$eO3S1f!um2U\S1g!uj'!ue%!s5'Q!vI'h!sZ2W5S1i!sZ1i!sZ3j!t^/XM!sE+!t{$k!s@+YcS1l!tx/!uM$mO3S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1tO2S1u!y{&WQ1u!{7&!s1%1Q1[Q1t!s:&!s1%1Q1\Q1s!s:&!s1%1Q1cQ1r!s:&!s1%1Q1fQ1q!s:&!s1%1Q1hQ1p!s:&!s1%1Q1jQ1o!s:&!s1%1Q1kQ1n!s:&kQ1ng00[>!v[+!#4--vQ1F!s6'!uq$Q!xn/wO1S1xO2!{y$\Z!}t,fRO3!wP+]nS1y!zs1zO2S1{g00_E!s[-SO3!w:+`[S1|Q1zQ1JO2S1}g00a8S1~!sD%bFS20!s`$O1O2O3g001LS21g00c[S22Q!sD+Q22!sz%Q1}Q!se$f0O2O3i201apB0120f0g00deS23!|<%O1p,3HINO6!s`2Q!sH,O2S24O3Q21!s>$4!sM$!sS&f0O3i211z!t,$1!t,$f7Q1;!sc&2S25g00gE!ss+!t7-25!uD$h[!v1%X!yS&Fg00inS26!wE-27g00jLS28!{M-FQ!s5+Q!wa%S29g00kf!sw%Y!sw'!wb%m;S2:!se+S2;!sC/nVS2<!sC-=!s@$|Q!sX+Q!sE0>g00omS2?Q!|<1]O1S2@!tY%AO2S2B!tR%2;Q2B!zD%!s1&1Q2=Q2!#8{%!s1%!w#%!sw-;!uZ$>Q2?f0Q!s}%!w-'Q1mf?O6!sG+Q1m!sH$S2CO2g010JS2D!#;'$00S2E!#;G$2Fg010hS2GQ!s1$1HS2HQ2Hg011eS2!zu'g013>S2Jg013[S2K!|4-2LO2Q2J!|6,GO2S2MO2S2Ng014iS2OQ!t=$!sr$g015IS2PO4S2QQ!tE'6^S2Rg017<S2Sg017YS2T!tJ,8oS2UO2S2Vg01:HS2WQ2S!#>z+1:fS2XO2S2YO1S2ZO2S2[g01<5S2\!sl$Q2PO2S2]!t?%Q2SQ1Y!tx&^Q!sJ&g01=GS2_O2S2`Q1:!u'$>Q1;O1!ts%>Y!sN$!ur,!sE%Q2Ff0Q!u['f2f0O4g01?lS2af1!sT,i221ri232rcn10112200021012300S2bi241xi252s2n2001124000120125122S2cn010!s#$2!x2%d!s73e!s701Q2FQ11g01A?S2ff!#?B'2g!s=%BNS2h!}4&!w5+!#;V&!#5B$wO1S2iO1S2j!},%kO3S2lQ!s^:Q!#;j&R!sT%m!s,%nO3!sX@!sN%O1S2o!#5\&!t_;Q!sY'!tc$p!#<`/2qO3S2r!|{%sO2S2t!#9s&!#;d${!}z$}g01Bhg01CH!#4F/uO1S2v!sd%w!sY&2rg01ChS2x!te%!{M+2@O3S2yO1S2zO2S2{Q19Q2Ff1!xx+g01DAS2|!s4%Q2]O3Q27O4S2}O3!#C,$Q2xQ2{O1S2~Q!#;X%1Q29!tJ'=!~'$<!u~2a!ub$30!tw$3!uO%n!s+$!#6E$!{?$3S32!t`&2!t`+Q!t[,`O3Q26!xN%33O4S34!tc/32O1S35!tT$!up&!tW/!t-$6O1S37!y`%D^S38g01EoS39!|42S3:O1S3;!wK'FQ1GQ2Tg01GJS3<Q!sE%=O1S3>!#@:$3>!#Bs0!xh%T!xZ03?!uv%@!tr$ff3Q3=!#8+%!u}%XQ1IQ!s}%AO1S3B!u,&C!v5&4!v5,39Q3=!v,$OO1O2S3DQ1GO4S3E!v20CO1S3Fg01HaS3G!#L/0f4Q3=O4!sT%O2!s$%!sb&36!vC%J7!v84H!t[5!wj,\Q3:Q2_O2S3IO3Q!wm%J!ta0HO1S3KQ!t\7:!t\,!s-3!tn1!s6,i261ppB0126Q2DQ2Gg01KKS3LQ2G!tw$GQ3LQ2HQ2Hf0Q!#8G$M!#?6$71b!s_$7g01KkS3MQ2GQ2JQ1x!ue/NQ3L!wc$!x{%!sx$2Jf1f0O2Q3LO3Q1Ff1f!xG$O!u]&1Ff0f1O2!sU,2!s5$3L!v$'S3PQ3O!sF,3f2!sF0g01LG!t3%f0n20!#5z&12!s-%0i281y!u5$8!s+$4S3Q!tu&3PpB1!s>$1!s>$Rf0!uJ-g01LgQ2uO1S3S!{@'vO2S3Tg01MLQ1PQ1UO2S3UQ1KQ1GQ1P!#@6$1G!s?$!s<'V!wS'!uH'V!sK'PO2S3Wg01N4S3Xg01NP!s|%f1O3pB!u5%92H!#CU$9S3YQ3WQ3X!sf'!t$/!sF$Zp-0!#4L$O4S3[g01OTS3\O1g01P@S3]Q!s3'`S3^Q1;f!{y$_g01Q>S3`Q1;!sE$Q\S3ag01R@S3b!s;'RkS3cg01SJS3dQ3dg01SjS3eg01TJS3fQ!sQ&Q3cQ!sG$Q!sB%nS3g!sB7f3O6S3hg01URS3i!se:V6S3j!uJ%VaS3k!x&$OO2S3lg01WDS3mg01WkS3n!sA$xO2O4g01XNS3oO7S3pO7S3qg01XnS3rQ3dO1Q3pO8g01YP!tC,eO2S3sg01Z2f0f2g004mS3t!|7%ZdS3u!ze'g01[Df0!zG%uO!v#$\0!tK$Gf1O!~$$vi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!xW$=i2>4__p!s4%>!xB%Q11f1!|?$!#F|&3w!|`$!s5$!xu-=!s+$>f0Q1v!#3:'DO3i2?7__arith!tB$?i2@6__sat4!s6$@i2A!s6%5!s6$Ai2B4cstr!s4$BO3i2C2H0!s4$CO4!#3:+3N!#JM$!#3H%!#3T2Q3L!~a$!#3T$!#3O$Q!#3J%M!sf$QQ3Rf0!#E;,Q3SQ3TQ3UQ3VQ3YQ!{>'Q3[!{#$Q!{/&Q3_Q!zs&Q3a!yW7Q!zU9Q!z,9Q!z$$Q!y`&GO2S3xQ3mQ3lO4Q!yd%yQ3hO7Q!y_+yO8Q3sQ3v!xW%!xK%!xB%!x:%!x22!}q%f0O2S3z!#5Q$!s7$!}>${!x59!#Q^+2KO2S3|!s6'p,3HFLO3!x>%!x4%!x&%!wz'!wt52M!wtCQ3LO2S3}!#P]$!ww't!ww$HQ3}!sF$!x?$f0O6!t0%Q3N!s3-!sy5!#9F,eQ!#K@-\O!s2$fcO2!#P;$!s_&!yj41Q2f!tQ$Ff0Q2QQ!#G62!#F~%!sO$!#DH,!#Cs$!#CH&!sg&1!sg7Q!#CA-!#C93!#Bj-!#B\&!st&2!st8!#BR,!#BJ$37!s+$!xs$!#@h&!sh&3!sh9!#A&%!#@d&!sS&4!sS7S3~Q!#@`,3F!#>u3Q3~!#@TAQ!#@@&!sQ$!#?r+!#?j5!sH$!#?kU!#?,']fS40!wo@e!wV$S41!#;|%42!w\Le!wC-S43!wF@e!w,$S44!w01e!vlC!s_%!uw+S45O2S46O2S47O2S48!tM'9!v{32e!v{$S4:!sI';!w%82e!w%-S4<O2S4=!s4'>O2S4?!s4'@O2S4AO2S4BO2S4CO2S4DO2S4E!sH'FO2S4GO2S4HO2S4Ig01^AS4JQ2lQ2sg01^[S4K!}A%pO2O3Q40Q1WQ4Hf^Q40Q2wQ4!#7=5!#Cv&!#7@3g01_mS4L!sA$^Q1;f2O2S4Mf1!s5&3O2S4NO4!#7fC!#7O=g01`KS4O!t3$lQ!#>Z%!#\4%2O3S4Pg01`nS4Q!sC'!#hj%2S4R!#7y%!#7q+!tO:y!sH,f!sH<!#9E>4PQ3mQ!t?+O7O8!#9'Bi2D4__x!|>%Di2E4__x!#71$E!w:,!#L{%|!#Gj$f2O3Q3{Q!#9Z'2!#9S%|f2f3O2f4!}H,!s++!#9^&D!s+$Ef0Q2vQ1JQ1zf@fCO5!#9P:Q40Q42Q4F!}h$1Q2rQ2zQ41f0!s1&2DQ1;Q2q!tv&2GQ3uQ2RQ2Sf0Q2UO2Q2Z!#9U'1g01aUS4!#[='Q2XO2S4Tg01b7S4UQ!#TN1XO3S4VQ2YO2S4WQ2YQ2GQ4UQ4V!t;2Q2q!t<$S4XQ2Wf1!y/%f1Q4Vg01bZS4Y!sX0!sM$Q3u!sN&4f0O1O2i2F1F!tx$Ff0O1Q2xQ4VO1S4Z!#;^&!s`+L!#s=$!sS,i2G1ei2H1nn102127!#[b,G1012H!vp$7!s+$2!#Xh+f1!#;V+uQ2[!#;V+uQ!#=L%F!#;V+]Q!#[w2!#:m%!#=S'FQ2}O2Q2[!#=>+i2I2F4!sJ$Ii2J2E6!s2$!#Nr%!#Mc'1012!t$&!sF$CQ2~!#CG&[!#=5%!#=8$!t}%2R!sg%S4[!#O^$!#[d$2Gf!#Nw$S4\!s6&1!s6&]O2S4^!#4Z&_Q2hQ4]!sJ&0!sJ$!#P1+R!#P1$S4`!sc&a!s^'bQ4^!sL,!#P75c9!tg'c!#P::K2b!x&%Ki2L2b!#HP$!uX'4b!|4$K!s+$Lf0Q2VQ2ZQ4S!#]f,!{A$!zo'!s>13S4dQ2VO2!s^$!zn%d!ub/Q2Z!uJ&eO2f1Q4dQ4J!xr,!vj$4eQ4TQ!{Z8!{F%!sh&f!{J$!z]&3LO2S4g!{$-4ZQ!{`+!zu&!s_&hf9Q4!}|&!{f$4O1!{6/!{+71!{+2O3i2M1E!s[$M!|@+dO1g01c[!uH'L!uH,g!zi&M!t061!|67!#FX7[!#Db4!#CII1!|P8!#CIN2!sh9!#CI83!sS7S4i!#?[B4i!#CIK4i!#CIB4i!#CII0127Q40!vjFd!#BW/j!vT@d!v;6d!#BTCd!uwL2d!uwC2d!uw>S4kO2S4lO2S4mO2S4nO2f\!|$$9Q4nf=Q40Q31Q4m!#AL:g01d5Q3\g01dUg01eAS4o!s>%ejS4p!s1%fSS4qQ!s%$g01g2S4r!#d5%2Q!sU$Q!sP$!sH$r!s<%!s6%rO2O3O3g01gQO2!#B^&O3!#Rz'4L!t0%h=S4sQ1;O1f!s;&!s+1Mf2Q!sG&O4!s2;!#C/`Q!#C&%!#Bb'^!#Bb$tQ3lO3Q3mg01h[Q!#T%+mO2!s1&2@O2S4uO3!#C5U!twV!#UF$4t!t<4!#D%X3lQ3m!u@&30O2!#D1/!#V8GD!yc%!#CO%!#d{$2CO2Q3!#oV$G!#Gp$vQ11Q4vQ1Ff3!t8%!#Cp2!#Cv1f0!#{36f7f9f=!#C}@1nQ4lfCQ40Q4jQ4kQ32!#Ct%1GQ!#Ct%!#5?%!#Ct$1GO2Q2`Q!#u:2!#33%0121!#@0%34O2Q1Yf0O6i2N2A!#?V$NQ35!#?V&^Q!#h35S!#=m&w!#?V%!#o<%f2f1O3S4xO1S4y!~6'z!sF,1f0O3S4{O!sq-!#?D%|!#;U%}!s]'~Q4y!sL,!#?D5i>!tU&50!#?D8!uC$!#hS&5!#~/$;Q4~!#hS/52f0!#rE$!#g&$!#;'3^!#;'4!#:5=1!w?9!#:58!wl8S53!#7<B53!#7<K53!#7<B53!#7<9!#V8%i_S54!#pz/fy!#af7!#ai\q!#3IC!~l=!#i`84O6!#3SE!#brD27O2!#bo/Q3p!#P^F!s+$>i2O4__p!vj%OS55!vD-w!wm${f3!#vf%FQ27!#PP%f2!#h@%!#3R9>!s+$OS56f0Q3|!#hE-H!#c$%!#3W;O4Q10Q3:O1Q40!{/9!$'32!{[$!s:/O2S57Q2WQ2S!#zf02S58O!|9$57Q2SQ!#xu$!#{y'!sx&3Dg01k>S59!#;v$k`S5:O2S5;O4!sQ3=Q3r!tB%4!|43<!t6'R!#Q0%1J!tR&=g01lkS5>g01mHS5?!v='O1Q5?!$4D+O1S5@O2S5AO2S5BQ2ZO2S5C!uc';Q57Q3I!ta1f1Q!u-$f0O2O4i2P1s!$,62P123S5D!uA3:!uA,S5E!uD3F!#dJ2b!$-575G!#3R45G!#36CG!#36LG!#36CG!#365Q3!#my&58Q3LQ51Q52f0!y50!#6^858!#6^5!zOE!z?$f0O1Q5<Q!v\J!vY5!t$=1!t$PS5H!wJDH!wJ8!#6c%nTQ3:!~]%1!}W$=O1S5I!$1^,<!s:&!{K$3S5KQ3CO2S5L!sZ%5IQ5L!vZG5<!u:<M!yr6M!uNDM!uN6S5Nf0!tb%g020!$Q>/3HC0Q3:g021PS5OQ!$Q\-Q3:O3S5PQ14!$-H$5Qf7O3O5!v5$!sO0=O3S5R!uh,!ut%!#_r&Q5J!#_s$5J!vY$!sr$S!ti%T!sL$!vt$3>Q2T!sD&UO3!s?+g021kS5V!w:$Q5V!sI&W!sI-Q1g!sD%1g!sD$!$6%'1HQ3AO1Q1HQ1I!s_&XO1S5YO3S5Z!vA'O2S5[O2S5\!x/&RQ5\Q!vV%!s1$!uP%5[!s:%!s1%4KQ3=g023?Q5R!vC$=O1f:O3O2!yA,3>Q2nO3S5]!s:1oO3S5^!s7-qO3S5_O2S5`!sf%5]Q5`Q3@f0Q5]!#b0&!#J?$1Q3zQ1Kf0Q!$2J$!#Du$S5a!#>-3!#L1%!#>3+f!#J4Z!#<q%nO2S5b!#<n'!s^?5bg023ZS5c!#Iz&?O2S5d!#I}'!#=L:!yO,2nO2Q1KQ2n!u`&f!#|p$?Q3>!#`X$!#YZ'5`!vS$^Q5_!vS&^!vS'oQ!v8~!v8+oO2S5e!v8IeQ5cQ!v$Qo!v$&o!v$E_!#hN+!uo~!uo+qO2S5f!uoIf!uoUq!uo&q!uoC!#K<,211000!s'$!sF$C!sF=i2Q1o!sx$QQ3@Q3Fg024AS5gQ3=f<!yj$KQ3CQ5Kf;Q5Kf0i2R2X!s}%R!w6$3CQ4YQ5Kf2!#jN$!sA,!t@000!s3&O3i2S2A!sN%S!#[08aQ3=!#A_'2!#7{,Q2E!v:-Tf!$Wl'!s2%!vB&!$@%+1XQ1If1O1!$@'%O1!t<7f2!t;,f2!t:+40Q!$@'3f2!t@-2!t@+S5hQ!#>_@S!tZ&2!#Cr$i!#DN%j!#By29f2!$?W+Q!#E^4f2!#E]:!#<:9!#=`'!v/$!tG%3S5k!#?]A!t~'3!vZ'2S5l!t{53!$AT,5m!t~73!t~RS5n!$A&+5mQ1GO!$EX/5k!x375nf3!#>8-S5oO2f6Q40Q5hQ5of1Q4S!ut&2Q4UQ5kQ5jO2Q5lQ!#ji$!yG/4!yG+!xD@!$IJ+!v/,6!v//p!v/76!x/S6O!$F=2f6!to+S5q!x8@f!#La39f7!tr/r!tr77!w{Ts!w{-r!$GL$5t!w~0qO1S5u!x%6sf7!x%/f!ua15!ua-vQ40Q2f!t9-pQ5:O4S5w!vD'!v,+!t]/!sJ%xQ!t`,S5yQ!t[8xf7O4S5z!sM'{O2g025fQ5wf6Q3tg027:S5|!wL'!$%e%5yQ5{Q5q!#]c%5tO2i2T2_HpB012TQ5uQ4YQ5zf0!#y~$i2U1C!sB$UO4O!#w-$S!#p<&5v!#Rq$2fQ2af6!#4K,6O2S5}!u^1af7!sH,S5~!u\$S6!$D`&61!u_9~!w<,S62O2Q5OQ!t%%!$T?,f6O1Q2kO3S63!s>5nO3S64!s>5oO3S65!s;2qO3S66!#EE$!#6S/1H!{8+S67!#6[$67!$h\%Q11Q66!#7w,!sS$7!y&,68!#`O%!v$$8!v$-69!xr,!$MR,f8Q2_!w}$33!#3`+!zf&!t<%68g028NS6:!vS269f8!vS'!sX-5Q!sP4!v}/!sJ$3Q3<g029fS6;!u6&2E!#7>,Vf8!$Tx%O!#I7$!{l+d!s@%e!s;&!$bg'2;9S6<f8!#:/$FQ!s2%!$Y2&]O1S6=O1S6>O2O2S6?!sd2<NS6@!sd%S6A!sg$@!tR0!wn4i!t:'K!s2&!wj-!#;f%!t]&S6B!s;'|!s;&!$ZK,O!$TX%6CO2Q30!#54/l!sR%mO3S6D!u$2=fS6EQ1I!t2$1S6F!yB&FQ1!$Mg$MQ1_!tM%G!u45X!s`-H!s`&H!$oZ&6IQ11Q38Q6;!sJ%!ta,!#?@%!{;%J!sz02<!#?g,!s2$Q!tH%S6KQ!#9/$69f!$??&!$X}+f0!z|+LO1S6M!{#,9!{#/N!{#,39f1!#>V,1GO4S6O!#6^'6L!zA56Nf1!#Rk36P!s1'!s$1i2V2X!#`8$V!sz'4!zq$03YS6Q!zq5g02?;S6R!ww%!#;q%!y|+!yh0!$h^$!s=$!y-82iO1S6S!x|-!xj%!w\,Q!w\&!u55!u%/!s>/!$15%3Q40Q61Q62Q5qQ4YQ60f1!#F#,UQ5uf5f1O!$'t$T!#730!$#t,1!$#t&!$$~34O4i2W3BPK!s_$Wi2X4RST!t-%X!s+$5Q3=!#n/$!sZ$W!s+$Xi2Y3_H!#Gr$Yi2Z4FPO!sj%Z!$0T'1100!$0T5!t{%!sL?2120i2[3Hor!sS$[i2\3PPf!s3$\!$1\>2120Q!#^8M!$+o$!#]7M6T!#Z{46T!#Z{B!s\%!{62eQ58!$4B-]2PN!uX$]Q36!#tH0!#b7,!uA=2Sf!#Fk$!uHRU!#c0B6U!#c010121Q5CQ2G!$0v$f0O2S6!$1E&5Cf0O3S6WQ2GQ6W!u4Ff2Q5DQ!#fK2!u#<X!u#DX!u#0i2^3ER!$4l$^f!#v1&5CQ3uO3S6YQ40!tp>5D!tW<Z!tWDZ!tW$S6[!sK'H!#y$&J!vg&TQ3K!~:$[f0Q2!$9G04[!tq$!s7+f!$Yn$S6!$9>,!s6$]!$++'6^Q11Q6!$9;,u!$9;,4`!sW&_!#5~&_!t',3!t;%6\!ss'g02@Q!$bA%!#Ro-!#xg0!~T%LS6`!u5&6^!$8|-S6af0Q5BQ2Zf2!uB-Q5B!tZ&b!s7&2Z!s7&cO2S6d!u>$bQ6cQ3Hf0!s1&6`Q!sv%=Q5A!sv2=!se&e!s7'A!s7&f!#7>%eQ6f!ss&!s1$40Q!#=P%!#g3%6g!su$FQ!#oQ0@O2S6hQ4ZO2S6iQ!#}\14w!vV%4x!wI'jQ4{!sC'|!tR&k!w7'!%,Z%f3f2O3S6l!w1+A2!w1?i2_1m!w0$_!s+$H!tU&6j!w,$_!s+$Hf0!uB%f!$8v'Q40Q!u2$!u,35!#~4&6m!y{&F!$#%%6n!u?'o!$i0$0!yV+5>!sJ'p!uN&q!uN'qQ1F!$#D$!uH,R!ySD!uC2o!uC2!wN2f1O3S6r!uP'V!%#1$!||+1!$H@&!#5c$0Q2XO2O!|2%i2`!sL%!t?$`f7Q2Xf0!$E@'!#w'%X!sY&S6s!v3%!#p_$6s!{A%p-0f0g02B2S6tQ3Xn01127!#4^&!t$$Gg02BOS6uQ3u!t-$6t!~<$t!w2%v!#8;&a2E!wh%!$iY$FQ4Ze!#<|$b2E!~x%bi2c2E!#=r$c!#;;10!#;;1^!s~%!sR$!sx%^!sX=S6w!s[/!#O9$d2NR!s_$d!#?'%!$E%&5C!$,$$6x!#5~/2aQ3:!#Cw-y!$U4$6z!#5f>y!#7?,!sr$1Q6gQ6iQ6zf0!s1&11!zp&!s:%h!$C:%6zQ!#5u'4_Q4bQ4a!$H0+3!$B2%!#4k'Q4c!#4cF{!s{&4_!#4c0|!#4c':O3S6}!t8+Q5B!v-&~Q4eO2S70Q2hQ!s4$!xU$Q6~Q6{Q!sh%=Q5A!zt$71!sh-=!sh%72!#4X,!s7$3O2S74Q2hQ72Q73!sv%72!}r,4zQ4~Q4}Q2xQ6lO!$[j%Q50!ub>!$10&75!sn&4z!$10/76!#3='!tx$7!t'$gO1S78!zz'f?!#EL$212c!z%-cf0O1S79Q73!#3f26m!wX%1K!$uR$!#3Z%7:Q1K!$uR/6p!us&;!uC&7;Q1K!$Ti$S7<!#3T'Bk!#3TC!u`+=!t\&7:!u`1>Q6rQ1KQ5@!#3a/O2S7?!$0Z>1!$[16!$?:6!$?V%3!s6'Nf3!$?2-!s4/!sK,!$[s$_!sC>4M!sC3!sz,!$@0a!$@&$2pO2S7@Q3m!$@;+6=!v8%A!$?hJ!t5?7AQ5cQ7@!srIg02CKS7B!uE[6=O2S7CQ4QQ3x!#np&6S7D!$57Z!#p`D7C!t6&S7E!$5d:5!$5d0!sK96O6!$A[$!$A]H!s+$!$Q$$>!s+$O!zu36nQ7<!#?\%2!#RL$6t!|z&11Q4vf6O2f!$f6%!s+8!$^k1!s+$!$5S%f0Q6tQ1Z!#=A2Q1Yf?f4fMfzO9!u+$!$5[5!s+$b!#3V,b!#rk>!#;,1^f0O1!$Um84f!uX%12a!$Ud$!#={'3uO!$UF%7F!#52%9!#c[$!sz$!#<{%f!$V$&h!#>?%!#P7&!#>D+Q3XQ6t!#>?6Q6u!$xH$6Q6tQ!#>0&!t,%S7G!t0,!$^U:f2O1!s[$!#TS%!sa%!v8IO2i2e2R!$E4$ei2f2R!sf%f!#?#>012Ci2g2R!#?S$g!sRCQ3KQ5gQ3:f5f!$FI&T!#>u&!v2&1020101f0!uC&!to%!$;-$!#R&FQ1G!#R'U7H!#NQB7H!#P&/e!$Iz,0O6i2h2P!u\%hO!$p%$!$=1J!u/+5S!u/-2!$;b05!%B?$Q5A!$g/%!#RW6!uaJI!#W047I!#W0B!s\%!$5U3!sV%!$9y07I!vjDI!$F17e!vV<2c!u&52c!$XKCc!u&L2c!$XKCc!u&9i2i3PP!zj%iQ2^!#Z8-j2A!#Z8$j!#<_$O4O4!$gw1k2N!#7'$k!sG+11Q2tQ4IO2S7J!#oy&e!$}E%S7KQ7J!sJ+Q7Kf0!s1&11!$t/$!s:%!s1%11!$t8%!sN%!s1$11!$nH%!s:$!s1$g02CoS7L!$eV-qO2g02DOS7MQ2rQ2xQ2rO1S7NO2Q!s9%7N!s}&rQ7L!vG,@!sG&yQ2z!s1-!sR&y!$og/6t!$og&f0f5O1i2l2C!#4$$li2m2C!#3`$m!#3`5!s-%!#3`&2~eQ2~f7!#7%$!#f0$[Q4D!v'&!s1$11Q29Q4C!tX&!s1$11Q31Q4B!s:%!s1%11Q1nQ4A!sb&!s1$11Q43Q4@!vS&!s1%L!%Lg'7OQ7MQ32Q35O2S7P!s4+!s~&2Q2DQ2FQ34!z+$!$h$$6S7Qg02DoS7R!$;\$2_Q33O3Q2e!#fI%!$-j$N!#GU$SQ35f3!uX%?!t`$9Q4>!t`&!s1%L!$IG27T!tY$6Q37O2S7U!s4+!tg&6!sw'=!sw$;Q4<!sw&!s1$!#`;$6VQ!#_|'7!#^N%S7Vf1Q6Y!#YQ+BQ2Zf1O3Q6dQ!#P80Q3H!uv'JQ!uj$FBS7WQ3J!$>t&g02GVQ3:!s%$tQ5|Q5XO2O3S7XQ3t!#k@$HnS7Y!$=#$7ZO2S7[Q7R!%C\$!vT$O6Q2ef5!vV%i2n2RK!tM$n!#9V$S7\Q6x!#PK0t!#PK5t!#PK'6{Q6|Q6}Q!#Ni;Q71Q!#N6675Q76Q77Q!#Lx':fl!#Lx<Q73Q7=Q!#K,$!#JpF!#JvE!#Jp%5!s<1Nf5!#J-,!sC'!%#H$5O2!sD/O4O4!$d/2M!sY24!sY3!s41S7]!#K&e!#v@%wO1!#Jv$^!#K4+2jO2S7_!#Gh'`!#K2`_Q5cQ7^!su+a!suC!#J7E!$ctA4QQ4u!t?+b!sua!vM'!#N@$Q4QQ!$<S'S7c!#L2Y!#K]<7!#K]F8O6O8S7d!#Kb&!#KdNi2o4__x!#DO$oi2p4__x5!s4$!%Mp$!#L$9!s%&Ff4!#Uc$eQ1Kf4f5O2S7f!#L@%3!#L@0S7g!s?+2@O3S7!$'g%f6!$'M$7iQ!#{J&f6O2f:O2f!#Vc%S7j!s/%!s+>!#Ly6!#c<$p!#M,G!%Z_,Y!s@'f?f4fWfpfsp+022O=!vf$?i2q!%E,$!#I~$qi2r!s6%8!s6$!%E5%!s+$!#MZu!%>80Q2RQ2VQ2W!$>B%!%&V<10!%>EQ!t%,4!t%<!$v\,7k!$z2C!sx,5!sx=!$g07!s`,6!s`;S7l!#H2Cl!#H2Ll!#H2ClQ!%>oLQ!v<A!tg%!un@7!un=m!unDm!un<S7n!uq4m!uqDm!uq>Q!sx5!uA28!uA=o!tI-S7p!tL9o!tL6Q!sS:!tI29!z6=!#iu+!#W;&f9O!#W:$!#W['i2s3RK2!s3$si2t3RK1!s3$ti2u3PG!s@%ui2v3PG!s@%vi2w3PGO!s3$wi2x4EBUF!s4$xi2y3PO!#Cv$yi2z4PERR!s4$z!#Xm$!~J:Q!%7u$!va9q!~NV7q!~$0r!zj@q!#R=5q!zADq!zA>s!zA4q!xv0t!xv9q!w{-S7u!sv,v!s1,w!}@5rQ7wQ7sQ7vQ7tQ7uQ!#\`'A!y6%pB!#\`'s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!%_r$!%y8$!#]8'!x$<L!x$=x!x$Wx!x$0y!x$@x!x$6x!x$Dx!x$>z!x$4x!x$0{!x$9x!x$0|!sv,}!s1,~!x$5yQ7~Q7zQ7}Q7{Q7|Q!#`D%!wlX!$6E:S80fofnfSfRfKfJfCfBf2!#dY%!#a/U!sR$e!s+$!#`yC!s+$!#`sFeQ3KQ7W!#W\&Q3:Q7XQ7[Q5O!#Ws$Q3:!$=w%!$G,&5U!$GY$8!s:2nO3S82!s:1oO3S83!s7-qO3S84!wS%!zC$!$?S&5!&4A%5Y!$BU,84!$?>+!#_>$3S85O1Q!%P/&!x>&!sQ%8!$F#5!%P8%S86!sW43Q!s;'!s5$1Q3<Q6;!#Ql$87!$F?2W!$F;8!sU$!$F<3Q6!$j#%88O2Q1FQ88Q!$F#%89!sO1@!sO&:O2S8;!sR$:!$Ez=!sT&<!vK%8<!$Ez35SO2S8=!s7'|Q5SQ!$E`7!u0&mO3S8>!tb1EQ5XO1S8?!t4&?Q!$EH8!sL%@!sL&@!$ED&8AQ11Q38Q!vd$11Q!$E-$!$Dc'2ef!$A>&!$DI'eQ!$CuA2e!$Cu58B!~9,!s$/!|?$!$Co&82!xH$Q!vY&C!xH26R!v$&!$Cj%!wg+!wT+!$Cf+!vv3!$CZ-!vc%!ur,CO1Q!tn5!th/!s>/!$CV&O6S8Di2{3N!#Xa%{!}a$!#k9A!#4j-!~S'1!$Al9!sL$hf0O1Q37!tE%Q48!u+$;Q4!#\[&!s1$!#8A$46!s:&!s1$11Q44Q4!#^l%!s1$g02J9S8!&7;$Q3:p,4HC0wQ5OQ!&E8%Q3!{E$F!w9$?Q1!{['G!&Cw/8HQ5OQ5PQ5QQ!%/-1p+02;!%?4555Q!%&y4p+01J!%&|5q!s+$!%kz&4O3O3!#fB$!tt+=O2S8I!y2'!tw%=O1Q8GO3S8JQ11g02KWQ3:!sR&K!sR':!s%U<Q1;O2S8LQ!&G~'!s'f!tQO8LQ22O2!s'G!t0,!s:71;O2O2g02LjS8M!vR&MQ!$wS&!$y/'TQ!$y5+!#6U$S!}-&9Q2EQ3=Q3:!~d+!sK'g02N@S8N!s}&N!s}-19Q22g02OXS8O!sF&O!sF-5Z!#5E&y!$xx%yQ5X!|v$!}N2S8PO2S8QO2S8RO2S8S!~+$IQ8R!{P%!s1%11Q8JQ8Q!s:&!s1$11Q8KQ8P!s:&!s1%!#<@,=g02Q3!#d`&=Q7Xf1O5g02RLQ1;Q7Y!u/%7ZQ7Zg02Rj!#4>$7[O6f>O6i2|3_H!#j{$|i2}!$x`&}!$M5>!#>B'Y!sLH!$N%=S8T!#3>,|i2~3OL!tP%~!#3q>!tPmi302PGpB213!sX%]!#Af'12P!$Qp5P!sL$!#CE%!#5eGj!sxH!#D3%!ulCi313_H!vA$31!usH|!x9~!x9-!ug'212k!sR$If0O1!%bp%2FQ2}Q7QQ!#oG'PQ27!#oG$7Q!%XD'3!%XD%6!sg,!vVDJ!#jW$N!#sU:!$WF+l!s+$!#sIK!#:[%!#sI~!#sI,OQ!#s33!#rFFTQ!#r%b7Vf1Q!#oy~!#oy/9!#oIi!#mgD!#lrD!#lEf!$8q:!#ja9c!sW;7bO6O7O6!t>Z7c!sa-!#k&X!s+$o!s+$!#jrE7eQ7fQ7g!#<6'f5Q2qO3Q7h!#ji'O2!$86+7i!s2-!#jD~!#jDCofpp+01o!#jD&!#CC4!s+$!#j0o80flfk!#TY~!#TYh8D!t0$!#J4~!#J4iQ!#J/78FQ!#I]A8!#I]NG!#I]K8SQ!#@X0!s+$!#@Q~!#@Q,p!#@K~!#@Kop!#@D~!#@Dci322N6!tr$2!ulH!#`:%!xTH!uFx!t@5f0O4i334RES!zN$33Q2!&8//5g02TG!{~0!&7g$!$?>$!&r;%!#_z$!&2C<15!#g&U15!%r7I15!#g#415!#g#B!s\%!#v4G15!#sAB15Q!#v4L!s6,eQ16ei343Pd3!wE$4!ye$4i353Pd!#I+$5!#74Bi363Pd1!sS$6!sS?2!sS$73RLF!t;$7i382N2!s2$8!s+/i392N1!s2$9i3:3Hfl!s3$:i3;3LBS!t9$;i3<2W!s2%<!trE=3RS!sS%=!zs2!sS6>3RLA!sS$>!sSE?2WB!sR$?!sRE@3HSZ!sS$@!sSEA3TIE!sS$A!sSEB3RAO!sS$B!sSEC3RAI!sS$C!sS?2120i3D1V!sQ$Di3E2XX!s2$Ei3F1D!s1$F!wBC!y%EG1K!sq$Gi3H1H!s1$H!s\EI1P!sQ$Ii3J2H!xJ%J!s]A3Hi3K2P!s^%Ko").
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
