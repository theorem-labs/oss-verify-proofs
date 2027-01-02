(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 459 of its 719 lines of code are new or changed and 445 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(** * GzDAB.DAB_PathBr (from GzDAA.DAA_PathBr): deflate()'s ASan path [DAB_Stmt4.defl_pathgA4] from the invariant [P2g4]

    The plain [GzDA.Br_path] (the source's [PathProofG2] for gzio) on the ASan path's names, so that DPATH needs
    none of the plain machine stack ([GzDA.DA_Stmt] and [GzW.DeflTop3] Require the plain deflate() proofs).  The
    two paths are twins: [DAB_Stmt4.fin_pathA3] / [body_pathgA4] / [defl_pathgA4] and [DAB_Run4.blocks_pathgA4]
    are [GzW.DeflTop3.fin_path3] / [GzDA.DA_Stmt.body_pathg4] / [defl_pathg4] / [blocks_pathg4] with GzWA's
    [DAB_GzModel.put_gztrl] / [gzhdr_st], GzDAA/DAA_Model's [bd_ok] / [huff_safe] / [rle_safe] (equal to GzDA/DA_Model's by
    conversion, which [bf_g4] uses for [Hf_safe.huff_safe_intro] / [Rl_safe.rle_safe_intro]), the block_done arm
    [Z.DeflateSafe.bdone_st] for [DA_Model.bd_st], and the weaker input bound [0 <= next_in <= length inp].
    Proofs are Br_path's, renamed; [P2g4]'s preservation half ([patg4_core]) stays in Br_path. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel FlushBlockModel SendModel RefDeflFastM RefDeflFast1 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BoundFw BoundSlow BoundPat DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_GzModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require Import DAA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Stmt4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_Run4.
(* the B block functions' fe facts (blk_bonly): Required only, so that the ASan text's unqualified P names keep their meaning *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zg_defl_pathi2 Z_defl_path Zg_fast_fe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require DAB_HfFe DAB_RlFe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import Br_pat Br_cf_s5 Br_cf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Hf_safe Rl_safe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAB_PathBr () := KReplay.lz_vm "##b^I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t/f=RefDeflSafeL43RTII47Corelib4Init5Logic2eq00!s@29Datatypes6option00!uig:!ui&Blk8loop_out00C!tJ;3snd!v#e5GzDAA9DAA_Model7rl_fillK!uiC2!v3<4bool!wkg!tj38rl_tally!umyscan!w4=fstK!uhA1!zUu;rfill_stage!t+g;!|d'afe!xX'!x6=prod!{c4!{}%3an!sA07Numbers7BinNums1Z!}\i<!v,-F7lz_measC56Stdlib6ZArith6BinInt1Z2l!vDh!#4&/<ds_lookahead!t+t9MAX_MATCH!#63gFillWin!{9$5fw_wf!wMj!u&0ds_w_siz!w3yhash!t+$I!{Wr3DOK!v,i9!s|&Lz;!}V$window!}Ws8lz_keepsK!|u?2!sD=8positive03!#7uC1K!#:`z2!u5@1I!wVqblock!#>f&!uJ|3K!u+}1C!#6o7not!uE|1!#6P=t!sB<3ad!#5gt;ds_strstar!tH>mul!{]G2!ysg!#=$-FB8fb_entry!#E\v<rtally!#>-x!#Atm!t#16rl_run!#Ge9x!vGw5RTREL!xqG!{A=3eqb!z}yym_next!t't:!t'&en!}-u?ds_match_length!t/t@set!t0t!y+19rtrip_end!~VoateRel3dwf!#OMh!u&/I12SV!|/i5ZProg3blk!vwsI22KV!{3xpending!u#t15dmod!#Eut9ds_status!t%t<FINISH_STATE!x0u5OUTLE!#Z7s5cstrm!#K&u7!#>E$m!t#g>!t#&Overlay4nsym!u#t>ds_lit_bufsize!#9l<sub!#3LuDX!#4KtLF3DXX!#=UuF3BND!s|e5GzDAB8DAB_RlFe8!#8L$fe".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma PATG4_ws : forall a b, ds_wrap b = ds_wrap a -> ds_status b = ds_status a -> PATG4 a -> PATG4 b.
Proof. intros a b Ew Es [P1 P2]. constructor; rewrite ?Ew, ?Es; assumption. Qed.

Lemma trailer_st_gz : forall X, ds_wrap X = 2 -> trailer_st X = DAB_GzModel.put_gztrl X.
Proof. intros X W. unfold trailer_st. rewrite W. cbv iota zeta. apply DAB_GzModel.gztrl_chain. Qed.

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

Lemma gzhdr_st_eq : forall s, gzhdr_st s = DAB_GzModel.gzhdr_st s.
Proof.
  intros s. rewrite <- DAB_GzModel.gzhdr_chain_st. unfold gzhdr_st, DAB_GzModel.gzhdr_chain, DAB_GzModel.gz_xfl. reflexivity.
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

(** ** The B block functions' fe facts for deflate_huff and deflate_rle, from Z's
    trip invariants [RefDeflSafeL3.HTI] / [RefDeflSafeL4.RTI], as B/Zg_defl_pathi2 has them for deflate_fast from FTI:
    each FLUSH_BLOCK entry is the trip end's [fb_entry] ([htrip_end] / [rtrip_end]) or, in the tail, [DC_fb_entry] at
    [set_insert u 0]; block_start's range is [HTI_facts] / [RTI_facts].  DAA_Model's [hu_fill], [rl_fill], [rl_scan] and
    [rl_tally] are DeflateSafe's [hf_fill], [rl_fill], [rl_run] and [rl_tally] by definition (GzDA/Hf_safe, Rl_safe). *)
Section FEHR.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma hu_fill_hfB : forall s, DAA_Model.hu_fill s flush = hf_fill s flush.
  Proof. intros s. reflexivity. Qed.

  Lemma htrip_fe_of_HTI : forall s, RefDeflSafeL3.HTI c0 s0 s -> DAB_HfFe.htrip_fe s flush.
  Proof.
    intros s HI. unfold DAB_HfFe.htrip_fe, DAB_HfFe.hlit_fe. intros EN _.
    rewrite (hu_fill_hfB s) in EN |- *.
    pose proof (hfill_stage c0 s0 flush HC0 s HI) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & Hnone & _).
    pose proof (Hnone EN) as Hl1.
    pose proof (htally_stage c0 s0 _ HF1 Hl1) as [TR _]. cbv zeta in TR.
    rewrite (Hf_safe.hf_tally_lit _) in TR.
    destruct (htrip_end c0 s0 HC0 _ _ HF1 Hl1 TR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE7 & _).
    exact FE7.
  Qed.

  Lemma hloop_fe_of_HTI : forall fuel s, RefDeflSafeL3.HTI c0 s0 s -> DAB_HfFe.hloop_fe fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HI; [exact I|].
    rewrite DAB_HfFe.hloop_fe_S. split; [exact (htrip_fe_of_HTI s HI)|].
    destruct (huff_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. rewrite (Hf_safe.hf_body_huff s flush) in HC.
    destruct (snd (deflate_huff_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.

  (** the tail's FLUSH_BLOCK at [set_insert u 0] (insert = 0 before it, as the model has it) *)
  Lemma tail_fe1_of_DC : forall u, DC c0 u -> ds_pending u = 0 -> dmode u <> 0 -> 512 <= ds_w_size u ->
    0 <= ds_strstart u -> DAB_HfFe.htail_fe1 u flush.
  Proof.
    intros u HDC Hp Hm Sw Hstr. pose proof HDC as [[D X] V].
    destruct (RefDeflSafeL2.DD_set_insert u 0 D X ltac:(lia) ltac:(lia)) as [Dst Xst].
    assert (DCst : DC c0 (set_insert u 0)).
    { split; [split; [exact Dst| exact Xst]|]. apply (SV_strm c0 u); [reflexivity| exact V]. }
    assert (Hmst : dmode (set_insert u 0) <> 0) by (change (dmode (set_insert u 0)) with (dmode u); exact Hm).
    unfold DAB_HfFe.htail_fe1. split.
    - intros _. exact (DC_fb_entry c0 (set_insert u 0) 1 HC0w DCst Hp Hmst ltac:(lia)).
    - intros _ _. exact (DC_fb_entry c0 (set_insert u 0) 0 HC0w DCst Hp Hmst ltac:(lia)).
  Qed.

  Lemma htail_fe_of_HTI : forall fuel s, RefDeflSafeL3.HTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> DAB_HfFe.htail_fe flush fuel s.
  Proof.
    intros fuel s HI Hmz. unfold DAB_HfFe.htail_fe.
    destruct (huff_loop c0 s0 flush HC0 FB_CALL_ok fuel s HI Hmz) as [_ HR].
    destruct (snd (deflate_huff_loop fuel s flush)); [exact I|]. destruct HR as [HF1 _].
    pose proof HF1 as (HDC & _ & Hp & Hm & _).
    pose proof (HTI_facts c0 s0 _ HF1) as (_ & _ & _ & Sw & _ & _ & _ & _ & _ & _ & Hstr & _).
    apply (tail_fe1_of_DC _ HDC Hp ltac:(rewrite Hm; discriminate) ltac:(lia) Hstr).
  Qed.

  Lemma huff_fe_of_HTI : forall s, RefDeflSafeL3.HTI c0 s0 s -> DAB_HfFe.huff_fe s flush.
  Proof.
    intros s HI. split; [exact (hloop_fe_of_HTI _ s HI)|].
    apply (htail_fe_of_HTI (lz_fuel s) s HI). apply lz_fuel_meas.
    pose proof (HTI_facts c0 s0 s HI) as (D & _ & V & _). unfold lz_meas. pose proof (df_look _ D). pose proof (sv_ain _ _ V). lia.
  Qed.

  Lemma hbs_of_HTIB : forall fuel s, RefDeflSafeL3.HTI c0 s0 s -> DAB_HfFe.hbs_ok fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HI; [exact I|].
    rewrite DAB_HfFe.hbs_ok_S. split.
    - pose proof (HTI_facts c0 s0 s HI) as (_ & _ & _ & Sw & _ & Sl & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
      clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
    - destruct (huff_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. rewrite (Hf_safe.hf_body_huff s flush) in HC.
      destruct (snd (deflate_huff_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.

  Lemma rtrip_fe_of_RTI : forall s, RefDeflSafeL4.RTI c0 s0 s -> DAB_RlFe.rtrip_fe s flush.
  Proof.
    ltac2:(KReplay.run1z (kr_t_DAB_PathBr ()) [] "#%|9p%1p%2p%3p%4p'2g0000S10g001QS11p,2c0p,2s0f0O3g002gS12g003AS13g003cS14O1g005=S15Q10Q13Q!s9'ZS16f1p,5flushO2!si$74S17!sI$O3Q!ss$7VS18Q!sd&8g0086S19g009QS1:g00:kS1;!t&-Q16f2!s}/O1O1!t'$;H!s,%h!u0,!sN'p,3HC0f3f2O6g00=FS1<f3!sl,g00>^S1=!t6-!s;$?>S1>Q!v&/Q!t[0f0O3S1?O3Q1>!uF%?YS1@g00@7S1AQ1?O1Q1Af!ug&>g00APS1Bg00AlS1Cf!vK%CJS1DO2!sG%DeS1Eg00F>S1Ff5!sG$GYS1Gf5O1f5!sn'I7S1Hg00JMS1If5O1!sO$KgS1Jf5Q!s9&2O2O2pB1!xH$K!ts%Q1@Q1F!ti&F!ti+!s@$!w%'5!uZ4LQ!x#-Bg00M@S1Mg00M^S1NO1Q1C!v921O3O1S1O!tO'!t23Lg00NCS1PQ14g00NeO2S1Q!y-$!tq$Og00P?S1RO3!sg+g00P]S1S!t{=!tn$!sy&R9f0O1O2S1T!s}&Sf1g00SSO3S1U!s|%i202bspB112!t0&ToS1V!ty1!sy+UHO2S1WO3!w4$VbS1Xg00W>S1Yg00W[S1Z!vx&D!yW$Y8S1[Q!vG$YUS1\Q1NO1O1S1]!wB'2S1^!wn%!s$/i211rpB2121Q!z@@Q1<f4!{/,S1_O3S1`!xA,@Q1AQ1`!zF1Q!x{3`!x{JQ!t-%a!x|0Q1MQ!xr8Q1<f5!tk/b!y&%c!y&;aQ!xp/cQ!xk0Q!xf>Q1bO3Q!xV%!xG&!xA+Q!x<2aQ!x/%Q1XQ1YQ1Z!uu&!}8$!wR4g00Z:S1d!uP'8Q19Q1:!u_36!u_/!#4C&Q1RO2f0!x,B6!s_0!x#2!sS37!vm/eO3S1f!xI%7!x%+BQ1Cf7!uH+>Q1EQ1Ff8O1Q1Gf8O1f8!sP&HQ1If8O1O1Q1Jf8!s4'!#3<,!y<1!t9$F!t9-!wT<!th$g!y<M8!uM/hO3S1iO1S1j!y?;g!y?0j!y?O!t+$k!yBJg!yB5f!vx+[Q!}}%7!vR'!s$/!x51i!wk%8!wk18!wk49!wk%9O1f9!wk/9!wk'9!s4'!wk<!t9$F!t9-!uE-k!wXM9!wX/l!}n%m!wU;k!wU0m!wUOl!}nLk!wR5i!wR48!wR5Q!}sF9!}s>!}B<:!s[1Q1Af:!xO1;!xO4<!xO%<O1f<!xO/<!xO'<!s4'!xO<!tU3;!wp/nO3S1oO!xq$;!}^E!sU$p!y+M<!t:/qO3S1rO1S1s!y/;p!y/0s!y/O!t+$t!y2Jp!y25oO!y23;!y27!wq'<!wq4=!wq%=O1f=!wq/=!wq'=!s4'!wq<r!wO%<!wO7t!w<M=!w</u!}B%v!w9;t!w90v!w9Ou!}BLt!w65r!w64<!w63!}@G=!}@>!wo$>!wo4?!wo%?O1f?!wo/?!wo'?!s4'!|bL?!w8/wO3S1x!x9%?!|bE!sU$y!xLM@!t:/zO3S1{O1S1|!xO;y!xO0|!xOO!t+$}!xRJy!xR5x!xR4?!xR5!vv/{!vT%@!vT7}!vAMA!vA/~!{g$20!v>;}!v>/20!v>O~!{gL}!v;5{!v;4@!v;1!{eGA!#:#C!zl6B!#:#2FfB!zfE<fC!vu-21O3S22!wZMD!sc/3O3S24O1S25!w]:22!w]05!w]N!t+%6!w`I22!w`5!u1021!sD%!wp0C!wp3!u216!v5ME!v5/7!zi%8!v2;6!v208!v2O7!ziK26!v/424!uw4D!uw/!zgGE!zgA!z1;F!s]/!vtMG!vt/9O3S2:O1!~_;!vG1!sT$;!#62/!t/6H!t//<!w}%=!wVO<!wVL;!wV5:!wV4G!wV/f1fFO1!vB/2=O2g00[W!#Pg>I!w2/S2>fBf0O5g00]6S2?g00^OS2@Q2>!#;n$!#^<$8O!#\v%_fS2A!vM$@!s7%`@S2B!t45K!t41!vz+8f1O3f0!#44%>!u4-f0O2S2DQ1Bf0Q1CQ2!}4&!s7&MQ1\g00aXS2EQ1\!s%4N!z+$!s$0S2FO2S2GO2S2HO2i223advpB012!~+-!#bF+!#cX%b=S2IQ1Yg00bZS2J!uS5J!uS1KO1Q1MQ2E!#Zf&2L!wN$d7S2MQ2KO1O2S2N!uj0Rg00eSS2OQ2@!sI$S2PO1S2Q!ug$Q2Q!uy$K!uy'>!s;'DO2Q!wG,2Q10!sg$CO1S2Rg00g4S2SQ2Cf0O2O3i231!ug%3!yJ%S2TO2O2!#\2+!x;-Q2BQ!wo-Q2?Q2RO!wu'2HO2!vY=!sS$P!}j$!u_$2T!#36HK!#36<!th2!wK4M!wK1U!u/1@Q2U!sv%!z'-!yt/U!vy&2G!v/%!uP&!tDCN!tD1V!tD4VO1S2WO1S2X!tJ<!sJ$Y!tM4!vu7XO3Q!zL$Q2J!s_$Q2LO2Q2M!s3$!#6,$!yk,Q2OQ!tK%Z!y^&ZQ!t7&!yY&Z!yY;!u`4O!u`1[O1Q2SQ2[!yp%!yk/!xYIO!xY:!#5n$f0!w;>P!tY1\!w;4\!xY@\!xY0!t3;Q!t31]!t34]!t3&1!#4k61!#4W$1!t?$]!#4h+1Q2FO!|A=!w>6R!tV1^O1S2_!|h%!xv+^!xv/^!xv:_O1S2`!xv&`!tg$^!#3V0`!x{LS!tc1aO1S2b!x~$a!x~[S!x~C2BQ2a!wL1b!wG$3!wG74!w6%4!#=^7T!t:2!wc&4!wc/!st05!sG%5!st8U!st95!st$!xWMV!vr1cO1S2d!xW2c!xW/c!xW:dO1S2e!xW&e!xW$c!xW1e!xWLW!tc1f!~T&f!xT[W!~TD!w>07!vi%7!u;$f!vz,8!vzRY!u=1gO1S2h!vz2g!vz/g!vz:hO1S2i!vz&i!te$g!vz1i!vzLZ!tc1jO1S2k!v}$j!v}7g00hV!#zT-3HC0Q2j!{y1kO1O3S2lf:fSfAf6f2f1O;!#Bz$j2S2mQ2lO1!s6%kJS2n!sx$Q2l!vm,=!s%'@Q1@O2!s'&!s<+=g00laS2oQ13Q2oO1O2!s0AO2S2pg00moS2q!tM%2q!u:$O!#Q5,@g00oDS2r!to&R!sA010`S2s!sA&]!sA&V!sD+28S2t!sD$g013SS2u!#Gb$>g0151S2v!#F{$!u\,g016IS2wg017bS2x!te&xQ2j!tc+XQ1A!t@&A!s>%!~x/R!xk$lO1S2y!x~&y!#Hh'!sU&O!#88,@g019;S2z!s[&{!z6$z!sP$!{V'!z1+!#OQ$J!tL&!z^%j!z^&!sI0M!u/&M!u//!t<&:SS2|!t<&}Q2|!sI/BQ2{g01<3S2~Q2}Q1]!yy%1<PS30!#;22!zy4[!zy03!#H/$3S32O1!#Lx,dQ2l!~<$!wO%=gS33!wk'??S34!s3$!{F'!s$=Q1>Q2mQ32!xA$Q!zr'3!v|,2pQ2q!sG%!yq7Q2r!sd&!yl/Q2s!s<&!yg2Q2t!sr&!y]'Q!yX'!tB/wQ2x!sN&xQ31!yN1!t#%A!s>%!yN432O1S3!#9L$Q35!yN,!sU%O!yN/Q2z!sV&6!yI&31!yI>!tG%!yI$!sN$!yI6!u&%M!u&/!sA%|!t7&7!s1$!sD,BQ36Q2~Q37!y?&Q!y:F\!#894!y4232!y4'Q33!td%34!s-$O!y$D!#9aD\!#9a9f0Q2m!u4D]!u47Q!z<-!sgC^!|118!|1'9!zs39!zs?9!zs89!zs;9!zs99!zs39!zs&8!zs29!zs&8!zs89O1S3:!zs&:!zs-8!zs9!sV$;!zs'8!zs?9!zs,8!zs:9!zs&8!zs5!t7$<!s1$!#|'-3;!zs$<!zsN_!w|1=!w|'>!zy39!zy09!zy&9!zyG!#4p,>!x{3>!x{?>!x{8>!x{;>!x{9>!x{3>!x{&=!x{2>!x{&=!x{8>O1S3?!x{&?!x{-=!x{9!sV$@!x{'=!x{?>!x{,=!x{:>!x{&=!x{5!t7$A!s1$=!x{/@!x{$A!x{N`!#4pD>!xu0>!xu&>!xuC!#4nF`!#4n=!#42Ia!u76!z/1!shCb!{v1B!{v'C!zf?C!zf8C!zf;C!zf9C!zf3C!zf&B!zf2C!zf&B!zf8CO1S3D!zf&D!zf-B!zf9!sV$E!zf'B!zf?C!zf,B!zf:C!zf&B!zf5!t7$F!s1$B!zf/E!zf$F!zfNc!wk1G!wk'H!zl3C!zl0C!zl&C!zlE!#4Q-H!xi?H!xi8H!xi;H!xi9H!xi3H!xi&G!xi2H!xi&G!xi8HO1S3I!xi&I!xi-G!xi9!sV$J!xi'G!xi?H!xi,G!xi:H!xi&G!xi5!t7$K!s1$G!xi/J!xi$K!xiNd!#4QDH!xc0H!xc&H!xcA!#4OFd!#4O<!#3fKe!#BE7!yu;!stCf!{o1L!{o'M!zT8M!zT;M!zT9M!zT3M!zT&L!zT2M!zT&L!zT8MO1S3N!zT&N!zT-L!zT9!sV$O!zT'L!zT?M!zT,L!zT:M!zT&L!zT5!t7$P!s1$L!zT/O!zT$P!zTNg!wN1Q!wN'R!zZ3M!zZ0M!zZ&M!zZC!#3x-R!xJ8R!xJ;R!xJ9R!xJ3R!xJ&Q!xJ2R!xJ&Q!xJ8RO1S3S!xJ&S!xJ-Q!xJ9!sV$T!xJ'Q!xJ?R!xJ,Q!xJ:R!xJ&Q!xJ5!t7$U!s1$Q!xJ/T!xJ$U!xJNh!#3xDR!xD0R!xD&R!xD?!#3vFh!#3v?!#3$Hi!#O=8!yV3!smCj!{G1V!{G'W!z5;W!z59W!z53W!z5&V!z52W!z5&V!z58WO1S3X!z5&X!z5-V!z59!sV$Y!z5'V!z5?W!z5,V!z5:W!z5&V!z55!t7$Z!s1$V!z5/Y!z5$Z!z5Nk!w81[!w8'\!z;3W!z;0W!z;&W!z;A!#3A-\!x2;\!x29\!x23\!x2&[!x22\!x2&[!x28\O1S3]!x2&]!x2-[!x29!sV$^!x2'[!x2?\!x2,[!x2:\!x2&[!x25!t7$_!s1$[!x2/^!x2$_!x2Nl!#3AD\!x+0\!x+&\!x+=!#3?Fl!#3?C!~PEm!#3?8!y>6!spCn!{01`!{0'a!yu9a!yu3a!yu&`!yu2a!yu&`!yu8aO1S3b!yu&b!yu-`!yu9!sV$c!yu'`!yu?a!yu,`!yu:a!yu&`!yu5!t7$d!s1$`!yu/c!yu$d!yuNo!vw1e!vw'f!y{3a!y{0a!y{&a!y{?!~i2f!wr9f!wr3f!wr&e!wr2!$_5$!s>%!wr5fO1S3g!wr&g!wr-e!wr9!sV$h!wr'e!wr?f!wr,e!wr:f!wr&e!wr5!t7$i!s1$e!wr/h!wr$i!wrNp!~iEf!wl0f!wl&f!wl;!~gGp!~g>!}xNq!#K{8!x~4!snCr!zo1j!zo'k!y]3k!y]&!#tJ1!s>$1A!s>%!y]5kO1S3l!y]&l!y]-j!y]9!sV$m!y]'!#tE>!tG%!y]%!#tE9!u&%M!u&/!y]+!t7$n!s1$!#t@-3m!y]$n!y]Ns!v`1o!v`'p!yc3k!yc0k!yc&k!yc=!~4-p!wU3p!wU&o!wU2p!wU&o!wU8pO1S3q!wU&q!wU-o!wU9!sV$r!wU'o!wU?p!wU,o!wU:p!wU&o!wU5!t7$s!s1$o!wU/r!wU$s!wUNt!~4Ep!wO0p!wO&p!wO9!~2Gt!~2=!}>Ku!u,6!xa1!shCv!zF1t!zF'u!y@&t!y@2u!y@&t!y@8uO1S3v!y@&v!y@-t!y@9!sV$w!y@'t!y@?u!y@,t!y@:u!y@&t!y@5!t7$x!s1$t!y@/w!y@$x!y@Nw!vO1y!vO'z!yF3u!yF0u!yF&u!yF;!}]/z!wC&y!wC2z!wC&y!wC8zO1S3{!wC&{!wC-y!wC9!sV$|!wC'y!wC?z!wC,y!wC:z!wC&y!wC5!t7$}!s1$y!wC/|!wC$}!wCNx!}]Ez!w=0z!w=&z!w=7!}[Gx!#HP?!|rIy!yI1~!#<g+xQ!s4$!xR-!srCz!sr040!z=&41!y1%!s7$!y1441O1S4!uh$BQ4!$SM+!sU&!y14!sV%3!y1&40!y1>!tG%!y1$!sN$!y16!sI$2M!t;%!y11!t7%4!s1$!sD,BQ43Q2~Q44!y1N{!v715!v7'6!y7241!y7/!tj$34!s-$O!}L9!w]$46!v~&5!v~86O1S4!$=I$Q47!v~-5!v~9!sV$8!v~'5!v~?6!v~,5!v~:6!v~&5!v~5!t7$9!s1$5!v~/8!v~$9!v~N|!}1D46!vx06!vx&6!vx5!}/G|!}/>!|8H}!y#1:!}++1AQ!s4$!x54!sxC~!sx1;!yy'<O1S4=!xl&=!xl-;!xl9!sV$>!xl';!xl?<!xl,;!xl:<!xl&;!xl5!t7$?!s1$;!xl/>!xl$?!xlMp+01@!ut1@!ut'A!xu3<!xu0<!xu&<!xu7!|U2AO1S4B!vg&B!vg-@!vg9!sV$C!vg'@!vg?A!vg,@!vg:A!vg&@!vg5!t7$D!s1$@!vg/C!vg$D!vgQA!|XEA!va0A!va&A!va3!|VF!t?:!|Y+!{eMp+01!$pX/S4E!u4'S4F!w|&F!w|-E!w|8!t5FC!t51!#~U&4HO1S4I!x^'!#{,>4!#{,+4!#{,94!#{,%4!#{,4!t7%J!s1$!#{,-4I!x^$J!x^QD!uD1K!uD'L!xd3!#{6/4!#{6%4!#{63!{j1LO1S4M!v2'K!v2?L!v2,K!v2:L!v2&K!v25!t7$N!s1$K!v2/M!v2$N!v2QE!{jEL!v+0L!v+&L!v+1!{hJ!$qDA!zVK!$qT/S4O!#9I+!wD%O!wD>!t,FG!t,1P!y?'Q!w~,P!w~:Q!w~&P!w~5QO1S4R!s1$!sD,B!t~$!s\$~Q4R!x'QH!tv1S!tv'T!x13Q!x10Q!x1&Q!x13!zb/T!ub,S!ub:T!ub&S!ub5TO1S4U!s1$S!ub2T!ub&U!ubQI!zgET!u\0T!u\&T!u\/!zeJI!zeD!y^H!$qL04V!ze0JQ4!#ue9!t$F!$t{04W!xh'X!wY&W!wY5XO1S4Y!s1$W!wY2X!wY&Y!wYQL!tS1Z!tS'[!w_3X!w_0X!w_&X!w_1!yp/[!u=&Z!u=5[O1S4\!s1$Z!u=2[!u=&\!u=QM!ypE[!u70[!u7&!#vU'!ynLM!ynD!xlH!$rQ04]!yn+2MQ!s4$!vR1!sxF!$pi04^!x9'_O1S4`!w4$^!w42_!w4&`!w4Q!$pH04a!t8'b!w:3_!w:0_!w:&_!w:/!y-/bO1S4c!s1$a!tx2b!tx&c!txQQ!y-Eb!tr0b!tr&b!#BM+!y+HQ!y+D!x2H!$q]04d!y+,|Q!s4$!v2-!suF!$ot5S4e!vi%2|Q!s1$!vnPT!sw7!#vX24e!vq0e!vq&!#te0!xE%f!tZ,f!tZSU!xJE!#sC/4!#sC%4!$lp'!xHHU!xH>!wNKV!vU7g!ur,g!urS!$og5S4h!uu3h!uu0h!uu&h!uu'>!ux0!t;=X!t;7i!t&0i!t&&iO1!vwLY!vw>!tfHZ!sg:!tc&!shF[!uP7j!uB&jO1O2f1i244_H14pB0124i253FE7!s3$5f1f0O2n20010!s#$12!s/&i261H!sK$6i274_H1!$q=$7!sY'11!sY3!sT'84_H1!%'B$8!t/+!sT<94_H11!s4$9!sTE:4_H1!s4%:!sTE;3_H9!s3$;!sSE<3_H8!s3$<!uZE=3_H!vb%=!t$E>3_H6!s3$>!sSE?3_H5!s3$?!sSE@3_H!xF%@!sSEA3_H!x3%A!sSEB3_H!x2%B!sSEC3_H!x1%C!sSED3_H!s3%D!sSEE2_!zD%E!sR=i2F1apB212F!sQ%i2G5Hadv!u6%Gi2H!s5$!tp%H!{Z21!tC5I2TR!s2$I!sRC!s+$2!sL%i2J1x!tn+!sQ$12J!sQ+!yj=i2K2TS!u7$Ki2L3Hl1!s3$L!wE%i2M5Hnone!s5$M!vRC!wMI!wFI!w@C!vO'N3HF!v|%N!wm?O2F!u]%O!t#%i2P2EN!s2$Pg01@U!%za-ei2Q2HI!sD$Qi2R1s!s1$Ro").
Qed.

  Lemma rloop_fe_of_RTI : forall fuel s, RefDeflSafeL4.RTI c0 s0 s -> DAB_RlFe.rloop_fe fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HI; [exact I|].
    change (DAB_RlFe.rloop_fe (S f) s flush)
      with (DAB_RlFe.rtrip_fe s flush /\ match snd (deflate_rle_body s flush) with LCont => DAB_RlFe.rloop_fe f (fst (deflate_rle_body s flush)) flush | _ => True end).
    split; [exact (rtrip_fe_of_RTI s HI)|].
    destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
    destruct (snd (deflate_rle_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.

  Lemma rtail_fe_of_RTI : forall fuel s, RefDeflSafeL4.RTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> DAB_RlFe.rtail_fe flush fuel s.
  Proof.
    intros fuel s HI Hmz. unfold DAB_RlFe.rtail_fe.
    destruct (RefDeflSafeL4.rle_loop c0 s0 flush HC0 FB_CALL_ok fuel s HI Hmz) as [_ HR].
    destruct (snd (deflate_rle_loop fuel s flush)); [exact I|]. destruct HR as [HF1 _].
    pose proof HF1 as (HDC & _ & Hp & Hm & _).
    pose proof (RTI_facts c0 s0 _ HF1) as (_ & _ & _ & Sw & _ & _ & _ & _ & _ & _ & Hstr & _).
    apply (tail_fe1_of_DC _ HDC Hp ltac:(rewrite Hm; discriminate) ltac:(lia) Hstr).
  Qed.

  Lemma rle_fe_of_RTI : forall s, RefDeflSafeL4.RTI c0 s0 s -> DAB_RlFe.rle_fe s flush.
  Proof.
    intros s HI. split; [exact (rloop_fe_of_RTI _ s HI)|].
    apply (rtail_fe_of_RTI (lz_fuel s) s HI). apply lz_fuel_meas.
    pose proof (RTI_facts c0 s0 s HI) as (D & _ & V & _). unfold lz_meas. pose proof (df_look _ D). pose proof (sv_ain _ _ V). lia.
  Qed.

  Lemma rbs_of_RTIB : forall fuel s, RefDeflSafeL4.RTI c0 s0 s -> DAB_RlFe.rbs_ok fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HI; [exact I|].
    change (DAB_RlFe.rbs_ok (S f) s flush)
      with ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
            /\ match snd (deflate_rle_body s flush) with LCont => DAB_RlFe.rbs_ok f (fst (deflate_rle_body s flush)) flush | _ => True end).
    split.
    - pose proof (RTI_facts c0 s0 s HI) as (_ & _ & _ & Sw & _ & Sl & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
      clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
    - destruct (RefDeflSafeL4.rle_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC]. rewrite <- (DeflateSafe.rl_body_eq s flush) in HC.
      destruct (snd (deflate_rle_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.
End FEHR.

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
      assert (HS1 : ST (DAB_GzModel.put_gztrl X)) by (split; [exact H1| rewrite K1; exact K]).
      destruct (ST_flush_pending c0 s0 HC0 (DAB_GzModel.put_gztrl X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
      destruct (DC_flush_pending c0 (DAB_GzModel.put_gztrl X) HC0w H1) as (_ & _ & O2 & _).
      pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2. pose proof (dwf_sizes _ D2) as Sz2.
      pose proof (sv_adler _ _ V) as RAD. pose proof (sv_tin _ _ V) as RTI.
      rewrite (DAB_GzModel.gzip_trailer_eq X W). cbv zeta.
      split.
      { apply (ole_step _ X (flush_pending (DAB_GzModel.put_gztrl X))); [exact (OUTLE_trans _ _ _ O1 O2) | rewrite fwT_flush_pending; reflexivity|].
        generalize (flush_pending (DAB_GzModel.put_gztrl X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
      split; [exact RW|].
      split; [intros C; contradiction|].
      split; [intros _ WN; rewrite W in WN; lia|].
      split; [intros _ _ WN2; exfalso; exact (WN2 W)|].
      intros _ _. cbv zeta.
      split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact RTI|]. split; [exact LBS|]. split; [exact RAO|].
      split; [exact Hfp|].
      split; [rewrite Wr2, Wr1; exact W|]. split; [lia|].
      assert (W2' : 0 < ds_wrap (flush_pending (DAB_GzModel.put_gztrl X))) by (rewrite Wr2, Wr1, W; lia).
      revert W2'. generalize (flush_pending (DAB_GzModel.put_gztrl X)). intros s2 W2'.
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

  Lemma bonly_g4 : forall X, P2g4 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE -> DAB_Run4.blk_bonly X flush.
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (PATG4_wrap2 X P) as W2.
    unfold DAB_Run4.blk_bonly.
    split; [intros _; split; lia|].
    split.
    { intros L1 SH.
      assert (M1 : dmode X = 1).
      { unfold dmode, Z_HUFFMAN_ONLY in *.
        destruct (Z.eqb_spec (ds_level X) 0); [lia|]. destruct (Z.eqb_spec (ds_strategy X) 2); [reflexivity| lia]. }
      assert (HF : RefDeflSafeL3.HTI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M1|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact (huff_fe_of_HTI c0 X flush HC0 X HF) | exact (hbs_of_HTIB c0 X flush HC0 (lz_fuel X) X HF)]. }
    split.
    { intros L1 SR.
      assert (M2 : dmode X = 2).
      { unfold dmode, Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec (ds_level X) 0); [lia|]. destruct (Z.eqb_spec (ds_strategy X) 2); [lia|].
        destruct (Z.eqb_spec (ds_strategy X) 3); [reflexivity| lia]. }
      assert (HF : RefDeflSafeL4.RTI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M2|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact (rle_fe_of_RTI c0 X flush HC0 X HF) | exact (rbs_of_RTIB c0 X flush HC0 (lz_fuel X) X HF)]. }
    split.
    - intros L13 NH NR.
      assert (M3 : dmode X = 3).
      { unfold dmode, Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec (ds_level X) 0); [lia|]. destruct (Z.eqb_spec (ds_strategy X) 2); [lia|].
        destruct (Z.eqb_spec (ds_strategy X) 3); [lia|]. destruct (Z.leb_spec (ds_level X) 3); [reflexivity| lia]. }
      assert (HF : RefDeflSafeL2.FTI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M3|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zg_defl_pathi2.fbs_of_FTI c0 X flush HC0 (lz_fuel X) X HF)
             | exact (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zg_defl_pathi2.fast_fe_of_FTI c0 X flush HC0 X HF)].
    - intros L4 NH NR.
      assert (M4 : dmode X = 4).
      { unfold dmode, Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec (ds_level X) 0); [lia|]. destruct (Z.eqb_spec (ds_strategy X) 2); [lia|].
        destruct (Z.eqb_spec (ds_strategy X) 3); [lia|]. destruct (Z.leb_spec (ds_level X) 3); [lia| reflexivity]. }
      assert (HF : RefDeflSafeL5.STI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M4|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_defl_path.sbs_of_STI c0 X flush HC0 (lz_fuel X) X HF)
             | exact (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_defl_path.slow_fe_of_STI c0 X flush HC0 X HF)].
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

  (** deflate_blocks' block_done arm, for [DAB_Run4.blocks_pathgA4]: bd_ok, and the result after flush_pending *)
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
    DAB_Run4.blocks_pathgA4 inp flush (dc_blocks X flush) (fin_pathA3 flush (dc_blocks X flush)) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (PATG4_st _ P) as [E|[E|E]]; rewrite E; lia).
    pose proof (P2g4_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold DAB_Run4.blocks_pathgA4, dc_blocks.
    (* DAB_Run4 names B's blk_cond, a text-equal copy of P's; one constant here *)
    change (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_defl_path.blk_cond X flush) with (blk_cond X flush).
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
    (* the B block functions' facts beyond A's (DAB_Run4.blk_bonly), from the trip invariants at X *)
    assert (BON : DAB_Run4.blk_bonly X flush) by exact (bonly_g4 X PP Hp Hst0).
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E| exact BON].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      pose proof (bd_arm4 s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl) as [OL1 BA].
      split; [exact OL1|]. split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      split; [intros _; exact BA| exact BON].
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E| exact BON].
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathA3_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. split; [intros E; discriminate E| exact BON].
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
                      DAB_Run4.blocks_pathgA4 inp flush (dc_blocks (flush_pending (gzhdr_st X)) flush)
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
    intros PP. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts s0 PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    pose proof Hfl5b as Hfl.
    pose proof (sv_nin _ _ V) as N1. pose proof (sv_inlen _ _ V) as N2. rewrite HIN, arr_len_of_list in N2. unfold zlength in N2.
    pose proof (df_lf _ D) as RLF. pose proof (df_pend _ D) as (Pd1 & Pd2 & Pd3). rewrite LBS in Pd3.
    unfold defl_pathgA4. cbv zeta. rewrite deflate_core_eq.
    replace (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)) with false
      by (rewrite (df_status _ D); unfold Z_BLOCK; replace (5 <? flush) with false by (symmetry; apply Z.ltb_ge; lia);
          replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    match goal with |- _ /\ ?T => assert (REST : T) end.
    2:{ split; [|exact REST]. destruct REST as (_ & _ & _ & PERR & POK).
        destruct (Z.eq_dec (ds_status s0) 666) as [E6|N6]; [destruct (Z.eq_dec flush 4) as [F4|F4]|].
        2:{ rewrite (PERR (conj E6 F4)). apply ole_err. }
        all: (assert (NE : ~ (ds_status s0 = 666 /\ flush <> 4)) by (intros [C1 C2]; first [exact (C2 F4)| exact (N6 C1)]));
             destruct (POK NE) as (_ & _ & _ & _ & EBUF & PGO);
             (destruct (Z.eq_dec (cs_avail_out (ds_strm s0)) 0) as [A0|AN]; [rewrite (EBUF A0); apply ole_err|]);
             destruct (PGO AN) as [PG1 PG2];
             (destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN];
              [ destruct (PG2 P0) as [RK1 RK2];
                destruct ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:ERK;
                [ assert (RK : rank_err s0 flush)
                    by (apply andb_true_iff in ERK as [ERK E3]; apply andb_true_iff in ERK as [E1 E2];
                        split; [apply Z.eqb_eq; exact E1|]; split; [apply Z.leb_le; exact E2|]; intros F; rewrite F in E3; discriminate E3);
                  rewrite (RK1 RK); exact (ole_step _ s0 (set_last_flush s0 flush) (OUTLE_strm _ _ eq_refl) eq_refl (ole_err _ _ _))
                | assert (NRK : ~ rank_err s0 flush)
                    by (intros (R1 & R2 & R3); apply andb_false_iff in ERK; destruct ERK as [ERK|E3];
                        [ apply andb_false_iff in ERK; destruct ERK as [E1|E2]; [apply Z.eqb_neq in E1; contradiction| apply Z.leb_gt in E2; lia]
                        | destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [contradiction| discriminate E3] ]);
                  exact (ole_step _ s0 (set_last_flush s0 flush) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (RK2 NRK))) ]
              | pose proof (PG1 PN) as PG; cbv zeta in PG; destruct PG as (_ & _ & OL2 & _);
                destruct (DC_flush_pending c0 (set_last_flush s0 flush) HC0w (proj1 (proj1 (P2g4_slf s0 flush PP ltac:(lia))))) as (_ & _ & O2 & _);
                exact (ole_step _ s0 (flush_pending (set_last_flush s0 flush)) (OUTLE_trans _ _ _ (OUTLE_strm _ _ eq_refl) O2)
                         (eq_trans (fwT_flush_pending _) eq_refl) OL2) ]). }
    split; [right; exact (PATG4_st _ P)|]. split; [exact RAI|]. split; [lia|].
    split.
    { intros [E6 F4]. replace ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) with true; [reflexivity|].
      rewrite E6. destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [exfalso; exact (F4 F)| reflexivity]. }
    intros NE.
    replace ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) with false.
    2:{ symmetry. apply andb_false_iff. destruct (Z.eqb_spec (ds_status s0) FINISH_STATE) as [E|E]; [right|left; reflexivity].
        destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [reflexivity|]. exfalso. apply NE. split; [exact E| exact F]. }
    split; [exact RAO|]. split; [exact RLF|]. split; [lia|]. split; [exact LBS|].
    split.
    { intros A0. rewrite A0. reflexivity. }
    intros AN. replace (cs_avail_out (ds_strm s0) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN).
    pose proof (P2g4_slf s0 flush PP ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    change (cs_avail_in (ds_strm (set_last_flush s0 flush))) with (cs_avail_in (ds_strm s0)).
    split.
    -
      intros PN. replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). cbn [negb].
      destruct (P2g4_fp _ PP1) as [PPf Hor].
      destruct (ST_flush_pending c0 s0 HC0 _ (proj1 PP1)) as (_ & FPOK & _).
      assert (RST2 : 0 <= ds_status (flush_pending (set_last_flush s0 flush)) < 1000)
        by (destruct (PATG4_st _ (proj2 PPf)) as [E|[E|E]]; rewrite E; lia).
      assert (BPK : cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush))) <> 0 ->
                    body_pathgA4 inp flush (dc_body (flush_pending (set_last_flush s0 flush)) flush) (flush_pending (set_last_flush s0 flush))).
      { intros A2. apply (body_pathgA4_ok _ PPf). destruct Hor as [X0|X0]; [exact X0| contradiction]. }
      revert RST2 BPK. generalize (flush_pending (set_last_flush s0 flush)). intros s2 RST2 BPK.
      split; [exact FPOK|]. split; [exact RST2|].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A2|A2].
      + split; [apply ole_strm; reflexivity|].
        split; [intros _; reflexivity| intros C; contradiction].
      + split; [exact (proj1 (BPK A2))|]. split; [intros C; contradiction| intros _; exact (BPK A2)].
    -
      intros P0. rewrite P0. cbn [Z.eqb negb].
      destruct ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:ERK.
      + split; [intros _; reflexivity|]. intros NR. exfalso. apply NR.
        apply andb_true_iff in ERK as [ERK E3]. apply andb_true_iff in ERK as [E1 E2].
        split; [apply Z.eqb_eq; exact E1|]. split; [apply Z.leb_le; exact E2|].
        intros F. rewrite F in E3. discriminate E3.
      + split.
        * intros (R1 & R2 & R3). exfalso.
          apply andb_false_iff in ERK. destruct ERK as [ERK|E3].
          -- apply andb_false_iff in ERK. destruct ERK as [E1|E2]; [apply Z.eqb_neq in E1; contradiction| apply Z.leb_gt in E2; lia].
          -- destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [contradiction| discriminate E3].
        * intros _. apply (body_pathgA4_ok _ PP1). exact P0.
  Qed.
End PathProofG4.
