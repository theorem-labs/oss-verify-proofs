(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 84 of its 700 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFastM RefDeflFast1 RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Export DeflPat2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL1 RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_iface Z_defl_path Zg_defl_path Zg_fast_fe Zg_defl_path2 Zg_defl_pathi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zg_defl_pathi2 () := KReplay.lz_vm "#$KkC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B>Zg_defl_pathi2;Path!sq$G24P2g2I47Corelib4Init5Logic3and00C9!tMdZ=RefDeflSafeI42STI!s{f8DeflPat25PATG2!txhB=!vG/2;!s1+g2!u~g7Deflate<d!s-%_core!w#t12DC!x?82eq00!s@29Datatypes4prod!sF/7Numbers7BinNums1Z!x|i5ZProg3blk!tZ<6option!z<v22KV!w8wDI!s{uSV00!s}oateRel3dwf!s~q!uz'X00!#4[~fG2:P2g2_factsC56Stdlib6ZArith6BinInt1Z2leK!{&?1!xmg<!vn&State;cs_avail_in!t't7ds_strm!uf>t!sB<3pow!v'@2!sD=8positive!sKI3!sKG!wBu<!wB+out!t+fP<!z</8din_tieg!u-uds_hash_size!t+t9ds_w_bits!u/xlookahead!|Yu!{T%start!v4z!w7x>ds_lit_buf!t-$!#5]~G25Hfl5b!#:et6sv_n!#4ru:cs_next!#5vi!u'18sv_inlen!#5\<ad!zhh6ZIface7arr_le!vEu8cs_inputC!#CD66eq_in!u?o3arr!sun;arr_of_list!w5ozlength!syn?!x0&!t|o!#BC05df_lf!#<i?3!yVt=ds_last_flush!uKu7df_pend!#6<wpending!#=]i!#4-1!t-,!#3'<mul!}-88!}-%_rI!wvu!s3%_state!#NY>bool00C!sF;3or!#8\g!#QV&Ad!tt-Check!vU=ltb!~KoZ_BLOCKK!#Q\@1!tAn>Z_STREAM_ERROR!w'<4andb!u~=eqb!zvt9ds!y2$u!#CMuFINISH_STATE!uj=neg!xMo8Z_!tF%!zlo:err_return!#:lnZ_BUF!y&&!s}eP;Z!#CT+7dc!#6Gj!s~4body!s~s3ole!#\@8or00!{z<6of_nat!yt<6!#=o%!t$73no!s_=3f!#=Jh;!{x'afe5fp_ok!#:ytset!#='q9!t-&Lz=!sz$!#:y'!t&e!#d-2body!#d-m!w6/8rank_errK!#;<@2!~2n:Z_NO_FLUSHK!{58eq!#9Qh!#An09df!#7m%!tD83an!#:pi!#j1'6pg2_s!#[^34Znat5Nat2Z9is_nonne!#AH<>pow_po!sN'!~_84True!~a>:pow!sf9!xV,:comparison!sp>7!sL%e!yE=list02I4!sg&9micromega:ZM!s1';!s|%!v~$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!zuE3Op2!y8?!ur$!sF=!#q`&2!tZE1!tZI3!vfF5!sJF3!x]<8B!sJ&!sH6!|R-CZ!sT$Checker_sound!#:KA1!sxA=!sx0!sR6!{b&4find!#5`;8eqb_spec!zo<7reflect!#PA3!#7[$9False_ind!#\W;sym!tm+4Bool!s'$>andb_f!sd%ff!#<28or!#4j3!s@,!{<F5!#8Q<eqb_neq!#e4~fG28P2g2_slf!{[D!#Q=n4Z_OK!#Sm=e!#U8o4RANK!vf~ofG27!#wS$p!#B/n!$+p$@ST_!#Fy0!z-75proj!#sxt7ds_wrap!tB=2!tBt:INIT!#TZ%!t&tBUSY!t&%!#7GH5!yN~ofG2>!#K<,!#NQhB!#R'-8ole_strm!#`^s5cstrm!$3Ov=blocks!#NIy7zhdr_s!#eNt8ds_level!t$t!#xv%ategy!u,ucs_adl!#=8,!#;I+=andb_true_iff!#XI<eqb_eq!sF=leb_!#YK95False00!#<37!#N/$1!t#Agt!tg?_d!#>y36Specif7sum!#h9%!}'r7ole_e!#sug!~'7e!#9[t2:OUTLE!$0J$!#<hfBoundFw3fwT!t{u@DC_!#[Sr!t125!v-$!s~u8dx_core2!#3'wbi_vali!#tb~g_buf!v6u;!z>%trans!#tG;!sD%!|crAfwT!ydt!t00?!#uP&core_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma CF_ins_str : forall X str, CF (ins_str X str) = CF X.
Proof. intros X str. reflexivity. Qed.

Lemma CF_fst_hash : forall s, CF (fst (st_hash s)) = CF s.
Proof. intros s. unfold st_hash. destruct (MIN_MATCH <=? ds_lookahead s); [| reflexivity]. rewrite ins_str_eq. cbn [fst]. apply CF_ins_str. Qed.

Lemma CF_st_match : forall s hh, CF (st_match s hh) = CF s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| reflexivity].
  destruct (longest_match_ms s hh) as [ms E]. destruct (longest_match s hh) as [s' ml]. cbn [fst] in E. subst s'. reflexivity.
Qed.

Lemma CF_insl : forall X, CF (insl_st X) = CF X.
Proof. intros X. rewrite insl_eq, ins_str_eq. cbn [fst]. reflexivity. Qed.

Lemma CF_fast_insert : forall n s, CF (deflate_fast_insert n s) = CF s.
Proof.
  induction n as [|n IH]; intros s; [reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [rewrite IH|]; apply CF_insl.
Qed.

Lemma CF_st_noins : forall s, CF (st_noins s) = CF s.
Proof. intros s. reflexivity. Qed.

Lemma CF_st_ins : forall s, CF (st_ins s) = CF s.
Proof. intros s. unfold st_ins. cbv zeta. rewrite CF_set_strstart, CF_fast_insert. reflexivity. Qed.

Lemma CF_st_lit : forall s, CF (fst (st_lit s)) = CF s.
Proof.
  intros s. unfold st_lit.
  pose proof (tally_lit_facts s (arr_get (ds_window s) (ds_strstart s))) as (TK & _). cbv zeta in TK.
  pose proof (CF_tally_keep _ _ TK) as E.
  destruct (tr_tally_lit s _) as [t b]. cbv zeta. cbn [fst] in E |- *. rewrite <- E. reflexivity.
Qed.

Lemma CF_st_dist : forall s, CF (fst (st_dist s)) = CF s.
Proof.
  intros s. unfold st_dist.
  pose proof (tally_dist_facts s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH)) as (TK & _). cbv zeta in TK.
  pose proof (CF_tally_keep _ _ TK) as E.
  destruct (tr_tally_dist s _ _) as [t b]. cbv zeta. cbn [fst] in E |- *. rewrite <- E.
  destruct (ins_cond _); [rewrite CF_st_ins | rewrite CF_st_noins]; reflexivity.
Qed.

Lemma CF_st_tally : forall s, CF (fst (st_tally s)) = CF s.
Proof. intros s. unfold st_tally. destruct (MIN_MATCH <=? _); [apply CF_st_dist | apply CF_st_lit]. Qed.

Lemma CF_flush_block : forall s last, CF (fst (flush_block s last)) = CF s.
Proof. intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply CF_flush_block_only. Qed.

Lemma flush_block_bs : forall s last bs, snd (flush_block s last) = Some bs -> bs = (if negb (last =? 0) then finish_started else need_more).
Proof.
  intros s last bs. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [snd]; intros E; [| discriminate E].
  injection E as E. symmetry. exact E.
Qed.

Lemma CF_st_bflush : forall s b, CF (fst (st_bflush s b)) = CF s.
Proof.
  intros s b. unfold st_bflush. destruct b; [| reflexivity].
  pose proof (CF_flush_block s 0) as E. destruct (flush_block s 0) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
Qed.

Lemma st_bflush_ret : forall s b bs, snd (st_bflush s b) = LRet bs -> bs = need_more.
Proof.
  intros s b bs. unfold st_bflush. destruct b; [| cbn [snd]; intros E; discriminate E].
  pose proof (flush_block_bs s 0) as R. destruct (flush_block s 0) as [s' [bs'|]]; cbn [snd] in R |- *; intros E; [| discriminate E].
  injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma st_bflush_nobreak : forall s b, snd (st_bflush s b) <> LBreak.
Proof.
  intros s b. unfold st_bflush. destruct b; [| cbn [snd]; intros E; discriminate E].
  destruct (flush_block s 0) as [s' [bs'|]]; cbn [snd]; intros E; discriminate E.
Qed.

Lemma CF_st_fill : forall s flush, CF (fst (RefDeflFast6.st_fill s flush)) = CF s.
Proof.
  intros s flush. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| reflexivity].
  destruct (_ && _); [cbn [fst]; apply CF_fill_window|]. destruct (_ =? 0); cbn [fst]; apply CF_fill_window.
Qed.

Lemma st_fill_ret : forall s flush bs, snd (RefDeflFast6.st_fill s flush) = Some (LRet bs) -> bs = need_more.
Proof.
  intros s flush bs. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| cbn [snd]; intros E; discriminate E].
  destruct (_ && _); [cbn [snd]; intros E; injection E as E; symmetry; exact E|].
  destruct (_ =? 0); cbn [snd]; intros E; discriminate E.
Qed.

Lemma st_fill_nobreak0 : forall s, snd (RefDeflFast6.st_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s. unfold RefDeflFast6.st_fill. destruct (_ <? _); [| cbn [snd]; intros E; discriminate E].
  change (Z_NO_FLUSH =? Z_NO_FLUSH) with true. rewrite andb_true_r.
  destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L|L]; cbn [snd]; [intros E; discriminate E|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [E0|E0]; cbn [snd]; [| intros E; discriminate E].
  exfalso. rewrite E0 in L. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L. lia.
Qed.

Lemma CF_st_body : forall s flush, CF (fst (st_body s flush)) = CF s.
Proof.
  intros s flush. rewrite st_body_eq2. pose proof (CF_st_fill s flush) as E1.
  destruct (snd (RefDeflFast6.st_fill s flush)) as [o|]; [cbn [fst]; exact E1|].
  unfold st_rest. rewrite CF_st_bflush, CF_st_tally, CF_st_match, CF_fst_hash. exact E1.
Qed.

Lemma st_body_ret : forall s flush bs, snd (st_body s flush) = LRet bs -> bs = need_more.
Proof.
  intros s flush bs. rewrite st_body_eq2. pose proof (st_fill_ret s flush) as R.
  destruct (snd (RefDeflFast6.st_fill s flush)) as [o|]; [cbn [snd]; intros E; subst o; exact (R bs eq_refl)|].
  unfold st_rest. apply st_bflush_ret.
Qed.

Lemma st_body_nobreak0 : forall s, snd (st_body s Z_NO_FLUSH) <> LBreak.
Proof.
  intros s. rewrite st_body_eq2. pose proof (st_fill_nobreak0 s) as NB.
  destruct (snd (RefDeflFast6.st_fill s Z_NO_FLUSH)) as [o|]; [cbn [snd]; intros E; subst o; exact (NB eq_refl)|].
  unfold st_rest. apply st_bflush_nobreak.
Qed.

Lemma CF_floop : forall fuel s flush, CF (fst (deflate_fast_loop fuel s flush)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush; [reflexivity|]. rewrite loop_step.
  pose proof (CF_st_body s flush) as E.
  destruct (snd (st_body s flush)); cbn [fst]; [rewrite IH; exact E | exact E | exact E].
Qed.

Lemma floop_ret : forall fuel s flush bs, snd (deflate_fast_loop fuel s flush) = Some bs -> bs = need_more.
Proof.
  induction fuel as [|f IH]; intros s flush bs; [cbn; intros E; discriminate E|]. rewrite loop_step.
  pose proof (st_body_ret s flush) as R.
  destruct (snd (st_body s flush)) as [| |bs']; cbn [snd]; [apply IH | intros E; discriminate E |].
  intros E. injection E as E. subst bs'. exact (R bs eq_refl).
Qed.

Lemma floop_noflush : forall fuel s ws hs, loop_ok ws hs fuel s Z_NO_FLUSH -> snd (deflate_fast_loop fuel s Z_NO_FLUSH) <> None.
Proof.
  induction fuel as [|f IH]; intros s ws hs HL; [exact (False_ind _ HL)|].
  rewrite loop_ok_S in HL. destruct HL as [_ HL]. rewrite loop_step.
  pose proof (st_body_nobreak0 s) as NB.
  destruct (snd (st_body s Z_NO_FLUSH)); [exact (IH _ _ _ HL) | exfalso; exact (NB eq_refl) | cbn [snd]; intros HH; discriminate HH].
Qed.

Lemma CF_deflate_tail : forall s flush, CF (fst (deflate_tail s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - pose proof (CF_flush_block s 1) as E. destruct (flush_block s 1) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
  - destruct (negb (ds_sym_next s =? 0)); [| reflexivity].
    pose proof (CF_flush_block s 0) as E. destruct (flush_block s 0) as [s' [bs|]]; cbn [fst] in E |- *; exact E.
Qed.

Lemma deflate_tail_bstate : forall s flush, snd (deflate_tail s flush) = block_done -> flush <> Z_FINISH.
Proof.
  intros s flush. unfold deflate_tail. destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [| intros _; exact F].
  pose proof (flush_block_bs s 1) as R. destruct (flush_block s 1) as [s' [bs|]]; cbn [snd] in R |- *; intros E; [| discriminate E].
  exfalso. rewrite (R bs eq_refl) in E. discriminate E.
Qed.

Theorem CF_fast : forall s flush, CF (fst (deflate_fast s flush)) = CF s.
Proof.
  intros s flush. unfold deflate_fast. pose proof (CF_floop (lz_fuel s) s flush) as EL.
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst] in EL |- *; [exact EL|].
  cbv zeta. rewrite CF_deflate_tail, CF_set_insert. exact EL.
Qed.

Theorem fast_bstate : forall s flush, fast_safe s flush -> snd (deflate_fast s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush (_ & HL & _). unfold deflate_fast.
  pose proof (floop_ret (lz_fuel s) s flush) as R.
  assert (NB : flush = Z_NO_FLUSH -> snd (deflate_fast_loop (lz_fuel s) s flush) <> None)
    by (intros F; rewrite F in HL |- *; exact (floop_noflush _ _ _ _ HL)).
  destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]]; cbn [fst snd] in R, NB |- *.
  - intros E. exfalso. rewrite (R bs eq_refl) in E. discriminate E.
  - cbv zeta. intros E. split; [intros F; exact (NB F eq_refl) | exact (deflate_tail_bstate _ _ E)].
Qed.

Section FEfast.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Let HFB : FB_CALL := FB_CALL_ok.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation FTI := (RefDeflSafeL2.FTI c0 s0).

  Lemma ftrip_fe_of_FTI : forall s, FTI s -> ftrip_fe s flush.
  Proof.
    intros s HF. unfold ftrip_fe, ftally_fe. intros Hnone. cbv zeta. intros Hbf.
    pose proof (RefDeflSafeL2.fill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & Emeas & Hl0 & Hfw & Hl1r & Ews1 & Hnone' & Hbrk & Hret & Hss1 & Hnc).
    set (s1 := fst (RefDeflFast6.st_fill s flush)) in *.
    destruct (Hnone' Hnone) as [Hl1 Hslack]. rewrite <- Ews1 in Hslack.
    pose proof (RefDeflSafeL2.hash_stage c0 s0 s1 HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
    set (s2 := fst (st_hash s1)) in *. set (hh := snd (st_hash s1)) in *.
    pose proof (RefDeflSafeL2.match_stage c0 s0 s1 s2 hh HF1 Hl1 HR Hlm) as MR.
    set (s3 := st_match s2 hh) in *.
    pose proof (RefDeflSafeL2.tally_stage c0 s0 s1 s2 s3 HF1 Hl1 HR MR) as TS. cbv zeta in TS. destruct TS as [(adv & TR & Hadv1 & Hadv2 & Hadv3 & Hadv4) Ebf].
    destruct (RefDeflSafeL2.trip_end c0 s0 HC0 s1 s2 s3 (fst (st_tally s3)) adv HF1 Hl1 Hslack HR MR TR ltac:(lia) Hadv3)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE7 & _).
    exact FE7.
  Qed.

  Lemma floop_fe_of_FTI : forall fuel s, FTI s -> floop_fe fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HF; [exact I|].
    rewrite floop_fe_S. split; [exact (ftrip_fe_of_FTI s HF)|].
    destruct (RefDeflSafeL2.fast_step c0 s0 flush HC0 HFB s HF) as [_ HC].
    destruct (snd (st_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.

  Lemma ftail_fe1_of_FTI : forall u, FTI u -> ds_lookahead u = 0 -> ftail_fe1 u flush.
  Proof.
    intros s HF Hl0. pose proof HF as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (D & X & V & Sw & Sh & Sl & Hpl & Hml & Hma & Hn & Hsn & Hse & Hstr & Hlook & Hsl & Hext).
    unfold ftail_fe1, RefDeflFast6.tail_st.
    set (v := if ds_strstart s <? MIN_MATCH - 1 then ds_strstart s else MIN_MATCH - 1).
    assert (Hv : 0 <= v <= ds_strstart s /\ v <= ds_w_size s).
    { subst v. destruct (Z.ltb_spec (ds_strstart s) (MIN_MATCH - 1)); unfold MIN_MATCH in *; lia. }
    destruct (RefDeflSafeL2.DD_set_insert s v D X (proj1 Hv) (proj2 Hv)) as [Dst Xst].
    assert (DCst : DC c0 (set_insert s v)).
    { split; [split; [exact Dst| exact Xst]|]. apply (SV_strm c0 s); [reflexivity| exact V]. }
    assert (Hmst : dmode (set_insert s v) <> 0) by (change (dmode (set_insert s v)) with (dmode s); rewrite Hm; discriminate).
    split.
    - intros _. exact (DC_fb_entry c0 (set_insert s v) 1 HC0w DCst Hp Hmst ltac:(lia)).
    - intros _ _. exact (DC_fb_entry c0 (set_insert s v) 0 HC0w DCst Hp Hmst ltac:(lia)).
  Qed.

  Lemma ftail_fe_of_FTI : forall fuel s, FTI s -> lz_meas s < Z.of_nat fuel -> ftail_fe flush fuel s.
  Proof.
    intros fuel s HF Hmz. unfold ftail_fe.
    destruct (RefDeflSafeL2.fast_loop c0 s0 flush HC0 HFB fuel s HF Hmz) as [_ HR].
    destruct (snd (deflate_fast_loop fuel s flush)); [exact I|]. destruct HR as [HF1 Hl1]. exact (ftail_fe1_of_FTI _ HF1 Hl1).
  Qed.

  Lemma fast_fe_of_FTI : forall s, FTI s -> fast_fe s flush.
  Proof.
    intros s HF. split; [exact (floop_fe_of_FTI _ s HF)|].
    apply (ftail_fe_of_FTI (lz_fuel s) s HF). apply lz_fuel_meas.
    pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (D & _ & V & _). unfold lz_meas. pose proof (df_look _ D). pose proof (sv_ain _ _ V). lia.
  Qed.

  Lemma fbs_of_FTI : forall fuel s, FTI s -> fbs_ok fuel s flush.
  Proof.
    induction fuel as [|f IH]; intros s HF; [exact I|].
    rewrite fbs_ok_S. split.
    - pose proof (RefDeflSafeL2.FTI_facts c0 s0 s HF) as (_ & _ & _ & Sw & _ & Sl & _ & _ & _ & Hn & _ & _ & Hstr & Hlook & Hsl & Hext).
      clear - Sw Sl Hn Hstr Hlook Hsl Hext. lia.
    - destruct (RefDeflSafeL2.fast_step c0 s0 flush HC0 HFB s HF) as [_ HC].
      destruct (snd (st_body s flush)); [apply IH; exact (proj1 HC)| exact I| exact I].
  Qed.
End FEfast.

Section PathProofG2.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g2 (s : deflate_state) : Prop := ST s /\ PATG2 s.

  Lemma Hfl5b : 0 <= flush <= 5.
  Proof. destruct HFL as [-> | [-> | ->]]; unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK; lia. Qed.

  Lemma P2g2_slf : forall s v, P2g2 s -> - 2 <= v <= 5 -> P2g2 (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG2_slf s v P)]. Qed.

  Lemma P2g2_fp : forall s, P2g2 s -> P2g2 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG2_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g2_facts : forall X, P2g2 X ->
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

  Lemma fin_pathg2_ok : forall X, P2g2 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_path flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    pose proof (PATG2_wrap2 X P) as W2.
    destruct (P2g2_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    destruct (trailer_facts c0 X H Hp) as ((H1 & Po1 & P1) & K1 & O1 & St1 & Wr1 & Lk1).
    assert (HS1 : ST (trailer_st X)) by (split; [exact H1| rewrite K1; exact K]).
    destruct (ST_flush_pending c0 s0 HC0 (trailer_st X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
    destruct (DC_flush_pending c0 (trailer_st X) HC0w H1) as (_ & _ & O2 & _).
    pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2. pose proof (dwf_sizes _ D2) as (_ & _ & Sl2 & _).
    pose proof (sv_adler _ _ V) as RAD.
    rewrite (trailer_st_put_adler X W2) in *.
    unfold fin_path, dc_fin.
    destruct (Z.eq_dec flush Z_FINISH) as [F4|NF4].
    2:{ replace (negb (flush =? Z_FINISH)) with true by (symmetry; destruct (Z.eqb_spec flush Z_FINISH); [contradiction| reflexivity]). cbv iota.
        split; [apply ole_strm; reflexivity|]. split; [exact RW|]. split; [exact W2|].
        split; [intros _; reflexivity|]. split; [intros F4; contradiction|]. intros F4; contradiction. }
    rewrite F4. change (negb (Z_FINISH =? Z_FINISH)) with false. cbv iota.
    split.
    {
      destruct (ds_wrap X <=? 0); [apply ole_strm; reflexivity|].
      rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
      apply (ole_step _ X (flush_pending (put_adler X))); [exact (OUTLE_trans _ _ _ O1 O2)| rewrite fwT_flush_pending; apply fwT_put_adler|].
      generalize (flush_pending (put_adler X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
    split; [exact RW|]. split; [exact W2|].
    split; [intros C; contradiction|].
    split.
    { intros _ WN. replace (ds_wrap X <=? 0) with true by (symmetry; apply Z.leb_le; exact WN). reflexivity. }
    intros _ WP. cbv zeta.
    split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact Hfp|].
    split; [rewrite Wr2; exact Wr1|]. split; [lia|].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; exact WP).
    rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
    assert (W2' : 0 < ds_wrap (flush_pending (put_adler X))) by (rewrite Wr2, Wr1; exact WP).
    revert W2'. generalize (flush_pending (put_adler X)). intros s2 W2'.
    replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
    rewrite pending_set_wrap.
    split; [apply ole_strm; apply strm_set_wrap|]. split.
    - intros E. rewrite E. reflexivity.
    - intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  Lemma bf_g2 : forall X, P2g2 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := dblk2 X flush in
    run_compress_func X flush = r
    /\ BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush = Z_BLOCK)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
    /\ (4 <= ds_level X -> slow_safe X flush /\ Z_defl_path.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g2_facts X PP) as (_ & _ & _ & _ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5b]).
    cbv zeta. rewrite run_compress_func_dmode.
    destruct (PATG2_cases X D P) as [[M L]|[[M L]|[M L]]]; rewrite M.
    -
      rewrite (dblk2_stored X flush L).
      destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_stored|].
      split.
      { intros BD. destruct (sto_bstate X flush BD) as [N0 N4]. destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]. }
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. reflexivity. }
      split; [intros C; exfalso; lia| intros C; exfalso; lia].
    -
      rewrite (dblk2_fast X flush L).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      split; [reflexivity|]. split; [exact POST|]. split; [apply CF_fast|].
      split.
      { intros BD. destruct (fast_bstate X flush SAFE BD) as [N0 N4]. destruct HFL as [F|[F|F]]; [contradiction| contradiction| exact F]. }

      assert (HF : RefDeflSafeL2.FTI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [intros C; exfalso; lia|].
      split; [intros _ | intros C; exfalso; lia].
      split; [exact SAFE|]. split; [exact (fbs_of_FTI c0 X flush HC0 (lz_fuel X) X HF)| exact (fast_fe_of_FTI c0 X flush HC0 X HF)].
    -
      rewrite (dblk2_slow X flush ltac:(lia)).
      destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M) as [SAFE POST].
      pose proof (slow_frames5 c0 X flush FB_CALL_ok PRE M WS HFL) as [ECF BD].
      split; [reflexivity|]. split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
      split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia| intros _].

      assert (HF : RefDeflSafeL5.STI c0 X X).
      { split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact M|]. split; [exact Hst0 | apply OUTLE_refl]. }
      split; [exact SAFE|]. split; [exact (sbs_of_STI c0 X flush HC0 (lz_fuel X) X HF)| exact (slow_fe_of_STI c0 X flush HC0 X HF)].
  Qed.

  Lemma deflate_blocks_unfold2 : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := if Z.eqb flush Z_PARTIAL_FLUSH then tr_align s
                      else if negb (Z.eqb flush Z_BLOCK) then
                        let s := tr_stored_block s None 0 0 in
                        if Z.eqb flush Z_FULL_FLUSH then
                          let s := clear_hash s in
                          if Z.eqb (ds_lookahead s) 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s
                        else s
                      else s in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
  Proof. intros X. reflexivity. Qed.

  Lemma P2g2_blocks : forall X, P2g2 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g2 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold2.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g2 X PP Hp Hst0) as (ER & POST & ECF & BD & _). rewrite ER.
    revert POST ECF BD. generalize (dblk2 X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG2_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG2 (set_status s1 FINISH_STATE)) by (apply PATG2_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g2_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      pose proof (BD eq_refl) as F5. rewrite F5. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
      destruct (P2g2_fp s1 (conj HS1 P1)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g2_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [X0|X0]; [exact X0 | contradiction]|].
        intros F4. exfalso. unfold Z_FINISH, Z_BLOCK in F4. discriminate F4.
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g2_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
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

  Lemma blocks_pathg2_ok : forall X, P2g2 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathg2 inp flush (dc_blocks X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g2_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (pg2_st _ P) as [E|[E|E]]; rewrite E; unfold INIT_STATE, BUSY_STATE, FINISH_STATE; lia).
    pose proof (P2g2_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathg2, dc_blocks.
    rewrite deflate_blocks_unfold2 in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathg2_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
        split; [intros HH; discriminate HH| intros _; exact FP]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g2 X PP Hp Hst0) as (ER & POST & ECF & BD & SAFE0 & SAFEF & SAFE4). rewrite ER in PB |- *.
    pose proof (PATG2_level X D P) as LV. pose proof (PATG2_strategy X P) as SG. pose proof (PATG2_wrap2 X P) as W2.
    revert POST ECF BD PB. generalize (dblk2 X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG2_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2g2_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & _ & _ & _ & _ & _ & LBS1).
    split.
    {   apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - rewrite (BD eq_refl). change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
        destruct (DC_flush_pending c0 s1 HC0w H1) as (_ & _ & O2 & _).
        apply (ole_step _ s1 (flush_pending s1) O2 (fwT_flush_pending s1)).
        apply ole_strm. destruct (cs_avail_out (ds_strm (flush_pending s1)) =? 0); cbn [fst]; [apply strm_set_last_flush|].
        unfold dc_fin. change (negb (Z_BLOCK =? Z_FINISH)) with true. reflexivity.
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathg2_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|intros HH; discriminate HH]. intros _.
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|]. split; [exact W2|]. split; [destruct (pg2_wrap _ P) as [Ew|[Ew _]]; lia|]. split; [destruct (pg2_wrap _ P) as [Ew|[Ew _]]; lia|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFEF|]. split; [exact SAFE4|].
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      pose proof (BD eq_refl) as F5. rewrite F5. change (Z_BLOCK =? Z_PARTIAL_FLUSH) with false. change (negb (Z_BLOCK =? Z_BLOCK)) with false. cbv iota.
      unfold dc_fin. change (negb (Z_BLOCK =? Z_FINISH)) with true. cbv iota.
      destruct (DC_flush_pending c0 s1 HC0w H1) as (_ & _ & O2 & _).
      destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & FPOK & _).
      pose proof (PATG2_CF _ _ (CF_flush_pending s1) P1) as Pf.
      destruct (P2g2_facts (flush_pending s1) (conj HSf Pf)) as (_ & RAOf & _).
      pose proof (df_wrap _ (proj1 (proj1 (proj1 HSf)))) as RWf. pose proof (PATG2_wrap2 _ Pf) as W2f.
      split.
      { apply (ole_step _ s1 (flush_pending s1) O2 (fwT_flush_pending s1)). apply ole_strm.
        destruct (cs_avail_out (ds_strm (flush_pending s1)) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]. }
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      intros _. split; [reflexivity|]. split; [exact FPOK|]. split; [exact LBS1|].
      revert RAOf RWf W2f. generalize (flush_pending s1). intros s2 RAOf RWf W2f.
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst]; [apply strm_set_last_flush| reflexivity]|].
      split; [exact RAOf|].
      split; [intros E; rewrite E; reflexivity|].
      intros E. replace (cs_avail_out (ds_strm s2) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). cbn [fst].
      unfold fin_path. split; [apply ole_strm; reflexivity|]. split; [exact RWf|]. split; [exact W2f|].
      split; [intros _; reflexivity|]. split; [intros F4; discriminate F4|]. intros F4; discriminate F4.
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathg2_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  Lemma dc_hdr_skip2 : forall X, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
  Proof.
    intros X E1 E2. unfold dc_hdr, dc_gz.
    replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
  Qed.

  Lemma body_pathg2_ok : forall X, P2g2 X -> ds_pending X = 0 -> body_pathg2 inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g2_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (HST : ds_status X = 42 \/ ds_status X = 113 \/ ds_status X = 666) by exact (pg2_st _ P).
    assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false).
    { destruct (Z.eqb_spec (ds_status X) INIT_STATE) as [E|E]; [| reflexivity].
      destruct (pg2_wrap _ P) as [W|[_ F]]; [rewrite W; reflexivity | rewrite E in F; discriminate F]. }
    unfold body_pathg2, dc_body. rewrite E4.
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip2 X ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathg2_ok X PP Hp (fun _ => A0)) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ C; contradiction|]. split; [intros _ _; exact BP|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with true
          by (rewrite E6; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN); reflexivity).
        split; [apply (ole_err X Z_BUF_ERROR Z_BUF_ERROR)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ _; reflexivity|]. split; [intros _ C; contradiction|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
    - replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
        by (replace (ds_status X =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N6); reflexivity).
      destruct (Z.eq_dec (ds_status X) 113) as [E1|N1].
      + rewrite (dc_hdr_skip2 X ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathg2_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros _; exact BP|]. intros C; rewrite E1 in C; discriminate C.
      +
        assert (E : ds_status X = INIT_STATE) by (unfold INIT_STATE; lia).
        destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
        destruct (zhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
        destruct (DC_flush_pending c0 (zhdr_st X) HC0w H1) as (_ & _ & O2 & _).
        assert (Pz : PATG2 (flush_pending (zhdr_st X))).
        { apply (PATG2_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
          apply PATG2_busy; [exact (PATG2_PF _ _ Pt P)|].
          pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est. exact E. }
        destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
        assert (W1 : ds_wrap X = 1) by (destruct (pg2_wrap _ P) as [W|[_ F]]; [exact W| rewrite E in F; discriminate F]).
        pose proof (sv_adler _ _ V) as RAD. pose proof (df_level _ D) as RLV. pose proof (PATG2_strategy X P) as RSG.
        unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
        rewrite deflate_zlib_header_eq. cbv zeta.
        assert (BPK : ds_pending (flush_pending (zhdr_st X)) = 0 -> blocks_pathg2 inp flush (dc_blocks (flush_pending (zhdr_st X)) flush) (flush_pending (zhdr_st X))).
        { intros P0. apply (blocks_pathg2_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
        assert (EGZ : dc_gz (flush_pending (zhdr_st X)) flush = dc_blocks (flush_pending (zhdr_st X)) flush).
        { unfold dc_gz. rewrite Stz. reflexivity. }
        assert (FW5 : fwT (flush_pending (zhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_zhdr_g).
        revert O2 Stz RP5 BPK EGZ FPOK FW5. generalize (flush_pending (zhdr_st X)). intros X5 O2 Stz RP5 BPK EGZ FPOK FW5.
        assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
        { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
          - exact (proj1 (BPK P0)).
          - apply ole_strm. reflexivity. }
        assert (ER : (let '(s, r) := if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Some Z_OK) else (X5, None) in
                      match r with Some rc => (s, rc) | None => dc_gz s flush end)
                     = (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush)).
        { destruct (negb (ds_pending X5 =? 0)); [reflexivity| exact EGZ]. }
        rewrite ER.
        split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
        split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
        intros _.
        split; [exact W1|]. split; [exact WB|]. split; [exact RLV|]. split; [exact RSG|]. split; [exact RSS|].
        split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAD|]. split; [exact RAO|]. split; [exact FPOK|].
        split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
        split.
        * intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
        * intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathg2_ok : P2g2 s0 -> defl_pathg2 inp flush (deflate_core s0 flush) s0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_Zg_defl_pathi2 ()) [] "#&h'p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10p,2s0O1f0Q!s2+g001TS1!s-$oS12p,2c!sB%!sG%3S13g003DS14!sY,4Yp,3inpp,5flushg0067!s\&!s8%O2S15!sW%4S16f0Q13Q!si+f1!s5$1g007PS17!tD,O2S18g008eS19g009?S1:Q!s%$g009_S1;Q1;O2!s'$S1<Q!sD'!sG%:=S1=g00;KS1>Q1=O1O2Q!s0@O2S1?g00;mS1@!tm&Q!s0+O3S1AQ!u6%8Q1Af1!s-$1g00=BS1B!v1,>W!u;1C!s\&!sI'!s[%?nS1D!s[,AFS1E!sG+CQ16pB1000f0Q!sM+Q!sH/g00B]!s5$fCO2Q1!s}&DGS1Fg00DcS1Gg00EAS1Hg00F^S1I!uA'1S1JO2g00H7S1KQ1Jg00HSS1Lg00I0S1Mg00INS1Ng00J3S1O!sZ%PQ!s@$JXS1QQ!s%,!sD&RO1S1SO1S1TO1S1UO2S1VO2S1WO2S1X!tp%Q1FQ!tf$K=S1YQ!ta0ZO2Q1KQ1ZQ1V!wT%[!uJ%L[!yz'!vp&\!sp$9Q1;g00N5!v3+MQ1N!s%O!u0&]O1!s$%S1^!s1'!s9,_O1S1`O1S1aO3S1b!tJ/OSS1c!tM/!uv$dO3S1e!ug2PnS1f!ud'!u_%!s5'!uf+g!sZ2RLS1h!sZ1h!sZ3i!t^/Si!sE+!t{$j!s@+UDS1k!tx/!uM$lO3S1mO2S1nO2S1oO2S1pO2S1qO2S1rO2S1sO2S1t!yx&XQ1t!{4&!s1%1Q1[Q1s!s:&!s1%1Q1\Q1r!s:&!s1%1Q1bQ1q!s:&!s1%1Q1eQ1p!s:&!s1%1Q1gQ1o!s:&!s1%1Q1iQ1n!s:&!s1%1Q1jQ1m!s:&jQ1mg00Vd!v[+!#4'+Q1F!s3'!un$Q!xh/uO1S1vO2!{s$XI!}n,fRO3!wM+YbS1w!zj1xO2S1yg00[>!s[-SO3!w7+\YS1zQ1xQ1JO2S1{g00]6S1|!sD%^IS1}!s`$O1O2O3g00_cS1~g00`?S20Q!sD+Q20!sz%Q1{Q!se$f0O2O3i201apB0120f0g00aNS21!|6%O1p,3HINO6!s`2Q!sH,O2S22O3Q1~!s>$2!sM$!sS&f0O3i211z!t,$1!t,$beQ1;!sc&2S23g00d8!ss+!t7-23!uD$eS!v1%X!yP&Fg00fkS24!wE-25g00gIS26!{J-FQ!s5+Q!wa%S27g00h!{`%fY!sw'!wb%jBS28!se+S29!sC/kbS2:!sC-;!s@$zQ!sX+Q!sE0<g00m>S2=Q!|91]O1S2>!tY%?O2S2@!tR%29Q2@!zA%!s1&1Q2;Q2?!s:&!s1%!w#$!sw-!tS$2<Q2=f0Q!s}%!w-'Q1lf?O6!sG+Q1l!sH$S2A!z`$m[S2B!#:}$n9S2C!#;A$2Dg00oZS2EQ2Dg010:S2FQ2Fg010WS2G!tH&g0125S2Hg012RS2I!#=6,2JO2Q2H!|6,GO2S2KO2S2Lg013eS2MQ!t=$!sr$g014ES2NO4S2OQ!tE'5_S2Pg016=S2Qg016ZS2R!tJ,85S2SO2S2Tg019SS2UQ2Q!#>t+1:1S2VO2S2WO1S2XO2S2Yg01;ES2Z!sl$Q2NO2S2[!t?%Q2QQ1Z!tx&\Q!sJ&g01<\S2]O2S2^Q1:!u'$>Q1;O1!ts%>3!sN$!~}/>!{g$Df0Q!u['f2f0O4g01?KS2_f1!sT,i221ri232rcn10112200021012300S2`i241xi252s2n2001124000120125122S2an010!s#$20000S2b!s73c!s701Q2DQ11g01@cS2df!#?<'2e!s=%B7S2f!}4&!w5+!#;P&!#5B$uO1S2gO1S2h!},%iO3Q!s[:Q!#;d,R!#;L,2j!#51&!t4;!#>J$NQ!t8%k!#<2/2lO3S2m!|P%n!#9@&!#;1$y!}J$xg01BQg01C1!#3n/oO1S2p!s_%!#9%$1Q2mg01CQS2r!t`%!zu+2>O3S2sO1S2tO2S2uQ19Q2Df1!xH+g01CjS2v!s4%Q2[O3Q25O4S2wO3!#BO$Q2rQ2!vQ$xQ!#:}%1Q27!tJ'!}t%:!uy2`!u]%y!tw%z!sS$m!s+$!#5m$!zg$3S2{!t`&2!t`+Q!t[,^O3Q24!wv&|O4S2}!tc0{O1S2~!tT$!up&!tW/GO3S30O1S3!#D8$1DGS32g01E]S3!{\3S34O1S35!wK'FQ1GQ2Rg01G=S36Q!sE%7O1S38!#?_$38!#B=0!xc%T!xU039!uv$3:!tr$df3Q37!#7T%!u}%YQ1IQ!s}%;O1S3<!u,&=!v5&4!v5,33Q37!v,$OO1O2S3>Q1GO4S3?!v2/3=O1S3@g01HYS3A!#KQ0f4Q37O4!sT%O2!s$%!sb&30!vC%J!#Kr33B!t[5!wj,ZQ34Q2]O2S3CO3Q!wm$3D!ta0BO1S3EQ!t\74!t\,!s-3!tn1!s6,i261ppB0126Q2BQ2Eg01KPS3FQ2E!tw$EQ3FQ2FQ2Ff0Q!#7o$K!#>^$71b!s_$7p,3HFL!~Q+!#6s,L0S3!wH$H!sD4Q2VO3S3I!s<3IO3S3JO2S3KO2Q2fQ3HQ3K!tY2!s/$!tZ,S3Lf0Q3HQ2B!xJ$G!vj$!t?&f0Q3G!#4@,f0!tI$!s3,IO3O2!#>4,f!x~$MQ1Ff!#>a$S3NO2!tP7HQ2If!ve$Q2Hf2Q1G!vs$3i283HflpB1128i293HFL!s3$9i2:!u_%!vX$:S3O!#6$+3G!tw1Q3G!tx-!s4$!ty3Q3G!#@b$3G!#@[%g01MFS3PQ2E!tw2!sR$!tx$!sT$G!x~'0128!s+$9!ya+0!x@%fBO8i2;2H0!sF$;f0O1Q3K!w[$IQ3JQ!w=%I!w=&2VQ!uE/2V!uE22V!uE/2V!uE62V!#C%%V!uE&Q!u@82V!u@'2V!u@IDO8!u:/J!u%'I!u%1I!u%3I!u%0I!u%7I!u%&I!u%AI!u%+I!u%Vn20!#=M'11000!s'$!sFCi2<1opB212<Q!#C--M`!s2$fcO2!#H%$!{?&L!#I#$!s4&E!#6e$!#AF$f0Q2OQ!#>|2!#>l%!sO$!#<f,!#<9$!#;f&!sg&1!sg7Q!#;_-!#;W3!#;0-!#:z&!st&2!st9!#:p,~Q11Q31!s+$5!s+$:!uG03!sh8!#9H&!#9&&!sS&4!sS7S3QQ!#8~,3@!#7;3Q3Q!#8rAQ!#8^&!sQ$!#88+!#805!sH$!#81U!#7K$g01O<S3R!wo@c!wV$S3S!sj%S3T!w\Lc!wC-S3U!wF@c!w,$S3V!w01c!vlC!s_%!uw+S3WO2S3XO2S3YO2S3Z!tM'[!v{32c!v{$S3\!sI']!w%82c!w%-S3^O2S3_!s4'`O2S3a!s4'bO2S3cO2S3dO2S3eO2S3fO2S3g!sH'hO2S3iO2S3jO2S3kg01OWS3l!}3%pO2Q3RQ1XQ3jf^Q3RQ2qQ3ig01PkQ2oO1S3m!#3j&pO2S3ng01QPQ1PQ1UO2S3oQ1KQ1GQ1PO2S3p!sR&1U!#B/$1GQ1V!x{'S3q!s/'r!sN'!s\$sg01R8S3tg01RT!t&%f1O3pB0000i2=2H!#U[$=S3uQ3sQ3t!sf'!t'+pB1!sF$vf1Q3Pg01S8g01S^!t4'O2Q3peO1S3wQ3qp-0Q1;!s%%g01T?g01T_S3xg01UKg01V7S3y!sC%V`S3z!s1%WIS3{Q!s%$g01WhS3|!#DF%2Q!sU$Q!sP$!sH$|!s<%!s6%|O2O3O3g01XGO2g01Y3S3}Q3xO1O3S3~g01YSS40!s8$g01Z3S41Q1;Q!s+-g01ZQS42Q1;O1f3g01ZoS43Q1;f3O2O4f2Q!sC&O4f1!s2,g01[MS44!s5$g01[kS45g01\OS46!s;']:S47g01]YS48Q48g01^9S49g01^YS4:Q!sQ&Q47Q!sG$Q!sB$_=S4!vb&_hS4<!s1%`KS4=!v{$OO2S4>Q!s4&!#G{'!#Xh$4?O1O2S4@!v7$`n!sM-!#G5$4A!u4$aUS4BO7g01b5S4CQ48O1Q45!ta7Q!tx9Q!ts'bWS4D!t3$GO2S4Eg01c:S4FQ4>O4Q4BO7S4GQ!t2Ag01caS4H!tNTQ4EQ4FQ4@!t9&g01dES4I!sX7f5O6O7!tX,!t<:G!t?B>!t?$A!t?&O7O8O8O8g01di!s],9O2S4Jg01eKf0f!#>y%g01f=S4K!#EJ&g01f]f0f2O2Q4KO3dg01gI!vi%f1O3O4S4Li2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!~:$Ai2B4__x!#8x$Bi2C4__x3!s4$Ci2D4__p!sP%D!}t/!#AL%1z!tj%f1O3Q3MQ!#Gm'4O2f5!#G~-3O2S4MQ1Ff3f4!#:H+!s+212A!s+$B!s+$C!s+$Df0Q1WQ1JQ2pQ1xfAfDfcO7i2E7__arith!uM$Ei2F6__sat5!s6$Fi2G!s6%4!s6$G!s<'H4cstr!s4$HQ3RQ3TQ3hQ2uQ11Q2mQ2tQ3Sf0!s1&!#DY%l!ui&2EQ4KQ2PQ2Qf0Q2SO2Q2XO2O!vN%1g01ghS4N!#LV-2S4Og01hJS4PQ3IQ2WO2S4QQ2W!st$!s:$!t$1Q2l!t%$S4RQ2Uf1!#fD$f1Q3Ig01hmS4S!sX0!sM$Q4K!sN&4f0O1O2i2I1F!te$If0O1Q2rQ3IO1S4T!#E{&!s`'3F!s`$2!sS,i2J1ei2K1nn102127!#\{,J1012K!v]$7!s+$2!#ZT+f1!#E%'4KQ2Y!#E%'4KQ!#Pa%D!#E%+[Q!#]82!#D@%0127!ts$DQ2wO2Q2Yf0O6!t;$;i2L2F4!sJ$Li2M2E6!s2$Mf1f0O2!#G1'1012!t$&!#GO$Q2xg01iLS4U!tP$Y!#Fe%!#Fh$!u&%2P!sl%S4VQ3F!#J&'2Ef2!s6$S4W!s6&1!s6&XO2S4Y!#<M%4ZQ2fQ4X!sJ&0!sJ$!#PK'2Pf2f1O2S4[!sc&!#?u&4]Q4Y!sL,3!~K$3F!#AD&g01ih!tg'^f0!#Ie,1!vT$000i2N2b!x/%Ni2O2b!}i%!#do$EQ4]!|X$N!s+$Of0Q2TQ2XQ4N!#_W,!{3$4P!~7&!s>03S4_Q2TO2!s^$!zs$4_!ub/Q2X!uJ&`O2f1Q4_g01jJ!xy,!vl$4`Q4OQ!{a8!{M%!sj&a!{Q$!zd&3FO2S4b!{/-4TQ!{g+!z|&!s_&cf9Q3R!}p%!{m$4O1!{=/!{371!{32O3i2P1E!s[$P!|G'4_O1g01jd!tE&3F!uH,b!zp&P!t061!|=7O3!{0%O4!st,!|9-!#N<'!#L{I1!|W9!#L{M2!sh8!#L{93!sS7S4d!#I5B4d!#L{K4d!#L{B4d!#L{I!#3P$R!vjFb!#L1-4e!vT@b!v;6b!#L-Cb!uwL2b!uwC2b!uw>S4fO2S4gO2S4hO2S4iO2f\!|$$7Q4if=!s1$zQ4hQ3mQ3nQ3oQ3rQ3uQ3vQ3wQ3q!#=z%3~Q!#GB%!#G7&!#G+%!s632!#GW-Q!#GC$2O2!#GA-S4j!s5/O4O4Q!#GC%!#E'VQ4<!s+$!#F9$!#m6$]O1S4k!#FA$lQ4>O3Q4Fg01k>!sQ$!#EW$lO2!s1&2>O2O3!#C&%!#ESAQ!#EuC!#EYGl!t<4!#E7_!u=%yO2!#E?1Q4JQ4L!#D<$!#D0$!#D#$!{v$A!s+$B!xQ&1FQ1z!#9S$Q2AO2Q3MQ4MQ11Q!#C3%!t-%!#C4Af0!#{=6f8f:f>O!#Bm$E!#B]$!#Bi-!#Ba+1mQ4gfCQ3RQ4eQ4fQ2{!#BX%1GQ!#BX%!#4/%!#BX$1GO2Q2^Q!#uJ2!}{&0121!#?#&}O2Q1Zf0O6i2Q2A!#>M$QQ2~Q!#>H%\Q3F!v+'!#>H'Q!#<_&m!#>H%!#o|%f2f1O3S4nO1S4o!|~'p!sF,1f0O3S4qO!sq-!#>6%r!#:E%s!s]'tQ4o!sL,!#>65ka!tU'u!#>6:R1y!uH$R!s+$4S4v!uB&4t!wb$R!s+$4S4wf0!#s2$!#U9$!#9x3\!#9x4!#9&=1!wD8!#9&9!wq8S4x!#9&Cx!#9&Lx!#9&Cx!#619!#^_%lBS4y!#qg/fy!#5v>!#VF%!#5x+3!xm$O2S4z!#50C!~Ue1v!~U+S4{!#3YE!t#@!#3P$5O2Q!#TC-Q4{O7!#3UBS4|!|I'FQ1G!zm%}Q1Ff0!#j3&!sB%25f1O2Q3N!#\&/AS4~f!w9,IO2!#35@O4Q10Q34O1Q3R!z`9!$&y2!{4$!s:/O2S50Q2UQ2Q!#{+02S51O1Q2EQ50Q2QQ!#y;$!#|?'!sx&3>g01mjS52!#X+$nLS53O2S54O4!sQ3!w^$!tB$4!{e255!t6'P!#O]%1J!tR&6g01o\S57g0209S58!v='O1Q58!$42+O1S59O2S5:O2S5;Q2XO2S5<!uc';Q50Q3C!ta1f1Q!u-$f0O2O4i2S1s!$+|2S123S5=!uA34!uA,S5>!uD3?!#kT2`!$,{75@!#3'45@!~gC!s\%!~gH5@!~gC5@!~g6Q31!#8^%51Q3FQ4vQ4wf0!y50!#67851!#675!zOE!z?$f0O1Q55Q!v\J!vY5!t$=1!t$PS5A!wJDA!wJ8!#6<$21JQ34f!~K'0!$&g$5B!#vL,:!s:&C!$&v$5DQ3=O2S5E!sZ%5BQ5!vZH55!u:<F!yr6F!uNDF!uN6S5Gf0!tb%g0231!$P~-3HC0Q34g024TS5HQ!$QD-Q34O3S5IQ14!$-f$5Jf7O3O!$/3$!sO07O3S5K!uh,!ut%!#6E&Q5CO2Q1FQ5C!vY$!sr$L!ti%!#_M$!#~V$8Q2R!sD&NO3!s?+g024oS5O!w:$Q5O!sI&P!sI-Q1f!sD%1f!sD$!#{0'1HQ3;O1Q1HQ1I!s_&QO1S5RO3S5S!vA'O2S5TO2S5U!x/&KQ5UQ!vV%!s1$!uP%5T!s:%!s1%3lQ37g026HQ5K!vC$7O1f:O3!$'u$!uK'g026cS5VO3S5W!s?28?S5XO3S5Y!uz-SO3S5ZO2S5[!sp%5WQ5[Q3:f0Q5W!#Dz%5V!#:G%4}Q1Kf0Q!$2r$!#D]$S5\!#>+;!#>%3!#L4$!#=|+!#hc\!#<g$iO2S5]!#<d'!s^?5]g029[S5^!sc&39O2S5_!#Iy'!#=D:!yq,2i!#s+$2i!ux&f0!#<b@!zT-V!sa%5V!sa&eQ38!#`'$!#X~'5[!wG$YQ5Z!wG&Y!wG'XQ!w+~!w+DjO2S5`!w+I`Q5^Q!vtQj!vt&j!vtUX!vt&X!vt>Z!#hZ&S!vc~!vcElO2S5a!vcIa!vcUl!vc&l!vcT2S!sa&S!vc<!$/oX!t7$<Q3:Q3@g02:BS5bQ37f<!{M$DQ3=Q5Df;Q5Df0i2T2X!sx%T!$34$=Q4SQ5Df2!#k\$!sA,!t;000!s3&O3i2U2A!sN%U!#\78_Q37!#D@'2!#:\,Q2C!v--Rf!$Z8'!s2%!v6&!$C$+1YQ1If1O1!$C&%O1!t<7f2!t;,f2!t:+3RQ!$C&3f2!t@-2!t@+S5cQ!#A@@Q!tZ&2!#FS$d!#G/%e!#EZ23f2!$BV+Q!#H?4f2!#H>:!#>s9!#@A'!v/$!tG%3S5f!#B>A!t~'3!vZ'2S5g!t{53!$DS,5h!t~73!t~RS5i!$D%+5hQ1GO4!#fh+rQ5f!x375if3!#@q-S5jO2f6Q3RQ5cQ5jf1Q4N!ut&2Q4PQ5fQ5eO2Q5gQ!#kp$!yG/4!yG+!xD@!$LI+!v/,6!v//k!v/76!x/S6!x//!to%6!to+S5l!x8@f!#OB33f!$IP-5m!tr77!w{Tn!w{-m!w{$S5o!w~0lO1S5p!x%6nf!#Et/f!ua15!ua-qQ3RQ2d!t9-kQ53O4S5r!vD'!v,+!t]/!sJ%sQ!t`,S5tQ!t[8sf7O4S5u!sM'vO2g02<0Q5rf6Q3Pg02=IS5w!wL'2O3!y{$tQ5vQ5l!#_z%5oO2i2V2_HpB012VQ5pQ4SQ5uf0!#{4$i2W1C!sB$WO4O!#x<$U!#qC&5q!#UR$2dQ2_f6!#4K,6O2S5x!u^1_f!#6&,S5y!u\$S5z!u8'{!u_9y!w<,S5|O2Q5HQ!t%%!$WC,f6O1Q2iO3S5}!s>5jO3S5~!s;2lO3S6!x7$!#69/1H!zv+S6!#6A%6!$jf&Q11Q60!#7],!sS$7!xh,62!#bL%!uf$!#V++2S63!xX,!$P7,f8Q2]!wc$2|!#3F+!zL&!t<%62g02>bS64!v9263f8!v9'!sX,5~Q!sP4!vc/Q5}Q36g02@BS65!u3&2C!#6y,Of8!$WZ%O!#KS$!{O+c!s@%d!s;&!vR&g02AZS66f8!#9j$FQ!s2%Q1MQ4kO1S67!w,3g02C4S68!sY-8!tD0!w]4h!sQ'K!s2&!wY-!#;;%:!sI'!s8%z!s8&!tU$?O1S69O2Q2y!#4T/k!sH%l!uH4DQS6:Q1I!sz$1S6;!xy&;Q1LQ1P!tw$^O1O2S6<!t|5Y!s`-=!s`&=!u$-32Q65!sG%!t[,!#>Z%!zm$6>!sw02:!#?%,!s2$Q!tE%S6?Q!#8I$63f!$I:&!$[>+f0!zX+@O1S6A!z[,9!z[/B!z[,33f1!#=p,1GO4S6C!#5x'6@!yu56Bf1!#Tf2!s$9i2X2X!#nE$X!sV3!$/U%!#4U${Q5|Q5lQ4SQ5!#o|$!#C9&WQ5pf5f1O!$&7$V!#4E0!#~5,1!#~5&!$#?34O4i2Y3BPK!s_$Yi2Z4RST!t-%Z!s+$5Q37!#mX$!sZ$Y!s+$Zi2[3_!$SN%[i2\4FPO!sj%\!$-t'1100!$-t5!t{%!sL?2120i2]3Hor!sS$]i2^3PPf!s3$^!$/|>212!#_a$!#^'I!$'0$!#]&M6D!#Zn46D!#ZnB!s\%!y-2eQ51!$2b-_2PN!uX$_Q30!#sq0!#b&,!uA=2Qf!#C}$!uHRE!#b{B6E!#b{10121Q5<Q2E!$/7$f0O2S6F!tp$EQ5<f0O3S6GQ2EQ6G!u4Ff2Q5=Q!#f>2!u#<H!u#DH!u#0i2`3ERKpB112`f!#uZ&5<Q4KO3S6IQ3R!tp>5=!tW<J!tWDJ!tW$S6K!sK'B!#?U%3D!vg&VQ3EQ4SQ6Kf0Q2!$7b04V!tq$!s7+f!$Af$S6L!s6&1!s6&M!$&E'6NQ11Q6M!sG&0!sG$O!$7V&4[!sW&O!#4r&O!t',3!t;%6L!ss'g02Ek!||%f!#P%-!#x8'!u7$!zr%OS6!$<o$EQ6N!$7?-S6Qf0Q5;Q2Xf2!uB-Q5;!tZ&R!s7&2X!s7&SO2S6T!u>$RQ6SQ3Bf0!s1&6PQ!sv%6Q5:!sv26!se&U!s7':!s7&V!}f%6UQ6V!ss&!s1%!tH$1;!#oK%3S6W!su$FQ!#oD09O2S6XQ4TO2S6Y!sW$!#},,4m!vV%4n!wI'ZQ4q!sC'r!tR&[!w7'[!tB%f3f2O3S6\!w1+FL!w1?i2a1m!w0$!$Qu$K!tU&6Z!w,$a!s+$Kf0!uB%f!$77'Q3RQ!u2$!u,35!#7{$2S6]!y{&F!#~R$!u<'^Q1F!sI'_!s[,!#~v$6`!uN&!$V<%Q6a!$G,$2!yS-Fl!ySD!uC2^!uC2!wN2f1O3S6b!uP'I!$~j$!||+1!$FM&!#5c$0!$e,$!|2%!t6$:f7Q2Vf0!$CW'!#vm%V!sP&S6c!v&&~!{/$c!{8%p-0f0g02GLS6dQ3tn01127!#4U&!t$$Jg02GiS6eQ4K!t-$6d!~3$d!v^%f!#82&b2E!w_%!$>;%Q4Te!#<s$c2E!~o%ci2d2E!#=i$d!#;210!#;21`!s~%!sR$!sx%`!sX=S6g!s[/!#LB$e2N!$'+$e!#>z%`!xY'<!$+H$6h!#5u/2_Q34!#Af-i!$\v$6j!#5]>i!#76,!sr$1Q6WQ6YQ6jf0!s1&11!zg&!s:%X!$AJ%6jQ!#5l'4ZQ4]Q4\!$FB+3!$@B%W!#v2'4^!#4ZFk!s{&4Z!#4Z0l!#4Z':O3S6m!t8+Q5;!v-&nQ4`O2S6oQ2fQ!s4$!xU$Q6nQ6kQ!sh%6Q5:!zk%p!sh-6!sh&q!#4O+!s7%rO2S6s!sv$qQ6r!sv&q!}i,4pQ4tQ4sQ2rQ6\O1!ub'u!ub>!$0K&6t!sn&4p!$0K/6u!#34'!tx$v!t'$WO1S6w!zz'f?!#EC$212d!z%-d!#HE$r!#3Z26]!wU%1Kf1f2O2S6x!#3T&yQ1Kf0f1!#:%'6`!us&!#RT%Q6zQ1Kf2f3!#3H,HE!#3HC!u]+{!#3K&y!u]1|Q6bQ1KQ59!#3U/O2S6}!#i%:!$Ul+!#i23!$_12!$>n4z!$>R0!$>o/6~!$?>2!sd,jO4S70!sc1!$?5`=Q1;Q2hO2S71Q4F!s7'kO2S72!$>cJ!t0?72Q5^Q71!sr4!$\w84O6S73!$=dJ!s+$!$Z?,6_Q6xf!#U</!$0|$!s+$!$YT$DS74f0Q6d!#913@f5O5S7!$=OA!s+$c!{Q-c!#kJA!#7$-`f0O1S76!$O{84aQ6d!ts$b!$Or$!#9y'4K!$OT&77!}0&9!#\b$!#8#,!$P6+c!#:=%!#L+&!#:B+Q3tQ6d!#:=6Q6eQ3F!#:8&!#:-&!t,%S78!t0,!$Xj:f2O1!s[$!#PH%!sa%!v;IO2i2f2R!#<r$fi2g2R!sf%g!#:}>012;i2h2R!#;Q$h!sRCQ3EQ5bQ34f5f4!#>/%V!#:s&!v2&1020101f0!uC&!to%7Q!#MwJQ1G!#MxU79!#JFB79!#Kw/e!$EF,0O6i2i2P!u\%iO4!t{$!$8qJ!u/+5L!u/-2!$7J05R!#k&$5:!$a1%!#NL6!uaJ:!#R}47:!#R}B!s\%!$1=3!sV%!$5a07:!vjD:!$AJ7e!vV<2a!u&52a!$RYCa!u&L2a!$RYCa!u&9i2j3PP!zj%jQ2\!#V,-k2A!#@]$k!$Q0$O4O4!$b41l2N!$[;$l!sG+11Q2nQ3kO2S7;!#i$&!%SX%2S7<Q7;!sJ+Q7<f0!s1&11!$x#$!s:%!s1%11!$x0$!sN&!s1$11!$hJ%!s:$!s1$g02HeS7=!$_f-lO2g02IES7>Q2mQ2rQ2mO1S7?O2Q!s9%7?!s}&mQ7=!vG,>!sG&sQ2t!s1-!sR&s!$ii/6d!$ii&f0f5O1i2m2C!#4$$mi2n2C!#3`$n!#3`5!s-%!$e=+eQ2xf7!#zO$!%V3$[Q3f!v'&!s1$11Q27Q3e!tX&!s1$11Q2zQ3d!s:&!s1$11Q1mQ3c!sb&!s1$11Q3UQ3b!vS&!s1%=!%H='7@!u^${Q2~O2S7A!s4+!s~&{Q2B!y~$}!s+$e!u+$6S7Bg02IeS7C!$7D$2]Q2|O3Q2c!#b>%!$#l$Q!#:T$DQ2~f3!uX%a!t`$[Q3`!t`&!s1%=!$E/27EQ7>Q30Q31O2S7F!s4+!s]&0!sw'_!sw$]Q3^!s@&!s1$!#\0$6FQ!#[q'7<pB112`S7Gf1Q6I!#UF+;Q2Xf1O3Q6TQ!#L60Q3B!uv&3DQ!uj$K=S7HQ3D!$:\&g02LVQ34!s%$PQ5wQ5QO2O3S7IQ3P!$9P$N3S7J!$8g$7KO2S7LQ7C!%?b$!vT$O6Q2cf5!vV%i2o2R!#dw$o!#9V$S7MQ6h!#LI0d!#LI5d!#LI'6kQ6lQ6mQ!#Jg;Q6pQ!#J466tQ6uQ6vQ!#Hv':fl!#Hv@6{Q!#G-$!#Fqc!#F,'70O4f2Q6~!#E{g!$}c%u!%%7$S7NQ4F!#E-6!#EzV1Q5^Q7N!sr3!#E_RQ74Q!#Dm&i2p!$w,$8!s6$pi2q!s6%!#AT$q!s<%!s+$!#E%e!#D~8!%9D0Q2PQ2TQ2U!$-m%!$t7<10!%9QQ!t%,4!t%=!$h6+7O!$kdC!sx,5!sx<!$Ym8!s`,6!s`;S7P!#?VCP!#?VLP!#?VCPQ!%9{LQ!v<A!tg%!un@7!un=!%<kC7!%<k<S7R!uq4!%<nC7!%<n>Q!sx5!uA28!uA=S!tI-S7T!tL9S!tL6Q!sS:!tI29!z6=!#]?+!#N_&f9!#N^%!#O#'i2r3RK2!s3$ri2s3RK1!s3$si2t3PG!s@%ti2u3PG!s@%ui2v3PGO!s3$vi2w4EBUF!s4$wi2x3PO!#n_$xi2y4PER!#Wf$y!#P9$!~J:Q!%%V$!va9U!~NV7U!~$0V!zj@U!#Ia5U!zADU!zA>W!zA4U!xv0X!xv9U!w{-S7Y!sv,Z!s1,[!}@5VQ7[Q7WQ7ZQ7XQ7YQ!#T+'A!y6%pB!#T+'!#y~$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$!$i0$!#T\'!x$;!%,v$!x$9\!x$W\!x$0]!x$@\!x$6\!x$D\!x$>^!x$4\!x$0_!x$9\!x$0`!sv,a!s1,b!x$5]Q7bQ7^Q7aQ7_Q7`Q!#Wh%!wlX!$%^:S7cfofnfSfRfKfJfCfBf2O9pB!#XSX!sR$!$$P$!#XEC!s+$!#X?FeQ3EQ7H!#O$&Q34Q7IQ7LQ5H!#O?$Q34!$/0%!$7p&5N!$8+$7d!s:1jO3S7e!s7-lO3S7fO!$1G25R!$0J$5R!$1;,7f!$09+!#VL$3S7gO1Q!%J}&!x$&!sQ%7g!$/_4!%K-%S7h!sW4eQ!s;'Q7dQ36Q65!#Hw%i!$6n2P!$6j8!sU$!$6k3Q6!%eN%7jO2Q1FQ7jQ!$6^4Q68!sL&k!sL&k!$6Y=!sQ&!$OX%7l!$6Y35L!s4,zQ5LQ!$6I7!u#&!$6J1Q6:Q5QO1S7m!t-&mQ!$618!sL%n!sL&n!$6,0!vU$11Q!$5o$!$5L'2cf!$5L%!$52+cQ!$4^A2c!$4^J!{l$!$4X;O6S7oi2z3N!#Mn%!%{Q$!#`FA!~S/!|<'1!$2n9!sL$i!#QE$1!tE%Q3Z!v1$5Q3Y!#QN%!s1$!#6&$3X!s:&!s1$11Q3VQ3W!s:&VQ3Wg02OCS7pp,2c0Q34p,4HC0wQ5HQ!&5m%!}4$S7q!xF$?Q1@!y5&r!&4T/7sQ5HQ5IQ5JQ!$wT1p+02;!$Xf;4|Q!$sn-p+01KO!$sq-!#KH$!#KT/O4O3O3!#[O$!tt+7O2S7t!z?'!tw%7O1Q7rO3S7uQ11g02PfQ34!sR&v!sR':!s%U<Q1;O2S7wQ!&8['!s'f!tQO7wQ20O2!s'G!t0,!s:71;O2O2g02R>S7x!vR&xQ!$hH&!$i|'MQ!$j&+!#4W$L!$Py%9Q2CQ37Q3!$RO+!sK'g02SYS7y!s}&y!s}-19Q20g02U6S7z!sF&z!sF-5S!#3P&w!$im%w!~q$!%f%$!s$/S7{O2S7|O2S7}O2S7~Q11Q7tQ7}!{P%!s1%11Q7uQ7|!s:&!s1$11Q7vQ7{!s:&!s1%!#:%,7g02V!#Ym'7Q7If1O5g02X4Q1;Q7J!u/&KQ7Kg02X!$la$Q7LO6f>O6i2{3_H!#`0${i2|!$iK&|!$>7>!#<''[!sLH!$?'=S8!#3>-{i2}3OL!tP%}!#3q>!tPmi2~2P!#tK$~!sR$_!#?O'12S!$Br5S!sL$!#A-%!#5eGk!sxH!#At%!ulCi303_H!vA$30!usH{!x9~!x9-!ug'212l!sR$Lf0O1!%R#%2DQ2wQ7BQ!#dT'NQ25!#dT$7Q!%G_'3!%G_%6!sg,!vVDM!t5$7?!#hb:!$HH+!$7?$!#hVK!#:[%!#hV~!#hV,@Q!#h@3!#gSFEQ!#g6b7Gf1Q!#e-m!#}/47cflfk!#IX~!#IXi!%tb$!#AJ~!#AJiQ!#AE77qQ!#@sA8!#@sNHO!%5fC!#@s%7~Q!#7n0!s+$!#7g~!#7g,!tF$!#7a~!#7akp!#7Z~!#7Zci312N6!tr$1!ulH!#U9%!xTH!uFx!t@5f0O4i324RESTpB2132Q2L!#}A+Q15g02Z4!{~0!&#r$!$'a$!&S9%!#Ty$!%zN<15!#\%U15!%XhI15!#[~415!#[~B!s\%!#k3G15!#h@B15Q!#k3L!s6,eQ16ei333Pd3!wE$3!ye$3i343Pd!#@B$4!#74Bi353Pd1!sS$5!sS?2!sS$63RLF!t;$6i372N2!s2$7!s+/i382N1!s2$!#sO$8i393LB!{,$39i3:2W!s2%:!tkE;3RS!sS%;!zl2!sS6<3RLA!sS$<!sSE=2WB!sR$=!sRE>3HSZ!sS$>!sSE?3TIE!sS$?!sSE@3RAO!sS$@!sSEA3RAI!sS$A!sS?2120i3B1V!sQ$Bi3C2XX!s2$Ci3D1D!s1$D!wBC!xzEE1K!sq$Ei3F1H!s1$F!s\EG1P!sQ$Gi3H2H!xJ%H!s]A3Fi3I2P!s^%Io").
Qed.

End PathProofG2.

Section Api2.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG2 ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

  Lemma api2_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma api2_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma api2_P2g : P2g2 c0 d0 d0. Proof. split; [split; [exact api2_DC0| reflexivity]| exact (PATG2_set_strm ds c0 P)]. Qed.

  Theorem defl_pathg2_intro : defl_pathg2 (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    apply (defl_pathg2_ok (zc_input zc) flush c0 d0 api2_HC0 eq_refl (proj1 (proj1 api2_DC0)) HFL).
    - exact HAO. - reflexivity. - exact HIL. - exact HB. - exact HWS. - exact HHS. - exact HLBS. - exact api2_P2g.
  Qed.

End Api2.

