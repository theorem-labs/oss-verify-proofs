(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pathi2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 132 of its 288 lines of code are new or changed and 549 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Br_cf_s5.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(** * GzDA.Br_cf_s5: the source's config-field and block-state lemmas for the block functions (copied)

    Copied unchanged from the source's bridge, which the gzio kit does not carry: its P/Zg_defl_pathi.v lines
    20-168 ([CF_stored], [sto_bstate], [slow_frames5] at flush 0/4/5, the header [fwT] lemmas) and
    P/Zg_defl_pathi2.v lines 16-188 ([CF_fast], [fast_bstate], [CF_deflate_tail], ...).  [GzDA.Br_cf] adds
    deflate_slow at any flush, deflate_huff and deflate_rle. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeG RefDeflSafeT RefDeflSafeFB RefDeflSafeLF RefDeflSafeF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel FlushBlockModel RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM RefDeflFast1 RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundFw BoundSlow BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Br_cf_s5 () := KReplay.lz_vm "##Y<I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic2eq!s@4!s`-prod00C!vZp7BoundFw2CFC!w[}?set_block_start!vw=leb!tV~9ds_w_size!t3~:set_insert!t4~<set_str!vn%!uD~set_window!t4~;set_matches!|g@2!sD=8positive!sKI3!uEq6ZIface7arr_upd!{'~!{'$!wWv!u8&9arr_slic!|2~e8cs_inpu!zx~e7ds_strm!#3s<su!#3s~:cs_next_in!|H~;!u\%!~e~!~e$>!z3+!#6=$!#7g<t!vr~e:ds!#3,&!{cx8arr_bli!#:@=ad!~;~!~;$!#92v:!t3&Blk3MIN!v[x6wrap3!#6{,!#@i11!tDq>RefDeflStored67st_wupd!#CY;3orb!tP~d54t_mb!}:~>ds!#A{/!#DW;andb!|,yZ_FINISH!t+x:Z_NO_FLU!t-s!#6/0cs_avail!#7>s!x}26t_have!zN=fst!#Lwp9!u^&Lz;!y>+te00K!#Jq@!}Nr!tT,=flush_pending!t4q5Trees?tr_s!w5$!|$%!u`<6option01K!w8~!w8+3!t4~!t4,1C!#6h68eq_ind_r!sD<tran!#<,q?FlushBlockModelAk_!w`K!#Ro$!zBp4GzDA8Br_cf_s58keeps_!#R?r9BoundSlow@CF_!{P~!#;-18st_final".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma keeps_CF : keeps CF true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma CF_read_buf : forall s dst n, CF (fst (read_buf s dst n)) = CF s.
Proof. intros s dst n. apply CF_split; [apply CF4_read_buf | apply fwT_read_buf]. Qed.

Lemma CF_rdo : forall x len, CF (st_rdo x len) = CF x.
Proof.
  intros x len. unfold st_rdo. destruct (negb (len =? 0)); [|reflexivity].
  pose proof (CF_read_buf x RB_next_out len) as H.
  destruct (read_buf x RB_next_out len) as [x' k]. cbn [fst] in H. etransitivity; [|exact H]. reflexivity.
Qed.

Lemma CF_copy : forall x left len, CF (fst (st_copy x left len)) = CF x.
Proof. intros x left len. unfold st_copy. destruct (negb (left =? 0)); reflexivity. Qed.

Lemma CF_emit1 : forall x fl, CF (st_emit1 x fl) = CF x.
Proof.
  intros x fl. unfold st_emit1. rewrite CF_flush_pending. unfold sb_patch. cbv zeta.
  rewrite (k_pending_buf CF true true keeps_CF eq_refl). apply (k_tr_stored_block CF true true keeps_CF eq_refl).
Qed.

Lemma CF_trip : forall s flush, CF (st_trip s flush) = CF s.
Proof. intros s flush. unfold st_trip. rewrite CF_rdo, CF_copy. apply CF_emit1. Qed.

Lemma CF_sloop : forall fuel s flush mb, CF (fst (deflate_stored_loop fuel s flush mb)) = CF s.
Proof.
  induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [reflexivity|].
  destruct (sb_lastv s flush =? 0); [rewrite IH|cbn [fst]]; apply CF_trip.
Qed.

Lemma CF_hw : forall s, CF (hw_st s) = CF s.
Proof. intros s. unfold hw_st. destruct (_ <? _); reflexivity. Qed.

Lemma CF_wupd : forall s used, CF (st_wupd s used) = CF s.
Proof.
  ltac2:(KReplay.run1z (kr_t_Br_cf_s5 ()) [] "##Z,p%1p%2p'2g0000S10g001[S11g0029g002Wf0g0034S12O2O1g003RS13Q13g0042S14g004LS15Q!s%,1Q11O2!s'2S16g004lS17Q13Q10!t$$6ES18!s6%g0080S19g008MS1:f3O1f2O2g00:2S1;g00;XS1<g00=@S1=g00>fS1>f3g00@MS1?g00@kg00APS1@O1O1S1AO2S1Bg00B5S1CQ!uP$CRS1DQ1BO1Q12g00E7S1E!sA%FVS1Fg00H:S1G!sI$S1H!um$I]S1Ig00J:S1JQ1HO1Q1:!sH&KO2Q1KO4O4O2S1L!s?$LO!uj$Mg00K`S1NQ1MO!v%$;Q1<Q1=!uj%Q19Q!s}$MGS1Of3O1Q1Nf3O1O2f2O2S1P!v:+O1S1QQ1N!s_'Qg00ONS1R!ss$<f3Q1I!sc&Q!v[%O!sh$Sg00Q4S1T!w^$DQ1SO1S1UQ12Q1U!ty$S!tD$!s-$O6O2S1VO1S1WQ1AO2Q1>Q1Vg00RRS1XQ1WQ1?Q!v{$2O2Q1Vn010!s#$20101S1YO1S1Zg00RoS1[Q1Y!uk+YQ1ZO2Q1Y!sY1f3!s600S1\Q!wo$!tz$\!ti&!s-$E!s<$FQ1G!s7$S1]O1!uk$JQ1]!yB%f2!wL'^Q1X!sa$^!s@%O2S1_!s:$[Q1_O1S1`g00TTS1af2g00V1S1b!st$:!sF$Q1`O2!u]%O2!u\3c!t$$c!wm$!u62O1Q17!wD$3f!xM%:f2O1f!u}$3!s%$4Q16Q17Q!{_'f0!y+->f4!w?$S1d!u~-d!zj$!uy1dO1S1e!uy,e!zQ&!s>$fO2Q1f!v''g!s?$g!zQ%h!u3$h!zL<Q1Of4!zG%4!uX%!u1&0Q!z?1Q!z:+4!z:&!s]$:!s]%O2S1iQ!z5,iO1S1j!u<$j!t]$i!xJ&i!z5'kO1S1l!z5,k!wu$l!z01k!wR3mO1S1n!xE$m!uJ+mQ1nO2Q1m!sT3of4!z-3p!w--p!tb&p!z-3pO1S1q!w3,qO1f3!v:$!w%&r!z-'r!s@%O2S1s!z-'sO1S1tQ1af3Q!y|,sO1Q1t!y|=u!sv$u!sE$!yl$4!yl%g00WMS1v!y]%!~H%Q!#30%!yu2!xM0f0!x5B5!x5&5!x5%5!yF%wO2S1x!x8-xO1S1y!x8$y!u?$x!vT&x!x8'zO1S1{!x8,z!v#${!x81z!uf3|O1S1}!vO$|!x8+|Q1}O2Q1|!#3=15!x53~!x5-~!t_&~!x53~O1S20!x5+20O1f4O2f4!x5&21!x5&21!s@%O2S22!x5&22O1S23Q1af4!x5,22O1Q23!x5,S24!sh$4!x#,5!~m'QQ1R!|4%A!~n9!}F2!wo,f0!vh$!wn$6!wn&6!wn%6!wn$25O2!wk+!sA%2!s0+!sK$Q25!we$26!uG$R!sA%!wY,S27Q26!vv-000S28O1S29!uv$8!w\'28Q29O2Q28!x222:!wL,2:!wL%2:O1S2;!wO0!s:%<!wO,<O1f5O2f5!wO%Q1XQ2;f5O2S2=O!wG+!s\$>Q1af5!wG-:O1Q2>!wG,Q2=!w?'6!w?-wQ1[!{:&2?!|;H;!w9,7!w9&7!vl%7!sm%@!w9/7!w9+!sK,Q2@!w9%A!w9&7!w93BQ!sl$2B!w>3C!vh-C!vh&CO1S2D!vh1!s:$E!vh,EO1f6O2f6!vh-Df!tS$F!vh,!s\$GQ1af6!vh-CO1Q2G!vh/F!vh'7!vh'!#3}&!z4&H!vb:;Q27Q2!x/$I!u@-I!u@&IO1S2J!u@1!s:$K!u@,K!y&6J!y&%L!u@,!s\$M!y&3IO1Q2M!u@/L!y&0eQ!u0;27!t}-7!t}&7O1S2N!t}1!s:$O!t},O!t}6N!t}%P!t},!s\$Q!t}3!yA$Q!t}/P!t}1i201bn0112001!|{%pB2120!#3EE!{&%!#7h+!#8-$2!s0+:!s,%w!zh%R!zh&5!zh3SO1S2T!u;$S!~g+SQ2TO2Q2S!#7512U!vd-U!vd&UO1S2V!vd1!s:$W!vd,W!#780!vd$Vf4O2S2X!vd,!s\$Y!#702UO1Q2Y!vd/X!#7$/eQ!~WL2A!}N&A!}N3Z!uO-Z!uO&ZO1S2[!uO1!s:$\!uO,\!}N6[!}N%]!uO,!s\$^!}N3ZO1Q2^!uO/]!}N3!}??6!}?&_!u1-_!u1&_O1S2`!u11!s:$a!u1,a!{@6`!{@%b!u1,!s\$c!{@3_O1Q2c!u1/b!}?K6!t}-6!t}&6O1S2d!t}1!s:$!#G/+2e!t}6d!t}%f!t},!s\$g!t}36O1Q2g!t}/f!t}1!}:Y2RO1S2h!tG$R!|K+RQ2hO2Q2R!|K3i!up-!#GM%2iO1S2j!up1!s:$k!up,k!|K6j!|K%l!up,!s\$m!|K3iO1Q2m!up/l!|K1!upNo!#Bj,o!u6%!s-%!#Bj-oO1S2n!u3,n!#Gy12oQ!#Bj%o!#Gy'2p!u;'pO1S2q!#Gy12pO1Q2q!u;,S2r!sh$rO!#Bj'4!z4%!#:f'4O1O2!uR00!uR%!s:-0!uf,!s]'2!s];!v1+g00Wgf1f0!tH'1!#7p%14usedpB0121i221s!s1$2o").
Qed.

Lemma CF_slide3 : forall s have, CF (fst (st_slide3 s have)) = CF s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); cbn [fst]; [|reflexivity].
  dsred. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s - ds_w_size s <? ds_insert s); dsred; reflexivity.
Qed.

Lemma CF_fillw : forall s have, CF (st_fillw s have) = CF s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  pose proof (CF_read_buf s (RB_window (ds_strstart s)) have) as ER.
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [x k]. cbn [fst] in ER.
  etransitivity; [|exact ER]. reflexivity.
Qed.

Lemma CF_final : forall s flush, CF (fst (st_final s flush)) = CF s.
Proof.
  ltac2:(KReplay.run1z (kr_t_Br_cf_s5 ()) [] "##7wp%1p'2g0000S10g001[S11g00YLS12g0080S13g00Yif1O1g00V1S14g00I]S15g00K`S16!sB&[KS17f1O1O2O1S18O2g00]5S19Q!s%&2g0029S1:g002WS1;Q18g0034S1<O2O1Q1;f0g00]SS1=O2S1>O2Q1:!s='_!t$$O2Q1;g00`QS1?g00H:S1@!tE$1Q1<O2S1AO2Q13!t&%b8S1B!tc&2O2S1Cg003RS1DQ1Dg0042S1Eg004LS1FQ!s%,1Q1!t8$!s'0S1Gg004lS1Hg00c\S1IQ!vV$d9S1JQ1D!sa$0Q1JO2S1K!u'$e_S1L!s;%g00f?S1Mg006ES1Ng00geS1Of3g00iIS1P!tF$7f3O1!v[$TTS1QQ14Q15Q16f3O!sD,O1S1RQ1B!s4%S1S!tL$1!w0';f2Q1=!vI$Q1?Q1@!sN$!v?%!s<&SQ1RO2!t6$@MS1Tg00APS1U!sL$n010!s#$2!y3%VO4S1Wg00RRS1XQ17Q1WO1Q1S!vu$1!tK$J!wq%Q1V!t5%1g00ikS1Yg00kQS1Z!s{1O4Q!v7'f3Q1ZO4!sF-100O!ue$H!u/$3!vi$m7Q1GQ1HQ1NQ1Of2Q!vO+!y,$S1[Q!vM/!tf$!sB&O1S1\Q1B!sP']!vM31!vM22!vM3]Q1\!s3%TQ!vC:^O4S1_Q!v>&_O1Q1]!z3%`O1S1a!u4$EQ1Gf0!uO+i201ppB012!uX$U!sJ$a!u[$_O1S1bQ1Hf!vj%WMS1c!sF$b!w|$n3!v,%g00ocS1dQ1dg010CQ1c!uT$dO2f2Q1[!u2$^O:O6!s}$MQ!t]%eO1g011f!s5$O6!th%!sH$I!w\%!we+Q1e!xO1^!xO&Q1YQ!xE5!x#'2O1O3eQ!u&&!s6%2i211bn0112101!xW%pB2121!tN7DQ1KQ1C!tW-M!xj&1!xj,!~:$!xg$8Q!~I'S1f!xO1>Q!~t%;Q1fQ18!x7BgO4S1h!x7'hO1Q1f!{O7g!u~@!{E,1!{E>1!vD&!ut3g013Of1f0O2!sQ1i225flush!yL$2i231s!s1$3o").
Qed.

Lemma st_final_bstate : forall s flush, snd (st_final s flush) = finish_started \/ snd (st_final s flush) = need_more.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); cbn [snd]; [|right; reflexivity].
  destruct (negb (_ =? 0)); [left | right]; reflexivity.
Qed.

Theorem CF_stored : forall s flush, CF (fst (deflate_stored s flush)) = CF s.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))))
    (CF_sloop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL EL.
  destruct (negb (last =? 0)); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  destruct (_ && _); [cbn [fst]; rewrite CF_hw, CF_wupd; exact EL|].
  rewrite CF_final, CF_hw, CF_fillw, CF_slide3, CF_hw, CF_wupd. exact EL.
Qed.

Theorem sto_bstate : forall s flush, snd (deflate_stored s flush) = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH.
Proof.
  intros s flush. rewrite deflate_stored_eq. cbv zeta.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))).
  intros last sL.
  destruct (negb (last =? 0)); [cbn [snd]; intros E; discriminate E|].
  match goal with |- context [st_final ?a flush] => pose proof (st_final_bstate a flush) as SB; revert SB; generalize (st_final a flush) end.
  intros [u b] SB. cbn [snd] in SB.
  match goal with |- context [if ?c then (_, block_done) else _] => destruct c eqn:C end.
  - cbn [snd]. intros _. apply andb_prop in C as [C _]. apply andb_prop in C as [C _]. apply andb_prop in C as [C1 C2].
    split; intros F; rewrite F in C1, C2; cbn in C1, C2; first [discriminate C1 | discriminate C2].
  - cbn [snd]. intros E. exfalso. destruct SB as [SB|SB]; rewrite SB in E; discriminate E.
Qed.

Theorem slow_frames5 : forall c0 s flush, FB_CALL -> BFPRE c0 s flush -> dmode s = 4 -> ds_w_size s = 32768 ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK ->
  let r := deflate_slow s flush in
  CF (fst r) = CF s /\ (snd r = block_done -> flush = Z_BLOCK).
Proof.
  intros c0 s flush HFB (HC0 & HDC & Hp & Hst & Hfl) Hm HW HFL.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D X] V].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
  destruct (sloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ HR].
  pose proof (loop_noflush_some c0 s flush HC0 HFB (lz_fuel s) s) as NS.
  pose proof (cfloop c0 s flush HC0 HFB (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as CL.
  cbv zeta. rewrite deflate_slow_eq.
  set (lp := deflate_slow_loop (lz_fuel s) s flush) in *. clearbody lp. destruct lp as [s1 o]. cbn [fst snd] in *.
  destruct o as [bs|].
  - cbn [fst snd]. destruct HR as (_ & _ & _ & ->). split; [exact CL| intros HH; discriminate HH].
  - destruct HFL as [F0|F45]; [exfalso; exact (NS F0 HF (lz_fuel_meas s Hmz) eq_refl)|].
    assert (CU' : CF (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = CF s)
      by (destruct (negb _); [rewrite CF_break1|]; exact CL).
    cbv zeta.
    set (u := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) in *. clearbody u.
    destruct F45 as [F4|F5]; subst flush.
    + destruct (deflate_tail_finish (tail_st u)) as (E1 & E2 & E3).
      rewrite E1. split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'|].
      intros HH. exfalso. rewrite HH in E3. destruct E3 as [E3|E3]; discriminate E3.
    + unfold deflate_tail. change (Z_BLOCK =? Z_FINISH) with false. cbv iota.
      destruct (negb (ds_sym_next (tail_st u) =? 0)).
      * rewrite flush_block_eq'. destruct (cs_avail_out _ =? 0); cbn [fst snd negb Z.eqb].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros HH; discriminate HH].
        -- split; [rewrite CF_flush_block_only, CF_tail_st; exact CU'| intros _; reflexivity].
      * cbn [fst snd]. split; [rewrite CF_tail_st; exact CU'| intros _; reflexivity].
Qed.

Lemma fwT_of_CF : forall a b, CF b = CF a -> fwT b = fwT a.
Proof. intros a b E. exact (proj2 (proj2 (proj2 (proj2 (CF_fields _ _ E))))). Qed.

Lemma fwT_put_byte : forall u c, fwT (put_byte u c) = fwT u. Proof. reflexivity. Qed.
Lemma fwT_putShortMSB : forall u h, fwT (putShortMSB u h) = fwT u.
Proof. intros u h. unfold putShortMSB. rewrite !fwT_put_byte. reflexivity. Qed.

Lemma fwT_zhdr_g : forall s, fwT (zhdr_st s) = fwT s.
Proof.
  intros s. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  destruct (negb (ds_strstart (putShortMSB s hdr) =? 0)).
  - etransitivity; [| exact (fwT_putShortMSB s hdr)].
    etransitivity; [| exact (fwT_putShortMSB (putShortMSB s hdr) (wrap32 (Z.shiftr (cs_adler (ds_strm (putShortMSB s hdr))) 16)))].
    etransitivity; [| exact (fwT_putShortMSB _ (Z.land (cs_adler (ds_strm (putShortMSB s hdr))) 65535))].
    reflexivity.
  - etransitivity; [| exact (fwT_putShortMSB s hdr)]. reflexivity.
Qed.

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
