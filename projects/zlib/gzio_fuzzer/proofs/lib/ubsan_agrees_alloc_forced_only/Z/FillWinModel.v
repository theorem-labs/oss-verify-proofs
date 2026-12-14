(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FillWinModel () := KReplay.lz_vm "#$CHI47Corelib4Init9Datatypes3nat00C!sE;7nat_indC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface4parr!tc,7Numbers7BinNums1Z00!u%25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<2le!u?s7arr_len!s~xget!s~l9DeflateLz?slide_hash_loop!y2<4bool!y3>4andb!w3<3lebK!xP?1!sa>tb!uol<FillWinModel3shmK!{r@1C!z678eq_ind_r!u&<8leb_spec!vm<8BoolSpec!{$>2l!z|=8lt!t0%K!wwA1C4!sh&9micromega;ZifyClasses7rew_iff!sMB5mkrel!v+9iff_refl!siEappK!~#;1!u?=list01I!t,5:ZM!t8,!v>$!y2$!#353!sr30K!sr56VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr02!#3%<8positive!y?/!sK=3!tfD3Op205!tbE!zV>!vd$!sF=6option02!tZI3!w5F3!x`<8B!sJ&!sH6!|5-CZ!sT$Checker_sound!sXA=!sX0C!{E<4find!#4;A2!#6l@2!#5D<eq!#5D$!#8t<su!#9W@2!{t<7reflect!#70=3eqb!#=kr3arr!#<<<negb!#?,ws!#?,m!s~/inb!#8m76!#;s$!vy=add!#90A6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!tX34Znat5Nat2Z8inj_succ!sJ>9is_nonneg!#3BD3!#4YF2!snE4!vx83not!v2B9not_morph!#<LA!tS7!#<L:!#4~D5Psatz06!sOK!tLO!#:4F7!#6pH1!#Jt75False00!|4s;!#I;%_set!v7K4!y2>3Pol!#;S>1Z03!u:xlen!#3Lv6wrap16!#Ial!#LR%State3NIL!x\83and!#8G==mod_pos_bou!#4s>pow!sC<>pow!sj$!#3=$!tU84True!tV>:pow!#3}K7!y'>N!#<T=6modulo!#3Z59SatDivModCZ_mod!tY&!s,&!sw<7div_mo!vV>mul!sC=div!w_Aneg!w_25!t}$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!y=<1!u_Apos!sG<Bdiv_lt_upper!u&%!x6E5!#5AE5!#69M3!#3}J5!sOK7!x'=lor!#Tdx?lor_shift16_add!#Xcu<adler32_len1I!#4?w=d!s3%_state00I!vJx5fw_wf!#:jm!u:0;ds_strstart!t0y<ds_lookahead!yey6wf_ws!zjz5wf_sl!t&y7wf!v:$!v5}ins!xEy9ds_inse!yMo!w=3wl!u2}window!u2}p!u2z7ds_prev!u0}h!u0~!~b}!u0$s!#4q|hash_size!{U~!}a~w!u2~6!wA$!#6}l!#Jk-32!s}s9!s}%_id!w4y8set!}Xr!t,4!|Uq!t,/:set!#7~s!t//?set_block_!#?[~set!#@f~!u?'match!u?~!wV%!#:Jq!{o&8arr_bli!u0z>ds!v=~!v=&>ds!yc0!#Ru;to_na!#@9y8fw_cons!uZ~!xp%!#7jq!#8r4mask!}Gz!#<1&!t1}=!#=<'hif!wRz8!#Ft$_h!u9~igh_water!#3Xycs_next_in!t/y7!#Pa$m!t+y;cs_avail!u6|8cs_input!u7}total!wG~s_wrap!v=}adlerK!#6Kw!#X=%1!u3l!#;4%<!#im&!#;8p!u1/C!$6F1!$8Uv<!#F<%range!#ej=ax!sC<8max!$4G6!$1>%or!$-bG6!wgxget!wg~D!wg3wf16!#v}A;!$5s%_rev!#z9>@!$?Q$_!#?O$_eq!u9y8fw_!u<$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac dsred :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd].

Tactic Notation "dsred" "in" hyp(H) :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.

Lemma land_mask_range : forall y m, 0 <= m -> 0 <= Z.land y m <= m.
Proof.
  intros y m Hm. split; [apply Z.land_nonneg; right; exact Hm|].
  destruct (Z.eq_dec m 0) as [->|Hm0]; [rewrite Z.land_0_r; lia|].

  pose proof (Z.add_nocarry_lxor (Z.land y m) (Z.ldiff m y)) as E.
  assert (D : Z.land (Z.land y m) (Z.ldiff m y) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.land_spec, Z.ldiff_spec, Z.bits_0.
    destruct (Z.testbit y n), (Z.testbit m n); reflexivity. }
  specialize (E D).
  assert (X : Z.lxor (Z.land y m) (Z.ldiff m y) = m).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.lxor_spec, Z.land_spec, Z.ldiff_spec.
    destruct (Z.testbit y n), (Z.testbit m n); reflexivity. }
  rewrite X in E. pose proof (Z.ldiff_nonneg m y) as Hl. lia.
Qed.

Lemma update_hash_range : forall s h c, 0 <= ds_hash_mask s -> 0 <= update_hash s h c <= ds_hash_mask s.
Proof. intros s h c Hm. unfold update_hash. apply land_mask_range. exact Hm. Qed.

Record fw_wf (ws hs : Z) (s : deflate_state) : Prop := FWWF {
  wf_ws    : ds_w_size s = ws;
  wf_wsr   : 512 <= ws <= 32768;
  wf_wl    : arr_len (ds_window s) = 2 * ws;
  wf_wsz   : ds_window_size s = 2 * ws;
  wf_pl    : arr_len (ds_prev s) = ws;
  wf_wmask : ds_w_mask s = ws - 1;
  wf_hs    : ds_hash_size s = hs;
  wf_hsr   : 1 <= hs <= 65536;
  wf_hl    : arr_len (ds_head s) = hs;
  wf_hmask : ds_hash_mask s = hs - 1;
  wf_hshift : 0 <= ds_hash_shift s < 32;
  wf_ins   : 0 <= ds_insert s <= ds_strstart s;
  wf_look  : 0 <= ds_lookahead s;
  wf_sl    : ds_strstart s + ds_lookahead s <= 2 * ws;
  wf_ms    : 0 <= ds_match_start s < 2 ^ 32;
  wf_ih    : 0 <= ds_ins_h s < 2 ^ 32;
  wf_hw    : 0 <= ds_high_water s < 2 ^ 64;
  wf_ni    : 0 <= cs_next_in (ds_strm s);
  wf_ai    : 0 <= cs_avail_in (ds_strm s) < 2 ^ 32;
  wf_inlen : cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) <= arr_len (cs_input (ds_strm s));
  wf_ti    : 0 <= cs_total_in (ds_strm s) < 2 ^ 64;
  wf_wrap  : 0 <= ds_wrap s <= 2;
  wf_ad1   : ds_wrap s = 1 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64;
  wf_ad2   : ds_wrap s = 2 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64;
  wf_wb    : forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256;
  wf_pb    : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536;
  wf_hb    : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536;
  wf_ib    : forall i, 0 <= i < arr_len (cs_input (ds_strm s)) -> 0 <= arr_get (cs_input (ds_strm s)) i < 256
}.

Definition shm (ws m : Z) : Z := wrap16 (if ws <=? m then m - ws else NIL).

Lemma shm_range : forall ws m, 0 <= shm ws m < 65536.
Proof. intros ws m. unfold shm. apply wrap16_range. Qed.

Lemma shm_small : forall ws m, 0 <= ws -> 0 <= m < 65536 ->
  shm ws m = (if ws <=? m then m - ws else 0).
Proof.
  intros ws m Hws Hm. unfold shm, NIL. rewrite wrap16_id; [reflexivity|].
  destruct (Z.leb_spec ws m); lia.
Qed.

Lemma slide_hash_loop_step : forall k a ws, 1 <= k ->
  slide_hash_loop (Z.to_nat k) a k ws =
  (let a' := arr_set a (k - 1) (shm ws (arr_get a (k - 1))) in
   if k - 1 =? 0 then a' else slide_hash_loop (Z.to_nat (k - 1)) a' (k - 1) ws).
Proof.
  intros k a ws Hk. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
  cbn [slide_hash_loop]. unfold shm. destruct (k - 1 =? 0); reflexivity.
Qed.

Lemma slide_hash_loop_len : forall f a n ws, arr_len (slide_hash_loop f a n ws) = arr_len a.
Proof.
  induction f as [|f IH]; intros a n ws; [reflexivity|]. cbn [slide_hash_loop].
  destruct (negb (n - 1 =? 0)); rewrite ?IH, arr_len_set; reflexivity.
Qed.

Lemma slide_hash_loop_get : forall n a ws i (k : Z), k = Z.of_nat n -> k <= arr_len a ->
  arr_get (slide_hash_loop n a k ws) i
  = if (0 <=? i) && (i <? k) then shm ws (arr_get a i) else arr_get a i.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinModel ()) [] "#,a{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g000OQ!s-$10S11g002ES12O1Q12!s%%g002cS13Q12f0g003=S14f4O1O3g003]S15f1g0049S16Q12f4O2O2S17Q!sZ$g005QS18!s1%6iS19f6f5f2f4O4f3!sk$8LS1:!sG%8lS1;g009JS1<g009gS1=f3O2g00:ES1>f3f2O2!s6%bS1?f4Q!t'$f5f3O3S1@O2Q1@n010!s#$2!u_%AO3pB1000!s+%i201kpB1120i211i!s1$1i222ws!s2$2i231a!s1$3S1Bi241npB0124Q11Q!v>0!u]%f0Q14g00<<S1CO1O3Q17g00<[S1D!sK$4Q1C!s\&5f0Q!vI%6O2O!sg&!u<&7f5O3S1EQ!v/$Q1;Q1<Q1=f5O2S1FQ1>f5f1!s\%?f6Q1EO2Q1E!ue1O3i254Hlen!u7$5!u/$0Q15!tT,!tL$5!vf&=9S1GQ1=f4!s5%[S1H!sT$!s8'>?S1If4Q1=O2!t^&4O2O3Q1F!tv$!sT'6O2Q1If6!sO&!uM-:f8O3S1J!uM+f1Q1>f8!sP$S1K!uF%9Q1JO2S1LQ1J!uI3f1!t3&7O2S1Mg00>[S1N!si+O!tU$I!s6&!sR&8O2Q1KO3S1PQ1>f9!sR&Q!u+'If:!s9&R!sX&:O2S1S!u20>f<O3S1T!u2+g00?=S1Uf1O2S1VQ1?f=Q1TO2S1WQ1T!u07If;!t7&Xg00?]S1Y!wV5>O2S1Z!u3'Q1ZO2S1[g00@DS1\!z+'5!z+$i261x!xG$6!s9%!|M%@iS1]Q15f1f0O2O1i271y!sM$7!sS%S1^!zJ-f0!si'=O1g00AGS1_Q10!{C-4!s%$!sP-!s1-0g00AlS1`!sP%f0O1O2!t6'aQ1C!u=$!sD%!us$bO<Q1Z!s%$!s<%ZO2O<f8O4Q1[p-0!u;%BFS1cg00BfS1d!tf$CRS1eQ!s3&D2S1f!sP%DPS1g!}E$f!s@$nS1hQ12!w_%iO4S1jg00ELS1k!sL$g00EjS1lg00FNS1m!s;'G9S1ng00GXS1oQ1og00H8S1pg00HXS1qQ!sQ&Q1nQ!sG$Q!sB$I<S1r!tX%IgS1s!s1%JJS1tg00JoS1uO!tY$vg00KTS1wg00L;S1x!v1,yO4g00L^S1zO7g00M>S1{Q1oO1Q1l!tF7Q!t]9Q!tX$Q1yg00M`S1|Q1vO4Q1zO7S1}Q!sz&g00NGS1~!sh7f3O6S20O8O8g00Nk!sJ,pO2S21g00OMf0f2!x'$:Q1U!~C&:g00P?f0f2O2Q1UO3dg00Pk!uZ%f1O3O4S22i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!ye$;i2<4__p!s4%<!y@%Q1If0!vd%23!}u&1O2S24f!#8;/pB112;!s+$<f0!~90@f>O3S25Q1?f?Q25O2O3f>f2f6O4i2=7__arith!t`$=i2>5Hlen0!s5$>!so'!~v,Q1U!v3$S26Q!~h8ei2?2H!|M%?f0O!#5%&;O2S27!{z'TO2S28!t,8g00QJS29O2S2:!t2:!t+,i2@1bn200212@!sK&1100!sX%i2A2b!uB%A!s+$@i2B1H!se$B!tk%If7!v~&;Q1OQ1PQ!#69+RQ!#5}+!tr-29!wJ%<Q!#5b;XQ!uT829!v[&=!uODQ27!sj<!v;%>!sjD!v630!v6'!v0/!v',!ve81!sU75f2f1f0O7!z$/Q19Q1C!#A,-Q1A!t^'5i2C2Hk!s2$C!s+$!y9%!{T%!#6O$3Q10Q1B!#?dAQjS2?f5O1!#?h+RIS2@g00RkS2Af2g00SHS2BQ!#4I%2C!xP$g00SfS2D!u&&!s<%3g00TIS2E!s6&2S2FO2Q2EQ2Af3Q!sk+!#<`%:Q!sf,Af4!sF,S2G!su$!v/1:g00TfS2Hg00V:S2If1O1Q19f;g00VXS2JQ12f9Q2Af6!sr/KQ1?f8!}w&9Q2KO3O2S2LO4S2MQ2Kf8O4S2NQ2M!xl1f7O3!#B427O2S2OQ1>f7!#Bj&!t&-f7O3S2PO2Q2P!#E#12Q!{2%!ud'5!tp/R!ud$S2SQ!#D&%!z]+EQ2K!tC%Tg00X0!u9/Q2L!t66U!xR0!u418O2S2VQ1>f8f7!u4%!#Ap4S2WO3i2D1z!y^$DS2XQ2@!tV&!wx-K!v>$2T!xO+7!uI/Y!#B%$!xQ18!sH,f9!xM,!#Ch,!tx&Q2Af:!su/ZO2Q1>Q2Z!#A0%=O2O2O2S2[!wI%<!wI&=Q2Z!xM%\!s8'f;O3S2]!u[1!v83;O2S2^Q1>f;f:O2S2_!s~'2]O2S2`Q!sh3!x=19!uP-:O3S2aQ!#GH$!t#$bQ1HQ27Q1XQ2^O3S2c!tE&<O2S2dQ!#G9-!|D$eQ1If=!|Q&f!vF2Q1U!vG0>!vG/g!vG&g!vG&A!vG'h!uG%@!v5&AQ2g!vG%i!s8'f?O3S2j!vG:!#HN$?f>O2S2k!ss'2jO2S2lQ!s]3S2m!#HP,!sZ$nQ1N!sf'o!#Gs%!s5$Q15f>f?O2Q2kO3S2pQ1>f@f?O2S2q!v:'IfAf@O2S2rQ15f@fAO2S2s!v8BB!v8/tO2S2u!v;$t!v;&E!v;'v!uF%D!v%&EQ2t!v;%w!s8'fCO3S2x!u\3y!tJ'V!sf%2xO2S2zQ!sP5{!#IN&B!u2%|!y7%Q!tf%}!xo+!s7$Q1I!tt$=O2Q2uO3S2~!uL,C!uL-30O2S31!yX/Q2AfD!sI/2O2S33Q1IQ3!#Dr%34!vW8!xQ$Q2AfF!se/5!vK&IO2S36O2S37O2S3!~=$?fH!v?&IQ35!vQ$39!s8'fGO3S3:!v#23;!tD&26!sf%3:O2S3<Q!sP5=!yY,Q2AfE!td/>O2S3?Q1NQ35Q!te%@!y?%!s7'Q15Q36Q35O2Q37O3S3A!uU&G!so/B!uU&J!xx$3C!z/+Q2AfH!sP/D!sP&KO2S3EO2S3F!t2$EQ3DO2S3G!vs7VO2S3HQ1?fL!v6&MQ2AfJ!t#/I!vW%J!sG'fKO3S3K!v,3L!vW0LQ3!tW$MQ!sP5N!z&&Q2AfI!t8/O!u9&LO2S3PO2S3Q!#9i&4Q2?fOO1O1S3R!s8$!#Vt+NO2S3SO2S3T!#5I+1!t#/U!#:`$3V!#>N'fNO3S3WQ1IfOf!uV$X!x9'GO2S3Y!tn$R!t0&!t'$ZO2S3[!vd'?fS!v/&T!#=J&3\!s=0fRO3S3]O2S3^O3i2E2H2pB112Ei2F2H1!s2$F!s+$?i2G1e!s1$Gi2H1E!s1$H!#X=23!t^'MO2S3_O2S3`!uh+!vB&PO1O!ur-!uo&a!sM3Q!sM1fMO3S3bQ1IfN!sH&R!w3%cO2S3d!{M+!sC&S!sC%e!w'/fO2S3g!xF%!sM&T!t41S3h!u7&RO2S3iO2S3jg00YHS3k!tm0U!t-%l!sb/m!xe%Q1=f0O2S3nQ1If1!sW&W!sW%oO2S3p!wj,U!wS&V!t%,X!sP%q!t%/r!x-%s!sY0f2O3S3tO2S3uO3!wn%!s+$B!#FL$!v2&3mO2S3v!un0V!t2%w!t2/xQ3wO2S3y!#M-&?fT!t9&UQ2AQ3o!sT/zO3S3{O2!#V~%?!#I0%Qf3fBf2O8!s6$E!s+$F!sH-G!s+$!#Lc$5fJfIfHfDf@f8f4f0O<!~a626O2S3|Q3J!}`6}Q3N!#IL&E!#OG&3PQ3OO2S3~!}S&!}G%3TQ3VQ3WQ3XQ3Y!sO$ZQ2RO2S4!#Q[&3]Q3^O3S4!{b%ES42!{k/S4!w+%G!{d63`Q3aQ3bQ3dQ3g!t+$iQ3hO2S44Q!yS%!y7%3nQ!xo+3tQ!x%9S45Q3vQ3yQ1!~G$3zQ3o!#:v%Ag00YdS46Q14fW!z}04!#Dr-48Q47O2S49Q!#]c+IQ!#\>-I!s=']!zi$!#]Y$!sC$!#]T&4:Q3z!yN$!#]$-Q46f0!t9/;!sU'<!tc&O1S4=O1S4!#B<-4?g00ZAS4@!tF'!s%-!t23!s17!sJ$!s%$`!#[A$Zg!s7%g00[JQ2A!u:&4O2i2I1m!s]$I!s+$4S4!{%$4>Q!#_XNa!}r&Q4=!s^'!sa'2?!sa&4<g00[nS4BfW!wZ'!#`1'WO1O2O<O<S4!#?_'!s-+!sL%!v?-DOBS4E!tv&4CO<f0O4S4FQ49Q!#cH%=Q3rO2S4G!#5I+!xy%X!xy1!#<j-4IO2S4JQ!#c[2!u\'5Q1^Q1=!s%$bQ3r!wS2!xD%!#4F$4KO1S4L!t'/MQ!x?_4AQ3qQ4L!w]UXO1Q4K!w]>Q4BfX!v9'!wX+X!wX,N!wX4!wH%OO<f4O4S4PQ4J!w?'!tP$WO2S4Q!#6G+Y!v3%R!v-/SO2S4TQ15Q!sP%!we%Y!#;</!sU-UO2S4V!wbA4QQ4Q!u9&4QO2S4WQ4S!wm8!t`&XO1S4Y!t6/Z!wmc4RQ4Y!wmUYO1Q4X!wmBY!vA'!wm+Y!wm'!wj:[!wj'\Q4V!|',!w`+Z!u~%]!uy/^O2S4_!|G3Z!w`;`O2S4a!|DJ4^!wU8!tU&bO1S4c!t'/d!wUd]Q4c!wUUZO1Q4b!wUBZ!v6'!wU+Z!wUBe!wU'fQ4a!wU'!wO$[!ux%!#SX&YO2S4h!#J~$!wF%[!#4g0iQ4hO2S4j!{yBg!w35!t9&kO1S4l!v9U[O1Q4k!v9B[!u%'!v9+[!#3W+mQ4hQ4h!}`'hO2O<f;O4S4nQ4j!v5$!#Fe0\!u$%!#B9-4p!#`K-!zd+\!zd;q!#Gi$4r!vN-3!#c;&!uX,3!#cN/]!s7%f1f0O3!#>22sQ4p!{38!t|&tO1S4u!tR/v!{3doQ4u!wxU\O1Q4t!wxB\!v]'!wx+\!{3Bw!~5+!x,'xQ4rg00\RS4yf]!#m_&Q14f]!ux%z!#p2&2Q1cQ1dO1Q!#v@%Q1f!s<$!s+%hQ12f2O2S4{f2Q!#vK%O4S4|f2Q1iO4S4}Q!#v<%!#t?Vg00]7S4~!t;$vQ!#uP$!wp,50O3S51Q1|Q!#v=&]ZS52Q52!sI%!sK$3!#tw%Q!#up^53Q1|g00^?S54!s7$1Q!tM%5!t,4!#uv84O6S56O8O8Q21Q22!#tx$!#tl$!#tc$!x{$;i2J4__x!#KP$J!s+$<S57!wX-5Q4;f1!#^j$!|b&!#T//5!#e1,S59O2f4!#u$9J!s+$<S5:!#u11]!~3,_!|5$5;!sz/<O3S5=Q1?f\Q5=O2S5>O3S5?!#5l%]O2S5@Q14f_O1f3f5O5!#u[&K4cstr!s4$Ki2L2E!#oi$L!#ul$i2M2H3!s2$M!s+7!#NZ~Q2:O2S5A!#NZ75B!#NZ2!#r1LF!#ue%Q3>!#_X$5CQ3@Q3AQ!#\O'3FQ!#[x72<O2S5D!ta9EQ!#Zz%!#ZV'!#P%41IQ!#pM$2S5FQ3[Q!#Os'5G!#Os/5H!#OsG1IQ3f!sv&IQ3j!#Os+!#OJ'!#IV+IQ3r!sR&JQ1IQ4I!s4&K!#O&=4:Q3rQ4MQ4O!#4f-4O4S5LQ5K!t$&4S!#Di$5M!s4$U!s4&N!t$A4SQ4ZQ4[!#EY%4W!t$'OQ5NQ!#>+$!#:{$4xQ4rQ!#5u%!#5f+!#5c2j!#54^Q1yQ1|Q!#3H'S5P!#4R`5Q1wQ1y!su+Q!su+!$&w$!#4#@!#3q&R!uc'!#E/'!~Z0S!#Th$5!$4}$!$%c<S5Tf0Q5?!~e'4f6O4!~e%!~]%!~W/!~?%S5U!~T~!~T:!zP$V!|q9W!#Z03!#Y}=5FQ!#YX15X!|cH5IQ!#YM-!|X2!{\%!#J7$!v>~!v><>O2S5Y!v>9Z!#5la!sUM!$-o&fAfBO2S5[Q2}Q2~Q!#oU'33Q!#o0'!#mm+:Q!#mc65\!#66$?!#7->!#k%+:Q!#jw65]!#6{?15f3fOO2S5^Q3YQ!#iA'3\Q3]!#^d%!#hG$FS5_!yG%!yD;S5`!yG,15Q3cfNO2S5aQ3g!#7'/!#_x$15Q3of!}c$b!tD'sQ3tO3S5c!zY'd!s/$!#e3&3v!s\$wQ3xO2S5e!#Lb%3oQ3z!#LL%7Q48O2S5f!#L8@!#[4&Q3zQ4?Q4E!#[=%5gQ5fQ!#W&$!#6m~!#6m=!#DX$!#C7420!#5qJh!#5q+4;Q5SO2f2!#5P6i!#B,'5>Q5=O3S5j!#5^&7O!#@o$!#5\5S5k!~>7!~Dz3}Q5]!#54H!{&%!#h$/]O3S5l!{,%S5m!{0'n!yv'o!{3=p!{3,!{%%!#g{4!zw,t!zw&q!t#'r!zw35e!#Lz%3{O2S5s!v#%S5t!vL3S5u!ub%S5v!vRZ5B!vR3!#D6R!#D'@5EQ!#3^A5^Q!#CP$!wC,w!wC'x!vB'y!wC=z!wC0!#CK$!v6'!v3[W!y_O5FQ!yE,{!u$'|!u$=}!u$3!x+]Z!x+b!#:NQ!sU/1!sU@!$A%'!#JA&~Q2oQ2pQ!$-s'2rQ!$-a'!$,@'2<Q!$,666!$3W$2|!#;kH=!#;k761!#;kO=!#;k762!#KhB!#;BB!#t:2!#;5123Q3pQ!#:u&!s+$!#y#'I!sJ$=O2S63!#B-+!#9y-!#Jj%^!sL&4!s4$`!s4&5!#JjA^Q4dQ4e!#Kl266Q65!#:uq!#I@,!sH;P!#IbV6!#VU'IQ5S!$3%$!#Im$59!#IR?68f0Q!#:r+!#IRE!s+7!#:qv62!#I#L!#:K&69!z<K!#:H1!z<&q!z<6!z1%!#:+&!u\3S6!wO%ES6;!ubZ5B!ub3!#:%s!}tF!#9i&6<!vaH!#9f$!us'!up[W!xTP!#9Z&6=!tqK!wZ]Z!wZb!#M#R!#LvJ>!#818>!#81O>!#818?!y;4!#Ku-!#Kk723Q!#KG163Q5eQ!#JC4!#6L$!#G>~!#G>66?!yu=!#F=C23Q!#E{163Q!#Ed56!x7%ES6A!txZ5B!tx3!~au!xL6!#Dq6!uC'!u@[W!w:A!#D23!vR]Z!vRb!#D2~!sUOGf0O1g00^bS6BQ2aO1Q2bQ2cQ!$Oj'2eQ!$OV429Q2hO2Q2i!$M~3Q!$M~%2n!#ES>!sp0vO2Q2w!#EX5CQ!$Kk%!#E[@!ss/38O2Q39!#4U5DQ!$I5%!#4X@!ss/1VO2S6E!#]M76F!#jX?6BQ3WO1S6G!$;c%!#jI0i2N2n!#AD$N!#9A;6BQ3bO1S6H!#F5+1YQ1IfQQ3lO2!s0%!#{R$U!#{R-O2S6I!#EO?fQf!$/c%fQO2Q3l!#zx4!$Bn$6JO1!#y{TUO1Q6J!#y{AU!u-'!#y{'U!#y{&O<f2O4S6KQ6I!$7L,xO!#gw-!un$V!#~B96LO2S6M!$7FJx!#}s7!$CZ$6NO1S6O!t'/P!$7FcwQ6O!vvUVO1Q6N!vvBV!v6'!vv+V!#}s@6Q!w6'RQ6M!$AV+!#w-$UO2S6!#kv%48Q6SO2S6T!#q3A!#`E%Q6SQ6S!tW&!s`%U!t:'VQ6T!#aX&q!t:&!|~$W!#ab%HQ6WO2S6X!#abAqQ4LQ4NQ6WQ6W!t:'W!$w<&S6YQ6X!$,>+4S!$+z-4!$P5%6Z!$+YG4s!#r\+!#Np,!t5$[Q6ZQ1YQ6B!t&'^fVO3S6\O1!s;-`fVO3O1S6]g00_;S6^Q6\!sC'dfVO3!tXL!#PJ%fVfV!~&&!v^$_O<O3!tb%`Q6]Q4y!$0k$!$&}&[!{&%a!#~K'g00_dS6bQ1dg00`DS6cg00a0S6d!sD%aYS6eQ!z$%!s%%1C!|%%f!},$!sN$Q!sI%6fO!s1'1CO2S6gO!%/H$bBS6hO!#Qo'O3!#Qq'!$'eCg00bn!#f%U4!vs$~!s2$3!$&H$6i!s-&jg00cRS6k!$y[+O6S6l!#v;_6jQ6k!#v;+!sr`1vQ1wQ6i!#w/&6m!suD!${j'Q!$+R$!#TqI!$+N%!$+K,!#@s$9f0!x$$d9S6n!#Tn$S6o!sD&!$+`$!#6q/p!s3/!$6B$Q1If2Q46!$pz-S6r!#7n&f3O2f6!#Uw1!#V'6!$,:%!$,71[fYO3S6sQ1?fZQ6sO2O3S6t!$3J%fYf2f3f7fJO7!uj$!#VU%i2O2n1!s2$O!s+$!#Va=!#Ed7N!s+$!#uVK29!$Sx$6u!#?/8v!#xnH6GQ!$S3%!#>p=H!#Va+!#<'$!#7y+5Q6S!#q?'6S!#q?$6w!#6[@!#7f$6U!#q?-2O4Q6wQ!#6V$!#5M$!#3o/!#3`,!$7_@i!$7U-f2Q4|O4!#qR_6i!$7+'Q1t!$7#/6x!}Jg6xQ1|Q6j!sr3!$6QF!|y/Q5:f0Q6!$ld&[O2!zr'4!$4V+!zl%!zf;S6y!ziy:O2S6z!zi9{!$4/b!$3|I29!$3|$6!$];86}!#HJ@GQ!$3P%!|8C!#Q,%!#E='IQ3x!#cG%IQ6L!#fB%~!#@{AxQ6PQ6Q!#>P-2O4S70Q6~Q!#@v$!|;X!$@E`!$27&!$?`J!#;Ad!$2V-!t<Dm!#:Ji2!#Ol&6qf1O3Q!#:H&Q!$es$6r!#9o,71!xK'f3Q46!%'g-!#9~S!#9]-1f2f6f7!#9]0!}o;!}ly=O2S72!|<873!#9WK!$32%!|EF!#9W'!{L&!#4;y>O2S74!uM95!$2V~!$2V5!#dU@6DQ!$20G6F!#}3?6G!$%^%!#}#'76!s/$?!w`E!#dT'!#O_%8Q12fSfQO3O2S7!$QB$ES7!#c_$FS79!wbMS7:!u6'v!#}>H6GQ!$'E%!u&F44Q!tn,!#jV%S7<!tnO=!tn'{!$&;~2Q6}!x-Dy!umH5IQ!wQ,>!uaO?!tY&73!wQM|!tbL!wE+@!tbOA!tb'5!$%T~!$%Td!$%J@6CQ!$%,G6DQ!$$hG6F!#uU?!#aS$!~?M3dQ!}kO!}h,!#u@G6GQ!#zb%!tSD<!tSU{!#y_~!}M$!w0B!#yS%!uRD>!uRT73!w#M=!tSI@!tSU5!#y+~!#y+S6DQ!#xgG6F!#r|,!#9[-!#r$5!#82-!#ta~!yc$!tc,!#6m,!tc7!#5P,!#rr~!#rr~!#rr0Nf0O1i2P1rn1!sY$12P!sY%12G11124!sS'212P!ut&2UQ2QO3e!#?\$Q2Mf7O3S7Bg00dVQ!%IZ%f7Q2LO5S7CO!#cP%!sU&1:Q2HQ2IQ1UO1Q!%L$:!t/$!{s%!wD$6BQ2SO1!|x&!#Df+!%L<$Q2KO2O2S7DQ1?f8Q7BO2Q7B!#t\2X!se&!%K,,!sq-!%Jy$Q2Y!%M0&9f0O2f0!sl3WO3!tg$D!%GK%7O2Q1HQ1MQ2;Q2OO3!sq$!z#$!#^7$9!#KM$!$Wf$!tE2!%Eo$;Q2ZO2S7EO!%J-&!td+EQ2Zf;O2Q2[O2Q2\!%IA3S7FO2Q7F!tu2!t/-2_O2Q!%I{;SQ1N!tO+G!u+$I!s6&Q15!tL'7EO3S7HQ1>f<Q2Af;!#t0/7I!ug'If=Q2Af<!#NH-JO2S7KQ15Q7Jf=O2S7L!u|1VQ!%IR$!uk/g!%Gz$!#yp9S7MO2S7NQ7M!un:Q1UQ2kO2Q!%IV5!uo%If>Q2Af=!ty/OO2S7P!#zlD26!%GX$!u%0tfCO2S7Q!#{+<7RO2S7SQ7R!yk3!#{B+@!so+T!%Q5,tfCO3Q7QO2S7UQ2EQ30fDO2S7!z%$!sN+32f!wo$W!t|6H!z30!%K/&35O2S7XQ3!%SY$!#|=67YO2S7ZQ7Y!s?3[!#|V&!tL&>fFO3S7\!%J<%!t&%]!{p+!%FM$!%Fc$!{r$7XO3S7^!tY'BO2S7_!|J/!%Es$7`!s[$D!#ZB$7a!uS6L!xg0!%J+&3IQ3_O2S7bO2S7cO!#S;9dO2S7eQ7d!s?3f!#\j&!t[&!y5$gQ1N!t$,h!{]%!s7'Q15Q3_Q3IO2Q7bO3S7i!%I-%K!#zZ,3SO2S7j!|C+Q2Af!%23-7k!#ad%!t?$lO2S7m!|N$lQ7kO2S7n!uy6P!s4&!%I#$P!#Oz%QQ2AfN!}d-3O2S7o!sD'fOO3S7p!uo3qO2S7rQ7q!s?3s!tA27pO2S7tQ!si5u!|t&Q2AfM!uR/v!uR&PO2S7wO2S7x!#Aw&!#sQ$5f0Q3iO2S7yQ6BQ3VO1S7zQ1IfRQ2!|$${Q1IfSf!uA$|!|1'GfTO3S7}!ws&2!|z$~!tP$K!tA&XO2S80O2S8!zq'1?fX!s'&!v/$YQ2Y!vA$82O2S83!sB0fWO3S84O2S85!$_8%M!s+$!$_>$!$'|1Q2N!s>%Q!#D&/15!u^$!t^$QO!t4$6!#y&+3hQ1=O3O1S87!$++%mO2S88!uu%3wO2S89!sS'zfSO3S8:Q4GQ5M!$8c%4^!sB$!%F~%4oO2S8;!#qS$!$vb']O1O1S8!#7M-8=O2S8!%lV'?f[!s'&!ur$\!sb,^!sb%?!sb/@!vR%AO2S8B!s^0f3O3S8CO2S8D!%BJ/!vF%!$:P&4_!#`S%4g!s~/EQ4gO2S8FQ1IQ4pQ4pO2S8G!#f?%8=Q8<!#3X$!$+S']!%/5/8!%<v-8IQ8HO2S8J!#fc@8=!$+P7!vR&KO1S8!}c/8!%<pc8<Q8!%<pU]O1Q8!%<pB]!v3'!$+P']O!%0?&8!%<p98O!ta&8NO<f1O4S8PQ8J!w<'@Q8@!w<2^!$0i98QQ8QO2S8R!w9B@!w98!z%&SO1S8T!s}/U!w9d?Q8T!w9U^O1Q8S!w9B^!v0'!w9+^O!$0c?8V!vs$UQ8V!w6'WQ8R!$4|+5<O!$4|3_!{O1X!s3/YO2S8Z!$5#I5<!wB8!%&e$8[O1S8\!t'/]!wBc5;Q8\!wBU_O1Q8[!wBB_!v9'!wB+_!{U,^!wE:_O<f6O4S8`Q8Z!{L&!#5E'`!u~%a!uy/b!#7f%^O2S8c!{r2`!{r;dQ8cO2S8e!{rBb!wV8!tV&fO1S8!#5z/h!{rdaQ8g!wVU`O1Q8f!wVB`!v0'!wV+`!{rBiQ8cQ8c!sW&!vP%j!wg'kQ8e!{},!wj+a!v:%!%[V-8m!|A5a!w`;nO2S8o!|>J8m!wf8!tR&pO1S8!%\+-8r!wfdlQ8q!wfUaO1Q8p!wfBa!v6'!wf+a!wfBs!wR'tQ8o!wR'!wL$b!ux%u!|'&`O2S8v!wL%!wF%b!wF08vO2S8!$,kA8u!w05!t6&xO!$EDUbO1Q8x!v3Bb!t{'!v3+b!v3+8vQ8v!z['vO2O<f>O4S8yQ8w!$=i/!z[+c!t}%z!y&/{!$?1$8|!$>--!zf+c!zf9!#DH'}Q6^Q8|!t7-!vA3!tB&~O1S9!%[q-91!$6i%!$>uH8{Q91!z}dzQ90!wpUcO1Q8~!wpBc!vM'!wp+c!z}@!}|+O<O3!x#$92Q8}Q4yfdO!$A-,d!vL%3!$~Vy5Q1w!$~V^94!$je/!$~V;95!$;L+?fc!s'&8Q12fd!z_,fO!%kM/O3S96O2S97O2S98Q97O3Q14ff!%#24i2R3N!%AH%R!s+$>i2S2H!#al$S!s+=!#ig'!#~r$BfVf2fKf3f4O!#o[$!$#>-G!sP-!s\%Q!s+$5fNfMfLfHf@f<!#jA%=!#Rw>|Q7o!#Q`499O2S9:Q99!s?3;Q7u!#be&Mf0!y7%7wQ7vO2S9<!#Ql/7yQ7zQ7{Q7|Q7}Q7~Q15Q80Q2KO2S9!te'85Q85O3S9>!#PL$S9!#L{$ES9@!#PR4!#PL586Q87Q88Q89Q!#O^$4T!#O^28;Q!#O-'8DQ!#N6B8FQ8G!|O'?fZ!$Ag&Q8=O3S9AO2O2S9B!w{AS9!&71$MS9D!x%v5A!x%9EO2S9FQ9!&O91S9G!x%3!#j2L!#l]$1IQ3O!#\_$9HQ7hQ7iQ!#ZP'7mQ!#Yy?5D!t}9IO2S9JQ9I!s?3KQ!#X~%!#XZ1!yl2!%yk%!tc$LQ81Q!y^,!#W/%S9N!y^W5JQ5MQ!x2'!x/wV!v09OO2S9PQ9O!s?3Q!}24!}#A9LQ!|Z,R!uzZ!zzyY!uq9SO2S9TQ9S!s?3U!zzb!sUMG!#pj&7\O1S9VQ7]Q7^Q!#eZ'7`Q!#eDB29Q!#e/;9WO2S9XQ9W!s?3Y!#e/&7g!|jS6E!vm9ZO2S9[Q9Z!s?3\!|jF6BQ7}O1S9]Q7~Q9!#`d-N!y\N6BQ8:O1S9^!#_x%!#6T'W!#6T%XfVO3S9_!#6S$`!xR%S9a!z6-N!z6j6u!vG9bO2S9cQ9b!s?3d!}%O9]Q!#:Q%!v?O!v7%4TQ!uq,e!uqwz!uq9fO2S9gQ9f!s?3h!#8}b!#8rT6!#?t9iO2S9jQ9i!s?3k!{-F9]Q!#8O%!w\R5JQ!zCx72!u\9lO2S9mQ9l!s?3n!zCSR!ue[!z7w74!ue9oO2S9pQ9o!s?3q!#8:~!#8:/N!sU$!$'lE!v%%f!$1n%7TQ7UQ!#y]'!#yP'7[!$FB&7\!#9,>7f!$A:&!#89@!#s`+:Q!#sV69r!{b@15f3fSO2S9s!#HM%!#rA'83Q84!#qeB!yI?15Q3wfRO2S9tQ!#p{;5Q4!%Qz$9u!#HM,BQ8C!#o]A5Q4gQ8EO2S9vQ!#oB%5Q8<Q8!%:|%8HQ8IO2S9!#XzB!#kz%Q8=Q8MQ8O!#gs%9xQ9wQ!#gy$!#ci$!#_-$!#Z`$!#W`$!#Re/93Q94Q!#PK,98Q96!#Ol;!s+$!#Oe%!s+$!#O_~!#O_B9;Q9r!#3GH!yA+!#N]/4O3S9!$He$MS9z!yG%S9{!yJQ!y@+!#N]4!y60D!y6@S9|Q4_Q!y-%!x55!y@&cQ8b!y@&cQ8dO2S9}!y@Bc!s%$jQ8bQ8hQ8i!#`b%9~Q9}!y-O7!y-$S:0!y1FS:!$jg$SS:2!s/'3!y:~!y:>G!y:3!#>,p9KQ!#4]A!z9%!#O&%!z'':4!z'&:5!z'W!#O&$!z'+!yQ;!#oE$5<!$cB'8Y!#P`$:6!#nV@5<Q8]Q8_!#_&,!yK$:7Q:6!#3Y%!xH'!xE~!xE>Q!~YR9LQ!~?+:8!w:Z!~?/!w:;!vA%!{T~!{T@U!{Tb!#P^R!#PV@9Y!#>OH9\!|SF!#Nn$!|G'!s+$N!x0N!#Nf+YQ1IfVQ4^!$BJ$VQ4`O2S:!&HK>4:fVfVQ6_!%&<'!%SW%::Q:!&Cw&4gf!%,z&ifWO2S:;!#7A@4gQ4lQ4mfWf!%,w%!s]%<!t''=Q:;!%+j0pfXO3S:>!%+j/qfXO3O1S:?Q6^Q:!#9g&4vfX!%+eMpQ4vQ4wfXfX!t[&XO2O<O3!tZ%@Q:?!#w5+8!%T<+8IO2S:A!#vPJ!#@>+!s}$BQ:A!$,C+!#sT$\O2S:C!#4`%QQ:CO2S:D!$,+C8UQ8VQ:CQ:C!#T;%!s`%E!t:'FQ:D!u9&5;Q5@!#<7%X!s1$S:G!u9A!$$Y$8^Q5@Q5@!t0&5@!&9/':HQ:G!wt08b!#rY$:I!wu/8d!#r;&:J!wv$I!s?'h!#qgP!#=f%!#oN0!tX$KQ:JQ4y!#x;$!#oN&aO1O2S:L!$s_{!$|U%v!%-dm!$|@c!&3`/58f0!~R%1Q6q!&3AD!#p_-`!#Zs%af_O3S:MO2S:NQ:M!#GP$cO1f_f7f8!$};5!#AI'!$rS$SS:P!#8d,O!#8p3!#8R-!#QbV9d!#;aN9]Q!#Fn%!#6KT4TQ!#5V$!#4W$!#3%$!~0,5Q:C!$8M%!s1%QO2S:Q!|tA!}u%:E!$5<-!}s$RQ:QQ!vb,S!vb~2Q9h!#Dd~2Q9k!#;7H!#DL%!waR!#DL$!wa5!$A@'!#D='!&4c%:!%BVA!#7[&!#D=-!w[$UQ:TQ!{6~!{6$n!{6R!#Ce%!vSU!{69!uZ%!z-~12Q9q!#C>~!#C>/!#[bU!t'M!'6y'7Of>O2S:V!$XnE:Q!$X5@!#],:!se,!$Vn5:W!$Vn&!#]J@!sk,!$U'5:X!#nzO:Q!$Rf6:Y!#fK?15Q2CfRO2S:Z!$#7+!#]h+2Q!$POD!{D<15Q3mfQO2S:[!$#,+!#]h48;Q15Q8=f2O2S:!%JV&8A!$#7F15!$N+':]Q!#~{B!{H%!zw%!s+$!#vy]:Q!$'Q6:^!#g}H!w5/!#[\+4!$';$:!%xH$MS:`!w;%S:a!w>N!w4/!$';7!w&,C!w&@S:b!w,&:]Q!$Mp+5!$Mp+5Q!$MO&:c!#[PA!#GI&!$J_1:dQ:c!#\U%!#[\D57Q!&Mh,96Q97O3S:!$WM&dO2!#[f&3!%?Z7!#as~!#asN!yZ,!$,&5:f!#s'~!#s'':Q!$+P6:g!#37?!zv+!#\A$!zh,h!zh'i!zhW!#\A1!z65!y=%!#[H-!y=@RQ5Tf0Q:e!x}'!%|v8!x}0S:j!y$~!y$M!$,{5:k!#3\Q9LQ!#3B+l!wXZ!#3B-!wXA!}o%!v^~!v^O!$-h5:m!$-h~!$-h5!$-`G:Q!$-16:n!#>5Q!$,b6:o!}|F!#]j%!}p&!s+$N!y;N!#]j/5!%aP$!#\o$`fVO2S:p!#\oA!%`y-6_!#IL&qQ:p!#^e%WQ4g!#S9$WQ4iO2S:r!#^e@WfWQ:<!#]q'!sy'sQ:r!#P//!#Z'$!#Y&$!#WV/!#WG`!%K4D!%^-E!%KVB!#X36!%K4&!#WAV6o!#W:%p!x+%71f2O2f5!%]QO:MQ:N!#W4-6f7f8O6!tM$!#W67!'[U$SS:u!#3/,!#LJt!|4,!$3O5:v!#6UN9]Q!#Be%!|4U4TQ!{?%!zJ6!#VZ$!v-+w!v-~!v-/!$3d5:x!#?_~!#?_-!$3=5:y!#4aH!#?G%!wJR!#W<%!wJ5!#Sg$!zC~!zC0!$3O5:z!zCSl!uwZ!zC9!uw%!z4~!z40!$3a5:{!$3a~!$3a~:W!$3aH:X!#t8H:Y!#`#?:ZQ!$3;52!$3;9S:!%M5$FS:}!y;;S:~!y>,!$3:=9uQ!#TF/CO3S;!#8^$?S;!'I8%S;!&ez$!#TO,9vQ:]!#z?%!#OO-!#I8EhQ5if0Q!$'w+8!$'w=;!#{77!{'2!#EV~2Q:^!#a_H!x3/!#UO/4O3S;!#yV$MS;!#eQ$ES;!%M^$GS;7!w+'8!x<<;9!x<6!$267!#UX/!x<$:!x<';!t6'<!x<9!#t%$9AO2S;=!vA%S;!%J~$FS;?!v}5S;!}3%MS;A!w'cf!#j8~2Q:g!}7I!#R[$!wt,B!wt'C!wt'D!vd'E!wt=F!wt3!#:C$!vM'!vJck!zOR9LQ!z5,G!u?'H!u?'I!u?=J!u?6!xZem!$+|~!$+|S:n!#7jIo!yYF!#N8$!yM'!s+$NS;K!w1'L!w1;!w-0!$Tj19_O2S;!yL%MS;N!wE-NS;O!wH%S;P!wKIS;Q!uG'v!y^O9]Q!#4a%NS;R!uG'S!uGN4TQ!u<,T!u<1U!u<'V!u<K!#=A'x!#3@~2Q:y!xeI!#3$%NS;X!v;'Y!v;K5JQ!xE3Z!v/'[!v/K!#8G&:z!xESG!u0']!u0'^!u0O!x92_!u0'`!u0K!}@+{!#t]~!#t]~!#t]5!sUM!&i?%RQ7GQ7HQ!%Q@'7KQ!%Pu12<Q!%P??29!%P?@!%O~G=!#v67!%h7+!#v6A=!#v67;b!%hQ&!#v6G=!#v67;c!%dd&!#_#G=!#v67;d!sF-!$U<5;e!~K=!$[9$!#HM';f!|5B!$u{-!#HJ123!$u{%!#H<+g!s}%!s+$!&XU'4!$us%!#eq$!$SH4!$&[%m!$&[+n!$&[$;h!$&[AmQ8rQ8s!$Gr2;iQ;hQ!$M?&!s+5S;!#g3'!#HI~!x71!#w76;kQ;e!#5>E!w{%!#H4+l!w{N!#H11!w{,!#G{'m!w{?!#Gm+n!vF;S;o!u7%S;p!vLl!#t%5;q!vL3!#[Hw=!#t%7;rQ!|eE!#H$+s!whK!#G}%!v`&!v]l!#q^5;t!z'P!#H&'u!uAN!xon!#p85;v!xob!#p8w=!#p87;w!#87Q!#p86;x!z3G!#Hi'y!wpH!#H=+z!waZ!#h|5;{!ysP!#HK'|!u%I!#H&'}!u%Z!#gw5;~!#3U~!#3U-!#gw5<0!xHG!#HU&<1!vEI!#H@&<2!vEZ!#g%5<3!xHP!#HN&<4!u%I!#H9&<5!u%Z!#f35<6!#3-~!#3-/!#f3q;b!%}[&!#E:@;c!%{v&!#3d@!#DX+>!#DX7<7!zB@!#es<!x3,!#ep:23Q9uQ!#D@:!$`l-!#Bl~!#Bl1;kQ<7!{3I!#cQ<!ur6!#BC49uQ!#B7:9vQ!#B'=<!&9Y$MS<9!uccq!uc3!#57p;rQ!yVB!#b?<!vb3!#A=$!ur'!uoct!xTMI!tpN!wXev!wXb!#@Op;w!#3LIx!xWDL!veE!#`lJ!tC'{!x3MS!tLFV!tLQ~!|J~12Q<0!vqDY!uKF[!uKP<3!vqM^!tLF`!tLQ6!{c~!{c1!$T8~!$T8%!$T-G>!#\v`>!#\v7<:!#\vO>!#\v7<;!#KeO>!#\v7<<!#FC?:ZQ!#\MC!$SC=!#WP$;!+Gi-!#WD0!$C41!#\A-!#[H$!#}T867Q68!#}T/!$GfE!s+=!#@B~!wI1!#\06<=!#HlH:ZQ!#[|C!$Sa=!wR&;!wR<!#|S&!uz5S<!sA%MS<?!v$l!#[d5<@!#O5~!#O5'>!#[d7<A!{pDs!wDK!#AA%!vT&!vQl!#[X5<B!ySMu!u5N!xWn!#[L5<C!#[L~!#[LZ>!#[L7<D!#6eQ!#[L6<E!ysDy!wdE!#[4X>!#[47<F!yOM|!tiF}!tiZ!#Zt5<G!~e~!~e0!#Zt6H!wpC!#ZhC:[Q!#Z\X>!#Z\8I!wpL!#ZPC:[Q!#ZDX>!#ZD8J!#ZD~!#ZD~<:!#ZDH<;!#MvH<<!#J'6!$@MF23Q!$@#1!#V^$!$@#=!#AQ$!$?;~!$?;I<=!#KT?!$>-F23Q!$=`164Q!$==7<K!t5%S<L!u,c@!#P$~2Q<A!x{7!$<>:!uN'!uKcB!wRA!$;K6!vheC!#X\~!#X\S<D!}dJE!wg-!$9@'<F!v`7!$7I'<G!yL~12Q<H!tc/!$5^&<I!tc8!uh+J!#T@~!#T@~!#T@5!sUM!&e4L!#:e/!&bu&2UO2Q2U!#U'1!&dz$7BQ!&dY$!&e&$Nf7O3f:Q2Mf8f7Q2!+?,$3Q12f6!&'}%;O1O1S<M!'Kg&f6!&3E%;!&+<1<N!%?eIf6f6!%DU%6O2Q<M!sM/!&3_$!tC&OO!&6zU;O1Q<O!&20A;!u8'!&20';O!'U@+5O4S<PQ<NQ4yf<O!%A@,<O1O2S<Q!s|&6bQ1dQ6cQ!'K^&f2!s-&[!s-%g<!&6T&!'Ku'1C!vO%Q6gO3Q!'KG9!'?v$4{f1!+PM,<R!'6|`!'?l$uO2S<SQ6k!'KN%!s=%!'@$&2S<TQ50O!'7J4!'LFD<S!'L8$<UQ6kQ<T!'L3&!$j8GQ!yP-f0Q58!'Rp'3Uf2O3!$i|4f0Q14f>O1f9!sG%!&38-T3Hk!|9%T!#8u%!%$3$9O!$oy&2Yf0!+u/%DQ!x\0!xM+!$nC2!wGb<SQ1|!v6,!vyI<U!s[0!vkQ5f0!+Rp%!vd%2!vd9!v8$<O!,<L%!vg/!v`'6Q12Q2MO!{:$ZQ!&q4%Q2LO4O6O6!&q3:29O!&q3FQ!#6{J!t4:FO1Q19f7Q!,@,$5Q2Cg00i6!#5o%1<!,\~+Q2CO3S<VO2Q2AQ<V!,YC%j!to2!|~%WQ2Cf4O4Q<!#S>1!,DZ+!t`19Q2?f7O1!,E&:!s+$!,D|;i2U2I!&}+$!$+~$4f0O4!s0%o").
Qed.

Lemma fill_window_insert_step : forall ins s str, 1 <= ins ->
  fill_window_insert (Z.to_nat ins) s str =
    if negb (ds_insert s =? 0) then
      let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
      let s1 := set_ins_h s h in
      let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
      let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
      let str' := str + 1 in
      let s4 := set_insert s3 (ds_insert s3 - 1) in
      if ds_lookahead s4 + ds_insert s4 <? MIN_MATCH then s4
      else fill_window_insert (Z.to_nat (ins - 1)) s4 str'
    else s.
Proof.
  intros ins s str Hins. replace (Z.to_nat ins) with (S (Z.to_nat (ins - 1))) by lia. reflexivity.
Qed.

Lemma fill_window_loop_step : forall f s ws,
  fill_window_loop (S f) s ws =
  (let '(s', brk) := fill_window_body s ws in
   if brk then s'
   else if (ds_lookahead s' <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s') =? 0)
        then fill_window_loop f s' ws else s').
Proof. reflexivity. Qed.

Lemma crc32_upd_range : forall c buf,
  (forall b, In b buf -> 0 <= b < 256) -> 0 <= crc32_upd c buf < 2 ^ 32.
Proof.
  intros c buf Hb. unfold crc32_upd, crc32_model.
  change (2 ^ 32) with 4294967296. apply lxor_bound32; [|unfold MASK32; lia].
  apply crc_fold_range; [|exact Hb].
  apply lxor_bound32; [|unfold MASK32; lia]. pose proof (wrap32_range c). change (2 ^ 32) with 4294967296 in H. exact H.
Qed.

Lemma lor_shift16_add : forall b x, 0 <= x < 2 ^ 16 -> 0 <= b -> Z.lor (b * 2 ^ 16) x = b * 2 ^ 16 + x.
Proof.
  intros b x Hx Hb.
  assert (Hl : Z.land (b * 2 ^ 16) x = 0).
  { apply Z.bits_inj'; intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.ltb_spec n 16) as [L|L].
    - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
    - assert (Tx : Z.testbit x n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        eapply Z.lt_le_trans; [apply (proj2 Hx)|]. apply Z.pow_le_mono_r; lia. }
      rewrite Tx. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact Hl.
  symmetry. apply Z.add_nocarry_lxor. exact Hl.
Qed.

Lemma adler32_len1_range : forall a c, 0 <= c < 256 -> 0 <= adler32_len1 a c < 2 ^ 34.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinModel ()) [] "#$z=p%1p%2p%3p%4p%5p'2g002ES10Q10g00kgS11g003]S12g009gS13f0O2S14g00>?S15f0g00SHS16g00]ZS17Q!s%7g00JoS18O1O1S19O1S1:O1S1;O1S1<O1!s>%=O1S1>O2O2g00lBS1?f!s0$iS1@Q16!sq$!si&A!s6$!se$BO2S1Cg00mFS1DQ1AQ!s9%EQ15Q13Q1AO2S1FQ12!s4$BO2!s?'CO2S1GpB1000!s+%S1H!sN'!s\$Ig00mnS1Jg00nJS1K!t,%f1O3pB0000i202HapB0120S1LQ1IQ1J!si'!t-$M!t-+!sI$NQ11!sF%f3O2S1OQ15f3Q1>O2S1PQ1Gf2!sE&5O2S1QQ15f6!sE$g00BFS1Rg00BfS1SO1g00CRS1TQ!s3&DPS1UQ10!s3$ELS1V!s3'HXS1Wg00FNS1X!s;'G9S1Yg00GXS1ZQ1Zg00H8S1[g00I<S1\!xt%L;S1]Q10Q1!t~$^g00KTS1_g00nnS1`!sA$!sG%!vQ$ag00oQS1b!we$O3S1cO4g00L^S1dO7g00NkQ!tS&Q1[O2S1eg00OMf0!x\$Alg008LS1fg00?=S1g!uq$2cS1hQ!s;$P?f0f2O2Q1gO3dg00Pk!tn%f1O3O4S1ii214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1Gf0i247__arith!s<$4S1ji252H0!xL$5i261H!s1$6f1f0O2n20010!s#$12!s/&i276__sat0!sj$7i28!s6%1!s6$8O3!xm+g00ooS1kf2!y?&l!zW&l!s6$O2Q1?f3Q1@Q!{S&<O1S1mO2S1nQ!{N&!s4$oQ!{C,m!{C,nO2S1p!{C1q!z^'!{-%m!{-,!{$'r!{$1!sk$s!{$1tg010OS1uf5!tx$Q1QQ1M!sX'kf7!u6&!tI/Q1EQ1HQ1LQ1Ng011@S1vf8!sO$g00^bS1wQ1h!x4$CQ13O3S1xO1S1y!s<%f9g00YdS1zg011aS1{Q1Cg012>S1|f9!vO+k!s2+O3!tG'?!s:&Q1G!wB+Q1kf:!w=&}!vQ&}!u,0g012[S1~!sM&!sH$!th$2S20!sn$!s7%kf;!sn%21O!}o$21!sL$!sn-3BS22!sM&Q1x!u^'|f<!s9&3!t{'g013hS23!s@+!sS+kf=!s9$f=!uO,|!s:&!sG&>!s3,1Q14Q15f0!ti&4Q1pf<!#3]%2O2S25!#3|%!sE$6!#4A+BO2S27Q15fBQ1>O2Q1pfA!sB&DO2S28Q15fE!sB&RQ1SO1Q!#4/%Q!#4&%Q!#3}%Q1W!~F,YQ1Z!s%$[Q1\!ts$^Q1_Q!#3E%aQ1b!{G$O3S29O4Q1dO7Q1eQ1i!}y%!}m%!}d'pf!|m%4i292H7!zz$9i2:2H6!s2$:!}W?;2H5!sL$;i2<2H4!s2$<!sX?=1r!t=$=i2>1q!s1$>i2?2H3!s2$?i2@2H!tk%@i2A2H!t}%A!s+$5!s+$6i2B7!~g%7!s7$Bi2C!s7&8!s7$Ci2D!s7&9!s7$Di2E!s7%2!ud%Ei2F!s7&!t/%F!#3T,Q1kf!}f&2:!zn%2:!s6$O2g014N!sM'|Q1kf4!sP&!zz'<O2S2=!s[$!z9%S2>g014iQ!sI$Q1oQ1qQ1rQ1tQ1uf6!sJ&?!y0&6O2S2@!~c08!|\0!#4-%2A!~f/Q1uf9!tW&B!sp&9O2S2CQ1s!sp,;!sI&D!ss3EQ1vf!uZ%S2FQ!#3H+n!#3H$2GO1S2H!#3H%;Q1zQ1{!sD$|!s{&O2Q2D!#32+S2IQ1?!t?+JQ1p!v~0<!s?&K!v~&K!sk&!sd'LQ1~!sK+MQ15!tY&2S2N!#39&n!~&&!sJ$O!#39%O!#39/S2PQ22!sK+QQ2G!#3:+>!s<$!#3:,S2RQ23!s>&S2S!sT-kf?!s<$f?!sS,TQ1|!s=&S2U!sM&@!s6&V!s6$vfA!xN&WQ!#7#'B!v]'CQ1|fB!xL&Q1k!s2+!t2,XQ1?!s=&S2Y!#6v2C!s?&Z!vd&Z!y@0S2[Q1~!sK+\Q!#6l1D!s?&]!vY&]!vY2^Q22!sK+_!#6m/E!#5w%!vY-`Q23!s>&S2a!#6n/F!s<$fF!sS,bQ1|!s=&S2c!sM&G!s6&d!#6w&!{,$7O2S2eQ15f7!vy&f!s@&8O2S2gfDQ2CQ15!z}+h!sb,4O2S2iQ15f4!t&&j!s@&!}\$kfIQ2@!t%&!sE$l!sb,OO2S2mQ15fO!#E$$2n!s@&@O2S2of!~e&fQO2S2pQ15fR!sO&q!u7$!#7x0g00DnS2rQ10f1O2S2sQ!#E%+EjS2t!#8/8!#8F@g00M`S2ug00IgS2v!s<$!v6$w!#8H%S2xg00M>S2yQ1ZO1Q2xO8!#8]:i2G4__x1pB012GS2z!sv$4!u_&!u,${!#3?'!sH$|f0fDf:O2!#9;&H3H1!#8V$Hi2I3H13!s3$I!#8c>J3H12!sM$Ji2K3H1!tO%K!sZ?L3H1!#BH$Li2M2H9!s2$M!sY?N2r!#8L$Ni2O2q!s2%Oi2P2H!#9-$P!s+$!#9%$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!#::1Q!#9N$3!#:o$Qi2R!s7&4!s7$Ri2S!s7&!sY%Si2T!s7&6!s7$Ti2U!s7&!#:~$Ui2V!s7&!tv%V!#9;/2?Q!#8[12BQ2EQ2FQ2IQ2JQ2LQ2MQ2PQ2QQ2RQ2SQ2TQ!#4_$!#4U$2WQ2XQ2YQ2[Q2\Q2^Q2_Q2`Q2aQ2bQ!}V%!}L+2eQ2fQ1G!}-%!||%2iQ2jQ1G!|^%!|T%2mQ2nQ1GfNQ2pQ2qQ1j!y,%!x~C!xw%!xpC!xi%!xcC!vM$N!s+$O!s+$!xQf!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$VS2}O4g015J!#>4&CQ2}!w}~!w}K5f8!#9q&CO2S2~O2!x765f<Q!sA$!x>55f@!sA%!xE+!#5A3Q!#52+Q!#5,V2wQ1_Q!#F:+!#4h&!s[Eg0166S30!tc$cQ1cO3!sk&!#5J<!#5B$!sX$5f0!#>Q%5f1!u\$!#5C-f0fDf9!#5@&!{2~!{2~!{2WO5O4!xo$=Q2>O2!#Fu%5!vH&!#MK+6!s3,f!#X=$:ES31!#\[&!#]T,JS32Q!s%A!#]2$!s$;S33!s,%4Q1zf0f6O2S35O2g00RkS36Q35Q16!sq$!sO&7O2Q35n!vs'2000!#`$%>[S38Q!sp%1f7O2S39!sp$=[S3:Q15Q34Q39!#AZ$39Q34O2Q31!s<'O3!s3&1zf2f8!#CP$fQ!s`+1zf!#HY$3;!si&;!si%!#CN+fQ10f1Q36Q1zf5f;O2S3<Q!u%%<!u%1S3=!#Cq$3!#Qf$O2f1!t7,4f:O2S3!wk$!#K+-!#JF0!#Ex%3?Q2o!#J</B!s?&@!#J<13A!#FG%!sD$BQ!#I~'B!#I~/!se%O2Q3@!#F@,3C!#F@%!sc$D!#I~2C!s?&EO2S3F!uA$E!sn&!sg'G!#FC%!sN$HQ!#Iv1D!s?&I!v|&I!#FC03J!#FC%!sK$K!#Iv/!t7%S3L!#FF-3M!#FF%!sA$N!#Iy/F!s<&O!#FI,3P!#FI%!s@$QQ!#FI'!s6$R!#6|&!#U^&CO2S3S!uy,!xc%BfHO2S3T!xc$S3U!xR&U!xR'CQ!#V''!sg$V!#7R%!#FW$!t8$W!sz3FfLO2S3X!sz&Y!sz&Y!sz'HQ2@Q2f!#Fo+IO2S3ZQ15fI!t5&[!sz3JfPO2S3\!sz&]!sz&]!sz'!#Qk%fKO2S3^Q15fL!sq&_!t6,SO2S3`Q15fS!#GV$3a!t63NfTO2S3b!t6&c!t6&c!t6'R!sq&UO2S3dQ15fV!sq&e!w7$0g00_dS3fQ1Sg00`DS3gg00a0S3h!sD%aYS3i!s1%QjS3jQ3jg00<<S3k!#37$lO2S3mQ!sV$Q!sQ$Q3jQ!sD$2!s6'kO2S3nO3S3oO3g00bBS3pO!#Zk'O3S3q!#Iv-2Q10Q!#Iy$!}p&!#[+$O4S3r!#;y_!#g[$34O2S3sQ1_g00]7S3t!#;`%!#J7%!#la%2S3uO3S3v!#JA&3w!#<R'!#=F\1c!su+x!su`3u!su$!#i}$>O2!#>E1g016YS3y!#MEVQ2ug00^?!t5$v!vT'7O2O3S3z!u6+{!toBz!uf0O7O8O8!#?GBi2W4__x!#LU$W!zd%!#7`+!#Oz$3|O2S3}!#?e$!|F%~Q1P!|+3!#R6$4!u0%S41O2S4!|/$4!s\%!#7e0!#@Q-!s+$Wf0fXfRfMf5f1O!#>G$4!#@7=1!#@7G!sL3P!s+$9!sLB:!s+$;!sL?!#@Y1!#@k$!#@_:!#@Y=0126f!x?$2Q3>!#<r%!#;l93?Q3AQ3BQ3CQ3DQ3GQ3HQ3JQ3KQ3MQ3NQ3PQ!#8:$!#80-!#7~/T!#4b%T!#7j/!#7`'!#7V/X!sR&X!#7B53ZQ!#7-/\!sR&\!#6r+3^Q!#6^$3`Q!#6J/b!sR&b!#66+3dQ!#5z&Q!#4K+Q!#4,a3vQ2uQ3s!|P'43!~`C2!#3&`!~%$Q3u!t?+4!su+!~x\Q!#5g+45!ufD!~`U!~X12Q3|!#7W$46Q2{Q1O!x#,40O2S47!~1$0!~1Q6f2!~1F!#KBU!~1<0!~1H0!~1~1i2X1bn200212X!t:$0211000!s'$i2Y2b!tD%Y!s+$X!w0$4Q2!~a$f!x?$!#I9&1f3O2S48O2Q36Q48!#HU$48!#JX3Q!#JS'2!#75$9O2!#Il+4!#JN%4!#JN/4!#JN13f5!#JN64f6O2S4:!si&:!#JN?6f8O2S4;!tw&;!#JN14<!~b%4<!#{D,7Q32Q19O1O1S4=O1S4>O2S4?!#Jn25f7O2S4@!#6$=!#|'$!sf%A!#|'+4>!tE%13Q4?!#Jm14B!#|$/4>!#|$34C!#|$/!sh0!sF$DQ1u!#IK&4EQ28!#L6+3OO2S4F!t@1GQ1v!#IJ&4H!#L/+F!#L/+3QO2!sc$!#IP'4IQ1?!#IP&4!#o$03R!#6Y%R!#Ks04KQ1~!#It&4L!#Ks2H!s?&M!xI&M!#Ks04NQ22!sK+O!#Ks/I!s<&P!#Ks-4QQ23!sA+R!#Ks/J!s<&SfJ!sV,TQ1|!s@+!#nq&!#q2$S4V!#:i&8Q15!#lg&4!#Jw3EfGO2S4!#Jw%4!#Jw%4YQ!yW&C!sT%fFO2S4ZQ15!#lG&4!#:f+fJO2S4\Q15fJ!sC&]!t63IfKO2S4^!t6&_!t6&_!t6'K!sq&LO2S4`Q15fM!sq&a!u<$gQ!#^+$!uR$b!t+3Mf!y?$c!t+&d!t+&d!t+'P!t+&:O2S4eQ15!#tz&4f!t+$pQ15fQ!t?&g!t+3QfSO2S4h!t+&i!t+&i!t+'UQ!#Lp$!#>\$S4j!v8,[O2S4kQ15f[!#LB$4l!t+3UfWO2S4m!t+&!#]H$Q4n!t+'Z!sq&]O2S4oQ15f^!sq&p!#>9V!#J=D!#Ihh!#J_'4q!#=dB!#HqI!$%H,4=O1O3S4r!#=J\3}Q3~Q!$'i$!#H?'!w9%!#=4C[fYfSfAf=!#=4/!#av81!#avG!#He~!#He~!#He1212Vi2Z!#oF%!#cS$Z!#=q+Q12Q4@!#H|@4AQ4BQ4CQ4DQ4EQ4GQ4HQ4IQ4JQ4KQ4LQ4NQ4OQ4QQ4RQ4TQ!#5O$!#5E-!#5;-4!#H\%4X!#5#+4ZQ!#4k$4\Q!#4W-4^!sR&^!#4C+4`Q!#4/'!#3}-4!#Wl%4c!#3i+4eQ!#3U'!#3K-4h!sR&h!#37/!#3,$4kQ!~q/4!$9^%4m!~],4oQ!~IY!#I/f!#HZD!#H,H!}a_!#Gz-!#Go'!}aPBf>!}aF!#lY{!#H=~!#H=Z212V!s+$!}V-!#HD;!sO$!#H>015f!wK%S4sO2g00<[!wu$zQ1{!#X?&4tf3O!$<$3!#F81:!#F8$uO1S4vO2S4wO2O2i2[1z!th$[!#310!#Ey$vO2!#Ev,v!#Ev+w!y&1!#Es0v!#Es2!#Ep0w!#Ep0!#4E;1u!#i8%!#=0%!ua$x!#kD/!#Eu&y!t]3v!#Fh%!#F5+E!#F5,LO2Q4y!$BC0!sq%!#F/%4!#jt$O!#F#/Q1~!#FX%!#Ey/!#FU$2Q3R!#Eo/Q22!#FR%!#Ei/!#F#$!#Ef,Q23!s;'!#E`-!#Ev$fI!sM+4P!}Z$S!xU'!v1$AO2S4zQ15fA!y;$!#58+!y7%!#j[$fDO2S4{!#5I%{!wH$O2f@Q4x!#F3$!sa0!#F$$|Q!#EP,!st&!$3Y%HO2S4!$EL%4}!st'FQ3Z!#86-fMO2S4~!#7~%!sm/!#F;$fLO2S50!sm%50!sm'NQ!$2^$P!sK$Q11Q2kQ15!$:5&51!st3N!st%PO2S52!st&2!st'S!tZ&>O2S53Q15!$91&54!tw,TO2S55Q!#D~,!t%&R!t%%!sF$6!t%&6!t%'X!sd&VO2S57Q15fW!u%+!s@%^O2S58Q4p!s~3V!s~%XO2S59!s~&9!s~']!sd&`!s?$fa!$F%%!#:5$!#kb$17=Q3oQ3g!#k0&n!#k3,jQ3lO1O1O2S5:O3Q3pO2O2!sa%!sY+g017!#l8$18!#_s$6Q!$XH9Q1=!#yD52Q!t'%!tN%mQ3nO3!t;&!#l8+O3!#^jj!#jL$!#:{'!#<^eq!#=$d!#^\Ft!v>$0!u:'cO3Q3uO3S5;!uA'!sl@5;!#Ha3u!vx$!#={0!#=}PsQ2{Q26Q2i!zW3!$=G$f5O2S5!#XR%5<!zW&!#>A7!#>G4\fZfEfFfAfBO!$%`$4i2\3H1!$Kz$\!#>V$!#GqAI!#>V$!sLBK!#>V$!sLBM!#>V$!sLB!$:h$:!sLB;!s+$<!#IYM!$+s_!s+$Zi2]!#I_$4!t,%]i2^!s7&!xY%^g019;Q!#>D$g019Xf1f3!#IpG1u!$$1&5=Q4zQ1sQ3!#[M05>Q1v!$#q&5?!#<>+C!$$V/!#=?$O2Q3E!#[T,5@Q1?!$#m&5A!#[T0I!yw%3I!#<S/S5BQ1~!#]>&5C!#<Y/4yO!#[J$y!#[J05DQ22!#>K&5E!#<7+3Q!#[@-5FQ23!#]3&5G!sM-RfG!sL,HQ1|!#\}&5I!|A$MQ!#<d-?O2S5J!#9D$4!s3$KQ!#o4&O2f>!vh$5fB!sC&L!s`,EO2S5M!#o8%!#[-$!#<C$O2fDQ4|Q15fH!#C[$5!un$!#~O$K!s9&!#Hi$\Q4]O2fLQ4~Q15!#;G%S5P!#;s%!#;i,fNO2Q5PO2fQQ53Q!#;;-RO2S5QQ!$Gg$!sf$RQ11Q5QQ5RO2fVQ55Q15f!$&+$S5!#q\+f\O2S5TQ15f\!#Xo$5U!s`$7Q!$#9$!uD%[Q58Q15f_!sJ&!#PG$!$:RS!#XsD!#8:,!#7N92xQ3x!#6%$!$:-D24Q2{!vh$!uv$!$6k$!#5T3!$:8$ZfAfBO!$EJ$4!#55=0!#55G0!#55G0!#55G0!#55G0!#55G0!#55~2Z!#4VG5=Q5>Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ5GQ5HQ!}a25JQ5KQ2o!}E%!};%!}1%28!|z%!|p+5O!{A&H!|e'!|[/4`!|L/!|/$!sU&P!|7'!|,%5TQ5UQ55!{b%5VQ2zQ2|f0fXfFO2!y<~!y<~!y<~!y<PO4O6i2_2Hb!s6$_!s+$Xi2`2Hx!s2$`i2a1!s1%ai2b1l!s1$bi2c1!$ou$ci2d2H!s2%di2e3H3!wZ%ei2f3H1!t[%!$7A+g01;>f2f1O2S5W!#AC%W!#AC%ei2g2Hc!v$$gi2h1!s1%hi2i1!$vK$io").
Qed.

Lemma adler32_upd_range : forall a buf,
  (forall b, In b buf -> 0 <= b < 256) -> 0 <= adler32_upd a buf < 2 ^ 64.
Proof.
  intros a buf Hb. unfold adler32_upd.
  destruct buf as [|c [|c' l]].
  - pose proof (adler32_model_canon a []) as ((? & ?) & _). lia.
  - pose proof (adler32_len1_range a c (Hb c (or_introl eq_refl))). lia.
  - pose proof (adler32_model_canon a (c :: c' :: l)) as ((? & ?) & _). lia.
Qed.

Lemma arr_slice_nat_In : forall (a : arr) k ofs b,
  (forall i, ofs <= i < ofs + Z.of_nat k -> 0 <= arr_get a i < 256) -> In b (arr_slice_nat a ofs k) -> 0 <= b < 256.
Proof.
  intros a k. induction k as [|k IH]; intros ofs b Hr Hin; [destruct Hin|].
  cbn [arr_slice_nat] in Hin. destruct Hin as [<-|Hin].
  - apply Hr. lia.
  - apply (IH (ofs + 1)); [intros i Hi; apply Hr; lia | exact Hin].
Qed.

Lemma arr_slice_In : forall (a : arr) ofs n b,
  (forall i, ofs <= i < ofs + n -> 0 <= arr_get a i < 256) -> In b (arr_slice a ofs n) -> 0 <= b < 256.
Proof.
  intros a ofs n b Hr Hin. unfold arr_slice in Hin.
  apply (arr_slice_nat_In a (Z.to_nat n) ofs b); [|exact Hin]. intros i Hi. apply Hr. lia.
Qed.

Definition fw_slide (s : deflate_state) (ws more : Z) : deflate_state :=
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws (wrap32 (ws - more))) in
  let s := set_match_start s (wrap32 (ds_match_start s - ws)) in
  let s := set_strstart s (ds_strstart s - ws) in
  let s := set_block_start s (ds_block_start s - ws) in
  let s := if ds_strstart s <? ds_insert s then set_insert s (ds_strstart s) else s in
  slide_hash s.

Definition fw_insert (s : deflate_state) : deflate_state :=
  if MIN_MATCH <=? ds_lookahead s + ds_insert s then
    let str := ds_strstart s - ds_insert s in
    let s := set_ins_h s (arr_get (ds_window s) str) in
    let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
    fill_window_insert (Z.to_nat (ds_insert s)) s str
  else s.

Definition fw_more (s : deflate_state) : Z := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s).

Lemma fill_window_body_eq : forall s ws,
  fill_window_body s ws =
  (let '(s1, more1) :=
     (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s
      then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s)) in
   if cs_avail_in (ds_strm s1) =? 0 then (s1, true)
   else let '(s2, n) := read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) more1 in
        (fw_insert (set_lookahead s2 (ds_lookahead s2 + n)), false)).
Proof. intros s ws. reflexivity. Qed.

Definition fw_const (s s' : deflate_state) : Prop :=
  cs_input (ds_strm s') = cs_input (ds_strm s) /\ ds_wrap s' = ds_wrap s
  /\ ds_w_size s' = ds_w_size s /\ ds_hash_size s' = ds_hash_size s.

Local Ltac wf_tac HW := destruct HW; constructor; dsred; try assumption; try lia.

Lemma slide_hash_loop_wf16 : forall n a k ws i,
  k = Z.of_nat n -> k <= arr_len a -> (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) ->
  0 <= i < arr_len a -> 0 <= arr_get (slide_hash_loop n a k ws) i < 65536.
Proof.
  intros n a k ws i Hk Hka Ha Hi. rewrite (slide_hash_loop_get n a ws i k Hk Hka).
  destruct ((0 <=? i) && (i <? k)); [apply shm_range | apply Ha; exact Hi].
Qed.

Lemma fw_slide_wf : forall ws hs s more,
  fw_wf ws hs s -> ws + (ws - 262) <= ds_strstart s -> more = 2 * ws - ds_lookahead s - ds_strstart s ->
  fw_wf ws hs (fw_slide s ws more)
  /\ fw_const s (fw_slide s ws more)
  /\ ds_lookahead (fw_slide s ws more) = ds_lookahead s
  /\ ds_strstart (fw_slide s ws more) = ds_strstart s - ws.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinModel ()) [] "#'k8p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g002ES10Q10g01<^S11!s1%>DS12f3f2f1O3g003]S13g00YdS14f4g00RkS15!s0$SHS16g00]ZS17g00JJS18Q18Q17!s%/g00JoS19O1O1S1:O1!s/%;!s/%O1S1<O2O2g01?bS1=f2O1O2g002cS1>Q10f2Q15Q15g011aS1?Q16!t#$!sw&@f5!sc$ADS1Af3O1O2Q1=!s/%O3g01Bgf6f5f4f2O4g00kgS1BQ13!sm'!s%+;O1S1C!s{%DO1S1EO1S1Ff6O2Q13f6!sW4!s%%E!u>'!s`%GO1S1H!uG&DDf7!tK$3O4!tA$4Q1=f5O1Q1Af5!ty%?Q1@f7!sW&E`f8!sY$4!sW$g009gS1IQ1Af6!v5%1G>f9!sK$5O4Q!u@&Ig01H[S1Jf7!s{%3Q!s2%Q1=!s9%!sa$J;f:!sc$6O4Q!vz$g0049S1K!xk%KWS1Lf8!tf-:!vb&M7f!sb%7!s`'Q!s['NSS1Mf9O1O2f;!sS$P1f<!sU$8!sS4QMS1Nf:!sS-Rkf=!sU$9!tb,1TGS1Of;O1f<!sK$Ujf>!sM$:!sK-WFS1Pf<O1f>!sK$Xff?!sM$;!v7,6!y=$f>!x1%>!x1'G!wr%Q!v6%0<[S1R!tu$5!s%$!uq$@O2Q1Af>!yg'!s/$S1S!sN$!tQ&ZCS1TQ15fAf0O2O1!sd$!xR$?!xR%?!u`$AO2S1UO3i204morepB0120Q!tB'f@Q1SO2S1V!t&+f0Q!sW%11z!sT$1!sA$!}f%0BFS1Wg00BfS1XO1g00CRS1YQ!s3&D2S1Z!sP%DnS1[!|R$O2S1\f1Q!s5%3O2S1]O4S1^g00ELS1_Q10!sd$HXS1`g00FNS1a!s;'G9S1bg00GXS1cQ1cg00H8S1dg00I<S1e!t<%^?S1f!s1%IgS1g!u#$9O2S1hQ!s?$!s+%g0166S1i!sP%L;S1j!sB$@O2S1kQ1hO3S1lQ!sf&!~H&2S1mO3!s;'8!s;+nO3O3S1og00cRS1p!t1'0]7S1q!sS$nQ1mO3S1r!t%$!~c$L^S1sO7g00NkQ!u]&Q1dO2S1tg00OMf0f2g00AlS1ug008LS1vg00?=S1wO2!wk$vg00P?f!vz$Q1wO3dg00Pk!tA$If1O3O4S1xi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xc$5i264__x2!s4$6i274__x3!s4$7!y#+!|q'5f!{#10O2f1O2f2O!to$5Q14f!s8%0O2O3pB1125!s+$6!s+$7f0!zx1fAO3i287__arith!to$8Q1TQ1VO1g01[ZQ1Vg00mFS1yQ1@!|l$;O1S1zO2S1{g00>?S1|Q1I!xK&}!#4\$Q1zO2Q!s?$g00liS1~!se$zO2S20O2pB1000!s+%S21!s['@O2S22g00mnS23g00nJS24!s`%f1O3pB0000i292Ha!vB$9S25Q22Q23!si&!t'0!sF$6!|f/_dS27Q1Xg00`DS28g00a0S29!sD%aYS2:!s1%QjS2;Q!s%-g00<<S2<O1O1S2=O1S2>O1S2?O1S2!u-$AQ!sn$Q!si$Q2>O2S2B!s:1;Q!sg$2!s6'<O2S2CO3O3O3g00bBS2DO2Q!tq$Q28!sc1?O2S2E!s:1=O2S2FQ2CO3S2GO3Q2DO2S2HQ1WQ1XO1O3S2IO3Q!#3A%Q1^Q!~f,EjS2J!|&,bQ!~W$Q1dQ1`!s=9e!vg$!~&%IO2S2Kg00M`S2LQ1mO4Q1sO7S2Mg00M>S2NQ1cO1Q!t2XrQ2LQ1l!sz&Q!srAg016YS2O!uB\FO2S2P!tA$h!u=+Q!saBh!sV$!sg%HO2!s^&!t{D!s|B!#5#$!#6L'h!t0'!yA$RO3O3!tE$n!v84!utV2K!sr$o!sr'!thAog00KTS2Sg00nn!s9$kg00oQ!~q$O3S2T!uz+O8!s$%Q1tQ1x!#5p$!#5d$!#5[$!#5S$!#5K$!#5C33!#6\$2S2U!#B1$f3!#7$$?Q1@!s?%VO2!#>?&Ff2O2S2WQ13f2!wP%2!s]'Q15f3!vZ$O2f5!sZ,IQ15f4!#6J/4O2S2Xf5O2f6O!sx$Y!#4p$2YQ20O2!#4b0!s+2!#6e7A!#6e$AO1fCf:f;f<f>O7!#6b$i2:6__sat0!s6$:i2;!s6%1!s6$;O2O6f=f:O6!#8J&TQ15f@f=!#?k0>!t2%>O1O2f@!#CQ$0>[S2Z!sJ$=!#83%2S2[Q1J!#@;$g00=[S2\!uS$!s=,!#E%%?O1Q2[!sL$:ES2]!sI/O3Q2]!t#&@O1fBO2Q1Jf@!se%vQ!sz%!sF%!um$O2S2^Q1JfA!t0-AO1Q2^!wS&2fEfDg01]4S2_g01^SS2`Q1vQ11f1g01`2S2ag01aSS2bg01c9S2cg01d\S2dg01fBS2efCg01gcS2!|B%LfCO1!xS$!s0$fE!v\&EfBO2O1S2gO6O2!s;%g01i<S2h!sO%!sE%i!#<;%=!s;'S2j!s9$g01jaS2k!s>,lO2S2mQ2jO2S2nQ2mn010!s#$20000S2og006iS2pg01lFS2qQ1OQ2oO1S2rO1Q1N!s3$Q2rQ1P!s>&sO4O2Q2pQ2qQ2sO1Q1M!sK&sQ!sC%S2tO3Q1Bg01lfS2ufCQ2t!vo&!yD%A!sX%1AfCO1O3!s='=!so&jO3O2!{{$1!wx,BO1fDO2S2vQ1JfB!wx%RQ10fE!sc$!wt$FfEQ2_Q2`Q2aQ2bQ2cQ2dQ2efDQ!wD+D!wD+DO1fF!wD&FfCO2O1!wA,Q2h!sG%!w<%w!w<+!s;&S2x!s9%2k!s9,yO2S2zQ2xO2S2{!vD&1OfDO1!vm$!tK%!s6$f0O4S2|!vj'f0!vi$!s@%!sB%}O2S2~!vi$Q2ufDQ2~!vd1!st%!s,$!vc+2xQ2xO3O2S3!~u&!#I3$!vH$D!vH8{!tP/N!tP&FO4S31!tl+F!tl,F!sB%2O2S33!tl-33O2Q!tC5!~l,C!xa,2!z^$34!x$`f0!wt$!wa$!wS$!wE$35!s3&!u-$E!uJ,E!u-%6O2Q!u3%7!u3/7!u32g014NS38!~b&!tj9CQ!~2<34!tk%iO2!}6$Q!}C$39!s3&!tk$!uF$N!sW$DfEO4S3:!u/1M!ss%!sB%;O2S3<!u&+CQ3<O2S3=!y$0!w&-3S3>!y''j!|c$S3?O2S3@O2!uL&fC!|C\!xC'!zA-2!|:$!wY7A!s3%!wB+O3fA!u&'Pf_O1faO3S3B!#;{+bO2Q13fb!#;x%S3C!#Tw-Q1LfaO!#U|+cO2O3S3D!#Rv'nES3EfbO1!sG&d!sG%F!sk1Mfc!u,$eO3S3G!sc+ojS3HfdO1Q15ff!#Tr&!sh%I!sh'OfeO1ffO3S3J!#UC1g!u2%gQ!#U6$S3K!tE1Nfg!tE$hO3S3L!tE'21JS3Mfh!tE%i!tE1N!#>Y'g022mS3Ofi!uv%|Q!s2%Q1z!t;%P!#?+,Jfj!#:x,jO1Q1=!s9%O2S3Q!sM'AfkO1O2S3R!#@$$Q1=fl!xF%l!w+-n!s]%S!t/,2hfm!tU'!s2%!#?s%S3T!u$/4QS3Ufn!u$+!s2$!sQ+V!sQ/60S3Wfo!sQ+!s2$Q!#N^%6Q1CO1S3XO2S3Y!sd%Z!sa+7TS3[g0295S3\fpO1!uK%]!t,/:SS3^Q3\fqO1O1S3_!t5&_!t\+`!uz&3[Q3\frO1O1Q!sY%!s2$O2!#\:&2<5S3a!s?-O2S3b!t;/=TS3cQ3\fs!t;%d!t;&dQ!u3'e!sU/?6S3fft!wx'!s2%Q1@!sQ%g!y[&3ffuO1!y5+3!sh/@TS3hQ3\fv!t?%i!t?&i!t?&!#R0%3j!sr,v!t1%!sm,Q!sh%w!sh%k!sh&k!sh2l!#7`&3Q1If0O2S3mQ1|f0!yB&!zK$O!#FP+g005QS3!#Hf$LfyO1f1O3S3o!t-&o!uG$DO1S3p!t6,i2<1ipB112<S3!#KA$BQ!t7&f{!v6%r!u0-!t,%Mfz!t,'s!t,&s!}B&!#G9,<S3t!uz$!sg5Nf{!sg'u!sg&u!sg8v!ta1!~?&!y'%{!y''!u|-!t/&!sG%|O1!t4'w!t4&wQ!ut/!t4'xg02B3S3yf}f|!#7P8{!#7P+{!#7P'{O1f}!#7P+!s?$A!tf$2f}O2S3zO6S3{O!#A#,!sY$O2S3|O1S3}O!#A&&!s>+~O!#A&&!s9&O2S40Q!s>$!#:W$|O1!v`'|f}O4S4!#?++}O1Q1M!sa%!sB%!sf$3fn!#8\'Q43!t#$3efv!vV'Ff!tX$3f}!#8]%eS44!#?D&K!un,O2!s2$>!#cF%!zG$~O2S45O!#]J$1fr!wj'{O2g02CQ!vT:3zO6O6S46!#9m1!tm$O!#5h&}O2S47O3efH!|`'E!sH$Q!s<$!tq1M!tq4f~!tf+q!sL&42!tf$DnS48!vP7O6S49!#:d1!tb&!vS%!#;%&3H!tW%15f}!#9B+S4:O3efo!#:d'!w5%|O3efm!w5'!#:e%|!w:%|!{`&eS4;!uG1N!uG5}!uG+p!uG'1O2Q!uB%!y03O6S4<!#;a1!uB'!t`$!#@f&3M!uB+|!uB/=O3efA!|l-!uE%S4>!|^%4>!#;\%eQ1{Q21Q25Q26Q!#ab$3XO2S4?Q!#aJ'3X!s\%1IQ3Y!#a:14@!#`U%!#`}$3X!#`}+!#`w%4A!#`w/!sh0!sF$B!tv-cQ3\p+01@O1O1S4CO2S4D!u$$C!s`$S4E!sT,!}8$p+01AO1p+01!sT$F!wc$Q4FQ4FO2O2f;!t&3B!#;F%4GQ1|!s=,C!#:o$!t3$H!ta-^!sF&D!ta%IO2S4J!ta$!#c<$S4K!ta6E!ta%GO2S4L!ta&LQ4L!ta$A!t&3F!ta'M!ta$!s='G!ta$!t3%!#@w+Q3Wp+01H!sX%O!#>K$!s8&!u6&P!t`6I!t`%KO2S4Q!t`&QQ4!{%$fG!t%0J!t%%R!t%,K!t%+!#@s,3Up+01L!sS%T!sS$!s8'!u'&U!tV6M!tV%OO2S4V!tV&VQ4V!tV$L!t%0N!t%%W!t%,O!t%+X!t%,2hp+01P!sS%YQ1|!s8,!sS&Z!tV6Q!tV%SO2S4[!tV&[Q4[!tV$Q!t%0R!t%%\!t%,S!t%+]!|t/p+01T!sS%^!u'$!s8'!#j`$4_!tV6U!tV%WO2S4`!tV&`Q4`!tV$Y!t%0V!t%%a!t%,W!t%+bp-0p-!#_r'0!#h[3BQ!#h7'!#h4,4c!#h2+Z!s`$!#tN&PS4dQ10O1f2!sA&!s6'3!sQ']f3!s;'O4O4S4eO4f1!s9,S4f!#i,&!#e':!#d,W!#fp$!#i/'4gg00NGS4h!s[7f5O6S4i!#f^hm!#f^&mQ!#fS,h!#ieH!uc;!u-:6O6S4j!teB!#w0'!$'e'!$&[$4kO1S4!#Kk$2LQ1k!vK+mO7S4n!#hNf!#i`'mO3S4!#h\H4oQ2LQ!sS+!#h@&!#h>Li2=4__p!#w,$=i2>4__p!#WA$>!{i3!#A\'1O2f3O!#h,&2Q15f2!#h,&1O2Q1Bf6Q13f4!#ty$4pO!#hA03f4O2S4q!}U&qQ4qO!#h$:!#gz1!s+$=!s+$>f!#jC%Q3fp+01Y!~,%rQ13p+01[Q1HO2S4s!sE,!s=&=!s5-T!~g$fSO8!#h`&?3H1!#<[$?i2@2H9!s2$@f1f0O2n20!#c`&12!s/&i2A2H8!sL$Ai2B2H7!s2$B!sX?C2H!wG%Ci2D2H!wY%D!sX?E2H!x,%Ei2F2H!#A5$F!sX?G2H!x7%Gi2H2H!xQ%H!sX?I2H!up%Ii2J1H!s1$J!sW?K!#kt$5!vZ$Ki2L!s6%6!s6$Li2M!s6%!#l\$Mi2N!s6%!w2%!#<q,1J!#B/%t!y%&tQ1=!s9&uO2O2eft!sQ'A!s>&v!#BM24?Q4@Q4AQ!#A9$4DQ4E!za%Q4FQ1Ap!#@i$O!#G{%p!#@q$O2f;Q4GQ!#@3$4JQ4K!s['L!s[&E!s[1G!#?[%4MQ!#?,$4OQ4P!s['Q!s[&I!s[1K!#>V%4RQ!#>2$4TQ4!#r6%Q4V!s[&M!s[1OO2S4wO2fLQ4WQ!#=:$4YQ4Z!s^'[!s^&Q!s^1S!#<c%4\Q!#<?$4^Q4_!s['`!s[&U!s[1W!#;h%4aQ!#;D410Q!#:y8Q!#:t:4!sL'[Q10f4O2f4!#:{0xO4f1Q1]O4S4y!#:vB!#x{In!#98%i!s7$k!#6I%z!#9FagQ4j!#:+r7O6S4{Q4m!t#-!u[F4o!u[+!uM+!#8ATO4__x!s@%O!s+$=!s+$!#8?4!#6_$4!$1q%!#ye&2W!#y;%f7Q13f5!#\%%!yv'q!sD$2X!#7wMO!#7}14rQ!#7^-!zo&!#7h8Sp+01TfSO9!#7h$!uA$?!s+$!#7[=!sF$A!s+$B!sLBC!s+$D!sLBE!s+$F!sLBG!s+$H!sLBI!s+$!#6x=!#6n$!#6d$!#6Z$!#6P$S4|!wL'uQ4vO2Q47O2eg02FXQ3|O1!#H+,}O!#[R$}!#bp%!#6J>!#6y%!#Z\%p!#P2/O1S4!sr&4!sr%!sX9B!sX%D!sX%~!sX&~!tL&f4!sY6C!sY%EO2!#4Y$|!sD0D!sD%FO2!#J\%!uS-!#Q<&EO1O1S5!sC$|Q50Q3Y!tn;F!su%H!tn$5!t>&5!#gd&f@!t%3G!#e|&!#RS,H!t=%2!#OC$5!#cs-!#Q;&I!sI%4!t-&4!vP>J!t`%L!t`%5!sX&5!t`'F!t%3K!t`-!s:'L!t=%6!#Mu$57!t`-Wp!#9h+|!s5,!vA>N!t_%P!t_%8!t_&8!t_'L!t$0O!t$1P!#RQ&59!tR-Up!#:\+|!s5,!v3>R!#C>%!tR%:!tR&:!tR'Q!t$0S!t$1T!#Pu&5;!t',!s}%!#;S%|!s5,!tR>V!tR%X!tR%<!tR&<!tR'V!t$0W!t$1X!tR+=!u~-Op!#F?&Q!#QC'YO!#QC$!tR9Z!tR%\!tR%!#\w%5>!tR'^!t$0[!t$1\!t$&S5?!#8>,!#Q{$!#={1!#=e&1!#>,A!s6'1\f2!#=~-O4O4!#=s`hQ2SQ!$5j'S5@!#Q/_!#N&%!$:='5A!#=np4O6!#PqG8Q!#P\65B!$:%D5AQ5@!#>4S=!xW-|f0!{C%2UQ1Bf4Q13f3!#Ni$5CO2S5D!z1+f3O2S5EQ1|f3!yq&!#=kE=!#NX1^!u`$!s2+!{-0^!{-%`O2O1fIfJfXO6!#NI&P3H1!#L1$Pi2Q3H1!#L2$Q!#<,A!#>;~!#>;~!#>;a!s+$JS5F!#52-!#MC$5G!~~&G!x3&ef<!#7+-!sL&H!sL&H!sL+!#5~,3W!sL&I!sL&!#hK$O2ef:!sI'[Q3\!sL&JO1S5KO2ef!#8>-^Q!s?%L!sj&L!t8+8!sI$4Q5KQ!sD%!#u9&5JO1!sI%!#:[-c!so&M!so&M!t[+6!sL-f!t[&NO2Q13Q5N!#F%%ef5!#la%5N!#{$5!#z9$!#uX8|!#uX+|O!#r&&|O1f~Q!#uX'!s?$Af|O1O2f~!$-&%!#uR'!sS$!#@a&5!sV&f~O2S5OO!#uL&!sK'2S5PQ!s>$!#u0,N!sE$}f~O4S5Q!sB+~O1Q1M!sa%!sB%R!#8l$SO1S5T!vH&T!#~S&5U!}u%ef4!v'-@O3Q!s@+!u_$!#ym+45!s_%V!#qV&v!#cc$8lS5WQ5Wg009JS5X!$EO&5YQ2]f1!v4$Ig02H5S5ZQ!#f+%!vH$!uE$Af}O1O2p+0!#42$[O2!s$%g00X0S5\!w6&}!#ze$O2!#|-&!s9$Q14!s`$Q15f1Q1I!sa$3!sI0f1O3!$?80!uO2!#{T&0121g00=9!u8&Q2\Q2UQ1|!t$&Q5YO3Q!uW%2O!$C3&!#5v&!sH$!#=C+v!vq$WQ5Wf1Q2]f!uj%IQ!uy1p!#GA$!#LQ%B!v#'D!ux%S5]O2S5^O2Q!u}'!sM&f5!v$0!sm+!v'$DQ15f5!v'5!sb-!$B@15!$,w%5_!v'&f!$VL%f4O2S5`Q2Zf5Q!t\%a!$Ex$!s6&!|g$]f5O2Q5^O3S5bQ2]f6!uc<C!uc+C!uc'E!x_'S5c!$G#'f7!si<D!si+D!si'F!sg'dO2S5e!tc$df7O2S5f!wZ8Q1w!xP$!vu/FO1f9O3S5g!vx2F!vx+HQ15f9!vx+S5h!sO3!sh%i!v~3j!v~&j!v~-|f8!uZ<E!uZ+E!uZ'G!uZ'kO2S5lQ5g!uG$v!uV;Q1wO2S5mf0!uE2H!uE+JQ15f;!uE-n!sO3f;O3S5o!uE3p!uE&p!uE'0f>!sz&IQ15f:!sz&S5qg02HRS5r!uX3G!uX+G!uX'IO2S5sO2S5tg02I4S5u!uS$|!vB$sO2!#4W&Z!s7'S5vQ5s!{q$!u|%5s!}>&!sO%vQ1I!$Ht$S5w!w,6H!tS+H!tS'J!sT%x!u}$!#RrAf@O2S5yQ1|f@Q4!w5$z!wU-!v-$PQ15fA!v-+{!vX&{!#_a+PO2S5|!ve$?!s~&BO2S5}Q1|fC!sN,R!sh%~!#;N/!#ON$QO1O1S60O2S61Q1|Q6!#RJ$S62!t^3TQ15fE!t^'6!vY$|Q63!t6,TO2S64O!#O:/!t7'S!#|J%65Q!#RX-T!#~,+6!#<p-!#Q>&U!tn%7O2S68!t>$7!#Lu$69!tn3XQ15fI!tn+!#OI%6:!tn,XO2S6;!tn$R!t73W!tn'<Q!#Rf-X!#~:+6!#N7-Wp!#mP'6>Q!#Qd'Y!uC+?!tm3\Q15fM!tm+@!tm&@!tm,\O2S6A!tm$X!t60[!t6%B!t6,\!t6+C!tc-Up+01]!sS%DQ!#Qu']!u8+E!tc3`Q15fQ!tc+F!tc&F!tc,`O2S6!#i1$]!t60_!t6%H!t6,`!t6+I!t6,!#H|$a!sS%JQ!#R-'a!sS+K!tc3dQ15fU!tc+!#Cz%6L!tc,dO2S6M!tc$b!t60c!t6%N!t6,d!t6+O!vH-Op+01e!sS%PQ!#R?'eO!#R?%6Q!tc3hQ15fY!tc+R!tc&R!tc,hO2S6!#ja$j!t60g!t6%T!t6,h!t6+U!#dj$!#dp6!s%$!$hZ8;Q2@!s{%V!s?'AQ2G!#{P$!$i9,H!s/4!so'!s_0!$$$'!$j&%!$$+1!s;&!#l4N6Q1]O4!#kp$!s?3!se66!#l]%6O2O4!sJ,!s:$5!#lq2!#UqEg02INS6W!#TGe8O6S6X!#TJI!#~:%!$v;%1S6Y!#3\&ZQ!$v8&!#n5&!#~q1!sW&!#Yh%!sw'!s6%O3S6\!$vZ%!$i\'!u<P9!#V]B!to%2K!#~O+!$'/amQ2S!ua&2KQ6Z!u2+!#Y-CM!tG`6\!$nyN!ve;2Q!vh;:O6!#r2r;O6Q!#Z`F!#]7F!$n~1mQ2KO3O3S6]!$+FG6]!w}$l!$+F1!#s1R!s+$Oi2R4__x!s@%Ri2S4__x!sH%S!s+$!#sE%i2T4__p!$$%$Ti2U4__p!s|%!#5uB5u!$+c%>Q10f!$mf$4f2f3!$|s&O!#sv&!sG'!#C\%Q1|f2!#Gk$!$n/$Q5!#~3%f5!%3W$?Q1@f!sR&!#8Y$Ff4O2f<!sy%>Q13f9!#tq'!#8{+f6Q15f7!#8x'^!#8x%^!sy&!t<$!$o5?!#^_<!#uL-R!s+$S!#uX-!s+$T!s+$U!#_11j!#45$_!$-c%lQ1HO!#vx$!#FS,jO!#FS&j!#FS&lO2S6`!#GA%|Q1IQ6`O2fQ!s},!sX,!sl,f]!sb$fRfTfXp+01dp+01efdO@!#`2&V3H1!y0%Vi2W3H1!x_%W!$+e>X3H1!y<%X!s+$P!#^QAQ!s+$?!sLB@!s+$A!sLBB!s+$C!#`_~!#`_-!#`32i2Y!$/&$!#zL$Yi2Z2z!$/f$Z!s+$DO!#VB7mQ1w!#O+1GO1Q5qO3S6a!s>3f:O3S6b!#Ns16c!{%&c!#Ns%ef>f:Q5tQ5wQ!#L^C5yQ!#LJ,fA!}2%AQ!#L#'5}Q!#Ka$61Q!#K<,fE!sP%EQ!#Jq'65Q!#JC$68Q!#Iv,f!z[%fIQ!#IS'6<Q!#H}$6>Q!#HY,f!#a,$fMQ!#H6'6BQ!#Gj$6DQ!#GF,fQ!sP%QQ!#F{'6HQ!#FW$6JQ!#F3,fU!sP%UQ!#Eh'6NQ!#ED$6PQ!#Dx,f!$zq$fYQ!#DU'6TQ6U!#510!#p]7!%8h$!#Aj/3Q4eO4O4S6d!#p7e!$+D'S6e!#:|B!#ob\iQ!#nhI6e!$,vT!s+$=!vk1|f0!$,U$!#nq$5Q4pO2S6f!zW$!#n]&XO!$>COf0Q6_!#5V+!#5@$]fIfJfd!%#G&!tZ$V!s+$W!~kB!#4y~!#4y~!#4y[!#4o$!#4i0S6g!#4l7g00QJS6hO2Q6aQ!#4H4!$g#%6i!#4H&i2[1bn0112[0102010!%'Y$[!tv$I!$xR$3Q5kf8O2S6j!#^KD6hO2S6kf0O2Q5nQ!#]i36l!tR&l!#]i'Q!uD86k!#72$!u?8m!sk&m!u?'!sj<!v'=n!sj&n!sj'!u~An200212[000010211000!s'$i2\2b!x#%\!s[-J!v[%|f4!#>M$5aQ5bQ!#eP'5eQ!#da:6h!#da$gO2Q5hQ!#ck36!$jD%6o!#ck+!#c-C6h!#c-$6p!wa=q!s~&q!waCp!wa>r!sk&r!waBp!wa>!$kn%6s!waIQ!zWD6h!zW&t!ut=!$lJ%6u!utCt!ut>v!sk&v!utBt!ut>!$lm%6w!zWb!zQ9!sUH!#@x%!#w&'}O!#w&&}!#7i$@Q5[O6S6x!%YN$2J2!sP?f1O7O6i2]2Hi!tX$]!s+$<S6y!v/$!$xA+!#BA'!#xe8}Q6xO!#x3,!t2'!#x6/!s;,S6zO!#x9&!sQ-2S6{Q!sA$!#wx,Nf}O1f~!sJ%4S6!%0Y'!s8%1Q1M!sj+!sK+}O2S6~!$qn%7!$:^%7!#u@+1!#;_&<!#x31!#yl%71g02KOS72!t7>f1g02M:S7!%1K%!s;$g003=S74!s^,O1S75O!sJ/!#kO$!v&'76O3g00@DS7!%?f'>!#?5%0f0i2^1x!w]$^!s>-!#yp$@i!#Ox%1f0O3S78O1i2_1y!sU$_!s[%S79!u%,Q1u!tS'O2S7:Q75Q76g00AGS7;g!{N$7<!tT'0Q74Q74!tU$!tP'!s1,7<!st%Q74f0O1!#y7%^S7=!vR-76Q7;!sK$!s|'2q!sk04Q!#o7&f0!si,>g02MeS7?!u1-7:O<O<O<Q5r!v\,Q!#p1,!s9'!#ob$76!s6%!#p&'!uw&!#p++76!#SN+!wX+AO!|@%!#o`B7O2S7@Q1|f7p!#w#$!xO,Gf5O3f6!sP&9O2S7AQ1|f:p!#rC$!|d,5!z'$BQ5!y5-Kf9O3fC!}-'!#my&J!#_j%7CQ!#n8-K!#n8+7!$4#+Q56O2S7EQ57!t#,Of=O3fI!t#'!#m2&N!t#'FQ!#mI-O!#mI+7G!~f-!$?u&O2S7HQ59!t-,SfAO3fO!sO0!$h{$7IQ!#lb'S!t}+J!s|-!$?G&O2S7KQ5;!s|,WfEO3fT!sO0!$hI$7LQ!#k{'W!tz+M!s|,!$>q'O2S7NQ5=!s|,[fIO3!$iG'!$>R'O2S7OQ!#k<'[!s|+!$o&,!$>C'O2S7QQ5?!s|,_fMO3fa!sO0^!sO%!$n}$!s8$_O!#jU%7S!#[^8!#i[0g00f2S7T!s1&[!s-%g<!$v^&7UQ2BO3Q2C!$jo47V!#N@'!#MvD!#h7Qi!#diC1p!$>i,7W!#fm<!#O@CL!#fR+Q4jO7O7S7X!#N}Z{Q5BO7S7Y!#e+\6X!$VwKh!u}$!$m5'7Z!#OwYB012>!s+$T!s+$!#b29!#b%$3Q78!#3n&f!%Xu$f4!#:x$[!#bI$5CO2S7\Q!$W7$8!#4m&f3f4O3S7]!#PWL!#`C9p+01c!#`-+!#`P&!#vA$7!#:j%!#w[$3S7_!#7i+c!$@{'aO1fQ!s9$fRf[foO:!vB$!#QM$!#Q#~!#Q#~!#Q#K!$@[K!#QMB4!#:lD5O2S7`Q1|f5p!$6=$S7a!x3&E!%-@'p!$3|&S7bO2f4Q!#;G$8p!%#B%7c!#5|,!#:?&F!#A8$dO2S7eQ1|Q7!%;^$S7f!t/&I!t/0G!t/%gO2fAQ7B!#;3/I!#;3,h!t:-^!#;j-S7iO2S7j!t:$i!#7f%k!t:&M!t:0K!t:%lO2fGQ7E!#;F/M!#;F,m!#;F2!$~J$7n!#:u+N!tg+o!t9&Q!t90O!sX%pO2fMQ7H!s_,Q!s_+q!#;V2!#<'%r!#;,+R!ta+s!t4&U!t40S!sX%tO2fRQ7K!s_,!$T@&S7u!#;f2!#<;%v!#;=+V!sS+w!t4&Y!t40W!sX%xO2fWQ7!$$4,Y!s_+y!#;v2!#<K%z!#;M+Z!#;M'{!t4&]!t40!$+]$7|O2f_Q7Q!s_,]!s_+}!%#J>7T!s+$UQ2F!#;d%S7~!#;g1!#;d'!$~ZD7W!#ae\!$hvMh!%#4/!#8xVS8!#8`078Q5DQ13!#sV$!#7xFS81!#q-1!$/L$82!s5,!wq0!sE&!x3$a!z,$fY!$Q>&!tc$P!s+$!$Q0~!$Q0~!$Q0~12N!vf$!%E421Mf~O!%E/%f6f1!#7j>!#7`%!wY0D!sc%!#81+6O2S84Q1|f6p!$w,'!#7i'Q7g!sS/;O2S85Q1|f;p!$=j$!sB,:O2S86!#L>'!$wA$!$Qz%f=O2S87Q1|f>p+01M!#L[-!#7m'!$e+$88O2S89Q1|Q88!#5Y$8:!t5,>O2S8;!sp+O!t5$G!sq3!#L'&8<!#8w/O!#8w+8=!#8w5P!tP%!t2$?!tP$!$a1$S8@Q1BQ!$>y$Bp!$x['M!sg3R!tF'A!#9'/S!#9'+8B!#9'2!#LM$8C!#8J+T!ts+!$[z,FO2S8EQ1|fFp!$yO'S!sp0!#7Y$8F!sp,W!sp+G!#9<2!#Ln$8!$:@,!$ds'8!$:@+fJO2S8JQ1|fJp+01!%90$X!sp0!#7j$8!#9M,!#M7'8L!#9M2!#M7$8M!#8l+\!sS+!%$J+fNO2S8OQ1|fNp+01_!tE$]!sp0!#MX$8P!sp,_!sp+Q!#9^2`!sS%!#N,,`!#8}&8!%>++fRO2S8TQ1|fRp!#EJ$O2fe!sp0b!sp%U!sp,c!sp+V!$'N22I!$8gB]!$8U54Q4xO4S8WO!$fdf!$6,$6!xt$X!$2WI!#u[D!tG@8X!#LL/!#;hZj!#vOJ!u|Gm!$1l,S8Y!$1kX!s+$=!$0|3|!$}b$S8ZQ2U!#L1%4f!%j=$!$}e$6!$/r,5`Q1|f4f5!#bS+S8[!$/GQ=S8\!#<|1!$C8$8]!s5,!#8I/!sE$p+01gfVfM!|f%[f_!$}x/W!s+$X!#:qA!#=M~!#=M~!#=M~!#=M'O2i2`2Hj!sf$`i2a1!s1%a!#=AA7aQ1BQ!#<y%Q7b!#<w+!#MV$7eQ7f!sI$!#<S$Q7g!sI$AQ7BQ!#Le$7jQ7k!sI$!#;g$Q7l!#;e%7EQ!#Kt$7nQ7oQ!#:j+Q7!#pK$MQ7HQ!#K1$7rQ7s!sl$!#9d$Q7t!sI$RQ7KQ!#JF$7vQ7w!sI$!#8h$Q7x!sI$WQ7NQ!#I[$7zQ7{!sI$!#7l$Q7!$/8$_Q7QQ!#Hp1!$I@5EQ7~!#]N48^!#6M71]!$uu-f1Q!#68o1:O2S8_!#68~!#68+!#^]$!t<5!#4_p!#4V$7]Q!#3}V`f0Q!#Ii-p+01aQ83fRfI!#>c$UfY!#3\/!#36~!#36~!#36~!#36+!%FI$!#va&8aQ10Q7!%2r-!%iN%Q!#th'8bO2Q1|Q8b!%hf5!#th2!%e|$8cQ72!#v;7f1Q!#tX&f~Q74!sK&O1S8dO!s?,!#qB$~O2S8eO3Q!#tB7!u9$!#t=+79f~f~!#rl$!s`%fQ8dQ8eQ7;Q!#sUK=!u+'!s^%!#s:?7>Q7?!tC$8f!#rt-f~!#rq0!s6$!#rL$8ef~!#rk+f~!#rh-8e!#rh+7!&BI$!#7i=!#rT+EO!#rT,F!#rT%!#rJ,H!t=%!#r?1J!#r?%7CQ!#qi$!#q^1N!#q^%7FQ!#q0$!#pv1R!#pv%7IQ!#pR$!#p@1V!#p@%7LQ!#ot$!#ob1Z!#ob%7OQ!#o>$!#o+1^!#o+%7RQ!#n`:!#mnO!#kpD!#kQ[!#6a@!&?Z$!%go&!%X'0!#l0/!#k[~!vM$[Q!#k1$1!%k>+2O2f8O2Q!#k1i!#3$$Q7^Q!#jj-b!#jj4bfRf[fi!#jj~!#jj~!#jj~!#jjb!#j`,CO2S8g!wb&D!%o^'p!#j`'8h!#j`2FO2S8iQ!#D0+!sb$H!sb0!#j;$8j!#D=7!sV$L!sV0!#iW$8k!#DJ7!sV$P!sV0!#ht$8l!#DW7!sV$T!sV0!#h>$8m!#Dd7!sV$X!sV0!#g`$8n!#Dq7!sV$\!sV0!#g&$8o!#D~+Q80Q81!#@$1!sZ0!#bk%pp+01`!u%$!#bk~!#bk~!#bk~!#bkPN!#bk,5!#bkO!wY$!#bk,!#ba,F!#Lh+1|f8Q8j!sI&!#bW+!$/S%!#bM,J!s[$:Q!#bC,L!sK&9Q!#av$!#al,N!#M,%8<Q!#a>$8?Q!#`q3R!#M/%8AQ!#`C$8CQ!#_w$!#_m,!%r0$SQ8FQ!#_I$8HQ!#^}$!#^s,Z!sK$XQ8KQ!#^O$8MQ!#^'$!#]y,^!sK$]Q8PQ!#]U$8RQ!#]1$!#]#,!#O|$eQ8UQ!#\[V!#MD&!$mH/!#MF%S8q!#MIl7Q4!&8c$8r!$$p&8s!#\c~10Q8r!#\c8!#MQ`Q8\f0Q!#YK6Np!#YK-f!#YK+Z!#YK~!#YK~!#YK~!#YKb!s`$`!s+$!#Y@B8g!#3X,Q8h!#3V+!#<6/!#Y@+8j!sI$!#Y@>8k!#39%!#Y@<8!#Yc$!#Y@>8m!sI$!#Y@>8n!sI$!#Y@>8o!sI$!#Y@9!#Xr,!~0E!}K~!}K%!#Wv%r!}Ks!#W'6`Q8p!#W'+T!#W'~!#W'~!#W'~!#W'Jt!y`$!$1--!&@j%!#W',!$SG%8!&@k6ef!zM%!&@k55SO!&@g>!t/$!t1'!$Se%8v!$Mx6OOi2b6wf_ib!ut%bi2c6wf_h!s6&ci2d6wf_p!s6&di2e6wf_w!s6&ei2f6wf_ad!z,%fi2g!s6%!$pU$gi2h8wf_wrap!sX%hi2i6wf_ti!s6%ii2j9wf_inlen!s9%ji2k!sk$!sI&ki2l6wf_n!s6&li2m!ts$w!s6%mi2n!u;$h!s6%ni2o6wf_ms!s6%oi2p6wf_sl!s6%pi2q8wf_look!s8%qi2r7!tS$!sY&ri2s:wf_hshift!s:%si2t9wf_hmas!s^&ti2u!tX$!t$&ui2v7!s]$r!s7%vi2w!sG$!s~&wi2x9wf_w!sj,xi2y!w%$!sj&yi2z7wf_wsz!s7%zi2{!w:$!sG&{i2|!sG%!t3&|i2}!sG$!t3&}fKfJfIfHfGfF!&Vd$fBfAf@!'%T%!'&y$!'+q$!'/>$3f2!{W$Li2~5!sp$i30!sy%ri31!s9$li32!s9%zi335!u$$i348!uD'i355!u`$i36!ui%ri37!s9$li388!vX'i399!vx+i3:!x$$nsi3;7!wZ&i3<5!wu$i3=5!x6$i3>5!xO$i3?!sx$wi3@5!y%$i3A5!yB$i3B8!y^'i3C5!yz$i3D7!z=&i3E!yk$d1i3F!s0%2i3G!uR$bi3H!uH$bi3I!t/$bi3J!tA$bn30!~c&101L112~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13JQ38Q3=Q3@Q38Q1>g00TfS8w!&Km%!'3W$8xQ8x!%Ty%>!~I$ffCO1!s,&O3S8y!sB,1P!&\v$P!sB'z!s?'O!s?%O!s?'{O2S8|O2Q1uQ8wQ8xO2Q38Q8yQ8|!$VC%!t0&!s>%zQ8{!s>&!t+&2!s5'!sz%2!%5V$S8}!t]&!u>'Q3<O1O1!u<4!s>$!u=+!u:/!s@%!u;'!u8+!s=&!u9&!#5^$eQ3=e!ve$>Q3?!t`'A!to02jO2O4S8~O4O4Q2g!%cY$!sm$f7O6!t7&f6O!%Cm$!&bT/n!&gp'Q2nO1S90O!&kc$nO1Q9!t{$!s>%1!&kc,91O!&kc$!sK$1Q!sC%S92!&ay,9!#7k&!uS%A!sS%!&k^5nO!&k^-ei3K2LtpB013K!$n2&!&k\$Q2vO!&k_@zQ!&il$}O2S9!&gg-9!&gg8!&i+9zQ31!&fI&94!sm/4!sm8Q!&h<835!&bu+S95!sn/5!sn3!&g4239Q3:O2Q3;O2S96!vv/6O2S97Q!&eB=3A!&d>13BQ3CQ3DQ3FQ3GQ3IQ3JQ3KQ3LQ3NQ3PQ3QQ3RQ3SQ3TQ3VQ3ZQ3]Q3`Q3bQ3eQ3gQ3jQ3lQ3qQ3tQ3vQ3xQ!&V2/4!&NL&!ua$8!&S{-98!&S{%Q44Q!&RS49!'<A$!&RI398!&RI'!&QL4!s[%!&QL3!sZ%!&Q=2!tO$|!so$;Q!&O|4!sr&!&O|2!sr%!&Om598O1S99!#?c$99!&Om7!&4F8!sk'1Jp!&4F+3!s5,!&N-+!&4K2!s`1E!s`1EO1!&M,+!&4P2!s`1I!s`1IO1!&L,+!&4U2!s`1M!s`1MO1!&K7+!&4W2!s`1Q!s`1QO1!&JA+!&4\2!s`1U!s`1UO1!&IK+!&4a:!%+22!&3nbh!&C-,mQ1n!%B&'S9:!#LjB!&DR-!#n`O5AQ4{!$4JG9:!%'sY!&2cDf0Q15f1!';i%6!$z>+f2O2f7!#8'$5E!%t8%5!$3y&O!&2a\!xX+YO1!&2O+O2Q4r!#O2%!&2m4!sX,p+01FfSf]!&2t~!&2t~!&2tn!|Y/!#4`%;!|Z%9;Q1=!s9&<O2!&BF1!s>%=O2eQ!&3^'9<Q9=!&3^&Q!%tZ1!sW%!&$Z%9!&$Z&!%tZ2!sL%?!sL&?!sL+!%tZ0!sL%!%Z<%9@!%r}'!%tZ0!sL%AO1S9B!%tZ4!s?%C!sj&C!t8+!%tZ&9BQ!sD%!#Q$&9AO!%tZ7!so%D!so&D!t[+!%tZ0!t[%E!vy&E!%tZ39E!%tZB5PQ5QO2Q!%rW%9FO1S9!%xJ%9G!tE&S9H!|X%!%rW+!t;%3Q!s@+Q!$|-C6{Q6|O2Q6}O2S9I!#SN%9J!t;&J!$zH7!$,I=!si,K!si&K!$,I7!#V/=!si,!%\Y%9L!#V/P9F!#V/@9I!#V/'9!%yo%9M!#V/8!|z$b!s+$c!s+$d!s+$!'QH$f!s+$g!s+$h!s+$!%$K$!$<m$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$!$|h$!$|?$!'R@${!s+$|!s+$!#Rb]!#OW~!#OW,97Q3@Q!#M=496!#M=896!#M=:!s@$!#M=4!s=%!#M=197eQ!#LpWm!#Lp,mO1S9N!#Lp%mO1Q9NQ1P!s>&O!#Lp-O!#Lp%!sK$OQ!sC%S9P!#Hx-PO!#Lp1m!#Lp8m!#Lp2L2G!z5$3L!%0tL!uN%Af@!uN&1vQ11Q2]!t0$!%/],?!%1@+?O!%0n&?O1fA!'9e%Af>O!'9e%S9Q!%0-'Q9Q!'AH$O1O2S9R!%0/$Q9R!s<&2S9S!%0,$Q9S!s:,TO1S9UQ1JQ9TO1O2Q2aQ9TQ9UO2Q9T!%4],101S9V!wR,9VO1S9W!wR%9VO1Q9W!y&$!s>$X!w5%Y!wU'X!wU%9YO1Q9XQ!sF'Z!wU+?Q9Z!wU29Z!wU%?!wU1!s=$2[!yp,!vx+g02NRf?!v@$3S9[!t'/[!t'3[!t'9[!t'1i3M2HnpB213Mi3N3Lhs!s3$Ni3O3Vw!s3%Oi3P3V!s@&Pi3Q3Vhl!s3$Qi3R3Vp!s3%Ri3S3Vw!s3%Si3T4Vin!s[%Ti3U5Vlook!s5$Ui3V3Vs!sP%Vi3W3L!t9&Wi3X5H!'_o&3Xi3Y3Hsl!s3$Yi3Z2HW!s2$ZpB0120i3[1s!s7$[i3\2h!s2%\i3]2w!s2%]o").
Qed.

Lemma read_buf_wf : forall ws hs s off more,
  fw_wf ws hs s -> off = ds_strstart s + ds_lookahead s -> 0 <= more -> off + more <= 2 * ws ->
  let r := read_buf s (RB_window off) more in
  fw_wf ws hs (fst r) /\ fw_const s (fst r)
  /\ ds_lookahead (fst r) = ds_lookahead s /\ ds_strstart (fst r) = ds_strstart s /\ ds_insert (fst r) = ds_insert s
  /\ ds_hash_shift (fst r) = ds_hash_shift s /\ ds_hash_mask (fst r) = ds_hash_mask s /\ ds_w_mask (fst r) = ds_w_mask s
  /\ ds_ins_h (fst r) = ds_ins_h s
  /\ 0 <= snd r <= more /\ (cs_avail_in (ds_strm s) <> 0 -> 0 < more -> 0 < snd r)
  /\ cs_avail_in (ds_strm (fst r)) = cs_avail_in (ds_strm s) - snd r.
Proof.
  intros ws hs s off more HW Hoff Hmore Hom r. subst r.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_ni _ _ _ HW) as Vni.
  pose proof (wf_inlen _ _ _ HW) as Vil. pose proof (wf_wl _ _ _ HW) as Vwl.
  unfold read_buf. cbv beta iota zeta.
  set (ai := cs_avail_in (ds_strm s)). set (len := if more <? ai then more else ai).
  assert (Hlen : 0 <= len <= ai /\ len <= more /\ (ai <> 0 -> 0 < more -> 0 < len))
    by (subst len ai; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  { cbn [fst snd]. split; [exact HW|]. unfold fw_const. repeat split; try reflexivity; lia. }
  cbn [fst snd].
  assert (Hbytes : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) -> 0 <= b < 256).
  { intros b Hb. eapply arr_slice_In; [|exact Hb]. intros i Hi. apply (wf_ib _ _ _ HW). subst ai. lia. }
  pose proof (wf_wrap _ _ _ HW) as Vwrap. dsred.
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2]]; dsred.
  all: split; [| unfold fw_const; dsred; repeat split; try reflexivity; subst ai; lia].
  all: destruct HW; constructor; dsred; try assumption; try (subst ai; lia).
  all: try (rewrite arr_len_upd; assumption).
  all: try (pose proof (wrap64_range (cs_total_in (ds_strm s) + len)); lia).
  all: try (intros i Hi; rewrite (arr_get_upd _ _ _ _ 0);
            destruct (_ && _) eqn:E; [|apply wf_wb0; exact Hi];
            apply Hbytes; apply nth_In; apply Bool.andb_true_iff in E as [E _]; apply Bool.andb_true_iff in E as [E1 E2];
            apply Z.leb_le in E1; apply Z.ltb_lt in E2; unfold zlength in E2; lia).
  - intros _. apply adler32_upd_range. exact Hbytes.
  - intros _. pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hbytes). lia.
Qed.

Lemma fill_window_insert_wf : forall n ws hs s str,
  ds_insert s = Z.of_nat n ->
  fw_wf ws hs s -> 0 <= str -> ds_insert s = ds_strstart s - str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  let s' := fill_window_insert (Z.to_nat (ds_insert s)) s str in
  fw_wf ws hs s' /\ fw_const s s' /\ ds_lookahead s' = ds_lookahead s /\ ds_strstart s' = ds_strstart s
  /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s).
Proof.
  induction n as [|n IH]; intros ws hs s str Hn HW Hstr Hins Hbig s'; subst s'.
  - rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact HW|]. unfold fw_const. repeat split; reflexivity.
  - rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. cbv zeta. dsred.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
    pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_wmask _ _ _ HW) as Vwm.
    pose proof (wf_wl _ _ _ HW) as Vwl. pose proof (wf_pl _ _ _ HW) as Vpl. pose proof (wf_hl _ _ _ HW) as Vhl.
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))).
    pose proof (update_hash_range s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) ltac:(lia)) as Hh.
    fold h in Hh.
    assert (Hy : 0 <= Z.land str (ds_w_mask s) <= ds_w_mask s) by (apply land_mask_range; lia).
    set (s4 := set_insert (set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
                          (arr_set (ds_head s) h (wrap16 str))) (ds_insert s - 1)).
    assert (HW4 : fw_wf ws hs s4).
    { subst s4. destruct HW; constructor; dsred; try assumption; try lia.
      - rewrite arr_len_set. assumption.
      - rewrite arr_len_set. assumption.
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb0; lia | apply wf_pb0; exact Hi].
      - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb0; exact Hi]. }
    change (set_insert (set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
                          (arr_set (ds_head s) h (wrap16 str))) (ds_insert s - 1)) with s4.
    unfold MIN_MATCH. destruct (Z.ltb_spec (ds_lookahead s + (ds_insert s - 1)) 3) as [Brk|Cont].
    + split; [exact HW4|]. subst s4. unfold fw_const. dsred. repeat split; reflexivity.
    + assert (Hn4 : ds_insert s4 = Z.of_nat n) by (subst s4; dsred; lia).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn4; lia).
      destruct (IH ws hs s4 (str + 1) Hn4 HW4 ltac:(lia) ltac:(subst s4; dsred; lia) ltac:(subst s4; dsred; lia))
        as (HW' & HC' & HL' & HS' & HA').
      split; [exact HW'|]. revert HC' HL' HS' HA'. subst s4. unfold fw_const. dsred. tauto.
Qed.

Lemma fw_insert_wf : forall ws hs s,
  fw_wf ws hs s ->
  fw_wf ws hs (fw_insert s) /\ fw_const s (fw_insert s)
  /\ ds_lookahead (fw_insert s) = ds_lookahead s /\ ds_strstart (fw_insert s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fw_insert s)) = cs_avail_in (ds_strm s).
Proof.
  intros ws hs s HW. unfold fw_insert, MIN_MATCH.
  destruct (Z.leb_spec 3 (ds_lookahead s + ds_insert s)) as [Big|Small].
  2: { split; [exact HW|]. unfold fw_const. repeat split; reflexivity. }
  cbv zeta.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
  pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_ins _ _ _ HW) as Vins.
  set (str := ds_strstart s - ds_insert s).
  set (s1 := set_ins_h s (arr_get (ds_window s) str)).
  set (s2 := set_ins_h s1 (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + 1)))).
  pose proof (wf_wb _ _ _ HW str ltac:(lia)) as Hb0.
  pose proof (update_hash_range s1 (ds_ins_h s1) (arr_get (ds_window s1) (str + 1)) ltac:(subst s1; dsred; lia)) as Hh1.
  assert (HW2 : fw_wf ws hs s2).
  { subst s2 s1. destruct HW; constructor; dsred; try assumption. revert Hh1. dsred. lia. }
  destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s2 str ltac:(subst s2 s1; dsred; lia) HW2 ltac:(lia)
              ltac:(subst s2 s1; dsred; lia) ltac:(subst s2 s1; dsred; lia)) as (HW' & HC' & HL' & HS' & HA').
  replace (Z.to_nat (ds_insert s2)) with (Z.to_nat (ds_insert s)) in * by (subst s2 s1; dsred; reflexivity).
  split; [exact HW'|]. revert HC' HL' HS' HA'. subst s2 s1. unfold fw_const. dsred. tauto.
Qed.

Lemma fill_window_body_wf : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  fw_wf ws hs s' /\ fw_const s s'
  /\ (brk = false -> ds_lookahead s < ds_lookahead s' /\ ds_lookahead s' <= 2 * ws).
Proof.
  intros ws hs s HW Hlook. rewrite fill_window_body_eq.
  pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
  { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  -
    destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
    set (s1 := fw_slide s ws (fw_more s)) in *.
    assert (Hm1 : wrap32 (fw_more s + ws) = 3 * ws - ds_lookahead s - ds_strstart s).
    { rewrite Hmore. rewrite wrap32_id by lia. lia. }
    rewrite Hm1.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
    + split; [exact HW1|]. split; [exact HC1|]. intros; discriminate.
    + destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 eq_refl
                  ltac:(lia) ltac:(lia)) as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
      destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) (3 * ws - ds_lookahead s - ds_strstart s)) as [s2 n].
      cbn [fst snd] in *.
      pose proof (wf_sl _ _ _ HW2) as Vsl2.
      destruct (fw_insert_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(destruct HW2; constructor; dsred; try assumption; lia))
        as (HW3 & HC3 & HL3 & HS3 & _).
      split; [exact HW3|].
      split; [revert HC1 HC2 HC3; unfold fw_const; dsred; intuition congruence|].
      intros _. rewrite HL3. dsred. specialize (Hpos A0 ltac:(lia)). lia.
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + split; [exact HW|]. split; [unfold fw_const; repeat split; reflexivity|]. intros; discriminate.
    + destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) (fw_more s) HW eq_refl ltac:(lia) ltac:(lia))
        as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
      cbn [fst snd] in *.
      pose proof (wf_sl _ _ _ HW2) as Vsl2.
      destruct (fw_insert_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(destruct HW2; constructor; dsred; try assumption; lia))
        as (HW3 & HC3 & HL3 & HS3 & _).
      split; [exact HW3|].
      split; [revert HC2 HC3; unfold fw_const; dsred; intuition congruence|].
      intros _. rewrite HL3. dsred. specialize (Hpos A0 ltac:(lia)). lia.
Qed.
