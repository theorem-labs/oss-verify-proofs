(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit Z_slow_frame Zg_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_ledger Zg_defl_ifaceA Zg_defl_iface2A Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_GzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_BdAlign DAB_Run4 DAB_Run4r DAB_Stmt4 DAB_Top4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_WKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DAB_Q2 () := KReplay.lz_vm "#$-jI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@49Datatypes4bool00C!tsn5GzDAB6DAB_Q29slow_walkK!tQA1C!u373iffC!s_<andb!sD=negbC56Stdlib6ZArith6BinInt1Z3eqbC!w`}8ds_level!ul,7Numbers7BinNums1Z01!tP~;ds_strategy!t5q6ZIface>Z_HUFFMAN_ONLY!t2x5Z_RLE!x3=leb!w#@2!sD=8positive01!sKG3!|j83and00!zA,7Classes9MorphismsDiff_impl_subrelationC4!uG&4Bool!s'$=andb_true_!{Y0!sx5B!so-_proper!sU?:respectful!sM5>!sM+_Prop@and_iff_m!s=&!sX-Program6Basics4impl!~0=unit!~0/!te5F!u</!tq?!sY,@!sY1f!sS@Freflexive!vB&_proxy!sY?I!sY,!sc0!s\7?R!x9'!s6%=iff_R!s\'!#5AA2!xn7neg!xnIN!t5+_partial_app!wy6!zf/notI!{L<1Z00!|r<7eqb_neq!sG<2lt!sB<6leb_gt!tb87!z'$ndK!u#8and01!}&85False!}+/!sC-9!sC$_ind!#;8<prod!#;8p!#4^'3arr!t#q5ZProg3blk!uG<6option!uIs=RefDeflSafeL02SFK!vpA!#:k~9ds_statusC35stdpp7tactics<f_equal_help!ya82eq!#?C97!sb&!u/~=ds_good_match!t7~Ads_max_lazy!t;~!t;%=ds_nice!t7~!t7%C!uL&chain_length!#C<~ds_ins_!t2~e?!uI$tch!uE~!uE&>ds_prev!t8~!t8&B!uK+available!z=~=!uN'!z=~!z=$>!uM+start!t8~<ds_lookahead!t6~;ds_sym_nex!uE~e7ds_wrap!wb~>ds_lit_bufsiz!z,~!z,$bl_tree_fc!~y~?ds_dyn_l!t9$dl!t9~!t9'd!t9~!t9&!v]/!uJ~!uJ,l!wp~!wp2d!t9~!t9&8ds_dep!#7e~!~t$bl_coun!~t~e:ds_opt_len!z-~=!#DZ%ic!t7~!#7Z&hash_!#4-~!#F{%w_mask!uC~!uC+!t6~!wd'!vS%hif!#9y~7ds_!#<;~!t1&prev!vM~=ds_last_flus!~ar!#OG-I22KV!~Y~:!#?^%en!wW~e>ds_window!}J~!}J-!t3~!t3,bits!~W~!~W+!t6~t!#O1%pending_buf!vZ~!vZ+gz!~_~!t3'method!#4w~!#4w$!#Gro!#qY/3LSF!u6~!#nG%!#MXu9!t5&Lz;putShortMSB!#mD<add!#ma=or!#cM<shift!#F:q!#ai%:Z_DEFLATED!tk=sub!#ncF2!#uc;3or!#ub=lt!#ub~;PRESET_DICT!w%=modulo!#9y~set!#a{&!t4}8!t4%rm!yCx6wrap32!zgBr!uV~8cs_adler!#5H~!#38$m!u]<4la!#?-~e:cset!u]w!#4`+<!t+$32_ini!#N2~:BUSY_STATE!t4q;!t4'afe7zhdr_st".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition slow_walk (x : deflate_state) : bool :=
  negb (ds_level x =? 0) && negb (ds_strategy x =? Z_HUFFMAN_ONLY) && negb (ds_strategy x =? Z_RLE) && negb (ds_level x <=? 3).

Definition q2 (flush : Z) (d x' : deflate_state) : Prop :=
  ds_sym_next x' = 0 /\ ds_lookahead x' = 0 /\ cs_avail_in (ds_strm x') = 0
  /\ (slow_walk d = true -> ds_match_available x' = 0) /\ (flush = Z_FINISH -> ds_status x' = FINISH_STATE).

Lemma slow_walk_spec : forall x, slow_walk x = true ->
  ds_level x <> 0 /\ ds_strategy x <> Z_HUFFMAN_ONLY /\ ds_strategy x <> Z_RLE /\ 3 < ds_level x.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_Q2 ()) [] "##_Op%1p%2p'2g0000g001[S10g0025S11g002Uf0O1g0048S12O3g004XS13Q10Q!sG$51S14Q!s%$g005OS15g005mS16g006JS17f1!sh$7nS18O2O1Q15Q!sD$8LS19!sD&:3S1:O2O1O2!sF%Q!sA+;WS1;!sA%S1<Q!t/$=2S1=Q!t&+=Og00=mg00>RO1O1S1>O2O1S1?O2Q!u-&?7S1@!u-%Q1<!s<$!s4'?!s4$O2S1AO2g00?RS1B!sC'!uT&!td'7f!u9$!u@-Q19!s:%!u6&S1C!s?2!u4$S1DO2S1E!sB$=!so+!tw&F!tw&Q!tr,E!s7$S1G!s7'F!s7&HO2f0O3i205lemmapB0120g00@CS1I!uS$?!sI$2Q1AQ13Q1G!s}-C!uq0D!uq+J!uq$@dS1Kp-0!s%%i211BpB1121i221A!s1$2S1Lg00ASS1M!sP+pB1000!t;$!s;&!s2$3O4S1NO4S1OQ1@g00B:S1PQ!s_1121!s_2g00BlS1QO4S1RO4S1Sg00CJS1Tg00CjS1U!sf73g00D]!sh%O2S1VQ1NQ1RQ!sT'!sK%Q1V!s+$QQ1BO8O8S1W!xY1!xV'3!xV+S1X!x@,3!xY+S1YO2S1Z!sB2!x\&[!x@5Z!x/&\!s7'[!s7&]O2f0!s;'!y5'3!y5+!sL&^Q1^g00EJS1_!vF+F=!s1+G3O3S1`Q1^O4O=!y+%Q1I!xa$D!y#'@Q1JQ1HO2!u{$\!tl-X!y/0Y!y/+aO2Q1KQ1LQ!x3$Q1PQ1SQ1TQ1W!sd-!vW-4!vW&S1bO1S1c!v>,4!vZ-d!v>&S1e!up-!sM,;!up-f!u0&!t<+c!s?&g!s7'd!s7&hO2S1iQ!sX%PQ1eQ1if0Q1f!s%$!vU&Q1`Q1fO4O6!w:34!w:3jQ1j!s^1j!v{2XQ1Y!v{-@Q1aQ1]O2Q1^!w'&!ts+bg00GcS1kO3S1l!vuB@!v417f5!vu+m!tm+n!vY35!w$&S1o!sK+pO2S1q!sP8!w'/r!w'3mQ!tx%sQ!si%tQ!sJ%PQ1qQ1t!s/$nQ1sf0Q1p!s%$!vF/p!v~%r!s%$!s?/r!w?75!w?3uQ1u!s^1u!w?,g00HCS1vQ1bO1!wA/@Q1lQ1hO2!xp&j!wI&p!t>'o!uJ&w!wDK!wA$6!wA&!sc&x!vj36!w<+y!u7+zO2S1{!sP8;O2S1|!sP+}!u6,!t$+y!t9&~O2S20Q!sJ%PQ1{Q!ut%dS21!#5Z6N!uC'x!v[1xO4Q1zQ1~f0O;Q1}!s%$!sG/}!w\76!w\222Q22!s^022!{u/vQ1o!wW4sQ!w4%!yR$u!wW&}!t9'|!u_%23!wWP7!wW/!s@-9!s@%:!s@&O2S24!wI37!wI'25!uN+6!u$%!sS+25!te&7O2S28Q!w3A24!v214O4Q26Q27!w3%!vr17!vr&S29!tM+:Q2:!si1:!vu2|!vu020Q!vO$22!vm%2:!u-'9!u-&;O2!u':R!sj$K!sA2!#=V&!wB3O7S2<!wG68!{x02=!wJ08!wJ/S2>O2!sE5;!sE+?O2S2@!uu1@O4!vV38!vV+A!vV&!uj'A!so&Bf0O;!vR,29!vR,28Q!v1$13Q2=g00I_S2CQ10g00J8S2D!uI-3O1S2E!zLP9!v'1F!ud09!v'1GO2S2H!sH5!v-,I!xU,CQ10Q!tl%9!tl-JQ!sm%KQ!sS%PQ2HQ2K!s/$FQ2Jf0Q2GQ2G!vr1G!~@$2IQ2I!s?1I!~Y/=!t;+>!t`+LQ2L!sY1L!#72/JVS2M!y+/!~`12EQ!xr$2?O2Q2B!wM&G!uU-!vD+!uU$N!wCD!v7/:!v7-O!vv0:!w@1PO2S2Q!sH5!w@,R!w@,O!tl0:!tl-SO2S2TQ!sS%PQ2QQ2T!~~CO!v\1OO4Q2PQ2S!~~$2RQ2R!sG1R!wX4:!wX1UQ2U!sY1U!#37,2M!z7/!wS2JQ!w#$!yP$2L!wS&R!ue5;!ue%V!wSP;!wS+!sw0;!v^+O2S2W!wJ0;!wJ1X!t{%2W!sg5!t`&YO2S2Z!w9CW!v=1WO4Q2XQ2Y!#79-=!u%+!vx,[Q2[!sa1[!vx4!yM'!#78-TQ!vI$2U!vp&[g00K7S2\Q1>!t5&O2S2]!#7>@!#6j'!vs/<!{H-^!v50<!zV-_O2!sB5!vQ&`O2S2a!uM1a!#6a+=!t4+!u~'Q!u-+<!u-%b!#6Z+g00KS!vX/!#6c'ZQ2]O2g00L3S2cQ2aQ2b!s?$^!s+$_!s+$`Q2bO2O2O2!sG$!t6'=O1O2Q2c!us3>!us-d!uW0>!us-eO2S2f!sE5!uv&g!s|$d!s+$e!s+$g!tH,>O1!t^%O2Q!sj2?!sj+Q2c!te0@!te-h!sZ0@!te-i!t:$h!s+$i!uP1!sO&!t'&!tZ'@!tZ/!s~1A!s~+g00LPS2j!t_0B!t_&S2kO1S2l!t<3B!se&S2mO1S2n!sF8;O3S2oO1S2p!tb,B!xp%qO2S2rO2Q2kf2!#[\%LkS2sg00MHQ2sf0O2S2ti232H4pB2123i242H1!yM$4Q2leQ2jQ2nQ2rQ2mf1f0O1Q2sQ2t!sT%!sN'n!sN%pQ2qQ2of3!sN;pef4O!s$$i252H!s>%5i261H!s1$6f1O5i272H2!s6$7!s_%!s<%82H0!s6$8!sR&0O5i291W!t2$9!s+a0129i2:1x!s1$:o").
Qed.

(** ** fields: symbols with LMA (lookahead, held literal, input), and level / strategy *)
Definition QF (x : deflate_state) : Z * (Z * Z * Z) := (ds_sym_next x, LMA x).
Definition LSF (x : deflate_state) : Z * Z := (ds_level x, ds_strategy x).

Lemma q2_mk : forall flush d0 x y, QF y = QF x -> ds_sym_next x = 0 -> ds_lookahead x = 0 -> cs_avail_in (ds_strm x) = 0 ->
  (slow_walk d0 = true -> ds_match_available x = 0) -> (flush = Z_FINISH -> ds_status y = FINISH_STATE) -> q2 flush d0 y.
Proof.
  intros flush d0 x y E S L A M ST. unfold QF, LMA in E. injection E as E0 E1 E2 E3.
  split; [rewrite E0; exact S|]. split; [rewrite E1; exact L|]. split; [rewrite E3; exact A|].
  split; [intros W; rewrite E2; exact (M W)| exact ST].
Qed.

Lemma QF_flush_pending : forall s, QF (flush_pending s) = QF s.
Proof. intros s. unfold QF. rewrite LMA_flush_pending. destruct (SNMA_flush_pending s) as [E _]. rewrite E. reflexivity. Qed.

Lemma SF_LSF : forall s s', RefDeflSafeL0.SF s' = RefDeflSafeL0.SF s -> LSF s' = LSF s /\ ds_status s' = ds_status s.
Proof. ltac2:(KReplay.run1z (kr_t_DAB_Q2 ()) [] "##QBp%1p%2p'2g0000S10Q10g001[S11g00MgS12Q!s%=g00J8S13Q13O2S14!s-&5!s-&6!s-&7!s-&8!s_'8!s7&9!s-&:O2S1;!t175g00NGS1<O2S1=Q!s-%>!s-&?!s-&@!s-&A!s-&BO2S1C!u':<!sK&D!tJ&E!s-&F!s-&G!s-&H!s-&I!s-&JO2S1K!sr1E!tr%!s;/g00O`S1Lg00Q8S1MQ1LO1O2Q!s0@O2S1NO2S1O!t;&P!s-&Q!s-&RO2S1S!t0$7!u6&TO2S1Ug00QZS1Vf0O1Q1Vf1O1O3g00LPQ11Q14g00S9S1WQ!wk$g006JS1Xf1O1g008LS1Y!sY$4Q!sI'Q1Xf2O1Q1Yf2O1O4O3!so$3g00SYS1Zf1O1Q1Z!sC$3S1[g00U>S1\!sa$!sm1!tZ$!t#3O3Q!tB%!t0&Q!sa&3Q14pB1!zD$]!s[+O2S1^Q1^!su&!sj&g00U[!sG$]!sY%Q1^O2g00V5S1_!vA$3!s+$2Q!zB$Q13f0f0i201pn2001120000!s+%000i211tpB0121!tH$!sZ%W!xH$!s/%4!s/'!vd&VRS1`!vd&X;S1a!vd%g00YhS1b!s4+[QS1c!w$'!v0%4S1d!t4GQ1`!v>%a!wO%Q1b!s/'c!s/'!vp%4S1eQ1_!|e$7Q!|t&!uz&f0f1!ui7!ud-!sP%d!w]&O4S1f!s>-e!xx+S1g!t4$;!t1$!}d%8Q1:Q18!t4F!sP%!t$%9!u^'8!s/'7!s/'!wAE]@S1h!wA&^dS1i!w3+`OS1j!s4+b9S1k!s4+cgS1l!s4+ePS1m!s4+g:S1n!s4+hbS1o!s4%O4S1p!u4-g!u4bQ1h!xA%i!x/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/%O4S1q!wP$C!wM$!#5?$;Q1BQ1;!wPF!sP%!uN%AQ1<!s/$@!s/'?!s/'>!s/'=!s/'5!s/'!wY3jIS1r!}V%Z!yZ'sg00klS1t!s7'ug00mVS1v!s7'wg00o?S1x!s7'yg010jS1z!s7'{g012US1|!s7'}g014>S1~!s7&20g015iS21!s7'2O4S23!u^-q!u^kQ1r!x'%!#5R$4S24Q1t!s2'5Q1v!s2'6Q1x!s2'7Q1z!s2'8Q1|!s2'9Q1~!s2':Q21!s2';O4S2<!xL$K!xI$!#9h$CQ1JQ1C!xL%1!xL%1!xL8!sP$!ux&I!u6'H!s/'G!s/'F!s/'E!s/'D!s/'<Q1<g017TS2=f!|v$198S2>!|0'1:_S2?!s4+<ES2@!s4+=nS2A!s4+?VS2B!s4+A;S2C!s4+BcS2Df!|v'2E!u4-<!u4bQ2=!wq$2>!|I&2?!s/'@!s/'A!s/'B!s/'C!s/'Df!|v'2F!wP$S!wM$!#<m$KQ1RQ1K!wPF!sP$!uN&Q!tm'P!s/'O!u9-N!wG8DLS2G!wG&EoS2H!vY+GRS2I!s4+I;S2J!s4+JZS2K!s4+L@S2L!s4+MjS2M!w9,N!tu-F!tuYQ2G!w0%H!v['I!s/'J!s/'K!s/'L!s/'M!w#,O!w#$U!v|$U!w#$SQ1TQ1S!w#F!sP$!u<&7!}j'!#97C1OOS2P!vv&Q4S2Q!v>+R\S2R!s4+TKS2S!s4+V0S2T!s4+WUS2U!vh'!t[-O!t[PQ2P!v\%Q!v8'R!s/'S!s/'T!s/'U!vS'f0O6O6O6S2V!s,%W!s6$8!#>A&3!#>A03f0f0!#8a>fQ1gQ!sk$!si%!tq%4!si$3!siIsQ24!sb$5!s_$!#G7$!sn&!#:0BuQ25!sb$=!s_$=!#Gy&<Q15!sbCwQ26!sb$>!s_$>!sb$!#7n$=!sbCyQ27!sb$?!s_$?!sb$!#8[$>!sbC{Q2!vJ%@!s_$@!sb$!#9H$?!sbC}Q29!sb$A!s_$A!sb$!#:5$@!sbB20Q2:!sb$B!s_$B!sb$!#:z$A!sbC2Q2;!#>t&B!#>t0B!xNB23Q2<Q!z,%!s$24g00?7!#K2&1Y8S2!#Hx$2!#Id'[O2ei221E!st$2i232s'!s2$3i241s!s1$4o").
Qed.

Lemma LSF_flush_pending : forall s, LSF (flush_pending s) = LSF s /\ ds_status (flush_pending s) = ds_status s.
Proof. intros s. apply SF_LSF. exact (DeflateTaintStored.SF_flush_pending s). Qed.

Lemma QF_GS : forall X Y, GS Y = GS X -> ds_strm Y = ds_strm X -> QF Y = QF X.
Proof. intros X Y E S. unfold GS in E. injection E as E1 E2 E3. unfold QF, LMA. rewrite E1, E2, E3, S. reflexivity. Qed.

Lemma QF_clear_hash : forall s, QF (clear_hash s) = QF s.
Proof. reflexivity. Qed.
Lemma QF_bd_reset : forall s, QF (set_insert (set_block_start (set_strstart s 0) 0) 0) = QF s.
Proof. reflexivity. Qed.

(* deflate_blocks' block_done arm ([DeflateSafe.bdone_st]) keeps the fields *)
Lemma QF_bdone : forall X flush, QF (bdone_st X flush) = QF X.
Proof.
  intros X flush. unfold bdone_st.
  assert (TA : forall s, QF (tr_align s) = QF s).
  { intros s. apply QF_GS; [| apply ta_strmB].
    unfold tr_align, send_code. rewrite (k_bi_flush _ _ _ keeps_GS eq_refl), !(k_send_bits _ _ _ keeps_GS eq_refl). reflexivity. }
  assert (TS : forall s, QF (tr_stored_block s None 0 0) = QF s).
  { intros s. apply QF_GS; [exact (k_tr_stored_block GS true false keeps_GS eq_refl s None 0 0)|].
    exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s None 0 0). }
  destruct (flush =? Z_PARTIAL_FLUSH); [apply TA|].
  destruct (negb (flush =? Z_BLOCK)); [| reflexivity].
  cbv zeta. destruct (flush =? Z_FULL_FLUSH); [| apply TS].
  destruct (ds_lookahead (clear_hash (tr_stored_block X None 0 0)) =? 0).
  - rewrite QF_bd_reset, QF_clear_hash. apply TS.
  - rewrite QF_clear_hash. apply TS.
Qed.

Lemma QF_set_wrap : forall s v, QF (set_wrap s v) = QF s. Proof. reflexivity. Qed.
Lemma QF_set_last_flush : forall s v, QF (set_last_flush s v) = QF s. Proof. reflexivity. Qed.
Lemma ST_set_wrap : forall s v, ds_status (set_wrap s v) = ds_status s. Proof. reflexivity. Qed.

(* the trailer keeps the fields and the status *)
Lemma QF_trailer : forall s, QF (fst (deflate_trailer s)) = QF s /\ ds_status (fst (deflate_trailer s)) = ds_status s.
Proof.
  intros s.
  assert (K : forall T, QF T = QF s -> ds_status T = ds_status s ->
            QF (if 0 <? ds_wrap (flush_pending T) then set_wrap (flush_pending T) (- ds_wrap (flush_pending T)) else flush_pending T) = QF s
            /\ ds_status (if 0 <? ds_wrap (flush_pending T) then set_wrap (flush_pending T) (- ds_wrap (flush_pending T)) else flush_pending T)
               = ds_status s).
  { intros T E1 E2. destruct (LSF_flush_pending T) as [_ E4]. pose proof (QF_flush_pending T) as E3.
    destruct (0 <? ds_wrap (flush_pending T)); rewrite ?QF_set_wrap, ?ST_set_wrap; rewrite E3, E4; split; assumption. }
  unfold deflate_trailer. cbv zeta. cbn [fst]. destruct (ds_wrap s =? 2); apply K; reflexivity.
Qed.

Lemma LSF_zhdr : forall X, LSF (zhdr_st X) = LSF X.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_Q2 ()) [] "##R^p%1p%2p'2g0000S10g005OS11g005mS12g01ZUS13g01\<S14f0g01]`S15g0025S16g00J8S17Q11Q12Q13f0O1g007nS18O2O1g01^=S19Q19g01^ZS1:Q15g01_:S1;Q1:g01`ZS1<g01OOS1=!sg&=OS1>g01a7S1?Q!s%$g00>RS1@O1O1S1AO1S1BO1S1CO2Q1>Q!s8%DO2O2Q!s:%:Q16Q17g01a\S1Eg00=2S1Fg00:3S1Gg008LS1Hf0O1O2g01b9S1Ig006JS1Jf0O1!s}$?Q!tA'K!t&%8!s}%Q1IQ!sM/g00=mS1L!sU&O1S1M!th&@O1!sZ'2!sZ+!sC$K!sF$!sZ'S1Nn010!s#$20000!s4?!sh$O2S1Og01bVS1PO2Q1O!sK-101S1QQ1<!t3'!s%+!tp&O1S1RO1S1Sg01d=S1TQ1QQ1SO2!s$%S1UO1Q!x7%S1V!u:$6g001[S1Wg00Mg!uJ$7O2S1Xg01Y8S1Yg01d]S1Zg01fCS1[!s\$0f0Q14!s%%f2Q15!v-'!yM'2!t7+Q!yC$!x+$5Q!y9$!u8$=!sI%!xG$!xS6Q1EQ1FQ1GQ1Hf2O1O2!wf&!s\$!x$$S1\!x'32!wO+!wl62!wl/!w_W]Q!wZ%]!wZ3^!uH$SQ1TQ1^!w60_g01ggS1`g01iCS1ag01icS1bg01kGS1cQ1_!w~%d!z['B!s6%eO2!{,&ljS1fQ!sG&L!s%CR!xy'!s$3S1g!w,%_!u53hg01mHS1iQ1cQ1h!~C$nnS1jO2O2g020SS1k!x9%Y!wR$3f0!xX,1!yi-l!yi%Q1WQ1XQ1YQ1ZQ1[!y@,3!y@+f0!y-<3!y-L3!y--3!y-+!y'33!xf&S1m!y-83!y-cn!y-&n!vw3o!y--o!y-0pQ1`Q1aQ1b!w:$pO1S1qO1S1rQ!xh'Q1fQ1rQ!w|%S1sQ!wf&sO1Q!wa%Q!w\,3!w\'\!wHB4!w4$!w@:4!w@?f0!vw34!||?!sC'S1t!vw\u!vw$S1v!vf-v!vf0w!vf1wO1S1xO1S1y!vf1y!vf+z!vf'z!vf74!vf%g00U[S1{!vb%!y~%S1|Q1m!v}B5!v}?5!v}C!ve65!z[L!vT+}!vT&~!vT-~!vT/20!vT020O1S21O1S22!vT022!vT'23!vT&23!vT75!z<'!vO'4!vO$24Q1t!vOB6!vO?6!vOC!v25!u|'25!u|%26!u|,26!u|07!u|17O1S28O1S29!u|19!u|+:!u|':!u|76!u|35!u|%;Q2;i201bn0112001!tx%pB2120!s:01!s:=!~8Ku!xc-u!ue0<!ue1<O1S2=O1S2>!ue1>!ue+?!ue'?!|9>Q!{}M}!tj-}!tj0@!tj1@O1S2AO1S2B!tj1B!tj+C!tj'C!zO?!z@L25!y=-5!tj0D!tj1DO1S2EO1S2F!tj1F!tj+G!tj'G!y=?!y-$!y%_!s:-1!y=,!#<q:p!tc$q!#91Uw!s`$x!xpX20Q1iQ2!wiY27!sc$8!vb~!ul<2<!tJ$=!ulY@!sc$A!ulYD!sc$E!yP~!yP7!yd9!xy26Q10Q1V!|K'U!#<l0UO1O1S2H!{~1H!{~&Q1U!#AV12I!|7'I!|770O1O3e!tR+g0229!s;$!sD-i211XpB0121o").
Qed.

Lemma LSF_gzhdr : forall X, LSF (gzhdr_st X) = LSF X.
Proof. reflexivity. Qed.

(** ** the tail block *)
Lemma tail_q2 : forall t flush, tail_forced t flush = 1 ->
  QF (fst (deflate_tail t flush)) = (0, LMA t)
  /\ (flush = Z_FINISH -> snd (deflate_tail t flush) = finish_started \/ snd (deflate_tail t flush) = finish_done)
  /\ (flush <> Z_FINISH -> snd (deflate_tail t flush) = need_more \/ snd (deflate_tail t flush) = block_done).
Proof.
  intros t flush TF. destruct (Z.eq_dec flush Z_FINISH) as [HF|HF].
  - subst flush. rewrite hf_tail_finish_eq. cbn [fst snd].
    split; [unfold QF; rewrite SN_flush_block_only, LMA_fbo; reflexivity|].
    split; [intros _; destruct (cs_avail_out _ =? 0); [left| right]; reflexivity| intros C; exfalso; apply C; reflexivity].
  - assert (SN : ds_sym_next t <> 0).
    { intros E. unfold tail_forced in TF. rewrite E in TF.
      replace (flush =? Z_FINISH) with false in TF by (symmetry; apply Z.eqb_neq; exact HF). discriminate TF. }
    rewrite (deflate_tail_nf_eq t flush HF). replace (ds_sym_next t =? 0) with false by (symmetry; apply Z.eqb_neq; exact SN).
    cbn [negb fst snd].
    split; [unfold QF; rewrite SN_flush_block_only, LMA_fbo; reflexivity|].
    split; [intros C; contradiction| intros _; destruct (cs_avail_out _ =? 0); [left| right]; reflexivity].
Qed.

(** a strategy's result after its tail block *)
Definition sq2 (flush : Z) (r : deflate_state * block_state) : Prop :=
  ds_sym_next (fst r) = 0 /\ ds_lookahead (fst r) = 0 /\ cs_avail_in (ds_strm (fst r)) = 0
  /\ (flush = Z_FINISH -> snd r = finish_started \/ snd r = finish_done)
  /\ (flush <> Z_FINISH -> snd r = need_more \/ snd r = block_done).

Lemma sq2_tail : forall t flush, tail_forced t flush = 1 -> ds_lookahead t = 0 -> cs_avail_in (ds_strm t) = 0 ->
  sq2 flush (deflate_tail t flush) /\ ds_match_available (fst (deflate_tail t flush)) = ds_match_available t.
Proof.
  intros t flush TF LA AI. destruct (tail_q2 t flush TF) as (E & F1 & F2). unfold QF, LMA in E. injection E as E0 E1 E2 E3.
  split; [split; [exact E0| split; [rewrite E1; exact LA| split; [rewrite E3; exact AI| split; assumption]]]| exact E2].
Qed.

(** ** the loops end at a break only where fill_window left lookahead 0 and read all the input *)
Lemma bflush_nobreak : forall s b, snd (st_bflush s b) <> LBreak.
Proof. intros s b. unfold st_bflush. destruct b; [destruct (flush_block s 0) as [s' [bs|]]|]; cbn [snd]; discriminate. Qed.

Lemma srest_nobreak : forall s1, snd (st_srest s1) <> LBreak.
Proof.
  intros s1. unfold st_srest, st_decide.
  destruct (dist_cond _); [apply bflush_nobreak|].
  destruct (negb _).
  - rewrite st_slit_eq. cbv zeta. cbn [snd]. destruct (cs_avail_out _ =? 0); discriminate.
  - rewrite st_avail_eq. cbn [snd]. discriminate.
Qed.

Lemma sloop_break : forall f s flush, sloop_ok 32768 32768 f s flush -> snd (deflate_slow_loop f s flush) = None ->
  ds_lookahead (fst (deflate_slow_loop f s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_slow_loop f s flush))) = 0.
Proof.
  induction f as [|f IH]; intros s flush LOK SN; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite sloop_step' in SN |- *.
  revert SN LOK. destruct (snd (st_sbody s flush)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ flush LOK SN).
  - cbn [fst]. destruct TOK as (_ & FW & _). unfold st_sbody in EO |- *.
    revert EO. destruct (snd (st_fill s flush)) as [o|] eqn:EF; intros EO.
    + cbn [fst snd] in EO |- *. subst o. exact (AI_fill_break s flush FW EF).
    + exfalso. exact (srest_nobreak _ EO).
  - discriminate SN.
Qed.

Lemma floop_break : forall f s flush, loop_ok 32768 32768 f s flush -> snd (deflate_fast_loop f s flush) = None ->
  ds_lookahead (fst (deflate_fast_loop f s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_fast_loop f s flush))) = 0.
Proof.
  induction f as [|f IH]; intros s flush LOK SN; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite loop_step in SN |- *.
  revert SN LOK. destruct (snd (st_body s flush)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ flush LOK SN).
  - cbn [fst]. destruct TOK as (_ & FW & _). rewrite st_body_eq2 in EO |- *.
    revert EO. destruct (snd (st_fill s flush)) as [o|] eqn:EF; intros EO.
    + cbn [fst snd] in EO |- *. subst o. exact (AI_fill_break s flush FW EF).
    + exfalso. unfold st_rest in EO. exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

Lemma hu_fill_break : forall X fl, (ds_lookahead X = 0 -> fw_wf 32768 32768 X) ->
  snd (hu_fill X fl) = Some LBreak -> ds_lookahead (fst (hu_fill X fl)) = 0 /\ cs_avail_in (ds_strm (fst (hu_fill X fl))) = 0.
Proof.
  intros X fl FW. unfold hu_fill. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hl|Hl]; cbn [fst snd]; [| intros C; discriminate C].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(rewrite Hl; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
  cbv zeta in F |- *. destruct F as (_ & _ & _ & _ & _ & DR).
  destruct (Z.eqb_spec (ds_lookahead (fill_window X)) 0) as [E|E]; cbn [fst snd]; [| intros C; discriminate C].
  destruct (fl =? Z_NO_FLUSH); cbn [fst snd]; [intros C; discriminate C|].
  intros _. split; [exact E| apply DR; rewrite E; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia].
Qed.

Lemma rl_fill_break : forall X fl, (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) ->
  snd (rl_fill X fl) = Some LBreak -> ds_lookahead (fst (rl_fill X fl)) = 0 /\ cs_avail_in (ds_strm (fst (rl_fill X fl))) = 0.
Proof.
  intros X fl FW. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [Hl|Hl]; cbn [fst snd]; [| intros C; discriminate C].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as F.
  cbv zeta in F |- *. destruct F as (_ & _ & _ & _ & _ & DR).
  destruct (_ && _); cbn [fst snd]; [intros C; discriminate C|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window X)) 0) as [E|E]; cbn [fst snd]; [| intros C; discriminate C].
  intros _. split; [exact E| apply DR; rewrite E; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia].
Qed.

Lemma hloop_break : forall f s flush, huff_loop_ok 32768 32768 f s flush -> snd (deflate_huff_loop f s flush) = None ->
  ds_lookahead (fst (deflate_huff_loop f s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_huff_loop f s flush))) = 0.
Proof.
  induction f as [|f IH]; intros s flush LOK SN; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite hf_loop_step in SN |- *.
  revert SN LOK. destruct (snd (deflate_huff_body s flush)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ flush LOK SN).
  - cbn [fst]. destruct TOK as (_ & FW & _). rewrite huff_body_eq in EO |- *.
    revert EO. destruct (snd (hu_fill s flush)) as [o|] eqn:EF; intros EO.
    + cbn [fst snd] in EO |- *. subst o. exact (hu_fill_break s flush FW EF).
    + exfalso. exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

Lemma rloop_break : forall f s flush, rle_loop_ok 32768 32768 f s flush -> snd (deflate_rle_loop f s flush) = None ->
  ds_lookahead (fst (deflate_rle_loop f s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_rle_loop f s flush))) = 0.
Proof.
  induction f as [|f IH]; intros s flush LOK SN; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rl_loop_step in SN |- *.
  revert SN LOK. destruct (snd (deflate_rle_body s flush)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ flush LOK SN).
  - cbn [fst]. destruct TOK as (_ & FW & _). rewrite rle_body_eq in EO |- *.
    revert EO. destruct (snd (rl_fill s flush)) as [o|] eqn:EF; intros EO.
    + cbn [fst snd] in EO |- *. subst o. exact (rl_fill_break s flush FW EF).
    + exfalso. exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

(** ** the strategies, when forced *)
Lemma slow_q2 : forall X flush, slow_safe X flush -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> slow_forced X flush = 1 ->
  sq2 flush (deflate_slow X flush) /\ ds_match_available (fst (deflate_slow X flush)) = 0.
Proof.
  intros X flush (_ & LOK & _) WS HS SF. rewrite WS, HS in LOK.
  unfold slow_forced, loop_forced in SF. rewrite deflate_slow_eq. revert SF.
  destruct (deflate_slow_loop (lz_fuel X) X flush) as [s1 [bs|]] eqn:EL; intros SF; [cbn [snd] in SF; discriminate SF|].
  assert (BR : snd (deflate_slow_loop (lz_fuel X) X flush) = None) by (rewrite EL; reflexivity).
  destruct (sloop_break (lz_fuel X) X flush LOK BR) as [LA AI]. rewrite EL in LA, AI. cbn [fst] in LA, AI.
  cbn [fst snd] in SF |- *. unfold slow_pre in SF.
  assert (F2 : ds_lookahead (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = 0
               /\ cs_avail_in (ds_strm (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1)) = 0
               /\ ds_match_available (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1) = 0).
  { destruct (Z.eqb_spec (ds_match_available s1) 0) as [M|M]; cbn [negb].
    - split; [exact LA| split; [exact AI| exact M]].
    - destruct (F_break1 s1) as (E1 & E2 & E3). rewrite E1, E2, E3. split; [exact LA| split; [exact AI| reflexivity]]. }
  revert SF F2. generalize (if negb (ds_match_available s1 =? 0) then break1_st s1 else s1). intros s2 SF (L2 & A2 & M2).
  destruct (sq2_tail (tail_st s2) flush SF L2 A2) as [Q M]. split; [exact Q| rewrite M; exact M2].
Qed.

Lemma fast_q2 : forall X flush, fast_safe X flush -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> fast_forced X flush = 1 ->
  sq2 flush (deflate_fast X flush).
Proof.
  intros X flush (_ & LOK & _) WS HS SF. rewrite WS, HS in LOK.
  unfold fast_forced, loop_forced in SF. rewrite deflate_fast_eq. revert SF.
  destruct (deflate_fast_loop (lz_fuel X) X flush) as [s1 [bs|]] eqn:EL; intros SF; [cbn [snd] in SF; discriminate SF|].
  assert (BR : snd (deflate_fast_loop (lz_fuel X) X flush) = None) by (rewrite EL; reflexivity).
  destruct (floop_break (lz_fuel X) X flush LOK BR) as [LA AI]. rewrite EL in LA, AI. cbn [fst] in LA, AI.
  cbn [fst snd] in SF |- *.
  exact (proj1 (sq2_tail (tail_st s1) flush SF LA AI)).
Qed.

Lemma huff_q2 : forall X flush, huff_safe X flush -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> huff_forced X flush = 1 ->
  sq2 flush (deflate_huff X flush).
Proof.
  intros X flush SAFE WS HS SF. destruct (huff_safe_open X flush SAFE WS HS) as (_ & LOK & _).
  unfold huff_forced, loop_forced in SF. rewrite deflate_huff_res. unfold huff_res. revert SF.
  destruct (deflate_huff_loop (lz_fuel X) X flush) as [s1 [bs|]] eqn:EL; intros SF; [cbn [snd] in SF; discriminate SF|].
  assert (BR : snd (deflate_huff_loop (lz_fuel X) X flush) = None) by (rewrite EL; reflexivity).
  destruct (hloop_break (lz_fuel X) X flush LOK BR) as [LA AI]. rewrite EL in LA, AI. cbn [fst] in LA, AI.
  cbn [fst snd] in SF |- *. unfold huff_tailres.
  exact (proj1 (sq2_tail (set_insert s1 0) flush SF LA AI)).
Qed.

Lemma rle_q2 : forall X flush, rle_safe X flush -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> rle_forced X flush = 1 ->
  sq2 flush (deflate_rle X flush).
Proof.
  intros X flush SAFE WS HS SF. destruct (rle_safe_open X flush SAFE WS HS) as (_ & LOK & _).
  unfold rle_forced, loop_forced in SF. rewrite deflate_rle_res. unfold rle_res. revert SF.
  destruct (deflate_rle_loop (lz_fuel X) X flush) as [s1 [bs|]] eqn:EL; intros SF; [cbn [snd] in SF; discriminate SF|].
  assert (BR : snd (deflate_rle_loop (lz_fuel X) X flush) = None) by (rewrite EL; reflexivity).
  destruct (rloop_break (lz_fuel X) X flush LOK BR) as [LA AI]. rewrite EL in LA, AI. cbn [fst] in LA, AI.
  cbn [fst snd] in SF |- *. unfold huff_tailres.
  exact (proj1 (sq2_tail (set_insert s1 0) flush SF LA AI)).
Qed.

(** the strategies' safety at deflate_blocks' compress branch, as [DAB_Run4.blocks_pathgA4] gives it *)
Definition strat_ok (X : deflate_state) (flush : Z) : Prop :=
  ds_w_size X = 32768 /\ ds_hash_size X = 32768
  /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
  /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
  /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
  /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush)
  /\ 0 <= ds_level X <= 9.

Lemma bp_strat_ok : forall inp flush R finp X, blocks_pathgA4 inp flush R finp X -> blk_cond X flush = true -> strat_ok X flush.
Proof.
  intros inp flush R finp X (_ & _ & _ & _ & PT & _) HC.
  destruct (PT HC) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & _).
  unfold strat_ok. exact (conj WS (conj HS (conj SAFEH (conj SAFER (conj SAFEF (conj SAFES LV)))))).
Qed.

Lemma strat_q2 : forall X flush, strat_ok X flush -> strat_forced X flush = 1 ->
  sq2 flush (run_compress_func X flush) /\ (slow_walk X = true -> ds_match_available (fst (run_compress_func X flush)) = 0).
Proof.
  intros X flush (WS & HS & SH & SR & SFa & SS & LV). unfold strat_forced.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; [intros SF; discriminate SF|].
  destruct (Z.eqb_spec (ds_strategy X) Z_HUFFMAN_ONLY) as [S2|S2].
  { intros SF. rewrite (rcf_huff X flush L0 S2). split; [exact (huff_q2 X flush (SH ltac:(lia) S2) WS HS SF)|].
    intros W. destruct (slow_walk_spec X W) as (_ & C & _). contradiction. }
  destruct (Z.eqb_spec (ds_strategy X) Z_RLE) as [S3|S3].
  { intros SF. rewrite (rcf_rle X flush L0 S3). split; [exact (rle_q2 X flush (SR ltac:(lia) S3) WS HS SF)|].
    intros W. destruct (slow_walk_spec X W) as (_ & _ & C & _). contradiction. }
  destruct (Z.leb_spec (ds_level X) 3) as [L3|L3].
  { intros SF. rewrite (rcf_fast X flush ltac:(lia) S2 S3). split; [exact (fast_q2 X flush (SFa ltac:(lia) S2 S3) WS HS SF)|].
    intros W. destruct (slow_walk_spec X W) as (_ & _ & _ & C). lia. }
  intros SF. rewrite (rcf_slow X flush ltac:(lia) S2 S3). destruct (slow_q2 X flush (SS ltac:(lia) S2 S3) WS HS SF) as [Q M].
  split; [exact Q| intros _; exact M].
Qed.

(** ** deflate_blocks and the finish *)
Lemma deflate_blocks_eq : forall s flush, deflate_blocks s flush =
  if blk_cond s flush then
    let '(s1, bs) := run_compress_func s flush in
    let s2 := if block_state_eqb bs finish_started || block_state_eqb bs finish_done then set_status s1 FINISH_STATE else s1 in
    if block_state_eqb bs need_more || block_state_eqb bs finish_started then
      ((if cs_avail_out (ds_strm s2) =? 0 then set_last_flush s2 (-1) else s2), Some Z_OK)
    else if block_state_eqb bs block_done then
      let s3 := flush_pending (bdone_st s2 flush) in
      if cs_avail_out (ds_strm s3) =? 0 then (set_last_flush s3 (-1), Some Z_OK) else (s3, None)
    else (s2, None)
  else (s, None).
Proof. reflexivity. Qed.

Lemma blocks_q2 : forall X d0 flush, LSF X = LSF d0 -> blk_cond X flush = true -> strat_ok X flush -> strat_forced X flush = 1 ->
  q2 flush d0 (fst (dc_blocks X flush)).
Proof.
  intros X d0 flush LSX HC SOK SF.
  assert (EW : slow_walk X = slow_walk d0) by (unfold LSF in LSX; injection LSX as E1 E2; unfold slow_walk; rewrite E1, E2; reflexivity).
  unfold dc_blocks. rewrite deflate_blocks_eq, HC.
  generalize (strat_q2 X flush SOK SF). destruct (run_compress_func X flush) as [X1 bs].
  intros ((S1 & L1 & A1 & F1 & F2) & M1). cbn [fst snd] in S1, L1, A1, F1, F2, M1.
  assert (SW : slow_walk d0 = true -> ds_match_available X1 = 0) by (rewrite <- EW; exact M1).
  destruct bs; cbn [block_state_eqb orb fst].
  - (* need_more *)
    assert (NF : flush <> Z_FINISH) by (intros E; destruct (F1 E) as [C|C]; discriminate C).
    destruct (cs_avail_out (ds_strm X1) =? 0); cbn [fst];
      (apply (q2_mk flush d0 X1); [reflexivity| exact S1| exact L1| exact A1| exact SW| intros E; contradiction]).
  - (* block_done *)
    assert (NF : flush <> Z_FINISH) by (intros E; destruct (F1 E) as [C|C]; discriminate C).
    assert (EQ : QF (flush_pending (bdone_st X1 flush)) = QF X1) by (rewrite QF_flush_pending; apply QF_bdone).
    destruct (cs_avail_out (ds_strm (flush_pending (bdone_st X1 flush))) =? 0); cbn [fst].
    + apply (q2_mk flush d0 X1); [rewrite QF_set_last_flush; exact EQ| exact S1| exact L1| exact A1| exact SW| intros E; contradiction].
    + unfold dc_fin. replace (negb (flush =? Z_FINISH)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact NF).
      cbn [fst]. apply (q2_mk flush d0 X1); [exact EQ| exact S1| exact L1| exact A1| exact SW| intros E; contradiction].
  - (* finish_started *)
    destruct (cs_avail_out (ds_strm (set_status X1 FINISH_STATE)) =? 0); cbn [fst];
      (apply (q2_mk flush d0 X1); [reflexivity| exact S1| exact L1| exact A1| exact SW| intros _; reflexivity]).
  - (* finish_done: only at Z_FINISH; the trailer keeps everything *)
    assert (HF : flush = Z_FINISH) by (destruct (Z.eq_dec flush Z_FINISH) as [E|E]; [exact E| destruct (F2 E) as [C|C]; discriminate C]).
    unfold dc_fin. rewrite HF. replace (negb (Z_FINISH =? Z_FINISH)) with false by reflexivity.
    destruct (ds_wrap (set_status X1 FINISH_STATE) <=? 0); cbn [fst].
    + apply (q2_mk Z_FINISH d0 X1); [reflexivity| exact S1| exact L1| exact A1| exact SW| intros _; reflexivity].
    + destruct (QF_trailer (set_status X1 FINISH_STATE)) as [EQ ST].
      apply (q2_mk Z_FINISH d0 X1); [rewrite EQ; reflexivity| exact S1| exact L1| exact A1| exact SW| intros _; rewrite ST; reflexivity].
Qed.

Lemma blocks_from_bp : forall inp flush R X d0, blocks_pathgA4 inp flush R (fin_pathA3 flush R) X -> fc_blocks X flush = 1 ->
  LSF X = LSF d0 -> q2 flush d0 (fst (dc_blocks X flush)).
Proof.
  intros inp flush R X d0 BP FC LSX. unfold fc_blocks in FC. destruct (blk_cond X flush) eqn:HC; [| discriminate FC].
  exact (blocks_q2 X d0 flush LSX HC (bp_strat_ok inp flush R _ X BP HC) FC).
Qed.

(** ** deflate_core's text to deflate_blocks (P.Z_defl_path), beside Zg_deflA's forced-flag lemmas *)
Lemma dcb_113 : forall X flush, ds_status X = 113 -> dc_body X flush = dc_blocks X flush.
Proof.
  intros X flush ST.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = false) by (rewrite ST; reflexivity).
  unfold dc_body. rewrite E1, E2. cbn [andb]. unfold dc_hdr. rewrite E2. cbv beta iota. unfold dc_gz. rewrite E3. reflexivity.
Qed.

Lemma dcb_666 : forall X flush, ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> dc_body X flush = dc_blocks X flush.
Proof.
  intros X flush ST A0.
  assert (E1 : (ds_status X =? FINISH_STATE) = true) by (rewrite ST; reflexivity).
  assert (E0 : (cs_avail_in (ds_strm X) =? 0) = true) by (rewrite A0; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = false) by (rewrite ST; reflexivity).
  unfold dc_body. rewrite E1, E0, E2. cbn [andb negb]. unfold dc_hdr. rewrite E2. cbv beta iota. unfold dc_gz. rewrite E3. reflexivity.
Qed.

Lemma dcb_42 : forall X flush, ds_status X = 42 -> ds_wrap X = 1 -> ds_pending (flush_pending (zhdr_st X)) = 0 ->
  ds_status (flush_pending (zhdr_st X)) = 113 -> dc_body X flush = dc_blocks (flush_pending (zhdr_st X)) flush.
Proof.
  intros X flush ST W1 P0 S5.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = true) by (rewrite ST; reflexivity).
  assert (E3 : (ds_wrap X =? 0) = false) by (rewrite W1; reflexivity).
  assert (E4 : (ds_pending (flush_pending (zhdr_st X)) =? 0) = true) by (rewrite P0; reflexivity).
  assert (E5 : (ds_status (flush_pending (zhdr_st X)) =? GZIP_STATE) = false) by (rewrite S5; reflexivity).
  unfold dc_body. rewrite E1, E2, E3. cbn [andb]. unfold dc_hdr. rewrite E2. cbv beta iota.
  rewrite dzh_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. unfold dc_gz. rewrite E5. reflexivity.
Qed.

Lemma dcb_57 : forall X flush, ds_status X = 57 -> ds_pending (flush_pending (gzhdr_st X)) = 0 ->
  dc_body X flush = dc_blocks (flush_pending (gzhdr_st X)) flush.
Proof.
  intros X flush ST P0.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = true) by (rewrite ST; reflexivity).
  assert (E4 : (ds_pending (flush_pending (gzhdr_st X)) =? 0) = true) by (rewrite P0; reflexivity).
  unfold dc_body. rewrite E1, E2. cbn [andb]. unfold dc_hdr. rewrite E2. cbv beta iota.
  unfold dc_gz. rewrite E3. rewrite gzip_header_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

(* the header and error exits have forced flag 0 *)
Lemma fcb_42_pn : forall X flush, ds_status X = 42 -> ds_wrap X = 1 -> ds_pending (flush_pending (zhdr_st X)) <> 0 -> fc_body X flush = 0.
Proof.
  intros X flush ST W1 PN.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = true) by (rewrite ST; reflexivity).
  assert (E3 : (ds_wrap X =? 0) = false) by (rewrite W1; reflexivity).
  assert (E4 : (ds_pending (flush_pending (zhdr_st X)) =? 0) = false) by (apply Z.eqb_neq; exact PN).
  unfold fc_body. rewrite E1, E2, E3. cbn [andb]. unfold fc_hdr. rewrite E2. cbv beta iota.
  rewrite dzh_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

Lemma fcb_57_pn : forall X flush, ds_status X = 57 -> ds_pending (flush_pending (gzhdr_st X)) <> 0 -> fc_body X flush = 0.
Proof.
  intros X flush ST PN.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = true) by (rewrite ST; reflexivity).
  assert (E4 : (ds_pending (flush_pending (gzhdr_st X)) =? 0) = false) by (apply Z.eqb_neq; exact PN).
  unfold fc_body. rewrite E1, E2. cbn [andb]. unfold fc_hdr. rewrite E2. cbv beta iota.
  unfold fc_gz. rewrite E3. rewrite gzip_header_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. reflexivity.
Qed.

Lemma fcb_666_an : forall X flush, ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> fc_body X flush = 0.
Proof.
  intros X flush ST AN.
  assert (E1 : (ds_status X =? FINISH_STATE) = true) by (rewrite ST; reflexivity).
  assert (E0 : (cs_avail_in (ds_strm X) =? 0) = false) by (apply Z.eqb_neq; exact AN).
  unfold fc_body. rewrite E1, E0. reflexivity.
Qed.

Lemma dfc_one : forall d flush, defl_forced_core d flush = 1 ->
  deflateStateCheck d = false /\ 0 <= flush <= 5 /\ ~ (ds_status d = 666 /\ flush <> 4) /\ cs_avail_out (ds_strm d) <> 0.
Proof.
  intros d flush FC. unfold defl_forced_core in FC.
  destruct (deflateStateCheck d) eqn:DS; [discriminate FC|].
  destruct (Z.ltb_spec Z_BLOCK flush) as [B|B]; [discriminate FC|].
  destruct (Z.ltb_spec flush 0) as [N|N]; [discriminate FC|].
  destruct ((ds_status d =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:SF; [discriminate FC|].
  destruct (Z.eqb_spec (cs_avail_out (ds_strm d)) 0) as [A|A]; [discriminate FC|].
  split; [reflexivity|]. split; [unfold Z_BLOCK in B; lia|]. split; [| exact A].
  intros (S & F). rewrite S in SF. unfold FINISH_STATE, Z_FINISH in SF.
  replace (flush =? 4) with false in SF by (symmetry; apply Z.eqb_neq; exact F). discriminate SF.
Qed.

Lemma dcore_entry : forall d flush, deflateStateCheck d = false -> 0 <= flush <= 5 -> ~ (ds_status d = 666 /\ flush <> 4) ->
  cs_avail_out (ds_strm d) <> 0 ->
  deflate_core d flush = (let '(s2, r) := dc_pend d flush in match r with Some rc => (s2, rc) | None => dc_body s2 flush end).
Proof.
  intros d flush DS HF NE AO. rewrite deflate_core_eq. rewrite DS.
  assert (E1 : (Z_BLOCK <? flush) = false) by (apply Z.ltb_ge; unfold Z_BLOCK; lia).
  assert (E2 : (flush <? 0) = false) by (apply Z.ltb_ge; lia).
  assert (E3 : ((ds_status d =? FINISH_STATE) && negb (flush =? Z_FINISH)) = false).
  { unfold FINISH_STATE, Z_FINISH. destruct (Z.eqb_spec (ds_status d) 666); destruct (Z.eqb_spec flush 4); cbn [andb negb]; try reflexivity.
    exfalso. apply NE. split; assumption. }
  assert (E4 : (cs_avail_out (ds_strm d) =? 0) = false) by (apply Z.eqb_neq; exact AO).
  rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma dc_pend_s2z : forall d flush, ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
  snd (dc_pend d flush) = Some Z_OK.
Proof.
  intros d flush P AO. unfold dc_pend. cbv zeta.
  replace (ds_pending (set_last_flush d flush) =? 0) with false by (symmetry; apply Z.eqb_neq; exact P). cbn [negb].
  replace (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) =? 0) with true by (symmetry; apply Z.eqb_eq; exact AO).
  reflexivity.
Qed.

Lemma dc_pend_rk : forall d flush, ds_pending d = 0 -> rank_err d flush -> snd (dc_pend d flush) <> None.
Proof.
  intros d flush P (A & R & F). unfold dc_pend. cbv zeta.
  replace (ds_pending (set_last_flush d flush) =? 0) with true by (symmetry; apply Z.eqb_eq; exact P). cbn [negb].
  replace (cs_avail_in (ds_strm (set_last_flush d flush)) =? 0) with true by (symmetry; apply Z.eqb_eq; exact A).
  replace (RANK flush <=? RANK (ds_last_flush d)) with true by (symmetry; apply Z.leb_le; exact R).
  replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact F). cbn [andb negb].
  destruct (err_return (set_last_flush d flush) Z_BUF_ERROR) as [s rc]. cbn [snd]. discriminate.
Qed.

(** ** deflate()'s body and deflate() *)
Lemma body_q2 : forall inp flush R d X, body_pathgA4 inp flush R X -> fc_body X flush = 1 -> LSF X = LSF d ->
  q2 flush d (fst (dc_body X flush)).
Proof.
  intros inp flush R d X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH) FC LSX.
  destruct HST as [E42|[E57|[E113|E666]]].
  - pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    destruct (Z.eq_dec (ds_pending (flush_pending (zhdr_st X))) 0) as [P0|PN];
      [| rewrite (fcb_42_pn X flush E42 W1 PN) in FC; discriminate FC].
    rewrite (fcb_42 X flush E42 W1 P0 ST5) in FC. rewrite (dcb_42 X flush E42 W1 P0 ST5).
    apply (blocks_from_bp inp flush R _ d (B5 P0) FC).
    rewrite (proj1 (LSF_flush_pending _)), LSF_zhdr. exact LSX.
  - pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    destruct (Z.eq_dec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN];
      [| rewrite (fcb_57_pn X flush E57 PN) in FC; discriminate FC].
    rewrite (fcb_57 X flush E57 P0) in FC. rewrite (dcb_57 X flush E57 P0).
    apply (blocks_from_bp inp flush R _ d (B5 P0) FC).
    rewrite (proj1 (LSF_flush_pending _)), LSF_gzhdr. exact LSX.
  - rewrite (fcb_113 X flush E113) in FC. rewrite (dcb_113 X flush E113).
    exact (blocks_from_bp inp flush R X d (B90 E113) FC LSX).
  - destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN]; [| rewrite (fcb_666_an X flush E666 AN) in FC; discriminate FC].
    rewrite (fcb_666 X flush E666 A0) in FC. rewrite (dcb_666 X flush E666 A0).
    exact (blocks_from_bp inp flush R X d (B98 E666 A0) FC LSX).
Qed.

(** Q2: a forced deflate() call on gzio's path ends with no symbols, no lookahead, no input left, no held literal
    after the slow walk, and FINISH_STATE at Z_FINISH *)
Theorem defl_q2 : forall inp d flush,
  defl_pathgA4 inp flush (deflate_core d flush) d -> defl_forced_core d flush = 1 ->
  q2 flush d (fst (deflate_core d flush)).
Proof.
  intros inp d flush PATH FC.
  destruct (dfc_one d flush FC) as (DS & HF & NE & AN).
  rewrite (dfc_entry d flush DS HF NE AN) in FC. rewrite (dcore_entry d flush DS HF NE AN).
  cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
  destruct (Z.eq_dec (ds_pending d) 0) as [P0|PN].
  - assert (NRK : ~ rank_err d flush).
    { intros RK. pose proof (dc_pend_rk d flush P0 RK) as C. revert FC C.
      destruct (dc_pend d flush) as [s2 [rc|]]; intros FC C; [discriminate FC| apply C; reflexivity]. }
    rewrite (dc_pend_s1 d flush P0 NRK) in FC |- *. cbv beta iota in FC |- *.
    exact (body_q2 inp flush (deflate_core d flush) d _ (proj2 (proj2 (PGO AN) P0) NRK) FC eq_refl).
  - destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
    destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush)))) 0) as [A0|AO2].
    + exfalso. pose proof (dc_pend_s2z d flush PN A0) as C. revert FC C.
      destruct (dc_pend d flush) as [s2 [rc|]]; intros FC C; [discriminate FC| discriminate C].
    + rewrite (dc_pend_s2 d flush PN AO2) in FC |- *. cbv beta iota in FC |- *.
      exact (body_q2 inp flush (deflate_core d flush) d _ (B2 AO2) FC (proj1 (LSF_flush_pending _))).
Qed.
