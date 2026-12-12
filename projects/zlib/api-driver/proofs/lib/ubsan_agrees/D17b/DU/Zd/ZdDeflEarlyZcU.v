(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                     , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the deflate top, the early-return split,           ): ZdLib2DU's DFACTS (at SAFEU) for a call
   that takes one of deflate()'s three early returns (         ;        's DeflEarly6u): flush = Z_TREES, FINISH_STATE
   with flush <> Z_FINISH, or no room for output. The run is        's (SAFEE = DWF /\ dearly at the run state); the
   model returns the state with the call's stream (and the error message unless flush > Z_BLOCK), so every result fact
   is the input's, from srep_def's own facts. No RDI premise, any gzhead; the twin is srep_def's ds' itself. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz DeflateDeq
  RefDeflateRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqCore
  RefDeflateEnd1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLib2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflEarlyZcU () := KReplay.lz_vm "##]'I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@49Datatypes4prod!sF/7Numbers7BinNums1Z00C!u/f4Prog3blk!tY<6option00!vFt5cstrm!u>i:!t#&Deq6dcoreqC!w<77f_equalK!w?A1C!ubs9ds!x}$us!t%tCds_pending_buf_size!t3t>!t3-out!t-t:!t-,!t&t7ds_wrap!xCxgzhead!t%xmetho!t%u=ds_last_flush!u0xw!zCy!t%%bits!t%zmask!|Ixwindo!v4z8ds_ins_!x9u<ds_hash!u-y!t++!x?x!t++!xBx=!v8+hift!yIxblock_star!t-u?ds_match_lengt!yPuB!t/+availabl!yVu;ds_str!v@y<ds_looka!#8+w>ds_prev!wE{C!wE$x_chain!t3{A!t3&lazy!x[%!#51wlevel!yS{ategy!~|xgood!v4z=ds_nice!t,z>ds_lit_buf!#8Fw!wA$ym_nex!#Dvxsym_end!t&xopt_len!xBxstatic!t,x:!#76&e!#Aqxinse!#7+u9ds_bi_buf!zDxbi_vali!#H1xhigh_water!|Pyelf_bl!#@ix!#F,%!t,w;!#;A&!t'{head!t'xB!#Sn1!t2w7!#:5$m".
Local Open Scope Z_scope.

Lemma set_strm_twice : forall s a b, set_strm (set_strm s a) b = set_strm s b.
Proof. intros s a b. destruct s; reflexivity. Qed.

Ltac scbn := cbn [ds_status ds_pending ds_pending_out ds_wrap ds_level ds_bi_valid ds_bi_buf ds_strstart ds_lookahead
  ds_window_size ds_high_water ds_insert ds_pending_buf_size ds_w_bits ds_hash_bits ds_strategy ds_last_flush
  ds_nice_match ds_match_available ds_matches ds_block_start ds_sym_next ds_lit_bufsize ds_gzhead ds_gzindex ds_window
  ds_pending_buf ds_prev ds_head ds_w_size ds_hash_size ds_w_mask ds_hash_mask ds_hash_shift ds_strm set_strm
  set_gzhead].

(** the early model step: the state with the call's stream, and the error's message unless flush > Z_BLOCK *)
Definition erc (st f : Z) : Z :=
  if Z_BLOCK <? f then Z_STREAM_ERROR
  else if (st =? FINISH_STATE) && negb (f =? Z_FINISH) then Z_STREAM_ERROR else Z_BUF_ERROR.
Definition est (c : cstrm) (st f : Z) : cstrm :=
  if Z_BLOCK <? f then c else cset_msg c (MSG_ERR (erc st f)).

Lemma early_step : forall gzh s c f, DeflEarly6u.dearly (set_strm s c) f ->
  deflate_core_g gzh (set_strm s c) f = (set_strm s (est c (ds_status s) f), erc (ds_status s) f).
Proof.
  intros gzh s c f E. rewrite (DeflEarly6u.early_core_g gzh _ f E).
  unfold est, erc.
  replace (ds_status (set_strm s c)) with (ds_status s) by (destruct s; reflexivity).
  destruct (Z_BLOCK <? f); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)); unfold Deflate.err_return;
    rewrite set_strm_twice; replace (ds_strm (set_strm s c)) with c by (destruct s; reflexivity); reflexivity.
Qed.

Lemma DEQs_set_strm : forall s1 s2 c, ZdDeqU.DEQs s1 s2 -> ZdDeqU.DEQs (set_strm s1 c) (set_strm s2 c).
Proof.
  intros s1 s2 c (DR & HZ & R).
  split; [exact (DeflateDeqCore.set_strm_relh 0 s1 s2 c DR)|].
  (* s2b            (the flip): DEQs' second conjunct is ZdHzNewU.HZ14; set_strm writes none of its fields *)
  split; [exact (ZdHzNewU.HZ14_by s1 s2 _ _ HZ eq_refl eq_refl)|].
  unfold ZdDeqU.dcells in *. scbn. exact R.
Qed.

(** DWF from the sizes deflateInit2_ sets *)
Lemma DWF_of_sizes : forall s, ZdRepU.dsizesU s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1_free.DWF s.
Proof.
  intros s (Wb & Hb & Ws & _ & Hs & _ & _ & Lb & _ & LW & LP & LH & LB & _) AO.
  assert (A : 2 ^ 9 <= 2 ^ ds_w_bits s <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ 8 <= 2 ^ ds_hash_bits s <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (C : 2 ^ 7 <= 2 ^ (ds_hash_bits s - 1) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  cbn in A, B, C.
  constructor; [exact LW | exact LP | exact LH | lia | lia | lia | lia | exact AO].
Qed.

Lemma core_status : forall s1 s2, dcoreq s2 = dcoreq s1 -> ds_status s2 = ds_status s1.
Proof. ltac2:(KReplay.run1z (kr_t_ZdDeflEarlyZcU ()) [] "#16ap%1p%2p'2g0000S10Q10g001QS11g001kS12Q!s%~!s%Hg002KS13Q13O2S14!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Yg002iS1ZO2S1[g0046S1\Q1ZO1O2S1]Q!s3-^!s3/_!s3/`g004XS1aO2S1bg0061S1cf0O1Q1cf1O1O3g007GS1dQ1bQ13!s+$2Q1`Q1aQ13f0!s4$!sz+Q13f1!s9$^!s95]!s95[!s95YQ1Z!s4,X!tB$!s4'W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s404!s403!s4'f1i201pi211zn2001120000120121121!s:30!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci221b!s?62i231o!s?63!s:_i241c!s?64i251epB0125g007dS1e!#8e&e!#8`/e!#8[/e!#8V/e!#8Q/e!#8L&e!#8G&e!#8B&e!#8=&e!#88&e!#83&e!#8-&e!#8%&e!#7|&e!#7w&e!#7r&e!#7m&e!#7h&e!#7c&e!#7^&e!#7Y&e!#7T&e!#7O&e!#7J&e!#7E&e!#7@&e!#7;&e!#76&e!#71&e!#7+&e!#7#&e!#6z&e!#6u&e!#6p&e!#6k&e!#6f&e!#6a&e!#6\&e!#6W&e!#6R&e!#6M&e!#6H&e!#6C&e!s+$3g008DS1ff1O1g009_S1gf1O1O4g00;DS1h!s4+<dS1i!s4+>@S1j!s4+?YS1k!s4+A4S1l!s4+BOS1m!s4+CnS1n!s4+EIS1o!s4+FdS1p!s4+H?S1q!s4+I_S1r!s4+K9S1s!s4+LWS1t!s4+N5S1u!s4+OSS1v!s4+Q2S1w!s4+RRS1x!s4+T3S1y!s4+UWS1z!s4+W4S1{!s4+XRS1|!s4+Z2S1}!s4+[WS1~!s4+]:S20!s4+^TS21!s4+`1S22!s4+aPS23!s4+boS24!s4+dOS25!s4+elS26!s4+gHS27!s4+hdS28!s4+jCS29!s4+k_S2:!s4+m:S2;!s4+nUS2<!s4'102S2=!s4+1QS2>!s4+2nS2?!s4+4MS2@!s4+5jS2A!s4+7GS2B!s4+8kS2C!s4%!z;$!~r~!~r~!~r~!~r~!~rRQ1ff2O1Q1gf2!wv%h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Df0O6Q11!wf&1O1!wm&O3Q!#NE~!#NE~!#NE~!#NE~!#NE~!#NE~!#NE~3f1f0!#M/2!#N;~!#N;~!#N;~!#N;~!#N;~!#N;~!#N;~!#N;~!#N;&!s:62!s:63!s:r4!#N#$Q2DQ1!#B1~!#B1~!#B1~!#B1~!#B1T3!#B1$3O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Ef1!#B1+gf2!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3EQ1!#Ag~!#Ag~!#Ag~!#Ag~!#AgT4!#=#$4O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Ff2!#Ag+hf3O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3FQ1!#AE~!#AE~!#AE~!#AE~!#AET5!#AE$5O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Gf3!#AE+if4O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3GQ1!#@{~!#@{~!#@{~!#@{~!#@{T6!#@{$6O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Hf4!#@{+jf5O1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3HQ1!#@Y~!#@Y~!#@Y~!#@Y~!#@YT7!#@Y$7O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2If5!#@Y+kf6O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73IQ1!#@7~!#@7~!#@7~!#@7~!#@7T8!#@7$8O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Jf6!#@7+lf7O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3JQ1!#?m~!#?m~!#?m~!#?m~!#?mT9!#?m$9O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Kf7!#?m+mf8O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3KQ1!#?K~!#?K~!#?K~!#?K~!#?KT:!#?K$:O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Lf8!#?K+nf9O1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3LQ1!#?%~!#?%~!#?%~!#?%~!#?%T;!#?%$;O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Mf9!#?%+of:O1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3MQ1!#>_~!#>_~!#>_~!#>_~!#>_T<!#>_$<O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Nf:!#>_+pf;O1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3NQ1!#>=~!#>=~!#>=~!#>=~!#>=T=!#>=$=O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Of;!#>=+qf<O1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3OQ1!#=s~!#=s~!#=s~!#=s~!#=sT>!#=s$>O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Pf<!#=s+rf=O1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3PQ1!#=Q~!#=Q~!#=Q~!#=Q~!#=QT?!#=Q$?O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Qf=!#=Q+sf>O1!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3QQ1!#=/~!#=/~!#=/~!#=/~!#=/T@!#=/$@O1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Rf>!#=/+tf?O1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3RQ1!#<e~!#<e~!#<e~!#<e~!#<eTA!#<e$AO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Sf?!#<e+uf@O1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3SQ1!#<C~!#<C~!#<C~!#<C~!#<CTB!#<C$BO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2Tf@!#<C+vfAO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3TQ1!#;y~!#;y~!#;y~!#;y~!#;yTC!#;y$CO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2UfA!#;y+wfBO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3UQ1!#;W~!#;W~!#;W~!#;W~!#;WTD!#;W$DO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2VfB!#;W+xfCO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53VQ1!#;5~!#;5~!#;5~!#;5~!#;5TE!#;5$EO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2WfC!#;5+yfDO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E1!#8S~!#8Sk!s:~!s:~!s:5!#:k~!#:k3WQ1!#:k~!#:k~!#:k~!#:k~!#:kTF!#:k$FO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2XfD!#:k+zfEO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3XQ1!#:I~!#:I~!#:I~!#:I~!#:ITG!#:I$GO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2YfE!#:I+{fFO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/!#:;~!#:;~!#:;~!#:;h!#:#~!#:#3YQ1!#:#~!#:#~!#:#~!#:#~!#:#TH!#:#$HO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2ZfF!#:#+|fGO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]3!#8k$!#9]~!#9]~!#9]~!#9]~!#9]QI!#9]$IO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2[fG!#9]+}fHO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3[Q1!#9;~!#9;~!#9;~!#9;~!#9;TJ!#9;$JO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2\fH!#9;+~fIO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q3\Q1!#8q~!#8q~!#8q~!#8q~!#8qTK!#8q$KO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2]fI!#8q'!#;&$!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s:$!#8O~!#8O3]Q1!#8O~!#8O~!#8O~!#8O~!#8OTL!#8O$LO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2^fJ!#8O+1fKO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3^Q1!#8,~!#8,~!#8,~!#8,~!#8,TM!#8,$MO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2_fK!#8,+2fLO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c3_Q1!#7c~!#7c~!#7c~!#7c~!#7cTN!#7c$NO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2`fL!#7c+3fMO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A3`!~b$!#7A~!#7A~!#7A~!#7A~!#7AQO!#7A$OO1O4Q1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2afM!#7A+4fNO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w3!#6n$!#6w~!#6w~!#6w~!#6w~!#6wQP!#6w$P!~]$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2bfN!#6w+5fOO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U3b!}v$!#6U~!#6U~!#6U~!#6U~!#6UQQ!#6U$Q!~;$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2cfO!#6U+6fPO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#633c!}T$!#63~!#63~!#63~!#63~!#63QR!#63$R!}q$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2dfP!#63+7fQO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i3d!}2$!#5i~!#5i~!#5i~!#5i~!#5iQS!#5i$S!}O$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2efQ!#5i+8fRO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G3e!|h$!#5G~!#5G~!#5G~!#5G~!#5GQT!#5G$T!},$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2ffR!#5G+9fSO1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}3f!|F$!#4}~!#4}~!#4}~!#4}~!#4}QU!#4}$U!|c$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2gfS!#4}+:fTO1!t<'!#4}~!#4}e!#4os!#4[~!#4[3g!{|$!#4[~!#4[~!#4[~!#4[~!#4[QV!#4[$V!|A$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2hfT!#4[+;fUO1!t3'!#4[~!#4[W!#4M_!#49~!#493h!{Z$!#49~!#49~!#49~!#49~!#49QW!#49$W!{w$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2ifU!#49+<fVO1!t&'!#49~!#49I!#4'K!#3o~!#3o3i!{8$!#3o~!#3o~!#3o~!#3o~!#3oQX!#3o$X!{U$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2jfV!#3o+=fWO1!sy'!#3o'Z!#3o0Z!#3o4Z!#3o4Z!#3o4Z!#3o4Z!#3o/Z!#3a9!#3M~!#3M3j!zn$!#3M~!#3M~!#3M~!#3M~!#3MQY!#3M$Y!{3$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2kfW!#3M%Z!#48%!sp'!#3M'!|''!#3R-!s:%!#3W4!s>&!#3\3!s>0]!s>:[!s>5!#3]7!#3I{k!zj$!#3I~!#3I~!#3I~!#3I~!#3IQ!w+$gfZ!{/$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2lfX!#3I%!{j&!#40$!sl'!#3N~!#3N3!#36s!~z+l!zC$!~z~!~z~!~z~!~z~!~zV[!~z%[!z`$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2mfY!~z2@f!s,&[!~z{!~b`!~N+m!yo$!~N~!~N~!~N~!~N~!~NV\!~N%\!z4$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2nfZ!~N2!~{$!sZ'!~N`!~6L!}z+n!yC$!}z~!}z~!}z~!}z~!}zV]!}z%]!y`$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%S2of[!}z2!~F$!sQ'!}z+a!}u1af0!}X8!}D+o!xe$!}D~!}D~!}D~!}D~!}DV^!}D%^!y&$1h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'p!s/'q!s/'r!s/'s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s/'{!s/'|!s/'}!s/'~!s/&20!s/'1!s/'2!s/'3!s/'4!s/'5!s/'6!s/'7!s/'8!s/'9!s/':!s/';!s/'<!s/'=!s/'>!s/'?!s/'@!s/'A!s/'B!s/'C!s/%f\!}A&a!}W&!s@'3!s<,^!s<%_!s<+!}m,_!s,%`!sA4Af`!s,%a!sA4@fa!s,%b!sA4?fb!s,%c!sA+ZQ2>fcO1Q2>fd!s<+3Q2=fdO1Q2=fe!s</<feO1Q2<ff!s</;ffO1Q2;fg!s</:fgO1Q2:fh!s</9fhO1Q29fi!s</8fiO1Q28fj!s</7fjO1Q27fk!s</6fkO1Q26fl!s</5flO1Q25fm!s</4fmO1Q24fn!s</3fnO1Q23fo!s</2foO1Q22fp!s</1fpO1Q21fq!s</0fqO1Q20fr!s<-1~frO1Q1~fs!s</}fsO1Q1}ft!s</|ftO1Q1|fu!s</{fuO1Q1{fv!s</zfvO1Q1zfw!s</yfwO1Q1yfx!s</xfxO1Q1xfy!s</wfyO1Q1wfz!s</vfzO1Q1vf{!s</uf{O1Q1uf|!s</tf|O1Q1tf}!s</sf}O1Q1sf~!s</rf~O1Q1rp+01@!s?/q!s8&!s0&A!sB/p!s8&!s0&B!sB/o!s8&!s0&C!sB/n!s8&!s0&D!sB/m!s8&!s0&E!sB/l!s8&!s0&F!sB/k!s8&!s0&G!sB/j!s8&!s0&H!sB/i!s8&!s0&I!sB/h!s8&!s0&J!sB/g!s8&!s0&K!sB/f!s8&!s0&LO1O3f0pB000!s+~!s+~!s+vf0O1i261HpB2126f0O1!s0~!s0~!s0~!s0~!s0ki271EpB0127i282s2!s2$8i292s1!s2$9o").
Qed.

Theorem dfacts_early : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  (ZdRepU.srep_def_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds ->
  (Z_BLOCK < flush \/ (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ out_cap = 0) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib2DU.SAFEU gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD EC.
  exists ds'. split; [exact DQ|]. split; [exact SA|].
  destruct SR as (ds0 & _ & _ & R4 & LG & SY & _).   (* r17: srep_def's dsk_rdi, LAST *)
  pose proof SA as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & RG & SZ & BY & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  pose proof (core_status ds ds' (ZdTwinU.DEQs_core ds ds' DQ)) as Est.
  pose proof DQ as (DR & _ & _).
  pose proof DR as (_ & _ & _ & _ & _ & WIN & PB & SB & _).
  set (c := cstrm_of_call (mkZCall inb out_cap z)).
  assert (Ec : cs_next_in c = 0 /\ cs_avail_in c = zlength inb /\ arr_len (cs_input c) = zlength inb
               /\ cs_avail_out c = out_cap /\ cs_out_rev c = []).
  { unfold c, cstrm_of_call. cbn. rewrite arr_len_of_list. repeat split; reflexivity. }
  destruct Ec as (Eni & Eai & Eil & Eao & Eor).
  assert (DE : forall s, ds_status s = ds_status ds -> DeflEarly6u.dearly (set_strm s c) flush).
  { intros s Es. unfold DeflEarly6u.dearly. scbn. rewrite Es, Eni, Eai, Eil, Eao.
    pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) (proj1 LG)) as SO.
    unfold RefDeflateEnd1.dstatus_ok in SO. unfold DeflEarly6u.dstat_any.
    pose proof (Zle_0_nat (length inb)) as L0. unfold zlength in *.
    split; [exact SO|]. split; [lia|]. split; [reflexivity|]. split; [lia|].
    unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK, Z_FINISH in *.
    destruct (Z_lt_le_dec 5 flush) as [L5|L5]; [left; lia|right].
    destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
    - destruct (Z.eq_dec flush 4) as [F4|F4].
      + right. split; [lia|]. split; [right; exact F4|].
        destruct EC as [X|[(_ & X)|O0]]; [lia | exfalso; exact (X F4) | exact O0].
      + left. split; [lia|]. split; [exact EF | exact F4].
    - right. split; [lia|]. split; [left; exact NF|].
      destruct EC as [X|[(X & _)|O0]]; [lia | exfalso; exact (NF X) | exact O0]. }
  unfold ZdDeflTopU.dfacts, deflate_gm. cbv zeta. fold c.
  rewrite (early_step gzh ds c flush (DE ds eq_refl)), (early_step gzh ds' c flush (DE ds' Est)), Est.
  cbv beta iota. cbn [fst snd].
  set (E := est c (ds_status ds) flush). set (rc := erc (ds_status ds) flush).
  split.
  { (* SAFEU at the twin's run state: an early return *)
    unfold ZdLib2DU.SAFEU. right. unfold DeflEarly6u.SAFEE. split.
    - apply DWF_of_sizes; [unfold ZdRepU.dsizesU in *; scbn; exact SZ | scbn; rewrite Eao; lia].
    - apply DE. scbn. exact Est. }
  split; [scbn; reflexivity|].
  split; [exact (DEQs_set_strm ds ds' E DQ)|].
  split.
  { (* zpost_ok of the twin's result *)
    scbn. unfold RefDeflatePost.zpost_ok.
    assert (EE : cs_next_in E = cs_next_in c /\ cs_avail_in E = cs_avail_in c /\ cs_avail_out E = cs_avail_out c
                 /\ cs_out_rev E = cs_out_rev c /\ cs_total_in E = cs_total_in c /\ cs_total_out E = cs_total_out c
                 /\ cs_adler E = cs_adler c /\ cs_data_type E = cs_data_type c).
    { unfold E, est. destruct (Z_BLOCK <? flush); [repeat split; reflexivity|]. unfold cset_msg.
      repeat split; reflexivity. }
    destruct EE as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8). rewrite E1, E2, E3, E4, E5, E6, E7, E8, Eni, Eai, Eao, Eor.
    assert (Ct : cs_total_in c = zs_total_in z /\ cs_total_out c = zs_total_out z /\ cs_adler c = zs_adler z
                 /\ cs_data_type c = zs_data_type z) by (unfold c, cstrm_of_call; cbn; repeat split; reflexivity).
    destruct Ct as (Ct1 & Ct2 & Ct3 & Ct4). rewrite Ct1, Ct2, Ct3, Ct4.
    cbn [zc_strm zc_input zc_avail_out].
    assert (L0 : 0 <= zlength inb) by (unfold zlength; lia).
    assert (Z0 : zlength (@nil Z) = 0) by reflexivity. rewrite Z0.
    assert (W : wrap64 (zs_total_out z + 0) = zs_total_out z) by (rewrite Z.add_0_r; apply wrap64_id; lia).
    assert (RC : - 2 ^ 31 <= rc < 2 ^ 31)
      by (unfold rc, erc; destruct (Z_BLOCK <? flush); [| destruct (_ && _)]; unfold Z_STREAM_ERROR, Z_BUF_ERROR; lia).
    split; [lia|]. split; [lia|]. split; [exact (eq_sym W)|]. split; [lia|]. split; [constructor | exact RC]. }
  split; [unfold ZdRepU.dsk_ranges in *; scbn; exact RG|].
  split.
  { scbn. intros i Hi. rewrite <- (WIN i Hi). apply (proj1 BY).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ)))))))))) as LW.
    unfold ZdRepU.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & HW & _).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ))))))))) as WSZ.
    assert (Eh : ds_high_water ds' = ds_high_water ds)
      by (pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K; unfold dcoreq in K; injection K; intros; assumption).
    lia. }
  pose proof SZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LBl & PBS).
  split.
  { scbn. intros i Hi. rewrite <- (PB i Hi). apply (proj2 BY).
    unfold ZdRepU.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & PO & POP & _).
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K. unfold dcoreq in K. injection K. intros. lia. }
  split.
  { scbn. intros i Hi. rewrite <- (SB i Hi). apply (proj2 BY).
    unfold ZdRepU.dsk_sym in SY.
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K. unfold dcoreq in K. injection K. intros. lia. }
  split.
  { unfold ZdDeflPostU.dinv_m. scbn. unfold ZdRepU.dsk_inv in IV.
    destruct IV as (W1 & L1 & B1 & B2 & P1 & P2 & S1 & S2 & S3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & I1).
    repeat split; lia. }
  split; [unfold ZdRepU.dsk_ranges4 in *; scbn; exact R4|].
  split; [unfold ZdRepU.dsk_legal, Deflate.deflateStateCheck in *; scbn; exact LG|].
  split; [unfold ZdRepU.dsk_sym in *; scbn; exact SY|].
  unfold DeflateHdrpDef.HDRP in *. scbn. exact HD.
Qed.
