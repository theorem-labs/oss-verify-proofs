(*         (C, the arm budget;                    ): what each deflate API model call does to the budget's measure
   [sp3 s] = strstart - block_start + lookahead, read off the model functions (projections only; no record is compared).
   Tune, Prime, SetHeader, ResetKeep and Copy keep it; Reset, SetDictionary and deflateInit2_ leave it 0 (or keep it
   when the call refuses). deflate() and deflateParams (C', ZdCpTopU) are not here: they need the stream's facts. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateApi2
  DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDictU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BudApi () := KReplay.lz_vm "#$RaI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface5ZCall!tA?prod!sF>6option!tci<DeflateState=d!s3%_state!ulp4ZRet00I9!sxU7DslSpec7ZHooksD6zgho!w[$!v@15Logic2eq!u/i4Prog1M00C!ssf7!w,&>!w$&Init2_mC!v,gh!s,$!sqhreq_fa!sqg2G0K!xZn1K!}WA1!yog3zev00K!yRn!u,>!~C$1C!sF;3fstK!~`C1!zYW4D17b!uq';ZLogDefInit@!zZ0run!t+p9!yr%_ok!}m:x!~/:3and!};Y!tZ<3ggh!v{<3nat01!{jg:zg_sched32!}Thzg_cfg!v]9or00!yFD2!|4_:ZLiftFacts4logT!t>/!#<A52!sD=8positive!|-/!sK=!spH3!#<=<bool!#7lp6di_badK!tAA2!zrp4gden!zsA!t?ssOK!#4N<sndC!#?fr:zret_of_cs!t&t7ds_strmC!#@bn_OK!#5{pginit_evs!s}d6BudApi3sp3!}^@!#9y2!#3V$6eq_ind!sB87f_equal!#4775False!#7q94True!#4V3!sB/!t\99!s{$_indK!#Fq~te!#<@X!t/@9!z6$atu!{9uCset_match_available!t3t@!t3,length!t0t?set_prev!t/{:set_insert!t&t=set_lookahead!v:yblock_sta!u6v<set_str!t+yD!yS%x_chain!xN{>set_nice!zf%!t-ygood!t-zB!vD'lazy!t2m9!t2&Lz:clear_has!}tzwindow_siz!#4/g;DeflInitLib3sTI!#;Sc!#Is0tkC56Stdlib6ZArith6BinInt1Z4to_N!u9g!#DY&7cs_init!szpdi_wrap!szo6di_wb9!syo8di_level!w4<3mul!zOt9ds_!zIy8cfg!}Z$!u&t8ds!vI&!u%wgood!t#xnic!w't9cfg!#8}$!yM=sub!yMuMIN_MATCH!t%t>ds_pending_buf!t-tC!t-1!{bl!u;<ou!#>it:!t-,!t&t7ds!#6/k!#3r3gz!#D$w:!t%$index!u,xmetho!u,u=ds_last_flu!#?Tu!#8'$bits!t%zmask!t%yindow!}Mx!#B\q!|I4prev!t#x!|Gx<ds_hash!v-y!t++!zBx!t++!zEx=!v8+hift!zIx!#Qa~?ds!#W/~!v>%prev!#OMz!u6+!#ZL|;!#cl$!wGy>!u7+!#W2yds!#YA}>!xL'!yTzC!v<$!#X9~ateA!t3&!#V$p!yY7ategy!|qx!#Y@}=ds!#[O~?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4zl!#3,$ode!t,xd!t,}!#=x$!t-};!t-%coun!#9Tt!#EG%p!u+xheap_len!t'}ma!#Ont8ds_dep!#kYvds_lit_buf!#HUw;ds_sym_nex!#W1xsym_en!#U,xopt!yBx=!#ya%ic!t,x:!#D,&e!#T'x!#wHy9ds_bi!#__w;!t%%vali!#Y@xhigh_water!|Pyelf_bl!#Pxx!#W<%!t,w;!#IA&!t'{head!t'xB!#f%1!t2w7ds_s!zPZ!$2a67sLM_sp3".
Local Open Scope Z_scope.

Definition sp3 (s : deflate_state) : Z := ds_strstart s - ds_block_start s + ds_lookahead s.

Lemma tune_sp3 : forall s g l n c, sp3 (fst (deflateTune_m s g l n c)) = sp3 s.
Proof. intros s g l n c. unfold deflateTune_m. destruct (deflateStateCheck s); reflexivity. Qed.

Lemma sethdr_sp3 : forall s hid, sp3 (fst (deflateSetHeader_m s hid)) = sp3 s.
Proof. intros s hid. unfold deflateSetHeader_m. destruct (deflateStateCheck s || negb (ds_wrap s =? 2)); reflexivity. Qed.

Lemma flush_sp3 : forall s, sp3 (tr_flush_bits s) = sp3 s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity|].
  destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.
Lemma prime_loop_sp3 : forall f s bits value, sp3 (deflatePrime_loop f s bits value) = sp3 s.
Proof.
  induction f as [|f IH]; intros s bits value; [reflexivity|]. cbn [deflatePrime_loop]. cbv zeta.
  destruct (_ =? 0); [| rewrite IH]; rewrite flush_sp3; reflexivity.
Qed.
Lemma prime_sp3 : forall s bits value, sp3 (fst (deflatePrime_m s bits value)) = sp3 s.
Proof.
  intros s bits value. unfold deflatePrime_m. destruct (deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity| apply prime_loop_sp3].
Qed.

Lemma resetkeep0_sp3 : forall s, sp3 (fst (deflateResetKeep s)) = sp3 s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|]. cbv zeta.
  destruct (ds_wrap _ <? 0); reflexivity.
Qed.
Lemma resetkeep_sp3 : forall s zc, sp3 (fst (deflateResetKeep_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold deflateResetKeep_m. pose proof (resetkeep0_sp3 (set_strm s (cstrm_of_call zc))) as E.
  destruct (deflateResetKeep _) as [s1 rc]. exact E.
Qed.
Lemma lm_init_sp3 : forall s, sp3 (lm_init s) = 0.
Proof. intros s. rewrite lm_init_LM. reflexivity. Qed.
Lemma reset_sp3 : forall s zc, sp3 (fst (deflateReset_m s zc)) = 0 \/ sp3 (fst (deflateReset_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold deflateReset_m, deflateReset. pose proof (resetkeep0_sp3 (set_strm s (cstrm_of_call zc))) as E.
  destruct (deflateResetKeep _) as [s1 rc]. cbv beta iota. destruct (rc =? Z_OK); cbn [fst].
  - left. apply lm_init_sp3.
  - right. exact E.
Qed.

Lemma setdict_sp3 : forall s zc d, sp3 (fst (deflateSetDictionary_m s zc d)) = 0
                                \/ sp3 (fst (deflateSetDictionary_m s zc d)) = sp3 s.
Proof.
  intros s zc d. destruct (deflateSetDictionary_m s zc d) as [s' zr] eqn:E. cbn [fst].
  destruct (ZdRdiDictU.dict_cases s zc d s' zr E) as [(-> & _)|(_ & _ & _ & _ & -> & _)]; [right; reflexivity| left].
  pose proof (ZdRdiDictU.dict_written (set_strm s (cstrm_of_call zc)) d) as (_ & L & _ & _ & _ & B).
  unfold sp3. rewrite L, B. lia.
Qed.

(** deflateInit2_ under the DSL's hooks, from any tick: a stream it returns has the measure 0 *)
Lemma sLM_sp3 : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  sp3 (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) = 0.
Proof.
  intros. destruct (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as (S1 & S2 & _ & S4 & _).
  unfold sp3. rewrite S1, S2, S4. reflexivity.
Qed.
Lemma init2_sp3 : forall t sc cf zc lvl method wb ml st a g' ds,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> sp3 ds = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_BudApi ()) [] "#$nJp%1p%2p'2g0000S10Q10g000NS11Q10O1g000nQ!s>$!s%+g002AS12g002aS13g003CS14!sT$4dS15O2S16g0066S17Q14g007CS18g007]S19Q12Q16Q17O2S1:O1S1;g008jS1<Q17g00:Eg00;PS1=g00<[S1>O2S1?f8f7f6f5f4f3g00=bS1@f;f:f9g00>oS1Ag00?OS1BO1O4O9g00@YS1CQ1:g00AfS1D!tF%f2f1O4O2O3Q18Q13Q!u4&BFS1E!s6'Q15f3O3g00BcS1FQ14f1O2!s7$CEQ1=f=f<!tL%!tf'g00DcO;g00F:S1G!t:$6Q1GQ17!uN%FTS1H!tA$;Q!ub$Q1?!sk/g00FoS1If?f>f=g00H@S1JQ1AQ!uI$5S1KO9Q!uG$Q!uB+1f0O4O2S1LO3Q!t,&0g00H_S1Mf0O1f>!s?,!xE+InS1N!sD$=!uI$K9S1O!sL'!uw'!v&01O3S1Pg00KSS1Q!s=$O3S1Rg00L5S1Sg00MCS1Tg00Mag00NFS1Ug00NkS1VO1O1O1S1WQ1Kf0O3O2!t:%g00OPS1Xg00P0S1Y!v&,O5g00QCS1Z!u4,Xg00QcS1[!v?%Q1JO4Q!sG0Q!sB'g00S5S1\Q1JO1!sL<Q1\Q!sJ'1S1]!sOA]O1S1^!sJA^O1S1_!sJ2!vc'PQ!y^$g00STS1`f!xk0O7S1a!zR%!s\%5g00TfS1b!wL4cg00UCS1dg00V_S1eQ1a!xD$X8S1f!{>+7f0Q!yc'!tk$_O1S1gg00YHS1hQ1=!sB%f9f8O6O5O3O2!s$9i202g'pB0120O2i211r!s3$1O2Q!{O4Q!{J5!|9-Q1If@f?f>Q!{@1iO9Q!{%0Q!z|&?!z|3Q!zw&!{=$!zr%RQ1SQ1WQ1i!ys/!wc$Y!tI,O5!x$5!tY'!xD7!sB&!yZ=!sG&]!sB>^!sB>!y=BQ1`f@!vY/O7S1j!y80Q1cQ1dQ1eQ1jO1Q!xj5!t8&gQ!x]%!s5$f:f9!x]A!xW'!xR%!wU%g00Z_S1kf!#6%$[kS1lO3f0!xhB!yw%!u9$Q1IfBfAf@!xh2m!xh;A!xh;@!xh6m!xh6!tI+!xh7!tY'!wg7!sB&!xh=!sG&]!sB>^!sB>!xhFB!vY/O7S1n!xh;n!xh8!t8&!xh'!s5$f<f;!xhI!xA?@!th,Q1IfCfBfA!xA2o!#:E42!#:E$!xU6B!xU;A!xU,!#:3:2O3S1pQ!#:-'!x|'o!x|6!u++!x|7!u<'!w{7!sB&!x|=!sG&]!sB>^!sB>!x|;p!x|,C!w</O7S1q!x|2b!v42!y3'q!y38!tG&!y3'!s5$f=f<!y3G!x''kf8O1Q!~c'!y?7!z2%!#9u%IfEfDfC!y?2r!y?54!y?<D!y?;C!y?E4O3S1s!y?5r!y?6!u++!y?7!u<'!x>7!sB&!y?=!sG&]!sB>^!sB>!y?;s!y?,E!w</O7S1t!y??4!y?,t!y?8!tG&!y?'!s5$f?f>!y?A!xz6C!tf,Q1IfFfEfD!xz2u!xz55!#Hv+!xz-1O1fE!xz71!y;'!xzA5O3S1v!xz5uf1!xz4!u++!xz7!u<'!wy7!sB&!xz=!sG&]!sB>^!sB>!xz;v!xz,F!w</O7S1w!xz?5!xz,w!xz31!wz-!xz'!s5$f@f?!xz?!w{'kf<!#33,!y11!yk%!#:N%IfHfGfF!y10!y-57f3!y-64O1fH!y-74O1fG!y-E8O3S1x!y-5If!td$!tb0f4!yA4!u>+!yA7!sh'!x@7!sB&!yA=!sG&]!sB>^!sB>!yA;x!yA,!xL&!u6&7S1y!yA?8!yA,y!yA34!vN-!yA'!xC%CfB!yAA!x9-5O1fI!x975!xR'!x9A9O3S1z!x97JfIfH!x915!x94!v'+!x97!sh'!w87!sB&!x9=!sG&]!sB>^!sB>!x9;z!x9,JfG!u6-7S1{!x9?9!x9,{!x935!vN-!x9'!s5$fDfC!x9=!x4'kf@!~R1!xH$7O1fK!xH78!s?'!xHA<O3S1|!xH7MfLfK!xH18!xH4!#3f%fE!xH7!sh'!wG7!sB&!xH=!sG&]!sB>^!sB>!xH;|!xH,M!wD&!u6%7S1}!xH?<!xH,}!xH38!vN-!xH'!s5$fGfF!xH?!w{39O1fL!w{E=O3S1~!w{7NfMfL!w{19!w{4!um+!w{7!sh'!vz7!sB&!w{=!sG&]!sB>^!sB>!w{;~!w{,NfK!u6-7S20!w{?=!w{+20!w{39!vN-!w{'!s5$fHfG!w{;!sb$!}C$D!}C1!x2,;O1fN!x2E@O3S21!x27QfPfO!x21<!x24!yu%JfI!x27!sh'!w17!sB&!x2=!sG&]!sB>^!sB>!x2:21!x2,Q!w-&!u6%7S22!x2?@!x2,2!x23<!vN-!x2'!s5$fKfJ!x2;g00\IS23!#Al/O!tb,Q1@fRfQfP!wG+4O9!sS$8Q1;f0!#At2JfIO4O2S24O3i221mpB0122fF!sO3Af=!sO%5f9O6!su%Q25!sM3IfH!#Bl$g00\eS26!tJ$7!s+$9!sP$7f0!#lc'!s4$f0i231pi241zn2001123000120123124fAf@f@i251ai262bsi271ki284coden101122000410125201261271012810127i291e!uM$!#Dj3Bf>O4O2Q24f0!uK&7f>fIO3Q!u0&6!u0-6!u006f0f1!t~8FfEfE!tfE!ta9Cf?!ta$!s=2KfJO4O2f1!tu&6fC!#;h$!s2$DfLO3Q23Q16fE!sX$!}p;0O3!{2%fL!zI-C!~S%!~}'N!~}&S27pB1000i2:2HspB112:!u,$5!t0=E!t0+K!t0-BfMO!#3]CGO3S28!#3]6XfWfV!#3]0C!#3]3TfS!{b%!#3]6!sh'!~\7!sB&!#3]<!sG&]!sB>^!sB>!#3]:8!#3]+XfU!u6-7S29!#3]>GO!#3]'9!#3]2C!vN-!#3]&!s5$fRfQ!#3]8Q27f6!w`@HO3S2:!w`7YfXfW!w`1D!w`/!su8IO3S2;!su7ZfYfX!su1E!zY/P!zY+<!#:[%!t/8!|%$!t+5]f\f[!t+1H!|G&!sm8MO3S2=!s8,!t=+f0!{J&TO2S2>O3i2;1o!|%$;f7!tI'!}d+!sf'!s=%!sa&S!w{$!tJ/!sE'3!s--p-0f0g00]BS2?g00]_!#3`$;000210!s#$!#3P$g00^;Q2>f0O6Q!sR$^W!vW,U!vW&f0O2i2<1HpB212<!s+$:i2=2_H!sm$=i2>1N!s1$>f1f0O2n200!t7&1!t@0<f0O1!}80!{&+!}87!y@'!|77!sB&!}8=!sG&]!sB>^!sB>!}8;:!}8,YfV!u6-7S2@!}8?H!}8,@O!}82D!{~-!}8'!s5$fSfR!}8:!vd/!tV+!vd7!|/'!uc7!sB&!vd=!sG&]!sB>^!sB>!vd;;!vd,ZfW!u6-7S2A!vd?I!vd,A!vd3E!~m-!vd'!s5$fTfS!vd7Q!~q+!vd$X!tX'!vd7!~g'!uc7!sB&!vd=!sG&]!sB>^!sB>!#JG:!#4$/LO3!vs,]!uo&!uG$O7S2B!vs?L!vs,B!vs3H!#5\,!vs'!s5$fWfV!vs8!u7/^f]f\!vT:!sB&!vT=!sG&]!sB>^!sB>!z:;=!vE,^f[!vG,O7S2C!vE?M!vE,C!vE3IQ1I!tG'!vE'!s5$fXfW!vE5!s\$0Q1kfTO!#Mo/!u7$`f_f^!vT:af`f_!vT?!sG&]!sB>^!sB>!z&HPO!z&-a!u_&!vi$O7S2D!vc?P!vc,D!vc3LQ1I!tV'!vc'!s5$f[fZ!vc7!u5-bfaf`!v6?!sG&]!sB>^!sB>!v6HQ!v6/bf_!v8,O7S2E!v6?Q!v6,E!v63MQ1I!tV'!v6'!s5$f\f[!v63!yq,X!yq6dfcfb!vE?efdfc!vE:!sB&^!sB>!vEHT!vE/e!uA&!vK$O7S2F!vE?T!vE,F!vE3PQ1I!tV'!vE'!s5$f_f^!vE5!u3-ffefd!uk:!sB&^!sB>!ukHU!uk/ffc!um,O7S2G!uk?U!uk,G!uk3QQ1I!tV'!uk'!s5$f`f_!uk1!y0,\!y06hfgff!uz:ifhfg!uz:!sB&!uzHX!uz/i!tv&!v$$O7S2H!uz?X!uz,H!uz3TQ1I!tV'!uz'!s5$fcfb!uz3!u1-jfifh!uM:!sB&!uMHY!uM/jfg!uO,O7S2I!uM?Y!uM,I!uM3UQ1I!tV'!uM'!s5$fdfc!uM/!xG,`!xG6lfkfj!u\:mflfk!u\J\!u\/m!tX&!ub$O7S2J!u\?\!u\,J!u\3XQ1I!tV'!u\'!s5$fgff!u\1!u/-nfmfl!u/J]!u//nfk!u1,O7S2K!u/?]!u/,K!u/3YQ1I!tV'!u/'!s5$fhfg!u/,!wc,d!wc6pfofn!u>J`!u>/q!t:&!uD$O7S2L!u>?`!u>,L!u>3\Q1Ifqfpfo!u>,!s5$fkfj!u>/!ti>a!ti/rfo!tk,O7S2M!ti?a!ti,M!ti3]Q1Ifrfqfp!ti,!s5$flfk!ti'!w#,h!w#1!tx8c!tx/t!u_&!t|$O7!tu?d!tu+1`fu!tT&!s`$O7!u,3`Q1Ifuftfs!u,,!s5$fofn!u,+!#VB;eO!s@-!u>+!#V?'lO2S2NO3!#V:%O!uE,vfs!tg,O7O2S2O!#VP22!sV&fk!u#$26!t9,4!s1,3!s4$4f!#VH$_6g00`Wg00b2g00cWg00e9g00fZg00h6g00iUg00k6g00lTg00n:g00oZg011:g012^g0147g015XQ1>g016lS2PfxQ1JO2S2QO1Q1>Q!s8%!#@&%2S2R!s=/]O2S2S!s8/^O2S2T!s8/_O2S2UO1g018=S2VQ!t$$2VQ!sq$2VQ!sg$2VQ!s]$2VQ!sS'[S2Wfu!s2$9oS2Xfr!s2$;CS2YfrO1fqg01<VS2ZftO1fpfsOAS2[g01=kQ1TQ1UQ!$Pu$g01>HS2\Q2[O1O2O2O1S2]g01?cg01A<S2^Q2]O1!uW%_g01BVQ2^Q2_!s:'`g01Co!s:$`!s:'ag01EH!s:$a!s:%Q1l!s'4g01Fbg01G?!ta$V!sb%bO2Q!s'$1!yO$c!tr$HZQ!s0&J:!s0'K_!s0'M?!s0'N[!s0'P4!s0'QO!s0'Rk!s0'TF!s0$Q2\!s8'Ue!s0'W@!s0'X!st+Z6!s0'[V!s0'\o!sj%1lg01^H!s='_f!s0'aD!s0'bb!s0'dA!s0'ea!s0'gB!s0'h!s:+jE!s0'k!sb+m!sN+n`!s0&20!t{'21!u7%!w;$!s8%3!tb'24!uS'26!tb'27c!s0'9!s:+:!sN+<F!s0'=g!s0'?!s:+@!sN+B!sb+C!sv+EC!s0'F!tv+H9!s0'I!v_'2K3!s0'LM!s0'Mm!s0'OJ!s0'P!vp'2R!ux'2S!vH'2U=!s0'VX!s0'X!t$+YP!s0'Zo!s0'\L!s0']!y#'2_!vJ+`!vf&1!uZ+bI!s0$Osi2?1d!#b{/12?01!#oM&!#5,&wft!#5/+O7S2dO2Q2N!#q7'4Q2dfl!#6|%!sX$x!#6m%!sZ$O7fm!#de%!sC$yfv!sE,O7S2e!s?$!#9;&0!#9;%i2@2ds!tZ$@g02cb!#3m%y!#4b%f!#4#'y!#4b-g!s=/]O2S2h!s8/^O2S2i!s8/_O2S2j!#4=%f!s-&g!s-&h!s-&i!s-&!sN$WfvO1Q2XfsO1Q2YfsO1frQ2ZfuO1fqftOA!uD+Q2e!uE&efnf0O6!#e]+!#fL0A3_H5!sC$Ai2B2H!$YX$B!#fNBi2C3_H4!s3$C!sS+1!sS;D3_H!#:V$D!sSEE3_H!$Il$E!sSEF3_H!yO%F!sSEG3_H!s3%G!sSC!s+$=!sLCf0O1!sD-2!s/$!s'$!sf%!s+$:fMf0fIO7!sZ,!wJ%!s0,i2H1E!s1$Hi2I5CASES!sT$I!t|oi2J2E!vx%J!sREK2g!sR%K!sR%i2L1x!sW112L!tQ11!s}7!sL'2129!v/%!s+$!#m[$@!s+$!sj%5i2M2st!s2$Mi2N2ml!s2$Ni2O2wb!s2$Oi2P6method!s6$Pi2Q3lv!sO%Qi2R2zc!s2$Ri2S2cf!s2$Si2T2s!s>%Ti2U1!t2%Uo").
Qed.

(* ---------------------------------------------------------------------------------------------------------------- *)
(** zlib 1.4 (      ,           ): the rows the arms run at 1.4 (spec/zmodel/Api14).  Prime keeps the measure (the
    pending move touches the pending buffer only); Reset leaves it 0; SetDictionary's new refusal keeps it;
    deflateInit2_ under the DSL's zero-filling hooks is the 1.3.1 row (ZLogCompress.deflateInit2_14_G0).
    ResetKeep is the row that changed: 1.4 sets block_start to the UNSIGNED WORD read of strstart and lookahead to 0,
    so the measure after it is [strstart - strstart mod 2^32]: 0 exactly when strstart is a u32.  That premise is a
    stream fact (BudKeepC.Pdef's DeflateInv.DI gives strstart <= 2 * w_size), so arm 13 moves to the arms that read
    the stream's facts. *)
Lemma pend_to_start_sp3 : forall s, sp3 (Api14.pend_to_start s) = sp3 s.
Proof. intros s. unfold Api14.pend_to_start. destruct (negb _); reflexivity. Qed.
Lemma prime14_sp3 : forall s bits value, sp3 (fst (Api14.deflatePrime14_m s bits value)) = sp3 s.
Proof.
  intros s bits value. unfold Api14.deflatePrime14_m. destruct (deflateStateCheck s); [reflexivity|].
  destruct (_ || _); [reflexivity|]. cbv zeta. destruct (_ <? _); cbn [fst]; [apply pend_to_start_sp3|].
  rewrite prime_loop_sp3. apply pend_to_start_sp3.
Qed.

Lemma setdict14_sp3 : forall s zc d, sp3 (fst (Api14.deflateSetDictionary14_m s zc d)) = 0
                                  \/ sp3 (fst (Api14.deflateSetDictionary14_m s zc d)) = sp3 s.
Proof.
  intros s zc d. unfold Api14.deflateSetDictionary14_m. destruct (_ && _); [right; reflexivity| apply setdict_sp3].
Qed.

Lemma resetkeep14_proj : forall s, deflateStateCheck s = false ->
  ds_strstart (fst (Api14.deflateResetKeep14 s)) = ds_strstart s
  /\ ds_block_start (fst (Api14.deflateResetKeep14 s)) = ds_strstart s mod 2 ^ 32
  /\ ds_lookahead (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. cbv zeta.
  pose proof (Api14.rk_prefix_keeps s) as (_ & _ & K). revert K.
  generalize (Api14.rk_prefix s). intros x K.
  split; [exact K| split; [rewrite <- K; reflexivity| reflexivity]].
Qed.
Lemma resetkeep14_sp3 : forall s zc, 0 <= ds_strstart s < 2 ^ 32 ->
  sp3 (fst (Api14.deflateResetKeep14_m s zc)) = 0 \/ sp3 (fst (Api14.deflateResetKeep14_m s zc)) = sp3 s.
Proof.
  intros s zc SS. unfold Api14.deflateResetKeep14_m.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))) eqn:C.
  - right. unfold Api14.deflateResetKeep14. rewrite C. reflexivity.
  - left. destruct (resetkeep14_proj _ C) as (A1 & A2 & A3).
    destruct (Api14.deflateResetKeep14 _) as [s1 rc]. cbv beta iota. cbn [fst] in *. unfold sp3. rewrite A1, A2, A3.
    change (ds_strstart (set_strm s (cstrm_of_call zc))) with (ds_strstart s). rewrite Z.mod_small by exact SS. lia.
Qed.
Lemma reset14_sp3 : forall s zc, sp3 (fst (Api14.deflateReset14_m s zc)) = 0 \/ sp3 (fst (Api14.deflateReset14_m s zc)) = sp3 s.
Proof.
  intros s zc. unfold Api14.deflateReset14_m, Api14.deflateReset14.
  pose proof (Api14.deflateResetKeep14_ret (set_strm s (cstrm_of_call zc))) as R.
  destruct (deflateStateCheck (set_strm s (cstrm_of_call zc))) eqn:C.
  - right. unfold Api14.deflateResetKeep14. rewrite C. reflexivity.
  - left. destruct (Api14.deflateResetKeep14 _) as [s1 rc]. cbn [snd] in R. subst rc. cbv beta iota.
    change (Z_OK =? Z_OK) with true. cbv beta iota. cbn [fst]. rewrite ZLogCompress.lm_init14_eq. apply lm_init_sp3.
Qed.

Lemma init2_14_sp3 : forall t sc cf zc lvl method wb ml st a g' ds,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> sp3 ds = 0.
Proof. intros t sc cf zc lvl method wb ml st a g' ds. rewrite ZLogCompress.deflateInit2_14_G0. apply init2_sp3. Qed.

(** deflateCopy_ under any hooks: a copy it returns has the source's measure (only block ids change) *)
Lemma prog_bind_ret : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) r,
  Prog.mbind m f = Prog.MRet r -> exists a, m = Prog.MRet a /\ f a = Prog.MRet r.
Proof. intros A B m f r E. destruct m; cbn in E; try discriminate E. exists a. split; [reflexivity| exact E]. Qed.
Lemma copy_sp3 : forall {G} (hk : zhooks G) s g a g' dd, Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd ->
  sp3 dd = sp3 s.
Proof.
  intros G hk s g a g' dd E Hs. unfold Api14.deflateCopy14_m in E. destruct (deflateStateCheck s).
  { cbn in E. injection E as <- _. discriminate Hs. }
  unfold sbind in E. apply prog_bind_ret in E as ([r0 g1] & _ & E). cbn [fst snd] in E.
  destruct r0 as [[b0 x0]|]; [| cbn in E; injection E as <- _; discriminate Hs].
  apply prog_bind_ret in E as ([rw g2] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rp g3] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rh g4] & _ & E). cbn [fst snd] in E.
  apply prog_bind_ret in E as ([rb g5] & _ & E). cbn [fst snd] in E.
  destruct rw as [[bw ?]|], rp as [[bp ?]|], rh as [[bh ?]|], rb as [[bb ?]|];
    try (cbn in E; injection E as <- _; injection Hs as <-; reflexivity);
    unfold sbind in E;
    repeat (apply prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.
