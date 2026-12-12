(*              GZH_BLIND chunk 2 (generated; see DeflateGzSw0) *)
(*                     (claim                         ; the lead's base-speed plan,                  ): SUPERSEDES      's
   spec/zmodel/DeflateGzSw2.v caea7563 (cold 57.9 s u here, one 27.5 s and one 12.7 s sentence). The proofs of
   gzsw_tr_flush_block, gzsw_longest_match_body and gzsw_tr_stored_block go through local stages: Local Definitions
   named gzsw2_tfb.., gzsw2_lmb.., gzsw2_tsb.., each a stretch of the model text, with their lemmas;
   gzsw_detect_data_type goes by its loops' rows. Every other line, every statement and every name unchanged; the gzsw2
   names are ADDED. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0 DeflateGzSw1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateGzSw2 () := KReplay.lz_vm "#%A5I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4k6ZIface3arrI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC!ulx;ds_sym_nextI!tN72eq00!s@29Datatypes4bool!u04!sF-negbC56Stdlib6ZArith6BinInt1Z3eqbK!v1?1K!ta;1!v,y:set_gzhead!t/tGzSw0@gzsw_!w;-!t5l5TreesCcompress_block_loop!wF<6to_nat!u`x1H!u`$!t]7!uhq9send_code!y%y9END_BLOCK!vFy>!vF$!u;u!v<%>!wG1!~#<3nat!}~>7nat_ind!sf<6option!#65m!u6%<detect!yO$!~l3!tL52K!uV@1!#48<le!#48@2!sD=8positive!#4]-!sK=3!#6'<and!#6'<4land!{Iy4FreqK!t%x7tree_id0!x'E1!#<`r8Z_BINARY!xe=add!#5t<shiftr!#8Vx9!~T$!w>$!zq@2!x`y@set_dyn_l!wf$fc!wBtarr_fill!u6y?ds!u5y!z{1L_CODES!xqyD!#>I&!u?~!t9&E!#9Z%t!vS~!vS'!yq+d!t5~!xp,!t4~ate7D!xpz!t+$>set_bl_!u9~te=ds!t2~!t2%8BL!vF~e8set_Freq!t,y;set_opt_len!xW~static!t3}<!t3$!#Jur!vH5matches!#5k~!#5k%d!#5k~!#5k1!t:~Sw0B!uM'!}@~!t7$C!uK+!~R~!~R%set_C!#N5vGzSw1=!u?+!t2|!#T;%!~\~!wZ3!~a~!t8$A!t8,!~f{!vW2!~ks!#O\$:init!#Qh%!z{x!#K]'!#Qfr>send!}/%!#X:o!u403Len!#R%=tb!uKr=!uK,rep!#aC<prod00K!sFA1!yBs!tk$dcode!#Qy~id03!w:=sub!xYy7REP_3_6!vSr!#^s$bits!#WYF!#Q;y9REPZ_3_10!t-y;!t-$11_138!v^r;!y&$counts!~BzD!#hQy18gzsw_!t,{2B!#cV+!#38&!#9{x3gzP!t$y!#?b$gzP_pai!#[Gx2?!vE,dc!#A|{!#h',bit!#==rC!t#$al!#E@$s!#lL|tre!#8'~_id!#5:u!xU$H!wG,!vFz!t=0>!}31!wSr>!u>1!#dhA!#a1y<STORE!#qIr!z+&bi_windu!{,tput_shor!#H_l!#e?%6wrap16!#mM=no!#I|y!z'%!vQu!t36!v]u!|E0:gzsw2_tsb!$#>y?set_pending_buf!xts8arr_bli!#[>y>ds!u4x!t30:!t3,!t/y9ds!zi$ow!ziy!#U>$!vI~!t8+D!#T-'!t9~!t9%?!uK2!~D~_!wf}!#cD+!u=~!#Xf-!t5~!#4]-2!#Xmx5cstrm0!#NVy7ds_strm!t+y<cs_data_type!#6fr9Z_UNKNOWN!yWy<!{n'!v>}8!#bg$!t,{>cset!wGv!#A~$@!$2,%!t-u!wM0!#hK+!vGx!}{$!#n=$!uF|!#^[%buil!#J&q!u</1!#8m$!t4~!vJ$;!#5G%fb1!#e%y9DYN_TRE!#zaz=ds_l_max!$?P}=ds_d!t2~t!$0G3d!$1U~!#w;'!t4v!~D$!#w;'!w_~!t71d!t7~zSw2!#sp&!#TT/!uIx!$4'5!wm{!#~Q5!t9z!v^&!$Fq0!#5$~_tfb2!#e^l!#Ui-64!#q><bool!$B/=!sF%2!#:%q?tr_stored!vvz!#[d&ATIC!#7q~?!#}\&t!$&=~!t41!#6g{!t4&d!uB~!uB,!}s~Sw2!#3-$!y|~!y|$G!#e='!}t&_gz!#3%~!t3$a!w^y>d!$YN&sta!#_By!#Xd+!t8w!#5H-3!#zEy;!#NM$!u/q!#jo%tr_flush!#5i~?!$7t$!wCu9!t4&Lz=!u;%!#YR~!#YR%!wRw!#>A5!w^~l!#@f0!wc{!t90!#EW$!wky!xt,@!vQ-_only!whyE!uC-!t:,I!uFu;!w^+!$r-o!}S0<cs_avail_outK!u:~ate03!t/~!t/$!#pLl:!t/&Blk;!#5x~!wK$Cds!#NW$hain_length!}?yH!#4s&!t=~!t=%!#=w'prev!t3~!#Vu$nice!$CR$!t2y9ds_w_siz!#Y1zMIN_LOOKAHEAD!t2y3NIL!t$l!#A/%7arr_get!xH}good!xH~e<ds_looka!${zo!#4N+8lm_trip!#XVy!#xB+!|u~G!#\3/!|z~G!#w20!}#y!uD1!yv~!t7$A!t7'!y{u!#?|/!#mI$!z't!#H2,longest!vKr!#3O%5wrap8!~Ay;sym_buf_se!#I'y!#|f%!t5~!#5f$!~>%_code_!#TBy8LITERAL!#]Sy6!%-i~:!%3^%e!%#O{!$`Z{2!$|?$!$ab|!$/n'!v?s!$YY%tr_tally_dis!#WMr<!t'+lit".
Local Open Scope Z_scope.

Lemma gzsw_compress_block : forall (s : deflate_state) (lfc : arr) (ldl : arr) (dfc : arr) (ddl : arr) (g : Z),
  compress_block (set_gzhead s g) lfc ldl dfc ddl = set_gzhead (compress_block s lfc ldl dfc ddl) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##8kp%1p'2g0000S10g001VS11Q!s%'g002jS12g003HS13Q!s1%fS14f5O1!s5%5HS15g005bS16g006BS17g006`S18f0g007=S19O2O1Q17Q18Q14f6O1Q!s:%S1:O3i201zpB012!sV$[S1;Q16!sU,5!sU-<O2Q15!sE$<Q1<O3eQ14g0085S1=f5f0O2S1>O1S1?g009VS1@!s<%O6!s^'!s}%?!sy+A!sn$Q13!sD$:!s+$5Q10!s/$0!u:$;=S1Bg00<`S1CQ14Q1=f7f2O2S1DO1S1EO1S1FQ1Df6f5f4f3Q19O7S1GQ1Dn010!s#$20000Q1=!s~%!uU,7!uU+Q1BQ!t-$f7O1O1f7!su2Hf7!st1S1If2O2O3i211b!va$1!u9'!u<2!t&+Q1=f8f3O2S1JO1O1Q1J!t7'!t5$Q1J!u%:!sk-f8!to$8!s`0S1Kf8!sb1f3O2O3f0!v|$!sp%BQ1F!uP2f2O2!sE$5!t4&=Q1K!tq%LO3i221d!uR$2!sm$2!vS+2!uY'!s}%Cf0!tb4f3O2Q1LO3!yv%Q1;!sW'H!x-%MO!sl+MQ1M!yg$EQ1@!xN%O6Q1Gg00=@!u+3f2O8O!w&+G!sa'!t,%D!s{,DQ1DO3en01121!v5$100pB2!wp$!xq&Q1=f6f1O2S1NO1S1O!zZ+Pf0O6i231E!sY$3!xB/Q1A!wV'?O1Q1>f4f3f2f1!x5&>!z8<<!x6,5!x6$5!sa0f5!x320O2!|/&!sl/:!sl,6!sl$!v;&f2!sl%6!zj3Qf1!xV20g00>oS1R!|t$@HS1Sf7f6O4S1Ti241s!ul$4!tC$I!s`$T!s8%!{\%!y''!yu/Rf0Q1Sf6f5O!sL$S1U!yq3Rf1Q!t7'!z_%!so'!x+%U!x+,UQ1U!xF$RQ1=f0!zg%!t+&g00Ah!t<+f2O5O6i251w!st$5Q1QO1!vJ'P!vJ'OO1Q1N!vG0Q1N!w646!x]/g00CMS1V!xQ-O5!u@$V!x$,O!#5<$3ei261g!tQ$6i273ddl!s3$7i283dfc!s3$8i293l!s@&9i2:3l!s@&:!s+$4o").
Qed.
#[export] Hint Rewrite gzsw_compress_block : gzsw.
Lemma gzsw_detect_loop1 : forall (fuel : nat) (s : deflate_state) (n : Z) (block_mask : Z) (g : Z),
  detect_loop1 fuel (set_gzhead s g) n block_mask = (detect_loop1 fuel s n block_mask).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##BUp%1p'2g00DkS10g00EJQ!s-$00S11g002jS12Q!s%$g005HS13g00EkS14Q12O1g00FMS15f4g0085S16f3f0O2S17f2f1O4Q15f4f3!s3%O3i201gpB1120i21:block_mask!s:$1i221n!s1$2i231s!s1$3S18i244fuelpB0124Q11Q!te-7[S19Q!t`,GiS1:!s3$O2Q13!s@'Q!s;&!s-'O3eS1;!sG05g00HKS1<Q!u6-Q1<!u7,e!tP$0!s+$1!s+$2!s+$3Q10Q18!th/Q19g005bS1=g00HjS1>f2g00IGS1?g00IeS1@Q!s%'g00JJS1AO1!s$'S1BO2S1C!u;&=Q1CQ1CO3Q1>f3Q1BO2!s;$=!u80=!s1'f0!s3-g00JoS1Dg006BS1Eg006`S1Fg00KMS1Gf4Q1?Q!tK$!vo$=S1HO2O1S1IQ1EQ!sO%kS1JQ16f6f3O2S1Kg00MFS1Lf5O3Q!sV%O2S1Mg00Nf!w`%OHO2S1NQ15f8Q!sX$PaS1Of5!t=,S1Pg00Q>S1Q!tT/S1RO4n010!s#$20000!w~'!s<3!ui9Q1DQ!u4'Q1Jf6Q!tx4SQ!ti&f6Q1PQ!t@KO3f0g003HS1T!xU$Jf5Q1Lf4O3S1U!s8$!wu%!tO,f0!tE+Q1SO3i251z!yN$5Q19!sS'!ty%Gf3!u},!s]&S1V!sE'U!u7-W!y1,WQ1WO3eQ!wi%5f2O2S1X!te+Yg00Q^!tv&f2O4O6!tt-!t'+Y!t'-Z!sx$Q1T!sL$S!z#@!ve$9Q16f7f4O2Q1Of6!x:/[Q1Q!xc1\O4S1]!x9<!v-05!v-4!xE,7Q1Lf6!xE-!t['f7Q1[Q!t6%^!x/3i261b!wF$6!uQ'!uTC:Q16f8f5!uT%7!uB/_Q1Q!uf1`!y`5!sx6f8Q1_Q1`O4S1a!yz5Q!#5'+Q1N!#4y1NQ1N!x^$T!s:,^!s1,3!t</aO3i271o!ug$7!s}0^O2Q1]f8!vL'f4!y1+!sI']Q1^O3en01126!tn&1pB2!vZ$Mf0O6i281E!s8$8!vc9Q1Z!uj&7Q1XQ1O!~H1bQ1Q!{[/S1c!v^>!{R$!ss%f5Q1bQ!sT5!v7$;!u$&1020100!u$%!ttAC!z@;1!}H6d!zC+Q1!zD$2!zD30!#8\,!s{%!#;+$!#;#$!#:z$!s+$4!sR10!x'+3!#:R+!tu?!tY,f3!tX3S1eQ1Nf5f0f3Q1Of2!w-/fQ1Q!uS/S1g!#5ZHi291f!w#$4!s9%11129!#;\4!#=F$i2:<detect_loop1p?100012:S1hf5!v]$fQ!tI41!tI61!xy2!v%1e!w=$hf5f3!sxO!yE$!#>D1S>S1if5O1!#>H0!s9$!#>LEi2;2IH!s2$;!uz%f0O4!s0%o").
Qed.
#[export] Hint Rewrite gzsw_detect_loop1 : gzsw.
Lemma gzsw_detect_loop2 : forall (fuel : nat) (s : deflate_state) (n : Z) (g : Z),
  detect_loop2 fuel (set_gzhead s g) n = (detect_loop2 fuel s n).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s n g; cbv beta iota delta [detect_loop2]; fold detect_loop2; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_detect_loop2 : gzsw.
Lemma gzsw_detect_data_type : forall (s : deflate_state) (g : Z),
  detect_data_type (set_gzhead s g) = (detect_data_type s).
Proof.
  (*     (        ): the two loops by their rows above, the rest by conversion (gzsolve3: 2.7 s) *)
  intros; unfold detect_data_type; rewrite gzsw_detect_loop1, gzsw_detect_loop2; reflexivity.
Qed.
#[export] Hint Rewrite gzsw_detect_data_type : gzsw.
Lemma gzsw_init_block : forall (s : deflate_state) (g : Z),
  init_block (set_gzhead s g) = set_gzhead (init_block s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##IUp%1p%2p'2g0000S10g002jS11g003HS12Q!s9$85S13g00S]S14f1g00UDS15Q!sN$V]S16Q13f1f0O2S17O1S18g007=S19g00XCS1:Q19O5S1;O2f0O!s}&5HS1<Q10f0Q13Q14f2Q!s{$Q16f2O1Q19Q!s_&O2S1=f1O2S1>O3i201dpB0120Q12g001VS1?Q16f1O1Q1?Q!s|$!sz1f0!su0f1O2Q!sr%11a!sr$1g007[S1@!sb,1!t^,1!t^2!ub%AO2!t;'AQ1AO3eQ!uq$Ya!v+%O6Q14Q17Q1;O2S1Bg00[Lf!t[$;O3O6!sc'B!sc$Q!w6$Q1>!s+$!v8'0g00]8S1Cf0Q!w:'^_S1Df0!tb$g00`ES1E!vG+F!sZ%acS1G!sZ-cHS1H!sZ,dlS1I!sZ+J!sZ%fKS1Kf0g00MFS1Lg00@HS1Mg00IGS1Ng00JJS1OO1O4S1P!sZ%gjS1Q!v}$O2S1R!s;%iLS1S!s;+T!s;%k1S1U!s;+V!s;%lTS1W!s;+Xi221spB2122S1Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/%!x%&3!x%,3!x%2!v|$!sT&f2O2O3!yb'0!wH'3Q!w5,Q1DQ13f0f2O2S1_O1S1`!sv$!w8%S1aO!sm$!w{0!sg$!yU+D!yU+!wl,bf3O2S1c!tL,2!zy$!xE&!{'/!sp+!{'&!sk'f3O2Q!sh+1Q!zy,F!t{%d!z],dQ1d!z]$`g00n6!uE%O6Q1CQ1_Q1aO2S1eg00oaf0f2Q1a!z]/e!sc$!v;'c!z]1Q!wI'!tz&!}{+D!}{+E!w@/!sT&f4!w@;!zs+Q1H!w@%4O2S1fO1S1g!sv$!zv%S1hO!sm$!w@3G!w@,H!w@+!{R,if!s,$j!w@3H!w@5G!w@2!sk'f!uC$j!w@6J!t{%k!w@,kQ1k!w@$gg011M!uE%O6Q1GQ1fQ1hO2S1lg0136f0f4Q1h!w@/l!sc$!v;'j!w@3\!w@-G!w@,H!w@+I!w@/!sT&f6!w@9g014`S1mf0Q1LQ1MQ1NQ!~J%f6O2S1n!w-3Kf1!sP3S1of7O2S1p!t0,!v:+P!sn%q!v:,nQ1q!v:$m!xW%!sF$r!s{3g016?!td3f6O5!vF,KQ!s]5!t&$!uT'p!vY3[!vY-Kf2!sc5!sJ,f8!zi;Rf8O2S1s!v83Qf1!#5#%tf!s,$u!v,3s!u{,sQ1s!u{$Q!u{%8O2!sc&vg017cf0f8Q19!y,/v!sY$!tW'u!uR3Z!uR-Qf!st%!s?/f:!uG;Tf:O2S1w!uG3S!uG+xf;O2S1y!uG3w!uG,wQ1w!uG$S!uG%:!uG+zg019Jf0f:!uG2z!sY$!tW'y!uG3Y!uG-S!uG/!s?&f<!uG;Vf<O2S1{!uG3U!uG+|f=O2S1}!uG3{!uG,{Q1{!uG$U!uG%<!uG+~g01;4f0f<!uG2~!sY$!tW'}!uG3X!uG-U!uG/!s?&f>!uG;Xf>O2S!s<&!uG-W!uG&f?!s`/!uA$20!uA+2!s4$3eQ1W!uA%>!uA&g01<\f0f>!u>&i232w5!sm$3Q1|O1!us&1f=!sX&f0O6i241E!u$$4i252w4!sW$5Q1xO1!xm&1f;!sW-!sR'62w!tr%6Q1tO1!{b&1f9!sR672w2!sR$7Q1oO1!~K$3f1f7O!}l4!s]/82w1!s]$8Q1iO1Q1G!s]%5O2S2!#8o+Q2!#8p2!sk/92w0!sk$9Q1bO1Q1C!sk%3O2S2!#;0+Q2!#;12!sk/:1w!sj$:Q1=O1Q14Q13f2f1O2S2!#@6+Q2!#@72!sj,!x+%g01>CS24Q17O1Q13Q24f1O!#E?$3ei2;1g!t6$;!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_init_block : gzsw.
Lemma gzsw_send_all_trees_loop : forall (fuel : nat) (s : deflate_state) (blcodes : Z) (rank : Z) (g : Z),
  send_all_trees_loop fuel (set_gzhead s g) blcodes rank = set_gzhead (send_all_trees_loop fuel s blcodes rank) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s blcodes rank g; cbv beta iota delta [send_all_trees_loop]; fold send_all_trees_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_send_all_trees_loop : gzsw.
Lemma gzsw_Code : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Code (set_gzhead s g) t n = (Code s t n).
Proof. intros; cbv beta iota delta [Code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Code : gzsw.
Lemma gzsw_send_dcode : forall (s : deflate_state) (c : Z) (t : tree_id) (g : Z),
  send_dcode (set_gzhead s g) c t = set_gzhead (send_dcode s c t) g.
Proof. intros; cbv beta iota delta [send_dcode]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_dcode : gzsw.
Lemma gzsw_send_tree_rep : forall (fuel : nat) (s : deflate_state) (curlen : Z) (count : Z) (g : Z),
  send_tree_rep fuel (set_gzhead s g) curlen count = set_gzhead (send_tree_rep fuel s curlen count) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s curlen count g; cbv beta iota delta [send_tree_rep]; fold send_tree_rep; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_send_tree_rep : gzsw.
Lemma gzsw_send_tree_loop : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (n : Z) (prevlen : Z) (nextlen : Z) (count : Z) (max_count : Z) (min_count : Z) (g : Z),
  send_tree_loop fuel (set_gzhead s g) t max_code n prevlen nextlen count max_count min_count = set_gzhead (send_tree_loop fuel s t max_code n prevlen nextlen count max_count min_count) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "#$b%p%1p%2p%3p'2g00DkS10g00EJQ!s-$00S11g01?]S12g002jS13Q!s%7g005HS14Q!sV$A=S15f:g0085S16f9f0O2S17f8f7f6f5f4f3f2f1O:Q16Q15f:f9!sB5f0O2O3i201gpB1120i219min_count!s9$1i229max!s9-2i235!s5,3i247nextlen!s7$4i257prev!s7'5i261!s1%6i278!su%de!s8$7i281!sp%8i291s!s1$9S18i2:4fuelpB012:Q11Q12Q!v<=7[S19!sL$7O2Q!vG$Q17Q17O3e!s5'5g00HKS1:Q!vI=Q1!vJ>e!t[$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9Q10Q18!u?AQ19g005bS1;g00HjS1<f6f7O2S1=!uM&;Q1=Q1=O3Q1<f7f8O2!s:$;!u[';Q11f0f7!v5$1B[S1>Q16f=f4O2S1?f<g00PaS1@!yV$IGS1Ag00JJS1BO1O2S1CO3S1D!t[$@f8Q1AQ!s@'E!s;$;!zB$0JoS1Fg01D5S1Gf0f8O2g006`S1H!vQ$2S1IO2S1JQ15fAQ16f?f6O2S1Kf>f=Q1@f<!t&/Lf;f1f0f8f7O:!t3%Q!s~$!us$Mg01DRS1Ng00<`S1Of0O1Q1Kf2f0O4!tb+6BS1PQ1Hf2g007=S1QO2O1S1Rg01EoS1S!s|$3!vF'!s5&O2S1TQ!s_&f;!sY%Ug01FOS1V!sJ%g01FoS1W!tB$g01HIS1XO3g01IiS1Yf0!uB/ZO4Q!s_'Q1Kf0O4n010!s#$20000Q1Wf1g01JFS1[Q1XO3S1\!~9%KdS1]f0Q1Yf1Q!wa$IeS1^!t&%1S1_O2S1`!s@$1M=S1a!s@+bO3pB2!|K$ci2;1xn200112;00012012912!x,&Q1<!u$&aQ1^Q!sk-d!s,%eO2S1fQ!uf$g01MbS1g!tv$!sc$!tn$`Q1_O3S1h!tC%!sR+OBS1i!sR2!uB%!t9$!t/&jO2!s8'!uR'O1S1kO3S1l!sx%!vQ1!s4-101!sB01!t7$S!|P'1g01PdS1mf3f2O2S1nQ15fDf2fAf@Q1@f?!wr,f5f4Q1Qf1f0O:!vN32121S1o!t\61!s:$!w5%4i2<6curlen!s6$<Q16f<f!yl$p!u+00Q16!}V0Q1>f=f<Q!}%%q!s8$!|r,Q!|I&f?!|?%!|08MQ1NQ!{u%f?!{t/Q1RQ!{V3TQ1U!zW-Wf?f2!wp&!zq/f?!zp7c!ye?f!st$Q!y;/!y-,f?Q!y$/!xMC0!xM8!wMD!wC%f<!w91f3O2O3f0Q19Q13f6!#6C%3f6f6O!#91%3HS1r!~B%R?S1s!wZ-t!vG$!sW$0Q1>!#4h&;!~L/uO3S1vO3i2=1zpB012=!t<%Q1q!t='Q1tQ1qO3eQ1sQ1?!t-&g01SY!t<&f4O4O6!sT'D!sT$Q!te$Q1v!tT'1f0!s1$C!y;-F!#5}$:O2S1wQ1Hf4f1O!{^$xQ15fCQ16fAf8O2S1yf!{c$@f>!u6/zf=!yn$:f9!#6x09O2S1{!yw,Q1yf4!yx/P!t=$Q!#6d&|!z/7!sJ%f=!sI%}!z=/!sv$!z>6Q1y!z?XQ1y!z@:!s@$!zAN!#3hBQ1mf5f2O2Q15fFf2fCfBQ1@fA!vv/~f7!#3cB20!{<CQ16Q1>f?f>Q1L!zo$!xl1!xR%fA!xH%!x98!x0-fA!x/1!wx8!wj0fA!wi8fA!#3%XA!#3%:A!#3%d!vkEf6O2O3!}Y'3!}\'@f9!w~-21!}k+21Q21!w;&9!u>$FQ!|r'2!|r$22!#Bt'22Q22O3!}G&1f;O2Q1Hf5f3O2!#C&8!yS$Q16fDf;O2S23!y]%~f@f5f3f=f<!}F/3f<O2S24!x<&3O1Q23f7f3!}F27!}F'25!}F<7f@!sI%6!}F023f7!wK&Yf3!v2/7!}U/23f3!xkR<f3Q1eO2S28!t7%Q!#?63Yf4Q1_O2!#?=$29!}s,23Q!#?854Q!#?'$kO3S2:!~/SS2!tg%!~218f6O2S2<Q15fIf2fFfEQ1@fD!#>o,:f8!~2B=!zE7!#>9,!#3:$D!x[6S2>!vO&!xU/fD!xT0!xE8!x71fD!x6'!x#0fD!w~S!wt$fD!ws/!w_-fD!w^/!wJD!}k4S2?!s_$!vO8f;!#=O&r!u4$6Q15fEfCfBfAQ1@f@!z]/@f?f4f2f<f;O:f:O2S2A!s\$!#;z&6Q2>!sx%i2>1d!~a$>!~3$1Q2A!#7n$EQ16fC!sd%B!t5$!s~1S2C!w|%!s@2f:O:!#=P%1Q2CQ2AO3e!#37&G!#Jp$S2D!#3/+DQ2DO3!xR$!~s7!xf$5O1Q16fFf=O2S2Ef9f5!~F29!~F+F!~F<9fB!sI%G!~F1Ef9!~F+5!vg/H!~F0Ef5!~FT5!~F&I!t7%!~F76!~F/J!~F-E!~F76!~F/K!#=OT6!vx5fF!vn%S2L!{O'!vb7!vT1fF!vS'!vD0fF!vCS!v9$fF!|c0!u|,fF!|c0K!|cSf=!|F4!um$4O1fEf8f4O4S2M!#9B$NQ!|22L!sd%!|,1N!zx&1Q2NQ2N!{C$!sy'Q16fE!ss%O!t''Pg01U8!tB0f<O5!|1,P!sl'!|1%!zh$8!{4+Q!|7,QQ2QO3!wc$!|77!{[:;fD!sp%R!#EC06fHf?O2S2Sf;!{d+7!{d/T!{d0Sf7!xG3S2U!{gD7!{g&V!{9$S!{g78!{g/W!{g-S!{g78!{g/X!{gE!{Y0!{;5!v40fH!v&'!us0fH!ur7Y!{>BV!sw$!{>0!uS,fH!{>0X!{>Ef?!#Ny,!y>':fC!xK%Z!y=,ZQ2ZO3!uP$!y=+T!ue%f0!xr3JfAO2S2[f=!xr+!#D+/\!xr0[f9O4S2]!tv1g01VaS2^Q13fA!t77fJ!t,&S2_Q2\O4S2`!v{,Jf9!v{3O3!}j2WfIf<!si&af@O2S2b!sB$!uR%!sq'0!t+$Q!tY'2`O3!}u,r!sQ/Q2b!yc&!ub,cO4S2d!sL$!s}0!~j$_fAO2!t,$f0O3i2?1p!t#$?!wV$TQ2d!wH&TQ2dQ2dO3e!tV&@!tC-aQ!t4%eO3S2fg01X;S2g!sL%!sC&O6!wa&I!u^%h!uo+ig01Y_S2j!v'&f@!#S&'!uO/i!sm$Q2fO3e!ul4hf8O4S2k!u\,2]f0!vC&!uB+k!uB,kQ2k!uB7fI!sp%lO3S2mQ!u;&!s<%!tc+2kQ2mO3ei2@1bn0112@01!}M%!{W$@i2A1E!s1$A!zf/Q2Z!zg3Gf>O2S2nf:!zg+6!x'/o!zg0nf6!}g5p!u;&>!t38fG!t%'!sr0fG!sq7qO3O!#W6$T!s{&?Q2YO3!vu'1!#3q-f!#;H:S2r!{D$!#7`9<fEO2O1Q2eQ2l!#<AGf@!#:N'?Q2Y!sq$!t'+!te3!|5'f0O3!#4y;6Q2rfA!#4$&!s`%!yi116f1fDO2S2s!#SR$!ux'!uS&Wf2Q!#fT%!sX$!#7m%2!#8C%bO3S2t!#5U$fEO2S2u!zL,!~^+\!t0%v!s6$!#=8&1Q!s_'Q!s[+>!s[-]Q1\Q!#h[$_O2S2w!t<$!sp%x!sp/!sd/9!sd'c!sO%y!#>,+xQ2y!|b$]Q2vQ!su&g01[ES2zQ1\!s9%fD!}z'2s!uo+2jf1!s3%!sE&!wB%D!y},1f0O4O3!|W&D!s6&!#pF$@i2B1a!s1$B!s?$2!ws&?01012112>1!#JU%?Q2Uf0O6!|b-!xc2p!xZ>!sO0q!y{;>O2!#@>,<f6!#=y%{!#9z+{Q2{O3Q2V!#9z,!#@9,WQ2[!#;_&S2|!y-/:!ws&}!#>N%~!#>N,[!#;z&S30!sZ2jO2S31!#>T$32!#<<6!#>F/WfJ!tN+3!ue%!t7,fJ!t6,!u-$!sw9!{},!#:E-!s},5f@O2S36!z$/16Q33fAO2S37!z223!#ec&1Q36Q36!w%$WQ2h!sx,8Q2j!t0'!#8K,1Q38!sW$!tX&37!tA0!vF,;!vz%39!vz%3!#QY%!u1&K!#@9-!sB'fB!#G$-1!ub,2~fBO2S3;!uU21]f1Q!t0&fC!#Ge33;!u\,;Q3;!|^&16f0!sv%<Q!xi&Q2zf0!s3%fBO4O6i2C2w!#yW$CQ33O1Q2|!{Q438!ug/9!#E0,3=!ud,35!sR$!s8&!#64$e!x63!xq'>!x6%?!u_234!x6%@!uX3?!uX,?Q3?!x6-!sx'A!x6&i!x64A!sW$!x6'@Q!x6<!{V$B!{V&C!x63!#E0+!sB'!x6<32!w>%DQ!x67!t0%!x67D!u\,DQ3D!x6&3<Q!}<&!x,%!s3$!x,%!x#'4O1Q30!x#5AQ!x#1!#I['3E!x#-!u3$!s8'!x#&!#??6!#5V0!#H_${!wN$n!#KI67!y?/F!#3y,n!#KI67!tl/G!#3s?!tD%fG!|j0!t/,fG!ws0!sr8!#6n%!u\KQ!#?6;8fAO2O1S3H!#B;/2Of8!tQ&Yf4!#B2,3I!#B2/Of4!#XMS4!#8i$3J!t7%!wA75!wA/K!wA-O!wA75!wA/L!vM7!#Od9!v79!v%1fE!v$'!uq0fE!upS!uf$f!#[4/!uQ-f!#Zw/!u<D001S3Mf<!xtPD!#W;%2O1Q2Bf6f2!#^n16!#V`&3N!yG<6f?!sI%O!yG1Bf6!yG+2!yG/P!yG0Bf2!yGT2!yG&Q!t7%!yG73!yG/R!yG-B!yG73!yG/S!yGE!w?3T!yX-!vs-fC!vr0!vc8!vU1fC!vT'!vE0fC!vDS!v:$fC!ys0!u},fC!ys0S!ysE!uh3Uf:O2!#9{'16Q2?!#qt$!#:&0!#mA09f7O2S3VQ15fJf2fGfFQ1@fE!#mA,;f9!#mA@3!#Xm'!w8'1G!#{r$Q2MQ3M!tw1!uU$!sX&!|'%!#:|,9!tn+O2S3XQ2<!#:M$!s1$Q2<O3Q3VQ3X!u=-4!uL2f0Q15fLQ16f5fAO2fIfHQ1@fG!{W/Yf=f;!uL@Q!#G}%!s|1f5!su$!sfF!#[=+!sh%!#lm,Mf6fJfIQ1@fH!tc/Zf>f<!s{+!#=u$[!x,0!se$Nf7fKfJQ1@fI!wm-?f=Q1Q!$==%!#>75[O2!tK$Q16f6fBO2!tR$!tC2S3\fL!tm&!sA0fB!#m4,3\Q3[!$>E&@!#LN70!#LN$=!#LN'!#5C$!#?3%2?O1Q2;!#?34T!za67f5!u1%Hf2fEfDQ1@fC!uo-9f7!z^B]!z^,3U!t6$!s8&!|@%!#7C=i2D2w!$@q$DQ1CO1!s='E2w!$A6$EQ1vO1Q!$?D$>f5O2S3^f=Q1uO3!uV,i2F1w!sV$Ff7!sl'!xF&6!ua$>Q1pf;!#}?+@!#fR/3_!s;$!|k%FQ1MQ1IO2S3`Q15f@Q3^!$0M$uf:!ws$7f6!$/&06O2S3a!$/&,3^!$5|E!$>I%:!#9C$b!#9C/3^!$637Q3^!$-sX3^!#9&/!$-s,3^!#8n/!$-sdn!$,C$2!$,C&!$;CC3c!tB6!$6t5!|i$!x<%f<!x;-!x+/!wy&f>!wx=!wo/f>!wnE!w`1f>!$:l8>!$-iX>!w]:f>!w\P!$-i7!vvKf2!#W`+1Q16f;f2O2S3d!#L:+dQ3d!~$3!$/o$!#BE61=f4!}+'6f:f1O2f9Q3_!}2+!#yD-3e!}21Gf0!#4@$!}8$fQ1!#<F$!$L;:1!$PP$!$PC$!$P:$!$P/$!$O|$!$Ow$!$Ok$!$Of$!$Oa$!s+$:!t'C0Q11f9f8!uN4f:!uG&S3gQ13Q!u;/3ff>f3!#~2$Q21f8!z@$5f4!#3:04O2S3h!zI-<!#39L8!#39$i!zW0<!zW9<!zWY<!zW;<!zWaS3j!s_$!#38/fAf6f2!$EW&!#37B!{<J!sH/100i2G1f!{#$:!s[%1112GpB!$SkV!s+$:i2H>send_tree_loopp?1!tw$HS3kf!#9i$!xr;!xi/Q1p!#45E!x\0!sY$!#8o61p!$@dYp!#8o:1p!#8os3kfA!x^F1!#8o&!tB51!#8o87!xb1!#GY,!}q&!}e7Q3kf>!}f9!zk%!tNK!z13!$Zm%!#5r&5g00S>S3mf;O1!$[c>!sH%!$[gyi2I2IH!s2$I!{-%f0O!sZ%:o").
Qed.
#[export] Hint Rewrite gzsw_send_tree_loop : gzsw.
Lemma gzsw_send_tree : forall (s : deflate_state) (t : tree_id) (max_code : Z) (g : Z),
  send_tree (set_gzhead s g) t max_code = set_gzhead (send_tree s t max_code) g.
Proof. intros; cbv beta iota delta [send_tree]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_tree : gzsw.
Lemma gzsw_send_all_trees : forall (s : deflate_state) (lcodes : Z) (dcodes : Z) (blcodes : Z) (g : Z),
  send_all_trees (set_gzhead s g) lcodes dcodes blcodes = set_gzhead (send_all_trees s lcodes dcodes blcodes) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##B2p%1p'2g0000S10g002jS11Q!s%'g003HS12Q!sB$85S13g01KdS14f4g01IiS15f3g00IGS16g00IeS17g01M=S18Q!s%4g00JJS19O1O1S1:O1!s$/S1;O2S1<Q16Q17!sW$9!s@'=O3f0O2S1>!tZ%5HS1?Q10f0Q13Q14f5Q15f4Q!si%@Q1=O3S1Af1O2S1BO3i201dpB0120g007[S1CQ10Q1>O2Q!so$Q1>Q1>O3eQ14Q13f4!t=%DQ1<!ss&Eg01[ES1Ff4!s;%f0O4O6!se'E!se$Q!vK$Q1B!s+$!tp'0Q14f0Q15f5!uS$9O!tf$G!t$$!sE5:O1S1HO2S1IQ1HO3S1J!ul$1\jS1Kg00S>S1LQ!s%Xg00HK!w>1!s$;S1Mf0f6g007=S1NO4!tS%^MS1Of0g00MFS1PQ15f9!uL/Q!uI&!sJ$1_fS1RQ1QO3i211spB2121!s+5S1S!s/%!x=&6!v+&;O2!vC,!sI&f2O2O3!x;%!s>$!w9%3!vd+4!t]/T!sf$f2O2S1U!w\0!sW$1Q!wM&S1Vf3O2S1W!t&,!y:%U!y:,UQ1U!y:,0f2O2Q!t0&S1XQ1Ff0!s6%f2!y2/X!s]$!tw'W!y2:6Q!xc%Y!xc$!s@$KQ!wJ$7Q1NO4S1Z!vw'Q!w>%:!u_/[!w>,Q1RQ1[O3!w-7\!w-02!tG&!sm'!w3,!sN&f4!w3;Jf4O2S1]!vr8!u:%S1^f5O2S1_!vr3]!vr,]Q1]!vr/4O2Q!{_+`!vr&IQ1Hf4!vr/`!s]$!t^'_!vr3!vX&8Q!zw&!vU/;!vU/aO3S1b!vX0a!vX1S1c!vR57!ws$!wp,!sI&f6!vM;Zf6O2S1d!vM3!tw$1!tw&S1ef7O2S1f!vO3d!vO,dQ1d!vO$KQ1M!vR%6O2!y;+gg01aF!yO,f6O5!vU,g!sc$!tf'f!vU3!vC,<!vC/h!yr2hO3S1i!v='j!v=-!uE$2f9!w>,!sD&f8!v8;bf8O2S1k!v83Of1!tZ$!t;$lf9O2S1m!v63k!v6,kQ1k!v6$O!v3%8O2!sf$!xP$ng01c5S1o!uW&af8!yd/n!sb$!tc'm!v58RQ15f=!v5/pO3S1q!ut-Of!tA%p!vN&!sB&f:!ur;if:O2S1r!ur8R!so$f;!sc/!ul%r!ul,rQ1r!ul/:O2!wi'Q!ud%RQ1hf:O4O6i222w!sq%2Q1lO1!s\&1f9!vJ&hO3f0O6i231E!u2$3i242w2!sZ$4Q1eO1!z6,1f7O2!zx&f0O6!sW'52w1!sW$5Q1^O1!~8&1f5O2!~x'!sU/62w0!sU$6Q1V!sU-3O2!#7C&!sU/71w!sT$7Q1A!sT+5f1O2Q!#>7%!sT,!vC%g01dZS1sQ1Df3f2f1O4!w'$sf4!s6'f0O2O3ei281g!t+$8i297blcodes!s7$9i2:6d!s6,:i2;6!sF-;!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_send_all_trees : gzsw.
(*     (        ): tr_stored_block in two stages (gzsolve3 over the whole let chain: 2.6 s) *)
(* Trees.v l.516-519: the header bits and the two lengths *)
Local Definition gzsw2_tsb1 (s : deflate_state) (stored_len last : Z) : deflate_state :=
  let s := send_bits s (Z.shiftl STORED_BLOCK 1 + last) 3 in
  let s := bi_windup s in
  let s := put_short s (wrap16 stored_len) in
  put_short s (wrap16 (Z.lnot stored_len)).
(* Trees.v l.520-527: the copy and the pending count *)
Local Definition gzsw2_tsb2 (s : deflate_state) (buf : option Z) (stored_len : Z) : deflate_state :=
  let s :=
    if negb (Z.eqb stored_len 0) then
      match buf with
      | Some off => set_pending_buf s (arr_blit (ds_pending_buf s) (ds_pending s) (ds_window s) off stored_len)
      | None => s
      end
    else s in
  set_pending s (ds_pending s + stored_len).
Lemma gzsw2_tsb_split : forall s buf stored_len last,
  tr_stored_block s buf stored_len last = gzsw2_tsb2 (gzsw2_tsb1 s stored_len last) buf stored_len.
Proof. intros. cbv beta zeta delta [tr_stored_block gzsw2_tsb1 gzsw2_tsb2]. reflexivity. Qed.
Lemma gzsw2_tsb1_gz : forall s stored_len last g,
  gzsw2_tsb1 (set_gzhead s g) stored_len last = set_gzhead (gzsw2_tsb1 s stored_len last) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##5np%1p'2g0000S10g002jS11Q!s%$g003HS12Q!s?$85S13g01KdS14f3g00PaS15g01f8g01fXg00IGS16g00JJS17O1O2S18f!s,$9Q!s?$IeQ!s?$1S1:O3f0O2S1;!t-%5HS1<Q10f0Q13Q14f4Q15Q18f2O2S1=Q1:O3S1>!su%?O3i201dpB0120g007[S1@Q10Q1;O2Q!so$Q1;Q1;O3eQ14Q13f!t=&AQ19!ss&Bg01[Ef3!s8%f0O4O6!sb'B!sb$Q!ut$Q1?!s+$!tm'0g01h;S1Cf0O1!s5%iTS1Df0g01jmS1Ef6!ut%F!s^$Df0Q1Eg01lDS1Gf!uw$O2i211spB2121!s+%S1H!s/%!uw&5!uw&3O2!u#$!sr$!sI&f2O2O3!uu%!s>$!tv%3Q!tc%!vS%I!u+0!sB$1O1f3O2S1J!sd,!vV%I!vV,IQ1I!vV$CQ13f0!t:$1S1Kg01lb!s6&!vG+K!sS$!tO'J!vG1!ur'!uj$2!s7-Q1Gf8!xw%LO2S1M!uy'N!uy-Cf2!v~$Q!s<'f4!ul;Ff4O2S1O!uh3Df1!tM+S1Pf5O2S1Q!ur3O!ur,OQ1O!ur$D!ur%4O2Q!x>,Rg01nGS1S!uL%6O1f4O3!v',R!sd$!tf'Q!v'9Q1Gf9!ur%TO2S1U!ui-Df!t=$8!vM+!sC&f6!up;Mf6O2S1V!up8TO2f7!s`/!uf%V!uf,VQ1V!uf/6O2Q1LO2Q!uZ%Lf6O3O6i222w1!sk$2Q1PO1!sV&1f5!v>%!w#$f0O6i231E!u&$3i242w0!s[$4!z:&O1!yk&!zD$O1f0O6!sS'51w!sR$5Q1>O1!}k&4f!v#$!~]%!sT,!u4%g01olS1WQ1Af2f1O3!uo$Wf3!s4%f0O2O3ei261g!t$$6i274last!s4$7i28:stored_len!s:$8!s+$1o").
Qed.
Lemma gzsw2_tsb2_gz : forall x buf stored_len g,
  gzsw2_tsb2 (set_gzhead x g) buf stored_len = set_gzhead (gzsw2_tsb2 x buf stored_len) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##ETp%1p'2g0000S10g00EkS11g002jS12O1Q12!s%$1Q12g005HS13g005bS14g006BS15g006`S16f2g007=S17O2O1S18Q18O3f2!sa%7[S19Q14Q15Q16f3Q!sM':O2i201zpB0120f0O1Q!sO/1!sO+;O2i211on10112100021012000Q13!sW$;Q1;O3Q18!s4$4!s=$0!s/$0f0!u;%Q10f5g021MS1<g0085S1=f7f4O2S1>g0233S1?!u%$24LS1@Q1>O1S1Ag0261S1B!s6&Cg027RS1D!s6&Ef0f5O6O2S1FQ1=f6f3O2S1Gi223bufi233off!u1%2!u1'300Q1Gn010!s#$20!uB$=!u$6Q1<f7Q!tg$Q1@f7O1Q1B!s,%Df7O1!tL,Hf6!t45f6!t31f3O2O3!t0,!vF%!t<'0Q1FQ1G!t{7=!sL0!t:9!t&%4!xe%3HS1Ig001VS1J!t{&Q1J!tA'<Q1=f8f5O2S1K!uV+Q1KO1S1LQ1B!s1$f0f1f6O6O2!tP$<f8!v%,8!v%%!s,$Df8O1!sQ'!s{%MO3i241a!yt$4Q1I!s]$!vY&2!tU-!tL+Lf0!sp2Q1MO3!z]%!sg$!u~%!wW-A!wS7S1NO2f4O2!sW$3!vQ&!t^$51d!su$5!su$J!x@+!v5+!u[/f0!uV=!th,4!|C$!sa%H!{4%OO!uV+OQ1OO3eQ!{,$92!{V%O6!uo$>Q1NO2g02:\f7f4Q1NO3O6Q!{H$<GS1P!sT,Eg02=m!s6'!}g20Q1=f5f2O2S1QO2S1R!}_'10211!}_,!z$-4!tP$G!xg-G!x=$!s-&D!s-$f0f4!wM%Q!zQB4Q1<f6!y2,6!y2%!s,$Df6!sq,f5!sp5S1Sf2O2!vE$!y2/GQ1G!{6&!u^'>O2!us/R!#4@90Q1QQ1QO3ei261bn0112601020100pB2126i271E!s1$7!#4\-Q1;!uL,2!|5&4f1O2S1T!vL-T!vL&T!vL&T!uY$2!|8&f3f0O2S1U!vU7U!#3}9!tI4f4!vo,4!vo%!s,$Df4!t<,f3!~g7!#3{10O2O3!|P-!t=%8!t=,3Q1<f5!t=,5!t=%!s,$Df5!t=$3!t=$4!t=64!t=1S1Vf1!}420g02?RS1Wf0g00PaS1XQ1Bf0O1!{9$2S1Yi281s!wX$8!ts-:Q1Sf5!vQ30Q1Y!sQ%!yP%!~3'!#6V1WQ1=f1!#8_$ZQ!tA$Q1Z!tB'!t4$Wf1!s?%f1!s>'!sV%[!z9+!vU+Wf2!sk'=f2!~J%\O1S1]!#5I$^!#3}5!s]$3!t1&3O1f6!t1$!sV$_!u/,!#5t&2!#5t/!sc+f0!s^,Q!s^+0!#4%,!tj+f2O1f5!sS$!to$`!#4;+`Q1`!|t$]Q1P!u7%O6!vD$\Q1^O2g02A4S1af2f4Q1^O3!#3q0!u~-0!u~,0!#4#$bO1S1c!vY%dO2f2!u~2[!ub50!ub51!ub%!wM+!s^,!ub1!tN&!yV$3!sS$!tS$e!ub,eQ1e!ub$cQ1P!ts%!ub&bQ1dO2Q1af!|u$dO3O6!#3N-112001i291w!tH$9Q1VO1!|C:Q1Q!~t-Q!~t&Q!~t&Q!|G,Q1T!~k7T!}`46!#4C-g02B[S1fQ1Uf2f1O3!uv$ff3!s4%!~7%ei2:1g!tz$:i2;:stored_len!s:$;!s+$2i2<1x!s1$<o").
Qed.
Lemma gzsw_tr_stored_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_stored_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_stored_block s buf stored_len last) g.
Proof. intros. rewrite !gzsw2_tsb_split, gzsw2_tsb1_gz. apply gzsw2_tsb2_gz. Qed.
#[export] Hint Rewrite gzsw_tr_stored_block : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): tr_flush_block *)
(*     (        ): the brute form (zeta, then gzbrute) cost 27.5 s cold: once the 4-tuple match reduces, the whole
   build_bl_tree (build_tree ..) term stands for s at every use of the second half. Instead each stretch of Trees.v's text
   is a local stage (the next stage named in it), each stage commutes with set_gzhead by gzsolve3, and the 4-tuple is
   destructed into variables between the stages. The lemma's statement is unchanged. *)
(* Trees.v l.623-626: the data type and the two trees *)
Local Definition gzsw2_tfb1p (s : deflate_state) : deflate_state :=
  let s := if Z.eqb (cs_data_type (ds_strm s)) Z_UNKNOWN
           then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s in
  let s := build_tree s TL in
  build_tree s TD.
(* Trees.v l.627-633: the bit-length tree and the three lengths *)
Local Definition gzsw2_tfb1q (s : deflate_state) : deflate_state * Z * Z * Z :=
  let '(s, max_blindex) := build_bl_tree s in
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len s + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len s + 3 + 7)) 3 in
  let opt_lenb := if Z.leb static_lenb opt_lenb || Z.eqb (ds_strategy s) Z_FIXED
                  then static_lenb else opt_lenb in
  (s, opt_lenb, static_lenb, max_blindex).
(* Trees.v l.620-636: the 4-tuple *)
Local Definition gzsw2_tfb1 (s : deflate_state) (stored_len : Z) : deflate_state * Z * Z * Z :=
  if Z.ltb 0 (ds_level s) then gzsw2_tfb1q (gzsw2_tfb1p s)
  else (s, wrap64 (stored_len + 5), wrap64 (stored_len + 5), 0).
(* Trees.v l.644-646: the dynamic-trees branch *)
Local Definition gzsw2_tfb2d (s : deflate_state) (max_blindex last : Z) : deflate_state :=
  let s := send_bits s (Z.shiftl DYN_TREES 1 + last) 3 in
  let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (max_blindex + 1) in
  compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s).
(* Trees.v l.638-646: the block choice *)
Local Definition gzsw2_tfb2a (s : deflate_state) (opt_lenb static_lenb max_blindex : Z) (buf : option Z)
    (stored_len last : Z) : deflate_state :=
  if Z.leb (wrap64 (stored_len + 4)) opt_lenb && (match buf with Some _ => true | None => false end)
  then tr_stored_block s buf stored_len last
  else if Z.eqb static_lenb opt_lenb then
    let s := send_bits s (Z.shiftl STATIC_TREES 1 + last) 3 in
    compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
  else gzsw2_tfb2d s max_blindex last.
(* Trees.v l.637-648: the second stage *)
Local Definition gzsw2_tfb2 (s : deflate_state) (opt_lenb static_lenb max_blindex : Z) (buf : option Z)
    (stored_len last : Z) : deflate_state :=
  let s := gzsw2_tfb2a s opt_lenb static_lenb max_blindex buf stored_len last in
  let s := init_block s in
  if negb (Z.eqb last 0) then bi_windup s else s.
Lemma gzsw2_tfb_split : forall s buf stored_len last,
  tr_flush_block s buf stored_len last
  = let '(s', opt_lenb, static_lenb, max_blindex) := gzsw2_tfb1 s stored_len in
    gzsw2_tfb2 s' opt_lenb static_lenb max_blindex buf stored_len last.
Proof.
  intros. cbv beta delta [tr_flush_block gzsw2_tfb1 gzsw2_tfb1p gzsw2_tfb1q gzsw2_tfb2 gzsw2_tfb2a gzsw2_tfb2d].
  reflexivity.
Qed.
Lemma gzsw2_tfb1p_gz : forall s g, gzsw2_tfb1p (set_gzhead s g) = set_gzhead (gzsw2_tfb1p s) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##;Ep%1p'2g0000S10g002jS11g003HS12g02D<S13g02EZS14f1O1Q13g005HS15g005bS16g006`S17g02G8S18f0O1g02H[S19O2Q17Q18Q14f2O!sf$9O2S1:O3i201cpB0120g007[S1;Q16!sU,1!sU-<O2Q15!sE$<Q1<O3eQ14g0085S1=f1f0O2S1>O1S1?g02J5S1@!s<%O6!s^'!s}%?!sy+A!sn$Q12!sD$:!s+$5Q10!s/$0f0g02KXS1BQ1=f3f2O2S1Cg02M7S1DQ14Q1CO1S1Eg02N\S1F!s6&GO!sP$HQ1Cn010!s#$20000Q1=!t$%!uW,3!uW+Q1Bf3Q!s~$f3O1Q1F!sC$!sq$If3!sp1S1Jf2O2O3i211b!v_$1!u7'!u:2Q!u5%4f3O2S1K!t0%Q1KO1S1LQ1F!s1$O2O2Q1K!t}:!sk$f4!tk&4!tk%4!tk'Mf4!s^1f3O2O3f0!vv$!u?'!s0$!tf%BQ!tU&L!wd$2!t6$M!tn%NO3i221z!uI$2!sh$!tV%!v;'E!v7+S1OO2f!sf$0!t%%f0Q!sg%31d!sg$!xI%3!vq+3!tQ'=!uG'f0!uB-f3O2!sh$!zP%Q1;!sS'I!xk%P!zA&0Q1PQ1P!zA$EQ1@!y3%O6!uR$CQ1OO2g02P<f3f2Q1OO3O6Q1Gg02Q`!sQ,!sn%H!sn'!t:%C!t0,CQ1CO3en01121!vz$100pB2!xY$!yV&Q1=f2f!v'$QO1S1R!{A+Sf0O6i241E!sY$4!y'/Q1A!tx$>!vp$?!xs$>!xs'>!zr<<Q1Bf1!xt&!zu$F!}W$2O2f1!xq20O2!|g&!sh/:Q1Bf2!sh&2!sh%2!sh&2!{H3Tf1!xJ20g02SLS1Uf0g00MFS1VO2S1W!sK$!s;$1_fS1XO2S1Yi251s!ur$5S1Z!s/%!tY$J!sU$!s8&!|T%!yC'0!u$-W!xa%[!tP0=Q1Uf1Q!tF%\!zq%]!sf,!x2%[!x2,[Q1[!xL$UQ1=f0!zl%!sc$^g02TfS1_f0Q1Vf2!y:%!s\%^!s\$!tZ']!uz1Q1Y!uC-Uf!sw%!s?/f4!uJ;Yf4O2S1`!uJ8XO2f5!s`/!uD%`!uD,`Q1`!uD/4O2!s]$Q!u<%Xf4O3O6i262w0!sk$6Q1\O1!sV&1!|m%VO2f0O6!zT%i271w!sQ$7Q1TO1!y?'S!z^$Q!y@$R!z^$Q!z^'Q!z$46!{H/g02VLS1a!{8$!uS$af1O!#8V$3ei281g!t>$8!s+$5o").
Qed.
Lemma gzsw2_tfb1q_gz : forall s g,
  gzsw2_tfb1q (set_gzhead s g) = let '(x, a, b, c) := gzsw2_tfb1q s in (set_gzhead x g, a, b, c).
Proof. intros; cbv beta iota delta [gzsw2_tfb1q]; gzsolve3 g. Qed.
Lemma gzsw2_tfb1_gz : forall s stored_len g,
  gzsw2_tfb1 (set_gzhead s g) stored_len
  = let '(x, a, b, c) := gzsw2_tfb1 s stored_len in (set_gzhead x g, a, b, c).
Proof.
  intros. cbv beta delta [gzsw2_tfb1]. change (ds_level (set_gzhead s g)) with (ds_level s).
  destruct (0 <? ds_level s); [rewrite gzsw2_tfb1p_gz, gzsw2_tfb1q_gz; reflexivity| reflexivity].
Qed.
Lemma gzsw2_tfb2d_gz : forall x c last g,
  gzsw2_tfb2d (set_gzhead x g) c last = set_gzhead (gzsw2_tfb2d x c last) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##<sp%1p'2g0000S10g002jS11Q!s%$g003HS12Q!s?$85S13g01KdS14f3g00PaS15g01f8g02Wng00IGS16g00JJS17O1O2S18f!s,$9Q!s?$IeQ!s?$1S1:O3f0O2S1;!t-%5HS1<Q10f0Q13Q14f4Q15Q18f2O2S1=Q1:O3S1>!su%?O3i201dpB0120g007[S1@Q10Q1;O2Q!so$Q1;Q1;O3eQ14Q13f!t=&AQ19!ss&Bg01[Ef3!s8%f0O4O6!sb'B!sb$Q!ut$Q1?!s+$!tm'0g01dZS1Cf0Q15g02YNS1Df0O1Q16Q!up'E!sB%[2S1F!sB3GQ15f5!s8/HO4!u~%CMS1If0g00V]S1Jf0O1g02\VS1K!s2%0^_S1L!s>&^<S1Mf0O1O5S1Ni211spB2121S1O!s/%!vl&5!vl&3O2!ut$!uG$!sI&f2O2O3!vj%!s>$!uk%3Q!uX&Q1DQ13f0!wQ%PO1S1Q!u2/R!sJ$FQ!sA%S!sA/TQ15f4!s8/UO4f2O2!vo0!t8$1!t8%f1!vI/!t$%!s:1S1VQ1HO4S1Wf3O2S1X!u3,2!zy$!w6&1!x;'!t-/Q13f1!s^%Y!s|1ZQ15f0!s8/[!t6$!vR%XO3i221z!t8$2!t8'D!t8:[Q!ts&!sc+!s^'@!vz0EQ1GQ!v2'S1\!z{,\Q1\!z{$Qg02_b!wD%O6Q1Sg02aK!s6,CQ1PQ1RQ1T!so$S1]g02c4f0!s;+f2O5!{@,]!t#$!xS'X!{@1Q1N!yM-Cf!wG%Df2!w[6!s:3f6!s5,!{4$!ss+f4!yw;If0Q1J!yt%4O2S1^O1S1_Q1KQ!s1%`Q1L!s1&aQ1M!s1&bO5f4!y[5If1Q1J!yD%K!s,%L!s,%Mf1O1O5f5O2S1c!yF-g001VS1dQ!|U%Q1d!x9-!sv%!yH%!s`$eO1S1f!tl$!s1$g!tl$eO1f0!t'%Q1cO3i231a!t0$!w,%dQ!}f%!t'6fQ1gf0!tn0Q!tn+!sd+K!sd;f0!uX7!sh6J!sh8f0!vF>!sl0!zt+N!wm%h!zg,hQ1h!zg$_g00Ya!x7%O6Q1`g02d^!s6,ag00n6!s6,bg02fI!s6,IQ1^Q1_Q1`Q1aQ1bO5g02h!{/$!s;,f4O6O6i242w0!tk$4Q1WO1!{m$YQ!}z$Q1FQ!~:1!}@%0O6i251E!zR$5i261w!sh$6Q1>O1!#8t%4f!sV$!#9f$f0O6!sT%!uc%g02i^S1iQ1Af2f1O3!v1$if3!s4%f0O2O3ei271g!t$$7i284last!s4$8i291c!s1$9i2:1x!s1$:o").
Qed.
Lemma gzsw2_tfb2a_gz : forall x a b c buf stored_len last g,
  gzsw2_tfb2a (set_gzhead x g) a b c buf stored_len last = set_gzhead (gzsw2_tfb2a x a b c buf stored_len last) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##KAp%1p'2g0000S10g002jS11Q!s%$g00EkS12Q11O!s9&!s<%3HS13Q!sU$85S14g02i^S15f7f4f1O3f0O2!sE%5HS16!s1&bS17!s1%JoS18g00HjS19g02k@S1:g00PaS1;f3g00IGS1<g01M=S1=Q1=g00JJS1>O1O1O1S1?O2O1f7O2S1@Q!tp$Q17f4g02lWS1Ag02m7S1Bi203bufi211zn10112000021012100O2S1Cg02mWS1DQ14f8f1O2S1Ef4f3f2O4Q!u#'6`S1Ff6!t?%Gg01KdS1HQ1EQ1;g01f8g02o6Q1<Q!tq$2S1If2O2S1JQ1<g00Ie!s?%1S1KO!vX&CMS1Lf0g030YS1Mg032?S1Ng033eS1Og035KS1PO5S1Qi221spB2122f0n010!s#$!uC$!s41Q1!u'&Q1CQ1Df8!uA1Q1GQ1Hf8Q1JQ!tX&Q1Q!t#%Q15f8f5f2O3!t0?f1O2O3i231dpB0123!wE'6!t1$8Q!wW/0Q1AQ1B!wA9RQ1RO3f3!yj%7[S1S!si'9Q1:Q1;f4Q!xX&8O2Q1AO2O2!tC$1f0O1Q!sV52!sV'6O2S1TQ1BO2O2i241o!tR%4!tR-!u%-T!u%,3!u%?UQ1UO3!vz$7!s%$6!v`$7Q10f0Q!y[%:f3O2S1Vf6f5f4!w@,Ff8f9O2S1WQ1HQ1VQ1;Q1If4O2S1X!wT64Q15f:f7f4O3S1Yf3O2!xhH!tW$f:!tM3WQ1Hf:Q!t98Y!x_@3O2O3f0!xV-!ua%Vf0!t1'4!tA%!s6&!sX&5!sU$!t9%!sG$;g00NfS1ZQ11f!vn$[f6f5O4!u{%\!sP$6!u9&!sX$<Q!sS%1O2f7f6O4f5O2O3!z7'S!sX$\O2!td'\Q1\O3e!wP&;!s~%]Q!t6'g0371S1^f;!s9&f4O5O6!yi/!t}-9g00GiS1_Q11O1f4f3O4!~4%`!tx5:Q!sN'!uy-!tv1`!tv,`Q1`!tv,9!s|%aQ!t90Q1^f9!s9/f2O5O6!{-/11210!wY/af5!sc'!u9%!s6'f2O2!t?$!}b/WQ1W!wn+!|Z%Ff9f:!|u9Ff7f8O2S1bO2!|[=bQ1bO3!t&$!|07HQ14f<f5O2!{e&!}_$c!zR$S1d!{h6<f9f6O3S1ef5O2S1f!{]>Hf<Q!ss+g!ss1e!{<25!{<7d!su$g!t8%hO3f7!{&1Hf=!u-&7O2S1i!t9&j!u=%k!y,3Hf>!sU&8O2!sR$f7!y-5k!y-,kQ1k!wm$!vF$=f6O2Q!t4&g01[ES1lf=!s8%f6O4!zy:Hf;!tE&!u>$m!tt&n!{u%o!tt0h!t\3o!t\,oQ1o!t\']Q!sn+pQ1lf;!s6%f4O4!zR?p!si$!tj'h!tI0!xY2j!s8/f6!vF/!wl2LQ14f1f7O2Q1MQ1NQ1OQ1PO5!sm$Lf1!s<1!wq%qO3f9!x;1Lf!sf2!{E%r!x43Lf3!sN29!x35r!vU,rQ1r!vU$!tv$2!xj%!sf/g02h4S1s!tN1f8O6!x?:Q!yv%t!th0q!tQ3t!tQ,tQ1t!tQ,0!y^%!vI1sf0!tL06O6!x77i251w!t6$5Q1gO1Q1df0O6i261E!wq$6!xY-!x@2n!x@04!#4020Q1fQ1f!|t+S!ue'5f=f:f7O3!xt$!#492!sJ';f8f5O3!{;%u!#4B;0Q1uQ1uO3ei271bn0112701020!uT$82b0!to$8!uD1!#;{$b!{b$a!|\&3O2S1v!#=A:9f6f3O3S1wf2!#=A2!#4T'!sy%f9Q!sn8w!#4R1!#7[$!u%1!t{15Q14f7!#<;$x!#HK$g038\!#HX$f0O4O!uI&g03:AS1yQ1x!#;@$f3f2f1O7!tj$yf7!s<1f0!tJ$i291g!wG$9i2:4last!s4$:i2;:stored_len!s:$;!s+$0i2<1c!s1$<!s+$7i2=1a!s1$=i2>1x!s1$>o").
Qed.
Lemma gzsw2_tfb2_gz : forall x a b c buf stored_len last g,
  gzsw2_tfb2 (set_gzhead x g) a b c buf stored_len last = set_gzhead (gzsw2_tfb2 x a b c buf stored_len last) g.
Proof.
  intros. cbv beta delta [gzsw2_tfb2]. rewrite gzsw2_tfb2a_gz. cbv zeta.
  gzpush0. destruct (negb (last =? 0)); gzpush0; reflexivity.
Qed.
(** a 4-tuple match over an if: in stages (above) *)
Lemma gzsw_tr_flush_block : forall (s : deflate_state) (buf : option Z) (stored_len : Z) (last : Z) (g : Z),
  tr_flush_block (set_gzhead s g) buf stored_len last = set_gzhead (tr_flush_block s buf stored_len last) g.
Proof.
  intros. rewrite !gzsw2_tfb_split, gzsw2_tfb1_gz.
  destruct (gzsw2_tfb1 s stored_len) as [[[x a] b] c]. cbv beta iota. apply gzsw2_tfb2_gz.
Qed.
#[export] Hint Rewrite gzsw_tr_flush_block : gzsw.

Lemma gzsw_flush_block_only : forall (s : deflate_state) (last : Z) (g : Z),
  flush_block_only (set_gzhead s g) last = set_gzhead (flush_block_only s last) g.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##OOp%1p'2g0000S10g002jS11Q11g003HS12!s1$3;cS13f2O!s@&5HS14g005bS15g00HjS16g007=S17f0O2Q16Q17Q13f3O1O2S18O3i201zpB0120g007[S19Q15!sP,2!sP%:O2Q14!s@$:Q1:O3eQ13g0085S1;f2f0O2S1<O1S1=g03=HS1>!s<%O6!s^'!sx%=O2S1?!si$Q12!s?$8!s+$4g00EkS1@Q11O1!s9$!s1%f0g00NfS1A!ul%?2S1BQ13Q1;f4f2O2S1CO1S1D!tx%Eg00GiS1F!sc$n010!s#$20000!s|-!uX,4O1O2Q!t+$Q!t#$!s8$!sr$GQ!sm8S1HO3i211b!vW$1!u9'5!ua$!u76!t+/Q1;f5f3O2S1IO1S1J!tM%!t}B!sj1f5!tp'K!s`9O3f0!v}$1!uF&!s0$!tk-!sr&f0!tL%KO3!xr%Q19!sK,G!xc&!s6+Q1G!xh$DQ1>!wB'L!xP&!sK'E!sK'!so-!tq%!st2F!sC13en01121!u9$100pB2!vy$!wm&Q1;f3f1O2O1S1MO2S1Nf0O6i221E!sQ$2!wC9Q1?!vX-=!w3H!{J$!w4-2!w4%!w1;!w/$!tG68!sk03!sk?S1O!s^,4Q10f0!s6'g02k@S1Pg01IiS1Qg03@IS1RQ1IO1Q1J!v0%S!|&%AkS1TQ1;f6f4O2S1Uf1f0f5O4Q10g03CIS1Vf0Q1R!xg%S1W!s?%DoS1Xf0O1i231s!vn$3S1Y!s/%i24:stored_len!s:$4i253buf!s3$5Q1;Q1H!u7,PQ1QQ1Rf5O1!zk'!ts$Z!v+$Tf6!td-Q!t4'!s~%!sw%f2O2O3i261o!zU$6!t&,@!{0'1Q1SQ1Z!{P%1!{S'Rf6O1!sI-PQ1Qf0!yV&7f5O2S1[!t^%!tv,7!tv%7!tv'\!{t,!|Q'!s|5!s_&f0!sr%\!|P0!sJ-!s`$!sg$!t'%]!{m&1Q1]Q1]!#6H$Q1UO1Q1>!w~%O6Q1R!s9$g03FPS1^!s>'!t1%f0O!ug-4!ug8!y-$!v>$!uA34!uA85!uA,Z!uA;!s`$!#6/%O1S1_!uA,_Q1_!~y'L!u6&CO1S1`Q1^!#31$O6n1011260002111200!tT2`Q1D!tQ%_!|d&1Q!yK&!{z'1Q1TQ1[f3f0f6!yW7!zJ$]!sO%f7!sN=!vn$!u^+!yo/0!t1&0f1!sa%;!sq%!s6&f5O2O3f!tk%2!sU$!sG$!~L&!#;P$af2f7O4f6O2S1b!sK$!u8'!sS$9!sS&1O2f3f8O4f7!{X%71d!tb$7!wB$0Q1b!w&&0Q1bQ1b!w&$!~@$8f6O2Q!t8'g03H7S1cf8!s9&f6O5!yF4!tM'6!#44&!}=%!#32$d!tu57!sN+!uq-!tn1d!tn,dQ1d!tn'U!t01Q1c!tC1f4O5!y#<!wH%Uf2!sc'!u'%!s6'!x%%!uG07f3!tq%S1ef5O2!uA0!xi,!wq'f4!vT%!sB/f6!uS/0!y#1VQ1;f1f7O2S1f!{C$f!#6>$g!sy$Vf!}@$!#=&%h!sN%iO3f4!y<'!sF$2!}0,!sz'3f9O2!#Bz$!sn$3Q1R!#B|$f9O2S1j!}v0!ue%Vf2!st&O2S1kf8O2S1l!ui0j!wm3l!wm,lQ1l!wm$!tO$2!se%m!sx+g03IaS1nf2f8!s;'3!~0&mO1Q1^!sZ%!#4;80!uY3f!uS%i!u>6W!|,%o!u00i!u03o!u0,oQ1o!u0,0!se%p!#:l'Q1nf0f6!s6'!u''pO1S1qQ1^!sX%!z4?VQ1pQ1qO2!t7$!ty'i!to00Q!#;p$!yh-k!s<3!v>$!yb;X!yb%9!#5@$;Q1Xf1O!s6$S1rO3f6!#3`0Xf2O1f:O2S1s!tW0!sB$3O1f;!}L5s!vS,sQ1s!vS$!tF$2f:O2O1g03KLS1t!s6&!#3-8!uG$!y5%u!tH0r!t=3u!t=,uQ1u!t=,0!v$$1Q1t!s1&!wC0012000i282w2!sw$8Q1hO1Q1gf0O6!#C\$i292w1!sD$9Q1eO!#8O+!#4A$!sO-:2w0!sO$:Q1ZO1Q1S!sD/;1w!sC$;Q1OO!#C/0N!#C/,M!#C'<!st,!uc%g03M5S1vQ1<f1!}x&vf2f1!~0%O3ei2<1g!tD$<i2=4last!s4$=!s+$3o").
Qed.
#[export] Hint Rewrite gzsw_flush_block_only : gzsw.
Lemma gzsw_flush_block : forall (s : deflate_state) (last : Z) (g : Z),
  flush_block (set_gzhead s g) last = gzP g (flush_block s last).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##9?p%1p'2g0000S10g002jS11Q11g003HS12Q!s<$85S13g03M5S14f2f1O2f0O2S15!sF%5HS16Q10f0Q13Q14f3f2O2S17f1O2S18O3i201dpB0120g007[S19Q10Q15O2Q!sa$Q15Q15O3eQ14Q13f!t/&:!sh%;g03NYf2f1f0O3O6!sZ';!sZ$Q!tv$Q18!s+$6g01Eo!tg%EkS1<g03PES1=O!sq$>f0!u'&bS1?Q1>g006`S1@g03QfS1Ag02EZS1Bf0O1O1g007=S1CO2S1Dg01FOS1E!t6$<Q1=O1f0g00NfS1FQ1=Q1?Q1=g006BS1GQ1@f4Q1CO2O1g03SIS1Hg03TjS1In010!s#$20000O2O4Q!s}5GiS1J!s5$O4!sW1S1Ki211spB2121g01VaS1L!sc+2Q14f4f3O!v6%K!sM%O3O3!wI%!s<$2g02D<S1MQ!ub%Q1M!vu$?Q1@Q1A!s9%CO2!s5%Q1Bf1O1!s:&S1NO3i221c!sw$2Q19!s_$D!x=&?Q1DQ1D!x=$BQ13f0f2O2O1S1Og02J5!s6&6!t?/Q1O!t@+D!xC&?Q1N!s+$6Q1>!s/$!x,$!vH/!yC%4O2S1PQ!wL-Q!wG%5!wG&Q1HQ!w=5S1QO4S1R!sy3PQ!w?+S1S!s\1Q!w/-4!tb%!vA,2!vA+!x>22Q!t9%T!s>5!t8,U!tn23O3i231b!w'$3!v&'!v,D3f5O2S1V!v,66!v,BWO4S1X!sy3V!ts/Y!v,=5!tb9f3Q1W!{H43Q!{C:O3O3f0!xn$>Q1R!s+$!ug%Xf0O3i241p!v0$4!z5$>Q1R!z5&!sU%R!z5$!wk0TO3S1Zg01X;S1[!s@,!w]&!zG&!se%Z!se$!tK%S!tK-Yf0!|N&!tF+S!tF,SQ1S!tF5UO3S1\Q!tA3!un'!tF,SQ1\O3en0112301020101!}m$3!ys+Q13f1f3O!yz,f0O6i251E!sP$5i261w!tp$6Q17O1!#6I%3f1O2f2!sU%!sP%!tE%g03VKS1]Q!#6e$!u2/0Q1]!#87$O3O3ei271g!t$$7i284last!s4$8!s+$1o").
Qed.
#[export] Hint Rewrite gzsw_flush_block : gzsw.
(* MANUAL (zd/gzsw/gen/manual.v): longest_match_body *)
(*     (        ): the brute form cost 12.7 s cold; in two stages as tr_flush_block above. Statement unchanged. *)
(* DeflateLz.v l.267-286: the compare, the 5-tuple *)
Local Definition gzsw2_lmb1 (s : deflate_state) (cur_match best_len nice_match scan_end1 scan_end : Z)
    : deflate_state * Z * Z * Z * bool :=
  let w := ds_window s in
  let scan := ds_strstart s in
  let mtch := cur_match in
  if negb (Z.eqb (arr_get w (mtch + best_len)) scan_end)
     || negb (Z.eqb (arr_get w (mtch + best_len - 1)) scan_end1)
     || negb (Z.eqb (arr_get w mtch) (arr_get w scan))
     || negb (Z.eqb (arr_get w (mtch + 1)) (arr_get w (scan + 1)))
  then (s, best_len, scan_end1, scan_end, false)
  else
    let strend := scan + MAX_MATCH in
    let scan' := lm_cmp_loop 33%nat w (scan + 2) (mtch + 2) strend in
    let len := MAX_MATCH - (strend - scan') in
    if Z.ltb best_len len then
      let s := set_match_start s cur_match in
      let best_len := len in
      if Z.leb nice_match len then (s, best_len, scan_end1, scan_end, true)
      else (s, best_len, arr_get w (scan + best_len - 1), arr_get w (scan + best_len), false)
    else (s, best_len, scan_end1, scan_end, false).
(* DeflateLz.v l.287-296: the chain step, the 7-tuple *)
Local Definition gzsw2_lmb2 (s : deflate_state) (best_len scan_end1 scan_end : Z) (brk : bool)
    (cur_match chain_length limit : Z) : deflate_state * Z * Z * Z * Z * Z * bool :=
  if brk then (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
  else
    let cur_match := arr_get (ds_prev s) (Z.land cur_match (ds_w_mask s)) in
    if Z.ltb limit cur_match then
      let chain_length := wrap32 (chain_length - 1) in
      if negb (Z.eqb chain_length 0)
      then (s, best_len, scan_end1, scan_end, cur_match, chain_length, true)
      else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
    else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false).
Lemma gzsw2_lmb_split : forall s cur_match chain_length best_len nice_match limit scan_end1 scan_end,
  longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end
  = let '(s', best_len', scan_end1', scan_end', brk) := gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end in
    gzsw2_lmb2 s' best_len' scan_end1' scan_end' brk cur_match chain_length limit.
Proof. intros. cbv beta zeta delta [longest_match_body gzsw2_lmb1 gzsw2_lmb2]. reflexivity. Qed.
Lemma gzsw2_lmb1_gz : forall s cur_match best_len nice_match scan_end1 scan_end g,
  gzsw2_lmb1 (set_gzhead s g) cur_match best_len nice_match scan_end1 scan_end
  = let '(x, a, b, c, d) := gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end in (set_gzhead x g, a, b, c, d).
Proof. intros; cbv beta iota delta [gzsw2_lmb1]; gzsolve3 g. Qed.
Lemma gzsw2_lmb2_gz : forall x best_len scan_end1 scan_end brk cur_match chain_length limit g,
  gzsw2_lmb2 (set_gzhead x g) best_len scan_end1 scan_end brk cur_match chain_length limit
  = let '(y, a, b, c, d, e, f) := gzsw2_lmb2 x best_len scan_end1 scan_end brk cur_match chain_length limit in
    (set_gzhead y g, a, b, c, d, e, f).
Proof. intros; cbv beta iota delta [gzsw2_lmb2]; gzsolve3 g. Qed.
(** a 7-tuple match over an if: in stages (above) *)
Lemma gzsw_longest_match_body : forall (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  longest_match_body (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = let '(x, y1, y2, y3, y4, y5, y6) := (longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end) in (set_gzhead x g, y1, y2, y3, y4, y5, y6).
Proof.
  intros. rewrite !gzsw2_lmb_split, gzsw2_lmb1_gz.
  destruct (gzsw2_lmb1 s cur_match best_len nice_match scan_end1 scan_end) as [[[[x a] b] c] d]. cbv beta iota.
  rewrite gzsw2_lmb2_gz.
  destruct (gzsw2_lmb2 x a b c d cur_match chain_length limit) as [[[[[[y a'] b'] c'] d'] e'] f']. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_longest_match_body : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): lm_proj *)
(** longest_match's loop variables (lm_vars = deflate_state * Z^5): set_gzhead on the state component *)
Definition gzL (g : Z) (x : lm_vars) : lm_vars :=
  let '(s, a, b, c, d, e) := x in (set_gzhead s g, a, b, c, d, e).
Lemma gzsw_lm_lit : forall s a b c d e g, (set_gzhead s g, a, b, c, d, e) = gzL g (s, a, b, c, d, e).
Proof. reflexivity. Qed.
Lemma gzsw_lm_proj : forall (x : lm_vars) (g : Z), lm_proj (gzL g x) = gzP g (lm_proj x).
Proof. intros [[[[[s a] b] c] d] e] g. reflexivity. Qed.
#[export] Hint Rewrite gzsw_lm_proj : gzsw.
(* lm_step / lm_bin need longest_match_body's lemma (generated just before lm_proj, bottom-up) *)
Lemma gzsw_lm_step : forall nm lim (x : lm_vars) (g : Z),
  lm_step nm lim (gzL g x) = let '(y, c) := lm_step nm lim x in (gzL g y, c).
Proof.
  intros nm lim [[[[[s a] b] c] d] e] g. cbv beta iota delta [lm_step gzL].
  rewrite gzsw_longest_match_body.
  destruct (longest_match_body s a b c nm lim d e) as [[[[[[s' b'] d'] e'] a'] b''] k]. reflexivity.
Qed.
Lemma gzsw_lm_bin : forall p nm lim (x : lm_vars) (g : Z),
  lm_bin p nm lim (gzL g x) = let '(y, c) := lm_bin p nm lim x in (gzL g y, c).
Proof.
  induction p as [p IH | p IH |]; intros nm lim x g; cbn [lm_bin].
  - (* xI: one step, then two halves *)
    rewrite gzsw_lm_step. destruct (lm_step nm lim x) as [y c]. cbv beta iota.
    destruct c; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim y) as [z c2]. cbv beta iota.
    destruct c2; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim z) as [w c3]. reflexivity.
  - (* xO: two halves *)
    rewrite IH. destruct (lm_bin p nm lim x) as [y c]. cbv beta iota.
    destruct c; [| reflexivity].
    rewrite IH. destruct (lm_bin p nm lim y) as [y2 c2]. reflexivity.
  - apply gzsw_lm_step.
Qed.
#[export] Hint Rewrite gzsw_lm_lit gzsw_lm_step gzsw_lm_bin : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): longest_match_loop *)
Lemma gzsw_longest_match_loop : forall (fuel : nat) (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  longest_match_loop fuel (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = gzP g (longest_match_loop fuel s cur_match chain_length best_len nice_match limit scan_end1 scan_end).
Proof. induction fuel as [|fuel IH]; intros s cur_match chain_length best_len nice_match limit scan_end1 scan_end g;
    cbv beta iota delta [longest_match_loop]; fold longest_match_loop;
    [ reflexivity
    | rewrite gzsw_longest_match_body;
      match goal with |- context [longest_match_body ?a ?b ?c ?d ?e ?f ?h ?i] =>
        destruct (longest_match_body a b c d e f h i) as [[[[[[s' bl] e1] e2] cm] cl] k] end;
      cbv beta iota; destruct k; [apply IH | reflexivity] ]. Qed.
#[export] Hint Rewrite gzsw_longest_match_loop : gzsw.

(* MANUAL (zd/gzsw/gen/manual.v): lm_trips *)
Lemma gzsw_lm_trips : forall (chain_length0 : Z) (s : deflate_state) (cur_match : Z) (chain_length : Z) (best_len : Z) (nice_match : Z) (limit : Z) (scan_end1 : Z) (scan_end : Z) (g : Z),
  lm_trips chain_length0 (set_gzhead s g) cur_match chain_length best_len nice_match limit scan_end1 scan_end = gzP g (lm_trips chain_length0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end).
Proof. intros; cbv beta iota delta [lm_trips]; destruct (chain_length0 =? 0);
  [ rewrite gzsw_lm_lit, gzsw_lm_bin;
    match goal with |- context [lm_bin ?p ?a ?b ?x] => destruct (lm_bin p a b x) as [y c] end;
    cbv beta iota; apply gzsw_lm_proj
  | apply gzsw_longest_match_loop ]. Qed.
#[export] Hint Rewrite gzsw_lm_trips : gzsw.

Lemma gzsw_longest_match : forall (s : deflate_state) (cur_match : Z) (g : Z),
  longest_match (set_gzhead s g) cur_match = gzP g (longest_match s cur_match).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "#$7,p%1p%2p'2g0000S10g002jS11Q11g003HS12!s1$3WkS13f2O!s@&5HS14Q11f0Q13f3O1O3i201zpB0120g007[S15Q11Q!s\%O2Q!sV$!s5&!s<'3eQ13g0085S16f2f0O2S17O1S18g03YU!s9%O6!sc'8!s_+Q!tg$!tK&!s0$4g01EoS19Q10Q11O2S1:f0!u4%@IS1;Q16f5f3O2O1S1<!s?%[DS1=Q16f6f4!s?%>!s?%\iS1?Q16f7f5O2S1@!up&1IiS1Ag03^MS1BQ16f8f6O2S1CO1g03_mS1DO!vR%05bS1E!s\%D5S1Ff0Q!tT%9f7O2S1GO1S1HO2Q1AQ1Hf0O2g03aQS1In010!s#$2000!u:%27RS1JQ16f:f8O2S1KO1g001VS1Lg03bkS1M!wW&Ag00PaS1Nf5f4O2g00IGS1Og00JJS1PO1O2O3S1Q!vU$!s[$1Q1Nf6f5!s?%R!s?$!u0%0HjS1Sg03dCS1TQ16f=f;O2S1UO1Q1=Q1UO1!t1$Q>S1Vf8Q1Og01M=Q!t6$1S1WO2S1Xf8!uI4!t0%Q1Fg03egS1YQ16f>f<O2S1ZO1S1[f6O2Q1[f6!sb6!xT&Q1:g03gJS1\f1Q16f?f=O2S1]f>f1f8f0f5f3f2O9!t<$:Q1Sf0Q1Yf1O!y7$^g01FOS1_!st%f1f0O4S1`Q!s8,!sT'4!tS1S1ai211xi221si238best_lenn2001121000120122123i24:nice_matchpB2124i25<chain_lengt!s<%5i268scan_end!s8$6i279!s8'1!s9$7i281w!s1$8i295limit!s5$9i2:8max_dis!s8%:!t;%!s+$3i2;4scan!s4$;!t?%g01VaS1bQ11f2Q13f4!|]&;f5!s0&=f6!s0&?f7!s0&AQ1Bf8O1Q!{T&!x;+!{J$f9!~P%A!s2&f0O2Q!{<6Q1Jf:O1Q1LQ!zL&!z9,Q1SQ1Tf=!y}$f=!sw%!y^@Q1Yf>O1!yL%!s1&!yP@Q1\f1f?!yA5a!x37!vh-5!wa%!wT%!wO%!wF%!w:5!w2/O3O3!#5w$!tN$!vV%;!w8+!#6N&!w@$!sP,5!sM,!#6D+!s\&!s<%3e!#3^%4f2!#4s$cg03FP!s6&!#6<'c!sW+!tK,5!tK,!#6+$!~3$@O1S1d!s4$?Q1CO1S1e!s4$AQ1BQ1G!xg8f4!xb$f4!x]>Q16f;f9O2S1f!xg@Q1Z!#3g%Z!un%Vf:Q!#3S$gf:!xs@Q1]O1S1h!xw%h!xsGQ16f@f>O2S1if?!x}~!x}%Q!|~%4Q1;!|j+=!|j+?!|g%!|t'9!|t<:!|t-:!|tA;!|tA>!|t%>!sw%!w#Cf?!|t,?!|tJ@!vu~!vu'!|n8!#4l+!|n'!w0$!|n3!sM$!|n,!s\&!s<%3eQ1>g03hf!#>e%!|`+>!sI+!t=,7!|`5?!|A$S1j!s4$!|R%KO1S1k!xH$S1l!w$/f0f5!|X%5!xA8S1m!sO$!|[$<f:O2!xK&!#>>'Q1Nf7!}E%OQ!#>/+n!s]$!#>/+8!#>/&o!tM-!}3%]O1f7!},%;!},&pf;!},BiO1S1q!y0%q!},KAf?O2S1rf@!y6~!}#&6Q1=!|k+?!|h%!|u':!|u&S1s!s;$!w&&f<!v{&!v[%!vH3f?!y=%?!yS%!vBCf@!|H,@!|HJA!v8~23!|B8!#40+!|B'!vK$!|B3!sM$!|B,!s\&!s<%3eQ1eg03jP!#GG$!|B,e!sI+!t=,9!|B5!|4%f!w\+t!vi/f0!#HC$uQ1Af6!|4:v!sR$JQ!#F%$!|-3!td$!|-1w!sW$!|-,!#Hu%xO3S1y!tM-!|1%iO1f8!|1%<!|1&zf<!|1BrO1S1{!tI%{!|1KBf@O2S1|fAf1f:!xwt!|'&8Q1?!{l%!{y';!wC+}!s;$!vo&!#Br$LQ!vN&!v83!{?$!v7$!v,CfA!{t,A!{tJB!u{z!{n8B!v-+!zy%Af0!#<y%}!{r3s!{n,sQ1s!{f$kg03l9!#Nn$!{f,l!sE$!t1'}!t,'!{^'!{H,7!#8S$7!{E:~!sO$JQ1ZO1S20!{H3x!{B02!u=%!{B,!#PS$2!sB$3!tG-!{B%rO1f9!{B%=!{B%24f=!{BB|O1S25!xi$25!#Hw7!{B6CfAO2S26fBf1f;!xEn!{<&:!{2&<O!#A|,!vY&!#A,$LQ!v;%!u}4!zR$9O2Q!urDfB!{Y'!s1&!{/FC!uht!{%25!tp$u!zV&EQ1uQ1uO3Q1Ff1f7O2S27!s=$E!zW'E!yS'f9f3!z1728Q28O3f!{[+Af8f2O2S29!{d+29Q29!{d$!sI%I!{~,IQ1IO3ei2<1bn0112<!t$'!u6$<i2=1E!s1$=!sY'vQ1vO!w^%2!{G$!wz+14Q1Lf0Q1Jf?!#\l$>1a!ut$>!tI$!sR'!tM&!sa,!s<%3eQ20g02=m!#Vq$!}U&LQ20!sI+!tB,?!tB,!}]$!#9B2;!|;%!|~'S2:O3S2;!u-$!}%,<f:O2S2<O3S2=!z&2Q26O1f;!}%%?!}%&>f?!}%B6fDfBO2S2?O1S2@f:O2Q2@!#I57!}26EfCO2S2AfDf1f=f0f7!zH^!|~&>Q1Jf@!|f&!ux$!ub4fC!ua&!uWDfDO1!uJ$!s1'!|fFE!uDh!|Z+>!x\$5!x9,!xb$2!#>x02B!{f,BQ2B!zq&!s\-2Q!xf%C!sO,CQ2C!{B,1Q1TfD!#9d+EQ1Sf0f=O2!vS&EO1f=O2S2D!#9q/E!sE&DO1f<O2S2E!~O+2EQ2E!}A$TQ!y7%Fg03m^!yJ%!{X&!sf$2F!sb%G!sW$!t^$EQ2D!~z6VfB!z[&HfB!wT3!xQ-FO1f>O2Q!sM5S2I!u7&<!t1'!t46C!t4$fC!sb3JQ2J!#40,2H!vn,HQ2H!#4#'f!wX+fBfBO3e!#3w6!}1'A!vy'Kf0O6!#400!uJ$2GQ1Vf@!up&Lf@!up82EQ!sB5!#>$+!sJ%DQ1VfA!sp&MfA!uW3N!xo'!#>N1!~M&GfEO2O1S2O!u$%PQ2O!#:;2S2!#U<$!~P6HfFO2S2RfGf1f@f0f:f6f4!|2H!~>&DQ2I!tf2fG!v^'S!s4+!t`3T!t`7fH!tVV!#C/7YfF!|I0F!|I&2S!|;3F!sS&!{W%U!|;,UQ2U!yU$!w-$FfD!w-%Vg03oGS2W!s9&!|D+FQ2V!sk%X!s`$!|D'S!{66YQ2RO1S2Yf>!|B9!td$H!|B&!s1'!vb3Z!|F,S!|F9!u1$IfGO2S2[O1!#6\4!sO+fI!sE5!|f%!vo'HO!#Oh0!sY$!#Ft2!sM$!#=x+!s\&!s<%3eQ2YQ2W!z3%!#F~'2Y!sG-!}b%>!}b+>f>!}b;2P!}S;X!wP$!}I9U!x]+!}M:!zX&!}#-!zc13Q2[fHf3fAf0f;f7f5!zdB!|6&FQ2Z!su7fI!stP!{T5!#FW&FQ1\f2!|Q$2!|Q/S2\O3S2]!sP$!uM'!sX$G!tO11!tO'S2^O3S2_O3i2?1p!t=$?Q2\!sh$!u5+4!tI,Hf0O3S2`Q2`!yJ%!tk/!#pG%Q16f1fKO2f0O4S2a!t]-f0!uJ&?!xn$:Q2a!xo&:Q2aQ2a!y0$!t8$KQ1`O3g01X;S2!s8%!#qZ$O6!v4%i2@1d!s1$@!s?$2!vi&?!vi$112@12!yX%?!t0']Q2]!t0$\f2Q2R!v^5cg040o!vz5fFO:!{,&:Q2c!sm$!ul&2_!uV+!x`/f0!xK:S2d!vj'!y834fJfIf4fBf2f<f8f6!y8<!y2+?Q2^!ws7!t#/!t;$If!{_$!st8!sI'Q2dO3!xEBLO2S2e!xH%f!up,!uK+M!}5$:Q1S!#v>$2!#G<$g!#vU+2f1O4!s5-!sL'!#vd1O3S2h!yD,!#4J&1!#4J+:!t9-!#S/$!tx-2fMO2S2i!t;0Q2if0!t73Q!t5+!#8x'^!#8j'1^Q1^O3Q2g!#6u,!tG&f0!t@04fOO2S2jf3O4S2k!tC-jQ1Yf4O1O4S2l!#4[2!vT$O!sx4f4f3!vE/4!sj+!vE3!#7b'!wq13fNO2S2mf2O4S2n!wq-k!}<5n!}<,nQ2n!}<,N!tP,3f2O4O3S2oQ!}F%N!s9&6!sa-o!sa$!t[12mQ1Yf3!uv%p!tW-l!tW5p!tW,pQ2p!tW9!su+O3S2q!t\,!s>,6!sk-q!#9M0101i2A2b!~y%A!#9L,!yf+^Q2f!u5-eQ!#~F8!th&LQ1aO3!#>~%2eO1Q2W!|7%O6!sI,`O3!tw&L!#4u/<!s+$>!#4p11!#4p4!#:-/!#7g'!#;_+i2B2w9!st$BQ2TO1Q2Q!sD/C2w8!sD$CQ2NO!#<0'KQ!#Ea4!s]/D2w7!s]$D!#L=%3Q1N!$+7$O3O1!sM'E2w!uF%E!#RU'2:!sG/F2w5!sG$F!#Tf&!#]X$]O1!t=/G2w4!sM$G!to'7!#^G$1O!#W<4!t+,H2w!y_%HQ1}O1Q1t!s{/I2w2!sD$I!#iD&1Q1j!sH/J2w1!sH$J!#s&&1Q1d!sH/K2w0!sH$K!#}<&1Q1<!sH,!sB$8!$5$&1Q13!};%1O2!uX/!z#%g042SS2rQ1!uO&!y/$0Q2rf2!sX$3O3ei2L1g!s}$Li2M9cur!$+r&012M!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_longest_match : gzsw.
Lemma gzsw_sym_buf_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  sym_buf_set (set_gzhead s g) i v = set_gzhead (sym_buf_set s i v) g.
Proof. intros; cbv beta iota delta [sym_buf_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_sym_buf_set : gzsw.
Lemma gzsw_tr_tally_dist : forall (s : deflate_state) (distance : Z) (length : Z) (g : Z),
  tr_tally_dist (set_gzhead s g) distance length = gzP g (tr_tally_dist s distance length).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##fop%1p%2p'2g0000S10g002jS11Q!s%$g007[S12!s1$444S13f1O1O2g005HS14!sM$!s:$!s,&O3!s9$!sX%1jmS15f4O1O2Q!sS&!s5$!s,&!sS$g003HS16Q!tK$85S17g045JS18f7g003fS19Q17f7f4O2S1:O1S1;f0O3f4O2Q10!t$$0f0Q17Q18f8Q19f8O1f1O3S1<f5O2S1=O3i201dpB0120Q16!tZ$9f7O!u`%4!sn$!sf%f0f1O3f5O2Q!s^%11z!s^$!uN%!sN'7!sf&!tX'S1>!u\&0Q1>Q1>O3eQ1;g009VS1?!u5%O6Q18Q1:Q!u8%S1@g046lS1Af7!s:$f4O4O6!sm'@!sm$!t}$0Q1=!uc%g01Eo!vL%5bS1BO2S1Cf0!s8%k1S1Df0g00PaS1EQ19f0O1g00IGS1Fg00JJS1GO1O2O2S1H!sx$8f0!sN,Q>S1If4Q1Fg01M=S1JQ!s%&GO1!s$%S1KO2S1LO3S1M!sh$!sn3f8O3!s?-5g01IiS1Nf8Q1F!sp%2O!yw&fKS1Of1g00MFS1PQ1EQ1Eg03bkS1Q!z7%8SS1Rf;O3g04:7S1SO2!sn,S1T!sW$0KkS1Uf1Q1PQ1TO3!t8-!vk%Of0g01_fS1Vg04;VS1W!zw%EQ1Uf0Q1VQ!s8%!sb4g01FOS1X!sm$B!v|$6`S1Y!vT+4=3S1Zf0!t^%[O4S1\i221spB2122S1]!s/%i234dist!s4$3!s:%!s+;S1^!s/%g01VaS1_Q1Bf6Q18f9Q19f9O1f2!w+&!sO&O3O3!{G'0!yK'7Q1Df0!u[$!|T$0f6O2S1`O1S1a!vd/bO2f6!|_5Df!v@%9!vJ%!v6+2S1cf7O2S1d!tD,!|e'0!|e3!sl%f0!t?/eO2S1ff7O2Q!sj+!|q/H!tx%g!|d,gQ1g!|d$aQ1?!u@%O6Q1DQ1`Q1bO2S1hg01;4S1if0f6Q1bO3!|[,h!sd$!v6'd!u_'!|I%!z|/Q1If5Q!{K%j!{/0!{H-9!{H1Q1Nf9!{C2Q1O!zM&E!s%$Q!s:$Rf<O3Q!{&3k!zE&!sV%k!z}6]!y3-!yQ<S1l!s/%Q!yF%8Q1Df2!x/&2!x/3m!t#$l!yTA!uj%!yQ%8O2S1nO1S1oQ1LO3f8!#7$61!yD+jO3S1pf9O2S1q!y=F8f1f0!s]$f9O2Q!sZ+!y,/M!tT%r!y,,rQ1r!y,$o!y,%8!#6f'nQ!tw&S1sQ1Af0!s6%f8!#6c-s!se$!uh'q!y-3!xh4:O3S1t!xk3:!xkJ=!xk6u!xk0u!xkUS1v!xe0:Q18f2!xb+If6!{5$!zq&v!#35O:O2S1wO1S1x!u&/yO2f:!xl5cf;O2S1z!x[Fff;O2Q!sQ+!~Y1!tD${!xR,{Q1{!xR$x!xR%:!~Y+wQ1yO2S1|Q!~T$:Q1y!~T/|!s_$!uU'z!xL3!xF-;!~05;!xCJ>!xC6}!xC0}!xCOS1~!x=0<Q!}a&~!}aM<O2S20O1S2!zp$f<!}`?f;O3S22f=O2S23!}_Kf;O3f=O2Q!sY+!x2/t!tQ%4!x2+24Q24O3eQ21!x2%<!}^'20Q!tt%S25!}]%21f:f<!}\-25!sc$!uc&23!x63!w{-<!w{/S26!w~>?!w~527!w~/27!w~IS28!wx0>!}7/!#8?$0Q!sJ'!}/J>O2S29O1S2!#3b,S2;O2f>!}/7?O2S2<!}/H?O2Q!sQ+!}/1!tD$=!w{,=Q2=!w{$:!w{%>!}/'29Q2;O2S2>!}/%>Q2;!}/-2>!s_$!ww'<!ww3!wq$=!wq1?!wq>@!wq6@!wq0@!wqCS2A!wk0@!|e&!s='!w^22Q11Q26!v%&1Q26Q26O!#LN$6!#Eo$>TS2Bf2!tM'S2C!w0-OQ17f3fCO2S2D!uH6A!uH6EQ1eO4!wQ$Of3!s~$!s[%U!s4'!u[1S2F!t/%G!x;,!yf&g014`S2H!tm'Q1EQ2C!t;/IO4fBO2S2J!yc/!sq+0!y--O!sl/1U!ui,!t[/!ss%K!yR,JQ2K!yR$HQ17f2!sF%L!so&2IO4g016?S2M!t++2IfBO5O6Q2BQ!sP'O3g04?oS2N!sM'fB!#=V-O!sP+!tk%!s_-!x~02K!zM,G!zM3Of!#Iw&3!#J133!#J15Q1\!~X'O!yk0DQ1Of4!x]6B!x]6!sK%U!sV%2P!t45!t''!#3941Q2B!tp+2O1O3S2Q!z<31fEO2S2R!uQ/!yv,1!uh41!uh;S2S!sq%T!y~4Q2H!tV/!y}$Q!u[/UO4fDO2S2V!y}0T!y}8!sp2!wL-2!tb3!s{%W!z,,VQ2W!z,,0!sF%X!sw-2UO4Q2M!t302UfD!z0+X!t:02N!sP/fD!z32X!ty3!sf3!z;0W!z;,T!z;3\!yX0F!|}&!sp$4!u~+!s8-!zL=!y>5CQ!#Qn&!v3%FO2S2YQ1[O4S2Z!sF$4!sL31fGO2S2[Q1YQ19Q2[O1S2\Q1Z!s1$!wB$0O3i241p!t;$4!#9c&Z!#9c-!sz-!sq%2\f0!u#%!s>1!#JL&Z!#\J$O4S2]!y}0!#:e2!t$3f0!sc-Q!sc/2Q1CQ2Z!y:&CQ2ZQ2ZO3e!uM$YO!#?o%F!#:r$Z!s9$g04AO!s;,!wY'\O3g01X;!s5$f0!v_$O6i252w9!t<$5Q2SO1!y0$R!|g3!s90!{+20O6i261E!x/$6i272w8!sw$7Q2F!sw&D!#8X-!s5+!so5!sj'82w7!sj$8Q2?O1!s='92w6!s=$9Q1cO1Q1D!x\%?O2S2^!t+$9Q2^O!#P5/!s~/:2w5!sg$:Q2!{]$8!sg%=O2S2_!sd$_!#D|$!s\/;2w4!s\$;!tE1;O2S2`!tE'`!tE=<2w!x@%<Q1p!tE-9O2S2a!sd$aO!#P}$!s]/=2w2!s]$=!tF17O2S2b!tF'b!tF=>2w1!sg$>Q1<!tF+8f5O2S2c!sd$c!#bG$!s\/?2w0!s\$?Q15f5O1!wG,@1w!s@$@Q13f2!s@,!z\%g04C5S2d!#>v$0O2f2f!yD$!zB$0Q2df3!s9%O3O3ei2A1g!su$Ai2B6length!s6$Bi2C8distance!s8$C!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_tr_tally_dist : gzsw.
Lemma gzsw_tr_tally_lit : forall (s : deflate_state) (c : Z) (g : Z),
  tr_tally_lit (set_gzhead s g) c = gzP g (tr_tally_lit s c).
Proof. ltac2:(KReplay.run1z (kr_t_DeflateGzSw2 ()) [] "##U[p%1p%2p'2g0000S10g002jS11Q11g007[S12!s1$444S13f1O1O2g005HS14Q11Q!s:%!s,&O3!s]%3HS15Q!ss$85S16g045JS17f4g003fS18Q16f4f2O2S19O1S1:g007=S1;O3f2O2Q10Q14Q10f0Q16Q17f5Q18f5O1Q1;O3S1<f3O2S1=O3i201dpB0120Q15!ta$8f4O1!s0$4!so$!sg%f0!sb$f3O2Q!s_%11z!s_$1Q12!sO,4!sg+!t[&S1>O2!sr'>Q1>O3eQ!u$$9VS1?!u>%O6Q17Q19Q1:!tq&@g046lS1Af4!s;%f2O4O6!so'@!so$!u%$0Q1=!uh%g01Eo!vW%5bS1BO2S1Cf0!s8%k1S1Df0g00PaS1EQ18f0O1g00IGS1Fg00JJS1GO1O!u&$H!sx$7f0!sN&!td&I!s=$!sC3f6O3!s?+g00fKS1J!t9$MFS1Kf8Q1Eg00KkS1Lf0Q1Kf8O3Q1FQ!t>&4!s]$1FOS1M!sn$B!sc$6`S1N!tv+4=3S1Of0O1O2S1PO4S1Qi221spB2122!s+AS1R!s/%g01VaS1SQ1Bf4Q17f6Q18f6!uW&!tK$!sP&O3O3!y/'0!w/'6Q1Df0Q!v]$Q16f0f4O2S1TO1S1U!uH,S1VO2f4!zH5Df1!sc%!{]%!ux+2S1Wf5O2S1X!tD,!zM'0!zM3!sl%f0!t?/YO2S1Zf5O2Q!sj+!zX/H!tx%[!zJ,[Q1[!zJ$UQ1?!u@%O6Q1DQ1TQ1VO2S1\g01;4S1]f0f4Q1VO3!z?,\!sd$!v6'X!u_'!z,%Q!y?;7!y?-Q1J!x{%9!v1$!y0&9!y04Q1Q!xKC^!s/%Q!xF%!v@$2!w-&2!w-3_!sy$^!xSA!u%%!xP%6O2S1`O1S1a!~3%6!#3h61!xC+!|7$bf7O2S1c!x<F7f1!#3c&7O2Q!sZ+!x+/I!tT%d!x+,dQ1d!x+$a!x+%6!#3K'`Q!tw&S1eQ1Af0!s6%f6!#3F-e!se$!uh'c!x,3!x#48O3S1f!x&5:!x&/:!x&OS1g!w|08Q17f2!wy+!}D'g!}DP8O2S1hO1S1i!|'/jO2f8!w|5Wf9O2S1k!wkFZf9O2Q!sQ+!|h1!tD$l!wb,lQ1l!wb$i!wb%8!|h+hQ1jO2S1mQ!|c$8Q1j!|c/m!s_$!uU'k!w\3!wV-9!|W7;!wS/;!wSIS1n!wM0:Q!|0&n!|0M:O2S1oO1S1pf8O3f:!|/?f9O3S1qf;O2S1r!|-Kf9O3f;O2Q!sY+!wI/f!tQ%s!wI,sQ1s!wI$p!wI%:!|,+oQ!tt%S1t!|+&pf8f:!|'/t!sc$!uc'r!wM3!w:0<!w:/<!w:1S1u!w=5S1v!w70<!{^/!|Q%0Q!sJ'!{]J<O2S1wO1S1x!{]/yO2f<!{]7=O2S1z!{]H=O2Q!sQ+!{]1!tD${!w:,{Q1{!w:$x!w:%<!{]+wQ1yO2S1|!{]%<Q1y!{]/|!s_$!uU'z!w63!w0&=!w0/=!{D=S1}!w#0>!{8'}!vr;1g04>TS1~!x4+S20!v#-JQ16f1f?O2S21!tY&YO4!u}$Jf1!tk/1!tk6S22!sb%3!ve,!x8&g014`S24!yb-2!#=m-25O4f>O2S26!x4/2!u9-!wW+u!sO%7!wW+26Q27O3eQ24!y=%!sF$8!t8%25O4g016?!tI'25f>O5O6Q1~Q!sK&O3g04?o!sH&f>!|2/J!sK'!uo%!sY,!w]027!xF+23!xF3Q!wm0@Q1Jf2Q1Kf>!vj&!s3%!xW=!x75CQ!#Do&!ug%@O2S29Q1PO4S2:!sF$4!sL31fAO2S2;Q1NQ18Q2;O1S2<Q1O!s1$O2O4f0O3i231p!t;$3!|='O!|=/!sz-!sq%2<f0!u#%!s>1!#>d&O!#L{$O4S2=!y,0!}?3!t$3f0!sc-Q!sc/2Q1CQ2:!xn&CQ2:Q2:!}G$8Q29O1!}L%@!}L%O!s9$g04AO!s;,!wO'QO3g01X;!s5$f0!v_$O6i242w6!t<$4Q22O1!xt$!{e/!s4'!wz1f0O6i251E!w}$5i262w5!sm$6Q1WO1Q1D!wO%=O2S2!xl%8Q2>!#C@0f0O6!sg'72w4!sg$7Q1qO1Q17!sg%;O2S2?!sd$?!#9`$!s\/82w!vJ%8!tE19O2S2@!tE'@!tE=92w2!sg$9Q1b!tE-7O2S2A!sd$A!#@J%!s]/:2w1!s]$:!tF15O2S2B!tF'B!tF=;2w0!sg$;Q1<!tF+5f3O2S2C!sd$C!tF6<1w!s\$<Q13f2O1O1!s@%!y5%g04DRS2!tZ$2f0O2f1O!}B'0Q2Df!s7$O3O3ei2=1g!sq$=i2>1c!s1$>!s+$2o").
Qed.
#[export] Hint Rewrite gzsw_tr_tally_lit : gzsw.
