(*         (E1b(2) S6.1,           ): the twin lemmas (DRELh) for deflate_core_g's gzip header states (DeflateGz:
   GZIP with the header record, EXTRA / NAME / COMMENT / HCRC). Both twins read the same record [gzh].
   - [GHR]: the single-state facts the header states keep on the first twin (pending inside the buffer, the bit buffer
     below a byte, room for the 12-byte header).
   - [GZE]: the twins agree on [gzindex] in the three states that read it.
   - [hdr_g]: the header states of one call, as deflate_core_g runs them after the zlib header (the tail of
            's f3g_spec); [hdr_g_rel] relates the two twins' runs. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr4 DeflateDeq DeflateDeqSend DeflateDeqCore.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflateDeqGz () := KReplay.lz_vm "##~DI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/f:!t/&Deq5DRELh!uJ,4Init5Logic3and00!sA82eq!s@49Datatypes4prod!txi4Prog3blk!t;<6option!w@v5cstrm!w8t6dcoreq!vv9or00C56Stdlib6ZArith6BinInt1Z2leC!u[s9MIN_MATCH!t%t?ds_match_length!t/t>ds_prev!t-~!u7&start!t-t=!u6'!t3$!t,g6ZIface7arr_len!yDuds_window!t%t7!v'&!t#xhead!z=yending_buf!|Nxdyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!|f{p!t#t8ds_dep!#7wh!#@y-!sH$K!#CE>1!uCt<ds_hash_size!yVxhigh_water!#58~_out!#@#;3ad!#6]t:!tK,!uOxlit_buf!w^x;ds_sym_nex!}/vL_CODES!t#uD!t#z8B!u%'!#K-7not!#3Kwlevel!#L-9x!#INh>!tB&InvHash6hc_inv!yfytr!#E]x9ds_w!#4Nk!#6o,:prev!sM%!zju!v0%m!yh87f_equalK!#QX@1!vixstatus!t%tC!#ED0!#9Fx7ds_wr!#=ju9ds_gz!#HUw9ds_metho!t%u=ds_last_flush!}/zbits!t%zmask!t%t>!#Oj'!zBy8ds_ins_!w6u!#Bj'!w9x!t++!w<x=!#Dv'hift!xCxblock!#X9yB!#YA'availab!#]au<ds_looka!#3mwC!u8$x_chain!#\`zA!t3&lazy!#[\l!t10!#?1%ategy!zdxgood!u2z=ds_nice!t,z:!#I+%en!#L<xopt!#_|w=!#?\%ic!t,x:!}r'e!#:Fxinse!#FUybi!#`$w;!t%%valid!}Wyelf_bl!#9=x!#=S%!t,w;!#iH&!t'{head!t'xB!#H,1!t2j!#kW%4par!#Z=t;set!#Xq{?!t'-_bufK!#xq;1!#NB78eq_transK!#y7:!#N=t8set!#O|$!v+~g_out".
Local Open Scope Z_scope.
(* DeflateDeq makes arr_slice opaque globally; the slice lemma below unfolds it *)
Local Transparent arr_slice.

(* ===================================================================== *)
(** ** The single-state facts and the gzindex agreement *)
(* ===================================================================== *)

(** the first twin during the header states: the pending bytes inside the buffer, a bit buffer below one byte (the
    header states run before any block; deflatePrime leaves fewer than 8 bits), and room for the 12 header bytes *)
Definition GHR (s : deflate_state) : Prop :=
  0 <= ds_pending_out s /\ 0 <= ds_pending s /\ ds_pending_out s + ds_pending s <= ds_pending_buf_size s
  /\ ds_pending_buf_size s = arr_len (ds_pending_buf s) /\ 16 <= ds_pending_buf_size s < 2 ^ 32
  /\ 0 <= ds_bi_valid s < 8 /\ 0 <= cs_avail_out (ds_strm s)
  /\ (ds_pending s = 0 -> ds_pending_out s = 0).

(** the twins agree on [gzindex] where it is read: EXTRA / NAME / COMMENT *)
Definition GZE (s1 s2 : deflate_state) : Prop :=
  ds_status s1 = EXTRA_STATE \/ ds_status s1 = NAME_STATE \/ ds_status s1 = COMMENT_STATE ->
  ds_gzindex s2 = ds_gzindex s1.

(** the post of one header step: the same return code, the twins related, the first twin's facts kept, and its
    hash / window fields ([SF6]) untouched; a step that goes on leaves no partly flushed buffer *)
Definition RQg (hb : Z) (s0 : deflate_state) (r1 r2 : deflate_state * option Z) : Prop :=
  snd r2 = snd r1 /\ DRELh hb (fst r1) (fst r2) /\ GZE (fst r1) (fst r2) /\ GHR (fst r1)
  /\ SF6 (fst r1) = SF6 s0 /\ (snd r1 = None -> ds_pending_out (fst r1) = 0).

(* ===================================================================== *)
(** ** Fields the relation fixes *)
(* ===================================================================== *)

Lemma DRELh_strm : forall hb s1 s2, DRELh hb s1 s2 -> ds_strm s2 = ds_strm s1.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateDeqGz ()) [] "#1R]p%1p%2p%3p'2g0000S10g000NS11Q11g001of2f1f0O3g003DS12g003_S13g0049S14Q!s%~!s%J0Q10O2S15!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Zg004YS1[O2S1\g005fS1]Q1[O1O2S1^Q!s3-_!s3/`!s3/ag006HS1bO2S1cg007aS1df1O1Q1df2O1O3Q!yE$97S1eg009QS1fg009mS1gg00;HS1h!sO$2Q1fQ!s:$<iS1i!s:%S1jO2Q13Q!zR$>IS1kf2O1Q1kf3O1O3pB1000Q12Q1j!sM+?iS1l!sM%l!sM4!st,AHS1m!s1%B[S1nf1!tT%m!yc$n!tO%!u6$!sY%Q!sT'D6S1o!sT1o!sT=EOS1p!sT1p!sT=FhS1q!sT1q!sT=HHS1r!sT1r!sT=IiS1s!sT1s!sT=KJS1t!sT1t!sT=LkS1u!sT1u!sT=NLS1v!sT1v!sT=OkS1w!sT1w!sT=QJS1x!sT1x!sT=RgS1y!sT1y!sT,!sQ0T@S1z!sQ1z!sQ'O2!s$9!{c%UZS1{g00VoS1|g00WMS1}!z_%p!s,'1O1O4!tn${Q!sK$XkS1~!sD%n!s,'!sK-g00ZJS20f2O1g00[jS21Q!s5+\GS22!tk%!yW&Q!ym&!se,]cS23!sA$21Q!s0%g00_CS24!s`?!tl%``S25!z+&Q!zB&!sG0b9S26!yI&Q!y_&!sG0cRS27!xf&Q!x|&4g00dlS28!}[+eES29!sI%|O3!tp$f_S2:Q10p-0!~6'!s2/2g00g9S2;f0Q21g00hSS2<f4O1f5O2S2=g00j0S2>f4!w@%!s,$o!s,%}f4O1O6g00kKS2?f0Q2=Q!sQ'!sJ&of3O1O5O2i203InspB0120O2!tO%!xt93Q1bg00leS2@!w9%@!#4H$f0!sC$cQ1df3O1Q1d!tP$!zh%e!#5i$Q1hf5O!#5x'Q1i!s5%S2AO!{6+kf5O1Q1kf6!#5G02A!sH'l!sH%l!sH3!{z1Q1n!tP$!#5_,5!|K8!v-&!sO,o!sO<p!sO1p!sO<q!sO1q!sO<r!sO1r!sO<s!sO1s!sO<t!sO1t!sO<u!sO1u!sO<v!sO1v!sO<w!sO1w!sO<x!sO1x!sO<y!sO1y!sO,!sL/z!sL1z!sL'!{%7!{,%!}t&Q1}!yb%p!s,'4!~<0Q1~!s?%n!s,'!sF/20!s<$!#4]$!s0$2!tH%!x_&!xu'!sV+3!sV+!s0&4!sV@1|Q!#4I$!sB$r!sB46!xL&!xb'!sB/7!wn&!x+'4Q!#4:&Q29!s?%|O3O1Q!#40?Q!#4'%Q2<f7O1f8O2S2BQ2>f7!vM%!s,$o!s,%}f7O1O6Q!#3t$!sL,!sE&o!}e$5O2!#3mDg00n>S2CQ1c!x?$cQ14Q1aQ1bQ10f0!s4$!#CD'Q10f1!s9$_!s95^!s95\!s95ZQ1[!s4,Y!tB$!s4'X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s400!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126g00n[S2D!#8e%2D!#8`-2D!#8[-2D!#8V-2D!#8Q-2D!#8L%2D!#8G%2D!#8B%2D!#8=%2D!#88%2D!#83%2D!#8-%2D!#8%%2D!#7|%2D!#7w%2D!#7r%2D!#7m%2D!#7h%2D!#7c%2D!#7^%2D!#7Y%2D!#7T%2D!#7O%2D!#7J%2D!#7E%2D!#7@%2D!#7;%2D!#76%2D!#71%2D!#7+%2D!#7#%2D!#6z%2D!#6u%2D!#6p%2D!#6k%2D!#6f%2D!#6a%2D!#6\%2D!#6W%2D!#6R%2D!#6M%2D!#6H%2D!#6C%2!#8k%g00o;S2Ef5O1g010VS2Ff5!#?t$0!s/'!#Aj$4g012;S2G!s4+3TS2H!s4+4oS2I!s4+6JS2J!sg'>!s=+7iS2K!s4+9DS2L!s4+:_S2M!s4+<?S2N!sg&!#D2$!s=$=YS2O!s4+?7S2P!s4+@US2Q!s4+B4S2R!sg'h!s=+CTS2S!tg'<!s=+E8S2T!sT'i!s=+FVS2U!s4+H;S2V!sb'9!s=+I^S2W!s4+K;S2X!s4+LZS2Y!sY'3!s/'4!sF+N9S2Z!s4+OUS2[!s4+Q1S2\!s4+RPS2]!s4+SlS2^!s4+UGS2_!s4+VbS2`!uB'~!s=+X?S2a!s4+Y\S2b!s4+[;S2c!s4+\XS2d!s4+^5S2e!u0'@!s/'!~6~!~6~!~6~!~6~!~6UQ2Ef6O1Q2Ff6!wv%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2ff1O6!#OI&Ef5O1!wm&O3Q!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~0f1f0!#LK2!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW&!s:63!s:64!s:r5!#MC$Q2fQ2!#B1~!#B1~!#B1~!#B1~!#B1T7!#B1$7!#=o$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&!#f0%4Q2O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2gf2!#B1+Ff6!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3gQ2!#Ag~!#Ag~!#Ag~!#Ag~!#AgT8!#=#$8!#=M$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2hf3!#Ag+0f7O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3hQ2!#AE~!#AE~!#AE~!#AE~!#AET9!#AE$9!#='$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2if4!#AE+2f8O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3iQ2!#@{~!#@{~!#@{~!#@{~!#@{T:!#@{$:!#<a$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2jf5!#@{+Gf9O1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3jQ2!#@Y~!#@Y~!#@Y~!#@Y~!#@YT;!#@Y$;!#<?$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2kf6!#@Y+Hf:O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73kQ2!#@7~!#@7~!#@7~!#@7~!#@7T<!#@7$<!#;u$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2lf7!#@7+If;O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3lQ2!#?m~!#?m~!#?m~!#?m~!#?mT=!#?m$=!#;S$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2mf8!#?m+Jf<O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3mQ2!#?K~!#?K~!#?K~!#?K~!#?KT>!#?K$>!#;1$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2nf9!#?K+>f=O1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3nQ2!#?%~!#?%~!#?%~!#?%~!#?%T?!#?%$?!#:g$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2of:!#?%+Kf>O1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3oQ2!#>_~!#>_~!#>_~!#>_~!#>_T@!#>_$@!#:E$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2pf;!#>_+Lf?O1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3pQ2!#>=~!#>=~!#>=~!#>=~!#>=TA!#>=$A!#9{$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2qf<!#>=+Mf@O1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3qQ2!#=s~!#=s~!#=s~!#=s~!#=sTB!#=s$B!#9Y$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2rf=!#=s+NfAO1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3rQ2!#=Q~!#=Q~!#=Q~!#=Q~!#=QTC!#=Q$C!#97$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2sf>!#=Q'!#@v$!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3sQ2!#=/~!#=/~!#=/~!#=/~!#=/TD!#=/$D!#8m$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2tf?!#SZ+OfCO1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3tQ2!#<e~!#<e~!#<e~!#<e~!#<eTE!#<e$E!#8K$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2uf@!#<e+PfDO1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3uQ2!#<C~!#<C~!#<C~!#<C~!#<CTF!#<C$F!#8%$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2vfA!#<C+QfEO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3vQ2!#;y~!#;y~!#;y~!#;y~!#;yTG!#;y$G!#7_$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2wfB!#;y+RfFO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3wQ2!#;W~!#;W~!#;W~!#;W~!#;WTH!#;W$H!#7=$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2xfC!$9_+hfGO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53xQ2!#;5~!#;5~!#;5~!#;5~!#;5TI!#;5$I!#6s$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2yfD!#Of+SfHO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E!#6w<!s:~!s:~!s:~!s:f!#:k~!#:k3yQ2!#:k~!#:k~!#:k~!#:k~!#:kTJ!#:k$J!#6Q$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2zfE!#:k+<fIO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3zQ2!#:I~!#:I~!#:I~!#:I~!#:ITK!#:I$K!#6/$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2{fF!#:I+TfJO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/0!#6[O!s:~!s:~!s:~!s:>!#:#~!#:#3{Q2!#:#~!#:#~!#:#~!#:#~!#:#TL!#:#$L!#5e$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2|fG!#uF+ifKO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]3|Q2!#9]~!#9]~!#9]~!#9]~!#9]TM!#9]$M!#5C$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2}fH!#L^+UfLO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3}Q2!#9;~!#9;~!#9;~!#9;~!#9;TN!#9;$N!#4y$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S2~fI!#9;+VfMO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q3~Q2!#8q~!#8q~!#8q~!#8q~!#8qTO!#8q$O!#4W$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S30fJ!#8q+9fNO1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s%$!#8O~!#8O23!#3p$!#8O~!#8O~!#8O~!#8O~!#8OQP!#8O$P!#45$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S31fK!#8O+WfOO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3!#7D$!#8,~!#8,~!#8,~!#8,~!#8,QQ!#8,$Q!#3k$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S32fL!#8,+XfPO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c32Q2!#7c~!#7c~!#7c~!#7c~!#7cTR!#7c$R!#3I$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S33fM!#7c+YfQO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A33!~b$!#7A~!#7A~!#7A~!#7A~!#7AQS!#7A$S!#3#$0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S34fN!#7A+3fRO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w3!-Db~!-Db~!-Db~!-Db~!-DbWT!#6w$T!~]%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S35fO!#6w+4fSO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U35!}v$!#6U~!#6U~!#6U~!#6U~!#6UQU!#6U$U!~;%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S36fP!#6U+ZfTO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#6336!}T$!#63~!#63~!#63~!#63~!#63QV!#63$V!}q%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S37fQ!#63+[fUO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i37!}2$!#5i~!#5i~!#5i~!#5i~!#5iQW!#5i$W!}O%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S38fR!#5i+\fVO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G38!|h$!#5G~!#5G~!#5G~!#5G~!#5GQX!#5G$X!},%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S39fS!#5G+]fWO1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}39!|F$!#4}~!#4}~!#4}~!#4}~!#4}QY!#4}$Y!|c%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3:fT!#4}+^fXO1!t<'!#4}~!#4}e!#4os!#4[~!#4[3:!{|$!#4[~!#4[~!#4[~!#4[~!#4[QZ!#4[$Z!|A%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3;fU!#4[+_fYO1!t3'!#4[~!#4[W!#4M_!#49~!#493;!{Z$!#49~!#49~!#49~!#49~!#49Q!w+$Ff[!{w%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3<fV!#49+`fZO1!t&'!#49~!#49I!#4'K!#3o~!#3o3<!{8$!#3o~!#3o~!#3o~!#3o~!#3oQ\!#3o$\!{U%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3=fW!%r^+~f!~]$!sy%!#3o'[!#3o0[!#3o4[!#3o4[!#3o4[!#3o4[!#3o/[!#3a9!#3M~!#3M3=!zn$!#3M~!#3M~!#3M~!#3M~!#3MQ]!#3M$]!{3%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3>fX!#3M%[!#48%!sp'!#3M'!~R'!#3R-!s:%!#3W4!s>&!#3\3!s>0^!s>:\!s>5!#3]7!#3I{>!zj$!#3I~!#3I~!#3I~!#3I~!#3IQ^!#3I$^!{/%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3?fY!#3I%!{j'bf]!s,%^!#3N~!#3N6!#36s!~z+?!zC$!~z~!~z~!~z~!~z~!~zV_!~z%_!z`%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3@fZ!~z2cf^!s,%_!~z{!~b`!~N+@!yo$!~N~!~N~!~N~!~N~!~NV`!~N%`!z4%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3Af[!~N2!~{$!sZ'!~N`!~6L!}z+A!yC$!}z~!}z~!}z~!}z~!}zVa!}z%a!y`%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%S3Bf\!}z2!~F$!sQ'!}z+b!}u1bf0!}X8!}D+B!xe$!}D~!}D~!}D~!}D~!}DVb!}D%b!y&%0!s/'2!s/'G!s/'H!s/'I!s/'J!s/'>!s/'K!s/'L!s/'M!s/'N!s/&1}!s8'O!s/'P!s/'Q!s/'R!sS'h!s8'S!s/'<!s/'T!sJ'i!s8'U!s/'V!s/'9!s/'W!s/'X!s/'Y!s/'3!s/'4!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!t^'~!s8'a!s/'b!s/'c!s/'d!s/'e!s/'@!s/%f]!}A&b!}W&!s@'3!s<,!wy$@fc!s<+!}m,c!s,%d!sA4dfd!s,%e!sA4cfe!s,%f!sA4bff!s,%g!sA+[Q2afgO1Q2afh!s<+0Q1~fhO1Q1~fi!s<-2`fiO1Q2`fj!s</_fjO1Q2_fk!s</^fkO1Q2^fl!s</]flO1Q2]fm!s</\fmO1Q2\fn!s</[fnO1Q2[fo!s</ZfoO1Q2Zfp!s</4fpO1Q24fq!s</3fqO1Q23fr!s</YfrO1Q2Yfs!s</XfsO1Q2Xft!s</WftO1Q2Wfu!s</9fuO1Q29fv!s</VfvO1Q2Vfw!s</UfwO1Q2Ufx!v~/ifxO1Q1ify!sR/TfyO1Q2Tfz!s</<fzO1Q2<f{!s</Sf{O1Q2Sf|!s~/hf|O1Q1hf}!sR/Rf}O1Q2Rf~!s</Qf~O1Q2Qp+01@!s?/P!s8&!s0&A!sB/O!s8&!s0&B!tK/}!s8&!s0&C!s^/N!s8&!s0&D!sB/M!s8&!s0&E!sB/L!s8&!s0&F!sB/K!s8&!s0&G!sB/>!s8&!s0&H!sB/J!s8&!s0&I!sB/I!s8&!s0&J!sB/H!s8&!s0&K!sB/G!s8&!s0&L!sB/2!s8&!s0&M!sB/0!s8&!s0&N!sB/F!s8&!s0&O!sB/E!s8&!s0&PO1O3f\pB0000!s+~!s+~!s+uf0O1i271HpB2127f0O1!s0~!s0~!s0~!s0~!s0ki282_HpB0128i294CORE!s4$9f1f0O2n21110!s#$!#F:$!xo%!s`$:2s!10E$:i2;2s1!s2$;i2<2hb!s2$<o").
Qed.
Lemma DRELh_gzhead : forall hb s1 s2, DRELh hb s1 s2 -> ds_gzhead s2 = ds_gzhead s1.
Proof. ltac2:(KReplay.run1z (kr_t_DeflateDeqGz ()) [] "#1R]p%1p%2p%3p'2g0000S10g000NS11Q11g001of2f1f0O3g003DS12g003_S13g0049S14Q!s%~!s%J0Q10O2S15!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Zg004YS1[O2S1\g005fS1]Q1[O1O2S1^Q!s3-_!s3/`!s3/ag006HS1bO2S1cg007aS1df1O1Q1df2O1O3Q!yE$97S1eg009QS1fg009mS1gg00;HS1h!sO$2Q1fQ!s:$<iS1i!s:%S1jO2Q13Q!zR$>IS1kf2O1Q1kf3O1O3pB1000Q12Q1j!sM+?iS1l!sM%l!sM4!st,AHS1m!s1%B[S1nf1!tT%m!yc$n!tO%!u6$!sY%Q!sT'D6S1o!sT1o!sT=EOS1p!sT1p!sT=FhS1q!sT1q!sT=HHS1r!sT1r!sT=IiS1s!sT1s!sT=KJS1t!sT1t!sT=LkS1u!sT1u!sT=NLS1v!sT1v!sT=OkS1w!sT1w!sT=QJS1x!sT1x!sT=RgS1y!sT1y!sT,!sQ0T@S1z!sQ1z!sQ'O2!s$9!{c%UZS1{g00VoS1|g00WMS1}!z_%p!s,'1O1O4!tn${Q!sK$XkS1~!sD%n!s,'!sK-g00ZJS20f2O1g00[jS21Q!s5+\GS22!tk%!yW&Q!ym&!se,]cS23!sA$21Q!s0%g00_CS24!s`?!tl%``S25!z+&Q!zB&!sG0b9S26!yI&Q!y_&!sG0cRS27!xf&Q!x|&4g00dlS28!}[+eES29!sI%|O3!tp$f_S2:Q10p-0!~6'!s2/2g00g9S2;f0Q21g00hSS2<f4O1f5O2S2=g00j0S2>f4!w@%!s,$o!s,%}f4O1O6g00kKS2?f0Q2=Q!sQ'!sJ&of3O1O5O2i203InspB0120O2!tO%!xt9!uD%13TS2@!w9%@!#4H$f0!sC$cQ1df3O1Q1d!tP$!zh%e!#5i$Q1hf5O!#5x'Q1i!s5%S2A!t&'Q1kf5O1Q1kf6!#5G02A!sH'l!sH%l!sH3!{z1Q1n!tP$!#5_,5!|K8!v-&!sO,o!sO<p!sO1p!sO<q!sO1q!sO<r!sO1r!sO<s!sO1s!sO<t!sO1t!sO<u!sO1u!sO<v!sO1v!sO<w!sO1w!sO<x!sO1x!sO<y!sO1y!sO,!sL/z!sL1z!sL'!{%7!{,%!}t&Q1}!yb%p!s,'4!~<0Q1~!s?%n!s,'!sF/20!s<$!#4]$!s0$2!tH%!x_&!xu'!sV+3!sV+!s0&4!sV@1|Q!#4I$!sB$r!sB46!xL&!xb'!sB/7!wn&!x+'4Q!#4:&Q29!s?%|O3O1Q!#40?Q!#4'%Q2<f7O1f8O2S2BQ2>f7!vM%!s,$o!s,%}f7O1O6Q!#3t$!sL,!sE&o!}e$5O2!#3mDg00n>S2CQ1c!x?$cQ14Q1aQ1bQ10f0!s4$!#CD'Q10f1!s9$_!s95^!s95\!s95ZQ1[!s4,Y!tB$!s4'X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s409!s408!s407!s406!s405!s400!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126g00n[S2D!#8e%2D!#8`-2D!#8[-2D!#8V-2D!#8Q-2D!#8L%2D!#8G%2D!#8B%2D!#8=%2D!#88%2D!#83%2D!#8-%2D!#8%%2D!#7|%2D!#7w%2D!#7r%2D!#7m%2D!#7h%2D!#7c%2D!#7^%2D!#7Y%2D!#7T%2D!#7O%2D!#7J%2D!#7E%2D!#7@%2D!#7;%2D!#76%2D!#71%2D!#7+%2D!#7#%2D!#6z%2D!#6u%2D!#6p%2D!#6k%2D!#6f%2D!#6a%2D!#6\%2D!#6W%2D!#6R%2D!#6M%2D!#6H%2D!#6C%2!#8k%g00o;S2Ef5O1g010VS2Ff5!#?t$0!s/'!#Aj$4g012;S2G!s='@!s=+4oS2H!s4+6JS2I!sK'>!s=+7iS2J!s4+9DS2K!s4+:_S2L!s4+<?S2M!sg&!#D,$!s=$=YS2N!s4+?7S2O!s4+@US2P!s4+B4S2Q!sg'h!s=+CTS2R!tg'<!s=+E8S2S!sT'i!s=+FVS2T!s4+H;S2U!sb'9!s=+I^S2V!s4+K;S2W!s4+LZS2X!sY'3!s/'4!sF+N9S2Y!s4+OUS2Z!s4+Q1S2[!s4+RPS2\!s4+SlS2]!s4+UGS2^!s4+VbS2_!uB'~!s=+X?S2`!s4+Y\S2a!s4+[;S2b!s4+\XS2c!s4+^5S2d!s4'0leS2e!u>'!~6~!~6~!~6~!~6~!~6UQ2Ef6O1Q2Ff6!wv%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2ff1O6!#OI&Ef5O1!wm&O3Q!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~!#Ma~0f1f0!#LK2!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW~!#MW&!s:63!s:64!s:r5!#MC$Q2fQ2!#B1~!#B1~!#B1~!#B1~!#B1T7!#B1$7!#=o$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&!#f0%4Q2N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2gf2!#B1+Ff6!wf,!#B1~!#B1~!#B1~!#B1~!#B1~!#B1~!#B1u!#A{4!#9W$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#Ag~!#Ag3gQ2!#Ag~!#Ag~!#Ag~!#Ag~!#AgT8!#=#$8!#=M$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2hf3!#Ag+0f7O1!w]'!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Ag~!#Agg!#AY~!#:A-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#AE~!#AE3hQ2!#AE~!#AE~!#AE~!#AE~!#AET9!#AE$9!#='$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2if4!#AE+2f8O1!wT'!#AE~!#AE~!#AE~!#AE~!#AE~!#AE~!#AEY!#A7~!#A7~!#A7~!#A7z1!s:~!s:~!s:~!s:v!#@{~!#@{3iQ2!#@{~!#@{~!#@{~!#@{~!#@{T:!#@{$:!#<a$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2jf5!#@{+Gf9O1!wK'!#@{~!#@{~!#@{~!#@{~!#@{~!#@{~!#@{K!#@mm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#@Y~!#@Y3jQ2!#@Y~!#@Y~!#@Y~!#@Y~!#@YT;!#@Y$;!#<?$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2kf6!#@Y+@f:O1!wB'!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y~!#@Y=!#@K~!#@K~!#@K~!#@KR1!s:~!s:~!s:~!s:v!#@7~!#@73kQ2!#@7~!#@7~!#@7~!#@7~!#@7T<!#@7$<!#;u$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2lf7!#@7+Hf;O1!w9'!#@7~!#@7~!#@7~!#@7~!#@7~!#@7~!#@7/!#@%~!#@%~!#@%~!#@%>1!s:~!s:~!s:~!s:v!#?m~!#?m3lQ2!#?m~!#?m~!#?m~!#?m~!#?mT=!#?m$=!#;S$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2mf8!#?m+If<O1!w0'!#?m~!#?m~!#?m~!#?m~!#?m~!#?m}!#?_~!#?_~!#?_~!#?_&1!s:~!s:~!s:~!s:v!#?K~!#?K3mQ2!#?K~!#?K~!#?K~!#?K~!#?KT>!#?K$>!#;1$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2nf9!#?K+>f=O1!w#'!#?K~!#?K~!#?K~!#?K~!#?K~!#?Ko!#?=Y1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#?%~!#?%3nQ2!#?%~!#?%~!#?%~!#?%~!#?%T?!#?%$?!#:g$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2of:!#?%+Jf>O1!vv'!#?%~!#?%~!#?%~!#?%~!#?%~!#?%a!#>s~!#>s~!#>s^1!s:~!s:~!s:~!s:v!#>_~!#>_3oQ2!#>_~!#>_~!#>_~!#>_~!#>_T@!#>_$@!#:E$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2pf;!#>_+Kf?O1!vm'!#>_~!#>_~!#>_~!#>_~!#>_~!#>_S!#>Q~!#>Q~!#>QJ1!s:~!s:~!s:~!s:v!#>=~!#>=3pQ2!#>=~!#>=~!#>=~!#>=~!#>=TA!#>=$A!#9{$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2qf<!#>=+Lf@O1!vd'!#>=~!#>=~!#>=~!#>=~!#>=~!#>=E!#>/~!#>/~!#>/61!s:~!s:~!s:~!s:v!#=s~!#=s3qQ2!#=s~!#=s~!#=s~!#=s~!#=sTB!#=s$B!#9Y$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2rf=!#=s+MfAO1!v['!#=s~!#=s~!#=s~!#=s~!#=s~!#=s7!#=e~!#=e~1!s:~!s:~!s:~!s:v!#=Q~!#=Q3rQ2!#=Q~!#=Q~!#=Q~!#=Q~!#=QTC!#=Q$C!#97$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2sf>!#=Q'!#@v$!vR'!#=Q~!#=Q~!#=Q~!#=Q~!#=Q~!#=Q%!#=C~!#=Cj1!s:~!s:~!s:~!s:v!#=/~!#=/3sQ2!#=/~!#=/~!#=/~!#=/~!#=/TD!#=/$D!#8m$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2tf?!#SZ+NfCO1!vI'!#=/~!#=/~!#=/~!#=/~!#=/w!#<y~!#<yV1!s:~!s:~!s:~!s:v!#<e~!#<e3tQ2!#<e~!#<e~!#<e~!#<e~!#<eTE!#<e$E!#8K$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2uf@!#<e+OfDO1!v@'!#<e~!#<e~!#<e~!#<e~!#<ei!#<W~!#<WB1!s:~!s:~!s:~!s:v!#<C~!#<C3uQ2!#<C~!#<C~!#<C~!#<C~!#<CTF!#<C$F!#8%$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2vfA!#<C+PfEO1!v7'!#<C~!#<C~!#<C~!#<C~!#<C[!#<5~!#<5-1!s:~!s:~!s:~!s:v!#;y~!#;y3vQ2!#;y~!#;y~!#;y~!#;y~!#;yTG!#;y$G!#7_$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2wfB!#;y+QfFO1!v-'!#;y~!#;y~!#;y~!#;y~!#;yM!#;kv1!s:~!s:~!s:~!s:v!#;W~!#;W3wQ2!#;W~!#;W~!#;W~!#;W~!#;WTH!#;W$H!#7=$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2xfC!$9_+hfGO1!u}'!#;W~!#;W~!#;W~!#;W~!#;W?!#;Ib1!s:~!s:~!s:~!s:v!#;5~!#;53xQ2!#;5~!#;5~!#;5~!#;5~!#;5TI!#;5$I!#6s$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2yfD!#Of+RfHO1!ut'!#;5~!#;5~!#;5~!#;5~!#;51!#;#E!#6w<!s:~!s:~!s:~!s:f!#:k~!#:k3yQ2!#:k~!#:k~!#:k~!#:k~!#:kTJ!#:k$J!#6Q$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2zfE!#:k+<fIO1!uk'!#:k~!#:k~!#:k~!#:k~!#:];!#8m~!#8m~!#8mC!s:~!s:T!#:I~!#:I3zQ2!#:I~!#:I~!#:I~!#:I~!#:ITK!#:I$K!#6/$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2{fF!#:I+SfJO1!ub'!#:I~!#:I~!#:I~!#:Iqf0!#5#/0!#6[O!s:~!s:~!s:~!s:>!#:#~!#:#3{Q2!#:#~!#:#~!#:#~!#:#~!#:#TL!#:#$L!#5e$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2|fG!#uF+ifKO1!uY'!#:#~!#:#~!#:#~!#:#c!#9q~!#9q~!#9q~!#9qc!#9]~!#9]3|Q2!#9]~!#9]~!#9]~!#9]~!#9]TM!#9]$M!#5C$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2}fH!#L^+TfLO1!uP'!#9]~!#9]~!#9]~!#9]U!#9O~!#9O~!#9O~!#9OO!#9;~!#9;3}Q2!#9;~!#9;~!#9;~!#9;~!#9;TN!#9;$N!#4y$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S2~fI!#9;+UfMO1!uG'!#9;~!#9;~!#9;~!#9;G!#9,~!#9,~!#9,~!#9,;!#8q~!#8q3~Q2!#8q~!#8q~!#8q~!#8q~!#8qTO!#8q$O!#4W$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S30fJ!#8q+9fNO1!u>'!#8q~!#8q~!#8q~!#8q9!#8c~!#8c~!#8c~!s%$!#8O~!#8O23!#3p$!#8O~!#8O~!#8O~!#8O~!#8OQP!#8O$P!#45$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S31fK!#8O+VfOO1!u5'!#8O~!#8O~!#8O~!#8O'!#8A~!#8A~!#8Ao!#8,~!#8,3!#7D$!#8,~!#8,~!#8,~!#8,~!#8,QQ!#8,$Q!#3k$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S32fL!#8,+WfPO1!u+'!#8,~!#8,~!#8,y!#7w~!#7w~!#7w[!#7c~!#7c32Q2!#7c~!#7c~!#7c~!#7c~!#7cTR!#7c$R!#3I$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S33fM!#7c+XfQO1!t{'!#7c~!#7c~!#7ck!#7U~!#7U~!#7UG!#7A~!#7A33!~b$!#7A~!#7A~!#7A~!#7A~!#7AQS!#7A$S!#3#$0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S34fN!#7A+3fRO1!tr'!#7A~!#7A~!#7A]!#73~!#73~!#733!#6w~!#6w3!-Db~!-Db~!-Db~!-Db~!-DbWT!#6w$T!~]%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S35fO!#6w+4fSO1!ti'!#6w~!#6w~!#6wO!#6i~!#6i{!#6U~!#6U35!}v$!#6U~!#6U~!#6U~!#6U~!#6UQU!#6U$U!~;%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S36fP!#6U+YfTO1!t`'!#6U~!#6U~!#6UA!#6G~!#6Gg!#63~!#6336!}T$!#63~!#63~!#63~!#63~!#63QV!#63$V!}q%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S37fQ!#63+ZfUO1!tW'!#63~!#63~!#633!#5}~!#5}S!#5i~!#5i37!}2$!#5i~!#5i~!#5i~!#5i~!#5iQW!#5i$W!}O%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S38fR!#5i+[fVO1!tN'!#5i~!#5i~!#5[~!#5[B!#5G~!#5G38!|h$!#5G~!#5G~!#5G~!#5G~!#5GQX!#5G$X!},%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S39fS!#5G+\fWO1!tE'!#5G~!#5Gs!#59~!#59'!#4}~!#4}39!|F$!#4}~!#4}~!#4}~!#4}~!#4}QY!#4}$Y!|c%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3:fT!#4}+]fXO1!t<'!#4}~!#4}e!#4os!#4[~!#4[3:!{|$!#4[~!#4[~!#4[~!#4[~!#4[QZ!#4[$Z!|A%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3;fU!#4[+^fYO1!t3'!#4[~!#4[W!#4M_!#49~!#493;!{Z$!#49~!#49~!#49~!#49~!#49Q!w+$Ff[!{w%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3<fV!#49+_fZO1!t&'!#49~!#49I!#4'K!#3o~!#3o3<!{8$!#3o~!#3o~!#3o~!#3o~!#3oQ\!#3o$\!{U%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3=fW!%r^+~f!~]$!sy%!#3o'[!#3o0[!#3o4[!#3o4[!#3o4[!#3o4[!#3o/[!#3a9!#3M~!#3M3=!zn$!#3M~!#3M~!#3M~!#3M~!#3MQ]!#3M$]!{3%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3>fX!#3M%[!#48%!sp'!#3M'!~R'!#3R-!s:%!#3W4!s>&!#3\3!s>0^!s>:\!s>5!#3]7!#3I{>!zj$!#3I~!#3I~!#3I~!#3I~!#3IQ^!#3I$^!{/%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3?fY!#3I%!{j'af]!s,%^!#3N~!#3N6!#36s!~z+?!zC$!~z~!~z~!~z~!~z~!~zV_!~z%_!z`%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3@fZ!~z2bf^!s,%_!~z{!~b`!~N+@!yo$!~N~!~N~!~N~!~N~!~NV`!~N%`!z4%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3Af[!~N2!~{$!sZ'!~N`!~6L!}z+A!yC$!}z~!}z~!}z~!}z~!}zVa!}z%a!y`%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%S3Bf\!}z2!~F$!sQ'!}z+b!}u1bf0!}X8!}D+B!xe$!}D~!}D~!}D~!}D~!}DVb!}D%b!y&%0!s/'2!s/'G!s/'@!s/'H!s/'I!s/'>!s/'J!s/'K!s/'L!s/'M!s/&1}!s8'N!s/'O!s/'P!s/'Q!sS'h!s8'R!s/'<!s/'S!sJ'i!s8'T!s/'U!s/'9!s/'V!s/'W!s/'X!s/'3!s/'4!s/'Y!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!t^'~!s8'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/%f]!}A&b!}W&!s@'3!s<,!wy$efc!s<+!}m,c!s,%d!sA4cfd!s,%e!sA4bfe!s,%f!sA4aff!s,%g!sA+[Q2`fgO1Q2`fh!s<+0Q1~fhO1Q1~fi!s<-2_fiO1Q2_fj!s</^fjO1Q2^fk!s</]fkO1Q2]fl!s</\flO1Q2\fm!s</[fmO1Q2[fn!s</ZfnO1Q2Zfo!s</YfoO1Q2Yfp!s</4fpO1Q24fq!s</3fqO1Q23fr!s</XfrO1Q2Xfs!s</WfsO1Q2Wft!s</VftO1Q2Vfu!s</9fuO1Q29fv!s</UfvO1Q2Ufw!s</TfwO1Q2Tfx!v~/ifxO1Q1ify!sR/SfyO1Q2Sfz!s</<fzO1Q2<f{!s</Rf{O1Q2Rf|!s~/hf|O1Q1hf}!sR/Qf}O1Q2Qf~!s</Pf~O1Q2Pp+01@!s?/O!s8&!s0&A!sB/N!s8&!s0&B!tK/}!s8&!s0&C!s^/M!s8&!s0&D!sB/L!s8&!s0&E!sB/K!s8&!s0&F!sB/J!s8&!s0&G!sB/>!s8&!s0&H!sB/I!s8&!s0&I!sB/H!s8&!s0&J!sB/@!s8&!s0&K!sB/G!s8&!s0&L!sB/2!s8&!s0&M!sB/0!s8&!s0&N!sB/F!s8&!s0&O!sB/E!s8&!s0&PO1O3f5pB0000!s+~!s+~!s+uf0O1i271HpB2127f0O1!s0~!s0~!s0~!s0~!s0ki282_HpB0128i294CORE!s4$9f1f0O2n21110!s#$!#F:$!xo%!s`$:2s!10E$:i2;2s1!s2$;i2<2hb!s2$<o").
Qed.
Lemma DRELh_level : forall hb s1 s2, DRELh hb s1 s2 -> ds_level s2 = ds_level s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_strategy : forall hb s1 s2, DRELh hb s1 s2 -> ds_strategy s2 = ds_strategy s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE. intros. assumption. Qed.
Lemma DRELh_pblen : forall hb s1 s2, DRELh hb s1 s2 -> arr_len (ds_pending_buf s2) = arr_len (ds_pending_buf s1).
Proof. intros hb s1 s2 (_ & _ & _ & (_ & _ & _ & L & _) & _). exact L. Qed.
Lemma DRELh_pb : forall hb s1 s2, DRELh hb s1 s2 ->
  agree (ds_pending_out s1) (ds_pending_out s1 + ds_pending s1) (ds_pending_buf s1) (ds_pending_buf s2).
Proof. intros hb s1 s2 (_ & _ & _ & _ & _ & _ & P & _). exact P. Qed.

(* ===================================================================== *)
(** ** One step at a time *)
(* ===================================================================== *)

(** projections through the setters the header steps use. The setters are never unfolded wholesale: three nested
    setters unfolded at once make a term of 66^3 fields (a 20 s Qed) *)
Ltac dsc := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size
  ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart
  ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
  ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code
  ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end
  ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
  ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_pending set_pending_buf set_pending_out set_strm set_gzindex set_status set_last_flush].
Tactic Notation "dsc" "in" hyp(H) := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap
  ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head
  ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match
  ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level
  ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
  ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth
  ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid
  ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
  set_pending set_pending_buf set_pending_out set_strm set_gzindex set_status set_last_flush] in H.

Lemma set_gzindex_relh : forall hb s1 s2 a b, DRELh hb s1 s2 -> DRELh hb (set_gzindex s1 a) (set_gzindex s2 b).
Proof. intros hb s1 s2 a b DR. exact DR. Qed.

(** identical writes keep an agreement *)
Lemma agree_upd_same : forall l lo hi a b o, agree lo hi a b -> arr_len b = arr_len a ->
  agree lo hi (arr_upd a o l) (arr_upd b o l).
Proof.
  intros l lo hi a b o AG L i Hi. rewrite !(arr_get_upd l _ o i 0). unfold arr_inb. rewrite L.
  destruct ((o <=? i) && (i <? o + zlength l) && ((0 <=? i) && (i <? arr_len a))); [reflexivity |]. apply AG. exact Hi.
Qed.

(** a write right after an agreed prefix extends it *)
Lemma agree_upd_grow : forall l a b p, agree 0 p a b -> arr_len b = arr_len a -> 0 <= p ->
  p + zlength l <= arr_len a -> agree 0 (p + zlength l) (arr_upd a p l) (arr_upd b p l).
Proof.
  intros l a b p AG L Hp Hr i Hi. rewrite !(arr_get_upd l _ p i 0). unfold arr_inb. rewrite L.
  destruct (Z.ltb_spec i p) as [Lt | Ge].
  - assert (E : (p <=? i) = false) by (apply Z.leb_gt; exact Lt). rewrite E. cbn [andb]. apply AG. lia.
  - assert (E : (p <=? i) && (i <? p + zlength l) && ((0 <=? i) && (i <? arr_len a)) = true).
    { apply andb_true_iff; split; [apply andb_true_iff; split|apply andb_true_iff; split];
        [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt]; lia. }
    rewrite E. reflexivity.
Qed.

(** new pending-buffer contents and a new pending count, abstractly: the relation needs the same length and the two
    agreed ranges (the pending bytes, the symbol buffer) *)
Lemma pbuf_relh : forall hb s1 s2 a1 a2 v, DRELh hb s1 s2 ->
  arr_len a1 = arr_len (ds_pending_buf s1) -> arr_len a2 = arr_len a1 ->
  agree (ds_pending_out s1) (ds_pending_out s1 + v) a1 a2 ->
  agree (ds_lit_bufsize s1) (ds_lit_bufsize s1 + ds_sym_next s1) a1 a2 ->
  DRELh hb (set_pending (set_pending_buf s1 a1) v) (set_pending (set_pending_buf s2 a2) v).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateDeqGz ()) [] "#80%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000NS11Q11g01_YS12Q10O1Q!s-+0g001oS13f5f4f3O3g003_S14!sA%AHS15Q10f3O2S16Q!s3$g00FhS17f5O1O2O3Q!sT$Q!sE'f4O2!sn$UZS18g00ZJS19f7O1g00[jS1:Q!s5%f3O2f5f4O4Q!sN$]cS1;f8O1Q1:Q!s0%g00_CS1<f8O1O2f6f5O4g003DS1=Q14g0049S1>Q!s%~!s%J0Q10O2S1?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&dg004YS1eO2S1fg005fS1gQ1eO1O2S1hQ!s3-i!s3/j!s3/kg006HS1lO2S1mg007aS1n!yZ%nf9O1O3Q1=g0097S1og009QS1pg009mS1qg00;HS1r!sO$2Q1pQ!s:$<iS1s!s:%S1tO2Q!{t'>IS1uf9O1Q1uf:O1O3pB1000Q1=Q1t!sM+?iS1v!sM%v!sM4=!|<'!|X&B[S1w!{E%!s:%Q1w!tJ%!u1$!sT2D6S1x!sT1x!sT=EOS1y!sT1y!sT:Q17!sO17!s}=HHS1z!sT1z!sT=IiS1{!sT1{!sT=KJS1|!sT1|!sT=LkS1}!sT1}!sT=NLS1~!sT1~!sT=OkS20!sT020!sT=QJS21!sT11!sT=RgS22!sT12!sT,!sQ0T@S23!sQ13!sQ'O2!s$9!t?$8g00VoS24g00WMS25!zP%y!s,'8O1O4!sP%Q!sK$XkS26!sD%w!s,'!sK/19!s<%:!s0&g00\GS2!y?&!yH&!y^'!s[+;!s[+!s0&<!sV@!tX$``S28!yk&Q!z%&!sG0b9S29!y0&Q!yF&!sG0cRS2:!xM&Q!xc&4g00dlS2;!}_+eES2!t]$Q24O3!uH$f_S2=Q10p-0!}k'!s2/=g00g9S2>f0Q1:g00hSS2?f;O1f<O2S2@g00j0S2Af;!w+%!s,$x!s,$25f;O1O6g00kKS2Bf0Q2@Q!sQ'x!s,':O1O5O2i203InspB0120O2!tO%!x[93f;g01`iS2Cg01bFS2Df:f8O2f6O2Q2CQ2Df9f7!s6%O3f4!uw$mQ1nf:O1Q1n!tf$!ze%o!#5\$Q1rf<O!#5k'Q1s!s5%S2EO!#5f%Q1uf<O1Q1uf=!#5:02E!sH'v!sH%v!sH3!{w1Q1w!tP$!#5W,!t;&F!#4V5x!sR1x!sR'G!sR6y!sR1y!sR'H!#5V7!sR07!sR'I!sR6z!sR1z!sR'J!sR6{!sR1{!sR'K!sR6|!sR1|!sR'L!sR6}!sR1}!sR'M!sR6~!sR1~!sR'N!sR520!sR020!sR'O!sR61!sR11!sR'P!sR62!sR12!sR'Q!#5I0Q23!sO13!sO'R!#5GBQ24Q25!z1%y!s,';!~y0Q26!s?%w!s,';!#580!s<$:!s0'2!xt&!x}&!y;'!#53,!sV'!s0&<!sV@24Q!#5-$!sB$z!sB49!xa&!xw'!sB/:!w}&!x;'4Q!#4w&Q2!tD$!#4r%Q!#4m?Q!#4h%Q2?f>O1f?O2S2SQ2Af>!vM%!s,$x!s,$25f>O1O6Q!#4Y$!sL,x!s,'=!#4Y$!#4RF!#3a0=O!#3a/!s5$S2TO!#3a,=O1Q1u!tP$!#3a-T!#3a+!sH$v!sH3!z5+2F!{U'w!t/%!zR/2G!sC'x!sC6H!sC'y!sC6I!sC'7!sC6J!sC'z!sC6K!sC'{!sC6L!sC'|!sC6M!sC'}!sC6N!sC'~!sC6O!}~,!sC5P!}o,!sC5Q!}`,!sC+!s@%R!}Q,!s@&!xb7O!}N3!wv$y!s,'<!}N4!s?$w!s,'<!}N1=!|v&!s0%2!wB&!wK&!#7T&!}N-!sV'!s0&<!sV@!}N+!sB$z!sB49!w\&!#78&!}N4!sB$!#6T$!}N1=!}NV?O1f@O2S2UQ2Af?!vM%!s,$x!s,$25f?!}N-!sL,x!s,'>!}NIQ13f?!#>^%>f<O2f:!#>n'=f;!s6%O3f0!}r0?O!}r0!s5$!}o/!tR$uf@!}M2!sV'@!se%!}{'@O!}{$A!#>^B!tD&!s5'!sl$S2V!#9^4!u|%!sR,x!sR'W!sR6y!sR1y!sR'X!sR67!sR17!sR'Y!sR6z!sR1z!sR'Z!sR6{!sR1{!sR'[!sR6|!sR1|!sR'\!sR6}!sR1}!sR']!sR6~!sR1~!sR'^!sR520!sR020!sR'_!sR61!sR11!sR'`!sR62!sR12!sR'aO!#>^3!sO03!sO'b!#46I!z1$y!s,'?!#463!s?$w!s,'?!#460@!#3^%!s0%2!xt&!x}&!y;'!#46,!sV'!s0&<!sV@!#46'!sB$z!sB49!xa&!xw'!#463!sB$!x;%!#460@!#46UBO1fCO2S2cQ2AfB!vM%!s,$x!s,$25fB!#46,!sL,x!s,'A!#46J!~~-AO!~~0AO!~~$B!#={:V!zr'w!s`%!#:a/W!sC'x!sC6X!sC'y!sC6Y!sC'7!sC6Z!sC'z!sC6[!sC'{!sC6\!sC'|!sC6]!sC'}!sC6^!sC'~!sC6_!}C,!sC5`!}4,!sC5a!|},!sC+!s@%b!|n,!s@&O!|i8!|k2!wv$y!s,'@!|k4!s?$w!s,'@!|k1A!|;&!s0%2!wB&!wK&!#6q&!|k-!sV'!s0&<!sV@!|k+!sB$z!sB49!w\&!#6U&!|k4!sB$!#5q$!|k1A!|kVCO1fDO2S2dQ2AfC!vM%!s,$x!s,$25fC!|k-!sL,x!s,'B!|kGQ13fC!#=i%Bf@O2f>!#=y'Af?!s6%!#=y$!}7'C!}71!t<$vfD!#=7B!s]&!s5'DO1O2S2e!#874!u8%!sR,x!sR'f!sR6y!sR1y!sR'g!sR67!sR17!sR'h!sR6z!sR1z!sR'i!sR6{!sR1{!sR'j!sR6|!sR1|!sR'k!sR6}!sR1}!sR'l!sR6~!sR1~!sR'm!sR520!sR020!sR'n!sR61!sR11!sR'o!sR62!sR12!sR'pO!#=73!sO03!sO'q!#3JID!{t%D!{{+!#3J1!s?$w!s,'C!#3J0D!~r&!s0%2!xt&!x}&!y;'!#3J,!sV'!s0&<!sV@!#3J'!sB$z!sB49!xa&!xw'!#3J3!sB$!x;%!#3J0D!#3JUFO1fGO2S2rQ2AfF!vM%!s,$x!s,$25fF!#3J,!sL,x!s,'E!#3JH!#<_-e!zB'w!sd$!#9E0f!sC'x!sC6g!sC'y!sC6h!sC'7!sC6i!sC'z!sC6j!sC'{!sC6k!sC'|!sC6l!sC'}!sC6m!sC'~!sC6n!|k,!sC5o!|\,!sC5p!|M,!sC+!s@%q!|>,!s@&O!|;GE!xe%!s,&D!|;4!s?$w!s,'D!|;1E!|;+E!|;%E!{c'!s@$7!sV1;!sV+!s0&<!sV@!|;+!sB$z!sB49!w\&!#5}&!|;4!sB$!#5A$!|;1E!|;VGO1fHO2S2sQ2AfG!vM%!s,$x!s,$25fG!|;-!sL,x!s,'F!|;EQ13fG!#<M%FfDO2fB!#<]'EfC!s6%!#<]$!#8/1w!t,$!#</,G!yQ3!|h+!sO0x!sO<y!sO1y!sO<7!sO17!sO<z!sO1z!sO<{!sO1{!sO<|!sO1|!sO<}!sO1}!sO<~!sO1~!sO;20!sO020!sO<1!sO11!sO<2!sO12!sO,!sL/3!sL13!sL'O!~KGH!zu%H!z|+!~K2!s?$w!s,'G!~K1H!~K+H!~K%H!tW%!s/$!xf'!~K-!sV'!s0&<!sV@!~K+!sB$z!sB4!~K$!sB$|!sB4!~K$!sB$!wu%!~K1H!~KVJO1fKO2S2tQ2AfJ!vM%!s,$x!s,$25fJ!~K-!sL,x!s,'I!~KG!w`-I!t2%!s,&H!w`4!s?$w!s,'H!w`1I!w`+I!w`%I!w0'!s@$7!sV1;!sV+!s0&<!sV@!w`+!sB$z!sB4!w`$!sB$|!sB4!w`$!sB$~!sB&!w`/I!w`VKO1fLO2S2uQ2AfK!vM%!s,$x!s,$25fK!w`-!sL,x!s,'J!w`CQ13fK!#6s%JfHO2fF!#7''IfG!s6%!#7'$!x+'!tV/!y?$!x+2L!w}%!s,&K!x+1L!x++L!x+%L!wT'!s@$7!sV1;!sV+!s0&<!sV@!x++!sB$z!sB4!x+$!sB$|!sB4!x+$!sB$~!sB&!x+/L!x+VNO1fOO2S2vQ2AfN!vM%!s,$x!s,$25fN!x+-!sL,x!s,'M!x+E!w>-M!w7%M!wE+!w>/M!w>+M!w>%M!vf'!s@$7!sV1;!sV+!s0&<!sV@!w>+!sB$z!sB4!w>$!sB$|!sB4!w>$!sB$~!sB&!w>/M!w>VOO1fPO2S2wQ2AfO!w>%!s,$x!s,$25fO!w>-!sL,x!s,'N!w>AQ13fO!|2&NfLO2fJ!|B+MfK!s6%!|B/6!t#%w!s,'N!wb1P!wb+P!wb%P!w2'!s@$7!t}$!wb-!sV'!s0&<!sV@!wb+!sB$z!sB4!wb$!sB$|!sB4!wb$!sB$~!sB&!wb/P!wbVRO1fSO2S2xQ2AfR!wb%!s,$x!s,$25fR!wb-!sL,x!s,'Q!wbC!vt'Q!vt+Q!vt%Q!vD'!s@$!w+%!vt-!sV'!s0&<!sV@!vt+!sB$z!sB4!vt$!sB$|!sB4!vt$!sB$~!sB&!vt/Q!vtVSO1fTO2S2yQ2AfS!vt%!s,$x!s,$25fS!vt-!sL,x!s,'R!vt?Q13fS!{F&RfPO2fN!{V+QfO!s6%!{V'19!sz%:!s0'27!tK$!vh$!s@$7!t<$!w@-T!w@+!s0$<fT!sV'!s6$!sf%!w@4!sB$z!sB4!w@$!sB$|!sB4!w@$!sB$~!sB&!w@/T!w@VVO1fWO2S2zQ2AfV!w@%!s,$x!s,$25fV!w@-!sL,x!s,'U!w@A!vB'U!vB+!s0$<!s^$!vB$!s6$!vI$!vB5!sB$z!sB4!vB$!sB$|!sB4!vB$!sB$~!sB&!vB/U!vBVWO1fXO2S2{Q2AfW!vB%!s,$x!s,$25fW!vB-!sL,x!s,'V!vB=Q13fW!zJ&VfTO2fR!zZ+UfS!s6%!zZ+;!sx%:!s0+<!tI$!vf$!s6$7!t:$!vf4X!vf%W!vf7!sB$|!sB4!vf$!sB$~!sB&!vf/X!vfVZO1f[O2S2|Q2AfZ!vf%!s,$x!s,$25fZ!vf-!sL,x!s,'Y!vf?!uh1Y!uh%X!uh7!sB$|!sB4!uh$!sB$~!sB&!uh/Y!uhV[O1f\O2S2}Q2Af[!uh%!s,$x!s,$25f[!uh-!sL,x!s,'Z!uh;Q13f[!y>&ZfXO2fV!yN+YfW!s6%!#=Z-!v4$!s|$z!s|$!v44\!v4%[!v47!sB$~!sB&!v4/\!v4V^O1f_O2S2~Q2Af^!v4%!s,$x!s,$25f^!v4-!sL,x!s,']!v4=!uJ1]!uJ%\!uJ7!sB$~!sB&!uJ/]!uJV_O1f`O2S30Q2Af_!uJ%!s,$x!s,$25f_!uJ,!sL-x!s,'^!uJ9Q13f_!xF&^f\O2fZ!xV+]f[!s6%!xV/!un$!sz$|!sz$!un4`!un%_!un4`!unVbO1fcO2S31Q2Afb!un%!s,$x!s,$25fb!un-!sL,x!s,'a!un;!u+1a!u+%`!u+4a!u+VcO1fdO2S32Q2Afc!u+%!s,$x!s,$25fc!u+-!sL,x!s,'b!u+7Q13fc!wb&bf`O2f^!wr+af_!s6%!wr/!uP$!sx$~!sx$!uP1d!uPVfO1fgO2S33Q2Aff!uP%!s,$x!s,$25ff!uP-!sL,x!s,'e!uP9!#cH3d!#9n$!s5'eO!#cH:!sO0x!sO<y!sO1y!sO<7!sO17!sO<z!sO1z!sO<{!sO1{!sO<|!sO1|!sO<}!sO1}!sO<~!sO1~!sO;20!sO020!sO<1!sO11!sO<2!sO12!sO,!sL/3!sL13!sL'!#Kx+!s$/Q13fg!{X&ffdO2fb!{h+efc!s6%O3fM!yd3f!u|/wfg!vM:x!s@%!s5,hO1O2S34!yg8!sR0y!sR'5!yj8!sR07!sR'6!ym8!sR0z!sR'7!yp8!sR0{!sR'8!ys8!sR0|!sR'9!yv8!sR0}!sR':!yy8!sR0~!sR';!y|8!sR/20!sR'<!z#8!sR01!sR'=!z&8!sR02!sR'>!z,5!sO03!sO'?!z0=!t9'34!uY'xfiO!yV235!sC'y!sC6!$t:%Q17!sC67!sC'z!sC68!sC'{!sC69!sC'|!sC6:!sC'}!sC6;!wt,!sC5<!we,!sC5=!wV,!sC5>!wG,!sC+!s@%?!w8,!s@&!w393fk!~,&jfhO2ff!~=+ifg!s6%!#;#$!xC-1xfjO!}l0kO!~=9y!s@%!s5,l!xl%@!sR67!sR17!sR'A!sR6z!sR1z!sR'B!sR6{!sR1{!sR'C!sR6|!sR1|!sR'D!sR6}!sR1}!sR'E!sR6~!sR1~!sR'!$ch520!sR020!sR'!$ch521!sR11!sR'!$ch522!sR12!sR'IO!}i4!sO03!sO'J!yZ;!zM+@!uW'yfmO!zj3A!sC'7!sC6B!sC'z!sC6C!sC'{!sC6D!sC'|!sC6E!wd,!sC5!$[h'~!sC6G!wF,!sC5H!w7,!sC5I!w$,!sC+!s@%J!vq,!s@&!vl73fo!}8&nflO2fj!}H+mfk!s6%!}H5yfnO!|w0oO!}H97!s@%!s5,p!xK%!$h^6z!sR1z!sR'!$h^6{!sR1{!sR'!$h^6|!sR1|!sR'!$h^51}!sR1}!sR'!$h^51~!sR1~!sR'!$h^60!sR020!sR'Q!sR61!sR11!sR'R!sR62!sR12!sR'SO!|t4!sO03!sO'T!y+9!yu+!$a}'7fqO!z:3!$a}'z!sC6!$a}'{!sC6!$a}'|!sC6O!wE,!sC5P!w6,!sC5!$a}'0!sC6!$b$'1!sC6S!va,!sC+!s@%T!vR,!s@&!|S7s!|C&rfpO2fn!|S+qfo!s6%!|S57frO!|&0sO!|S9z!s@%!s5,t!x&%U!sR6{!sR1{!sR'!$]S6|!sR1|!sR'!$]S6}!sR1}!sR'!$]S6~!sR1~!sR'!$]S520!sR020!sR'!$]S521!sR11!sR'!$]S522!sR12!sR'\O!|#4!sO03!sO']!xV7!yE+U!uS'zfuO!yb3!$U}'{!sC6!$U}'|!sC6!$U}'}!sC6!$U}'~!sC6Z!v`,!sC5[!vQ,!sC5\!vB,!sC+!s@%]!v3,!s@&!{^5w!{N&vftO2fr!{^+ufs!s6%!{^5zfvO!{50wO!{^9{!s@%!s5,x!wa%^!{28!sR0|!sR'_!{28!sR0}!sR'`!{28!sR0~!sR'a!{28!sR/20!sR'b!{28!sR01!sR'c!{28!sR02!sR'd!{25!sO03!sO'e!x$5!xm+!$[2'{fyO!y23_!vn,!sC5`!v_,!sC5a!vP,!sC5!$[5'0!sC6c!v2,!sC5d!u{,!sC+!s@%e!ul,!s@&!zi3{!zY&zfxO2fv!zi+yfw!s6%!zi5{fzO!z@0{O!zi9|!s@%!s5,|!w@%!$Ve6}!sR1}!sR'!$Ve6~!sR1~!sR'h!z=8!sR/20!sR'i!z=8!sR01!sR'j!z=8!sR02!sR'k!z=5!sO03!sO'l!wR3!x=+!$O%'|f}!vx33!$O%'}!sC6!$O%'~!sC6i!uz,!sC5j!uk,!sC5k!u\,!sC+!s@%l!uM,!s@&!yt0p+01@!yg&~f|O2fz!yw+}f{!s6%!yw5|f~!vQ-1|!sm$O!yz9}!sC+!s80A!w'%!$Z;51~!sX4~!sX-!$ZA60!sX3!s8%!sX&!$ZG61!sX41!sX-p!yf7!sX42!sX-q!yl4!sU43!sU-r!wN1!x7+m!vB0B!vq33n!v00!sF5o!uv0!sF5p!ud0!sF5q!uR0!sF+!sC%r!u@0!sC&!yc2D!yS%p+01C!uf%2f~!yi'!s]$!v6%!s<$!yo5!um$!$a%0!s|$O!yr9~!sC+!s80E!w'%s!y@;!sX/!s8%!sX&t!y@;!sX01!sX-u!y@;!sX02!sX-v!y@8!sU03!sU-w!w%/!wn+s!uf0F!x64t!uT0!sF5u!uB0!sF5v!u00!sF+!sC%w!tv0!sC&!xt0H!x^,G!uB%!sn$C!xw/F!um%!s?'!xz5!uQ$G!xK4HO!xz8!u`%H!xH4I!ve%x!xH;H!xH4!sX&y!xH;H!xH4!sX&z!xH8H!xH4!sU&{!vS,!w>+x!u20J!w^4y!tx0!sF5z!tf0J!w~1{!tT0J!w~,!w|&L!wc,K!tv%!sl$G!w|/J!uI%!s?'!w|4!u/%K!wM4L!w|:1!sC+!s80M!vA%|!wJ;L!wJ4!sX&}!wJ8L!wJ4!sU&~!uw'!v`+|!tV0N!w$4}!tD0N!w$1~!t20!sC&!v~+P!ve,O!tR%!sj$K!v~/N!t}%!s?'!v~5!te$O!vO4P!v~:2!sC+!s80Q!uu$40!vL8P!vL4!sU&1!uC%!t1'4!t41R!v&041!sh0!sC+!s4$T!ug,S!t-%!sh$O!v$/R!tY%!s?'!v$5!s@$S!uQ4T!tU0!tR/T!uN4U!uN%2O3g01cgS4!s]%mg00n[S44Q1kQ1lQ44Q!%^Q+!s4$i!s40h!s40f!s40dQ1e!s/$c!v4$4Q1b!s/'a!s/'`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'Y!s/'X!s/'W!s/'V!s/'U!s/'T!s/'S!s/'R!s/'Q!s/'P!s/'O!s/'N!s/'M!s/'L!s/'K!s/'J!s/'I!s/'H!s/'G!s/'F!s/'E!s/'D!s/'C!s/'B!s/'A!s/'@!s/'?!s/'0!%V[$o;S45!x7&g010VS46!xF'4Q19!s2+S47!zD%4g012;S48!sA+g013TS49!s7/4oS4:!s7/6JS4;!t$,2A!sC/7iS4<!s7/9DS4=!s7/:_S4>!s7/<?S4?!sv-5!sC/=YS4@!s7/?7S4!t@0@US4B!s7/B4S4C!up-r!sC/CTS4D!t;-?!sC/E8S4E!s`-s!sC/FVS4F!s7/H;S4G!sq-!um0I^S4H!s7/K;S4I!s7/LZS4J!t;-!vq-1!sq0N9S4K!s7/OUS4L!s7/Q1S4M!s7/RPS4N!s7/SlS4O!s7/UGS4P!s7/VbS4Q!uD-6!sC/X?S4R!s7/Y\S4S!s7/[;S4T!s7/\XS4U!s7/^5S4V!s7-0leS4W!t@,4!#3h~!#3h~!#3h~!#3h~!#3hPQ!#3c$VO1Q!#3^$!$JD%9!s2+S4Xp!#3^$Q!#3Y$!sH%4!sH,Q!#3O$!s2&;!s2,!#3J$!s>&<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u4-r!s>-D!sz-!t--!~p%!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x$-!~/%!s2&S!s2-T!s2-U!s2-V!s2-W!s2+!#BF%!%No+!s@'!%Nr+!s8+S4YO!%Nx+!s=&!s0&W!%8?+S4ZQ1=Q4Y!sQ'v!sQ+v!sQ4[!tM$!#Cp01wp!#3]%2!s80!tS$O3S4\!sX4x!sX4x!sX0]!sX4y!sX4y!sX0^!sX2p+01S!sS'p+01T!sN%_!t$4z!t$4z!t$0`!sX4{!sX4{!sX0a!sX4|!sX4|!sX0b!sX4}!sX4}!sX0c!sX4~!sX4~!sX0d!#Hp30!sX3!s8%!sX+e!sX41!sX41!sX0f!#I|8!sX02!sX0g!sU&4!#GE0!sF+hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4t!t\$!$I0$!#6M'!yN+!yj-4S4u!sR-!}m'!{-,!{J-4S4v!sR&!#74'!$b[$!s3&p+01R!#J[$!~:$SO4S4w!sY';!sY/!s3,!#48'!s^2x!te-8!zX,!zt-4S4y!sK-9!yq,!z5-4S4z!sK-:!y2,!yN-4S4{!$L>-!sH'!$LAQp+01X!u}%YO2S4|!#9f%X!w9+!s0$x!s0'!wa%X!$LS+!sX1x!s01W!$L\6S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2g00n>S58Q1m!zk$mQ1>!#AG%10f0!s4$!#AL+10f1!s9$i!s95h!s95f!s95dQ1e!s4,c!tB$!s4'b!s40a!s40`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s400!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126Q4!#S%~!#S%~!#S%~!#S%~!#S%@7Q27!#@9'Q!#_,,Q!#_$,Q!#^{,Q!#^v9Q!#^q,Q!#^l,Q!#^g,Q!#^b9Q!#^],Q!#^X,Q!#^S,Q!#^N9Q!#^I9Q!#^D9Q!#^?,Q!#^:9Q!#^5,Q!#^0,Q!#^'EQ!#]~,Q!#]y,Q!#]t,Q!#]o,Q!#]j,Q!#]e,Q!#]`9Q!#][,Q!#]V,Q!#]Q,Q!#]L,Q!#]G,Q!#]B~!#]B~!#]B~!#]B~!#]BMX!}?&V!wc%!#\k~!#\k~!#\k~!#\k~!#\k~!#\k@S5!xN$JO6!#Tc&!#5o&!#c5+O3Q!#Ml~!#Ml~!#Ml~!#Ml~!#Ml~!#Ml~!#Ml~0f1f0!#LV2!#Mb~!#Mb~!#Mb~!#Mb~!#Mb~!#Mb~!#Mb~!#Mb~!#Mb&!s:63!s:64!s:r5!#MN%59Q4!#yT~!#yT~!#yT~!#yT~!#yTWW!#yT'!%D:%9!s2,!#Ci$!s2%!#Ci$!s2&!sJ-!#Ci$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#Ci$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#Ci$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!xB$K!#Ci+!#os'!y@,!#Ci~!#Ci~!#Ci~!#Ci~!#Ci~!#Ci~!#Ciu!#C[4!#;7$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#CG~!#CG3:Q4!#CG~!#CG~!#CG~!#CG~!#CGWX!#=,'!%]q%9!s2,!#CG$!s2%!#CG$!s2&!sJ-!#CG$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#CG$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#CG$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!u6$L!#CG'!#IK'!y4-!#CG~!#CG~!#CG~!#CG~!#CG~!#CG~!#CGg!#C9~!#;y-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#B}~!#B}3;Q4!#B}~!#B}~!#B}~!#B}~!#B}WY!#B}'Y!#?5$9!s2,!#B}$!s2%!#B}$!s2&!sJ-!#B}$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#B}$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#B}$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!u&$M!#B}'!#Hu'!y$-!#B}~!#B}~!#B}~!#B}~!#B}~!#B}~!#B}Y!#Bo~!#Bo~!#Bo~!#Boz1!s:~!s:~!s:~!s:v!#B[~!#B[3<Q4!#B[~!#B[~!#B[~!#B[~!#B[WZ!#B['!&:[%9!s2,!#<Y$!s2%!#B[$!s2&!sJ-!#B[$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#B[$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#B[$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!wj$N!#z{+!#HG&!xt-!#B[~!#B[~!#B[~!#B[~!#B[~!#B[~!#B[K!#BMm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#B9~!#B93=Q4!#B9~!#B9~!#B9~!#B9~!#B9W[!#B9'!&UR%9!s2,!#B9$!s2%!#<C$!s2&!sJ-!#B9$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#B9$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#B9$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!w^$O!#B9+!#Gq&!xh-!#B9~!#B9~!#B9~!#B9~!#B9~!#B9~!#B9=!#B'~!#B'~!#B'~!#B'R1!s:~!s:~!s:~!s:v!#Ao~!#Ao3>Q4!#Ao~!#Ao~!#Ao~!#Ao~!#AoW\!#Ao'!&mw%9!s2,!#Ao$!s2%!#Ao$!s2&!sJ-!#Ao$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#Ao$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#Ao$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!vJ$P!#Ao+!#GC&!x\-!#Ao~!#Ao~!#Ao~!#Ao~!#Ao~!#Ao~!#Ao/!#Aa~!#Aa~!#Aa~!#Aa>1!s:~!s:~!s:~!s:v!#AM~!#AM3?Q4!#AM~!#AM~!#AM~!#AM~!#AMW]!#AM']!#=]$9!s2,!#AM$!s2%!#AM$!s2&!sJ-!#;o$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#AM$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#AM$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!w:$Q!#AM+!#Cm&!xP-!#AM~!#AM~!#AM~!#AM~!#AM~!#AM}!#A?~!#A?~!#A?~!#A?&1!s:~!s:~!s:~!s:v!#A'~!#A'3@Q4!#A'~!#A'~!#A'~!#A'~!#A'W^!#A''!'G[%9!s2,!#A'$!s2%!#A'$!s2&!sJ-!#A'$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#A'$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#A'$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!w-$R!$U3+!#EC&!xD-!#A'~!#A'~!#A'~!#A'~!#A'~!#A'o!#@uY1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#@a~!#@a3AQ4!#@a~!#@a~!#@a~!#@a~!#@aW_!#@a'!'`z$!#@a$!'a-%7!s2,!#@a$!s2&!sJ-!#@a$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#@a$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#@a$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!vz$S!#Zf+!#Bu&!x8-!#@a~!#@a~!#@a~!#@a~!#@a~!#@aa!#@S~!#@S~!#@S^1!s:~!s:~!s:~!s:v!#@?~!#@?3BQ4!#@?~!#@?~!#@?~!#@?~!#@?W`!#@?'!'x5$!#@?$!'xA%7!s2,!#@?$!s2&!sJ-!#@?$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#@?$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#@?$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!vn$T!#@?+!#E;&!x+-!#@?~!#@?~!#@?~!#@?~!#@?~!#@?S!#@1~!#@1~!#@1J1!s:~!s:~!s:~!s:v!#?u~!#?u3CQ4!#?u~!#?u~!#?u~!#?u~!#?uWa!#?u'a!#<,$9!s2,!#?u$!s2%!#?u$!s2&!sJ-!#?u$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#?u$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#?u$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&Sz%!#?u'!#De&!wx-!#?u~!#?u~!#?u~!#?u~!#?u~!#?uE!#?g~!#?g~!#?g61!s:~!s:~!s:~!s:v!#?S~!#?S3DQ4!#?S~!#?S~!#?S~!#?S~!#?SWb!#?S'!+O/$!#?S$!+O;%7!s2,!#?S$!s2&!sJ-!#?S$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#?S$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#?S$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&av%!#?S'!#C/&!wl-!#?S~!#?S~!#?S~!#?S~!#?S~!#?S7!#?E~!#?E~1!s:~!s:~!s:~!s:v!#?1~!#?13EQ4!#?1~!#?1~!#?1~!#?1~!#?1Wc!#?1'c!#;A$9!s2,!#?1$!s2%!#?1$!s2&!sJ-!#?1$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#?1$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#?1$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&\~%!$KQ'!#EK'!w`,!#?1~!#?1~!#?1~!#?1~!#?1~!#?1%!#>{~!#>{j1!s:~!s:~!s:~!s:v!#>g~!#>g3FQ4!#>g~!#>g~!#>g~!#>g~!#>gWd!#>g'd!#:w$9!s2,!#>g$!s2%!#>g$!s2&!sJ-!#>g$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#>g$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#>g$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&X:%!#Vr'!#C3&!wT-!#>g~!#>g~!#>g~!#>g~!#>gw!#>Y~!#>YV1!s:~!s:~!s:~!s:v!#>E~!#>E3GQ4!#>E~!#>E~!#>E~!#>E~!#>EWe!#>E'e!#:U$9!s2,!#>E$!s2%!#>E$!s2&!sJ-!#>E$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#>E$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#>E$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&SB%!#>E'!#B]&!wH-!#>E~!#>E~!#>E~!#>E~!#>Ei!#>7~!#>7B1!s:~!s:~!s:~!s:v!#={~!#={3HQ4!#={~!#={~!#={~!#={~!#={Wf!#={'f!#:3$9!s2,!#={$!s2%!#={$!s2&!sJ-!#={$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#={$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#={$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&NV%!#={'!#B/&!w<-!#={~!#={~!#={~!#={~!#={[!#=m~!#=m-1!s:~!s:~!s:~!s:v!#=Y~!#=Y3IQ4!#=Y~!#=Y~!#=Y~!#=Y~!#=YWg!#=Y'g!#9i$9!s2,!#=Y$!s2%!#=Y$!s2&!sJ-!#=Y$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#=Y$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#=Y$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&Ij%!#=Y'!#AY&!w0-!#=Y~!#=Y~!#=Y~!#=Y~!#=YM!#=Kv1!s:~!s:~!s:~!s:v!#=7~!#=73JQ4!#=7~!#=7~!#=7~!#=7~!#=7Wh!#=7'h!#9G$9!s2,!#=7$!s2%!#=7$!s2&!sJ-!#=7$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#=7$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#=7$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&Df%!'XN'!#A'&!v|-!#=7~!#=7~!#=7~!#=7~!#=7?!#=%b1!s:~!s:~!s:~!s:v!#<m~!#<m3KQ4!#<m~!#<m~!#<m~!#<m~!#<mWi!#<m'i!#8}$9!s2,!#<m$!s2%!#<m$!s2&!sJ-!#<m$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#<m$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#<m$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&?z%!#R~'!#@U&!vp-!#<m~!#<m~!#<m~!#<m~!#<m1!#<_E!#8W<!s:~!s:~!s:~!s:f!#<K~!#<K3LQ4!#<K~!#<K~!#<K~!#<K~!#<KWj!#<K'j!#8[$9!s2,!#<K$!s2%!#<K$!s2&!sJ-!#<K$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#<K$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#<K$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&;6%!$m''!#@#&!vd-!#<K~!#<K~!#<K~!#<K~!#<=;!#:M~!#:M~!#:MC!s:~!s:T!#<%~!#<%3MQ4!#<%~!#<%~!#<%~!#<%~!#<%Wk!#<%'k!#89$9!s2,!#<%$!s2%!#<%$!s2&!sJ-!#<%$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#<%$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#<%$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&6J%!#QN'!#?Q&!vX-!#<%~!#<%~!#<%~!#<%qf0!#6_/0!#8;O!s:~!s:~!s:~!s:>!#;_~!#;_3NQ4!#;_~!#;_~!#;_~!#;_~!#;_Wl!#;_'l!#7o$9!s2,!#;_$!s2%!#;_$!s2&!sJ-!#;_$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#8,$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#;_$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&1^%!#{v'!#>{&!vL-!#;_~!#;_~!#;_~!#;_c!#;Q~!#;Q~!#;Q~!#;Qc!#;=~!#;=3OQ4!#;=~!#;=~!#;=~!#;=~!#;=Wm!#;='m!#7M$9!s2,!#;=$!s2%!#;=$!s2&!sJ-!#;=$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#;=$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#;=$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&+r%!#Ov'!#>M&!v@-!#;=~!#;=~!#;=~!#;=U!#;/~!#;/~!#;/~!#;/O!#:s~!#:s3PQ4!#:s~!#:s~!#:s~!#:s~!#:sWn!#:s'n!#7'$9!s2,!#:s$!s2%!#:s$!s2&!sJ-!#:s$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#:s$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#:s$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!&$-%!#:s'!#=w&!v4-!#:s~!#:s~!#:s~!#:sG!#:e~!#:e~!#:e~!#:e;!#:Q~!#:Q3QQ4!#:Q~!#:Q~!#:Q~!#:Q~!#:QWo!#:Q'o!#6a$9!s2,!#:Q$!s2%!#:Q$!s2&!sJ-!#:Q$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#:Q$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#:Q$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!%{6%!$4A'!#<e&!v$-!#:Q~!#:Q~!#:Q~!#:Q9!#:C~!#:C~!#:C~!s%$!#:/~!#:/3RQ4!#:/~!#:/~!#:/~!#:/~!#:/V20!#:/&20!#6?$9!s2,27!s2,48!s2-!sJ-4:!s2-;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--4E!sV-s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-4R!s2-S!s2-T!s2-U!s2-V!s2-W!s2+S5!%vJ%!#MZ'!#<s&!ut-!#:/~!#:/~!#:/~!#:/'!#9y~!#9y~!#9yo!#9e~!#9e3SQ4!#9e~!#9e~!#9e~!#9e~!#9eW1!#9e'1!#5u$9!s2,!#9e$!s2%!#9e$!s2&!sJ-!#9e$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#9e$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#9e$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!%q^%!#9e'!#<E&!uh-!#9e~!#9e~!#9ey!#9W~!#9W~!#9W[!#9C~!#9C3TQ4!#9C~!#9C~!#9C~!#9C~!#9CW2!#9C'2!#5S$9!s2,!#9C$!s2%!#9C$!s2&!sJ-!#9C$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#9C$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#9C$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!%lr%!#9C'!#;o&!u\-!#9C~!#9C~!#9Ck!#95~!#95~!#95G!#8y~!#8y3UQ4!#8y~!#8y~!#8y~!#8y~!#8yW3!#8y'3!#51$9!s2,!#8y$!s2%!#8y$!s2&!sJ-!#8y$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#8y$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#8y$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!%h-%!$Te'!#;A&!uP-!#8y~!#8y~!#8y]!#8k~!#8k~!#8k3!#8W~!#8W3VQ4!#8W~!#8W~!#8W~!#8W~!#8WW4!#8W'4!#4g$9!s2,!#8W$!s2%!#8W$!s2&!sJ-!#8W$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#8W$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#8W$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5!%cB%!#8W'!#:k&!uD-!#8W~!#8W~!#8WO!#8I~!#8I{!#85~!#853WQ4!#85~!#85~!#85~!#85~!#85W5!#85'5!#4E$9!s2,!#85$!s2%!#85$!s2&!sJ-!#85$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#85$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#85$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5Xp+01i!#[a+!#:=&!u8-!#85~!#85~!#85A!#8#~!#8#g!#7k~!#7k3XQ4!#7k~!#7k~!#7k~!#7k~!#7kW6!#7k'6!#3{$9!s2,!#7k$!s2%!#7k$!s2&!sJ-!#7k$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#7k$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#7k$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5Yp+01j!#7k+!#9g&!u+-!#7k~!#7k~!#7k3!#7]~!#7]S!#7I~!#7I3Y!~j$!#7I~!#7I~!#7I~!#7I~!#7IT7!#7I'7!#3Y$9!s2,!#7I$!s2%!#7I$!s2&!sJ-!#7I$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#7I$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#7I$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5Zp+01k!#7I+!#99&!tx-!#7I~!#7I~!#7;~!#7;B!#7#~!#7#3Z!~H$!#7#~!#7#~!#7#~!#7#~!#7#T8!#7#'!2{%%9!s2,!#7#$!s2%!#7#$!s2&!sJ-!#7#$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#7#$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#7#$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5[p+01l!#7#+!#8c&!tl-!#7#~!#7#s!#6q~!#6q'!#6]~!#6]3[!}~$!#6]~!#6]~!#6]~!#6]~!#6]T9!#6]'9!~m%9!s2,!#6]$!s2%!#6]$!s2&!sJ-!#6]$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#6]$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#6]$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5\p+01m!#6]+!#85&!t`-!#6]~!#6]e!#6Os!#6;~!#6;3\!}\$!#6;~!#6;~!#6;~!#6;~!#6;T:!#6;':!~K%9!s2,!#6;$!s2%!#6;$!s2&!sJ-!#6;$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#6;$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#6;$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5]!%3c$!#6;'!#7_&!tT-!#6;~!#6;W!#6,_!#5q~!#5q3]!}:$!#5q~!#5q~!#5q~!#5q~!#5qT;!#5q'!3Be%9!s2,!#5q$!s2%!#5q$!s2&!sJ-!#5q$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#5q$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#5q$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5^!%/M$!#5q'!#71&!tH-!#5q~!#5qI!#5cK!#5O~!#5O3^!|p$!#5O~!#5O~!#5O~!#5O~!#5OT<!#5O'!3Ff%9!s2,!#5O$!s2%!#5O$!s2&!sJ-!#5O$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#5O$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#5O$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5_p+020!%Q7+!#6[&!t<-!#5O'e!#5O0e!#5O4e!#5O4e!#5O4e!#5O4e!#5O/e!#5A9!#5,~!#5,3_!|N$!#5,~!#5,~!#5,~!#5,~!#5,T=!#5,'=!}=%9!s2,!#5,$!s2%!#5,$!s2&!sJ-!#5,$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#5,$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#5,$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5`p+021!#5,%e!#6,+!t0-!#5,'!#42&!#52-!s:%!#574!s>&!#5<3!s>0h!s>:f!s>5!#5=7!#5%{`!|J$!#5%~!#5%~!#5%~!#5%~!#5%T>!#5%'>!}9%9!s2,!#5%$!s2%!#5%$!s2&!sJ-!#5%$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#5%$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#3w$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5ap+022!#5%%!}D'!#5z&!t%-!#5-~!#5-3!#4ns!#4Z'a!{{$!#4Z~!#4Z~!#4Z~!#4Z~!#4ZT?!#4Z'!3c<%9!s2,!#4Z$!s2%!#4Z$!s2&!sJ-!#4Z$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#4Z$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#4Z$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5bp+023!#4Z1!#5G&!su-!#4Zw!#4B_!#4-'b!{O$!#4-~!#4-~!#4-~!#4-~!#4-T@!#4-'!3fW%9!s2,!#4-$!s2%!#4-$!s2&!sJ-!#4-$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#4-$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#4-$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5cp+024!#4-1!#4g&!si-!#4-_!#3nK!#3Z'c!z{$!#3Z~!#3Z~!#3Z~!#3Z~!#3ZTA!#3Z'A!{j%9!s2,!#3Z$!s2%!#3Z$!s2&!sJ-!#3Z$!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!#3Z$!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!#3Z$!s2&S!s2-T!s2-U!s2-V!s2-W!s2+S5dp+025!#3Z1!#4/&!s]-!#3Z'l!#3U0lf0!#387!~|+d!zE$!~|~!~|~!~|~!~|~!~|YB!~|+B!{4%9!s2,!~|%!s2%!~|%!s2&!sJ-!~|%!s2&;!sb-A!s>-<!s2-=!s2->!s2-?!sb-5!s>-@!s2-!sz/B!s2-C!u6-r!s>-D!sz-!t--!~|%!sV&s!s>-F!s2-G!sb-!u6/H!s2-I!s2-J!sz-!u~-1!sb/K!s2-L!s2-M!s2-N!s2-O!s2-P!s2-Q!tj-!x&-!~|%!s2&S!s2-T!s2-U!s2-V!s2-W!s2+p+026!~y&l!#3=+!sI-3!sB0B!sB+C!sB+!#3Y/C!s0+D!sG4U!s=&!s0&E!sG4T!s=&!s0&F!sG4S!s=&!s0&G!sG+!#jH&GO!#jH&H!sB+!#xk&H!#xk'I!sB-!w#%IO!$/X&J!sB/P!s8&!s0&K!sB/O!s8&!s0&L!sB/N!s8&!s0&M!sB/M!s8&!s0&N!sB/L!s8&!s0&O!sB/K!s8&!s0&P!sB-!z7%!3WK$p+02Q!sB/;!s8&!s0&R!sz/J!s8&!s0&S!sB/I!s8&!s0&T!sB/H!s8&!s0&U!w2/<!s8&!s0&V!s^/G!s8&!s0&W!sB/F!s8&!s0&X!u:/s!s8&!s0&Y!s^/E!s8&!s0&Z!tZ/?!s8&!s0&[!s^/D!s8&!s0&\!t>/r!s8&!s0&]!s^/C!s8&!s0&^!sB/B!s8&!s0&_!sB/A!s8&!s0&`!sB/@!s8&!s0&a!u:/5!s8&!s0&b!s^/?!s8&!s0&c!sB/>!s8&!s0&d!sB/=!s8&!s0&e!sB/<!s8&!s0&f!tZ/A!s8&!s0&g!s^/;!s8&!s0&h!sB/:!s8&!s0&i!sB/9!s8&!s0&j!sB/8!s8&!s0&k!tZ/7!s8&!s0&l!x-/9!s8&!s0&m!sz/6!s8&!s0&n!sB/5!s8&!s0&oO1O3g01dBS5eQ1mQ4!#@v~!#@v~!#@v~!#@v~!#@vW!&bO'!x/$!#@v&!&\g%f!y1%4S5g!yl&!s?&h!z?&!s5&i!zj&!s5&j!{=&!s5&k!{h&!s5&l!|;&!s5&m!|f&!s5&n!}9&!s5&o!}d&!s5&p!~7&!s5&q!~b&!s5&r!#35%!s5&s!#3`%!s5&t!#43%!s5&u!#4^%!s5&v!#51%!s5&w!#5\%!s5&x!#6/%!s5&y!#6Z%!s5&z!#7,%!s5&{!#7X%!s5&|!#8'%!s5&}!#8V%!s5&~!#9%%!s5%6!#9^&!s5&!#:#&!s5&2!#:R%!s5&3!#:}%!s5&!#As&!s5&5!#;{%!s5&6!#<N%!s5&7!#<y%!s5&8!#=L%!s5&9!#=w%!s5&:!#>J%!s5&;!#>u%!s5&<!#?H%!s5&=!#?x%!s5&>!#@P%!s5&?!#A$%!s5&@!#AX%!s5$!zZ$!#39~!#39~!#39~!#39~!#39S3!&[Y'3!&Uq$19!s2+S6!}7$lO4S6B!#39$!s?'C!#39$!s5'D!#39$!s5'E!#39$!s5'F!#39$!s5'G!#39$!s5'H!#39$!s5'I!#39$!s5'J!#39$!s5'K!#39$!s5'L!#39$!s5'M!#39$!s5'N!#39$!s5'O!#39$!s5'P!#39$!s5'Q!#39$!s5'R!#39$!s5'S!#39$!s5'T!#39$!s5'U!#39$!s5'V!#39$!s5'W!#39$!s5'X!#39$!s5'Y!#39$!s5'Z!#39$!s5'[!#39$!s5'\!#39$!s5']!#39$!s5'^!#39$!s5'_!#39$!s5'`!#39$!s5'a!#39$!s5'b!#39$!s5'c!#39$!s5'd!#39$!s5'!#K:%!s5'f!#39$!s5'g!#39$!s5'h!#39$!s5'i!#39$!s5'j!#398!s>'!sM%Q58!#Z:$!22\%6kQ1mQ6kf0!sL-1i271fpB0127!so-@O3S6l!t$/O3S6mQ5eQ6kQ6l!s%$m!t0$kQ6k!t0'n!sD$nf!|>%!#4l~!#4l~!#4l~!#4l~!#4l3!#48$mO4S6o!#480p!#480q!#480r!#480s!#480t!#480u!#480v!#480w!#480x!#480y!#480z!#480{!#480|!#480}!#480~!#48/70!#48/71!#48/72!#48/73!#48/74!#48/75!#48/76!#48/77!#48/78!#48/79!#48/7:!#48/7;!#48/7<!#48/7=!#48/7>!#48/7?!#48/7@!#48/7A!#48/7B!#48/7C!#48/7D!#48/7E!#48/7F!#48/7G!#48-O1!#3@1O2S7HQ7Hg01d`S7IQ6nQ7HO2O6!#32'Q7HQ6@Q6jQ5e!s8$!/PY$!#33+!#5C&!#54%6j!sa$!sC&1!#3r&7JQ1kQ7Jf0!t_-!t]/!sw-?O3S7K!t54O3S7LQ5eQ7JQ7K!s%$L!t:$jQ7J!t5'M!sD$Mf0Q7G!t-9O2S7NQ7NQ7IQ7MQ7N!ue+j!sb$NQ6?Q6i!ue$jQ6!/mE$!#5d+!#89&!ue'i!ue0j!tV'O!su$Of0!wU-!t]/!sw->O3S7P!t54O3S7Q!ue$OQ7P!s%$Q!t:$iQ7O!t5'R!sD$Rf0Q7F!t-9O2S7SQ7S!ue$RQ7S!ue+i!sb$SQ6>Q6h!ue$iQ6!02S$!#8=+!#;/&!ue'h!ue0i!tV'T!su$Tf0!zK-!t]/!sw-=O3S7U!t54O3S7V!ue$TQ7U!s%$V!t:$hQ7T!t5'W!sD$Wf0Q7E!t-9O2S7XQ7X!ue$WQ7X!ue+h!sb$XQ6=Q6g!ue$hQ6!0P'$!#:n+!#=}&!ue'g!ue0h!tV'Y!su$Yf0!}A-!t]/!sw-<O3S7Z!t54O3S7[!ue$YQ7Z!s%$[!t:$fQ7Y!t5'\!sD$\f0Q7D!t-9O2S7]Q7]!ue$\Q7]!ue+f!sb$]Q6<Q6f!ue$fQ6!0m}$dQ1eQ!#@n&!u`'f!s\$eQ1f!tL'^!sk$^f0!#4,,!tS/!sm%;O3S7_!s~/O3S7`!uQ$^Q7_!s%$`!t'$dQ7^!t''a!sD$af0Q7C!s|4O2S7bQ7b!uL$aQ7b!uL+d!s]$bQ6;Q6e!uL$dQ6!14$$cQ10Q!#CK&!uL'e!s\$0Q1d!tG'c!sk$cf0!#6b,!tN/!sm%:O3S7d!s~/O3S7!t@$7cQ7d!s%$!t'%cQ7c!t''f!sD$ff0Q7B!s|4O2S7gQ7g!uL$fQ7g!uL+c!s]$gQ6:Q6d!uL$cQ6!1RM$b!tL$c!#R;-!sJ$!uL%!tG+h!sk$hf0!#9?,!tN/!sm%9O3S7i!s~/O3S7j!uL$hQ7i!s%$!#7f$bQ7!{T+k!sD$kf0Q7A!s|4O2S7lQ7l!uL$kQ7l!uL+b!s]$lQ69Q6c!uL$bQ6!1q<$a!tL$b!#Tp-!sJ$!uL%b!tG'm!sk$mf0!#;t,!tN/!sm%8O3S7n!s~/O3S7o!uL$mQ7n!s%$o!t'$aQ7!#H,&7p!sD$pf0Q7@!s|4O2S7qQ7q!uL$pQ7q!uL+a!s]$qQ68Q6b!uL$aQ68!s_$`!tL$a!#WM-!sJ$!uL%a!tG'r!sk$rf0!#>Q,!tN/!sm%7O3S7s!s~/O3S7t!uL$rQ7s!s%$t!t'$`Q7r!t''u!sD$uf0Q7?!s|4O2S7vQ7v!uL$uQ7v!uL+`!s]$vQ67Q6a!uL$`Q6!s_%_!tL$`!#Z&-!sJ$!uL%`!tG'w!sk$wf0!#A-,!tN/!sm%6O3S7x!s~/O3S7y!uL$wQ7x!s%$y!t'$_Q7w!t''z!sD$zf0Q7>!s|4O2S7{Q7{!uL$zQ7{!uL+_!s]${Q66Q6`!uL$_Q6!2G%$^!tL$_!#\_-!sJ$!uL%_!tG'|!sk$|f0!#Cc,!tN/!sm%5O3S7}!s~/O3S7~!uL$|Q7}!s%$~!t'$^Q7|!t'&80Q7|Q80f0Q7=!s|4O2S81Q81Q7IQ80Q81!uL+^!s]$1Q65Q6_!uL$^Q65!s_$]!tL$^!#_<-!sJ$!uL%!#6{&82Q1^Q82f0!#F@,!tN/!sm%4O3S83!s~/O3S84Q5eQ82Q83!s%$!#Qm$]Q8!2]K&85!sD$5f0Q7<!s|4O2S86Q86!uL$5Q86!uL+]!s]$6Q64Q6^!uL$]Q6!#S3$\!tL$]!#aq-!sJ$!uL%]!tG'7!sk$7f0!#Hu,!tN/!sm%3O3S88!s~/O3S89!uL$7Q88!s%$9!t'$\Q87!t'':!sD$:f0Q7;!s|4O2S8;Q8;!uL$:Q8;!uL+\!s]$;Q63Q6]!uL$\Q6!vr%[!tL$\!#dN-!sJ$!uL%\!tG'<!sk$<f0!#KR,!tN/!sm%2O3S8=!s~/O3S8>!uL$<Q8=!s%$>!t'$[Q8<!t''?!sD$?f0Q7:!s|4O2S8@Q8@!uL$?Q8@!uL+[!s]$@Q62Q6\!uL$[Q62!s_$Z!tL$[!#g'-!sJ$!uL%[!tG'A!sk$Af0!#N/,!tN/!sm%1O3S8B!s~/O3S8C!uL$AQ8B!s%$C!t'$ZQ8A!t''D!sD$Df0Q79!s|4O2S8EQ8E!uL$DQ8E!uL+Z!s]$EQ61Q6[!uL$ZQ6!#X1$Y!tL$Z!#i`-!sJ$!uL%Z!tG'F!sk$Ff0!#Pd,!tN/!sm%0O3S8G!s~/O3S8H!uL$FQ8G!s%$H!t'$YQ8F!t''I!sD$If0Q78!s|4O2S8JQ8J!uL$IQ8J!uL+Y!s]$JQ6!u7$5eQ1YQ6!#Vs$X!tL$Y!#l=-!sJ$!uL%!#E\&8K!sk$Kf0!#SA,!tN/!sm$5~O3S8L!s~/O3S8M!uL$KQ8L!s%$M!t'$XQ8K!t''N!sD$Nf0Q77!s|4O2S8OQ8O!uL$NQ8O!uL+X!s]$OQ5~Q6Y!uL$XQ5~!s_$W!tL$X!#nr-!sJ$!uL%X!tG'P!sk$Pf0!#Uv,!tN/!sm$5}O3S8Q!s~/O3S8R!uL$PQ8Q!s%$R!t'$WQ8P!t''S!sD$Sf0Q76!s|4O2S8TQ8T!uL$SQ8T!uL+W!s]$TQ5}Q6X!uL$WQ5!#9N$V!tL$W!#qO-!sJ$!uL%W!tG'U!sk$Uf0!#XS,!tN/!sm$5|O3S8V!s~/O3S8W!uL$UQ8V!s%$W!t'$VQ8U!t''X!sD$Xf0Q75!s|4O2S8YQ8Y!uL$XQ8Y!uL+V!s]$YQ5|Q6!t2$1VQ5|!s_$U!tL$V!#t+-!sJ$!uL%V!tG'Z!sk$Zf0!#[0,!tN/!sm$5{O3S8[!s~/O3S8\!uL$ZQ8[!s%$!#49$UQ8!}k+]!sD$]f0Q74!s|4O2S8^Q8^!uL$]Q8^!uL+U!s]$^Q5{Q6V!uL$UQ5{!s_$T!tL$U!#va-!sJ$!uL%!vm+_!sk$_f0!#]e,!tN/!sm$5zO3S8`!s~/O3S8a!uL$_Q8`!s%$!#Bm$TQ8!#@G&8b!sD$bf0Q73!s|4O2S8cQ8c!uL$bQ8c!uL+T!s]$cQ5zQ6U!uL$TQ5z!s_$S!tL$T!#y>-!sJ$!uL%!#TQ&8d!sk$df0!#`B,!tN/!sm$5yO3S8e!s~/O3S8f!uL$dQ8e!s%$!#QI$SQ8!#N{&8g!sD$gf0Q72!s|4O2S8hQ8h!uL$gQ8h!uL+S!s]$hQ5yQ6T!uL$SQ5y!s_$R!tL$S!#{s-!sJ$!uL%S!tG'i!sk$if0!#bw,!tN/!sm$5xO3S8j!s~/O3S8k!uL$iQ8j!s%$k!t'$RQ8!#Y3&8l!sD$lf0Q7!s|5O2S8mQ8m!uL$lQ8m!uL+R!s]$mQ5xQ6S!uL$RQ5!#H&$Q!tL$R!#~P-!sJ$!uL%R!tG'n!sk$nf!#eT-!tN/!sm$5wO3S8o!s~/O3S8p!uL$nQ8o!s%$p!t'$QQ8n!t''q!sD$qf0Q70!s|4O2S8rQ8r!uL$qQ8r!uL+Q!s]$rQ5wQ6R!uL$QQ5w!s_$P!tL$Q!$%,-!sJ$!uL%Q!tG's!sk$sf0!#h1,!tN/!sm$5vO3S8t!s~/O3S8u!uL$sQ8t!s%$u!t'$PQ8s!t''v!sD$vf0Q6~!s|4O2S8wQ8w!uL$vQ8w!uL+P!s]$wQ5vQ6Q!uL$PQ5v!s_$O!tL$P!$'b-!sJ$!uL%!#9I'x!sk$xf0!#jf,!tN/!sm$5uO3S8y!s~/O3S8z!uL$xQ8y!s%$z!t'$OQ8x!t''{!sD${f0Q6}!s|4O2S8|Q8|!uL${Q8|!uL+O!s]$|Q5uQ6P!uL$OQ5u!s_$N!tL$O!$-?-!sJ$!uL%!#cF&8}!sk$}f0!#mC,!tN/!sm$5tO3S8~!s~/O3S90!uL$}Q8~Q8~Q90!t'$NQ8}!t'&91Q8}Q91f0Q6|!s|4O2S92Q92Q7IQ91Q92!uL+N!s]$2Q5tQ6O!uL$NQ5!y@%M!tL$N!$0t-!sJ$!uL%N!tG'3Q1NQ93f0!#ox,!tN/!sm$5sO3S94!s~/O3S95Q5eQ93Q94!s%$5!t'$MQ9!39c&96!sD$6f0Q6{!s|4O2S97Q97!uL$6Q97!uL+M!s]$7Q5sQ6N!uL$MQ5!#V^$L!tL$M!$3Q-!sJ$!uL%M!tG'!sk%8f0!#rU,!tN/!sm$5rO3S99!s~/O3S9:!uL$8Q99!s%$:!t'$LQ98!t'';!sD$;f0Q6z!s|4O2S9<Q9<!uL$;Q9<!uL+L!s]$<Q5rQ6M!uL$LQ5r!s_$K!tL$L!$6--!sJ$!uL%L!tG'=!sk$=f0!#u2,!tN/!sm$5qO3S9>!s~/O3S9?!uL$=Q9>!s%$?!t'$KQ9=!t''@!sD$@f0Q6y!s|4O2S9AQ9A!uL$@Q9A!uL+K!s]$AQ5qQ6L!uL$KQ5q!s_$J!tL$K!$8c-!sJ$!uL%!#G}&9B!sk$Bf0!#wg,!tN/!sm$5pO3S9C!s~/O3S9D!uL$BQ9C!s%$D!t'$JQ9B!t''E!sD$Ef0Q6x!s|4O2S9FQ9F!uL$EQ9F!uL+J!s]$FQ5pQ6K!uL$JQ5p!s_$I!tL$J!$;@-!sJ$!uL%!#r;&9G!sk$Gf0!#zD,!tN/!sm$5oO3S9H!s~/O3S9I!uL$GQ9H!s%$I!t'$IQ9G!t''J!sD$Jf0Q6w!s|4O2S9KQ9K!uL$JQ9K!uL+I!s]$KQ5oQ6J!uL$IQ5!#;t$H!tL$I!$=u-!sJ$!uL%I!tG'L!sk$Lf0!#|y,!tN/!sm$5nO3S9M!s~/O3S9!~$$9LQ9M!s%$!}k%HQ9!{E+O!sD$Of0Q6v!s|4O2S9PQ9P!uL$OQ9P!uL+H!s]$PQ5nQ6!vX$1HQ5!#e:$G!tL$H!$@R-!sJ$!uL%H!tG'Q!sk$Qf0!$#V,!tN/!sm$5mO3S9R!s~/O3S9S!uL$QQ9R!s%$!#@G$GQ9!#=y&9T!sD$Tf0Q6u!s|4O2S9UQ9U!uL$TQ9U!uL+G!s]$UQ5mQ6H!uL$GQ5!$I,$F!tL$G!$C/-!sJ$!uL%!y;+V!sk$Vf0!$&3,!tN/!sm$5lO3S9W!s~/O3S9X!uL$VQ9W!s%$!#N{$FQ9!#LU&9Y!sD$Yf0Q6t!s|4O2S9ZQ9Z!uL$YQ9Z!uL+F!s]$ZQ5lQ6G!uL$FQ5!$2'$E!tL$F!$Ed-!sJ$!uL%!#VY&9[!sk$[f0!$+h,!tN/!sm$5kO3S9\!s~/O3S9]!uL$[Q9\!s%$!#]W$EQ9!#[1&9^!sD$^f0Q6s!s|4O2S9_Q9_!uL$^Q9_!uL+E!s]$_Q5kQ6F!uL$EQ5k!s_$D!tL$E!$HA-!sJ$!uL%E!tG'`!sk$`f0!$/E,!tN/!sm$5jO3S9a!s~/O3S9b!uL$`Q9a!s%$!#l3$DQ9!#ie&9c!sD$cf0Q6r!s|4O2S9dQ9d!uL$cQ9d!uL+D!s]$dQ5jQ6E!uL$DQ5!#JP$C!tL$D!$Jv-!sJ$!uL%D!tG'!sY$9ef0!$1z,!tN/!sm$5iO3S9f!s~/O3S9g!uL$eQ9f!s%$!#z{$CQ9e!t''h!sD$hf0Q6q!s|4O2S9iQ9i!uL$hQ9i!uL+C!s]$iQ5iQ6D!uL$CQ5!#sn$B!tL$C!$MS-!sJ$!uL%C!tG'j!sk$jf0!$4W,!tN/!sm$5hO3S9k!s~/O3S9l!uL$jQ9k!s%$l!t'$BQ9!$&j&9m!sD$mf0Q6p!s|4O2S9nQ9n!uL$mQ9n!uL+B!s]$nQ5hQ6C!uL$BQ5h!s_$A!tL$B!$P0-!sJ$!uL%!#;o'o!sk$of0!$74,!tN/!sm$5gO3S9p!s~/O3S9q!uL$oQ9p!s%$q!t'$AQ9o!t''r!sD$rf0Q6o!s|4O2S9sQ9s!uL$rQ9s!uL+A!s]$sQ5gQ6B!uL$A!s2&6B!u7'!#dx&9t!sV$tf0p!$Xc$!t4-@!u2$fO3S9u!s7,6AO3S9v!u2$tQ9u!s%$v!s~$@Q9t!s~'w!sD$wf!sW$!s|3O2S9xQ9x!u2$wQ9x!u2+@!s]$xQ5fQ6A!uD&1@!s+$!2=2'@f0f1!,;B0!s#%i281t!t9$8!u7/!$[f%!x2$S9y!uA/!sA%!w|$4S9!#ML$B!t<$B!t?$!wt$1A!t?;!t:-!sP$9y!$VP/9{!sA-z!$=F/9|!|e&1B!s+$!1`G'B!t:F!sP$9{!$WU/9}!sA-|!$>K/9!#tF$D!t7$D!t:$C!t:$C!t:F!sP$9}!$XZ/:!$@;,9~!$?P/:1!t:$E!t7$E!t:$D!t:$D!t:F!sP$:0!$Y_/:2!sA-1!$@U/:!$zN$F!t7$F!t:$E!t:$E!t:F!sP$:2!$Zd/:4!sA-3!$AZ/:!#Nd$G!t7$G!t:$F!t:$F!t:F!sP$:4!$[i/:6!sA-5!$B_/:7!t:$H!t7$H!t:$G!t:$G!t:F!sP$:6!$\n/:!sA/7!$Cd/:!#u^$I!t7$I!t:$H!t:$H!t:F!sP$:8!$]s/::!sA-9!$Di/:;!t:$J!t7$J!t:$I!t:$I!t:F!sP$::!$^x/:<!sA-;!$En/:=!t:$K!t7$K!t:$J!t:$J!t:F!sP$:<!$_}/:>!sA-=!$Fs/:!#O|$L!t7$L!t:$K!t:$K!t:F!sP$:>!$a&/:@!sA-?!$Gx/:!#5k$M!t7$M!t:$L!t:$L!t:F!sP$:@!$b//:B!sA-A!$H}/:!#;5$N!t7$N!t:$M!t:$M!t:F!sP$:B!$c4/:D!sA-C!$J&/:!#A=$O!t7$O!t:$N!t:$N!t:F!sP$:D!$d9/:F!sA-E!$K//:!#GE$P!t7$P!t:$O!t:$O!t:F!sP$:F!$e>/:H!sA-G!$L4/:!#MM$Q!t7$Q!t:$P!t:$P!t:F!sP$:H!$fC/:J!sA-I!$M9/:!#SU$R!t7$R!t:$Q!t:$Q!t:F!sP$:J!$gH/:L!sA-K!$N>/:!#Y]$S!t7$S!t:$R!t:$R!t:F!sP$:L!$hM/:N!sA-M!$OC/:!#_e$T!t7$T!t:$S!t:$S!t:%!%3^%1!t:8!sP$:N!$iR/:P!sA-O!$PH/:!#em$U!t7$U!t:$T!t:$T!t:F!sP$:P!$jW/:R!sA-Q!$QM/:!#RT$V!t7$V!t:$U!t:$U!t:F!sP$:R!$k\/:T!sA-S!$RR/:!#q}$W!t7$W!t:$V!t:$V!t:F!sP$:T!$la/:!#yS,:U!$SW/:!#x,$X!t7$X!t:$W!t:$W!t:F!sP$:V!$mf/:X!sA-W!$T\/:!#~5$Y!t7$Y!t:$X!t:$X!t:F!sP$:X!$nk/:Z!sA-!$bs0:!$+=$Z!t7$Z!t:$Y!t:$Y!t:F!sP$:!$,6/S:\!sA-[!$Vf/:!#Sl$[!t7$[!t:$Z!t:$Z!t:F!sP$:\!$pu/:^!sA-]!$Wk/:!$8M$\!t7$\!t:$[!t:$[!t:F!sP$:^!$qz/:`!sA-_!$Xp/:!#zf$]!t7$]!t:$\!t:$\!t:F!sP$:`!$s#/:b!sA-a!$Yu/:!$D]$^!t7$^!t:$]!t:$]!t:F!sP$:b!$t+/:d!sA-c!$Zz/:!$I`$_!t7$_!t:$^!t:$^!t:F!sP$:d!$u1/:f!sA-e!$\#/:!#U+$`!t7$`!t:$_!t:$_!t:F!sP$:f!$v6/:h!sA-g!$]+/:!$Wc$a!t7$a!t:$`!t:$`!t:F!sP$:h!$w;/:j!sA-i!$^1/:!#{~$b!t7$b!t:$a!t:$a!t:F!sP$:j!$x@/:l!sA-k!$_6/:!$ia$c!t7$c!t:$!&MO$b!t:F!sP$:l!$yE/:n!sA-m!$`;/:!$Jx$d!t7$d!t:$!&?~$c!t:F!sP$:n!$zJ/:p!sA-o!$a@/:!#VD$f!t7$f!t:$!&2w$d!t:F!sP$:p!${O/:r!sA-q!$bE/:s!t:$h!t7$h!t:$!%}~,f!t?F!sU,:r!$|^/:t!sF3s!$cY/:!#}M$i!tF$i!tI$!%qY,h!tIF!sU,:t!$}r/:v!sF3u!$dm/:w!tI$j!tF$j!tI$!%e`,i!tIF!sU,:v!%#-/:x!sF3w!$f%/:!$Le$k!tF$k!tI$!%Z;,j!tIF!sU,:x!%$B/:z!sF3y!$tO/:{!tI$m!tF$!%OB-k!tDF!sP$:z!$u98:{!$u9-p+02dO6!s${!u;$0Q1AQ9vp+02l!s'$Q7I!45C$2lO2!sS5BQ9q!#Zv+!#Ze+f4!sR5CQ9l!#Z6+!#Y}+f5!sR5DQ9g!#YN+!#Y=+f!u#6EQ9b!#Xf+!#XU+f7!sR5FQ9]!#W~+!#Wm+f8!sR5GQ9X!#W>+!#W,+f9!sR5HQ9S!#VV+!#VE+f:!sR5IQ9N!#Un+!#U]+f;!sR5JQ9I!#U-+!#Tu+f<!sR5KQ9D!#TF+!#T5+f=!sR5LQ9?!#S^+!#SM+f>!sR5MQ9:!#Rv+!#Re+f?!sR5NQ95!#R6+!#Q}+f@!sR5OQ90!#QN+!#Q=+fA!sR5PQ8z!#Pf+!#PU+fB!sR5QQ8u!#O~+!#Om+fC!sR5RQ8p!#O>+!#O,+fD!sR5SQ8k!#NV+!#NE+fE!sR5TQ8f!#Mn+!#M]+fF!sR5UQ8a!#M-+!#Lu+fG!sR5VQ8\!#LF+!#L5+fH!sR5WQ8!$Fp,!#KM+fI!sR5XQ8R!#Jv+!#Je+fJ!sR5YQ8M!#J6+!#I}+fK!sR5ZQ8H!#IN+!#I=+fL!sR5[Q8C!#Hf+!#HU+fM!sR5\Q8>!#G~+!#Gm+fN!sR5]Q89!#G>+!#G,+fO!sR5^Q8!%;\,!#FE+fP!sR5_Q7~!#En+!#E]+fQ!sR5`Q7y!#E-+!#Du+fR!sR5aQ7t!#DF+!#D5+fS!sR5bQ7o!#C^+!#CM+fT!sR5cQ7j!#Bv+!#Be+fU!sR5dQ7e!#B6+!#A}+fV!sR2eQ1fQ7`!#AN+!#A=+fW!sR2!#?j'Q7[!#@a+!#@K+fX!sW:iQ7V!#?o+!#?Y+fY!sW:jQ7Q!#>}+!#>g+fZ!sW:kQ7L!#>3+!#=u+f[!sW2lQ1mQ6m!#=F+!#=8+f\O6O6pB!#=x%!s+~!s+~!s+rf0O1i291HpB2129f0O1!s0~!s0~!s0~!s0~!s0kQ43Q4ZQ57p+01F!s4$[Q56p+01B!s4$tQ55!s/$\Q4sf]!s1$]Q4rfY!s1$^Q4qfU!s1$_Q4pp+01O!s4$`Q4ofM!s1$aQ4nfI!s1$bQ4mfE!s1$cQ4lfA!s1$dQ4kf=!s1$eQ4jf!td%fQ4if!tJ%gQ4hf1f0O4!s$9!sK$uQ54fy!s1$vQ53fu!s1$wQ5!4uX$!s4$xQ5!4w^$!s4$yQ50fi!s1$zQ4~fe!s1${Q4}faf`!t9:!4Qj%!%W|~!%W|~!%W|~!%W|~!%W|V!4wK+Up!4[$$p!4Su$S:|O1Q46Q:|O1O4Q19!s0'27!s0'48!s0+!sD+4:!s0+;!sX+A!s:+<!s0+=!s0+>!s0+?!sX+5!s:+@!s0+!sl,B!s0+C!tn+r!s:+D!sl+!sv+4E!sN+s!s:+F!s0+G!sX+!tn,H!s0+I!s0+J!sl+!uR+1!sX,K!s0+L!s0+M!s0+N!s0+O!s0+P!s0+Q!tP+!w8+4R!s0+S!s0+T!s0+U!s0+V!s0+W!s0+!}/~!}/~!}/~!}/~!}/bVp!4d|$S:}!}2+~!}2&~!yz%9!s0$S;0!}5&!s3$!xV$8!sJ'49!s0+:!s0+;!s0'2A!s:+<!s0+=!s0+>!s0+?!sX+5!t5&2O!};%!sG&!so,B!s0+C!tw+r!s[&3O!}>%!sr&!s|+4E!sQ+s!sQ&4O!}A%!sG&G!s[+!tw%S;5O!}D%!sG&I!s0+J!sr+!u^%S;6!}G&!s3$7O!}J%!sT&L!s0+M!s0+N!s0+O!s0+P!s0+Q!tY+!wP%S;8O!}M%!sG&S!s0+T!s0+U!s0+V!s0+W!s0&O!4n'0;3!4m|';4O2S;9!4mu,Q2CQ!y#%SO2S;:O1!s;&!yK%Wp+01UO2S;;!sJ+<O!7#[/;9!ss'vQ!sf%vQ!sJ3!4ij2wQ:|O1S;=!4n9,!ur&>O!5BU6x!#3x$!4n5+!ua%!sQ7y!t&&?!4n1,!t&&@!sW8!#9^$S;A!sW,!{b'B!sW8z!sW&C!4n9,!sW&D!sW8{!u42{!u4=|!t&&E!4n1,!t&&F!sW8}!t&2}!t&=~!t&&G!4n%,!t&&H!sW720!t&120!t&<21!sQ21!sQ=2!sQ22!sQ-!sN/3!sN23!sN+!5L7+!s$1Q!4jI';2Q;@Q;?O!6<D,;8Q;>Q;=!s:+;0Q1:Q;0Q;1O2Q;BQ;A!sB,6!sB$6Q;7!sB4!4lC$;DQ;C!s:09Q;FQ;E!s:0:Q;HQ;GO!69$,;5!4kaR!}F,Xp+01V!4n+%O2S;I!4kx+;JQ2AQ;IO1S;KQ1y!s1$Q1x!s9&LQ25!s1$!4kv&;JQ;KQ;LQ1xQ2CQ!~@%TO2!6k&D!s$'e!5<K%WQ:!yr$3ei2:3Ldp!sc$:i2;3Lh!s3%;f1f0O!-p<$0!s#$12!s/&!sF$9i2<3Lbc!s3$<!sSE=3Lbd!s3$=!sSE>3Lb!%b1$>!sS+1!sS;?3Ld!t$%?!sSE@3Ld!t$%@!sSEA3Ll!t$%A!sSEB3Ll!t$%B!sSEC2Lb!s2$C!sRED2Lh!s2$D!sREE2L!x,%E!sREF2Lw!s2$F!sR=i2G3PRV!sM$Gi2H2FB!s2$H!x2EI2FD!s2$I!tYEJ2FL!s2$J!sREK2S!tR%K!sREL2P!sR%L!sREM3WIN!s3$M!sSEN2H!uS%N!sREO4LENS!s4$O!sT'1!sT<P2PM!s2$P!t$EQ2M!s~%Q!sRER4CORE!s4$R!tT=i2S2A!#3Q$Si2T2A!$SP$Ti2U2L!s>%Ui2V2L!s>%Vi2W2DR!s2$Wi2X1v!s1$Xi2Y2a!sU%Yi2Z2a!sU%Zi2[2s!s>%[i2\2s!s>%\i2]2h!{w%]o").
Qed.

(** writing [l] at [pending] (zmemcpy into the pending buffer), then the new pending count *)
Lemma write_relh : forall hb s1 s2 l v, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= ds_pending s1 ->
  ds_pending s1 + zlength l <= arr_len (ds_pending_buf s1) -> v = ds_pending s1 + zlength l ->
  DRELh hb (set_pending (set_pending_buf s1 (arr_upd (ds_pending_buf s1) (ds_pending s1) l)) v)
           (set_pending (set_pending_buf s2 (arr_upd (ds_pending_buf s2) (ds_pending s2) l)) v).
Proof.
  intros hb s1 s2 l v DR Hpo Hp Hr Hv. subst v.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _). rewrite Ep.
  pose proof (DRELh_pblen _ _ _ DR) as L.
  apply pbuf_relh; [exact DR | apply arr_len_upd | rewrite !arr_len_upd; exact L | |].
  - rewrite Hpo, Z.add_0_l. apply agree_upd_grow; [| exact L | exact Hp | exact Hr].
    pose proof (DRELh_pb _ _ _ DR) as P. rewrite Hpo, Z.add_0_l in P. exact P.
  - apply agree_upd_same; [| exact L]. destruct DR as (_ & _ & _ & _ & _ & _ & _ & SB & _). exact SB.
Qed.

(** one [put_byte] (efl's [puts_rel] on one byte) *)
Lemma put_byte_relh : forall hb s1 s2 c, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= ds_pending s1 ->
  ds_pending s1 + 1 <= arr_len (ds_pending_buf s1) -> DRELh hb (put_byte s1 c) (put_byte s2 c).
Proof.
  intros hb s1 s2 c DR Hpo Hp Hr.
  destruct (puts_rel [c] hb s1 s2 DR (conj Hpo Hp) ltac:(rewrite zlength_cons, zlength_nil; lia)) as (R & _).
  exact R.
Qed.

(** a slice of two arrays that agree on it *)
Lemma arr_slice_nat_agree : forall n (a b : arr) o, (forall i, o <= i < o + Z.of_nat n -> arr_get b i = arr_get a i) ->
  arr_slice_nat b o n = arr_slice_nat a o n.
Proof.
  induction n as [|n IH]; intros a b o H; [reflexivity |]. cbn [arr_slice_nat].
  rewrite (H o) by lia. f_equal. apply IH. intros i Hi. apply H. lia.
Qed.

Lemma arr_slice_agree : forall (a b : arr) lo hi o n, agree lo hi a b -> lo <= o -> o + n <= hi ->
  arr_slice b o n = arr_slice a o n.
Proof.
  intros a b lo hi o n AG Ho Hn. unfold arr_slice. apply arr_slice_nat_agree. intros i Hi. apply AG. lia.
Qed.

(** [crc_pending] / [HCRC_UPDATE]: the crc of pending bytes both twins hold *)
Lemma crc_pending_relh : forall hb s1 s2 beg, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= beg ->
  DRELh hb (crc_pending s1 beg) (crc_pending s2 beg).
Proof.
  intros hb s1 s2 beg DR Hpo Hb. unfold crc_pending.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _).
  rewrite (DRELh_strm _ _ _ DR), Ep.
  destruct (Z.leb_spec (ds_pending s1 - beg) 0) as [Le | Gt].
  - unfold arr_slice. replace (Z.to_nat (ds_pending s1 - beg)) with O by lia. cbn [arr_slice_nat].
    apply set_strm_relh. exact DR.
  - rewrite (arr_slice_agree (ds_pending_buf s1) (ds_pending_buf s2) 0 (ds_pending s1) beg (ds_pending s1 - beg)).
    + apply set_strm_relh. exact DR.
    + pose proof (DRELh_pb _ _ _ DR) as P. rewrite Hpo, Z.add_0_l in P. exact P.
    + exact Hb.
    + lia.
Qed.

Lemma hcrc_update_relh : forall gzh hb s1 s2 beg, DRELh hb s1 s2 -> ds_pending_out s1 = 0 -> 0 <= beg ->
  DRELh hb (hcrc_update gzh s1 beg) (hcrc_update gzh s2 beg).
Proof.
  intros gzh hb s1 s2 beg DR Hpo Hb. unfold hcrc_update.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _). rewrite Ep.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s1)); [apply crc_pending_relh; assumption | exact DR].
Qed.

(* ===================================================================== *)
(** ** flush_pending with fewer than 8 bits in the bit buffer *)
(* ===================================================================== *)

Lemma ds_pending_set_pending : forall s v, ds_pending (set_pending s v) = v.
Proof. reflexivity. Qed.
Lemma po_norm : forall s q st p r,
  set_pending_out (set_pending (set_strm (set_pending_out s q) st) p) r = set_pending (set_strm (set_pending_out s r) st) p.
Proof. reflexivity. Qed.

(** a new output stream, pending_out and pending count, abstractly *)
Lemma pout_relh : forall hb s1 s2 q p st, DRELh hb s1 s2 -> agree q (q + p) (ds_pending_buf s1) (ds_pending_buf s2) ->
  DRELh hb (set_pending (set_strm (set_pending_out s1 q) st) p) (set_pending (set_strm (set_pending_out s2 q) st) p).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateDeqGz ()) [] "#86Up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000NS11Q11Q10Q!s7$6HS12g001oS13f5f4f3O3g00UZS14f3g00[jS15f3f2O2g00FhS16f5O1Q16f4O1O4g003DS17g003_S18g0049S19Q!s%~!s%J0Q10O2S1:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_g004YS1`O2S1ag005fS1bQ1`O1O2S1cQ!s3-d!s3/e!s3/fQ12O2S1gg007aS1h!yE%hf6O1O3Q!y@$97S1ig009QS1jg009mS1kg00;HS1l!sO$2Q1jQ!s:$<iS1m!s:%S1nO2Q18!zz%>IS1of6O1Q1of7O1O3pB1000Q17Q1n!sM+?iS1p!sM%p!sM47!sM+AHS1q!s1%B[S1rf5!tT%q!y^$r!tO%!u6$!sY%Q!sT'D6S1s!sT1s!sT=EOS1t!sT1t!sT:Q!|x%!sO,6!s}=HHS1u!sT1u!sT=IiS1v!sT1v!sT=KJS1w!sT1w!sT=LkS1x!sT1x!sT=NLS1y!sT1y!sT=OkS1z!sT1z!sT=QJS1{!sT1{!sT=RgS1|!sT1|!sT,!sQ0T@S1}!sQ1}!sQ'O2!s$9!t?$4g00VoS1~g00WMS20!zU%t!s,'5O1O4!sP%Q!sK$XkS21!sD%r!s,'!sK-g00ZJS22!sA%5Q!s0%g00\GS23!ta%!yM&!yc'!s`,]cS24!s`+4!s`&_CS25!s`?!tg%``S26!yz&Q!z8&!sG0b9S27!y?&Q!yU&!sG0cRS28!x\&Q!xr&4g00dlS29!}L+eES2:!sI%~O3!tp$f_S2;Q10p-0!~#'!s2/7g00g9S2<f0Q15g00hSS2=f8O1f9O2S2>g00j0S2?f8!w;%!s,$s!s,$20f8O1O6g00kKS2@f0Q2>Q!sQ's!s,'7O1O5O2i203InspB0120O2!tO%!xj93f8g01`iS2Ag01e:S2Bg01fTS2Cf7f5O2f3O2f4O2Q2AQ2BQ2Cf6!s=/O3f1!v2$gQ1hf7O1Q1h!ty$!{/%i!#6'$Q1lf9O!#6:'Q1m!s5%S2DO!#65%Q1of9O1Q1of:!#5a02D!sH'p!sH%p!sH3!|A1Q1r!tP$!#5y,!t;&E!#4x5s!sR1s!sR'F!sR6t!sR1t!sR'G!#5x7!sR06!sR'H!sR6u!sR1u!sR'I!sR6v!sR1v!sR'J!sR6w!sR1w!sR'K!sR6x!sR1x!sR'L!sR6y!sR1y!sR'M!sR6z!sR1z!sR'N!sR6{!sR1{!sR'O!sR6|!sR1|!sR'P!#5k0Q1}!sO1}!sO'Q!#5iBQ1~Q20!z1%t!s,'8!#34/Q21!s?%r!s,'!sF/22!s<%5!s0'23!tK%!x}&!y;'!sV+4!sV+!s0%25!sV@1~Q!#5A$!sB$u!sB47!xa&!xw'!sB/8!w}&!x;'4Q!#52&Q2:!s?%~O3O1Q!#5$?Q!#4{%Q2=f;O1f<O2S2RQ2?f;!vM%!s,$s!s,$20f;O1O6Q!#4l$!sL,s!s,':!#4l$!#4eF!#3a0:O!#3a/!s5$S2SO!#3a,:O1Q1o!tP$!#3a-S!#3a+!sH$p!sH3!z5+2E!yX'r!t/%!zR/2F!sC's!sC6G!sC't!sC6H!sC'6!sC6I!sC'u!sC6J!sC'v!sC6K!sC'w!sC6L!sC'x!sC6M!sC'y!sC6N!}~,!sC5O!}o,!sC5P!}`,!sC+!s@%Q!}Q,!s@&!xb7O!}N3!wv$t!s,'9!}N4!s?$r!s,'9!}N1:!|v&!s0%23!tH%!wK&!#7T&!}N-!sV'!s0%25!sV@!}N+!sB$u!sB47!w\&!#78&!}N4!sB$!#6T$!}N1!s?$!}NR<O1f=O2S2TQ2?f<!vM%!s,$s!s,$20f<!}N-!sL,s!s,';!}NIQ13f<!#>e+;f9O2f7O2f8!#>|-:!s=/O3f0!~$0<O!~$0!s5$!}}/!t`$of=!}[2!sV'=!se%!~1'=O!~1$>!#>lB!tD&!s5'!sl$S2U!#9l5s!sR1s!sR'V!sR6t!sR1t!sR'W!sR66!sR16!sR'X!sR6u!sR1u!sR'Y!sR6v!sR1v!sR'Z!sR6w!sR1w!sR'[!sR6x!sR1x!sR'\!sR6y!sR1y!sR']!sR6z!sR1z!sR'^!sR6{!sR1{!sR'_!sR6|!sR1|!sR'`O!#>l3!sO0}!sO'a!#4DI!z1$t!s,'<!#4D3!s?$r!s,'<!#4D0=!#3l%!s0%23!tK%!x}&!y;'!#4D,!sV'!s0%25!sV@!#4D'!sB$u!sB47!xa&!xw'!#4D3!sB$!x;%!#4D0!s?$!#4DQ?O1f@O2S2bQ2?f?!vM%!s,$s!s,$20f?!#4D,!sL,s!s,'>!#4DJ!~~->O!~~0>O!~~$?!#>1:U!xu'r!s`%!#:o/V!sC's!sC6W!sC't!sC6X!sC'6!sC6Y!sC'u!sC6Z!sC'v!sC6[!sC'w!sC6\!sC'x!sC6]!sC'y!sC6^!}C,!sC5_!}4,!sC5`!|},!sC+!s@%a!|n,!s@&O!|i8!|k2!wv$t!s,'=!|k4!s?$r!s,'=!|k1>!|;&!s0%23!tH%!wK&!#6q&!|k-!sV'!s0%25!sV@!|k+!sB$u!sB47!w\&!#6U&!|k4!sB$!#5q$!|k1!s?$!|kR@O1fAO2S2cQ2?f@!vM%!s,$s!s,$20f@!|k-!sL,s!s,'?!|kGQ13f@!#=p+?f=O2f;O2f<!#>/->!s=/!#>/$!}E'@!}E1!tJ$pfA!#=EB!s]&!s5'AO1O2S2d!#8E5s!sR1s!sR'e!sR6t!sR1t!sR'f!sR66!sR16!sR'g!sR6u!sR1u!sR'h!sR6v!sR1v!sR'i!sR6w!sR1w!sR'j!sR6x!sR1x!sR'k!sR6y!sR1y!sR'l!sR6z!sR1z!sR'm!sR6{!sR1{!sR'n!sR6|!sR1|!sR'oO!#=E3!sO0}!sO'p!#3XIA!|&%A!|1+!#3X1!s?$r!s,'@!#3X0A!#3$%!s0%23!tK%!x}&!y;'!#3X,!sV'!s0%25!sV@!#3X'!sB$u!sB47!xa&!xw'!#3X3!sB$!x;%!#3X0!s?$!#3XQCO1fDO2S2qQ2?fC!vM%!s,$s!s,$20fC!#3X,!sL,s!s,'B!#3XH!#<m-d!xE'r!sd$!#9S0e!sC's!sC6f!sC't!sC6g!sC'6!sC6h!sC'u!sC6i!sC'v!sC6j!sC'w!sC6k!sC'x!sC6l!sC'y!sC6m!|k,!sC5n!|\,!sC5o!|M,!sC+!s@%p!|>,!s@&O!|;GB!xe%!s,&A!|;4!s?$r!s,'A!|;1B!|;+B!|;%B!{c'!s@$6!sV14!sV+!s0%25!sV@!|;+!sB$u!sB47!w\&!#5}&!|;4!sB$!#5A$!|;1B!|;VDO1fEO2S2rQ2?fD!vM%!s,$s!s,$20fD!|;-!sL,s!s,'C!|;EQ13fD!#<T+CfAO2f?O2f@!#<k-B!s=/!#<k$!#6i1r!t;$!#<=,D!y_3!|v+!sO0s!sO<t!sO1t!sO<6!sO16!sO<u!sO1u!sO<v!sO1v!sO<w!sO1w!sO<x!sO1x!sO<y!sO1y!sO<z!sO1z!sO<{!sO1{!sO<|!sO1|!sO,!sL/}!sL1}!sL'O!~YGE!{'%E!{2+!~Y2!s?$r!s,'D!~Y1E!~Y+E!~Y%E!tW%6!s@%6!sV14!sV+!s0%25!sV@!~Y+!sB$u!sB4!~Y$!sB$w!sB4!~Y$!sB$!wu%!~Y1E!~YVGO1fHO2S2sQ2?fG!vM%!s,$s!s,$20fG!~Y-!sL,s!s,'F!~YG!w`-F!t2%!s,&E!w`4!s?$r!s,'E!w`1F!w`+F!w`%F!w0'!s@$6!sV14!sV+!s0%25!sV@!w`+!sB$u!sB4!w`$!sB$w!sB4!w`$!sB$y!sB&!w`/F!w`VHO1fIO2S2tQ2?fH!vM%!s,$s!s,$20fH!w`-!sL,s!s,'G!w`CQ13fH!#6z+GfEO2fCO2fD!#79-F!s=/!#79$!x:'!td/!yM$!x:2I!x3%!s,&H!x:1I!x:+I!x:%I!wb'!s@$6!sV14!sV+!s0%25!sV@!x:+!sB$u!sB4!x:$!sB$w!sB4!x:$!sB$y!sB&!x:/I!x:VKO1fLO2S2uQ2?fK!vM%!s,$s!s,$20fK!x:-!sL,s!s,'J!x:E!w>-J!w7%J!wE+!w>/J!w>+J!w>%J!vf'!s@$6!sV14!sV+!s0%25!sV@!w>+!sB$u!sB4!w>$!sB$w!sB4!w>$!sB$y!sB&!w>/J!w>VLO1fMO2S2vQ2?fL!w>%!s,$s!s,$20fL!w>-!sL,s!s,'K!w>AQ13fL!|9,KfIO2fGO2fH!|P/J!s=/!|P/1!t5%r!s,'K!wp1M!wp+M!wp%M!w@'!s@$6!u3$!wp-!sV'!s0%25!sV@!wp+!sB$u!sB4!wp$!sB$w!sB4!wp$!sB$y!sB&!wp/M!wpVOO1fPO2S2wQ2?fO!wp%!s,$s!s,$20fO!wp-!sL,s!s,'N!wpC!vt'N!vt+N!vt%N!vD'!s@$!vK$!vt/!sV'!s0%25!sV@!vt+!sB$u!sB4!vt$!sB$w!sB4!vt$!sB$y!sB&!vt/N!vtVPO1fQO2S2xQ2?fP!vt%!s,$s!s,$20fP!vt-!sL,s!s,'O!vt?Q13fP!{M,OfMO2fKO2fL!{d/N!s=/!{d'22!t0%5!s0'23!tY$!vv$!s@$6!tJ$!wN-Q!wN+Q!wN%Q!sV'!s@$!s]$!wN5!sB$u!sB4!wN$!sB$w!sB4!wN$!sB$y!sB&!wN/Q!wNVSO1fTO2S2yQ2?fS!wN%!s,$s!s,$20fS!wN-!sL,s!s,'R!wNA!vB'R!vB+R!vB%R!vB'!s@$!vI$!vB5!sB$u!sB4!vB$!sB$w!sB4!vB$!sB$y!sB&!vB/R!vBVTO1fUO2S2zQ2?fT!vB%!s,$s!s,$20fT!vB-!sL,s!s,'S!vB=Q13fT!zQ,SfQO2fOO2fP!zh/R!s=/!zh+4!t-%5!s0'25!tW$!vt$!s@$6!tH$!vt4U!vt%T!vt7!sB$w!sB4!vt$!sB$y!sB&!vt/U!vtVWO1fXO2S2{Q2?fW!vt%!s,$s!s,$20fW!vt-!sL,s!s,'V!vt?!uh1V!uh%U!uh7!sB$w!sB4!uh$!sB$y!sB&!uh/V!uhVXO1fYO2S2|Q2?fX!uh%!s,$s!s,$20fX!uh-!sL,s!s,'W!uh;Q13fX!yE,WfUO2fSO2fT!y\/V!s=/!#>+-!vB$!t2$u!t2$!vB4Y!vB%X!vB7!sB$y!sB&!vB/Y!vBV[O1f\O2S2}Q2?f[!vB%!s,$s!s,$20f[!vB-!sL,s!s,'Z!vB=!uJ1Z!uJ%Y!uJ7!sB$y!sB&!uJ/Z!uJV\O1f]O2S2~Q2?f\!uJ%!s,$s!s,$20f\!uJ-!sL,s!s,'[!uJ9Q13f\!xM,[fYO2fWO2fX!xd/Z!s=/!xd/!u|$!t0$w!t0$!u|4]!u|%\!u|4]!u|V_O1f`O2S30Q2?f_!u|%!s,$s!s,$20f_!u|,!sL-s!s,'^!u|;!u+1^!u+%]!u+4^!u+V`O1faO2S31Q2?f`!u+%!s,$s!s,$20f`!u+-!sL,s!s,'_!u+7Q13f`!wi,_f]O2f[O2f\!x$/^!s=/!x$/!u^$!t-$y!t-$!u^1a!u^VcO1fdO2S32Q2?fc!u^%!s,$s!s,$20fc!u^-!sL,s!s,'b!u^9!#dR3a!#:@$!s5'bO!#dR:!sO0s!sO<t!sO1t!sO<6!sO16!sO<u!sO1u!sO<v!sO1v!sO<w!sO1w!sO<x!sO1x!sO<y!sO1y!sO<z!sO1z!sO<{!sO1{!sO<|!sO1|!sO,!sL/}!sL1}!sL'!#Lf+!s$/Q13fd!{_,cfaO2f_O2f`!{v/b!s=/O3fM!yr3c!tA/rfd!u8:s!s@%!s5,eO1O2S33!yu8!sR0t!sR'4!yx8!sR06!sR'5!y{8!sR0u!sR'6!y~8!sR0v!sR'7!z%8!sR0w!sR'8!z+8!sR0x!sR'9!z/8!sR0y!sR':!z28!sR0z!sR';!z58!sR0{!sR'<!z88!sR0|!sR'=!z;5!sO0}!sO'>!z>=!t9'33!s\'sffO!yV234!sC't!sC65!sC'6!sC66!sC'u!sC67!sC'v!sC68!sC'w!sC69!sC'x!sC6:!wt,!sC5;!we,!sC5<!wV,!sC5=!wG,!sC+!s@%>!w8,!s@&!w393fh!~4,gfeO2fcO2fd!~K/f!s=/!#;C$!xQ/sfg!xQ/sfhO!~K9t!s@%!s5,i!xz%?!sR66!sR16!sR'@!sR6u!sR1u!sR'A!sR6v!sR1v!sR'B!sR6w!sR1w!sR'C!sR6x!sR1x!sR'D!sR6y!sR1y!sR'!$e`6z!sR1z!sR'!$e`6{!sR1{!sR'!$e`6|!sR1|!sR'HO!}w4!sO0}!sO'I!yh;!z[+?!sZ'tfjO!zx3@!sC'6!sC6A!sC'u!sC6B!sC'v!sC6C!sC'w!sC6D!wd,!sC5!$]`'y!sC6!$]`'z!sC6!$]`'{!sC6!$]`'|!sC,!s@%!$]]'}!s@'!vl73fl!}?,kfiO2fgO2fh!}V/j!s=/!}V5tfk!x0/tflO!}V96!s@%!s5,m!xY%!$jd6u!sR1u!sR'!$jd6v!sR1v!sR'!$jd6w!sR1w!sR'!$jd6x!sR1x!sR'!$jd6y!sR1y!sR'!$jd6z!sR1z!sR'P!sR6{!sR1{!sR'Q!sR6|!sR1|!sR'RO!}&4!sO0}!sO'S!y:9!z'+!$d''6fnO!zH3!$d''u!sC6!$d''v!sC6!$d''w!sC6!$d''x!sC6!$d''y!sC6!$d''z!sC6!$d-'{!sC6R!va,!sC+!s@%S!vR,!s@&!|a7p!|J,ofmO2fkO2fl!|a/n!s=/!|a56fo!wg/6fpO!|a9u!s@%!s5,q!x8%T!sR6v!sR1v!sR'!$_Y6w!sR1w!sR'!$_Y6x!sR1x!sR'!$_Y6y!sR1y!sR'!$_Y6z!sR1z!sR'!$_Y6{!sR1{!sR'!$_Y6|!sR1|!sR'[O!|54!sO0}!sO'\!xd7!yS+T!sV'ufrO!yp3!$X''v!sC6!$X''w!sC6!$X''x!sC6!$X''y!sC6!$X''z!sC6!$X''{!sC6!$X''|!sC,!s@%!$X$'}!s@'!{l5t!{U,sfqO2foO2fp!{l/r!s=/!{l5ufs!wF/uftO!{l9v!s@%!s5,u!wo%!$cs6w!sR1w!sR'!$cs6x!sR1x!sR'!$cs6y!sR1y!sR'`!{@8!sR0z!sR'a!{@8!sR0{!sR'b!{@8!sR0|!sR'c!{@5!sO0}!sO'd!x65!x{+!$]F'vfvO!y@3!$]F'w!sC6!$]F'x!sC6!$]F'y!sC6!$]I'z!sC6b!v2,!sC5c!u{,!sC+!s@%!$LO'}!s@'!zw3x!z`,wfuO2fsO2ft!zw/v!s=/!zw5vfw!v}/vfxO!zw9w!s@%!s5,y!wN%!$Xy6x!sR1x!sR'!$Xy6y!sR1y!sR'!$Xy6z!sR1z!sR'!$Xy6{!sR1{!sR'!$Xy6|!sR1|!sR'j!zK5!sO0}!sO'k!w`3!xK+!$Q='wfz!vx33!$Q='x!sC6!$Q='y!sC6!$Q='z!sC6!$Q='{!sC6!$Q='|!sC,!s@%!$Q:'}!s@'!z&1|!yk,{fyO2fwO2fx!z&/z!s=/!z&5wf{!v\/wf|O!z&9x!s@%!s5,}!w,%!$\Q6y!sR1y!sR'!$\Q6z!sR1z!sR'!$\Q6{!sR1{!sR'o!yV8!sR0|!sR'p!yV5!sO0}!sO'q!w21!ws+!$UP'xf~!vJ33!$UP'y!sC6!$UP'z!sC6!$UP'{!sC6!$US'|!sC,!s@%q!u-,!s@&!y5-p+01A!xy+p+01@f}O2f{O2f|!y;/~!s=/!y;5x!sa$!vD/!s8$AO!yA9y!sC+!s80B!vv%r!xs7!sX4z!sX-s!xy7!sX4{!sX-t!y#7!sX4|!sX-u!y,4!sU4}!sU-v!w-/!wm+r!uf0C!x54s!uT0!sF5t!uB0!sF5u!u00!sF+!sC%v!tv0!sC&!xy0E!xy0D!uE%2p!xJ$!s,$A!y&-!sk$!sI8!y65!ue$D!x_4EO!y69z!sC+!s80F!vy%w!x\;E!x\4!sX&x!x\;E!x\4!sX&y!x\8E!x\4!sU&z!vg,!wR+w!u20G!wr4x!tx0!sF5y!tf0G!x:1z!tT0G!x:,!x8&I!wm0H!ty%!wf$D!s,%E!x82G!sI8!x85!uC$H!wa4I!x8:{!sC+!s80J!vU%{!w^;I!w^4!sX&|!w^8I!w^4!sU&}!v3'!vt+{!tV0K!w<4|!tD0K!w<1}!t20!sC&!w:+M!vo0L!tU%!vh$H!s,%I!w:2K!sI8!w:5!ty$L!vc4M!w::|!sC+!s80N!v1%~!v`8M!v`4!sU%40!uW%!v>+~!sz0O!v>04!sz1!sC+!v<$Q!uq0P!t1%!uj$L!s,%M!v<2O!sI8!v<5!tW$P!ue4Q!ti0!tf/Q!ub4R!ub%1O3g01cgS4!$z^$gg00n[S43Q1fQ12Q43Q!%ar+!s4$d!s40c!s40a!s40_Q1`!s/$^!vH$3Q1]!s/'\!s/'[!s/'Z!s/'Y!s/'X!s/'W!s/'V!s/'U!s/'T!s/'S!s/'R!s/'Q!s/'P!s/'O!s/'N!s/'M!s/'L!s/'K!s/'J!s/'I!s/'H!s/'G!s/'F!s/'E!s/'D!s/'C!s/'B!s/'A!s/'@!s/'?!s/'>!s/'=!s/'<!s/';!s/':!s/'0!%Ym$o;S44!x7&g010VS45!xF'4S46!xd%!sH$PO4g012;S47!sH+g013TS48!s7/4oS49!s7/6JS4:!s7+Q2?!sC/7iS4;!s7/9DS4<!s7/:_S4=!s7/<?S4>!sv-0!sC/=YS4!t/0?7S4@!s7/@US4A!s7/B4S4B!sv,1l!sC/CTS4C!t;-!tX0E8S4D!s`-m!sC/FVS4E!s7/H;S4F!sq-:!sC/I^S4G!s7/K;S4H!s7/LZS4I!se-4!s2-5!sO/N9S4J!s7/OUS4K!s7/Q1S4L!s7/RPS4M!s7/SlS4N!s7/UGS4O!s7/VbS4P!tQ-1!sC/X?S4Q!s7/Y\S4R!s7/[;S4S!s7/\XS4T!s7/^5S4U!s7+p+01OO4!zz$!#3Y~!#3Y~!#3Y~!#3Y~!#3YMQ!#3T$SO1Q!#3O$SO1O4S4Vp!#3O/Q!#3J$!$LG$!#3E$!s2&9!s2-:!s2,!#3;$!s>&;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!~k%!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!~R%!s2&H!s2-I!sV-4!s2-!vs,Q!~C%!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2+p!}d%!#BA%!%QG+!sG'!%QJ+!s8+S4WO!%QP+!s=&!s0&T!%:a+S4XQ17Q4W!sQ'p!sQ+p!sQ4Y!tM$!#Ck1rp!#3Z%2!s80!tS$O3S4Z!sX4s!sX4s!sX0[!sX4t!sX4t!sX0\!sX46!sX46!sX0]!sX4u!sX4u!sX0^!sX4v!sX4v!sX0_!sX4w!sX4w!sX0`!sX4x!sX4x!sX0a!sX4y!sX4y!sX0b!sX4z!sX4z!sX0c!sX4{!sX4{!sX0d!#J%8!sX0|!sX0e!sU&41!sF'}!sF0fO2S4gO2S4hO2S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!t\$!$JD$!#4j&!yX,!yt-4S4s!sR-!}r'!{8,!{T-4S4t!sR%p+01QQ15!s-$p+01PO2!z,,!zI-4S4u!t,&!#42'!$]@$!s3'!#4=+!sh<v!to-6!zb,!z~-4S4w!sK-7!y{,!z?-4S4x!sK-8!y<,!yX-4S4y!$M\-!sH+!$M_Pp+01UO!vl$VO2S4z!#9u%U!wC+!s0$s!s0'!wk%U!$Mq+!sX1s!s01T!$Mz6S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2g00n>S56Q1g!z=$gQ19!#AQ%10f0!s4$!#AV+10f1!s9$d!s95c!s95a!s95_Q1`!s4,^!tB$!s4']!s40\!s40[!s40Z!s40Y!s40X!s40W!s40V!s40U!s40T!s40S!s40R!s40Q!s40P!s40O!s40N!s40M!s40L!s40K!s40J!s40I!s40H!s40G!s40F!s40E!s40D!s40C!s40B!s40A!s40@!s40?!s40>!s40=!s40<!s40;!s40:!s400!s4'f1i211pi221zn2001121000120122122!s:31!s:~!s:$1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:ci231b!s?63i241o!s?64!s:_i251c!s?65i261epB0126Q4!#S3~!#S3~!#S3~!#S3~!#S3I6Q22!#@B'Q23!s2,!#_B,Q!#_=,Q!#_8,Q!#_39Q!#_-,Q!#_%,Q!#^|,Q!#^w9Q!#^r,Q!#^m,Q!#^h,Q!#^c9Q!#^^9Q!#^Y9Q!#^T,Q!#^O9Q!#^J,Q!#^E,Q!#^@EQ!#^;,Q!#^6,Q!#^1,Q!#^+,Q!#^#,Q!#]z,Q!#]u9Q!#]p,Q!#]k,Q!#]f,Q!#]a,Q!#]\,g00leS5!xS/!}Y~!}Y~!}Y~!}Y~!}YNV!}Y&S!xm%3!s2,!#]Q~!#]Q~!#]Q~!#]Q~!#]Q~!#]Q5Q5!xN,S5!xN$JO6!#UD&!#3y&!#cn+O3Q!#NC~!#NC~!#NC~!#NC~!#NC~!#NC~!#NC~0f1f0!#M,2!#N9~!#N9~!#N9~!#N9~!#N9~!#N9~!#N9~!#N9~!#N9&!s:63!s:64!s:r5!#M}%58Q4!#z5~!#z5~!#z5~!#z5~!#z5WT!#z5'!%F=%2!s2-3!s2,!#Ci$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#Ci$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#Ci$!s2&H!s2-I!sV-4!s2-!vz-!#Ci$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!xB$K!#Ci+!#E}&!y@-!#Ci~!#Ci~!#Ci~!#Ci~!#Ci~!#Ci~!#Ciu!#C[4!#;7$!s:~1!s:~!s:~!s:~!s:21!s:~!s:~!s:~!s:v!#CG~!#CG39Q4!#CG~!#CG~!#CG~!#CG~!#CGWU!#=,'!%_t%2!s2-3!s2,!#CG$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#CG$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#CG$!s2&H!s2-I!sV-4!s2-!vz-!#CG$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!uf$L!#CG'!#IK'!y4-!#CG~!#CG~!#CG~!#CG~!#CG~!#CG~!#CGg!#C9~!#;y-!s:~!s:~!s:~!s:&1!s:~!s:~!s:~!s:v!#B}~!#B}3:Q4!#B}~!#B}~!#B}~!#B}~!#B}WV!#B}'V!#>,$2!s2-3!s2,!#B}$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#B}$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#B}$!s2&H!s2-I!sV-4!s2-!vz-!#B}$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!wv$M!#B}+!#Hu&!y$-!#B}~!#B}~!#B}~!#B}~!#B}~!#B}~!#B}Y!#Bo~!#Bo~!#Bo~!#Boz1!s:~!s:~!s:~!s:v!#B[~!#B[3;Q4!#B[~!#B[~!#B[~!#B[~!#B[WW!#B['!&<l$!#B[$!s2&3!s2,!#B[$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#B[$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#B[$!s2&H!s2-I!sV-4!s2-!vz-!#B[$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!wj$N!#z{+!#Bw&!xt-!#B[~!#B[~!#B[~!#B[~!#B[~!#B[~!#B[K!#BMm1!s:~!s:~!s:y1!s:~!s:~!s:~!s:v!#B9~!#B93<Q4!#B9~!#B9~!#B9~!#B9~!#B9WX!#B9'!&WG%2!s2-3!s2,!#<C$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#B9$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#B9$!s2&H!s2-I!sV-4!s2-!vz-!#B9$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!vJ$O!#B9+!#Gq&!xh-!#B9~!#B9~!#B9~!#B9~!#B9~!#B9~!#B9=!#B'~!#B'~!#B'~!#B'R1!s:~!s:~!s:~!s:v!#Ao~!#Ao3=Q4!#Ao~!#Ao~!#Ao~!#Ao~!#AoWY!#Ao'!&ol%2!s2-3!s2,!#Ao$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#Ao$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#Ao$!s2&H!s2-I!sV-4!s2-!vz-!#Ao$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!wR$P!#Ao+!#GC&!x\-!#Ao~!#Ao~!#Ao~!#Ao~!#Ao~!#Ao~!#Ao/!#Aa~!#Aa~!#Aa~!#Aa>1!s:~!s:~!s:~!s:v!#AM~!#AM3>Q4!#AM~!#AM~!#AM~!#AM~!#AMWZ!#AM'Z!#<U$2!s2-3!s2,!#AM$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#AM$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#AM$!s2&H!s2-I!sV-4!s2-!vz-!#AM$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!w:$Q!#AM+!#DE&!xP-!#AM~!#AM~!#AM~!#AM~!#AM~!#AM}!#A?~!#A?~!#A?~!#A?&1!s:~!s:~!s:~!s:v!#A'~!#A'3?Q4!#A'~!#A'~!#A'~!#A'~!#A'W[!#A''!'I^$!#A'$!s2&3!s2,!#A'$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#A'$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#A'$!s2&H!s2-I!sV-4!s2-!vz-!#A'$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%`y%!$U3'!#EO&!xD-!#A'~!#A'~!#A'~!#A'~!#A'~!#A'o!#@uY1!s:~!s:~!s:=1!s:~!s:~!s:~!s:v!#@a~!#@a3@Q4!#@a~!#@a~!#@a~!#@a~!#@aW\!#@a'!'b}%2!s2-3!s2,!#@a$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#@a$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#@a$!s2&H!s2-I!sV-4!s2-!vz-!#@a$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%ou%!#Zf'!#Ei&!x8-!#@a~!#@a~!#@a~!#@a~!#@a~!#@aa!#@S~!#@S~!#@S^1!s:~!s:~!s:~!s:v!#@?~!#@?3AQ4!#@?~!#@?~!#@?~!#@?~!#@?W]!#@?'!'z8%2!s2-3!s2,!#@?$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#@?$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#@?$!s2&H!s2-I!sV-4!s2-!vz-!#@?$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%l?%!#@?'!#E;&!x+-!#@?~!#@?~!#@?~!#@?~!#@?~!#@?S!#@1~!#@1~!#@1J1!s:~!s:~!s:~!s:v!#?u~!#?u3BQ4!#?u~!#?u~!#?u~!#?u~!#?uW^!#?u'^!#:}$2!s2-3!s2,!#?u$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#?u$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#?u$!s2&H!s2-I!sV-4!s2-!vz-!#?u$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%hU%!#?u'!#CQ&!wx-!#?u~!#?u~!#?u~!#?u~!#?u~!#?uE!#?g~!#?g~!#?g61!s:~!s:~!s:~!s:v!#?S~!#?S3CQ4!#?S~!#?S~!#?S~!#?S~!#?SW_!#?S'!+P|%2!s2-3!s2,!#?S$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#?S$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#?S$!s2&H!s2-I!sV-4!s2-!vz-!#?S$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%dk%!#?S'!#D7&!wl-!#?S~!#?S~!#?S~!#?S~!#?S~!#?S7!#?E~!#?E~1!s:~!s:~!s:~!s:v!#?1~!#?13DQ4!#?1~!#?1~!#?1~!#?1~!#?1W`!#?1'`!#:9$2!s2-3!s2,!#?1$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#?1$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#?1$!s2&H!s2-I!sV-4!s2-!vz-!#?1$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%a%%!$KQ'!#Ca&!w`-!#?1~!#?1~!#?1~!#?1~!#?1~!#?1%!#>{~!#>{j1!s:~!s:~!s:~!s:v!#>g~!#>g3EQ4!#>g~!#>g~!#>g~!#>g~!#>gWa!#>g'a!#9o$2!s2-3!s2,!#>g$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#>g$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#>g$!s2&H!s2-I!sV-4!s2-!vz-!#>g$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%]K%!#Vr'!#C3&!wT-!#>g~!#>g~!#>g~!#>g~!#>gw!#>Y~!#>YV1!s:~!s:~!s:~!s:v!#>E~!#>E3FQ4!#>E~!#>E~!#>E~!#>E~!#>EWb!#>E'b!#9M$2!s2-3!s2,!#>E$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#>E$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#>E$!s2&H!s2-I!sV-4!s2-!vz-!#>E$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%Ya%!#>E'!#B]&!wH-!#>E~!#>E~!#>E~!#>E~!#>Ei!#>7~!#>7B1!s:~!s:~!s:~!s:v!#={~!#={3GQ4!#={~!#={~!#={~!#={~!#={Wc!#={'c!#9'$2!s2-3!s2,!#={$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#={$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#={$!s2&H!s2-I!sV-4!s2-!vz-!#={$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%V'%!#={'!#B/&!w<-!#={~!#={~!#={~!#={~!#={[!#=m~!#=m-1!s:~!s:~!s:~!s:v!#=Y~!#=Y3HQ4!#=Y~!#=Y~!#=Y~!#=Y~!#=YWd!#=Y'd!#8a$2!s2-3!s2,!#=Y$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#=Y$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#=Y$!s2&H!s2-I!sV-4!s2-!vz-!#=Y$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%RM%!#=Y'!#AY&!w0-!#=Y~!#=Y~!#=Y~!#=Y~!#=YM!#=Kv1!s:~!s:~!s:~!s:v!#=7~!#=73IQ4!#=7~!#=7~!#=7~!#=7~!#=7We!#=7'e!#8?$2!s2-3!s2,!#=7$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#=7$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#=7$!s2&H!s2-I!sV-4!s2-!vz-!#=7$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%NW%!#=7&!#A''!v|-!#=7~!#=7~!#=7~!#=7~!#=7?!#=%b1!s:~!s:~!s:~!s:v!#<m~!#<m3JQ4!#<m~!#<m~!#<m~!#<m~!#<mWf!#<m'f!#7u$2!s2-3!s2,!#<m$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#8o$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#<m$!s2&H!s2-I!sV-4!s2-!vz-!#<m$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%Jy%!#R~'!#@U&!vp-!#<m~!#<m~!#<m~!#<m~!#<m1!#<_E!#8W<!s:~!s:~!s:~!s:f!#<K~!#<K3KQ4!#<K~!#<K~!#<K~!#<K~!#<KWg!#<K'g!#7S$2!s2-3!s2,!#<K$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#<K$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#<K$!s2&H!s2-I!sV-4!s2-!vz-!#<K$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%GC%!$m''!#@#&!vd-!#<K~!#<K~!#<K~!#<K~!#<=;!#:M~!#:M~!#:MC!s:~!s:T!#<%~!#<%3LQ4!#<%~!#<%~!#<%~!#<%~!#<%Wh!#<%'h!#71$2!s2-3!s2,!#<%$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#<%$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#<%$!s2&H!s2-I!sV-4!s2-!vz-!#<%$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%Ce%!#QN'!#?Q&!vX-!#<%~!#<%~!#<%~!#<%qf0!#6_/0!#8;O!s:~!s:~!s:~!s:>!#;_~!#;_3MQ4!#;_~!#;_~!#;_~!#;_~!#;_Wi!#;_'i!#6g$2!s2-3!s2,!#;_$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#;_$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#;_$!s2&H!s2-I!sV-4!s2-!vz-!#;_$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%@/%!#{v'!#>{&!vL-!#;_~!#;_~!#;_~!#;_c!#;Q~!#;Q~!#;Q~!#;Qc!#;=~!#;=3NQ4!#;=~!#;=~!#;=~!#;=~!#;=Wj!#;='j!#6E$2!s2-3!s2,!#;=$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#;=$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#;=$!s2&H!s2-I!sV-4!s2-!vz-!#;=$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%<Q%!#Ov'!#>M&!v@-!#;=~!#;=~!#;=~!#;=U!#;/~!#;/~!#;/~!#;/O!#:s~!#:s3OQ4!#:s~!#:s~!#:s~!#:s~!#:sWk!#:s'k!#5{$2!s2-3!s2,!#:s$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#:s$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#:s$!s2&H!s2-I!sV-4!s2-!vz-!#:s$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%8s%!#:s'!#=w&!v4-!#:s~!#:s~!#:s~!#:sG!#:e~!#:e~!#:e~!#:e;!#:Q~!#:Q3PQ4!#:Q~!#:Q~!#:Q~!#:Q~!#:QWl!#:Q'l!#5Y$2!s2-3!s2,!#:Q$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#:Q$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#:Q$!s2&H!s2-I!sV-4!s2-!vz-!#:Q$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%51%!$4A'!#=I&!v$-!#:Q~!#:Q~!#:Q~!#:Q9!#:C~!#:C~!#:C~!s%$!#:/~!#:/3QQ4!#:/~!#:/~!#:/~!#:/~!#:/Wm!#:/'m!#57$2!s2-3!s2,!#:/$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#:/$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#:/$!s2&H!s2-I!sV-4!s2-!vz-!#:/$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%1S%!#MZ'!#<s&!ut-!#:/~!#:/~!#:/~!#:/'!#9y~!#9y~!#9yo!#9e~!#9e3RQ4!#9e~!#9e~!#9e~!#9e~!#9eWn!#9e'n!#4m$2!s2-3!s2,!#9e$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#9e$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#6o$!s2&H!s2-I!sV-4!s2-!vz-!#9e$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%,u%!#9e'!#<E&!uh-!#9e~!#9e~!#9ey!#9W~!#9W~!#9W[!#9C~!#9C3SQ4!#9C~!#9C~!#9C~!#9C~!#9CWo!#9C'o!#4K$2!s2-3!s2,!#9C$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#9C$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#9C$!s2&H!s2-I!sV-4!s2-!vz-!#9C$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!%&?%!#9C'!#;o&!u\-!#9C~!#9C~!#9Ck!#95~!#95~!#95G!#8y~!#8y3TQ4!#8y~!#8y~!#8y~!#8y~!#8yV20!#8y&20!#4%$2!s2-3!s2,47!s2-8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,1l!s>-C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-4G!s2-H!s2-I!sV-4!s2-!vz-4J!s2-K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5!$~a%!#q-'!#?;'!uP,!#8y~!#8y~!#8y]!#8k~!#8k~!#8k3!#8W~!#8W3UQ4!#8W~!#8W~!#8W~!#8W~!#8WW1!#8W'1!#3_$2!s2-3!s2,!#8W$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#8W$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#8W$!s2&H!s2-I!sV-4!s2-!vz-!#8W$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5Vp+01h!#8W+!#:k&!uD-!#8W~!#8W~!#8WO!#8I~!#8I{!#85~!#853VQ4!#85~!#85~!#85~!#85~!#85W2!#85'2!#3=$2!s2-3!s2,!#85$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#85$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#85$!s2&H!s2-I!sV-4!s2-!vz-!#85$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5Wp+01i!#[a+!#:=&!u8-!#85~!#85~!#85A!#8#~!#8#g!#7k~!#7k3WQ4!#7k~!#7k~!#7k~!#7k~!#7kW3!#7k'3!~s%2!s2-3!s2,!#7k$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#7k$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#7k$!s2&H!s2-I!sV-4!s2-!vz-!#5Y$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5Xp+01j!#7k+!#9g&!u+-!#7k~!#7k~!#7k3!#7]~!#7]S!#7I~!#7I3X!~j$!#7I~!#7I~!#7I~!#7I~!#7IT4!#7I'4!~Q%2!s2-3!s2,!#7I$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#7I$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#7I$!s2&H!s2-I!sV-4!s2-!vz-!#7I$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5Yp+01k!#7I+!#99&!tx-!#7I~!#7I~!#7;~!#7;B!#7#~!#7#3Y!~H$!#7#~!#7#~!#7#~!#7#~!#7#T5!#7#'!2~e$!#7#$!s2&3!s2,!#7#$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#7#$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#7#$!s2&H!s2-I!sV-4!s2-!vz-!#7#$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5Zp+01l!#7#+!#8c&!tl-!#7#~!#7#s!#6q~!#6q'!#6]~!#6]3Z!}~$!#6]~!#6]~!#6]~!#6]~!#6]T6!#6]'6!}e%2!s2-3!s2,!#6]$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#6]$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#6]$!s2&H!s2-I!sV-4!s2-!vz-!#6]$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5[p+01m!#6]+!#85&!t`-!#6]~!#6]e!#6Os!#6;~!#6;3[!}\$!#6;~!#6;~!#6;~!#6;~!#6;T7!#6;'7!}C%2!s2-3!s2,!#6;$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#6;$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#6;$!s2&H!s2-I!sV-4!s2-!vz-!#6;$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5\!$SV$!#6;'!#7_&!tT-!#6;~!#6;W!#6,_!#5q~!#5q3\!}:$!#5q~!#5q~!#5q~!#5q~!#5qT8!#5q'!3Er%2!s2-3!s2,!#5q$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#5q$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#5q$!s2&H!s2-I!sV-4!s2-!vz-!#5q$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5]!$PN$!#5q'!#71&!tH-!#5q~!#5qI!#5cK!#5O~!#5O3]!|p$!#5O~!#5O~!#5O~!#5O~!#5OT9!#5O'!3Is%2!s2-3!s2,!#5O$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#5O$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#5O$!s2&H!s2-I!sV-4!s2-!vz-!#5O$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5^p+020!$MV+!#6[&!t<-!#5O'`!#5O0`!#5O4`!#5O4`!#5O4`!#5O4`!#5O/`!#5A9!#5,~!#5,3^!|N$!#5,~!#5,~!#5,~!#5,~!#5,T:!#5,':!|5%2!s2-3!s2,!#5,$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#5,$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#5,$!s2&H!s2-I!sV-4!s2-!vz-!#5,$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5_p+021!#5,%`!#6,+!t0-!#5,'!#42&!#52-!s:%!#574!s>&!#5<3!s>0c!s>:a!s>5!#5=7!#5%{_!|J$!#5%~!#5%~!#5%~!#5%~!#5%T;!#5%';!|1%2!s2-3!s2,!#5%$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#5%$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#5%$!s2&H!s2-I!sV-4!s2-!vz-!#5%$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5`p+022!#5%%!}D'!#5z&!t%-!#5-~!#5-3!#4ns!#4Z'!#3h$!#4Z~!#4Z~!#4Z~!#4Z~!#4ZT<!#4Z'!3f;%2!s2-3!s2,!#4Z$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#4Z$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#4Z$!s2&H!s2-I!sV-4!s2-!vz-!#4Z$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5ap+023!#4Z1!#5G&!su-!#4Zw!#4B_!#4-'a!{O$!#4-~!#4-~!#4-~!#4-~!#4-T=!#4-'!3iV%2!s2-3!s2,!#4-$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#4-$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#4-$!s2&H!s2-I!sV-4!s2-!vz-!#4-$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5bp+024!#4-1!#4g&!si-!#4-_!#3nK!#3Z'b!z{$!#3Z~!#3Z~!#3Z~!#3Z~!#3ZT>!#3Z'>!zb%2!s2-3!s2,!#3Z$!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!#3Z$!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!#3Z$!s2&H!s2-I!sV-4!s2-!vz-!#3Z$!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,S5cp+025!#3Z1!#4/&!s]-!#3Z'2!#3U02f0!#387!~|+c!zE$!~|~!~|~!~|~!~|~!~|Y?!~|+?!z+%2!s2-3!s2,!~|%!s2&8!s2-9!s2-:!sb-?!s>-;!s2-<!s2-=!s2->!sb-0!s>-!sn/@!s2-A!s2-B!s2,!~|%!s>&C!sz-!t:/D!sV-m!s>-E!s2-F!sb-!uN-!~|%!s2&H!s2-I!sV-4!s2-!vz-!~|%!s2&K!s2-L!s2-M!s2-N!s2-O!s2-P!t--1!s>-Q!s2-R!s2-S!s2-T!s2-U!s2,5!xN,p+026!~y&2!#3=+!sI-3!sB0?!sB+@!sB+!#3Y/@!s0+A!sG4T!s=&!s0&B!sG4S!s=&!s0&C!sG4R!s=&!s0&D!sG+!#jH&DO!#jH&E!sB+!#xk&E!#xk'F!sB-!w#%FO!$/X&G!sB/O!s8&!s0&H!sB/N!s8&!s0&I!sB/M!s8&!s0&J!sB/L!s8&!s0&K!sB/K!s8&!s0&L!sB/J!s8&!s0&M!uV/5!s8&!s0&N!sB/4!s8&!s0&O!sz/I!s8&!s0&P!sB/H!s8&!s0&Q!sB/G!s8&!s0&R!t>/:!s8&!s0&S!s^/F!s8&!s0&T!sB/E!s8&!s0&U!sB-!}o%UO!'3c%2V!s^/D!s8&!s0&W!tZ/=!s8&!s0&X!s^/C!s8&!s0&Y!t>/l!s8&!s0&Z!s^/B!s8&!s0&[!sB/A!s8&!s0&\!sB/@!s8&!s0&]!sB/?!s8&!s0&^!u:/0!s8&!s0&_!s^/>!s8&!s0&`!sB/=!s8&!s0&a!sB/<!s8&!s0&b!sB/;!s8&!s0&c!tZ/?!s8&!s0&d!s^/:!s8&!s0&e!sB/9!s8&!s0&f!sB/8!s8&!s0&g!sB/7!s8&!s0&h!tZ/3!s8&!s0&i!sB/2!s8&!s0&j!sz/5!s8&!s0&k!sB/4!s8&!s0&lO!2@a$dBS5dQ1gQ4!#@v~!#@v~!#@v~!#@v~!#@vW!&bO'2!&\[%e!xE%4S5f!xk%4S5g!yj&!sI&h!z=&!s5&i!zh&!s5&j!{;&!s5&k!{f&!s5&l!|9&!s5&m!|d&!s5&n!}7&!s5&o!}b&!s5&p!~5&!s5&q!~`&!s5&r!#33%!s5&s!#3^%!s5&t!#41%!s5&u!#4\%!s5&v!#5/%!s5&w!#5Z%!s5&x!#6,%!s5&y!#6X%!s5&z!#7'%!s5&{!#7V%!s5&|!#8%%!s5&}!#8T%!s5&~!#9#%!s5%6!#9\&!s5&!#9}&!s5&2!#:P%!s5&3!#:{%!s5&!#Aq&!s5&5!#;y%!s5&6!#<L%!s5&7!#<w%!s5&8!#=J%!s5&9!#=u%!s5&:!#>H%!s5&;!#>s%!s5&<!#?F%!s5&=!#?v%!s5&>!#@N%!s5&?!#@~%!s5&!wv$iO!2@2~!2@2~!2@2~!2@2~!2@2Y2!&[R'2!&U^$6!|o$kO4S6!|j$jO4S6C!#32%!sI&D!#32%!s5&E!#32%!s5&F!#32%!s5&G!#32%!s5&H!#32%!s5&I!#32%!s5&J!#32%!s5&K!#32%!s5&L!#32%!s5&M!#32%!s5&N!#32%!s5&O!#32%!s5&P!#32%!s5&Q!#32%!s5&R!#32%!s5&S!#32%!s5&T!#32%!s5&U!#32%!s5&V!#32%!s5&W!#32%!s5&X!#32%!s5&Y!#32%!s5&Z!#32%!s5&[!#32%!s5&\!#32%!s5&]!#32%!s5&^!#32%!s5&_!#32%!s5&`!#32%!s5&a!#32%!s5&b!#32%!s5&c!#32%!s5&d!#32%!s5&e!#32%!s5&f!#32%!s5&g!#32%!s5&h!#32%!s5&i!#32%!s5&j!#32%!s5&kp!#32$S6lQ6lQ56!#Yr$!22k%6mQ1gQ6mf!xc$jO1i271fpB0127!{,$fQ12Q6@O3S6n!s7-kO3S6oQ5dQ6mQ6n!s%$o!t'$fQ6m!t''p!sD$pf!{x%!#4N~!#4N~!#4N~!#4N~!#4N<!#4/$lO4S6qp!#49&r!#4/0s!#4/0t!#4/0u!#4/0v!#4/0w!#4/0x!#4/0y!#4/0z!#4/0{!#4/0|!#4/0}!#4/0~!#4//70!#4//71!#4//72!#4//73!#4//74!#4//75!#4//76!#4//77!#4//78!#4//79!#4//7:!#4//7;!#4//7<!#4//7=!#4//7>!#4//7?!#4//7@!#4//7A!#4//7B!#4//7C!#4//7D!#4//7E!#4//7F!#4//7G!#4//7H!#4//7I!#4//7J!#4/-O1!#3S1O2S7KQ7Kg01d`S7LQ6pQ7KO2O6!#3E'Q7KQ6@Q6kQ5d!s8$!/6d$!#3F+!#5:'lO1O4!sO$6!sC+1f!#4,%7MQ1fQ7Mf0!t_-!t]/!sw-?O3S7N!t54O3S7OQ5dQ7MQ7N!s%$O!t:$eQ7M!t5'P!sD$Pf0Q7J!t-9O2S7QQ7QQ7LQ7PQ7Q!ue+e!sb$QQ6?Q6j!ue$eQ6!/S-$!#5w+!#80'!ue&j!ue0e!tV'R!su$Rf0!wU-!t]/!sw->O3S7S!t54O3S7T!ue$RQ7S!s%$T!t:$dQ7R!t5'U!sD$Uf0Q7I!t-9O2S7VQ7V!ue$UQ7V!ue+!t$%VQ6>Q6i!ue$dQ6!/or$!#8P+!#:~'!ue&i!ue0d!tV'W!su$Wf0!zK-!t]/!sw-=O3S7X!t54O3S7Y!ue$WQ7X!s%$Y!t:$cQ7W!t5'Z!sD$Zf0Q7H!t-9O2S7[Q7[!ue$ZQ7[!ue+c!sb$[Q6=Q6h!ue$cQ6!05$$!#;%+!#=t'!ue&h!ue0c!tV'\!su$\f0!}A-!t]/!sw-<O3S7]!t54O3S7^!ue$\Q7]!s%$^!t:$aQ7\!t5'_!sD$_f0Q7G!t-9O2S7`Q7`!ue$_Q7`!ue+a!sb$`Q6<Q6g!ue$aQ6!0RX$_Q1`Q!#@e'!u`&g!s\$`Q1a!tL'a!sk$af0!#4,,!tS/!sm%;O3S7b!s~/O3S7c!uQ$aQ7b!s%$c!t'$_Q7!t'+!sD%df0Q7F!s|4O2S7eQ7e!uL$dQ7e!uL+_!s]$eQ6;Q6f!uL$_Q6!0p9$^Q10Q!#CB'!uL&f!s\$0Q1_!tG'f!sk$ff0!#6b,!tN/!sm%:O3S7g!s~/O3S7!yM$7fQ7g!s%$!y3%^Q7!#5;'i!sD$if0Q7E!s|4O2S7jQ7j!uL$iQ7j!uL+^!s]$jQ6:Q6e!uL$^Q6!16<$]!tL$d!#R'-!sJ$!uL%^!tG'k!sk$kf0!#9?,!tN/!sm%9O3S7l!s~/O3S7m!uL$kQ7l!s%$m!t'$]Q7k!t''n!sD$nf0Q7D!s|4O2S7oQ7o!uL$nQ7o!uL+]!s]$oQ69Q6d!uL$]Q6!1Ta$\!tL$c!#T`-!sJ$!uL%]!tG'p!sk$pf0!#;t,!tN/!sm%8O3S7q!s~/O3S7r!uL$pQ7q!s%$r!t'$\Q7p!t''s!sD$sf0Q7C!s|4O2S7tQ7t!uL$sQ7t!uL+\!s]$tQ68Q6!{L$1\Q6!1sP$[!tL$b!#W=-!sJ$!uL%!~4+u!sk$uf0!#>Q,!tN/!sm%7O3S7v!s~/O3S7w!uL$uQ7v!s%$w!t'$[Q7u!t''x!sD$xf0Q7B!s|4O2S7yQ7y!uL$xQ7y!uL+[!s]$yQ67Q6b!uL$[Q6!s_%Z!tL$a!#Yr-!sJ$!uL%[!tG'z!sk$zf0!#A-,!tN/!sm%6O3S7{!s~/O3S7|!uL$zQ7{!s%$|!t'$ZQ7z!t''}!sD$}f0Q7A!s|4O2S7~Q7~!uL$}Q7~!uL+Z!s]$~Q66Q6a!uL$ZQ6!2GF$Y!tL$`!#\O-!sJ$!uL%Z!tG&80Q1ZQ80f0!#Cc,!tN/!sm%5O3S81!s~/O3S82Q5dQ80Q81!s%$2!t'$YQ8!2\k%S83!sD$3f0Q7@!s|4O2S84Q84Q7LQ83Q84!uL+Y!s]$4Q65Q6`!uL$YQ65!s_$X!tL$_!#_+-!sJ$!uL%Y!tG'5!sk$5f0!#F@,!tN/!sm%4O3S86!s~/O3S87!uL$5Q86!s%$7!t'$XQ85!t''8!sD$8f0Q7?!s|4O2S89Q89!uL$8Q89!uL+X!s]$9Q64Q6_!uL$XQ6!#_;$W!tL$^!#aa-!sJ$!uL%X!tG':!sk$:f0!#Hu,!tN/!sm%3O3S8;!s~/O3S8<!uL$:Q8;!s%$<!t'$WQ8:!t''=!sD$=f0Q7>!s|4O2S8>Q8>!uL$=Q8>!uL+W!s]$>Q63Q6^!uL$WQ63!s_$V!tL$]!#d>-!sJ$!uL%!#A%&8?!sk$?f0!#KR,!tN/!sm%2O3S8@!s~/O3S8A!uL$?Q8@!s%$A!t'$VQ8?!t''B!sD$Bf0Q7=!s|4O2S8CQ8C!uL$BQ8C!uL+V!s]$CQ62Q6]!uL$VQ6!#c~$U!tL$\!#fs-!sJ$!uL%V!tG'D!sk$Df0!#N/,!tN/!sm%1O3S8E!s~/O3S8F!uL$DQ8E!s%$F!t'$UQ8D!t''G!sD$Gf0Q7<!s|4O2S8HQ8H!uL$GQ8H!uL+U!s]$HQ61Q6\!uL$UQ6!~4%T!tL$[!#iP-!sJ$!uL%U!tG'I!sk$If0!#Pd,!tN/!sm%0O3S8J!s~/O3S8K!uL$IQ8J!s%$K!t'$TQ8I!t''L!sD$Lf0Q7;!s|4O2S8MQ8M!uL$LQ8M!uL+T!s]$MQ6!u7$5dQ1TQ6!#V}$S!tL$Z!#l,-!sJ$!uL%T!tG'N!sk$Nf0!#SA,!tN/!sm$5~O3S8O!s~/O3S8P!uL$NQ8O!s%$P!t'$SQ8N!t''Q!sD$Qf0Q7:!s|4O2S8RQ8R!uL$QQ8R!uL+S!s]$RQ5~Q6Z!uL$SQ5~!s_$R!tL$Y!#nb-!sJ$!uL%S!tG'S!sk$Sf0!#Uv,!tN/!sm$5}O3S8T!s~/O3S8U!uL$SQ8T!s%$U!t'$RQ8!t'+V!sD$Vf0Q79!s|4O2S8WQ8W!uL$VQ8W!uL+R!s]$WQ5}Q6Y!uL$RQ5}!s_$Q!tL$X!#q?-!sJ$!uL%!#Ov&8X!sk$Xf0!#XS,!tN/!sm$5|O3S8Y!s~/O3S8!vf$8XQ8Y!s%$!vQ%QQ8!#6_'[!sD$[f0Q78!s|4O2S8\Q8\!uL$[Q8\!uL+Q!s]$\Q5|Q6X!uL$QQ5|!s_$P!tL$W!#st-!sJ$!uL%Q!tG']!sk$]f0!#[0,!tN/!sm$5{O3S8^!s~/O3S8_!uL$]Q8^!s%$!#9,$PQ8!#E;&8`!sD$`f0Q77!s|4O2S8aQ8a!uL$`Q8a!uL+P!s]$aQ5{Q6W!uL$PQ5!#@h$O!tL$V!#vQ-!sJ$!uL%P!tG'b!sk$bf0!#]e,!tN/!sm$5zO3S8c!s~/O3S8d!uL$bQ8c!s%$!#Ga$OQ8b!t''e!sD$ef0Q76!s|4O2S8fQ8f!uL$eQ8f!uL+O!s]$fQ5zQ6V!uL$OQ5z!s_$N!tL$U!#y--!sJ$!uL%O!tG'g!sk$gf0!#`B,!tN/!sm$5yO3S8h!s~/O3S8i!uL$gQ8h!s%$!#Vj$NQ8!#j?&8j!sD$jf0Q75!s|4O2S8kQ8k!uL$jQ8k!uL+N!s]$kQ5yQ6!}r$1NQ5y!s_$M!tL$T!#{c-!sJ$!uL%!#4U'l!sk$lf0!#bw,!tN/!sm$5xO3S8m!s~/O3S8n!uL$lQ8m!s%$n!t'$MQ8l!t''o!sD$of0Q74!s|4O2S8pQ8p!uL$oQ8p!uL+M!s]$pQ5xQ6T!uL$MQ5x!s_$L!tL$S!#~@-!sJ$!uL%!#^k&8q!sk$qf0!#eT,!tN/!sm$5wO3S8r!s~/O3S8s!uL$qQ8r!s%$s!t'$LQ8q!t''t!sD$tf0Q73!s|4O2S8uQ8u!uL$tQ8u!uL+L!s]$uQ5wQ6S!uL$LQ5w!s_$K!tL$R!$$u-!sJ$!uL%L!tG'v!sk$vf0!#h1,!tN/!sm$5vO3S8!s~0O3S8x!uL$vQ8w!s%$x!t'$KQ8v!t''y!sD$yf0Q72!s|4O2S8zQ8z!uL$yQ8z!uL+K!s]$zQ5vQ6R!uL$KQ5!#OD$J!tL$Q!$'R-!sJ$!uL%K!tG'{!sk${f0!#jf,!tN/!sm$5uO3S8|!s~/O3S8}!uL${Q8|!s%$}!t'$JQ8{!t''~!sD$~f0Q7!s|5O2S90Q90!uL$~Q90!uL+JQ8{Q90Q5uQ6Q!uL$JQ5u!s_$I!tL$P!$-/-!sJ$!uL%J!tG&91Q1JQ91f!#mC-!tN/!sm$5tO3S92!s~/O3S93Q5dQ91Q92!s%$!$QD$IQ91!t''4!sD$4f0Q70!s|4O2S95Q95Q7LQ94Q95!uL+I!s]$5Q5tQ6P!uL$IQ5t!s_$H!tL$O!$0d-!sJ$!uL%!#C1&9!sk%6f0!#ox,!tN/!sm$5sO3S9!s7-6OO3S98!uL$6Q97!s%$8!t'$HQ96!t''9!sD$9f0Q6~!s|4O2S9:Q9:!uL$9Q9:!uL+H!s]$:Q5sQ6O!uL$HQ5s!s_$G!tL$N!$3A-!sJ$!uL%H!tG';!sk$;f0!#rU,!tN/!sm$5rO3S9<!s~/O3S9=!uL$;Q9<!s%$=!t'$GQ9;!t''>!sD$>f0Q6}!s|4O2S9?Q9?!uL$>Q9?!uL+G!s]$?Q5rQ6N!uL$GQ5!#4Z$F!tL$M!$5v-!sJ$!uL%G!tG'@!sk$@f0!#u2,!tN/!sm$5qO3S9A!s~/O3S9B!uL$@Q9A!s%$B!t'$FQ9@!t''C!sD$Cf0Q6|!s|4O2S9DQ9D!uL$CQ9D!uL+F!s]$DQ5qQ6M!uL$FQ5!#]x$E!tL$L!$8S-!sJ$!uL%F!tG'E!sk$Ef0!#wg,!tN/!sm$5pO3S9F!s~/O3S9G!uL$EQ9F!s%$G!t'$EQ9E!t''H!sD$Hf0Q6{!s|4O2S9IQ9I!uL$HQ9I!uL+E!s]$IQ5pQ6L!uL$EQ5p!s_$D!tL$K!$;0-!sJ$!uL%!tG+J!sk$Jf0!#zD,!tN/!sm$5oO3S9K!s~/O3S9!t@$9JQ9K!s%$!t'%DQ9!#49'M!sD$Mf0Q6z!s|4O2S9NQ9N!uL$MQ9N!uL+D!s]$NQ5oQ6K!uL$DQ5o!s_$C!tL$J!$=e-!sJ$!uL%!#Qe&9O!sk$Of0!#|y,!tN/!sm$5nO3S9P!s~/O3S9Q!uL$OQ9P!s%$!#6_$CQ9!#Bm&9R!sD$Rf0Q6y!s|4O2S9SQ9S!uL$RQ9S!uL+C!s]$SQ5nQ6J!uL$CQ5!$,J$B!tL$I!$@B-!sJ$!uL%C!tG'T!sk$Tf0!$#V,!tN/!sm$5mO3S9U!s~/O3S9V!uL$TQ9U!s%$!#E;$BQ9!#QI&9W!sD$Wf0Q6x!s|4O2S9XQ9X!uL$WQ9X!uL+B!s]$XQ5mQ6I!uL$BQ5!#C6$A!tL$H!$Bw-!sJ$!uL%B!tG'Y!sk$Yf0!$&3,!tN/!sm$5lO3S9Z!s~/O3S9[!uL$YQ9Z!s%$!#So$AQ9!#_}&9\!sD$\f0Q6w!s|4O2S9]Q9]!uL$\Q9]!uL+A!s]$]Q5lQ6H!uL$AQ5!#lT$@!tL$G!$ET-!sJ$!uL%A!tG'^!sk$^f0!$+h,!tN/!sm$5kO3S9_!s~/O3S9`!uL$^Q9_!s%$!#bK$@Q9!#nY&9a!sD$af0Q6v!s|4O2S9bQ9b!uL$aQ9b!uL+@!s]$bQ5kQ6G!uL$@Q5k!s_$?!tL$F!$H1-!sJ$!uL%!#6{'c!sk$cf0!$/E,!tN/!sm$5jO3S9d!s~/O3S9e!uL$cQ9d!s%$!#q#$?Q9!#xP&9f!sD$ff0Q6u!s|4O2S9gQ9g!uL$fQ9g!uL+?!s]$gQ5jQ6F!uL$?Q5j!s_$>!tL$E!$Jf-!sJ$!uL%!#`A&9h!sk$hf0!$1z,!tN/!sm$5iO3S9i!s~/O3S9j!uL$hQ9i!s%$!$$I$>Q9h!t''k!sD$kf0Q6t!s|4O2S9lQ9l!uL$kQ9l!uL+>!s]$lQ5iQ6E!uL$>Q5!tL%=!tL$D!$MC-!sJ$!uL%>!tG'm!sk$mf0!$4W,!tN/!sm$5hO3S9n!s~/O3S9o!uL$mQ9n!s%$!$:X$=Q9!$:X&9p!sD$pf0Q6s!s|4O2S9qQ9q!uL$pQ9q!uL+=!s]$qQ5hQ6D!uL$=Q5!#Qj$<!tL$C!$Ox-!sJ$!uL%=!tG'r!sk$rf0!$74,!tN/!sm$5gO3S9s!s~/O3S9t!uL$rQ9s!s%$t!t'$<Q9r!t''u!sD$uf0Q6r!s|4O2S9vQ9v!uL$uQ9v!uL+<!s]$vQ5gQ6C!uL$<!s2&6C!u7'<!t2'w!sV$w!$?7$k!t40;!u2$fO3S9x!s7,6BO3S9y!u2$wQ9x!s%$y!s~$;Q9w!s~'z!sD$zf0Q6q!s|4O2S9{Q9{!u2$zQ9{!u2+;!s]${Q5fQ6B!u2$;!s2&6B!u2'!#E$'|!sV$|f!#A_&!t4-:!u2$eO3S9}!s7,6AO3S9~!u2$|Q9}!s%$~!s~$:Q9|!s~&:0Q9|Q:0f!sW$!s|3O2S:1Q:1Q7LQ:0Q:1!u2+:!s]$1Q5eQ6!#kO$;!sY$;Q1!2[?':f0f1!,=<0!s#%i281t!t9$8!u7/!$]D%!z>$S:2!uA/!sA&m!sA%!#M2$<!t<$<!t?$!wt$1;!t?;!t:-!sP$:2!$^t%!t:&4!sA-3!sA&!t:&5!|K&1<!s+$!1}h'<!t:F!sP$:4!$Y`/:6!sA-5!$@f/:!#t+$>!t7$>!t:$!~v$1=!t:F!sP$:6!$Ze/:!sA/7!$Ak/:9!t:$?!t7$?!t:$>!t:$>!t:F!sP$:8!$[j/::!sA-9!$Bp/:;!t:$@!t7$@!t:$?!t:$?!t:F!sP$::!$\o/:<!sA-;!$Cu/:!#NJ$A!t7$A!t:$@!t:$@!t:F!sP$:<!$]t/:>!sA-=!$Dz/:?!t:$B!t7$B!t:$A!t:$A!t:F!sP$:>!$^y/:@!sA-?!$F#/:!|s%C!t7$C!t:$B!t:$B!t:F!sP$:@!$_~/:B!sA-A!$G+/:!#68$D!t7$D!t:$C!t:$C!t:F!sP$:B!$a'/:D!sA-C!$H1/:!#<'$E!t7$E!t:$D!t:$D!t:F!sP$:D!$b0/:F!sA-E!$I6/:!#B3$F!t7$F!t:$E!t:$E!t:F!sP$:F!$c5/:H!sA-G!$J;/:!#H;$G!t7$G!t:$F!t:$F!t:F!sP$:H!$d:/:J!sA-I!$K@/:!#NC$H!t7$H!t:$G!t:$G!t:F!sP$:J!$e?/:L!sA-K!$LE/:!#TK$I!t7$I!t:$H!t:$H!t:F!sP$:L!$fD/:N!sA-M!$MJ/:!#ZS$J!t7$J!t:$I!t:$I!t:F!sP$:N!$gI/:P!sA-O!$NO/:!#Pz$K!t7$K!t:$J!t:$J!t:F!sP$:P!$hN/:R!sA-!$\]0:!#fc$L!t7$L!t:$K!t:$K!t:F!sP$:!#g\/S:T!sA-S!$PY/:!#lk$M!t7$M!t:$L!t:$L!t:F!sP$:T!$jX/:V!sA-U!$Q^/:!#rs$N!t7$N!t:$M!t:$M!t:F!sP$:V!$k]/:X!sA-W!$Rc/:!#x{$O!t7$O!t:$N!t:$N!t:%!%6l%1!t:8!sP$:X!$lb/:Z!sA-Y!$Sh/:!#R:$P!t7$P!t:$O!t:$O!t:F!sP$:Z!$mg/:\!sA-[!$Tm/:!$,3$Q!t7$Q!t:$P!t:$P!t:F!sP$:\!$nl/:!#y9,:]!$Ur/:!#y4$R!t7$R!t:$Q!t:$Q!t:F!sP$:^!$oq/:`!sA-_!$Vw/:!$9C$S!t7$S!t:$R!t:$R!t:F!sP$:`!$pv/:b!sA-a!$W|/:!$?K$T!t7$T!t:$S!t:$S!t:F!sP$:b!$q{/:d!sA-c!$Y%/:!#SR$U!t7$U!t:$T!t:$T!t:F!sP$:d!$s$/:f!sA-e!$Z-/:!$K[$V!t7$V!t:$U!t:$U!t:F!sP$:f!$t,/:h!sA-g!$[3/:!#zL$W!t7$W!t:$V!t:$V!t:F!sP$:h!$u2/:j!sA-i!$\8/:!$Xr$X!t7$X!t:$W!t:$W!t:F!sP$:j!$v7/:l!sA-k!$]=/:!$IF$Y!t7$Y!t:$X!t:$X!t:F!sP$:l!$w</:n!sA-m!$^B/:!#Tj$Z!t7$Z!t:$Y!t:$Y!t:F!sP$:n!$xA/:p!sA-o!$_G/:q!t:$[!t7$[!t:$Z!t:$Z!t:F!sP$:p!$yF/:r!sA-q!$`L/:!#{d$\!t7$\!t:$[!t:$[!t:F!sP$:r!$zK/:t!sA-s!$aQ/:u!t:$]!t7$]!t:$\!t:$\!t:F!sP$:t!${P/:v!sA-u!$bV/:!$J^$^!t7$^!t:$!&P]$]!t:F!sP$:v!$|U/:x!sA-w!$c[/:!#VD$_!t7$_!t:$!&C4$^!t:F!sP$:x!$}Z/:z!sA-y!$d`/:{!t:$a!t7$a!t:$!&6,$_!t:F!sP$:z!$~_/:|!sA-{!$ee/:!#||$c!t7$c!t:$!&%4,a!t?F!sU,:|!%#n/:~!sF3}!$fy/;0!tI$d!tF$d!tI$!%tg,c!tIF!sU,:~!%%&/;!$rh2;!$`h-4S;!$L<$e!tF$e!tI$!%hn,d!tIF!sU,;1!%&>/;3!sF32!$iI/;4!tI$f!tF$f!tI$!%]I,e!tIF!sU,;3!%'R/;5!sF34!$wf/;!#[Q$g!tF$!%RP-f!tDF!sP$;5!%G4%!t?$!s>-6!s>&!t7$p+02dO6!s$}!u=$0Q1;Q9~p+02k!s'$Q7LQ1!#aa%2!sS5<Q9yp+02j!s'$!sS,j!sS7=Q9t!#[M+!#[<+f4!sR5>Q9o!#Ze+!#ZT+f5!sR5?Q9j!#Y}+!#Yl+f!uT6@Q9e!#Y=+!#Y++f7!sR5AQ9`!#XU+!#XD+f8!sR5BQ9[!#Wm+!#W\+f9!sR5CQ9V!#W,+!#Vt+f:!sR5DQ9Q!#VE+!#V4+f;!sR5EQ9L!#U]+!#UL+f<!sR5FQ9G!#Tu+!#Td+f=!sR5GQ9B!#T5+!#S|+f>!sR5HQ9=!#SM+!#S<+f?!sR5IQ98!#Re+!#RT+f@!sR5JQ93!#Q}+!#Ql+fA!sR5KQ8}!#Q=+!#Q++fB!sR5LQ8x!#PU+!#PD+fC!sR5MQ8s!#Om+!#O\+fD!sR5NQ8n!#O,+!#Nt+fE!sR5OQ8i!#NE+!#N4+fF!sR5PQ8d!#M]+!#ML+fG!sR5QQ8_!#Lu+!#Ld+fH!sR5RQ8Z!#L5+!#K|+fI!sR5SQ8U!#KM+!#K<+fJ!sR5TQ8P!#Je+!#JT+fK!sR5UQ8K!#I}+!#Il+fL!sR5VQ8F!#I=+!#I++fM!sR5WQ8A!#HU+!#HD+fN!sR5XQ8<!#Gm+!#G\+fO!sR5YQ87!#G,+!#Ft+fP!sR5ZQ82!#FE+!#F4+fQ!sR5[Q7|!#E]+!#EL+fR!sR5\Q7w!#Du+!#Dd+fS!sR5]Q7r!#D5+!#C|+fT!sR5^Q7m!#CM+!#C<+fU!sR5_Q7h!#Be+!#BT+fV!sR2`Q1aQ7c!#A}+!#Al+fW!sR2!#@A'Q7^!#A8+!#@z+fX!sW:dQ7Y!#@F+!#@0+fY!sW:eQ7T!#?T+!#?>+fZ!sW:fQ7O!#>b+!#>L+f[!sW22Q1gQ6op+02i!s'$Q7LQ1!%Pf%2O6O6pB!#>P%!s+~!s+~!s+rf0O1i291HpB2129f0O1!s0~!s0~!s0~!s0~!s0kQ42Q4XQ55p+01F!s4$YQ54p+01B!s4$rQ53!s/$ZQ4qf]!s1$[Q4pfY!s1$\Q4ofU!s1$]Q4nfQ!s1$^Q4mfM!s1$_Q4lfI!s1$`Q4kfE!s1$aQ4jfA!s1$bQ4if=!s1$cQ4hf!ta%dQ4gf5!s1$eQ4ff1f0O4!s$9!sK$sQ52fy!s1$tQ51fu!s1$uQ50p+01!tY%vQ4~fm!s1$wQ4}fi!s1$xQ4|fe!s1$yQ4{faf`!t6:!4V'%!%[\~!%[\~!%[\~!%[\~!%[\V!4{_/Rp+01Q!4{X$O!s,%PO2S;!'2Y$Q;!',_%2!s0+3!s0'47!s0+8!s0+9!s0+:!sX+?!s:+;!s0+<!s0+=!s0+>!sX+0!s:+!sb,@!s0+A!s0+B!s0'1l!s:+C!sl+!t$,D!sN+m!s:+E!s0+F!sX+!u&+4G!s0+H!s0+I!sN+4!s0+!v@+4J!s0+K!s0+L!s0+M!s0+N!s0+O!s0+P!sv+1!s:+Q!s0+R!s0+S!s0+T!s0+U!s0'5!wV,!}9~!}9~!}9~!}9~!}9eS!}9:!',y$Q;!'%#%2!s0$S;9!}<&!s3$:O!}?%!'$g%8!s0+9!s0+:!sh+?!s:+;!s0+<!s0+=!s0+>!sX+0!t5&;O!}B%!sG&@!s0+A!s0+B!s0'1l!s[&<O!}E%!sr&!t-,D!sQ+m!sQ&=O!}H%!sG&F!s[+!u3%S;>O!}K%!sG&H!s0+I!sQ+4!sQ&?!}N&!s3$@O!}Q%!sT&K!s0+L!s0+M!s0+N!s0+O!s0+P!t-+1!sy&AO!}T%!sG&R!s0+S!s0+T!s0+U!s0'5!wk'O!4r_0;<!4rX';=O2S;B!4rQ,!y=5R!y6+!yK&S;CO1!sQ3T!sQ:DO!7-v/;B!t8'pQ!sm%pQ!sJ3!4ls2rQ;7O1S;E!4s2,!v7&FO!58O6s!#4D$!4s-+!u~%!sQ7t!t&&G!4s&,!t&&H!sW86!sW&I!4s%,!sW&J!sW8u!sW&K!4s$,!sW&L!sW8v!u42v!u4=w!t&&M!4rx,!t&&N!sW8x!t&2x!t&=y!t&&O!4rp,!t&&P!sW8z!t&2z!t&={!sQ2{!sQ=|!sQ2|!sQ-!sN/}!sN2}!sN+!5QZ+!s$1Q!4o-';;Q;HQ;GO!6BU,;AQ;FQ;E!s:+;9Q15Q;9Q;:O2Q;JQ;I!sB,?!sB$?Q;@!sB4!4q$$;LQ;K!s:07Q;NQ;M!s:08Q;PQ;OO!6?',;>!4pFR!}M0U!}}$!}F+!}[&S;Q!4pg+;RQ2?Q;QO1S;S!{e$QO1!|C$!s9$TQ20!s1$!4pe&;RQ;SQ;TQ1s!~`5!t94!6rWD!s$'e!5A_%TQ;8Q;7O3ei2:3Ldp!sc$:i2;3Lh!s3%;f1f0O!-tj$0!s#$12!s/&!sF$9i2<3Lbc!s3$<!sSE=3Lbd!s3$=!sSE>3Lb!%g+$>!sS+1!sS;?3Ld!t$%?!sSE@3Ld!t$%@!sSEA3Ll!t$%A!sSEB3Ll!t$%B!sSEC2Lb!s2$C!sRED2Lh!s2$D!sREE2L!x,%E!sREF2Lw!s2$F!sR=i2G3PRV!sM$Gi2H2FB!s2$H!x2EI2FD!s2$I!tYEJ2FL!s2$J!sREK2S!tR%K!sREL2P!sR%L!sREM3WIN!s3$M!sSEN2H!uS%N!sREO4LENS!s4$O!sT'1!sT<P2PM!s2$P!t$EQ2M!s~%Q!sRER4CORE!s4$R!tT=i2S1A!sK$Si2T2DR!s2$Ti2U2s!$T|$U!s+$1i2V1q!s1$Vi2W2s!#4,$Wi2X2s!$V`$Xi2Y2h!{L%Yo").
Qed.

(** efl's flush_pending_relG asks [8 * (pending_out + pending) + bi_valid <= 8 * buffer length], which a full
    buffer with a few bits breaks; below one byte bi_flush writes nothing, so the pending bytes alone must fit *)
Lemma flush_pending_relh : forall hb s1 s2, DRELh hb s1 s2 -> 0 <= ds_pending_out s1 -> 0 <= ds_pending s1 < 2 ^ 32 ->
  0 <= ds_bi_valid s1 < 8 -> 0 <= cs_avail_out (ds_strm s1) -> DRELh hb (flush_pending s1) (flush_pending s2).
Proof.
  intros hb s1 s2 DR Hpo Hp Hb Ho.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & Epo & _ & _ & Ebv & _).
  pose proof (DRELh_strm _ _ _ DR) as Est. pose proof (DRELh_pb _ _ _ DR) as PB.
  unfold flush_pending, tr_flush_bits.
  rewrite (bi_flush_small s1) by lia. rewrite (bi_flush_small s2) by lia.
  cbv zeta. dsc. rewrite Ep, Epo, Est. rewrite (wrap32_id (ds_pending s1)) by lia.
  set (len := if cs_avail_out (ds_strm s1) <? ds_pending s1 then cs_avail_out (ds_strm s1) else ds_pending s1).
  assert (Hl : 0 <= len <= ds_pending s1) by (subst len; destruct (Z.ltb_spec (cs_avail_out (ds_strm s1)) (ds_pending s1)); lia).
  destruct (Z.eqb_spec len 0) as [L0 | L0]; [exact DR |].
  rewrite (arr_slice_agree (ds_pending_buf s1) (ds_pending_buf s2) (ds_pending_out s1)
             (ds_pending_out s1 + ds_pending s1) (ds_pending_out s1) len PB) by lia.
  destruct (Z.eqb_spec (ds_pending s1 - len) 0) as [Z0 | Z0].
  - rewrite !po_norm. apply pout_relh; [exact DR |]. intros i Hi. lia.
  - apply pout_relh; [exact DR |]. apply (agree_mono _ _ _ _ _ _ PB); lia.
Qed.

(** the first twin's facts after flush_pending *)
Lemma flush_pending_ghr : forall s, GHR s ->
  GHR (flush_pending s) /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ ds_status (flush_pending s) = ds_status s /\ ds_gzindex (flush_pending s) = ds_gzindex s
  /\ ds_last_flush (flush_pending s) = ds_last_flush s /\ SF6 (flush_pending s) = SF6 s.
Proof.
  intros s G. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  rewrite SF6_flush_pending.
  unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s) by lia. cbv zeta. dsc.
  rewrite (wrap32_id (ds_pending s)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s)) as [Lt | Ge].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0]; [repeat split; first [assumption | reflexivity | lia] |].
    destruct (Z.eqb_spec (ds_pending s - cs_avail_out (ds_strm s)) 0) as [Z0 | Z0];
      unfold GHR, cs_emit; dsc; cbn [cs_avail_out cset_avail_out cset_total_out cset_out_rev];
      repeat split; first [reflexivity | lia].
  - destruct (Z.eqb_spec (ds_pending s) 0) as [P0 | P0]; [repeat split; first [assumption | reflexivity | lia] |].
    destruct (Z.eqb_spec (ds_pending s - ds_pending s) 0) as [Z0 | Z0]; [| lia].
    unfold GHR, cs_emit; dsc; cbn [cs_avail_out cset_avail_out cset_total_out cset_out_rev];
    repeat split; first [reflexivity | lia].
Qed.

(* ===================================================================== *)
(** ** The other header steps on the first twin *)
(* ===================================================================== *)

(** HCRC_UPDATE changes only the stream's check value *)
Lemma hcrc_update_fields : forall gzh s beg,
  ds_pending (hcrc_update gzh s beg) = ds_pending s /\ ds_pending_out (hcrc_update gzh s beg) = ds_pending_out s
  /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s
  /\ ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s
  /\ ds_last_flush (hcrc_update gzh s beg) = ds_last_flush s /\ SF6 (hcrc_update gzh s beg) = SF6 s.
Proof.
  intros gzh s beg. unfold hcrc_update, crc_pending.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)); [rewrite SF6_set_strm |]; repeat split; reflexivity.
Qed.

Lemma GHR_hcrc_update : forall gzh s beg, GHR s -> GHR (hcrc_update gzh s beg).
Proof.
  intros gzh s beg G. unfold hcrc_update, crc_pending.
  destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)); exact G.
Qed.

(** flush_pending never touches gzindex *)
Lemma flush_pending_gzindex : forall s, ds_gzindex (flush_pending s) = ds_gzindex s.
Proof.
  intros s. assert (B : ds_gzindex (bi_flush s) = ds_gzindex s).
  { unfold bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity |]. destruct (8 <=? ds_bi_valid s); reflexivity. }
  unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (_ =? 0); [exact B |]. destruct (_ =? 0); dsc; exact B.
Qed.

Lemma GHR_set_strm_adler : forall s a, GHR s -> GHR (set_strm s (cset_adler (ds_strm s) a)).
Proof. intros s a G. exact G. Qed.
Lemma GHR_set_strm : forall s st, GHR s -> cs_avail_out st = cs_avail_out (ds_strm s) -> GHR (set_strm s st).
Proof.
  intros s st G E. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold GHR. dsc. rewrite E. repeat split; first [assumption | lia].
Qed.
Lemma GHR_set_gzindex : forall s v, GHR s -> GHR (set_gzindex s v).
Proof. intros s v G. exact G. Qed.
Lemma GHR_set_last_flush : forall s v, GHR s -> GHR (set_last_flush s v).
Proof. intros s v G. exact G. Qed.
Lemma GHR_set_status : forall s v, GHR s -> GHR (set_status s v).
Proof. intros s v G. exact G. Qed.

(** a write of [n] bytes at pending with room for them *)
Lemma GHR_write : forall s l v, GHR s -> ds_pending_out s = 0 -> v = ds_pending s + zlength l ->
  v <= ds_pending_buf_size s -> GHR (set_pending (set_pending_buf s (arr_upd (ds_pending_buf s) (ds_pending s) l)) v).
Proof.
  intros s l v G Hpo Hv Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (0 <= zlength l) by (unfold zlength; lia).
  unfold GHR. cbn [ds_pending_out ds_pending ds_pending_buf_size ds_pending_buf ds_bi_valid ds_strm set_pending set_pending_buf].
  rewrite arr_len_upd. repeat split; lia.
Qed.

Lemma zlength_buf_take : forall l i n, 0 <= n -> zlength (buf_take l i n) = n.
Proof. intros l i n Hn. unfold buf_take, zlength. rewrite length_map, length_seq. lia. Qed.

(* ===================================================================== *)
(** ** EXTRA_STATE's copy loop *)
(* ===================================================================== *)

(** one trip of the loop that does not return: fill the buffer from the extra field, HCRC_UPDATE, advance gzindex,
    flush *)
Definition xtrip (gzh : gz_header) (s : deflate_state) (beg c : Z) : deflate_state :=
  let s := copy_extra gzh s c in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  let s := set_gzindex s (ds_gzindex s + c) in
  flush_pending s.

(** one trip, without let-ins (a [cbv zeta] of the let form cost its user a 9 s Qed) *)
Lemma extra_loop_S : forall f gzh s beg lft, extra_loop (S f) gzh s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    if negb (ds_pending (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) =? 0)
    then inr (set_last_flush (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) (-1))
    else extra_loop f gzh (xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) 0
           (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof. intros. unfold xtrip. reflexivity. Qed.   (* unfold first: a bare reflexivity takes 10 s, its Qed 9 s *)

Lemma xtrip_rel : forall gzh hb s1 s2 beg c, DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 ->
  ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 -> c = ds_pending_buf_size s1 - ds_pending s1 ->
  DRELh hb (xtrip gzh s1 beg c) (xtrip gzh s2 beg c) /\ ds_gzindex (xtrip gzh s2 beg c) = ds_gzindex (xtrip gzh s1 beg c)
  /\ GHR (xtrip gzh s1 beg c) /\ ds_status (xtrip gzh s1 beg c) = ds_status s1 /\ SF6 (xtrip gzh s1 beg c) = SF6 s1
  /\ ds_pending_buf_size (xtrip gzh s1 beg c) = ds_pending_buf_size s1.
Proof.
  intros gzh hb s1 s2 beg c DR Gz G Hpo Hbeg Hc.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold xtrip, copy_extra. cbv zeta. dsc. rewrite Ep, Epbs, Gz.
  set (l := buf_take (match gzh_extra gzh with Some l => l | None => [] end) (ds_gzindex s1) c).
  assert (Hl : zlength l = c) by (apply zlength_buf_take; lia).
  set (w1 := set_pending (set_pending_buf s1 (arr_upd (ds_pending_buf s1) (ds_pending s1) l)) (ds_pending_buf_size s1)).
  set (w2 := set_pending (set_pending_buf s2 (arr_upd (ds_pending_buf s2) (ds_pending s1) l)) (ds_pending_buf_size s1)).
  assert (DW : DRELh hb w1 w2).
  { pose proof (write_relh hb s1 s2 l (ds_pending_buf_size s1) DR Hpo G2 ltac:(lia) ltac:(lia)) as W.
    rewrite Ep in W. exact W. }
  assert (GW : GHR w1) by (apply GHR_write; [exact G | exact Hpo | lia | lia]).
  pose proof (hcrc_update_relh gzh hb w1 w2 beg DW Hpo ltac:(lia)) as DH.
  destruct (hcrc_update_fields gzh w1 beg) as (_ & _ & H1sz & H1st & H1gz & _ & H1sf).
  destruct (hcrc_update_fields gzh w2 beg) as (_ & _ & _ & _ & H2gz & _).
  rewrite H1gz, H2gz.
  change (ds_gzindex w1) with (ds_gzindex s1). change (ds_gzindex w2) with (ds_gzindex s2). rewrite Gz.
  set (g1 := set_gzindex (hcrc_update gzh w1 beg) (ds_gzindex s1 + c)).
  set (g2 := set_gzindex (hcrc_update gzh w2 beg) (ds_gzindex s1 + c)).
  assert (DG : DRELh hb g1 g2) by (apply set_gzindex_relh; exact DH).
  assert (GG : GHR g1) by (apply GHR_set_gzindex, GHR_hcrc_update; exact GW).
  pose proof GG as (GG1 & GG2 & GG3 & GG4 & GG5 & GG6 & GG7 & GG8).
  pose proof (flush_pending_relh hb g1 g2 DG GG1 ltac:(lia) GG6 GG7) as DF.
  destruct (flush_pending_ghr g1 GG) as (GF & Fsz & Fst & _ & _ & Fsf).
  split; [exact DF |]. split; [rewrite !flush_pending_gzindex; reflexivity |].
  split; [exact GF |]. split; [rewrite Fst; exact H1st |]. split; [rewrite Fsf; exact H1sf |].
  rewrite Fsz. exact H1sz.
Qed.

(** the loop: the twins take the same trips; a loop that ends leaves room for the rest of the field. Fuel: a trip
    from a full buffer copies nothing, every other trip at least one byte (the buffer holds 16 or more) *)
Lemma extra_loop_rel : forall f gzh hb s1 s2 beg lft,
  DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 -> ds_pending_out s1 = 0 ->
  0 <= beg <= ds_pending s1 -> 0 <= lft < 2 ^ 32 ->
  lft + 2 <= Z.of_nat f \/ (ds_pending s1 < ds_pending_buf_size s1 /\ lft + 1 <= Z.of_nat f) ->
  match extra_loop f gzh s1 beg lft, extra_loop f gzh s2 beg lft with
  | inl (t1, b1, l1), inl (t2, b2, l2) =>
      b2 = b1 /\ l2 = l1 /\ DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_pending_out t1 = 0
      /\ 0 <= b1 <= ds_pending t1 /\ 0 <= l1 < 2 ^ 32 /\ ds_pending t1 + l1 <= ds_pending_buf_size t1
      /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | inr t1, inr t2 =>
      DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | _, _ => False
  end.
Proof.
  induction f as [|f IH]; intros gzh hb s1 s2 beg lft DR Gz G Hpo Hbeg Hlft Hf.
  - exfalso. cbn [Z.of_nat] in Hf. lia.
  - pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
    pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
    rewrite !extra_loop_S. rewrite Ep, Epbs.
    destruct (Z.ltb_spec (ds_pending_buf_size s1) (ds_pending s1 + lft)) as [Lt | Ge].
    2: { clear IH Hf. abstract (refine (conj eq_refl (conj eq_refl (conj DR (conj Gz (conj G (conj Hpo _))))));
         repeat split; first [reflexivity | lia]). }
    rewrite (wrap32_id (ds_pending_buf_size s1 - ds_pending s1)) by lia.
    set (c := ds_pending_buf_size s1 - ds_pending s1).
    (* the next trip's fuel, in a small context: every lia that sees the disjunction Hf splits on it *)
    assert (Hf' : 1 <= c -> lft - c + 1 <= Z.of_nat f) by (clear - Hf G2 G3; subst c; rewrite Nat2Z.inj_succ in Hf; lia).
    assert (Hf0 : c = 0 -> lft + 1 <= Z.of_nat f) by (clear - Hf G2 G3; subst c; rewrite Nat2Z.inj_succ in Hf; lia).
    clear Hf.
    destruct (xtrip_rel gzh hb s1 s2 beg c DR Gz G Hpo Hbeg eq_refl) as (DT & Tgz & GT & Tst & Tsf & Tsz).
    set (t1 := xtrip gzh s1 beg c) in *. set (t2 := xtrip gzh s2 beg c) in *. clearbody t1 t2.
    pose proof (DRELh_eq2 _ _ _ DT) as (_ & _ & Etp & _).
    pose proof GT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
    rewrite Etp.
    destruct (Z.eqb_spec (ds_pending t1) 0) as [P0 | P0]; cbn [negb].
    + rewrite (wrap32_id (lft - c)) by lia.
      assert (Hfn : lft - c + 2 <= Z.of_nat f \/ (ds_pending t1 < ds_pending_buf_size t1 /\ lft - c + 1 <= Z.of_nat f)).
      { right. split; [lia |]. destruct (Z.eq_dec c 0) as [C0 | C0]; [rewrite C0; specialize (Hf0 C0); lia | apply Hf'; lia]. }
      specialize (IH gzh hb t1 t2 0 (lft - c) DT Tgz GT (T8 P0) ltac:(lia) ltac:(lia) Hfn).
      destruct (extra_loop f gzh t1 0 (lft - c)) as [[[u1 b1] l1] | u1];
        destruct (extra_loop f gzh t2 0 (lft - c)) as [[[u2 b2] l2] | u2]; try contradiction.
      * destruct IH as (Eb & El & DU & Ugz & GU & Upo & Ub & Ul & Ur & Ust & Usf).
        refine (conj Eb (conj El (conj DU (conj Ugz (conj GU (conj Upo (conj Ub (conj Ul (conj Ur (conj _ _))))))))));
          [rewrite Ust; exact Tst | rewrite Usf; exact Tsf].
      * destruct IH as (DU & Ugz & GU & Ust & Usf).
        refine (conj DU (conj Ugz (conj GU (conj _ _)))); [rewrite Ust; exact Tst | rewrite Usf; exact Tsf].
    + abstract (split; [apply set_last_flush_relh; exact DT |]; split; [exact Tgz |];
      split; [apply GHR_set_last_flush; exact GT |]; split; [exact Tst |]; rewrite SF6_set_last_flush; exact Tsf).
Qed.
(* the two [abstract]s: without them this Qed took 9 s (the kernel's conversions on the unreduced two-way match of the
   statement); with them it is instant *)

(* ===================================================================== *)
(** ** NAME_STATE / COMMENT_STATE's string loop *)
(* ===================================================================== *)

Lemma GHR_put_byte : forall s c, GHR s -> ds_pending_out s = 0 -> ds_pending s + 1 <= ds_pending_buf_size s ->
  GHR (put_byte s c).
Proof.
  intros s c G Hpo Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold GHR, put_byte. dsc. rewrite arr_len_set. repeat split; lia.
Qed.

(** the head of one trip: flush a full buffer first ([true]: it did not drain, return) *)
Definition str_pre (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state * Z * bool :=
  if ds_pending s =? ds_pending_buf_size s then
    if negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)
    then (set_last_flush (flush_pending (hcrc_update gzh s beg)) (-1), beg, true)
    else (flush_pending (hcrc_update gzh s beg), 0, false)
  else (s, beg, false).

Lemma str_loop_S : forall f gzh str s beg, str_loop (S f) gzh str s beg =
  match str_pre gzh s beg with
  | (s1, beg1, stop) =>
    if stop then inr s1
    else if buf_get str (ds_gzindex s1) =? 0
         then inl (put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) (buf_get str (ds_gzindex s1)), beg1)
         else str_loop f gzh str (put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) (buf_get str (ds_gzindex s1))) beg1
  end.
Proof. intros. unfold str_pre. reflexivity. Qed.

Lemma str_pre_rel : forall gzh hb s1 s2 beg, DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 ->
  ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 ->
  snd (fst (str_pre gzh s2 beg)) = snd (fst (str_pre gzh s1 beg)) /\ snd (str_pre gzh s2 beg) = snd (str_pre gzh s1 beg)
  /\ DRELh hb (fst (fst (str_pre gzh s1 beg))) (fst (fst (str_pre gzh s2 beg)))
  /\ ds_gzindex (fst (fst (str_pre gzh s2 beg))) = ds_gzindex (fst (fst (str_pre gzh s1 beg)))
  /\ GHR (fst (fst (str_pre gzh s1 beg))) /\ ds_status (fst (fst (str_pre gzh s1 beg))) = ds_status s1
  /\ SF6 (fst (fst (str_pre gzh s1 beg))) = SF6 s1 /\ ds_gzindex (fst (fst (str_pre gzh s1 beg))) = ds_gzindex s1
  /\ ds_pending_buf_size (fst (fst (str_pre gzh s1 beg))) = ds_pending_buf_size s1
  /\ (snd (str_pre gzh s1 beg) = false ->
      ds_pending_out (fst (fst (str_pre gzh s1 beg))) = 0
      /\ ds_pending (fst (fst (str_pre gzh s1 beg))) < ds_pending_buf_size (fst (fst (str_pre gzh s1 beg)))
      /\ 0 <= snd (fst (str_pre gzh s1 beg)) <= ds_pending (fst (fst (str_pre gzh s1 beg)))).
Proof.
  intros gzh hb s1 s2 beg DR Gz G Hpo Hbeg.
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  unfold str_pre. rewrite Ep, Epbs.
  destruct (Z.eqb_spec (ds_pending s1) (ds_pending_buf_size s1)) as [Full | NFull].
  - pose proof (hcrc_update_relh gzh hb s1 s2 beg DR Hpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh s1 beg G) as GH.
    destruct (hcrc_update_fields gzh s1 beg) as (_ & _ & H1sz & H1st & H1gz & _ & H1sf).
    destruct (hcrc_update_fields gzh s2 beg) as (_ & _ & _ & _ & H2gz & _).
    set (h1 := hcrc_update gzh s1 beg) in *. set (h2 := hcrc_update gzh s2 beg) in *.
    pose proof GH as (GH1 & GH2 & GH3 & GH4 & GH5 & GH6 & GH7 & GH8).
    pose proof (flush_pending_relh hb h1 h2 DH GH1 ltac:(lia) GH6 GH7) as DF.
    destruct (flush_pending_ghr h1 GH) as (GF & Fsz & Fst & Fgz & _ & Fsf).
    assert (Fgz2 : ds_gzindex (flush_pending h2) = ds_gzindex (flush_pending h1))
      by (rewrite !flush_pending_gzindex, H1gz, H2gz; exact Gz).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _).
    rewrite Efp.
    pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (Z.eqb_spec (ds_pending (flush_pending h1)) 0) as [P0 | P0]; cbn [negb fst snd].
    + refine (conj eq_refl (conj eq_refl (conj DF (conj Fgz2 (conj GF _))))).
      split; [exact (eq_trans Fst H1st) |]. split; [exact (eq_trans Fsf H1sf) |].
      split; [exact (eq_trans Fgz H1gz) |]. split; [exact (eq_trans Fsz H1sz) |].
      intros _. split; [exact (F8 P0) |]. lia.
    + refine (conj eq_refl (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj Fgz2
               (conj (GHR_set_last_flush _ _ GF) _))))).
      split; [exact (eq_trans Fst H1st) |].
      split; [exact (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf H1sf)) |].
      split; [exact (eq_trans Fgz H1gz) |]. split; [exact (eq_trans Fsz H1sz) |].
      intros E; discriminate E.
  - cbn [fst snd]. refine (conj eq_refl (conj eq_refl (conj DR (conj Gz (conj G _))))).
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    intros _. split; [exact Hpo |]. lia.
Qed.

(** the loop: the twins read the same bytes (the same gzindex) and take the same trips *)
Lemma str_loop_rel : forall f gzh str hb s1 s2 beg,
  DRELh hb s1 s2 -> ds_gzindex s2 = ds_gzindex s1 -> GHR s1 -> ds_pending_out s1 = 0 -> 0 <= beg <= ds_pending s1 ->
  match str_loop f gzh str s1 beg, str_loop f gzh str s2 beg with
  | inl (t1, b1), inl (t2, b2) =>
      b2 = b1 /\ DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_pending_out t1 = 0
      /\ 0 <= b1 <= ds_pending t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | inr t1, inr t2 =>
      DRELh hb t1 t2 /\ ds_gzindex t2 = ds_gzindex t1 /\ GHR t1 /\ ds_status t1 = ds_status s1 /\ SF6 t1 = SF6 s1
  | _, _ => False
  end.
Proof.
  induction f as [|f IH]; intros gzh str hb s1 s2 beg DR Gz G Hpo Hbeg.
  - cbn [str_loop]. abstract (exact (conj eq_refl (conj DR (conj Gz (conj G (conj Hpo (conj Hbeg (conj eq_refl eq_refl)))))))).
  - rewrite !str_loop_S.
    pose proof (str_pre_rel gzh hb s1 s2 beg DR Gz G Hpo Hbeg) as SP.
    destruct (str_pre gzh s1 beg) as [[a1 b1] c1]. destruct (str_pre gzh s2 beg) as [[a2 b2] c2]. cbn [fst snd] in SP.
    destruct SP as (Eb & Ec & DA & Agz & GA & Ast & Asf & _ & Asz & Hc). subst b2 c2.
    destruct c1.
    + abstract (exact (conj DA (conj Agz (conj GA (conj Ast Asf))))).
    + destruct (Hc eq_refl) as (Apo & Ap & Ab). clear Hc.
      pose proof GA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      rewrite Agz.
      set (v := buf_get str (ds_gzindex a1)).
      assert (DN : DRELh hb (put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v) (put_byte (set_gzindex a2 (ds_gzindex a1 + 1)) v)).
      { apply put_byte_relh; [apply set_gzindex_relh; exact DA | exact Apo | exact A2 | dsc; lia]. }
      assert (GN : GHR (put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v)).
      { apply GHR_put_byte; [apply GHR_set_gzindex; exact GA | exact Apo | dsc; lia]. }
      set (n1 := put_byte (set_gzindex a1 (ds_gzindex a1 + 1)) v) in *.
      set (n2 := put_byte (set_gzindex a2 (ds_gzindex a1 + 1)) v) in *.
      assert (Ngz : ds_gzindex n2 = ds_gzindex n1) by reflexivity.
      assert (Npo : ds_pending_out n1 = 0) by exact Apo.
      assert (Np : ds_pending n1 = ds_pending a1 + 1) by reflexivity.
      assert (Nst : ds_status n1 = ds_status s1) by exact Ast.
      assert (Nsf : SF6 n1 = SF6 s1) by exact Asf.
      clearbody n1 n2.
      destruct (Z.eqb_spec v 0) as [V0 | V0].
      * abstract (refine (conj eq_refl (conj DN (conj Ngz (conj GN (conj Npo (conj _ (conj Nst Nsf))))))); lia).
      * specialize (IH gzh str hb n1 n2 b1 DN Ngz GN Npo ltac:(lia)).
        destruct (str_loop f gzh str n1 b1) as [[u1 e1] | u1];
          destruct (str_loop f gzh str n2 b1) as [[u2 e2] | u2]; try contradiction.
        -- destruct IH as (Ee & DU & Ugz & GU & Upo & Ue & Ust & Usf).
           abstract (refine (conj Ee (conj DU (conj Ugz (conj GU (conj Upo (conj Ue (conj _ _)))))));
             [rewrite Ust; exact Nst | rewrite Usf; exact Nsf]).
        -- destruct IH as (DU & Ugz & GU & Ust & Usf).
           abstract (refine (conj DU (conj Ugz (conj GU (conj _ _)))); [rewrite Ust; exact Nst | rewrite Usf; exact Nsf]).
Qed.

(* ===================================================================== *)
(** ** The header states *)
(* ===================================================================== *)

Lemma RQg_none : forall hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (s1, None) (s2, None).
Proof. intros hb s1 s2 DR GE G Hpo. exact (conj eq_refl (conj DR (conj GE (conj G (conj eq_refl (fun _ => Hpo)))))). Qed.

Lemma RQg_sf6 : forall hb s0 t r1 r2, RQg hb t r1 r2 -> SF6 t = SF6 s0 -> RQg hb s0 r1 r2.
Proof. intros hb s0 t r1 r2 (E & D & GE & G & S & P) H. exact (conj E (conj D (conj GE (conj G (conj (eq_trans S H) P))))). Qed.

(** a status that does not read gzindex *)
Lemma GZE_other : forall s1 s2, ds_status s1 <> EXTRA_STATE -> ds_status s1 <> NAME_STATE -> ds_status s1 <> COMMENT_STATE ->
  GZE s1 s2.
Proof. intros s1 s2 H1 H2 H3 [E | [E | E]]; contradiction. Qed.

Lemma puts_fields : forall l s,
  ds_bi_valid (puts s l) = ds_bi_valid s /\ ds_pending_buf_size (puts s l) = ds_pending_buf_size s
  /\ ds_status (puts s l) = ds_status s /\ ds_gzindex (puts s l) = ds_gzindex s /\ ds_last_flush (puts s l) = ds_last_flush s.
Proof.
  induction l as [|c l IH]; intros s; [repeat split; reflexivity |]. cbn [puts].
  destruct (IH (put_byte s c)) as (B & Z & St & Gz & Lf). repeat split; [exact B | exact Z | exact St | exact Gz | exact Lf].
Qed.

(** the GZIP_STATE bytes from the header record (deflate.c 980-1001) *)
Definition gzg_bytes (gzh : gz_header) (s : deflate_state) : list Z :=
  [31; 139; 8;
   (if negb (gzh_text gzh =? 0) then 1 else 0) + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
     + (match gzh_extra gzh with Some _ => 4 | None => 0 end) + (match gzh_name gzh with Some _ => 8 | None => 0 end)
     + (match gzh_comment gzh with Some _ => 16 | None => 0 end);
   Z.land (gzh_time gzh) 255; Z.land (Z.shiftr (gzh_time gzh) 8) 255; Z.land (Z.shiftr (gzh_time gzh) 16) 255;
   Z.land (Z.shiftr (gzh_time gzh) 24) 255; gz_xfl s; Z.land (gzh_os gzh) 255]
  ++ match gzh_extra gzh with
     | Some _ => [Z.land (gzh_extra_len gzh) 255; Z.land (Z.shiftr (gzh_extra_len gzh) 8) 255]
     | None => []
     end.

Definition hcrc0 (gzh : gz_header) (s : deflate_state) : deflate_state :=
  if negb (gzh_hcrc gzh =? 0) then crc_pending s 0 else s.

Lemma gzip_header_g_eq : forall gzh s, ds_gzhead s <> 0 ->
  deflate_gzip_header_g gzh s =
    (set_status (set_gzindex (hcrc0 gzh (puts (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzg_bytes gzh s))) 0)
       EXTRA_STATE, None).
Proof.
  intros gzh s H. unfold deflate_gzip_header_g. destruct (Z.eqb_spec (ds_gzhead s) 0) as [E | _]; [contradiction |].
  unfold hcrc0, gzg_bytes. destruct (gzh_extra gzh); reflexivity.
Qed.

Lemma zlength_gzg_bytes : forall gzh s, zlength (gzg_bytes gzh s) <= 12.
Proof. intros gzh s. unfold gzg_bytes, zlength. destruct (gzh_extra gzh); cbn [length app]; lia. Qed.

(** GZIP_STATE without a header record: efl's gzip_s3_spec, then a flush *)
Lemma gzip_header_null_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  RQg hb s1 (deflate_gzip_header s1) (deflate_gzip_header s2).
Proof.
  intros hb s1 s2 DR G Hpo Hp. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  - rewrite !deflate_gzip_header_spec.
    destruct (gzip_s3_rel hb s1 s2 DR Hp Hpo ltac:(lia)) as (D3 & P3 & PO3 & L3 & A3 & S3).
    (* rewrite with these, never [change] then rewrite: that order made this Qed run past 10 minutes in the kernel *)
    assert (Z1 : ds_pending_buf_size (gzip_s3_spec s1) = ds_pending_buf_size s1) by reflexivity.
    assert (Z2 : ds_bi_valid (gzip_s3_spec s1) = ds_bi_valid s1) by reflexivity.
    assert (G3' : GHR (gzip_s3_spec s1)) by (unfold GHR; rewrite Z1, Z2, P3, PO3, L3, A3; lia).
    assert (St3 : ds_status (gzip_s3_spec s1) = BUSY_STATE) by reflexivity.
    set (g1 := gzip_s3_spec s1) in *. set (g2 := gzip_s3_spec s2) in *. clearbody g1 g2.
    pose proof G3' as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
    pose proof (flush_pending_relh hb g1 g2 D3 H1 ltac:(lia) H6 H7) as DF.
    destruct (flush_pending_ghr g1 G3') as (GF & Fsz & Fst & _ & _ & Fsf).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _).
    assert (GE : forall t1 t2, ds_status t1 = BUSY_STATE -> GZE t1 t2)
      by (intros t1 t2 E; apply GZE_other; rewrite E; discriminate).
    cbv zeta. rewrite Efp.
    destruct (Z.eqb_spec (ds_pending (flush_pending g1)) 0) as [P0 | P0]; cbn [negb].
    + abstract (refine (conj eq_refl (conj DF (conj (GE _ _ (eq_trans Fst St3)) (conj GF (conj (eq_trans Fsf S3) _)))));
      intros _; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 GF)))))) P0)).
    + abstract (refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GE _ _ (eq_trans Fst St3))
               (conj (GHR_set_last_flush _ _ GF) (conj (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf S3)) _)))));
      intros E; discriminate E).
Qed.

(** GZIP_STATE with a header record *)
Lemma gzip_header_rec_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  ds_gzhead s1 <> 0 -> RQg hb s1 (deflate_gzip_header_g gzh s1) (deflate_gzip_header_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR G Hpo Hp H0. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_gzhead _ _ _ DR) as Egh. pose proof (DRELh_strm _ _ _ DR) as Est.
  - rewrite !gzip_header_g_eq by (try rewrite Egh; exact H0).
    assert (EB : gzg_bytes gzh s2 = gzg_bytes gzh s1)
      by (unfold gzg_bytes, gz_xfl; rewrite (DRELh_level _ _ _ DR), (DRELh_strategy _ _ _ DR); reflexivity).
    rewrite EB, Est. pose proof (zlength_gzg_bytes gzh s1) as HL.
    assert (0 <= zlength (gzg_bytes gzh s1)) by (unfold zlength; lia).
    set (L := gzg_bytes gzh s1) in *. clearbody L.
    pose proof (set_strm_relh hb s1 s2 (cset_adler (ds_strm s1) crc32_init) DR) as D1.
    assert (RL : ds_pending (set_strm s1 (cset_adler (ds_strm s1) crc32_init)) + zlength L
                 <= arr_len (ds_pending_buf (set_strm s1 (cset_adler (ds_strm s1) crc32_init)))) by (dsc; lia).
    destruct (puts_rel L hb _ _ D1 (conj Hpo G2) RL) as (DP & POp & Pp & HFp).
    destruct (puts_fields L (set_strm s1 (cset_adler (ds_strm s1) crc32_init))) as (Bp & Zp & Stp & _ & _).
    set (u1 := puts (set_strm s1 (cset_adler (ds_strm s1) crc32_init)) L) in *.
    set (u2 := puts (set_strm s2 (cset_adler (ds_strm s1) crc32_init)) L) in *. clearbody u1 u2.
    assert (Usf : SF6 u1 = SF6 s1) by exact (f_equal snd HFp).
    unfold HF in HFp. dsc in HFp. dsc in Pp. dsc in Bp. dsc in Zp. injection HFp as Upo Ulen Ust _ _ _ _ _ _.
    destruct POp as (POu & _).
    assert (GU : GHR u1).
    { unfold GHR. rewrite Bp, Zp, Ulen, Ust, POu, Pp. cbn [cs_avail_out cset_adler]. lia. }
    assert (DH : DRELh hb (hcrc0 gzh u1) (hcrc0 gzh u2)).
    { unfold hcrc0. destruct (negb (gzh_hcrc gzh =? 0)); [apply crc_pending_relh; [exact DP | exact POu | lia] | exact DP]. }
    assert (GH : GHR (hcrc0 gzh u1)) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); exact GU).
    assert (SH : SF6 (hcrc0 gzh u1) = SF6 u1) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); reflexivity).
    assert (PH : ds_pending_out (hcrc0 gzh u1) = 0) by (unfold hcrc0, crc_pending; destruct (negb (gzh_hcrc gzh =? 0)); exact POu).
    abstract (refine (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj _ (fun _ => PH))))));
    exact (eq_trans SH Usf)).
Qed.

(** GZIP_STATE (deflate_core_g reaches it with an empty buffer: dinv's di_init) *)
Lemma gzip_header_g_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 -> ds_pending s1 = 0 ->
  RQg hb s1 (deflate_gzip_header_g gzh s1) (deflate_gzip_header_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR G Hpo Hp. pose proof (DRELh_gzhead _ _ _ DR) as Egh.
  destruct (Z.eq_dec (ds_gzhead s1) 0) as [H0 | H0]; [| exact (gzip_header_rec_rel gzh hb s1 s2 DR G Hpo Hp H0)].
  rewrite !deflate_gzip_header_g_null by (try rewrite Egh; exact H0).
  exact (gzip_header_null_rel hb s1 s2 DR G Hpo Hp).
Qed.

(** EXTRA_STATE *)
Lemma extra_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_extra_state gzh s1) (deflate_extra_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _ & _ & _ & _ & Epbs & _).
  unfold deflate_extra_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) EXTRA_STATE) as [EX | NEX]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; left; exact EX).
  destruct (gzh_extra gzh) as [ex |] eqn:EXT.
  2: { refine (conj eq_refl (conj (set_status_relh _ _ _ _ DR) (conj (fun _ => Gz) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Gz, Ep.
  set (lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s1)).
  pose proof (wrap32_range (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s1)) as Hlft. fold lft in Hlft.
  pose proof (extra_loop_rel (S (S (Z.to_nat lft))) gzh hb s1 s2 (ds_pending s1) lft DR Gz G Hpo ltac:(lia) Hlft
                ltac:(left; rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; lia)) as XL.
  destruct (extra_loop (S (S (Z.to_nat lft))) gzh s1 (ds_pending s1) lft) as [[[t1 b1] l1] | t1];
    destruct (extra_loop (S (S (Z.to_nat lft))) gzh s2 (ds_pending s1) lft) as [[[t2 b2] l2] | t2]; try contradiction.
  - destruct XL as (Eb & El & DT & Tgz & GT & Tpo & Tb & Tl & Tr & Tst & Tsf). subst b2 l2.
    pose proof GT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
    pose proof (DRELh_eq2 _ _ _ DT) as (_ & _ & Etp & _).
    unfold copy_extra. rewrite EXT, Tgz, Etp. dsc. rewrite ?Etp.
    set (l := buf_take ex (ds_gzindex t1) l1).
    assert (Hl : zlength l = l1) by (apply zlength_buf_take; lia).
    assert (DW : DRELh hb (set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1))
                          (set_pending (set_pending_buf t2 (arr_upd (ds_pending_buf t2) (ds_pending t1) l)) (ds_pending t1 + l1))).
    { pose proof (write_relh hb t1 t2 l (ds_pending t1 + l1) DT Tpo T2 ltac:(lia) ltac:(lia)) as W. rewrite Etp in W. exact W. }
    assert (GW : GHR (set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1)))
      by (apply GHR_write; [exact GT | exact Tpo | lia | lia]).
    set (w1 := set_pending (set_pending_buf t1 (arr_upd (ds_pending_buf t1) (ds_pending t1) l)) (ds_pending t1 + l1)) in *.
    set (w2 := set_pending (set_pending_buf t2 (arr_upd (ds_pending_buf t2) (ds_pending t1) l)) (ds_pending t1 + l1)) in *.
    assert (Wpo : ds_pending_out w1 = 0) by exact Tpo.
    assert (Wst : ds_status w1 = ds_status s1) by exact Tst.
    assert (Wsf : SF6 w1 = SF6 s1) by exact Tsf.
    assert (Wp : ds_pending w1 = ds_pending t1 + l1) by reflexivity.
    clearbody w1 w2.
    pose proof (hcrc_update_relh gzh hb w1 w2 b1 DW Wpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh w1 b1 GW) as GH.
    destruct (hcrc_update_fields gzh w1 b1) as (_ & Hpo1 & _ & Hst & _ & _ & Hsf).
    refine (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj _ (fun _ => eq_trans Hpo1 Wpo)))))).
    exact (eq_trans Hsf Wsf).
  - destruct XL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

Lemma GZE_hcrc : forall t1 t2, ds_status t1 = HCRC_STATE -> GZE t1 t2.
Proof. intros t1 t2 E. apply GZE_other; rewrite E; discriminate. Qed.
Lemma GZE_busy : forall t1 t2, ds_status t1 = BUSY_STATE -> GZE t1 t2.
Proof. intros t1 t2 E. apply GZE_other; rewrite E; discriminate. Qed.

(** NAME_STATE *)
Lemma name_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_name_state gzh s1) (deflate_name_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _).
  unfold deflate_name_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) NAME_STATE) as [NM | NNM]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; right; left; exact NM).
  destruct (gzh_name gzh) as [nm |].
  2: { refine (conj eq_refl (conj (set_status_relh _ _ _ _ DR) (conj (fun _ => Gz) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Ep.
  pose proof (str_loop_rel (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) hb s1 s2 (ds_pending s1) DR Gz G Hpo
                ltac:(lia)) as SL.
  destruct (str_loop (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) s1 (ds_pending s1)) as [[t1 b1] | t1];
    destruct (str_loop (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) s2 (ds_pending s1)) as [[t2 b2] | t2];
    try contradiction.
  - destruct SL as (Eb & DT & Tgz & GT & Tpo & Tb & Tst & Tsf). subst b2.
    pose proof (hcrc_update_relh gzh hb t1 t2 b1 DT Tpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh t1 b1 GT) as GH.
    destruct (hcrc_update_fields gzh t1 b1) as (_ & Hpo1 & _ & _ & _ & _ & Hsf).
    exact (conj eq_refl (conj (set_status_relh _ _ _ _ (set_gzindex_relh _ _ _ _ _ DH)) (conj (fun _ => eq_refl)
             (conj (GHR_set_status _ _ (GHR_set_gzindex _ _ GH)) (conj (eq_trans Hsf Tsf) (fun _ => eq_trans Hpo1 Tpo)))))).
  - destruct SL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

(** COMMENT_STATE *)
Lemma comment_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_comment_state gzh s1) (deflate_comment_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _ & Ep & _).
  unfold deflate_comment_state. rewrite Es.
  destruct (Z.eqb_spec (ds_status s1) COMMENT_STATE) as [CM | NCM]; cbn [negb]; [| exact (RQg_none hb s1 s2 DR GE G Hpo)].
  assert (Gz : ds_gzindex s2 = ds_gzindex s1) by (apply GE; right; right; exact CM).
  destruct (gzh_comment gzh) as [cm |].
  2: { exact (conj eq_refl (conj (set_status_relh _ _ _ _ DR)
               (conj (GZE_hcrc (set_status s1 HCRC_STATE) (set_status s2 HCRC_STATE) eq_refl) (conj (GHR_set_status _ _ G)
               (conj (SF6_set_status _ _) (fun _ => Hpo)))))). }
  rewrite Ep.
  pose proof (str_loop_rel (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) hb s1 s2 (ds_pending s1) DR Gz G Hpo
                ltac:(lia)) as SL.
  destruct (str_loop (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) s1 (ds_pending s1)) as [[t1 b1] | t1];
    destruct (str_loop (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) s2 (ds_pending s1)) as [[t2 b2] | t2];
    try contradiction.
  - destruct SL as (Eb & DT & Tgz & GT & Tpo & Tb & Tst & Tsf). subst b2.
    pose proof (hcrc_update_relh gzh hb t1 t2 b1 DT Tpo ltac:(lia)) as DH.
    pose proof (GHR_hcrc_update gzh t1 b1 GT) as GH.
    destruct (hcrc_update_fields gzh t1 b1) as (_ & Hpo1 & _ & _ & _ & _ & Hsf).
    exact (conj eq_refl (conj (set_status_relh _ _ _ _ DH)
             (conj (GZE_hcrc (set_status (hcrc_update gzh t1 b1) HCRC_STATE) (set_status (hcrc_update gzh t2 b1) HCRC_STATE) eq_refl)
             (conj (GHR_set_status _ _ GH) (conj (eq_trans Hsf Tsf) (fun _ => eq_trans Hpo1 Tpo)))))).
  - destruct SL as (DT & Tgz & GT & Tst & Tsf).
    refine (conj eq_refl (conj DT (conj (fun _ => Tgz) (conj GT (conj Tsf _))))). intros E; discriminate E.
Qed.

(** HCRC_STATE, in three steps: room for the two CRC bytes, the bytes, then BUSY and a flush that must drain *)
Definition hcrc_room (s : deflate_state) : deflate_state * option Z :=
  if ds_pending_buf_size s <? ds_pending s + 2 then
    if negb (ds_pending (flush_pending s) =? 0) then need_room (flush_pending s) else (flush_pending s, None)
  else (s, None).
Definition hcrc_put (s : deflate_state) : deflate_state :=
  set_strm (put_byte (put_byte s (Z.land (cs_adler (ds_strm s)) 255)) (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255))
           (cset_adler (ds_strm s) crc32_init).
Definition hcrc_ph1 (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  if negb (gzh_hcrc gzh =? 0) then
    match hcrc_room s with (s3, Some rc) => (s3, Some rc) | (s3, None) => (hcrc_put s3, None) end
  else (s, None).
Definition hcrc_ph2 (s : deflate_state) : deflate_state * option Z :=
  if negb (ds_pending (flush_pending (set_status s BUSY_STATE)) =? 0)
  then need_room (flush_pending (set_status s BUSY_STATE))
  else (flush_pending (set_status s BUSY_STATE), None).

Lemma hcrc_state_other : forall gzh s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof.
  intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE); [contradiction | reflexivity].
Qed.

Lemma hcrc_state_eq : forall gzh s, ds_status s = HCRC_STATE ->
  deflate_hcrc_state gzh s = match hcrc_ph1 gzh s with (s2, Some rc) => (s2, Some rc) | (s2, None) => hcrc_ph2 s2 end.
Proof.
  intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [_ | N]; [| contradiction].
  cbn [negb]. unfold hcrc_ph1, hcrc_room, hcrc_put, hcrc_ph2.
  destruct (negb (gzh_hcrc gzh =? 0)); [| reflexivity].
  destruct (ds_pending_buf_size s <? ds_pending s + 2); [destruct (negb (ds_pending (flush_pending s) =? 0)) |]; reflexivity.
Qed.

Lemma hcrc_room_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  snd (hcrc_room s2) = snd (hcrc_room s1) /\ DRELh hb (fst (hcrc_room s1)) (fst (hcrc_room s2))
  /\ GHR (fst (hcrc_room s1)) /\ ds_status (fst (hcrc_room s1)) = ds_status s1 /\ SF6 (fst (hcrc_room s1)) = SF6 s1
  /\ (snd (hcrc_room s1) = None ->
      ds_pending_out (fst (hcrc_room s1)) = 0 /\ ds_pending (fst (hcrc_room s1)) + 2 <= ds_pending_buf_size (fst (hcrc_room s1))).
Proof.
  intros hb s1 s2 DR G Hpo. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_eq2 _ _ _ DR) as (_ & _ & Ep & _ & _ & _ & _ & Epbs & _).
  unfold hcrc_room. rewrite Ep, Epbs.
  destruct (Z.ltb_spec (ds_pending_buf_size s1) (ds_pending s1 + 2)) as [Lt | Ge].
  - pose proof (flush_pending_relh hb s1 s2 DR G1 ltac:(lia) G6 G7) as DF.
    destruct (flush_pending_ghr s1 G) as (GF & Fsz & Fst & _ & _ & Fsf).
    pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _). rewrite Efp.
    pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
    destruct (Z.eqb_spec (ds_pending (flush_pending s1)) 0) as [P0 | P0]; cbn [negb fst snd]; unfold need_room; cbn [fst snd].
    + refine (conj eq_refl (conj DF (conj GF (conj Fst (conj Fsf _))))). intros _. split; [exact (F8 P0) | lia].
    + refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GHR_set_last_flush _ _ GF)
               (conj Fst (conj (eq_trans (SF6_set_last_flush _ _) Fsf) _))))). intros E; discriminate E.
  - cbn [fst snd]. refine (conj eq_refl (conj DR (conj G (conj eq_refl (conj eq_refl _))))). intros _. split; [exact Hpo | lia].
Qed.

Lemma hcrc_put_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  ds_pending s1 + 2 <= ds_pending_buf_size s1 ->
  DRELh hb (hcrc_put s1) (hcrc_put s2) /\ GHR (hcrc_put s1) /\ ds_status (hcrc_put s1) = ds_status s1
  /\ SF6 (hcrc_put s1) = SF6 s1 /\ ds_pending_out (hcrc_put s1) = 0.
Proof.
  intros hb s1 s2 DR G Hpo Hr. pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (DRELh_strm _ _ _ DR) as Est.
  unfold hcrc_put. rewrite Est.
  set (a := cs_adler (ds_strm s1)).
  assert (D1 : DRELh hb (put_byte s1 (Z.land a 255)) (put_byte s2 (Z.land a 255)))
    by (apply put_byte_relh; [exact DR | exact Hpo | exact G2 | lia]).
  assert (G1' : GHR (put_byte s1 (Z.land a 255))) by (apply GHR_put_byte; [exact G | exact Hpo | lia]).
  assert (D2 : DRELh hb (put_byte (put_byte s1 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255))
                        (put_byte (put_byte s2 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255))).
  { apply put_byte_relh; [exact D1 | exact Hpo | unfold put_byte; dsc; lia | unfold put_byte; dsc; rewrite arr_len_set; lia]. }
  assert (G2' : GHR (put_byte (put_byte s1 (Z.land a 255)) (Z.land (Z.shiftr a 8) 255)))
    by (apply GHR_put_byte; [exact G1' | exact Hpo | unfold put_byte; dsc; lia]).
  split; [apply set_strm_relh; exact D2 |].
  (* through GHR_set_strm, not [exact G2']: that conversion took 74 s, its Qed 72 s *)
  split; [apply GHR_set_strm; [exact G2' | reflexivity] |]. split; [reflexivity |]. split; [reflexivity | exact Hpo].
Qed.

Lemma hcrc_ph2_rel : forall hb s1 s2, DRELh hb s1 s2 -> GHR s1 ->
  RQg hb s1 (hcrc_ph2 s1) (hcrc_ph2 s2).
Proof.
  intros hb s1 s2 DR G. unfold hcrc_ph2.
  pose proof (set_status_relh hb s1 s2 BUSY_STATE DR) as D1.
  pose proof (GHR_set_status s1 BUSY_STATE G) as G1.
  assert (Bst : ds_status (set_status s1 BUSY_STATE) = BUSY_STATE) by reflexivity.
  pose proof (SF6_set_status s1 BUSY_STATE) as Bsf.
  set (b1 := set_status s1 BUSY_STATE) in *. set (b2 := set_status s2 BUSY_STATE) in *. clearbody b1 b2.
  pose proof G1 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  pose proof (flush_pending_relh hb _ _ D1 H1 ltac:(lia) H6 H7) as DF.
  destruct (flush_pending_ghr _ G1) as (GF & Fsz & Fst & _ & _ & Fsf).
  pose proof (DRELh_eq2 _ _ _ DF) as (_ & _ & Efp & _). rewrite Efp.
  pose proof GF as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  assert (GEb : forall t2, GZE (flush_pending b1) t2) by (intros t2; apply GZE_busy; rewrite Fst; exact Bst).
  destruct (Z.eqb_spec (ds_pending (flush_pending b1)) 0) as [P0 | P0]; cbn [negb]; unfold need_room.
  - exact (conj eq_refl (conj DF (conj (GEb _) (conj GF (conj (eq_trans Fsf Bsf) (fun _ => F8 P0)))))).
  - refine (conj eq_refl (conj (set_last_flush_relh _ _ _ _ DF) (conj (GEb _) (conj (GHR_set_last_flush _ _ GF)
             (conj (eq_trans (SF6_set_last_flush _ _) (eq_trans Fsf Bsf)) _))))). intros E; discriminate E.
Qed.

(** HCRC_STATE *)
Lemma hcrc_state_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  RQg hb s1 (deflate_hcrc_state gzh s1) (deflate_hcrc_state gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo.
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _).
  destruct (Z.eq_dec (ds_status s1) HCRC_STATE) as [HC | NHC].
  2: { rewrite !hcrc_state_other by (try rewrite Es; exact NHC). exact (RQg_none hb s1 s2 DR GE G Hpo). }
  rewrite !hcrc_state_eq by (try rewrite Es; exact HC).
  unfold hcrc_ph1. destruct (negb (gzh_hcrc gzh =? 0)).
  2: { apply (RQg_sf6 hb s1 s1); [apply hcrc_ph2_rel; assumption | reflexivity]. }
  destruct (hcrc_room_rel hb s1 s2 DR G Hpo) as (Er & DR1 & GR & Rst & Rsf & Rn).
  destruct (hcrc_room s1) as [r1 [rc1 |]]; destruct (hcrc_room s2) as [r2 [rc2 |]]; cbn [fst snd] in *; try discriminate.
  - injection Er as ->. refine (conj eq_refl (conj DR1 (conj (GZE_hcrc _ _ (eq_trans Rst HC)) (conj GR (conj Rsf _))))).
    intros E; discriminate E.
  - destruct (Rn eq_refl) as (Rpo & Rr).
    destruct (hcrc_put_rel hb r1 r2 DR1 GR Rpo Rr) as (DP & GP & Pst & Psf & Ppo).
    apply (RQg_sf6 hb s1 (hcrc_put r1)); [apply hcrc_ph2_rel; assumption | exact (eq_trans Psf Rsf)].
Qed.

(* ===================================================================== *)
(** ** The header states of one call *)
(* ===================================================================== *)

(** deflate_core_g's header states after the zlib header: the tail of        's f3g_spec *)
Definition hdr_g (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_extra_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_name_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := deflate_comment_state gzh s in
  match r with Some rc => (s, Some rc) | None =>
  deflate_hcrc_state gzh s
  end end end end.

(** one step of the chain: a step that returns ends it, one that goes on hands the next step its premises *)
Lemma RQg_bind : forall hb s0 (X : deflate_state -> deflate_state * option Z)
                   (K : deflate_state -> deflate_state * option Z) s1 s2,
  RQg hb s0 (X s1) (X s2) ->
  (forall t1 t2, DRELh hb t1 t2 -> GZE t1 t2 -> GHR t1 -> ds_pending_out t1 = 0 -> SF6 t1 = SF6 s0 ->
     RQg hb s0 (K t1) (K t2)) ->
  RQg hb s0 (match X s1 with (s, Some rc) => (s, Some rc) | (s, None) => K s end)
            (match X s2 with (s, Some rc) => (s, Some rc) | (s, None) => K s end).
Proof.
  intros hb s0 X K s1 s2 R KR.
  destruct (X s1) as [a1 [rc1 |]]; destruct (X s2) as [a2 [rc2 |]];
    destruct R as (Er & DA & GA & HA & SA & PA); cbn [fst snd] in *; try discriminate.
  - injection Er as ->. exact (conj eq_refl (conj DA (conj GA (conj HA (conj SA PA))))).
  - exact (KR a1 a2 DA GA HA (PA eq_refl) SA).
Qed.

Lemma hdr_g_eq : forall gzh s, hdr_g gzh s =
  match (if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None)) with
  | (s, Some rc) => (s, Some rc)
  | (s, None) =>
    match deflate_extra_state gzh s with
    | (s, Some rc) => (s, Some rc)
    | (s, None) =>
      match deflate_name_state gzh s with
      | (s, Some rc) => (s, Some rc)
      | (s, None) =>
        match deflate_comment_state gzh s with
        | (s, Some rc) => (s, Some rc)
        | (s, None) => deflate_hcrc_state gzh s
        end
      end
    end
  end.
Proof.
  intros gzh s. unfold hdr_g.
  destruct (if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None)) as [a [rc |]]; [reflexivity |].
  destruct (deflate_extra_state gzh a) as [b [rc |]]; [reflexivity |].
  destruct (deflate_name_state gzh b) as [c [rc |]]; [reflexivity |].
  destruct (deflate_comment_state gzh c) as [d [rc |]]; reflexivity.
Qed.

(** S6.1: the gzip header states of one deflate call keep the twins related. Premises on the first twin: [GHR], an
    empty-from-the-front buffer, and at GZIP_STATE no pending bytes (dinv's di_init); the twins agree on gzindex where
    it is read *)
Theorem hdr_g_rel : forall gzh hb s1 s2, DRELh hb s1 s2 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  (ds_status s1 = GZIP_STATE -> ds_pending s1 = 0) ->
  RQg hb s1 (hdr_g gzh s1) (hdr_g gzh s2).
Proof.
  intros gzh hb s1 s2 DR GE G Hpo HG.
  pose proof (DRELh_eq2 _ _ _ DR) as (Es & _).
  rewrite !hdr_g_eq. rewrite Es.
  refine (RQg_bind hb s1 (fun s => if Z.eqb (ds_status s1) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None))
            _ s1 s2 _ _).
  - destruct (Z.eqb_spec (ds_status s1) GZIP_STATE) as [GZ | NGZ].
    + exact (gzip_header_g_rel gzh hb s1 s2 DR G Hpo (HG GZ)).
    + exact (RQg_none hb s1 s2 DR GE G Hpo).
  - intros t1 t2 DT GT HT PT ST.
    refine (RQg_bind hb s1 (deflate_extra_state gzh) _ t1 t2 _ _).
    { apply (RQg_sf6 hb s1 t1); [apply extra_state_rel; assumption | exact ST]. }
    intros u1 u2 DU GU HU PU SU.
    refine (RQg_bind hb s1 (deflate_name_state gzh) _ u1 u2 _ _).
    { apply (RQg_sf6 hb s1 u1); [apply name_state_rel; assumption | exact SU]. }
    intros v1 v2 DV GV HV PV SV.
    refine (RQg_bind hb s1 (deflate_comment_state gzh) _ v1 v2 _ _).
    { apply (RQg_sf6 hb s1 v1); [apply comment_state_rel; assumption | exact SV]. }
    intros w1 w2 DW GW HW PW SW.
    apply (RQg_sf6 hb s1 w1); [apply hcrc_state_rel; assumption | exact SW].
Qed.

(** the same in efl's terms (DREL, HWL, RQo), with the facts the next call needs *)
Corollary hdr_g_RQo : forall gzh s1 s2, DREL s1 s2 -> HWL s1 -> GZE s1 s2 -> GHR s1 -> ds_pending_out s1 = 0 ->
  (ds_status s1 = GZIP_STATE -> ds_pending s1 = 0) ->
  RQo (hdr_g gzh s1) (hdr_g gzh s2) /\ GZE (fst (hdr_g gzh s1)) (fst (hdr_g gzh s2)) /\ GHR (fst (hdr_g gzh s1))
  /\ (snd (hdr_g gzh s1) = None -> ds_pending_out (fst (hdr_g gzh s1)) = 0).
Proof.
  intros gzh s1 s2 DR HW GE G Hpo HG.
  destruct (hdr_g_rel gzh 0 s1 s2 DR GE G Hpo HG) as (E & D & GE' & G' & S & P).
  exact (conj (conj E (conj D (HWL_by _ _ HW S))) (conj GE' (conj G' P))).
Qed.
