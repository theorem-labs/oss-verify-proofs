(*         (C, the arm budget;                   ): push (arm 10) keeps the budget, one frame up. deflate()'s bound is
   C''s ZdCpTopU.cprime_deflate_ok, span' + la' <= max (span + la) 2^16 + |inb|, under RDI_DEFLATE's premises; the
   stream's part of them is [Pdef] (what the slot's srep_def and LibRepU's zt_slot_ok give: [PSd] at every def slot),
   the call's part is read off the arm's program (stage's bytes and length, the bounded out_cap, the flush table, the
   patch-14x guard). want_def hands out a stream with [Pdef] (a slot's, or the fresh one deflateInit2_ builds). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate DeflateApi2
  DeflateGz DeflInitLib DeflateHdrpDef.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate DeflateApi2 DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZDefStatus.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdNoGuardU.   (*           r2: the guards' premises from the represented stream *) From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdCpTopU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdCpParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateInv Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Export BudKeepB.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BudKeepC () := KReplay.lz_vm "#$45I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blkI!ssf<DeflateState5cstrm00I8!t#U7DslZlib2zt00!u{,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!vZ?2!sD=8positive01!sKG!spH3!t[@1!uX82eq!xQi!w\0:cs_next_in!tD29Datatypes4list!tJzout_revK!tJA1!tJg;DeflInitLib3sLM!szg6ZIface:Z_DEFLATED!|Ft=d!s3%_state!wMY4D17b7DslSpec8BudKeepC:sLM_factsBK!z0;1!|a<>pow_pos_nonneg!}1>t!sB<3pow!{S84True!~->:pow!tG&!zu<:comparison!sp>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!w5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!~2=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!sF<6option02!t3E6!sIE7!#8^=N!t28!uf65!xz<8B!v|&!sH6!{K-CZ!sT$Checker_sou!yW?bool00K!sFA1!t@A=!t@0!sR6!|G&4find!#3L<oppC;!#5lY2DU2Zd6ZdRepU;dsk_ranges4!sxi9dsk_legal!svi7dsk_sym!#<{s9ds_gzhead!#9Wl4Pdef!#<Um7zr_str!usu:zret_of_cs!t&t7ds!u'l!u~&4Z_OK!#AIr7!uz$!#AMo;zr_consumed!s}n9zr_output!s{n5zr_rc!usps_total_in!s}n<!s}+o!uvp8zs_adler!yns9rk!t#%'!u|rdata_type!yqoZ_UNKNOWN!u}s8sizes!|nj!#7`3w_size!#;h;6shiftl!tIt<ds_hash!tLA3add!tIt>ds_lit_buf!tK$!vtybits!vT}!t+x8ds_leve!x\u;!#:h$ategy!w6xmetho!#8xn5wrap8!tzt7ds_wrap!u{xstatus!#4,r:rk!t$&'!|9zmask!~a=sub!~axwindo!#5TA3mu!#5Q}!un$!t+s=!#6W'hif!#Y6=div!tJtCds_pending_buf_!#6]w:ds_sym_end!#\j73and!#a,X!#ME$:ZdRdiStmtU6rdi_r4!sr]9!sr$Def!#N<$rdi!v,g>!v,&HdrpDef4HDRPC!#j:]9hd_lookup!sl_8zt_head!#4/W!#Ol88hdrfactsC!xW77and_ind!|Qxlast_flush!t,xnice_matc!t,uBds!t$%_availabl!}:h7!t2&Ad!~O/heck!#ZgA2!~`x!uX$es!#ot?3!#9-wblock_start!#p|8or!#oXvINIT_STATE!t&uGZIP!t&z;EXTRA!u/{NAME!t&z=COMMEN!w:|HCRC!w:{ds_bi_valid!t'xsym_nextK!{f;1!s@<2!#7q76or!#7pZ!#=K-PostU8rdi_init!t888eq_ind_r!#q@?!#tj<8eqb_spec!#iU;7reflect!#s@=3eq!#FRg!#>G19HDRP_gzip!uq83not!tD|initI!#oYB!#5mg8GzHeader8gzh_name!#pyC!#mb+5Lists4List2In!t]p;gzh_comment!t#p9gzh_extra!yg<4la!#A>h!tC+=!tC+_lenC9!t%U4!s}$Prelim7zlength!y8,!wO%7ListDef6Forall00!zw89False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the record's facts deflate() reads with a non-NULL gzhead (RDI_DEFLATE's, word for word) *)
Definition hdrfacts (gzh : gz_header) (ds : deflate_state) : Prop :=
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l))
  /\ (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)).

(** the stream's part of RDI_DEFLATE's premises, over the table [t] that names its header record *)
Definition Pdef (t : zt) (z : zstrm) (ds : deflate_state) : Prop :=
  ZdRdiStmtU.rdi_r4 ds /\ ZdRdiDefU.dsk_rdi ds z
  /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31
  /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads t) (ds_gzhead ds)) ds
  /\ hdrfacts (hd_lookup (zt_heads t) (ds_gzhead ds)) ds.

(** what the facts ask of the state deflateInit2_ builds (the model state [sLM]) beyond its header: the four value
    ranges, legality, the symbol buffer, no header record.
    zlib 1.4 (      ,           ): this is DU/Zd/ZdInitOkU.sLM_facts without its block-list conjunct, PROVED HERE with
    that lemma's own proof. It is a fact of the model alone (DeflInitLib's scalars_LM / sizes_LM, cfg_nice_range) over
    ZdRepU's three definitions; ZdInitOkU sits above the deflateInit2_ walk on U (ZdInitRepU), which is being re-walked
    at 1.4, and this text needs nothing of that walk. *)
(* (ZdInitOkU.cfg_nice_range, the same way) *)
Lemma cfg_nice_rangeB : forall lv, 0 <= lv <= 9 -> 0 <= cfg_nice lv <= 258.
Proof.
  intros lv H. assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9)
    by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute; split; discriminate.
Qed.
Lemma sLM_factsB : forall g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s,
  s = sLM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED ->
  0 <= wr <= 2 -> 1 <= ml <= 9 -> 0 <= lv <= 9 -> -2^31 <= st0 < 2^31 ->
  ZdRepU.dsk_ranges4 s /\ ZdRepU.dsk_legal s /\ ZdRepU.dsk_sym s /\ ds_gzhead s = 0.
Proof.
  intros g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 s -> Hw Hm Hl Hs.
  pose proof (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & _ & BSZ & _ & _ & _ & _ & _ & _ & MA & MT & SN & BV & _ & _ & _ & LF & _ & _ & _ & _ & NM & _).
  pose proof (sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    as (_ & _ & LB & _ & _ & _ & SG & _ & _ & ST & GZ & _ & _ & _ & _ & PBS & _).
  pose proof (cfg_nice_rangeB lv Hl) as CN.
  assert (L0 : 0 < Z.shiftl 1 (ml + 6)) by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia).
  split; [unfold ZdRepU.dsk_ranges4; rewrite SG, LF, NM, MA; lia|].
  split; [unfold ZdRepU.dsk_legal; split; [unfold deflateStateCheck; rewrite ST; unfold rk_status'; destruct (wr =? 2); reflexivity|];
          rewrite MT, LF, ST, BV; try rewrite BSZ;
          unfold rk_status'; destruct (wr =? 2); unfold GZIP_STATE, INIT_STATE; lia|].
  split; [unfold ZdRepU.dsk_sym; rewrite SN, LB, PBS; lia|].
  exact GZ.
Qed.

(** the state deflateInit2_ builds has the facts, over any table (gzhead 0: no record is read) *)
Lemma sLM_Pdef : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat tb,
  9 <= wb9 <= 15 -> 1 <= meml <= 9 -> 0 <= lv <= 9 -> 0 <= strat <= 4 -> 0 <= wrp <= 2 ->
  cs_next_in cs = 0 -> cs_out_rev cs = [] ->
  Pdef tb (zr_strm (zret_of_cs (ds_strm (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED)) Z_OK))
          (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat Z_DEFLATED).
Proof.
  ltac2:(KReplay.run1z (kr_t_BudKeepC ()) [] "#'qFp%1p%2p%3p%4p%5p%6p'2p'3g0000S10Q10pB1000Q!s2Rg000NS11Q!s%-g001[!sK%!s%+g0034g0045S12g004PS13g004lS14g005JS15g005oS16Q16g006TS17O1O1S18!s,%9f4O2Q13f4Q14Q15!s%'!sL&:O1S1;O1S1<O2O2Q12Q13!sP$7O1!sa-9O2S1=!sG'g0079S1>f4O2S1?Q!s@+?!t8,8O1S1@!s{/>f9!sv%9!sG$6!tS+AO2O2g007WS1B!uo%81f;O1Q1>O3Q1Bg009MS1CQ10O1g009mf<!s/$;IS1D!s<$O3g00;iS1EfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8g00==S1FOAg00>SS1Gg00@4fH!s_B0g00AIS1HQ1Gf0O2f3f6f5g00AcS1IQ1A!w#'!vm$JO1S1KO2S1Lg00BKS1MQ1>Q1AO2S1N!v-%Q1KO2Q!s?$g00BgS1O!sm$!s]$PO2!yE%S1Q!s/'R!s^'!sl$Sg00CDS1Tg00C`S1U!sc%f1O3pB0000i202HapB0120S1VQ1SQ1T!si'!t-+pB1!sF$Wf1Q1Hg00DDg00Dj!t7'O2Q1NeO1S1XQ1Q!zY$Dg00EKS1YO1Q1CQ1Y!wS$F7Q10f1!x9$FUS1Z!wu'G3g00GWS!{H$!s8$HBS1\g00HaS1]Q1]g00IAS1^g00IaS1_Q!sQ&Q1\Q!sG$Q!sB$JES1`!sB;iS1a!yS%KTS1b!tw$>O2S1cg00L7S1dg00L^!s>$7O2S1eO4g00MAS1fO7Q!t#9Q!sz$Q1eQ1dQ!s{&@O2O4Q1fO7O7g00MaQ1]O1Q!u+9!s~@g00NC!s-&fS1g!t,$!t3%!xP$hg00OIS1iQ1JO1O3S1jO2S1k!t[$e!tS&!u0Cg00OgS1lQ1j!u,+O8g00PN!s^,^O2S1mg00Q0f0f2!xw%QbS1ng00RBS1oO2Q1BQ!s6%bf0f!y-$oO3dg00SN!w4%f1O3O4S1pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zi$4!sr$!#39&0O2S1qQ13f!w@&!#41+SmS1rQ1PO1S1sf1!|Y$f1!{@$!{B04f0f=f8O2i257__arith!tF$5i267__sat11!s7$6i27!s7&0!s7$7!s=%OFQ12g00TJS1tf!vO$2g00U\S1u!s5,VlS1v!s5%!#4t%X:S1w!s8%>O3O2!u5+tf1!s\$Q1u!s0+v!s0%B!uu$w!s3%!s\&g00YUS1xf:g00ZdS1yg00\7S1zg00]SS1{f2!|f$^lS1|O2O1f2O!vP$tf3!t7+4!t7+4!t7/4!t7-!sP&5!sP+5!sP/5!sP+Q1xf>Q1yQ1zQ1{f6O1Q!tF&6!tF%uf7!sj+8!sj/8!sj-!sD$9!sD/9!sD&Q1xfB!t-,:!t-,:!t-%v!#8m$!s^'<!s^&g00`<fUfTfSfRfQfPfOfNfMfLfKfJfI!#82$Q1FQ1|f?f>OD!tS$!wt&aTS1}!t@%Q1E!slFOA!tf&S1~!u/+!sv%!#:I'bkS20Q!sF%!#:H&!tC/d@S21!sF&|!sA1eQS22!u{$~O1S23!t120g00fhS24Q!sA8h@S25!sA$g00iTS26fJ!tK%!sG&jnS27!sG'lFS28!za'!zg-!w#%!v4-V!v6A!v4029!v48Q20Q!sA%!v/4Q21!sA&!v&/Q!u}%29O1S2:!ub3Q24Q!s<75!s<%26fK!un,Q27!s=&!ud0Q1xfG!z-,?!z-,?!z-%!u~4XfW!v&?!u~/!u{<!ss+Y!suA!vs1;!vX=;!vX;;O1S2<!vX8<!vX8<!vX%N!vX2<!vX6!uL<Z!uNA!uL1=!uL==!uL;=O1S2>!uL8>!uL8>!uL%O!uL2>!uL2Q1xfK!x|,C!x|,C!x|+!uf6\f[!uj?!y%3!uc8!ss+]!suA!v[1?!v@;?O1S2@!v@8@!v@8@!v@%R!v@2@!v@4!u&7^!u+A!u&1A!u&;AO1S2B!u&8B!u&8B!u&%S!u&2B!u&0Q1xfO!xB,G!xB,G!~@-!uD/`f_!uH?!x=3!uA6!sq+a!ssA!sq1S2C!us8C!us8C!us%V!us2C!us2!tg:b!tiA!tg3D!tg8D!tg8D!tg%W!tg2D!tg-Q1xfS!wZ,K!wZ,K!wZ/!u%1dfc!u,?!u%1!t~7!ss/e!suA!uv3E!u`8E!u`%Z!u`2E!u`0!tO:f!tQA!tO3F!tO8F!tO%[!tO2F!tO+Q1xfW!w/,O!w/,O!w//!ti1hfg!tm?!w/C5!ss0i!suA!u^3G!uH%^!uH2G!uH-!t7:j!t9A!t73H!t7%_!t72H!t7&Q1xf[!vW,S!vW,S!vW/!tQ1lfk!tU?!vW426fa!tN1!st/m!svA!st58O3g00m[fn!sbA!s`$!vf+g00o4S2IQ1E!s_HS2JO1g010OS2K!#[w'bO2S2L!xv-g010oS2MQ2JO1Q!sP,g012MS2Nfa!s8$:O1S2OO2S2PO2S2Q!sh12jS2R!sh3Q!sc+6!#]g+O1S2SO2O2S2T!sj14JS2U!sj$fb!s@15eS2V!t+&P!sA17CS2W!s[%`!s@18]S2X!s@%_!s@1::S2YQ!v<&;US2!{C$1!sK1<fS2[!se%c!s@1>?S2\!se'?ZS2]fc!#>d01w!t{%!|~0g01A5S2^!s`'BPS2_Q2L!vL'O2!sS1BmS2`!sS'DMS2aQ1AQ2L!sN3DjS2b!v;&_Q2Q!sv;FHS2c!sv'GgS2d!sV$NQ2P!#^U&!#`{$2eO2!sk,Q2e!sp3HDS2f!t@&aQ2T!#UL$!#K}'1IiS2g!sF,_!sI$!sv2O2!s$A!vk,!{W%o!{YA!{W&h!z>0fcO2S2i!w`/2MQ!sK2Q2NfbQ!{@%jO2S2k!sV0R!sV:!{%&l!sS0U!sS$!yF0Q2V!sh&j!s<0W!sQ%a!s;0X!s;%!{//Q2Y!sf&!zc4Q2[!sV%d!s;0\!sV&]fd!zT5h!#8T4^!sV&_Q2i!yR8Q2`!sI&!z@%i!sD2b!sg,k!sg:c!sI&!z1+jQ!y|AQ2f!tB+2l!yw0Q2g!sA,_!sD$!yrPQ1xf`!#9#+X!#9#+X!#9#-!z4$qfp!z8?!#8$&!z1-!u=3MQ1Efr!soA!z{&m!y~4e!zV&nO2S2o!zV3!sV8!zV&p!zV3mO1ff!zV3!sh$n!zV3m!yi4X!s;%c!zV3m!zV=mO1fg!zV3!sV$]fg!zV5m!zV8m!ym&!v},fO2S2q!ze=m!ze,q!ze5!sv'o!ze=m!ze0n!zeG!tB&2p!ze5m!ze,p!zeT!yZ1s!y\A!yZ&r!y&4f!yZ&sO2S2t!yZ3!sV8!yZ&u!yZ3r!xB4V!sh&s!yZ3r!{q$!yZ2r!yo4Y!sf&!yZ9rO1fh!yZ3!sV$]fh!yZ5r!yZ8r!yZ4gO2S2v!yZ=r!yZ,v!yZ5!sv't!yZ=r!yZ0s!yZG!tB&2u!yZ5r!yZ,u!yZPQ1xfd!#5?+\!#5?+\!#5?-!yt$uft!yx?!#5?4Q2Nfh!yq$!uC2RQ1Efv!swA!zk&w!sx4i!z;+x!z;3wO1fj!z;3w!s]+!{J$y!zE3w!yX4X!s;%g!zE3w!zE=wO1fk!zE3!sV$]fk!zE5w!zE8w!zE4jO2S2z!zE=w!zE,z!zE5!sv4Q2y!y|/!zR3w!zR0y!zRG!tO&2x!zR5w!zR,x!zRR!y?1w!yAA!y?&{!y?4j!y?+|!y?3{!wu4V!s;$!s]&!y?$}!y?3{O1fi!y?3{!yT4Y!sp&!y?9{O1fl!y?3!sV$]fl!y?5{!y?8{!y?4kO2S2~!y?={!y?,~!y?5!sv4Q2}!y??{!y?0}!y?G!tO&2|!y?5{!y?,|!y?NQ1xfh!#4i+`!#4i+`!#4i-!yY$yfx!y]?!#4i8l!yV&!yS21Efz!swA!zP%30O1f!#Ao0VQ30!t&%m!y{%3!y61W!sF$!y62X!s;%!zm1Y!sp&!y{8!sV$!#D90\!sV&]fo!y{430!y{7!sV%!y{0nO2S3!y,;`!sX&!y{$3!vU3b!sv6Q31!y{>!sV%!y{'31!y{F!tO'!x51m!~e'33!z:4!sX+_Q33!z:P!y#1{!y%A!y#&4!w]4VQ34!tt%n!y#&5!y#34O1fm!y#34!y<4Y!sp&!y#94O1fp!y#3!sV$]fp!y#54!y#84!y#4oO2S36!y#=4!y#,6!y#5!sv4Q35!y#?4!y#05!y#G4!y#7n!y#+7!y#54!y#,7!y#LQ1xfl!#49+d!#49+d!#49-!yA$}f|!yE?!#49%fq!y>21Ef~!sbA!y{&8!u[%q!yf&9!yf38!xy4X!s;%o!yf38!yf=8O1fs!yf3!sV$]fs!yf58!yf88!yf4rO2S3:!yf=8!yf,:!yf5!sv4Q39!yf?8!yf09!yfG8!yf7q!yf+;!yf58!yf,;!yfN!xh0p+01@!xmA!xk&<!t`%r!xk&=!xk3<!yp4X!s;%p!xk3<!xk=<O1ft!xk3!sV$]ft!xk5<!xk8<!xk4sO2S3>!xk=<!xk,>!xk5!sv4Q3=!xk?<!xk0=!xkG<!xk7r!xk+?!xk5<!xk,?!xkJQ1xfp!#3Q+h!#3Q+h!#3Q-!y,'Bp+01A!y7B!#@m'Nft!#NM$!y,1!sq%C!svJ!z%&@!xt4XQ!s;$s!ya3@!ya=@O1fw!ya3!sV$]fw!ya5@!ya8@!ya4vO2S3A!ya=@!ya,A!ya5!sv4Q2Nfu!|a&B!yk?@!yk0B!ykG@!yk7u!yk+C!yk5@!yk,C!ykL!x\4D!xaM!x_&DO1fu!x_3D!xt4Y!s;$!x_;DO1fx!x_3!sV$]fx!x_5D!x_8D!x_4wO2S3E!x_=D!x_,E!x_5D!x_7v!x_&F!x_?D!x_0F!x_GD!x_7v!x_+G!x_5D!x_,G!x_HQ1xft!#3J+l!#3J+l!#3J-!xy'Fp+0!y'P!#@2&!}p1X!su&G!szV!yy&H!s{4YQ3H!yd=HO1f{!yd3!sV$]f{!yd5H!yd8H!yd4zO2S3I!yd=H!yd,I!yd5H!yd7y!yd&J!yd?H!yd0J!ydGH!yd7y!yd+K!yd5H!yd,K!ydJ!xQ4H!xVY!xT&L!~b4YQ3L!xT=LO1f|!xT3!sV$]f|!xT5L!xT8L!xT4{O2S3M!xT=L!xT,M!xT5L!xT7z!xT&N!xT?L!xT0N!xTGL!xT7z!xT+O!xT5L!xT,O!xTFQ1xfx!#38+p!#38+p!#38-!xn'Jp+01I!xxZ!#3D&z!xq2!sc%K!t-b!yz&P!ye=PO1!sX$!yh3!sY$]!sA%!yk4P!yk8P!yk4~O2S3Q!yk=P!yk,Q!yk5P!yk7}!yk&R!yk?P!yk0R!ykGP!yk7}!yk+S!yk5P!yk,S!ykH!xL4L!xQe!xO&T!xO=T!xO%A!xO3T!xO+A!xO5T!xO8T!wW3!y5%2S3U!xR=T!xR,U!xR5T!xR7~!xR&V!xR?T!xR0V!xRGT!xR7~!xR+W!xR5T!xR,W!xRDQ1xf|!#3=+t!#3=+t!#3=-!xl'Np+01Mp!xve!#L?'!xo8!sa%O!t@n!z2&X!xn%D!yo3X!yo+D!yo5X!yo8X!yo7CO2S3Y!yo=X!yo,Y!yo5X!yo6!u>$!yr&Z!yr?X!yr0Z!yrGX!yr6!t>&!yu&[!yu5X!yu,[!yuF!xD4Pp!xIm!xD&\!wC%E!xD3\!xD+E!xD5\!xD8\!xD7DO2S3]!xD=\!xD,]!xD5\!xD:C!xD&^!xD?\!xD0^!xDG\!xD:C!xD+_!xD5\!xD,_!xDBQ1x!wC&!#3<&x!#3<+x!#3<-!xa'Rp+01Qp!xkh!#3?%!sF$!x^2!sM%Sp!t@m!yv&`!y^+H!y^5`!y^8`!y^7GO2S3a!y^=`!y^,a!y^5`!y^:F!y^&b!y^?`!y^0b!y^G`!y^:F!y^+c!y^5`!y^,c!y^D!x&4Tp!x/m!x&&d!x&+I!x&5d!x&8d!x&7HO2S3e!x&=d!x&,e!x&5d!x&:G!x&&f!x&?d!x&0f!x&Gd!x&:G!x&+g!x&5d!x&,g!x&@!~`&E!~`,|!~`,|!~`/!xG'Vp+01Up!xQh!#>y'!xD$K!xD4!t@%Wp!tEm!ya&!$G<73h!yD7KO2S3!$GN<3!$GN+3!$GN4!sy5!x+&J!yD&j!yD?!$Gh/3!$GhF!t\'!t>7!yD&k!yD5!$H&+3k!yD@g01KES3lg01K`S3mp!#N^$Q12g01Ll!s5$!y`+!sC+!$Zu$3nO2S3o!t}$!%#/%Q22Q3nO1S3pO2Q1MQ3pQ!%0=%!$VA$!s%+8O1S3q!$VL%3rO1S3sO2S3t!#4+'!sy+4!sy&u!sy&uQ!sL4sQ27!sL&v!sL&v!%$1%!uA%N8S3wg01OPS3xg01PVS3y!yV$O1Q1w!uP&O2S3zp!#KJ&{g01Q[S3|Q!s;-}O2S3~!v[%S40!v`$RnS41!tV$9!ze$O2S42Q13!s3$Q1<!ty,!t|+X!t@+Q1M!s5,!u&,!sR+g01SKS43!sW0!s5+!sW9TjS44!sW14!sW6!sT&VIS45!sT15!sT1O2!t3/!%,v$1WmS46!sN&g01YKS47!z{&!x%&g01YkS48!t&-3Q!s5+!%4e'!sW&g01[G!%9g,49Q!ul03!ul/!$X;$!sR,:O1S4;!uP/r!z7-5Q1JO1S4<!}J$1S4=g01[eS4>!t-+g01]ES4?!#5s'!uP,]_S4@O3Q!sC8_;S4A!sC;`WS4B!sC;b4S4C!sC;cPS4D!~1,!s@-doS4E!}{/Q1Mg01fKS4Fp!#T'$Q14Q3qO1S4G!%0q&!x20!wb&ghS4H!w#02NQ2R!w&'!sB/2f!s2+!s$%S4IQ!{J+M!{J%!{j&!#6g+MO2S4J!sK,9!{o;B!{o1B!{>8!xm&B!{j1!sR;4!sR14!sR6!sO%5!sO15!sO1O!{`4Q!{[%BO1Q!{V3!{B&B!{Q1B!{Q5Q!{B+B!{B1!s|$!{,/4=Q!zc%!sO%!yB2!sU$!zY6!s>$A!s>:B!s>:C!s>:!zE3!s;$!z@3Q!z;%CO1Q!z3>!yj&B!z-4B!z-+B!z--B!z-,Q!y^+N!%Fe$4K!z-'!v=$NO2S4LQ4K!yw9D!yw1D!yw?D!yw1D!yw?D!yw1D!yw<D!yw1D!ywED!yw=D!yw1D!yw?D!yw1D!yw<D!yw7D!yw:D!yw:D!yw:D!yw:D!yw7D!yw>E!ywHD!yw4D!yw+D!yw-D!yw/L!yw&O!#4W$!yt/OO2S4M!sF,@!w1,!y~1F!y~1F!y~?F!y~1F!y~?F!y~1F!y~<F!y~1F!y~EF!y~=F!y~1F!y~?F!y~1F!y~<F!y~7F!y~:F!y~:F!y~:F!y~:F!y~7F!y~>G!y~HF!y~4F!y~+F!y~-F!y~/!y^'P!y^%!y~/UO2S4N!sF&U!w3$!y~9H!y~1H!y~?H!y~1H!y~?H!y~1H!y~<H!y~1H!y~EH!y~=H!y~1H!y~?H!y~1H!y~<H!y~7H!y~:H!y~:H!y~:H!y~:H!y~7H!y~>I!y~HH!y~4H!y~+H!y~-H!y~/!y^'V!y^%41!y[3J!y[1J!x2+S4O!y^6J!y^1J!y^?J!y^1J!y^<J!y^1J!y^0S4P!t&&4OQ4P!ym8J!ym=J!ym1J!ym?J!ym1J!ym<J!ym7J!ym:J!ym:J!ym:J!ym:J!ym7J!ym>K!ymHJ!ym4J!ym+J!ym-J!ym/!y17K!y11K!y1?K!y11K!y1<K!y11K!y10!{5$!xu-L!xu&S4Q!xx6L!xx1L!xx?L!xx1L!xx<L!xx7L!xx:L!xx:L!xx:L!xx:L!xx7L!xx>M!xx6S4R!uo'!w9'!~a%L!~p1L!#9M>L!xb1L!xb?L!xb1L!xb<L!xb1L!#9M84QQ4RO!xT/H!sc-!{5-L!{5+L!{5-L!{5/!yE7M!yE1M!yE?M!yE1M!yE<M!yE7M!yE:M!yE:M!yE:M!yE:M!yE7M!yE>N!yE6!#@1'!vj&NO1O2S4S!w10N!w1+N!w1-!sQ&T!z,9N!z,1N!z,?N!z,1N!z,?N!z,1N!z,<N!z,1NO!#@TC!u]$!#9e8N!yL1N!yL?N!yL1N!yL<N!yL7N!yL:N!yL:N!yL:N!yL:N!yL7N!yL>OO!#9e:4SQ4T!s5&!yH2O!yH+O!yH-!s2%!z0&!y?'P!y]%U!yB,P!wq&S4V!yr,4UQ4V!yT8P!yT1P!yT?P!yT1P!yT<P!yT1P!yTEP!yT=P!yT1P!yT?P!yT1P!yT<P!yT7P!yT:P!yT:P!yT:P!yT:P!yT7P!yT>QO!#@;F!uk+!yW+P!yW+P!yW-!s2$!si&!yH/Q!we&!#G//!v_%R!y41R!x7+S4W!y76R!y71R!y7<R!y71!sO,O2S4X!t$'2!{Q0!sZ+!s5+!t'-4WQ4XO!yr9R!yr=R!yr1R!yr?R!yr1R!yr<R!yr7R!yr:R!yr:R!yr:R!yr:R!yr7R!yr>S!yrHR!yr4R!yr+R!yr-R!yr/!y17S!y11S!y1<S!y11!sO,!z_0!x/'T!x/1T!x/+S4Y!x26T!x21T!x2<T!x27T!x2:T!x2:T!x2:T!x2:T!x27T!x2>U!x24S4Z!um'!|L1T!|L1TO!#?8=T!~T1T!#8b>T!xF1T!xF<T!xF1T!#8bD!up$!}n&4YQ4ZO!z_6T!z_4T!z_+T!z_-T!z_/!y17U!y11U!y1<U!y17U!y1:U!y1:U!y1:U!y1:U!y17U!y1>V!y14!#>y+!uX%VO1O2S4[!xW,V!wZ&S4\!y[9V!y[1V!y/34[Q4\!y=8V!y=1V!y=<V!y=1V!y=EVO!#8,;V!~|1V!#8,>V!xn1V!xn<V!xn7V!xn:V!xn:V!xn:V!xn:V!xn7V!xn>WO!#8,FV!|L4!sz$!sB-!|L%V!|L/!yH-WO!#>y6!xQ$X!x`1X!x7+S4]!xc3X!xc1!sR/^!wq'!zH1X!zH1X!#4}>!t+,3!sR54]Q4^O!yr;X!yr=X!yr1X!yr?X!yr1X!yr<X!yr7X!yr:X!yr:X!yr:X!yr:X!yr7X!yr>Y!yrHX!yr4X!yr+X!yr-X!yr/!y14Y!y11Y!x',!#T&+!wG$ZO1O2S4_!wY,Z!wY&S4`!y[9Z!y[1Z!y[?Z!y[1!sR;4!sR14!sR6!uS-Z!uS1Z!#5CDZ!zO14_Q4`!z18Z!z11Z!z1<Z!z17Z!z1:Z!z1:Z!z1:Z!z1:Z!z17Z!z1>[!z1HZ!z14Z!z1+Z!z1-Z!z1/!yH-[!yH&!#4}+!vn+\!vn1\!vn+S4a!vq3\!vq7\!vq:\!vq:\!vq:\!vq:\!vq7\!vq>]!vq2S4b!y^'!|51\!|51\!|5?\!|51\!|5?\!|51\!|5<\!|51\!|5E!un$!#7^8!x7,!s5'!#7^,4aQ4bO!yr8\!yr4\!yr+\!yr-\!yr/!y14]!y17]!y1:]!y1:]!y1:]!y1:]!y17]!y1>^!y12!#Di,4!sF&O2S4c!x',^!wZ&S4d!y[9^!y[1^!y[?^!y[1!sR44cQ4d!y=5^!y=1^!y=E^!y==^!y=1^O!#=u=^!~z1!s|$!#6j7^!xl7^!xl:^!xl:^!xl:^!xl:^!xl7^!xl>_O!#6jF^!{v4!sz$!sB-!{v%^!{v/!yH-_!we&!yr-!w}$`!yr%e!x7,`!yr+f!yr9`!yr1`!yr?`!yr1`!#4O>!sR,4!sR54eQ4fO!yr=`!yr=`!yr1`!yr?`!yr1`!yr<`!yr7`!yr:`!yr:`!yr:`!yr:`!yr7`!yr>a!yrH`!yr4`!yr+`!yr-`!yr/!yH-a!yr1!vk+b!yr%g!vn,b!vn&S4h!yr9b!yr1b!yr?b!yr1b!yr?b!yr1!sR2!{v-!sO,5!sO1O!z8;b!z8=b!z81b!z834gQ4h!yr5b!yr7b!yr:b!yr:b!yr:b!yr:b!yr7b!yr>c!yrHb!yr4b!yr+b!yr-b!yr/!yH-c!yH&!yr'!vB'd!yr%i!u=3d!vE:d!vE:d!vE:d!vE:d!vE7d!vE>e!vE0S4j!{_9d!{_1d!{_?d!{_1d!{_?d!{_1d!{_<d!{_1d!{_E!ul$!{_9d!{_1d!#6q>!sR,!uD+!#6q+4iQ4jO!yr:d!yr4d!yr+d!yr-d!yr/!yH4e!yH:e!yH:e!yH:e!yH:e!yH7e!yH>f!yH0!s]0f!tz&S4kf1g01iES4l!sH0g!uD:g!uD:g!uD:g!uD:g!uD7g!uD2S4mf0O3O1i283H22pB0128Q4k!u[,g!u[14mf2g01i_S4n!t%0h!uF:h!uF&S4o!sA8B!sY:C!s>:!uI3h!uI2!uF'93H27!uF$9Q4m!uF,h!uF2of1Q!wa2i!wI:i!t~:i!t~:i!t~7i!t~0S4p!u#':3H26!u#$:Q4o!u#,i!u#2pf2Q!wB2j!u#:j!u#&S4q!sA8C!sY:!u&3j!u&0!u#';3H28!u#$;Q4p!u#,j!u#2q!w$5k!vh:k!td:k!td7k!td-S4r!te%!x`'q!t^,k!t^2r!v_5l!t^:l!t^&S4s!sA8!ta3l!ta-!vE'<3H29!te$<Q4r!te,l!te2s!vE5m!v,:m!tJ7m!tJ+S4t!v'-;Q4s!tD,m!tD2t!v'5n!tD:n!tD&S4u!s>5!tG$!ui'=3H30!tK$=Q4t!tK,n!tK2u!ui5o!uQ7o!t0&S4v!uO-<Q4u!t&,o!t&2v!uO420!u7+w!s>5!t,$x!u8'>3H3!t4%>Q4v!t4+!sQ%!t4,3l!#>`420!#A$$y!#>c'!s\$!#Nh$zO2S4{!#>i4!s['|!#>l'!s[-}O2S4~!#>r4!s[&50!#>u'!s[,5!s@$!#>{2!sX'3!#>~'!sX-4O2S55O2S56O2S57!#?26!uw%7O3S58!#?54!t,'9!#?8'!t,%AO2S5:O2S5;!#?>4!s['<!#?A'!t3%;O2S5=O2S5>!sX'!#E&%!sX'?!z`2!s^%!#9z4!s>%A!s>:B!s>:!{h&4wQ4x!#><+S5@!x|,1!x|&S5A!#Dd%5BO2S5CO2S5DO2S5EO2S5F!#AF1!u6'G!#AI-!tC%!sE,!#AI$!sQ'HO2S5IO2Q3lQ4{Q57!s/$yQ4zfOfNO4!s5$~Q56!s/$|Q4}fIfH!s>%52Q55!s/$0Q51fAf@!s>&3Q54f?f>O4!s$%!s;$FQ5I!s/$8Q5EfS!s1$;Q5D!s/$9Q5:fEfD!sR&>Q5C!s/$<Q5=f=f<!s>&?Q5Bf;Q5@g01j9S5J!v|01!wl&S5K!w?31!wo:1!wo:1O!#4Y7!s>%!#3L1!s;%!#A3-5LQ5AQ5Kf;!&|z$!xE'2!xE+Mf!&~-$=i2?3H3!#AV$?Q5LQ!uJ22!u/&S5N!tZ32!u2:2!u2:2!u272!u20S5OQ5MQ5Nf:!u013!u0+P!u0&?!#7,%5O!u%33!tf&S5Q!tQ33!ti:3!ti73!ti-S5RQ5PQ5Qf9!tg14!tg+S!vq'!vj'R!tg34!tL&S5T!tO34!tO74!tO+S5UQ5SQ5Tf8!tM15!tM+V!v63U!tM35!t2&S5W!s>5EO3S5XQ5VQ5Wf7!t316!t3+Y!uZ3Xf6!sR$!s@3f0O!#Cy$=!s0+!s:B!}b0GQ5HfQfP!s9%!t#$>!s+$<!t3'212;!s8-9!s8-:!s8-!#CM$:i2@3H1!#=P$@f6O5i2A3H25!s7$Ai2B3H2!sD%Bf5O5i2C3H24!s7$Ci2D2H!#@v$D!sa%E3H23!s7$Ei2F3H1!t4%Ff5O!sx%8!t7/G3H2!#<`$Gi2H3H1!#I3$H!sT+B!t&&4O5i2I3H1!t;%Ii2J3H1!}Q%Jf3!sT&F!t&,!sn%!th/K3H1!vn%Ki2L3H1!sJ%L!uK%M3H1!uK%Mi2N3H1!u;%!%L:$!su&Ji2O3H1!u#%Op+01D!s@&@!t7%p+01FO5i2P2H!u^%Pi2Q2H!uL%Qp+01KO5i2R2H!tX%Ri2S2H!sj%Sp+01JO5i2T2H!tY%Ti2U2H!tX%Up+01IO5i2V2H!uo%Vi2W2H!t]%Wp+01HO5i2X2H!wu%Xi2Y1!uy%Yp+01GO5Q4IeQ!%6='eQ3lQ3oQ40g01j!t/$Xp!%;>lQ1FQ3np!%G:7HQ10Q1FO2p+01CfZOIg01kcS5Z!s?$>!s+$!#>s$qQ1Mf0!%6K%S5[!#?h/!&ne,p!%,l&!%8E$5\O1S5]!#Ti$5]!%739!sL%^!sL&^!#Yt,3wQ3xQ!%6|$IO!%6|&A!#=0$_!s2%2Q3|Q!s3+O2S5`O2S5aO2O2i2Z1z!wC$ZQ!uL6!u4$1>!tG%1>!tm$S5bO2S5cQ12Q5[Q!sn%!si028!si&!sK&c!uF/f0!st$f0!u<'5`!#90$!si&3l!s]8!#}{$1MQ1A!s_&S5dQ3~O2S5eO2Q!'Ee$3sO2Q!'EB'!s4$5b!#A6&f!#X[&!'DB$U!sW%!'Dj+!tO$0!'Da/3t!#Gv&!'Da$Q1XQ5fQ1DQ!'D701lAS5g!'??%!'D3$!'ASVQ1cQ1dQ1c!'@vHcQ1lQ!'Ay%hQ1iQ3rO1O3!'A%'Q1mQ1!'?e$!'>'$2!s+$3Q5c!#8:%5i2[6!'><$!s6$[i2\!s6%!sF%\!s<%S5h!w^&5eQ!s2&dQ3~Q1LQ1RQ1VQ1WQ!'GR%!v91Q!v4h!'D+$h!v4IhQ!'D#0!u|=d!u|'!u\%!uh/Q3lQ3{Q3}g01l!|I$M!z@$g01mAS5i!#<m$!s>+3g01mdS5j!sP,O2Q!s5%N!zy&nQ!s]/O!s]$!#=\-!%-9$nQ10f!%=&-6Q1:!%C`$O1S5k!%D&&!sC$4!s@-ln010!s#$20000O3!~z0M!~z+E!~z%m!s2%2i2]2ST!{D$]f1!tn,P!tn$S5n!tq45k!ue$nAQ!sk&f0!~V%p+01R!wI$BQ10f0!sh$!~4%f1Q2[!tL&f:O6O!#90$]i2^2E!~X%^f0!|X$o^S5oQ5nO1!tH5lO3g0207!tH,!t/&]!si,i2_1bi2`1ri2a1ei2b1nn10212_12`00021112a1012bf3O!y%%_!s+$`!#5Y25o!uB,>O3O1S5pQ12!'5a'1Bg021TS5q!s9'O1S5rg0226S5s!wE,KO1f2O2S5tO1g023L!sV'f0O2S5u!uN$3n!tK%f1O3S5v!#3~$i2c1l!we$c!tH1Q!t6$4ES5wQ5tO1Q5uO3Q!s]'!sX'!sU25^S5x!sU-13g0275S5yg027SS5z!u&,LO1f3O2O!zK+!s%=4<!zF'!s$1S5{O2g028!{<%O2S5|!#6O/cO!'K~'Q5pg02:6S5}!u}$!#9z$!#<E%!%L_'3r!t&&!#9#&_S5~Q!wF,!s-+5x!u@,JO1f1O2O1f0!'9z&i2d1xn10112d!y&$012c0!ye$1000!#:+/!xs&!#;Q%3O1S60!wR4Q!x]/JO1Q1>O2S61!w_;!se4wQ!sS=!sP1x!sP-13Q5yQ!w}/K!tJ&O1Q5{O2Q!w87S6!w;'60Q!w6%!vdEI!t#+!ve,!v`7S63!t'+g02:WS64Q62f0!#B-&!sj$S65O2i2e1X!w0$eQ60Q64Q63Q65!wD&eO4!%P\+frO6Q3}e!#K''!#?E9Q28!#>f$28!#?G&!%Pp&eQ3vfYO6Q3uf^O6Q3pfbO6O4O4i2f3_!#F~%f!#3W$f!}Q$n201!#6T%12!s/&!#F%$i2g2WR!s2$g!sREh3_!#Gr%h!sSEi3_!#H;%i!sSEj3_!#HU%j!sSEk3_!#Hv%k!sSEl3_!#I8%l!sSEm3_!#IY%m!sSEn3_!#Is%n!sSEo2_!#J<$o!sR=i2p1apB212pi2q2DT!sW$qi2r2AD!s2$r!sc+0!t7;s2TO!s2$s!tcEt2TI!s2$t!sRC!v2I!v'I!u}C!ux'u2GZ!sR$ui2v3SYM!s3$v!uyEw3LEG!s3$w!sSEx2R!z7%x!sR?!t`%y1S!s1$yi2z2N!yl%zi2{2N!yK%{i2|3Hwr!s3$|i2}3Hst!s3$}i2~3Hlv!s3$~i303HmlpB0130i313Hwb!s3$1i322t!s2%2i335stra!sh$33i342!sg%34i354me!sh&5i363wb9!s3$6i373wrp!s3$7i382cs!s2$8i392b!t%%9i3:2bh!s2$:i3;2b!sV%;i3<2bw!s2$<i3=2b!vE$3=i3>2g!sb%>i3?2g!sb%?i3@2g!sb%@i3A2g!sb%Ai3B2g!sb%Bo").
Qed.

(** ... and so does any stream deflateInit2_ returns under the DSL's hooks, from the arm's empty call *)
Lemma init2_Pdef : forall t sc cf lvl method wb ml st a g' ds tb,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) (mkZCall [] 0 zstrm0) lvl method wb ml st
    (ZHooksD.mkG t sc cf []) = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog.MRet (a, g') ->
  fst a = Some ds -> Pdef tb (zr_strm (snd a)) ds.
Proof.
  intros t sc cf lvl method wb ml st a g' ds tb E Hs.
  destruct (ZLogDefInit.deflateInit2_run ZHooksD.req_fa t sc cf (mkZCall [] 0 zstrm0) lvl method wb ml st
              ZLogDefInit.req_fa_ok) as (r & g2 & E2 & _ & _ & CASES).
  change (ZLogDefInit.ggh t sc cf 0 []) with (ZHooksD.mkG t sc cf []) in E2. rewrite E2 in E. injection E as <- _.
  destruct CASES as [[N _]|(Hbad & _ & _ & _ & _ & _ & Hr & Hz & _)]; [rewrite N in Hs; discriminate Hs|].
  rewrite Hr in Hs. injection Hs as <-. rewrite Hz.
  destruct (ZLogDefInit.di_ranges lvl method wb ml st Hbad) as (HM & HMe & HW & HL & HS & HWr).
  unfold ZLogDefInit.gsOK. subst method. apply sLM_Pdef; try assumption; reflexivity.
Qed.
(* zlib 1.4 (      ,           ): the same for the 1.4 row Api14.deflateInit2_14_m, the 1.3.1 row under the DSL's
   hooks (the arms name deflateInit2_m; kept as the record) *)
Lemma init2_14_Pdef : forall t sc cf lvl method wb ml st a g' ds tb,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) (mkZCall [] 0 zstrm0) lvl method wb ml st
    (ZHooksD.mkG t sc cf []) = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog.MRet (a, g') ->
  fst a = Some ds -> Pdef tb (zr_strm (snd a)) ds.
Proof. intros t sc cf lvl method wb ml st a g' ds tb. rewrite ZLogCompress.deflateInit2_14_G0. apply init2_Pdef. Qed.

(** zlib 1.4 (      ,           ): a stream with its facts has a u32 strstart (DeflateInv.DI: 0 <= strstart,
    strstart + lookahead <= 2 * w_size, w_size <= 32768), the premise of 1.4's deflateResetKeep row
    (BudApi.resetkeep14_sp3) *)
Lemma DI_strstart : forall s, DeflateInv.DI s -> 0 <= ds_strstart s <= 65536.
Proof.
  intros s [C D]. pose proof (DeflateInv.dcfg_sizes s C) as (W & _).
  pose proof (@DeflateInv.di_str _ _ _ _ D) as A. pose proof (@DeflateInv.di_look _ _ _ _ D) as L.
  pose proof (@DeflateInv.di_sl _ _ _ _ D) as E. clear C D.
  change (ds_strstart (DeflateInv.zin s)) with (ds_strstart s) in A, E.
  change (ds_lookahead (DeflateInv.zin s)) with (ds_lookahead s) in L, E.
  change (ds_w_size (DeflateInv.zin s)) with (ds_w_size s) in E. lia.
Qed.
Lemma Pdef_strstart : forall t z ds, Pdef t z ds -> 0 <= ds_strstart ds < 2 ^ 32.
Proof.
  intros t z ds (_ & R & _). destruct R as (_ & D0 & DG & _).
  assert (X : 0 <= ds_strstart ds <= 65536); [| change (2 ^ 32) with 4294967296; lia].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G]; [exact (DI_strstart ds (D0 G))|].
  destruct (DG G) as (RD & _). destruct RD as (D & _). pose proof (DI_strstart _ D) as X.
  replace (ds_strstart (ZdRdiDefU.r_hn ds)) with (ds_strstart ds) in X; [exact X|].
  unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg. destruct (ZdRdiDefU.r_hz ds); reflexivity.
Qed.

(** a walk that files no def stream keeps [dbud X] (BudKeepA's kr_tac on each step) *)
Ltac kb_tail :=
  repeat lazymatch goal with
         | |- dT (dbud ?X) (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dbud X)); [solve [apply KR_dbud; kr_tac]| intros ?]
         | |- dT _ (if _ then _ else _) _ => apply dT_if
         | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
         | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
         | |- dT _ (retD _) _ => apply dT_ret; auto
         | |- dT _ (let _ := _ in _) _ => cbv zeta
         end.

Section Push.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killD (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree)).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  (** every def slot's stream has its facts; every slot holds bytes where it holds bytes; the program is bytes *)
  Definition PSd (d : DS) : Prop := forall i z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> Pdef (d_t d) z ds.
  Definition SB (d : DS) : Prop := Forall hbytes_ok (d_h d) /\ bytes_ok (d_prog d).

  (* ------------------------------------------------------------------- *)
  (** *** the triple frame: handle table, project statics, program *)
  (* ------------------------------------------------------------------- *)
  Definition KT {A} (m : MD A) : Prop :=
    forall h t p, dT (fun d => d_h d = h /\ d_t d = t /\ d_prog d = p) m (fun _ d => d_h d = h /\ d_t d = t /\ d_prog d = p).

  Lemma KT_ret : forall {A} (a : A), KT (retD a).
  Proof. intros A a h t p. apply dT_ret. auto. Qed.
  Lemma KT_bind : forall {A B} (m : MD A) (f : A -> MD B), KT m -> (forall a, KT (f a)) -> KT (bindD m f).
  Proof. intros A B m f Hm Hf h t p. eapply dT_bind; [exact (Hm h t p)| intros a; exact (Hf a h t p)]. Qed.
  Lemma KT_get : KT getD.
  Proof. intros h t p. apply dT_get. auto. Qed.
  Lemma KT_modify : forall f, (forall d : DS, d_h (f d) = d_h d /\ d_t (f d) = d_t d /\ d_prog (f d) = d_prog d) -> KT (modifyD f).
  Proof. intros f Hf h t p. apply dT_modify. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
  Lemma KT_pure : forall {A} (f : DS -> A * DS),
    (forall d, d_h (snd (f d)) = d_h d /\ d_t (snd (f d)) = d_t d /\ d_prog (snd (f d)) = d_prog d) -> KT (pureD f).
  Proof. intros A f Hf h t p. apply dT_pure. intros d (E1 & E2 & E3). destruct (Hf d) as (F1 & F2 & F3). rewrite F1, F2, F3. auto. Qed.
  Lemma KT_liftP : forall {A} (ma : Monad.M St A), KT (liftP ma).
  Proof. intros A ma h t p. apply dT_liftP. auto. Qed.
  Lemma KT_unr : forall {A}, KT (unrD (A:=A)).
  Proof. intros A h t p. apply dT_unr. Qed.
  Lemma KT_if : forall {A} (b : bool) (m1 m2 : MD A), KT m1 -> KT m2 -> KT (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

  Ltac kt_side := intros; cbn beta iota zeta;
    repeat match goal with
           | |- context [if ?b then _ else _] => destruct b
           | |- context [match ?x with _ => _ end] => destruct x
           end; repeat split; reflexivity.
  Ltac kt_step :=
    first [ apply KT_ret | apply KT_bind; [| intros] | apply KT_get | apply KT_liftP | apply KT_unr | apply KT_if
          | apply KT_modify; kt_side | apply KT_pure; kt_side
          | lazymatch goal with |- KT (match ?x with _ => _ end) => destruct x end ].

  Lemma KT_u8 : KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_u8 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_u8. kt_step. Qed.
  Lemma KT_u16 : KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_u16 (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_u16, DslPrimD.ret. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_choice : forall n, KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_choice (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_choice, DslPrimD.ret. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_flag : KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_flag (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_flag, DslPrimD.ret, DslPrimD.modify. repeat first [apply KT_u8 | kt_step]. Qed.
  Lemma KT_bounded : forall cap, KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_bounded (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) Lz cap).
  Proof. intros cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_bounded, DslPrimD.ret. repeat first [apply KT_u16 | kt_step]. Qed.
  Lemma KT_zalloc : forall n, KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) dmalloc Lz n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc, DslPrimD.ret, DslPrimD.modify. repeat kt_step. Qed.
  Lemma KT_note : forall line, KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_note (ptr:=ptr) (T:=zt) (H:=zobj) get_so set_so Lz line).
  Proof. intros line. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_note, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. repeat kt_step. Qed.
  Lemma KT_tget : KT (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. kt_step. Qed.
  Lemma KT_replay : forall log, KT (replayD (T:=zt) (H:=zobj) dmalloc dfree log).
  Proof.
    induction log as [|[b req|tk|b] log IH]; cbn [replayD]; unfold DslPrimD.ret, DslPrimD.modify.
    - kt_step.
    - repeat first [exact IH | kt_step].
    - exact IH.
    - repeat first [exact IH | kt_step].
  Qed.
  Lemma KT_zlift : forall {A} req garb (m : zhooks zghost -> SM zghost A),
    KT (ZHooksD.zliftD (T:=zt) (H:=zobj) dmalloc dfree req garb m).
  Proof.
    intros A req garb m. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply KT_bind; [apply KT_get| intros d]. destruct (m _ _) as [[a g]|bs k|code|k]; repeat first [apply KT_replay | kt_step].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** values: a KT program keeps any predicate of the triple; the value facts of the reads *)
  (* ------------------------------------------------------------------- *)
  Definition tri (J : DS -> Prop) : Prop :=
    forall d d', J d -> d_h d' = d_h d -> d_t d' = d_t d -> d_prog d' = d_prog d -> J d'.

  Lemma dT_KT : forall {A} (m : MD A) (J : DS -> Prop), tri J -> KT m -> dT J m (fun _ => J).
  Proof.
    intros A m J TJ H. apply dT_at. intros d0 J0.
    eapply dT_conseq; [exact (H (d_h d0) (d_t d0) (d_prog d0))| intros d Ed; subst d; auto|].
    intros a d (E1 & E2 & E3). exact (TJ d0 d J0 E1 E2 E3).
  Qed.

  Lemma tall_and : forall {R} (P Q : R -> Prop) (t : itree node (exc R)), tall P t -> tall Q t -> tall (fun r => P r /\ Q r) t.
  Proof. induction t as [[|r]|n k IH]; cbn; intros HP HQ; auto. Qed.
  Lemma dT_and : forall {A} (m : MD A) (P : DS -> Prop) (Q1 Q2 : A -> DS -> Prop),
    dT P m Q1 -> dT P m Q2 -> dT P m (fun a d => Q1 a d /\ Q2 a d).
  Proof. intros A m P Q1 Q2 H1 H2 d s HP. apply tall_and; [exact (H1 d s HP)| exact (H2 d s HP)]. Qed.

  Lemma dT_bounded_val : forall (P : DS -> Prop) cap, dT P (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_bounded (St:=St) (ptr:=ptr) Lz cap) (fun n _ => (n <= cap)%N).
  Proof.
    intros P cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_bounded, DslPrimD.ret. eapply (dT_bind _ _ _ (fun _ _ => True)); [intros d s _; apply tall_true|].
    intros x. apply dT_ret. intros d _.
    match goal with |- (Z.to_N x mod (?c + 1) <= cap)%N =>
      pose proof (N.mod_upper_bound (Z.to_N x) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
  Qed.

  Lemma dT_fill_val : forall (P : DS -> Prop) n,
    dT P (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_fill (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) n) (fun bs _ => bytes_ok bs /\ length bs = N.to_nat n).
  Proof.
    intros P n. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply dT_pure. intros d _.
    pose proof (fill_bytes_ok (N.to_nat n) (d_rng d) (@nil DslBytes.byte) (Forall_nil _)) as HB.
    pose proof (fill_bytes_len (N.to_nat n) (d_rng d) (@nil DslBytes.byte)) as HL.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [fst snd length] in *. split; [exact HB| rewrite Nat.add_0_r in HL; exact HL].
  Qed.

  Lemma dT_take_val : forall cap, dT (fun d : DS => bytes_ok (d_prog d)) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_take (St:=St) (ptr:=ptr) Lz cap)
    (fun bs _ => bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
  Proof.
    intros cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_take.
    eapply (dT_bind _ _ _ (fun want d => bytes_ok (d_prog d) /\ (want <= cap)%N)).
    { apply dT_and; [eapply dT_conseq; [apply (dT_KT _ (fun d : DS => bytes_ok (d_prog d))); [| apply KT_bounded]| auto| auto]|].
      - intros d d' H _ _ E. rewrite E. exact H.
      - apply dT_bounded_val. }
    intros want. apply dT_pure. intros d [HP Hw]. cbn [fst snd].
    set (w := if d_fe d - d_pc d <? Z.of_N want then d_fe d - d_pc d else Z.of_N want).
    set (w' := if w <? 0 then 0 else w).
    assert (Hw' : 0 <= w' <= Z.of_N want)
      by (subst w' w; destruct (Z.ltb_spec (d_fe d - d_pc d) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d - d_pc d) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
    clearbody w'. split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact HP|].
    unfold zslice. rewrite length_firstn. lia.
  Qed.

  Lemma dT_hget_e : forall (J : DS -> Prop) kind, tri J ->
    dT J (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=St) (ptr:=ptr) Lz kind)
       (fun g d => J d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
  Proof.
    intros J kind TJ. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_hget. eapply dT_bind; [apply (dT_KT _ J TJ (KT_choice _))| intros start].
    apply dT_pure. intros d Jd. destruct (hscan _ _ _ _ _ _); cbn; auto.
  Qed.

  (** stage: bytes, at most [cap] of them, the triple kept *)
  Lemma dT_stage_val : forall cap kind (J : DS -> Prop), tri J ->
    dT (fun d => J d /\ SB d) (stageD (St:=St) (ptr:=ptr) cap kind)
       (fun bs d => (J d /\ SB d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat).
  Proof.
    intros cap kind J TJ.
    assert (TJS : tri (fun d => J d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    unfold stageD, DslPrimD.ret.
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros pick].
    eapply (dT_bind _ _ _ (fun r d => (J d /\ SB d)
                                        /\ (forall bs, r = Some bs -> bytes_ok bs /\ (length bs <= N.to_nat cap)%nat))).
    { destruct (_ && _)%bool; [| apply dT_ret; intros d H; split; [exact H| intros bs E; discriminate E]].
      eapply dT_bind; [apply (dT_hget_e _ kind TJS)| intros g].
      destruct g as [[slot e]|]; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
      destruct (h_p e) as [o|] eqn:He; [| apply dT_ret; intros d [H _]; split; [exact H| intros bs E; discriminate E]].
      apply dT_ret. intros d [[Jd [SH SP]] Es]. split; [split; [exact Jd| split; assumption]|]. intros bs E. injection E as <-.
      assert (HO : bytes_ok (zobj_bytes o)).
      { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hl|Hl].
        - rewrite nthN_nth in Es. pose proof (proj1 (Forall_forall _ _) SH e ltac:(rewrite <- Es; apply nth_In; exact Hl)) as HB.
          destruct o as [bs|bs|z' ds'|z' st']; cbn; try constructor; apply HB; [left| right]; exact He.
        - rewrite nthN_nth, nth_overflow in Es by exact Hl. subst e. discriminate He. }
      split; [unfold zfirstn; apply bytes_ok_firstn; exact HO|].
      unfold zfirstn. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_N cap) (h_n e)); lia. }
    intros r. destruct r as [bs|].
    - apply dT_ret. intros d [H Hr]. split; [exact H| exact (Hr bs eq_refl)].
    - apply dT_conseq with (P := fun d => J d /\ SB d) (Q := fun bs d => (J d /\ SB d) /\ bytes_ok bs /\ (length bs <= N.to_nat cap)%nat);
        [| intros d [H _]; exact H| auto].
      destruct (pick =? 1)%N.
      + apply dT_and; [apply (dT_KT _ _ TJS); unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_take; repeat first [apply KT_bounded | kt_step]|].
        eapply dT_conseq; [apply dT_take_val| intros d [_ [_ HP]]; exact HP| auto].
      + eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros n]. cbv beta. apply dT_pre_and. intros Hnc.
        destruct (N.eqb_spec n 0) as [->|Hn0].
        * apply dT_ret. intros d H. split; [exact H| split; [constructor| cbn; lia]].
        * apply dT_and; [apply (dT_KT _ _ TJS); unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_fill; kt_step|].
          eapply dT_conseq; [apply dT_fill_val| intros d H; exact H|]. intros bs d [HB HL]. split; [exact HB| lia].
  Qed.

  Lemma dT_tget_val : forall (P : DS -> Prop), dT P (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj)) (fun t d => P d /\ t = d_t d).
  Proof. intros P. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply dT_pure. intros d Pd. cbn. auto. Qed.

  Lemma dT_hdget_val : forall (P : DS -> Prop) id, tri P ->
    dT P (hd_get (St:=St) (ptr:=ptr) id) (fun g d => P d /\ g = hd_lookup (zt_heads (d_t d)) id).
  Proof.
    intros P id TP. unfold hd_get, DslPrimD.ret. eapply dT_bind; [apply dT_tget_val| intros t].
    apply dT_ret. intros d [Pd ->]. auto.
  Qed.

  (** the handle table's byte facts survive filing a def entry or clearing a slot *)
  Lemma Forall_set_nth' : forall {A} (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
  Proof. intros A P l. induction l as [|x l IH]; intros [|i] v H Hv; cbn; inversion H; subst; constructor; auto. Qed.
  Lemma SB_set : forall (d : DS) i e, SB d -> hbytes_ok e -> SB (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e [SH SP] He. destruct d. cbn in *. split; [| exact SP].
    rewrite set_nthN_set_nth. apply Forall_set_nth'; assumption.
  Qed.
  Lemma hbytes_def : forall kind z ds n, hbytes_ok {| h_kind := kind; h_p := Some (ZO_def z ds); h_n := n |}.
  Proof. intros kind z ds n bs [E|E]; discriminate E. Qed.

  (** filing a def stream inside the budget keeps the budget, the byte facts and the table *)
  Lemma dT_hput_def_full : forall B kind z ds n (t0 : zt), sp3 ds <= B ->
    dT (fun d => dbud B d /\ SB d /\ d_t d = t0) (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_hput (St:=St) Lz KILLD kind (Some (ZO_def z ds)) n)
       (fun _ d => dbud B d /\ SB d /\ d_t d = t0).
  Proof.
    intros B kind z ds n t0 Hb.
    assert (TJ : tri (fun d : DS => dbud B d /\ SB d /\ d_t d = t0)).
    { intros d d' (Bd & [S1 S2] & Td) E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]|].
      split; [unfold SB; rewrite E1, E3; split; assumption| rewrite E2; exact Td]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_hput, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros slot].
    eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ d_t d = t0)); [| intros ?].
    { eapply dT_bind; [apply (dT_KT _ _ TJ); unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.handle_at; kt_step| intros e].
      destruct (h_kind e =? 0); [apply dT_ret; auto|].
      eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ d_t d = t0)).
      - apply dT_modify. intros d (Bd & Sd & Td). split; [apply dbud_set; [exact Bd| cbn; intros ? ? E; discriminate E]|].
        split; [apply SB_set; [exact Sd| intros bs [E|E]; discriminate E]| destruct d; exact Td].
      - intros ?. apply (dT_KT _ _ TJ). unfold z_killD, zkillD_def, zkillD_inf, DslPrimD.ret.
        destruct (h_p e) as [[bs|bs|z' ds'|z' st']|]; repeat first [apply KT_zlift | kt_step]. }
    eapply (dT_bind _ _ _ (fun _ d => dbud B d /\ SB d /\ d_t d = t0)); [| intros ?; apply dT_ret; auto].
    apply dT_modify. intros d (Bd & Sd & Td). split; [apply dbud_set; [exact Bd| cbn; intros ? ? E; injection E as <- <-; exact Hb]|].
    split; [apply SB_set; [exact Sd| apply hbytes_def]| destruct d; exact Td].
  Qed.

  (** want_def with the stream's facts: a slot's stream (PSd) or deflateInit2_'s fresh one (init2_Pdef) *)
  Definition WP (w : option defh) (d : DS) : Prop :=
    match w with Some (_, _, z, ds) => Pdef (d_t d) z ds | None => True end.

  Lemma dT_want_def_ps : forall B, 0 <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (want_def dmalloc dfree get_so set_so)
       (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d).
  Proof.
    intros B HB. unfold want_def, DslPrimD.ret, znote. cbv zeta.
    apply dT_at. intros d0 (B0 & P0 & S0).
    assert (TJ0 : tri (fun d : DS => d_h d = d_h d0 /\ d_t d = d_t d0 /\ d_prog d = d_prog d0)).
    { intros d d' (E1 & E2 & E3) F1 F2 F3. rewrite F1, F2, F3. auto. }
    eapply (dT_bind _ _ _ (fun g d => (d_h d = d_h d0 /\ d_t d = d_t d0 /\ d_prog d = d_prog d0) /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end));
      [eapply dT_conseq; [apply (dT_hget_e _ _ TJ0)| intros d Ed; subst d; auto| auto]| intros g].
    destruct g as [[slot e]|].
    - apply dT_at. intros d1 [(E1 & E2 & E3) Es]. destruct (h_p e) as [[bs|bs|z ds|z st]|] eqn:He;
        apply dT_ret; intros d Ed; subst d; cbn [WB WP];
        (split; [split; [eapply dbud_eqh; [exact B0| exact E1]| unfold SB; rewrite E1, E3; exact S0]|]);
        try (split; exact I).
      rewrite <- Es in He. rewrite E1 in He. split; [exact (B0 _ _ _ He)| rewrite E2; exact (P0 _ _ _ He)].
    - apply dT_at. intros d1 [(E1 & E2 & E3) _].
      assert (TJ : tri (fun d : DS => dbud B d /\ SB d /\ d_t d = d_t d0)).
      { intros d d' (Bd & [S1 S2] & Td) F1 F2 F3. split; [eapply dbud_eqh; [exact Bd| exact F1]|].
        split; [unfold SB; rewrite F1, F3; split; assumption| rewrite F2; exact Td]. }
      apply (dT_conseq _ (fun d => dbud B d /\ SB d /\ d_t d = d_t d0) _ (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d));
        [| intros d Ed; subst d; split; [eapply dbud_eqh; [exact B0| exact E1]|];
           split; [unfold SB; rewrite E1, E3; exact S0| exact E2]| auto].
      eapply dT_bind; [apply (dT_KT _ _ TJ (KT_zalloc _))| intros ok]. destruct (negb ok).
      { apply dT_ret. intros d (Bd & Sd & _). split; [split; assumption| split; exact I]. }
      repeat (eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros ?]).
      eapply dT_bind.
      { apply dT_and; [apply (dT_KT _ _ TJ (KT_zlift _ _ _))|].
        eapply dT_conseq; [eapply (dT_zlift_val dmalloc dfree _ _ _
                 (fun a => forall ds, fst a = Some ds -> sp3 ds = 0 /\ forall tb, Pdef tb (zr_strm (snd a)) ds))| intros d (Bd & _); exact Bd| intros xa0 xd0 [_ HR0]; exact HR0].
        intros xt xsc xcf xa xg xE xds xHs. split; [exact (init2_sp3 xt xsc xcf _ _ _ _ _ _ xa xg xds xE xHs)|].
        intros xtb. exact (init2_Pdef xt xsc xcf _ _ _ _ _ xa xg xds xtb xE xHs). }
      intros r. destruct r as [os zr]. cbv beta.
      apply (dT_conseq _ (fun d => (dbud B d /\ SB d /\ d_t d = d_t d0)
                                   /\ (forall ds, os = Some ds -> sp3 ds = 0 /\ forall tb, Pdef tb (zr_strm zr) ds)) _
                         (fun w d => (dbud B d /\ SB d) /\ WB B w /\ WP w d));
        [| intros d [H1 H2]; split; [exact H1| exact H2]| auto].
      apply dT_pre_and. intros HP.
      eapply dT_bind; [apply (dT_KT _ _ TJ (KT_note _))| intros ?].
      destruct os as [ds|]; [| apply dT_ret; intros d (Bd & Sd & _); split; [split; assumption| split; exact I]].
      destruct (zr_rc zr =? Z_OK); [| apply dT_ret; intros d (Bd & Sd & _); split; [split; assumption| split; exact I]].
      destruct (HP ds eq_refl) as [H0 HPd].
      eapply dT_bind; [apply dT_hput_def_full; lia| intros slot].
      apply dT_ret. intros d (Bd & Sd & Td). split; [split; assumption|]. cbn [WB WP]. split; [lia|].
      exact (HPd (d_t d)).
  Qed.

  Lemma def_flushes_range : forall fl, Z_NO_FLUSH <= def_flushes fl <= Z_TREES.
  Proof.
    intros fl. unfold def_flushes. rewrite nthN_nth.
    destruct (N.to_nat fl) as [|[|[|[|[|[|[|k]]]]]]]; cbn; unfold Z_NO_FLUSH, Z_TREES;
      try (destruct k; cbn); unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK; lia.
  Qed.

  (** push: want_def's stream has its facts, the call's facts come from the program, deflate() is C' *)
  Lemma kb_op10 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 10) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_push_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
    set (J := fun d : DS => dbud B d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Bd Pd] E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => (J d /\ SB d) /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd Sd] [Wb Pd]]; split; [split; [split; assumption| exact Sd]| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
    (* t <- zget *)
    eapply dT_bind; [apply dT_tget_val| intros t]. cbv beta.
    set (J1 := fun d : DS => J d /\ t = d_t d).
    assert (TJ1 : tri J1).
    { intros d d' [Jd Et] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)| rewrite E2; exact Et]. }
    apply (dT_conseq _ (fun d => J1 d /\ SB d) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Jd Sd] Et]; split; [split; assumption| exact Sd]| auto].
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { apply dT_ret. intros d [[[Bd _] _] _]. eapply dbud_mono; [exact Bd| unfold BUD_W; lia]. }
    (* inb <- stage SC_IN K_RAW *)
    eapply dT_bind; [apply (dT_stage_val _ _ J1 TJ1)| intros inb]. cbv beta. apply dT_pre_and. intros [IB IL].
    (* oc <- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_bounded Lz SC_OUT *)
    assert (TJS : tri (fun d => J1 d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ1 d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    (* fl <- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.dsl_choice 7 *)
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros fl].
    (* gzh <- hd_get (ds_gzhead ds) *)
    eapply dT_bind; [apply (dT_hdget_val _ _ TJS)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[[[Bc Pc] Etc] Sc] Eg].
    (* r2 (         ): the driver has no guard; its premise holds at every represented stream (ZdNoGuardU,       ) *)
    assert (BAD : dslp_deflate_bad gzh ds (zlength inb) (Z.of_N oc) (def_flushes fl) = false).
    { destruct Pc as (R4 & RD & _). exact (ZdNoGuardU.rdi_deflate_bad_false gzh ds z _ _ _ RD). }
    destruct (deflate_gm gzh ds (mkZCall inb (Z.of_N oc) z) (def_flushes fl)) as [ds' zr] eqn:EG.
    (* deflate()'s bound (C') *)
    assert (BND : sp3 ds' <= B + BUD_W).
    { assert (LIN : Z.of_nat (length inb) <= 8192) by (unfold SC_IN in IL; lia).
      assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      pose proof (ZdCpTopU.cprime_deflate_ok gzh ds z inb (Z.of_N oc) (def_flushes fl) R4 RD TI TO DT IB
                    ltac:(unfold ZIface.zlength; change (2 ^ 31) with 2147483648; lia) ltac:(change (2 ^ 31) with 2147483648; lia) (def_flushes_range fl) BAD HD HF1 HF2) as C.
      rewrite EG in C. cbn [fst] in C. unfold sp3 in *. unfold BUD_W, BUD_F, ZIface.zlength in *. change (2 ^ 16) with 65536 in C. lia. }
    apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
      [| intros d Ed; subst d; eapply dbud_mono; [exact Bc| unfold BUD_W; lia]| auto].
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kb_tail.
  Qed.

  (** params: the same stream re-filed with DEF_USED, then deflateParams_pm, whose measure C' bounds
      (            's ZdCpParamsU.cprime_params_ok) *)
  Lemma kb_op4 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 4) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_params_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
    set (J := fun d : DS => dbud B d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Bd Pd] E1 E2 E3. split; [eapply dbud_eqh; [exact Bd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => J d /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd Sd] [Wb Pd]]; split; [split; assumption| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros lv].
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros stc].
    eapply dT_bind; [apply (dT_KT _ _ TJ KT_tget)| intros t].
    destruct (negb (zt_out_ok t)).
    { apply dT_ret. intros d [Bd _]. eapply dbud_mono; [exact Bd| unfold BUD_W; lia]. }
    (* the same stream, re-filed *)
    eapply (dT_bind _ _ _ (fun _ => J)).
    { unfold hstore, DslPrimD.modify. apply dT_modify. intros d [Bd Pd].
      split; [apply dbud_set; [exact Bd| cbn; intros z' ds' E; injection E as <- <-; exact WBw]| destruct d; exact Pd]. }
    intros ?.
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJ (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    eapply dT_bind; [apply (dT_hdget_val _ _ TJ)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[Bc Pc] Eg].
    (* r2 (         ): the driver has no D2 / 14x / C1 refusal; the 14x premise holds at every represented stream
       (ZdNoGuardU,       ), and cprime_params_ok takes neither D2 nor C1 *)
    assert (FB : (dslp_params_flush ds (-1 + Z.of_N lv) (Z.of_N stc)
                  && dslp_deflate_bad gzh ds 0 (Z.of_N oc) Z_BLOCK) = false).
    { destruct Pc as (R4 & RD & _). rewrite (ZdNoGuardU.rdi_deflate_bad_false gzh ds z _ _ _ RD). apply Bool.andb_false_r. }
    destruct (deflateParams_pm gzh ds (mkZCall [] (Z.of_N oc) z) (-1 + Z.of_N lv) (Z.of_N stc)) as [ds' zr] eqn:EP.
    assert (BND : sp3 ds' <= B + BUD_W).
    { assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      apply andb_false_iff in FB.
      pose proof (ZdCpParamsU.cprime_params_ok gzh ds z (Z.of_N oc) (-1 + Z.of_N lv) (Z.of_N stc) R4 RD TI TO DT
                    ltac:(change (2 ^ 31) with 2147483648; lia) FB HD HF1 HF2) as C.
      rewrite EP in C. cbn [fst] in C. unfold sp3 in *. unfold BUD_W, BUD_F in *. change (2 ^ 16) with 65536 in C. lia. }
    apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
      [| intros d Ed; subst d; eapply dbud_mono; [exact Bc| unfold BUD_W; lia]| auto].
    destruct (deflatePending14_m ds') as [[x1 x2] x3].
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kb_tail.
  Qed.

  (** reset (zlib 1.4,                  ): deflateReset leaves the measure 0; 1.4's deflateResetKeep does for a
      stream whose strstart is a u32, which the stream's facts give (Pdef_strstart) *)
  Lemma kb_op13 : forall B, BUD_F <= B ->
    dT (fun d => dbud B d /\ PSd d /\ SB d) (ZS 13) (fun _ => dbud (B + BUD_W)).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_reset_r2, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_ps B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP].
    2: { apply (dT_conseq _ (dbud (B + BUD_W)) _ (fun _ => dbud (B + BUD_W)));
           [| intros d [[Bd _] _]; eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| auto].
         kb_tail. }
    (* r2 (         ): op_def_reset_r2 reads no flag, has no refusal and always calls deflateReset *)
    apply (dT_conseq _ (fun d => dbud (B + BUD_W) d /\ sp3 ds <= B) _ (fun _ => dbud (B + BUD_W)));
      [| intros d [[Bd _] [Wb _]]; split; [eapply dbud_mono; [exact Bd| unfold BUD_W; lia]| exact Wb]| auto].
    apply dT_pre_and. intros WBw.
    assert (BND : forall ds' zr, Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) -> sp3 ds' <= B + BUD_W).
    { intros ds' zr E. pose proof (reset14_sp3 ds (mkZCall [] 0 z)) as R. rewrite E in R. cbn [fst] in R. unfold BUD_W. lia. }
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E. cbv beta iota zeta.
    eapply (dT_bind _ _ _ (fun _ => dbud (B + BUD_W)));
      [apply dT_hstore_bnd; intros z' ds'' Ehs; injection Ehs as <- <-; exact (BND _ _ eq_refl)| intros ?].
    kb_tail.
  Qed.
End Push.
