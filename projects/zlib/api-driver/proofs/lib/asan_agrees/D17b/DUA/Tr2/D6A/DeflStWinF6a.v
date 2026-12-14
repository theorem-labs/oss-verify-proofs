(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate kit, footprint form): deflate_stored's copies INTO the window (the used / slide part
   after the copy loop) at the kit's DI level, for any frame: [DI_st_win_f] (a window write that agrees with a byte
   function on [off, off + n) and with the old window elsewhere), [AF_win] (the write keeps AF6a: the window is no shadow
   and no image), [DI_st_matches] / [DI_st_high_water] (the two scalar stores DeflKit6a has no DI_st_ for), all ported
   from D6U/DeflStoredCall6u; [call_amcww6aF], __asan_memcpy(window + off, window + a, n), and [call_amciw6aF],
   __asan_memcpy(window + off, input + a, n), in the footprint form (DeflAwF6a.call_amcw6aF with the window as the
   destination). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflStWinF6a () := KReplay.lz_vm "#$2}I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn23nat00C!tke6ZIface3arrC<!stT4D17b3DUA3Tr23D6A9DeflKit6a2DIC56Stdlib6ZArith6BinInt1Z2le!xP>Z01!s`<3add!sC<6of_nat!sc=mul!tF@2C!x\r9ds_w_size!x825Logic3and00!vE>t!s]82eq!xjo7arr_len!usxindow!tzrget!|#<4bool00C!sF<andb!y8=le!sC?t!sC>subC9!u]T2E17BitsLib2BR!}8g6Segs6a8s6a_segs!#5^F1!~YrFd!ybs>ds_lit_bufsize!t~rRZ!t~s7ds_prev!s~whead!s~wstrm!s~s<ds_hash_!w|$8!t'T7CatExec6wbytes!|pY:SymEx2Expr2zw!sjY8DSLayout8p!#5'&!tZYFillWinMem6f!uJ%!w9r:set!tq`6MemRel5cell!#3E,!#?h62!sEA1!w2b6p!|S%!sld!|A$!slYZ!sl&;zsl_scalars!t_e!|z$!t_a9zsl_input!#5df!yY$BlkApi6a:zsl_outA6a!#6hp6RZmisc!s{q3CST!|Ss8cs!vz&!#J@;length!}ttcs_out_!#92u<cs_avai!xI$!wIq<region_facts!#AZ<po!#6|b=p_pending_buf!|Pb6zp!v%$!sla5zp_in!skV3D6S@DeflSlow6_1_free6wf_wsz!suoh!suqlbs!#HL<list00!#;ac=!#;a$_!|r&!zjp8apart_ijC4!zf&9micromega;ZifyClasses;rew_iff!}A$!#NE1Peano2lt!siB5mkrel!{v34Znat5Nat2Z6inj_ltK!#OL:1K!w0A1I!tO5:ZM!tZ,!t?$!vQ$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!yv=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#Re@1!sxA=!sx0C!xo<4find!~2d5!}-$!|X,5Lists7ListDef3nth!xe=prod!#3]W!#4t'!#@i%_free:zr_!#:O$!#F]<!tA%1!#B9s5rod6a!#Hg_9!s7$!#=[t3GDo!tg`6mappedC!#4|63not!w3<!#eD&2!#88q!t^%_i!#CK;3fst!ylk3ZRF!t7=s!}c4!#a9,!#Yvq9BR_st_far!#:>A7!#;%%!wx87iff_sym!#:]=7inj!sf$!sI=9is_nonneg!#DE;>pow_po!sN'!#cy74True!#dY=:pow!sf&!#;yA2K!#;yL2!#8IC5Psatz06!sOK!tLO1!#=G?3!sD@2!#=GE8!sJF5!#;CH3!#<5D!t`G!smF3!zj88eq_ind_r!sgE7!sIE5!#k<8or!#A>G6!#6B_;sub_franges!~tq5in_F!#=]dBcells_!#_v$_!#]X$!vM76!wY%!#Q{e7ZChkAdl4bnth!#r[<to_nat!uVd9!uV%ex!#sN<8leb_spec!#@?;8BoolSpec!#4a=8lt!sl%C3!#{V$7tactics<f_equal_help!#t{=ax!{r9!#Kz$fl!#8KA6mkapp2!sLB3in!#M?68ZifyInst7Inj_Z_Z!#LxDapp!so?@!#wc$_!x5%_eq!vW=max!vW$!#6sJ4!~Q>3Pol!#M}-!#xd53!#5ZH!#JiE4!z\d:!#Rw%nth!#IrA2!#45_A!~D&rite_other!w3K5!sOK7!#YnaA!#eg,_frame!swb8zsl_SIZE!#{Os!#`b$p!#I#r9!#d|$_st!xZa!#9i,_later!#G9Y3DS68ds6!vc%!ta_@!ta/hereC!$2R?;bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section KitWin.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation in_Fd := (DeflKit6a.in_Fd S p zp ds sp K).

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H;
  unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* a write into the window                                              *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_win_f : forall m1 m X off (f : Z -> Z) a (n : nat) (w' : arr),
  DI m1 m X -> 0 <= off -> off + Z.of_nat n <= 2 * ws ->
  (forall j, a <= j < a + Z.of_nat n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws ->
     arr_get w' i = if (off <=? i) && (i <? off + Z.of_nat n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  DI m1 (wbytes m (zw (W + off)) (fbytes f a n)) (set_window X w').
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStWinF6a ()) [] "#,ahp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=Q!s%$!sE%Q1=g004[S1>g005:S1?g006HS1@p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf7f6f5O<g007YS1Ag0085S1Bf5O2S1CQ!s8%SS1Df6g0090S1Ef3O1O2g009PS1Fg009mS1G!uv$!un&Hg00:KS1I!t@$O1O2S1JO2!u&%;eS1KQ1Af6f0!sm$<@S1Lf0Q1Df6Q1Ef5O1O2O2O2Q!sN$Q1Bf8f1O1O2Q1L!s1%Q!t>&2Q17!tA%M!s[%!v;%i201jpB1120g00<\S1N!tJ%=6S1OQ1=f4O2Q!s0$g00>HS1Pf9!sg$3!w&$!tE'0O2S1QQ!tl%JO2O2S1RQ!ss'?bS1SQ1=f7f1O3g00A4S1T!sB%ATS1Ug00B2S1Vf;f!vO%BOS1Wf1Q1Df;Q1Ef8!u`'f:Q1Df9g00BlS1Xf1f;!s?$1Q!t0$Q1Pf<O1f1O3n010!s#$20000O3!ug'11i!ug$1f5Q!xqR=f<f;O<Q1Kg00CIS1Yg00DJS1Z!w,-!{F,E^S1[!s4$!s++!s//!s5+!s8%!y$&\O1S1]O1S1^O1!s$,S1_!s,%`!s</!s9%a!tL5!t+'!sT6b!sT:!s/+_!sZ3!s^%cg00FC!vB>O6S1d!vh1Q!{\$GTS1e!{G&!tK$!~L$fO2S1gf=f<O;!vp%I3S1h!wWP>f!x`'g00JDS1i!s2&K\S1j!s2&M4S1kf<O1O?!zo$N!y>$If<O1Q!}/,3!sB+g00NLS1l!sG%l!sG-!s`%e!s?%!uH'O3!}:'!ycQ?g00OiS1mf>g00PkS1nQ1Dg00QoS1op,1pO1f<O2!u:$S7S1pf;f:f9O3!|Q$T?S1qf=f8O2O<f0Q1YQ1ZQ1aQ1bQ1cQ!wP5gf?f>!w1$Q!w+RAf@Q1Pf?O1Q1i!s,%j!s,%kf?!vu4?!vu:Q1l!sB%!vp7?!vp9!tyTBfAQ1Pf@!ty%!s,$j!s,%kf@!ty4@!ty>@!ty;@!ty5!xiSCQ1mfBQ!x_$Q!xZ+@!#4u$pf?f>f=O3O3Q1qfA!xr$!xP$!v%QDfCQ1PfB!v%%!s,$j!s,%kfB!v%4C!v%>C!v%;C!v%5f1!tvSFfEQ1PfD!tv%!s,$j!s,%kfD!tv&g00UZS1rQ1ZfF!vP+Q1GQ13!|-$V]S1sg00W<S1tO1!#:P$Q1PfE!#;T$S!s5/O7!uU$!st%g00W[S1u!sy'HQ1s!s%$t!#5M$v!sr'i!sr1i!sr9XaS1w!sr-!se+j!se1j!se-g00YgS1x!sj'[2S1y!sj%!vT&1SQ1k!sX$6!sV%\8S1z!sV$!sH$!sD'4!sD%]AS1{!sA23!sA%^]S1|!wfPGfF!sj'<g00`2S1}!sN$!vn&!v%&!uI&!sQ'5!}y%!#5qXHQ1mfG!|-3E!|-'DfCfB!|-'FfA!|-'!wK$H!y54!x<'!y',G!y'1G!x73IQ!x~0!xq-H!xq1H!s`6!xl:!s`0j!s`0x!s`&!xb7H!xb&Q!x]%I!xB+H!x]&Q1{!s<2!}s%!xSQJfI!se'<Q!xN-H!xN%!s,$!u'$!sL'!xN2!uv'J!vX<I!vX1I!vX3J!vX<!s`0j!s`0x!s`&!vX7I!vX1J!vB+I!vX-!s<1!vXWKfJ!se'!vX0I!vX%!s,$!u'$!sL'5!{~]LQ1mfK!{~3I!{~'HfGfF!{~'J!|>$!{~,L!w`<K!w`1K!w`3M!w`<L!w`1L!w`3M!w`9L!w`1M!wJ+L!w`-!s<1!w`WNfM!se'!w`0L!w`%!s,$!u'$!sL'5!{87N!ut<M!ut1M!ut3N!ut9M!ut1N!u^+M!ut-!s<1!utWOfN!se'!ut0M!ut%!s,$!u'$!sL'5!zT[PQ1mfO!zT3M!zT'LfKfJ!zT'N!zl$!zT,P!v|<O!v|1O!v|3Q!v|9P!v|1Q!vf+P!v|-!s<1!v|WRfQ!se'!v|0P!v|%!s,$j!s,%!sL%5!yp0!u8$R!u89Q!u81R!tz+Q!u8-!s<1!u8WSfR!se'!u80Q!u8%!s,$j!s,%!sL%5!y4YTQ1mfS!y43Q!y4'PfOfN!y4'R!yL$!y4$!v@$T!v@9S!v@1U!v&+T!v@-!s<1!v@WVfU!se'!v@0T!v@%!s,$j!s,%!sL%5!xP-!th$V!tR+U!th-!s<1!thWWfV!se'!th0U!th%!s,$j!s,%!sL%5!x$WXQ1mfW!x$3U!x$'TfSfR!x$'V!x@$!x$$!up$X!uZ+W!up-Y!s<+X!upZZfY!se'!up0X!up%!s,$j!s,%!sL%5!wX+{fZ!tM+Y!tMZ[fZ!se'!tM0Y!tM%!s,$j!s,%!sL%5!w=U\Q1mf[!w=3Y!w='XfWfV!w='Z!wU$!w=${f\!uU+[!uUZ^f]Q1kf\!uU3\!uU%!s,$j!s,%!sL%5!vz&!t5Q_f^Q1kf]!t53]!t5%!s,$j!s,%!sL%!#`7S`Q1mf_!vb3]!vb'\f[fZ!vb'^!vz$!vb$!u=Qaf`Q1kf_!u=3`!u=%!s,$j!s,%kf`O1O5f0!sN/a!sN%!s,$j!s,%kfa!ue%!#T+'!#Ky&b!#;U$JO3!sC4i!sC'!#Tm7!#<>&!sJ&l!sJ4?g00aDS1~Q1k!sL$1Q!s2$!sO'1S20!sx0DQ1Eg00b]S21!#^m$c=S22!se+O2O1S23g00dXS24!s>+S2!yE$DQ1EQ!s`$Q!s[$!t6+O2S26O1S27Q!s\$!tO-8O2S29!tT&AQ1BQ!sr%AQ27Q23O!#KR/!yAQeQ1mfd!yA3b!yA'af`f_!yA'cf^!yA'!wd1d!wd?e!wdFe!wd<!wS%!sG$1Q!wP6!vi/!sL%!wF%:!vc%!s9%S2;O2Q!v`2;!v`,:!v`1!u94f!u9Ff!u9Cf!u9Hf!u9,<!u9&!s9$S2=!u95=!u9,<!xq]iQ1mfh!xq3f!xq'efdfc!xq'g!y1$!xq4ifh!vAFi!vACi!vAHi!vA,>!vA&!s9$S2?!vA5?!vA,>!xR>jfj!tkCj!tkHj!tk,@!tk&!s9$S2A!tk5A!tk,@!x+[mQ1mfl!x+3j!x+'ifhfg!x+'k!xD$!x+4jfl!usCm!usHm!us,B!us&!s9$S2C!us5C!us,B!w^3!tE'n!tEHn!tE,D!tE&!s9$S2E!tE5E!tE,D!w8YqQ1mfp!w83n!w8'mflfk!w8'o!wP$!w8'!uM'p!uMHq!uM,F!uM&!s9$S2G!uM5G!uM,F!{J4!t%4r!t%,H!t%&!s9$S2I!t%5I!t%,H!vNWuQ1mft!vN3r!vN'qfpfo!vN's!vf$!z`-!u14t!u1'!u-&!s6&!u'3!sB$u!sB&!u4%!so2!sC&!s&$2!s`3v!s`?v!s`,!v&SyQ1mfx!v&3v!v&'uftfs!v&'w!vB$!v&$!th-x!th?y!th,g00f5!tjC5flushp,2ra!tw1p,2HHO<!v5$KQ1A!s?&sp!tH$!s0$g00gPS2JQ1HQ1G!#}l0!#}f'2KO1S2L!s2%MO1S2NO2S2OO2O2S2P!t-+Q1Bp,1SO2S2Q!s5$Dp,1S!#}A3!$#54!s2%!t;&RO1S2S!uz$!s$2S2TO2S2UQ2OO2S2VO2S2W!tL'LQ1B!wS+O2S2X!tQ%!#ji,JO2!sa&YO2S2Z!u//!#b8'O2S2[!sa'u!sa-S2\!sd&]O2S2^!sd1w!sd,_!sd'!#[\'F!v}$!#7?'2S2`O2S2a!sv&bO2S2c!sv/g00gmS2d!s{'!sx&!s7'Q1gO2S2eQ!wJ'f!t[1y!t[,g!t['!s:&!wT3!xJ%hO1S2i!w+'jO2S2k!tk&lO2S2m!tk2i:S2n!zB$!t4%o!to'!s;'Q29O2S2p!sk&qO2S2r!sh/j@S2s!sh-t!x0$DQ!s;+!#:v%20O2S2u!x$+vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!~m%2PQ2~!~>S~Q1mf}!~>3{!~>'zfyfx!~>'|fw!~>&!t9&KQ2WQ2}!tBRp+01CQ1mp+01!#|C2p+01!#|F'~f}f|!tK&p+01A!tf$!tN$!tE%KQ2ZQ2|!tNVG!tN&F!tN6D!tN&!tv$!ts$!tK$!tW-E!tu'!tZ$!tQ%KQ2^Q2{!tZVK!tZ&J!tZ6H!tZ-G!u#$!tN$!tZ-I!u%'!tZ$!tQ%KQ2cQ2z!tZVO!tZ&N!tZ6L!tZ-K!u#$!tN$!tZ-M!u%'!tZ$!tQ%KQ2fQ2y!tZVS!tZ&R!tZ6P!tZ-O!u#$!tN$!tZ-Q!u%'!tZ$!tQ%KQ2mQ2x!tZVW!tZ&V!tZ6T!tZ-S!u#$!tN$!tZ-U!u%'!tZ$!tQ%KQ2rQ2w!tZV[!tZ&Z!tZ6X!tZ-W!u#$!tN$!tZ-Y!u%'!tZ$rQ2wg00kE!t:&3HWF!#?C+!#6=$MO1S30O1S3!$,I-!#7N$!s5'!$9Z62Q30!#:q/32O1O2S33O2g00lT!tB;3O!$->-!t7%l!t71!sq$1O2!sp$mc!sp@e!sp-L!s5,Q!#>H+6O1S34O2S3!#b]%!v^$]p+01\!w8$O3g00o2S36Q1:O1g00o!wQ$^!sI+]O!$06$>Q21Q1:f0O2!sB$O3g010aS37!#@i`!$%K+vg0128S38g012cS39!sA-!uY&!up'HO2S3:g013;S3;Q1>Q1=Q39Q1EQ1Lg013`S3<!se,!$0l&14BS3!$Gz$!s9%O2Q1vQ1HQ!s<&!s~$>O<g014\S3?g015<S3@O1Q36Q3@!sk$5hS3AQ1=!s3$6FS3B!s3+dS3Cg017HS3D!s;'83S3Eg018RS3FQ3Fg0192S3Gg019RS3HQ1=g01:=S3I!th0S3Jg01:`S3KQ!sA&!tm$LO4g01;GS3MO7g01;gQ!t;&Q3GO2S3Ng01<If0f2!uM$Tg01=;S3OO2!x7$!s6$[f0f2O2Q3OO3dg01>G!t/$Bf1O3O4S3Pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q3:f0i257__arith!s<$5O4Q38!w^$v!$4;&!s%2vO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3W!xj&!#FZ'4O1S3XO1S3YO2S3ZQ!xp4Q3<!xF'>Q3WQ3Y!xO&!sX%[O<Q3?Q!xE/Q!x@&Q!x;&Q3C!vt,EQ!x#$Q3GQ!wu$Q3LQ!w[+!sy%\O4Q3MO7Q3NQ3P!vS%!vG%!v>'Zf0!v3'S3]O@g01>fS3^g01?mS3_g01@!xT%=O2S3`!z|'g01@i!|A%1S!|N'!|n-O6S3ag01B<S3b!sf%Q1BQ1BO4S3cO4Q3_Q3`Q1vQ3aQ3cO4S3dO2Q!}mevQ3S!xM,3S!wm/2!x<$eO2S3f!weCSQ3e!we'!sX$g!wep!sy$h!weDf!we,!uK&3SQ!z:'3e!xU&i!uC9!u:&g!z&'!yweh!u8$!ylEi!u,,O@Q3^Q3d!x_&3S!x_'!x\kQ!x\-Q!}K3!#O^$3jO2S3k!xaCQQ3j!xa'!sX$l!xap!sy$m!vZDk!xa5Q!xa,j!xa&n!xa:!u:%l!xamm!xaJn!xa=Q!xasR!xa-R!xa,fO2S3o!xTCRQ1f!#<G&!sX$p!xTo!sy%q!vMDo!xT5R!xT+1f!xT&r!xT:!u:%p!xTmq!xTJr!xT=R!xTsT!xT-T!~70\O1S3sO2S3t!x\CTQ3s!~2'!sX$u!~2p!sy$v!vUDt!x\5T!~2,s!x\&w!x\:!u:%u!x\mv!x\Jw!x\=T!x\sU!x\-U!#=K/KO1S3xO2S3y!x\CUQ3x!x\'!sX$z!x\p!sy${!vUDy!x\5U!x\,x!x\&|!x\:!u:%z!x\m{!x\J|!x\=U!x\sV!x\-V!~:05O1S3}O2S3~!x\CVQ3}!x\'}O2S40!x\p!sy$1!vUD~!#Gh,42!x_'V!x_,}!x_%43!x_:!u=$40!x_l41!x_I43!x_=V!x_pt!xV$!x_%t!#S=+B!#PI$44!xW:tQ1B!#=@&B!#Rr+>!xTdI!sy'S45!vJ$L!vJD4!~2/]!vM&!#L1$t!vJ'Q3dO2fx!$5>Qp+01kp+01jQ!s-%i!$5G$Kg01B\S46!sG$O1Q1K!s}&!s6+g01D3S47g01E:S48!t9C!t/&jO1O8p+01l!sq%3!sq%FLS49!s8$Q1X!s_+O2S4:!s/$3Q19g01GPS4;Q1NQ1;!uW%f0O1g01GiS4<Q1:O1S4=O3O1S4>Q!sP++01mf1O1Q!sB%!$s3&61xpB1126!#|XW!s|$!#`+%l!#`+5jO2O1f;!#_r'!ut$!$$p&!vw%m!vw2n!s6$Q47Q!vmLm!vm'o!sg%3!sg$!vh$nQ!vZ-Q!v-120!v-4!v%1!td-o!tdUn!td&20!sg%!td-o!td?1!td>!weU21!we%20!we6n!we$?!we+o!wz'<f0!ur+21!urT21!ur'3p+022!ur-22!ur?4!ur@!tRQ2!tR'4!tW$!tR/3!tR?5!tR<!wDV5!wD&4!wD522!wD$C!wD'!vJ$1!$&;&!u`O4!u`'6!tA$!u`/6!u`?8!u`>!sg'7!sg?9!sg:!vGV9!vG&8!vG66!vG$G!vG+7!v\'!vG$!tu$9!tu?<!tu:g01HK!#B&d42O>Q49!si%g01I!#_U&!#_H&g01J?!s^%1!#`98!#_g$4?O3g01KK!sf&4?O3!s8%hS4@!${GE!vb&<!vb6:O2S4AO1fKO3S4B!vh&;!v}&S4C!$|#Vp+02=Q4BQ1PQ4CO1Q1i!s-&j!s-&k!s-$O?S4D!t,$!$2Q$I!sD&!$w58!sC&!$w65!s@&!$w70S4EO2g01LC!x9a!vX%4CQ4AfKp+01lg01M[S4F!#oN/KO2S4G!zE$!th,EQ4GO1S4HQ1E!sA%1O3S4I!#B6+!si$O1Q1E!sZ%O1!s?$>g01NB!sm+!%4?$Ef0!um+>f1f0!xs$N_!s1$2O3i271ypB0127!s+$6S4JQ4GQ4!#nn&4HO2!tU$!t],!#CM&!tm+2O<fJO4S4KQ4Ig01OBS4L!$K}/+02<!#s{$S4MO1S4N!$,Y&EQ!s7%OO2S4PQ4L!}9$O1!sF+!s6&O2S4QQ4LQ26O1S4R!sF&27O2S4SQ!t>&:f!sn$TO1S4U!t1-!s7$VO2S4Wg01OgS4XQ1HQ2NO2S4YQ44!su'N!#FM'2O!%7^&!%;@%4Z!sw'HO2S4[g01POS4\g01PkS4]!sw%f1O3pB0000i282Ha!vt$8S4^Q4[Q4\!t6'!t'/!sF$_Q!ta%34O2S4`!ta,34!ta+35!ta3a!s|&!tL%34!tL,!tF'b!tF0!sh0!sF$cp-0!s%/!#36%!s%-g01QOS4dQ3@g01QoS4eg01R[S4f!sD%SDS4gQ1=Q3QO2S4hQ!s?$Q!s:%!$~\&2S4i!s9'tO2S4jO3S4k!zM$SmS4lO2!#J#&O3S4m!#uc,TYS4n!sx$!s+4!#JI%f6g01U7S4oQ1=f6O2S4pO4S4qf3!sU'o!%<N%S4rf6!s^'O4O4f2!s4,f1!t+9!sk05O2S4s!sk/S4tO4!s|1Q!#wX+UUS4u!#L06g01V9S4v!#LL8!#LcD31O2g01V]S4wg01WDS4x!v~$!u]$y!#Lu%g01WgS4z!su7f8O6S4{O7Q4<Q3FO1Q!tx9Q!tsW45Q4wQ!ta&2Q1]!xt%|!#N]&!ta:9O6S4}!ta~!ta'[Q12!#sL$4~O1O2!tfB:O6S50!tf|3K!tf'3O2S5!#WQ&S52!t_;;O6S53!x&~!x&,!v?%S54!vBB<O6S55!taE!yNP!$$8$56!v0+!t,,!snEg01XKS58Q1=Q51Q56O3S59!sq&O8!s$,!#V+:i294__x1pB0129i2:4__x2!s4$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%Ai2B4__p!sz%Bi2C4__p!sz%CS5:!#7bC!$1E%31f2O2f!#H\%1AQ1Bf6O2S5;f8!s:%5;f:!sD&LQ1Bf3O2f<!sU/7O2S5<f>O2Q5;!#;O&Df6!s?%=!#:70!s+>129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CS5>f0Q2VQ2YQ2]Q2lQ33!$EJ,!$Gn%p,1S!#DA+p+02!$B>,Xf^fjfnfrp+02>OA!#[Q$i2D7__sat29!s7$Di2E!s7%3!#[s$Ei2F!s7&1!s7$Fi2G!s7&!yH%GS5?i2H5cstr!s8%Hi2I!s5$!sX%Ii2J!s5$!sx%Ji2K4cstr!s4$Ki2L4Hlb!sB%LS5@g01XnS5AQ1>!#B`%>!w?$D!#H_2;O2S5B!#Cs&2S5C!$6^,7O1S5DO2S5EO2i2M1n!yU$MS5FQ4KQ4IQ4NQ!#BX/4QQ4RQ4SQ4UQ4WQ4YQ4ZQ4^Q!#@2'!su%G!#@2+5D!#@2'5E!#@215H!#@2/5D!#@235I!#@2/!sh0!sF$JQ4`Q4aQ4bQ!#@>,!{T6!#>u+!#>j54qf4Q4t!#>04oQ1=f3O2S5K!#=O+!#6LQ4{!#4;@!#40$4|!#=Q%2jO2S5LO3!#4Q$YLS5MQ!#i&$11Q2MO1O3S5N!#5I'O!#85[4}!tgG51g01YoS5P!tT&4yO3S5QO3S5RQ4wQ!tZ+!tW\50!tWH4!v@'TO2S5S!v@$!tL,S5T!#9Ta!t5&6!#>D,!#9W%UO3S5V!t=$Q!t=+W!#9bH!s|&9Q!sl%X!sl$!x@+8O3S5Y!#9k1!#9g:!#9_$!#9W$!#9O$!#9G$!#9?$!#97$!#9/$!#9#$!#8w$S5Z!#8U@f6!#3B$f5!z;$!$U$%Q1Kf8!s?&!$V>%f4O2O2S5[!sI-:!sI&6!w]$!s?+!s:$4f5O2S5\!sd&6O2S5]O2S5^!#4[%5\!s;%_!~z4!#8idS5`f0Q2QQ2XQ2g!%/$,!#8N-!#PS%C!#6'$!%LA+f`fpftp+02?O=!#8T$!#8I$!#8>$!#83$!#8$$i2N!#89%!wl%Ni2O!s7&4!s7$OS5a!#8A$!#88$!#8/$!#8#$!#7w&bQ4GfJO6S5cQ!#7|/g01ZRS5dQ1AQ2UQ5B!v{%5Cp,1SO2O!#>Y$M!#7UU!#65+!y$34dQ3@Q4e!#Nk/3RO2S5!s:+hQ4jO3S5fO3S5gQ4lO2S5h!sa35!sj11vO2S5iQ4iO3S5!sf$k!sa&l!#OH+O3!#7P8r!#7C-S5m!#NP+sf3!s@/nO4S5o!#7TAg01ZlS5p!#3,[1Q5SO3S5q!~/$!#EY&!#3hI!#6K+xQ1=Q2!v{$rO3S5s!#5,%!#I\+t!#5,hU!#7_%u!t,$s!t,+v!#H`e5U!su+w!su+!vzX!vl%V!vlOV!uO$!vS2x!#6L&!#6JXQ!{y2!}7%1Df0Q2TO2f!$R]%5[f0O2S5y!#5I'3f4O2S5z!#5I%5O2S5{O2S5|!#GS%!sE$}!sw,3!#66$5\!sx&_!#?U$~!#5e9!#5_=f0!#5-3A!#F`2p,1SfSp+02=!#Fa$8!#53@!#4f@!#4c%!#4`0!uQ&2e!#4[,!$g\'!#4`y!#4c'5l!s/'h!#3W-S60!#3Z<4pO4S61f1Q5nO4S62!#CnB!#3;]U!~X31\O2S6!tq$4!{'365!#47J!sz$56Q3q!ud%6!}K0!#3Fg4yQ5rO3S67Q4wQ6!#UE&S68!#U$f!#]$&S69!#3F_!up&u!#3FNu!uO$!wA2:!#3F`!#Bj$Q1!#3O<2Q5{O2f0O2S6;!#3c'1Ff1Q1fO2O2f!#~]$5^Q1C!#35-1Ff4!sI&Q1Df5f6O2S6<!#40&Q6<f7O2f3O2S6=!#3LT!#B,$!#3RF!$`A-!~=&fR!#3a,9!#3asg01[PS6>Q1dQ!#R3+!#X^$M!w#$KQ1AQ5Bf0O2!%{K%D!sP%p+028O1O2S6?O2O2g01\Y!#t#=f1Q!#qH1MO2S6@!#4V$!#qH,6@O1S6A!#nL,3S6B!#qH?4JQ6@Q6A!#p;%6A!#pU$9!sj,!#pU/!%}~$<fLO4S6CQ6B!#o8+NO2S6DO1S6E!#9U$!t`$!s7$FO2S6G!#6X%;!#pC1;!v$%H!#6j$!#J<;!#D72!#l,&5iQ4jO3O3!#CC$6I!#C~6k!sE&!#7-0J!#T4>!#7:&5!#T3,!s215K!s,$!s\6s!sP0!#Tu0!#kC5!#d@n!#3N%r!#7y&!}G$KO3S6L!#7-/!slBUQ3K!sr&6L!#Q:,5!ws%MO3!#7vn6KQ6MO3S6N!#7v/!#7se6K!#6D'O!#7sB!#gS97O6S6P!s[<{!s@<!x+Wr!wkZ5rQ64!w[0}O7!s$$!#9/b!#Tm/!#Tj<!#eV$Df1!#8;$Q!#5L/6Q!#T\$!#Ba%!#T2&!sP$RO2S6S!#9N$f8Q5df9Q5d!sw%f4!sJ%TQ1Lf3Q1Df4Q5{O2S6UO2O2f!%Ey%!#9MW!#TN/f0!tB+!#es'!#hU$Lf6Q2\!#;D$!sH+w!sH4a!sH1!#9z'!sH,e!sj2y!sH4kO!%6r+!%+g'!sF-pO!%C1'!sN'p,1S!sH-U!sh-4:!s?+p,2s!sc$!#6p%>!#<+$!$wA/!#Vj&6f5p+02:!#7@$;!#;},!#;_5O8i2P2Hx!y3$P!s+$6Q!#;Y$4A!$+F-e!#<1%OFQ4@Q4DQ4EQ4@!%fn$Q4!%3n+!$tE+!%wE-p!$1$%6V!%fz$!s6&!%nN,!sj$!%o18!#9Y,W!%o7'!s;-XO7S6Y!sp1!%hM8!s[-Z!%hS'!s;-[O7S6\!sp$x!sp'!%c15!sX'6S6]!sS$z!sS%!sJ$!sF-4S6!%5j${!sC63S6_!sC$|!$4'X!so+<S6`!%W#&!vv$!v<,!uT,!sV-5S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2Q5A!v6$!%Rc%!v<-!#Yk$!w%$!$6q$=Q1nQ5BO1fLO3S6h!xs<f0!xe,7O2S6iO7i2Q1z!z/$QS6j!tD'JQ6jg01]mQ1Zp!$7|$!sz+J!%}r'!tc+p+02:fKg01_AS6kQ1=Q!tu-!tr&!tcB!sv&<O1O2O!$3b$Qp+01cQ!%-y$FO6!#Plc!$PG2!#lx$!vt$l!#?&B!#Y#F!#K0+m!#;j'6m!#9+B!us$!%?~$B!t[%n!#6{-f0p+02Dp+02>O2!#3N,!#HMT!#sa5!x2$!#sP'Q1J!#Tyq!w94!$0#,2O2S6of1Q5KO4S6p!wI`59!wI$!#T7&5UO3S6!$kQ&S6r!wW,r!#=]N!u@,!#O4%!wh%s!#<h%!u9$t!#Ne&f1!s7%uQ!#<|$v!#<3:!#NH=!|<$O4!xV`!#M}%!x0_!#@%%!x,3!|6E!#rl:!$-U;3O6S6w!#E{,!|@E!#B-%!#At%!$$Q&0!#`Q%!|M1!#@2$f0Q2Y!#=3+nO3!w#a!vxS5GQ5HQ5IQ!#zz3!|6@!|+$!#i{+6x!#zLZ!wA94O6S6y!#\~O3LQ56!#O\$z!}#$!#xv5!#Zk@!s]%!#ut&S6{!}EN?!#GX,Kf!}+'0!}C&!%Sr$!#t[/1Q!}T$!$#I1!}B/!y1$X!#CH6p!}<HN!s+$O!yGAO<!#C%FJ!uN$T!s+$UQ1Vp+02;!#Iv$Wf0!#7S,!#V#%LO2S6|O1S6}!#FJ$g01_]S6~fLg01`mS70Q1X!#96$;!%VP&!#<Z0f0!&T:2!w-$1O7g01aMQ1ZQ!#?7=!u%9<!u%3<Q6A!#H;%6~fMQ!te-<!te6=!te=Q6i!sN$R!#@7&!tH1!#=b$71Q!&WE%!s:$!#6^%:!#hv$!#@;$<!vk,Xf1!tC%2S72!%Bo$!tZ->!&WU$S7!t]2!sH$N!tQ6>f2O2S74Q1Wf2!t4&>Q4V!uv,O!uv&!tW$>O2S7!#Ub$76!tH0?O1f2O3S77!tH1f0!#^Z%Q!#=e+:Q1>!t]3!tQ3!#=y&!tU$76Q!s~3!s`?p!#Co&!v^'=!xH+75!vR$!st3!#`N&g01bXp!wa'g01c:S78Q1A!s:+Q1L!wH+Q71O3!tN$TQ!sL+?f3!sL%3!v5%2!u`2f!x]$5!t`&A!#NY+O2S79O2S7:O2S7;Q6~fR!wB&5!sQ$O2S7<!z=4BO1f5O3S7=!v?87;p+02@!t=&?Q7!{%$Q!sT3O3f1!u7&@f4!uq%^f5Q!t`%>!uU$L!s6&Q1AQ79f5O2Q7:O3S7?Q1Wf6!t1&!#`m&?!wG%S7@!v='Lf7!sJ&C!sJ&@!ul%!uP$B!s}$Af7O2S7C!y533O!|:%DQ6~fV!v5&9p+02EO2S7EO1S7FO2S7G!v;0FO1f9O3S7H!v;9!t\$D!td+7!ss$IO1S7JQ!sZ3!vA%Lf8!sU&D!#A@+O2S7KO2S7!#F2$=!s|11EQ7FO1S7MO2S7NO1!}D+!#3[$E!sw,Xf:!u,%!~9$!|H'g01d@!s[$!t$%!sS%7NQ7I!#e{&!&hn%!s@$O2Q38!v_&!sK$!#gQ+!t`%g01d]S7OQ1B!ui&PO2S7Q!sQ%3!#Ds'!$Ys&=f!#4~$6!s9-!$Ry$e:!u?&1f0!$ai$!$Y`+!tJ$Qg01eX!sw'!s%/D!s~0!s19D!sS&3!t=&f>!tH+fa!#F?$0O2O4O2i2R1m!s]$R!~$%!u_$!wF%3!vW'CO2Q7MQ7Pg01gES7R!#j=&!s%%E!s%$!tX9>!#j+'!#4E$!uY'FQ7PQ7R!sA$!sr'70!sa0E!s:$O!#Cy%!s<%g01gjQ7EQ7E!t#&7EO2O<S7SO<OBQ7I!xJ,7IO2O<!#lx1!%PU$!xy%!u]$BO3S7TO2S7U!s5&!#m5+7UO1S7V!zn&BO1O3S7W!#m5B7UQ7V!tR'V!#6G$B!sj,!#m5/B!{j%XO<fUO4S7YQ7WQ!$^b4G!$^b%7ZO1S7!%gD$B!tp$!s7$\O2S7]!#Ex%DO!#mE0D!s`%^!#n7'!uy&Gp+02Fp!~h$3O2S7_O1S7`!t&-_!s`%a!#Fl$g01hW!sA$Xf>p+02JO2S7bO2S7c!#`5&L!|$$b!#7b'!|9&!sK$dQ7bO3!#_U'7b!$~-%!sO%dQ1B!$eB%7e!s^&1Xf?p+02K!s=%!#o,$!#L5?!s%+!#o92iQ4kO3S7!$4[%7h!#p,:g01i9!s-&b!s-%jC!%Sv&5iO3!$5Q$7i!#p/&!sn+7i!#p@3!$4{35m!#Rd&7j!$$7Y!#IpP6O6S7k!#IpA6g01jaS7lg01kHS7m!s<$!$39%7n!#Io,!#khU7nQ4wQ45!#khH6Q7l!sS,!#p<c4y!#m50!$C:H9Q7l!#L~+7n!#m=+!#m0Z?!z^3!|>$f4!#8S&Q1Xf!#~4$7o!|2/o!|2-f1!|1+Q6T!#:7'!s^'p!$#~$1X!$BW$O2!&vk&!#lOE?f0!%0z&XfEp+02QO2S7qO2S7r!s5$fE!#B&$Of6f@O7!#MF,!#M@5i2S3z2!$#$$Si2T3H!s3&T!#MTA4O8Q6~Q7TQ7FO2g01kkp!#7S&Bp!#?P$F!%3&%7F!#6>$2Q1LQ7P!#6N-!%308!#9i%Sp!#7517XO<Q!#6w$7[Q!#6E/7^Q7`Q!#5W&Q7cQ7eQ!#46B!#49A4hQ7g!#3C06I!$A6=6o!$hK94!s65rO4O4!$AE-!#{yD!#3lP!#3QC1Q7lQ!#3G$!#{J'2h!#9>$sQ5U!#vp/!t296P!t2G!#3&l7s!#xd,U!#XD$!#|=e5UQ4wQ7s!#4%P1!tZ$6!#3v,!#3x[B012@!zN6!#4%00Q1Xf3f2O2!#3~%f5!s@,!#3u&1Lf4!$@n$!#z2&!#3k$Q1L!$A&$!#yGQ!#yA%!&,j$7q!#5;$7r!#4%%!}R&NO1f5f6f<f@!$3T/!#Z9:S!#3iH!u|$K!#Nq%D!#|d-p!#Kb,C!#Rd-?!$2n3!#Ay%!#At$!#34$3O2S7t!s2&!#Dq,tO1S7u!#Bj,3S7v!#DqCtQ7u!#Dq&u!tT%D!sj,!#Dq/D!ty$<fWO4Q7v!#Dk5I!#Dk&w!#DH,Q7wO1O2!#5C%F!#Db1F!sB&!ud0Ip+02Hp+02G!ud%x!sv0x!sZ%!#dG$!#mER!#m'D!$+LW1Q4!$N],S7!#d2B6!~i-1!#4]0S7z!}z+7z!#mqYKQ1A!#mq$Q1L!'5p$0f!$$//!#mq$Q1Lf2Q6QO2!#cV;;f0!|7-;p+02Of:!#mg`O2i2U2Hj!u-$U!s+$0O6O!#Qu%!#VS-Q3OO2S7{Q7GQ!#Uz:{Q!#Uc7ei2V2H!#OL$Vf0!yZ%7Kf8O2S7|!{['HO2S7}!tG5g01m7S7~O2S80!tL>80!tL:!tF,i2W1bn200212W!sK&11000!s'$i2X2!$k:%X!s+$Wi2Y1H!se$Y!u,%Lf4p+02@O2Q7>Q7?Q!#ZQ'7BQ!#Z%47~f1O2S81!u,?1Q!#Y8:7LQ!v/57~!wP%82!s{?2!v&DQ7|!t+9!w0%3!t+?3!t+D!w'<!v}/!vx,!sU/1!sU;Q6DfMO6!$$x+9f1O3S8!%B$$!#X/%!zx4!#gZ26!&E}&6~fNQ70Q7!#hv$!#g-384!zx$Z2Hi!tw$Z!s+$1f0O:i2[2Hc!td$[Q6g!$$S&6Vp+021O6Q4@Q6YQ6fg01mWS85!$&K+!$0P06WQ6X!%8%'_!%WLc4w!%QkE1A!tL$HO2!%Qs&!s9$EQ1v!tg$O2eS8!#yZ~!#yZT6mQ!#y?WS87!#yB,Q!#y;;S88f0Q2]!$:8+j!#y>~!#y>P!$l9<!s%$!$f=8SO2S89!#X0'nfS8:!s1%o!$3?$HO2S8;Q4h!#X/%!$I53S8<!$I3C!#KP&8!$'~%7O2S8=O4!#Kq'4p!sB+8O2S8>!%5~55n!#K{D!#UJ@!%+U,2iO2S8?!#>>&8@!#II_8?Q7l!$WU,8A!suC!$uI<!$w`]53!#@TA!#@N's!$u|1!tA]5Q!$v_d6Q7lQ5r!#MsI!$hiD!$h<,6{O8O8S8BO!%10E!#C$4!s+$!$Z[/i2\4__x!#kX$\i2]4__x8!s4$]!#3S$!s+$!$HtC!s%'5<!#Ml%8f4O3!$v9-8!$vu2<!s?&3!$$|%!|T$C!sI0!$7:%f9!$vu0!t/$6f9O3!t&'f9O2!sm&:O2O2S8D!#I$$f9O2S8E!tR+!sJ%9!sn$!%'038F!#OF7!#OXN!$wO-\!s+$]!#Op-!s+$A!$wX%[Q2g!$%3+WO2O1S8G!$wjJ!$E\,!'>`%!#7k&7f;f`flftp!&E1%2?!#CE$C!#8&E!$+,GQ5@!$<&-5FQ5b!w%%!$Hm02S8H!w,$S8I!$Hx&S8J!$ji71!&Tt-!&T6$!uY-<!st%K!x#%!$k9+!&Uc+!$k9~!#9_,!#9T&Q8:!s+$;Q5eO3Q5!#9B,!sX55f!$[m68L!#>a+!$kUZ!$j\K!$k?'!$jNj6Q7lQ6!#\1J!$j_D!$j2b!$6E$!$j2'!$iR&S8M!$iWx!$iF,5{!$i?'!#4J$2f6!#4J$6<Q8C!%>0$!{L%6UQ5!&sN%1DQ5=f8O2!$Wi$!#480N!#3xR!$iBH!|`-E!#3;0!&Q$$p!$iO+:!#33E!#3#=!~2:6W!vE$4!&qB%8H!}x0!$T|'@Q4@Q6\Q6eQ!#Je-!$SE06ZQ6[!#Je'[Q!#I4aQ87Q!#G7$b!$Z#+f!#G7~!#G7o1=Q!#F9M9Q8>!#F/,8=f9!#F/%9O2S8O!#F/%!#FM'9!#k2-!#F<I!#E\D!#E/\3!#E/_!$yiP!$ze'4~O2S8P!#88$!#EEf!#zk9=O6S8Q!#E`j8P!#7J2!#Dml!s+$\!s+$]i2^4__x!sX%^!s+$!#DkQ1!$Pc$B!%Mj$N!zL$!#Du&;!#D9+!#Du0=!#Du18O2S8R!sI0?!sI&:!#Du7:O3Q!#D$}^!s+$!#D-6_Q2gQ!#Cw3!&[r+!#D%Ajp!#D%+w!#D%/h!#D%$Jp!#D%+D!#4tE!#D%K!#CH=w!#CH6j!#CH,S!#CH3w!#CH~!s%&!#BI,!#yd%1!%;_0!#5]'7!#5?-O4!#Bu~!#3h52SO2S8T!#3h'!#C3o8T!~g4M!~_i!w;9!#A[1]!#A[37O3Q!#@xT!|p%f0!|9>!#A0;j!#A0,!|B'Pp+01H!#A0,;!|:F!#A0F!{r16Z!#A03w!#A0;]Q6dg0208!#A2+!$l_<!#A9'W!$m6$!sWDO6e!#A`il!$su+^!#A`a2ge!$\5r!#e_lw!~,KLO3S8U!$[OW!s]&!%RE+!$a&Of1!|x+2jO2S8V!$[?22j!$[?:?f0!%Oc-f`!x9H!#8}H!{r&!t%&g021IS8WO2S8X!t[$eQ5@!#>4$!|%$e!#9S:8X!#9'/y!#9'~Q!%A?,!%M9C!#8Q:5t!x]H6!#80K!#a_O!#SIV!t`&!%Ju'!%J=u5y!x:$V!$by%5|Q!%I\1j!%I\&!%IRz!{L,O!#8A,!%IW`!z`+!#8'-y!#8'5>Q4@Q6^Q6!%Wf$?Q20Q1?!$d9%6h!'/z-!%$=6f0O2S8Y!#xY$!s3%ZO7i2_1!&%\$_Q6k!'@E'!#8:&1S8[!t3+!ui$!t5>8YQ8Z!$yd%_p+01SQ20fyO6!se,<!se>2u!$Xk%2!tk$\O7!#Tm+=!s^A8\Q5BfLf0!#x\aJQ4wQ3JO!#x\E!tS'!&w3&!#xf2!+&5&!sH,eS8]!$58+6|p+028!$4t'6}!z3&8!#sO$^!%@nC|Q6!&Sz&6}!$4l$8!sj,!$4l/!+>R$<fKO4S8_Q8^!$4o5=!$4o%8`O1S8a!#6U%1EQ8`!s>%bQ6EQ!%@~/!%@l&!#>%Dv!x-,fZ!#>&a!u7%8aQ!t`K!$s5S!$rx[!$r]C9Q3K!#=sT!#Ig2J!$s<&8c!#>4/S8d!$r]^LQ6s!#>621F!{#'!%MC&!$r[AtQ2u!x[-\!$rUl!xgU!zI/5:Q!%z[YE!$ts+Yf_fkfofsp+02?!%z[&!uQ@!#8G=!#@7&8Q!%yQ:<O2S8e!%yQ+8f!wF&012M!{olQ5ZQ!%l8MD!tj%G!v5,afqfup+02@!%l8B!s+$!#D&K6?!#Cl%6|fK!%Q`-8!#V6/!#8i,!zl+Q2uO2O2S8gQ8e!#<F%f!sP,!#D%,!yl`1!#@63!#D+,!#qN|9!#U6Q!#pO~!#D+$c!#pO:h!#pM|6s!%Z_<!#4d'4!sH$6<O2Q!%ZJoB!~{3!#5N0Np+02!zj$?!%ZDa!#DN%g!#L0'6?!{-1!|,'O@i2`2Zi!s^$`Q8[fyO6Q6^eQ4@Q6_Q6b!#ou-!'NB+!#D\3E!#>Y2;!'>p%1S8iQ1=Q3_Q1=Q70!&bM$22Q!&JC-Q1BO!xI%!#VZ+OQ8]!#Mz1!%Zt$8j!#?N%6AO2S8k!}2&:O!$M@0:!#5T$l!#?UJq!%K0,Z!#q;m8jQ!tr0!t`8!#q;^!$9R;UO2Q5g!#~G3!#qiC8=f:!$8H,!#qi'O!s=/!&Gm?!sW&>f:!#rB%:O2!%[{13!#r~1:Q4p!#d0H!#3},!#q<y6N!#p~j8Q!tAG!$_w%^O2Q!&3$%!#rI|>O6!#rFd!$=`/LO2S8m!#fh2!#g\W!wG%6Q8mO3Q7lQ6N!s}J!#WQO8d!#t<-!#t@n!s+$^i2a5__x1!$SP$!#S0$!#tGU!#tJ&3O2S8n!#tA-1Q1Df7!#t#$o!#tJ7;!#tc2?!s?,!#t@,8!#P+%Q1Df6!&D=$Df;f<O2O3Q8DQ!$9~1!#;e%!$:'8!s+J!#t~Za!s+$!#u+6gQ2o!#ET028Q!+%\'!$}:&!#u4<7\!#8H,8f\f`ftf}p!'\x%!#t~&E!#8_E!#E{H!#8kG5?!slB!$:l0!szI!&4^AQ!$;:+!#vm:!#>@,!#G]+4!yc%!&#>-n!#GZ4!#;ZS!#vbC!s%%!#;B8TO2S8p!$:o,k!$;5<p!$;58!#;nF9!#;n/!s2,2!sO1O!sO0!&\{0!#<$9!sW/!#;~0!sc-!#x{~Q51!%nR&M!&TJ+3X!xC$3S8q!#y$S!%n6,!#8l_6K!#8l$8q!#8l28h!#7vvQ!z<>!#yi08o!%~_+<!#6Y+3!$,6$Df9f:!+x&$AQ5=Q8R!sN%!#KK'5!#6d-!&zU$8o!#YO&Q8of9O2!%#%$!#6evf0!#672E!#fL$r!#i[F!#Iw3E!#Iw+s!#6_,Nf{p+01@p!#j&+>!wc$!#{Ec!#4J78iO!#{K1!#4J/!#{L,6_!#Lc$`Q6ag023k!&rod!uV$<Q4AfK!#M++p+01KQ5@Q!&DB2Q6>!&}LL<O1O8!&&L4g025CS8tQ!'Yl'4:Q1X!sd+O2O4Q4dQ3`!sH+p,1Sg026RO4S8u!sC2!%g\-!s`4!'zc/!sC5!$#t&2`!sC5!'ye-!s`5!#_F&8W!s`6!xT+8iO4Q3?Q3`!%7:&!#cf$vO3S8wO3!$O@/Q8tQ8uQ8w!s<0g027V!%j8/8v!s]1!#x3e!#gPT!&cvJ!$vD%!&cc+!#5NF!td&6nQ1Af1Q6u!#er6!%i%%!#b7/>!$E0~!$E06!#>?:!vo3!%<`E!&U'J!&Tu$R!voP!#9?-!tv06v!#4H%6uf3O2Q5[!$y&<!#7G$!#yFFp+02=O5!wQ_O7O5O5!#3vO;O1O8!%zi9!xHm!#Bx$7h!#WSM4r!#BW/!#Bc0!#WF-!&`yF!#@0h1!#@0'!$$i+!~-O!s['!#@XV!vm08n!#?j+1f4O2Q7pO3Q1Af2Q5z!#?+3!zQ;8r!#>W%8s!#=S%O6!z=_!%tt29!%AK%8eg028dS8xQ18!$#T$yO2Q1LQ8yQ1DQ!#o<$!'z#%O2!'6d/?!'6d9!#;]$!t2,5BQ!s{-!&>s$f3f1f2f1Q!&<u/!#@Y,>!#{,&z!#bB,Q8zO!%0v+!#lh0!&=_&QO2S8{!s[0{!s[%!$25IJ!$25M!%0VW!zp'4yO3S8|!$2@/!saB!%0a,8|Q5r!&:gj!&KQ%q!#[AI!#aE-!%@j9!%2{P6q!u@-!$3Un1!&8$&0!#Zr$}!%35-Q8}!&8$'!&7k$!%3<$3!,Ci$!%=>&Q5{!sK%!#IlR!%3['!$NT+!#9`'!}#%;O2!#wE+:p!#XI+!$3r_!#UX'!&5'&!#H?%G!%lo%!&,=%!'<o%f0!+[,18K!tv,!s>0S!+P]=p!#mn'!+Lr34O!#LM+!sI$S8~!+IT3!s9$!+G#$!#X&$!s$,!u;$Qp+01J!%+v,6ae!#i2$!s$'!'@YYp!&3=E?eQ4Dep+01gQ4E!tF$i2b2M!zW%bi2c3HG!%a%$ci2d3_H!u'%d!%0H$n2!%1$$00012!s/&!sF$Yi2e3_H!%c7$e!sSEf3_!%8:%f!sSEg2_!%6_$g!sR?2!sR$h3A0!uC%hi2i3A2!z>%ii2j3A2!%QX$ji2k3A2!#9}$ki2l3A2!$+c$li2m3A!}W&mi2n3A!zy&ni2o3A1!t%%oi2p3Hlb!s3$pi2q2bs!s2$qi2r4Wl!s4&ri2s3Wh!s3%si2t3Ww!s3%ti2u3HIN!uL$ui2v4HOUT!s4$v!uZ+0!v-;w5Hstr!%eu$w!v]Ex3HPB!s3$x!sSEy3HHD!s3$y!sSEz3HPV!s3$z!sSE{2H!%7s${!sRE|2HS!s2$|!sRE}3Hsp!s3$}!y5E~3Hol!sS$~i303HaopB0130!w;D314Eout!sT$1!sTE23Ein!sS$2!u8D332Lh!sR$3!sRE42L!uc$34!sRE52Lw!sR$5!v7D362HC!sR$6i372HM!s2$7!u_E82Z!va%8!sRC!s+$`!sxE92Zs!sx$9!sRE:2C!vX%:!v+E;2C!vX%;!sRE<2C!vX%<!vXE=3HS3!sS$=i3>2HR!s2$>!u3E?2H!}M$3?!sR'10!t3;@3Hw'!sS$@i3A3Hl!tm%Ai3B2Hf!s2$Bi3C3Ho!z4%Ci3D4Hof!sA%Di3E3HDI!s3$Ei3F2!ss&F!tZ$!x[$2_i3G1!sV%Gi3H3!sc'Hi3I1X!s1$!sg$2Ri3J2m1!s8$Jo").
Qed.

Lemma AF_win : forall m1 m X (off : Z) bs,
  DI m1 m X -> AF m -> 0 <= off -> off + Z.of_nat (length bs) <= 2 * ws -> AF (wbytes m (zw (W + off)) bs).
Proof.
  intros m1 m X off bs HDI HAF Hoff Hon.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA [(W + off, Z.of_nat (length bs))] (ds_strm X) m); [exact HAF | | | lia].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. unfold DeflKit6a.GDo. cbn [in_franges]. right; right; left. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* matches (S + 5928) and high_water (S + 5952)                        *)
(* ------------------------------------------------------------------ *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6a.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (DeflKit6a.HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6a : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof. scalar_head6 (dsl_upd_matches s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_high_water6a : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6a.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matches : forall m1 m X v a, DI m1 m X -> a = S + 5928 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof. di_scalar6 BR_st_matches6a. Qed.
Lemma DI_st_high_water : forall m1 m X v a, DI m1 m X -> a = S + 5952 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6a. Qed.

(* ------------------------------------------------------------------ *)
(* __asan_memcpy into the window, in the footprint form                 *)
(* ------------------------------------------------------------------ *)

Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.

(* the slide: memcpy(window, window + w_size, strstart) *)
Lemma call_amcww6aF : forall regs m1 m X (off a : Z) (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= off -> off + Z.of_nat n <= 2 * ws -> 0 <= a -> a + Z.of_nat n <= 2 * ws ->
  (off + Z.of_nat n <= a \/ a + Z.of_nat n <= off) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (W + off) -> getr regs 11 = zw (W + a) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)] (wbytes m (zw (W + off)) (fbytes (arr_get (ds_window X)) a n)) m'
    /\ getr R 10 = zw (W + off) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X off a n ra' spc HDI HAF Hret Hoff0 Hoff1 Ha0 Ha1 Hdj Hspc P1 P2 P10 P11 P12.
  set (bs := fbytes (arr_get (ds_window X)) a n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  rewrite Lw in Cw.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  mappedF 2%nat M2.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & FW & _ & _ & _ & _ & _ & _ & FWw & _).
  apartF 0%nat 2%nat Ap02.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A2. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (W + off) (W + a) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m W (2 * ws)); [exact Cw | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]|]; split;
                        [ apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FWw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FWw | lia | lia | lia]]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memcpy) with ((waddr! AddrA.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (W + off)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(W + off, Z.of_nat (length bs))] m (wbytes m (zw (W + off)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

(* the used copies: memcpy(window + off, next_in - k, k) *)
Lemma call_amciw6aF : forall regs m1 m X (off a : Z) (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= off -> off + Z.of_nat n <= 2 * ws -> 0 <= a -> a + Z.of_nat n <= ILEN ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (W + off) -> getr regs 11 = zw (INP + a) -> getr regs 12 = zw (Z.of_nat n) ->
  (* (B): the copy is never empty (read_buf returns before it at len = 0) *)
  0 < Z.of_nat n ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)] (wbytes m (zw (W + off)) (fbytes (arr_get (cs_input (ds_strm ds))) a n)) m'
    /\ getr R 10 = zw (W + off) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X off a n ra' spc HDI HAF Hret Hoff0 Hoff1 Ha0 Ha1 Hspc P1 P2 P10 P11 P12 Hn0.
  set (bs := fbytes (arr_get (cs_input (ds_strm ds))) a n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & Zi & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  unfold zsl_input in Zi. rewrite Ein in Zi.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  assert (IL0 : 0 < ILEN) by (clear - Ha0 Ha1 Hn0; lia). specialize (WIN IL0).
  pose proof WIN as (AIN & _).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  mappedF 2%nat M2.
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & _ & FW & _ & _ & _ & _ & _ & _ & FWw & _ & _ & _ & _ & _ & FIN & FINw).
  specialize (FIN IL0). specialize (FINw IL0).
  apartF 2%nat 8%nat Ap28. apartF 0%nat 2%nat Ap02. apartF 0%nat 8%nat Ap08.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A2, AIN. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (W + off) (INP + a) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m INP ILEN); [exact Zi | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia)
              ltac:(intros Hn; split;
                      [ apply HI; lia
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]|]; split;
                        [ apply (asan_win_rwin m INP ILEN); [exact WIN | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FIN | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FINw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FWw | lia | lia | lia]]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memcpy) with ((waddr! AddrA.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (W + off)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(W + off, Z.of_nat (length bs))] m (wbytes m (zw (W + off)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

End KitWin.
End FXG.
