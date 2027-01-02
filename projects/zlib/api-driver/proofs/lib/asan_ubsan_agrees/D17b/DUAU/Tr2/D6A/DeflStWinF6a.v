(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStWinF6a () := KReplay.lz_vm "#$7ZI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt23nat00C!tqk6ZIface3arrC<!szZ4D17b4DUAU3Tr23D6A9DeflKit6a2DIC56Stdlib6ZArith6BinInt1Z2le!xc>Z01!s`<3add!sC<6of_nat!sc=mul!tF@2C!xox9ds_w_size!xK25Logic3and00!vK>t!s]82eq!x}u7arr_len!v#~indow!u-xget!|L<4bool00C!sF<andb!yP=le!sC?t!sC>subC9!ucZ2E17BitsLib2BR!}]n6Segs6a8s6a_segs!#6>F1!#3,xFd!z&y>ds_lit_bufsize!u3yRZ!u3y7ds_prev!t+}head!t+}strm!t+y<ds_hash_!xC$8!t1Z7CatExec6wbytes!}W_:SymEx2Expr2zw!sp_8DSLayout8p!#5|&!tf_FillWinMem6f!u\%!wWx:set!t}f6MemRel5cell!#4=,!#A:62!sEA1!wJh6p!}7%!srj!|}$!sr_Z!sr&;zsl_scalars!tkk!}d$!tkg9zsl_input!#6mm!z+$BlkApi6a:zsl_outA6a!#7xw6RZmisc!t&x3CST!}:y8cs!w=&!#LQ;length!~azcs_out_!#:O{<cs_avai!xi$!wbx<region_facts!#CS<po!#80h=p_pending_buf!}2h6zp!v<$!srg5zp_in!sq\3D6S@DeflSlow6_1_free6wf_wsz!s{uh!s{wlbs!#Ji<list00!#=3i=!#=3$_!}W&!{Cw8apart_ijC4!{?&9micromega;ZifyClasses;rew_iff!~#$!#Q%1Peano2lt!siB5mkrel!|O34Znat5Nat2Z6inj_ltK!#R0:1K!w=A1I!tO5:ZM!tZ,!t?$!vX$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!z'=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#U7@1!sxA=!sx0C!xo<4find!~?j5!}4$!|^,5Lists7ListDef3nth!xk=prod!#3p]!#55'!#Au%_free:zr_!#;4$!#H6<!tG%1!#CLz5rod6a!#JMe9!s7$!#>T{3GDo!ttf6mappedC!#5J63not!wM<!#hg&2!#8ex!te%_i!#Dd;3fst!z;q3ZRF!t==s!~>4!#dP,!#\nx9BR_st_far!#:xA7!#;c%!x487iff_sym!#;?=7inj!sf$!sI=9is_nonneg!#EX;>pow_po!sN'!#g?74True!#gw=:pow!sf&!#<[A2K!#<[L2!#9'C5Psatz06!sOK!tLO1!#>%?3!sD@2!#>%E8!sJF5!#<HD!t9G3!#<lH3!t<E3!zj88eq_ind_r!sgE!uHF7!#nZ8or!#AxG6!#6\e;sub_franges!#3%w5in_F!#>LjBcells_!#bV$_!#_~$!v`76!wl%!#SVk7ZChkAdl4bnth!#v@<to_nat!ubj9!ub%ex!#w9<8leb_spec!#A:;8BoolSpec!#5$=8lt!sl%C3!$#T$7tactics<f_equal_help!#xf=ax!|99!#L{$fl!#8jA6mkapp2!sLB3in!#N@68ZifyInst7Inj_Z_Z!#MyDapp!so?@!#{N$_!x;%_eq!vW=max!vW$!#7:J4!~p>3Pol!#N~-!#|O5!#52I!#KjE4!zbj:!#T,%nth!#JyA2!#4ZeA!~\&rite_other!w?K5!sOK7!#[HgA!#h5,_frame!s}h8zsl_SIZE!$#Fy!#bg$p!#J,y9!#gC$_st!xyg!#:U,_later!#H8_3DS68ds6!v|%!tme@!tm/hereC!$7/?;bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation BRm := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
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
  ltac2:(KReplay.run1z (kr_t_DeflStWinF6a ()) [] "#,j|p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=Q!s%$!sE%Q1=g004aS1>g005@S1?g006TS1@p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spp,1Kp,2FRf7f6f5O<g007lS1Ag008HS1Bf5O2S1CQ!s8%fS1Df6g009CS1Ef3O1O2g009cS1Fg00:@S1G!uv$!un&Hg00:^S1I!t@$O1O2S1JO2!u&%<>S1KQ1Af6f0!sm$<YS1Lf0Q1Df6Q1Ef5O1O2O2O2Q!sN$Q1Bf8f1O1O2Q1L!s1%Q!t>&2Q17!tA%M!s[%!v;%i201jpB1120g00=5S1N!tJ%=OS1OQ1=f4O2Q!s0$g00>gS1Pf9!sg$3!w&$!tE'0O2S1QQ!tl%JO2O2S1RQ!ss'@GS1SQ1=f7f1O3g00A_S1T!sB%B?S1Ug00B]S1Vf;f!vO%C:S1Wf1Q1Df;Q1Ef8!u`'f:Q1Df9g00CWS1Xf1f;!s?$1Q!t0$Q1Pf<O1f1O3n010!s#$20000O3!ug'11i!ug$1f5Q!xqR=f<f;O<Q1Kg00D4S1Yg00E;S1Z!w,-!{I0FVS1[!s7'[!s%7!sA+!y$&\O1S1]O1S1^O1!s$/S1_!s71!s;%`!tI8!s{'_O1S1a!s\5b!s\:[Q!sT7cg00G;!v=>O6S1d!vc1Q!{W$HSS1e!{B&!tA$!~G$fO2S1gf=f<O;!vk%J8S1h!wRP>f!x['g00KPS1i!s2&LnS1j!s2&NLS1kf<O1O?!zj$N!y9$If<O1Q!}&,3!sB+g00OjS1l!sG%l!sG-!s`%e!s?%!uH'O3!}5'!y^Q?g00QMS1mf>g00RUS1nQ1Dg00S_S1op,1pO1f<O2!u:$TmS1pf;f:f9O3!|L$V;S1qf=f8O2O<f0Q1YQ1ZQ1`Q1bQ1cQ!wP5gf?f>!w1$Q!w+RAf@Q1Pf?O1Q1i!s,%j!s,%kf?!vu4?!vu:Q1l!sB%!vp7?!vp9!tyTBfAQ1Pf@!ty%!s,$j!s,%kf@!ty4@!ty>@!ty;@!ty5!xiSCQ1mfBQ!x_$Q!xZ+@!#4p$pf?f>f=O3O3Q1qfA!xr$!xP$!v%QDfCQ1PfB!v%%!s,$j!s,%kfB!v%4C!v%>C!v%;C!v%5f1!tvSFfEQ1PfD!tv%!s,$j!s,%kfD!tv&g00W\S1rQ1ZfF!vP+Q1GQ13!|-$XeS1sg00YDS1tO1!#:K$Q1PfE!#;O$S!s5/O7!uU$!st%g00YcS1u!sy'HQ1s!s%$t!#5M$v!sr'i!sr1i!sr9ZoS1w!sr-!se+j!se1j!se-g00\;S1x!sj']LS1y!sj%!vT&1SQ1k!sX$6!sV%^XS1z!sV$!sH$!sD'4!sD%_gS1{!sA23!sA%aJS1|!wfPGfF!sj'<g00bfS1}!sN$!vn&!v%&!uI&!sQ'5!}y%!#5qXHQ1mfG!|-3E!|-'DfCfB!|-'FfA!|-'!wK$H!y54!x<'!y',G!y'1G!x73IQ!x~0!xq-H!xq1H!s`6!xl:!s`0j!s`0x!s`&!xb7H!xb&Q!x]%I!xB+H!x]&Q1{!s<2!}s%!xSQJfI!se'<Q!xN-H!xN%!s,$!u'$!sL'!xN2!uv'J!vX<I!vX1I!vX3J!vX<!s`0j!s`0x!s`&!vX7I!vX1J!vB+I!vX-!s<1!vXWKfJ!se'!vX0I!vX%!s,$!u'$!sL'5!{~]LQ1mfK!{~3I!{~'HfGfF!{~'J!|>$!{~,L!w`<K!w`1K!w`3M!w`<L!w`1L!w`3M!w`9L!w`1M!wJ+L!w`-!s<1!w`WNfM!se'!w`0L!w`%!s,$!u'$!sL'5!{87N!ut<M!ut1M!ut3N!ut9M!ut1N!u^+M!ut-!s<1!utWOfN!se'!ut0M!ut%!s,$!u'$!sL'5!zT[PQ1mfO!zT3M!zT'LfKfJ!zT'N!zl$!zT,P!v|<O!v|1O!v|3Q!v|9P!v|1Q!vf+P!v|-!s<1!v|WRfQ!se'!v|0P!v|%!s,$j!s,%!sL%5!yp0!u8$R!u89Q!u81R!tz+Q!u8-!s<1!u8WSfR!se'!u80Q!u8%!s,$j!s,%!sL%5!y4YTQ1mfS!y43Q!y4'PfOfN!y4'R!yL$!y4$!v@$T!v@9S!v@1U!v&+T!v@-!s<1!v@WVfU!se'!v@0T!v@%!s,$j!s,%!sL%5!xP-!th$V!tR+U!th-!s<1!thWWfV!se'!th0U!th%!s,$j!s,%!sL%5!x$WXQ1mfW!x$3U!x$'TfSfR!x$'V!x@$!x$$!up$X!uZ+W!up-Y!s<+X!upZZfY!se'!up0X!up%!s,$j!s,%!sL%5!wX+{fZ!tM+Y!tMZ[fZ!se'!tM0Y!tM%!s,$j!s,%!sL%5!w=U\Q1mf[!w=3Y!w='XfWfV!w='Z!wU$!w=${f\!uU+[!uUZ^f]Q1kf\!uU3\!uU%!s,$j!s,%!sL%5!vz&!t5Q_f^Q1kf]!t53]!t5%!s,$j!s,%!sL%!#`2S`Q1mf_!vb3]!vb'\f[fZ!vb'^!vz$!vb$!u=Qaf`Q1kf_!u=3`!u=%!s,$j!s,%kf`O1O5f0!sN/a!sN%!s,$j!s,%kfa!ue%!#T+'!#Ky&b!#;U$JO3!sC4i!sC'!#Tm7!#<>&!sJ&l!sJ4?g00d?S1~Q1k!sL$1Q!s2$!sO'1S20!sx0DQ1Eg00e^S21!#^m$f>S22!se+O2O1S23g00g_S24!s>+S2!yE$DQ1EQ!s`$Q!s[$!t6+O2S26O1S27Q!s\$!tO-8O2S29!tT&AQ1BQ!sr%AQ27Q23O!#KR/!yAQeQ1mfd!yA3b!yA'af`f_!yA'cf^!yA'!wd1d!wd?e!wdFe!wd<!wS%!sG$1Q!wP6!vi/!sL%!wF%:!vc%!s9%S2;O2Q!v`2;!v`,:!v`1!u94f!u9Ff!u9Cf!u9Hf!u9,<!u9&!s9$S2=!u95=!u9,<!xq]iQ1mfh!xq3f!xq'efdfc!xq'g!y1$!xq4ifh!vAFi!vACi!vAHi!vA,>!vA&!s9$S2?!vA5?!vA,>!xR>jfj!tkCj!tkHj!tk,@!tk&!s9$S2A!tk5A!tk,@!x+[mQ1mfl!x+3j!x+'ifhfg!x+'k!xD$!x+4jfl!usCm!usHm!us,B!us&!s9$S2C!us5C!us,B!w^3!tE'n!tEHn!tE,D!tE&!s9$S2E!tE5E!tE,D!w8YqQ1mfp!w83n!w8'mflfk!w8'o!wP$!w8'!uM'p!uMHq!uM,F!uM&!s9$S2G!uM5G!uM,F!{J4!t%4r!t%,H!t%&!s9$S2I!t%5I!t%,H!vNWuQ1mft!vN3r!vN'qfpfo!vN's!vf$!z`-!u14t!u1'!u-&!s6&!u'3!sB$u!sB&!u4%!so2!sC&!s&$2!s`3v!s`?v!s`,!v&SyQ1mfx!v&3v!v&'uftfs!v&'w!vB$!v&$!th-x!th?y!th,g00iB!tjC5flushp,2ra!tw1p,2HHO<!v5$KQ1A!s?&sp!tH$!s0$g00jdS2JQ1HQ1G!#}j3!#}a$2KO1S2L!s2%MO1S2NO2S2OO2O2S2P!t-+Q1Bp,1SO2S2Q!s5$Dp,1S!#}73[!s+1!#~|'!t;&RO1S2S!uz$!s$2S2TO2S2UQ2OO2S2VO2S2W!tL'LQ1B!wS+O2S2X!tQ%!#ji,JO2!sa&YO2S2Z!u//!#b8'O2S2[!sa'u!sa-S2\!sd&]O2S2^!sd1w!sd,_!sd'!#[\'F!v}$!#7?'2S2`O2S2a!sv&bO2S2c!sv/g00kAS2d!s{'!sx&!s7'Q1gO2S2eQ!wJ'f!t[1y!t[,g!t['!s:&!wT3!xJ%hO1S2i!w+'jO2S2k!tk&lO2S2m!tk2lTS2n!zB$!t4%o!to'!s;'Q29O2S2p!sk&qO2S2r!sh/m`S2s!sh-t!x0$DQ!s;+!#:v%20O2S2u!x$+vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!~m%2PQ2~!~>S~Q1mf}!~>3{!~>'zfyfx!~>'|fw!~>&!t9&KQ2WQ2}!tBRp+01CQ1mp+01!#|C2p+01!#|F'~f}f|!tK&p+01A!tf$!tN$!tE%KQ2ZQ2|!tNVG!tN&F!tN6D!tN&!tv$!ts$!tK$!tW-E!tu'!tZ$!tQ%KQ2^Q2{!tZVK!tZ&J!tZ6H!tZ-G!u#$!tN$!tZ-I!u%'!tZ$!tQ%KQ2cQ2z!tZVO!tZ&N!tZ6L!tZ-K!u#$!tN$!tZ-M!u%'!tZ$!tQ%KQ2fQ2y!tZVS!tZ&R!tZ6P!tZ-O!u#$!tN$!tZ-Q!u%'!tZ$!tQ%KQ2mQ2x!tZVW!tZ&V!tZ6T!tZ-S!u#$!tN$!tZ-U!u%'!tZ$!tQ%KQ2rQ2w!tZV[!tZ&Z!tZ6X!tZ-W!u#$!tN$!tZ-Y!u%'!tZ$rQ2wg00n!#Tk$p,3HWF!#?C+!#6=$MO1S30O1S3!$,I-!#7N$!s5'!$9P830!#:q/32O1O2S33O2g010@!tB;3O!$->-!t7%l!t71!sq$1O2!sp$1U!sp@e!sp-L!s5,Q!#>H+6O1S34O2S3!#b]%!v^$]p+01\!w8$O3g012jS36Q1:O1g013!{c$^!sI+]O!$06$>Q21Q1:f0O2!sB$!s`$4_S37!#@i`!$%K+vg016=S38g016hS39!sA-!uY&!up'HO2S3:g017@S3;Q1>Q1=Q39Q1EQ1Lg017eS3<!se,!$0l&18GS3!$Gu$!s9%O2Q1vQ1HQ!s<&!s~$>O<g018aS3?g019AS3@O1Q36Q3@!sk$9mS3AQ1=!s3$:KS3B!s3+iS3Cg01;MS3D!s;'<8S3Eg01<WS3FQ3Fg01=7S3Gg01=WS3HQ1=g01>BS3I!th0S3Jg01>eS3KQ!sA&!tm$LO4g01?LS3MO7g01?lQ!t;&Q3GO2S3Ng01@Nf0f2!uM$Tg01A@S3OO2!x7$!s6$`f0f2O2Q3OO3dg01BL!t/$Bf1O3O4S3Pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q3:f0i257__arith!s<$5O4Q38!w^$v!$4;&!s%2vO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3W!xj&!#FZ'4O1S3XO1S3YO2S3ZQ!xp4Q3<!xF'>Q3WQ3Y!xO&!sX%[O<Q3?Q!xE/Q!x@&Q!x;&Q3C!vt,EQ!x#$Q3GQ!wu$Q3LQ!w[+!sy%\O4Q3MO7Q3NQ3P!vS%!vG%!v>'Zf0!v3'S3]O@g01BkS3^g01D8S3_g01DT!wK$=O2S3`!z|'g01E4!|A%1S!|N'!|n-O6S3ag01FMS3b!sf%Q1BQ1BO4S3cO4Q3_Q3`Q1vQ3aQ3cO4S3dO2Q!}mevQ3S!xM,3S!wm/2!x<$eO2S3f!weCSQ3e!we'!sX$g!wep!sy$h!weDf!we,!uK&3SQ!z:'3e!xU&i!uC9!u:&g!z&'!yweh!u8$!ylEi!u,,O@Q3^Q3d!x_&3S!x_'!x\kQ!x\-Q!}K3!#O^$3jO2S3k!xaCQQ3j!xa'!sX$l!xap!sy$m!vZDk!xa5Q!xa,j!xa&n!xa:!u:%l!xamm!xaJn!xa=Q!xasR!xa-R!xa,fO2S3o!xTCRQ1f!#<G&!sX$p!xTo!sy%q!vMDo!xT5R!xT+1f!xT&r!xT:!u:%p!xTmq!xTJr!xT=R!xTsT!xT-T!~70\O1S3sO2S3t!x\CTQ3s!~2'!sX$u!~2p!sy$v!vUDt!x\5T!~2,s!x\&w!x\:!u:%u!x\mv!x\Jw!x\=T!x\sU!x\-U!#=K/KO1S3xO2S3y!x\CUQ3x!x\'!sX$z!x\p!sy${!vUDy!x\5U!x\,x!x\&|!x\:!u:%z!x\m{!x\J|!x\=U!x\sV!x\-V!~:05O1S3}O2S3~!x\CVQ3}!x\'}O2S40!x\p!sy$1!vUD~!#Gh,42!x_'V!x_,}!x_%43!x_:!u=$40!x_l41!x_I43!x_=V!x_pt!xV$!x_%t!#S=+B!#PI$44!xW:tQ1B!#=@&B!#Rr+>!xTdI!sy'S45!vJ$L!vJD4!~2/]!vM&!#L1$t!vJ'Q3dO2fx!$5>Qp+01kp+01jQ!s-%i!$5G$Kg01FmS46!sG$O1Q1K!s}&!s6+g01HKS47g01IXS48!t9C!t/&jO1O8p+01l!sq%3!sq%K1S49!s8$Q1X!s_+O2S4:!s/$3Q19g01L;S4;Q1NQ1;!uW%f0O1g01LTS4<Q1:O1S4=O3O1S4>Q!sP++01mf1O1Q!sB%!$s-&61xpB1126!#|XW!s|$!#`+%l!#`+5jO2O1f;!#_r'!ut$!$$p&!vw%m!vw2n!s6$Q47Q!vmLm!vm'o!sg%3!sg$!vh$nQ!vZ-Q!v-120!v-4!v%1!td-o!tdUn!td&20!sg%!td-o!td?1!td>!weU21!we%20!we6n!we$?!we+o!wz'<f0!ur+21!urT21!ur'3p+022!ur-22!ur?4!ur@!tRQ2!tR'4!tW$!tR/3!tR?5!tR<!wDV5!wD&4!wD522!wD$C!wD'!vJ$1!$&;&!u`O4!u`'6!tA$!u`/6!u`?8!u`>!sg'7!sg?9!sg:!vGV9!vG&8!vG66!vG$G!vG+7!v\'!vG$!tu$9!tu?<!tu:g01M6!#B&d42O>Q49!si%g01N!#`=%!#_H'g01O1!s^%1!#`98!#_g$4?O3g01PC!sf&4?O3!s8%`S4@!${GE!vb&<!vb6:O2S4AO1fKO3S4B!vh&;!v}&S4C!$|#Vp+02=Q4BQ1PQ4CO1Q1i!s-&j!s-&k!s-$O?S4D!t,$!$2Q$I!sD&!$w58!sC&!$w65!s@&!$w70S4EO2g01Q;!x9a!vX%4CQ4AfKp+01lg01RZS4F!#oN/KO2S4G!zE$!th,EQ4GO1S4HQ1E!sA%1O3S4I!#B6+!si$O1Q1E!sZ%O1!s?$>g01SA!sm+!%4:$Ef0!um+>f1f0!xs$S^!s1$2O3i271ypB0127!s+$6S4JQ4GQ4!#nn&4HO2!tU$!t],!#CM&!tm+2O<fJO4S4KQ4Ig01TAS4L!uZ&LO2S4MO1S4N!$,L&EQ!s7%OO2S4PQ4L!}+$O1!sF+!s6&O2S4Qg01TfS4RQ1HQ2NO2S4SQ44!sQ&2N!#ET'2O!%6`&!%:B%4T!sv'HO2S4Ug01UNS4Vg01UjS4W!sw%f1O3pB0000i282Ha!u{$8S4XQ4UQ4V!t6'!t'/!sF$Yp-0!|i%g01VNS4ZQ3@g01VnS4[g01WZS4\!sD%XCS4]!sR$vO2S4^Q!s?$Q!s:&!$|'%2S4_!s9'tO2S4`O3S4aO3S4bg01XlS4cO2S4d!#GT&O3S4e!#s8,YXS4f!t?%Z6S4gQ1=f!{8$hf!#Gx'O4S4iQ!#sR+ZTS4j!#H&6g01[8S4k!#HF8!#Kv?5Q3Kg01[\S4l!uD$3O2S4!#dX&S4ng01\?S4o!sk7f4O6S4pO7Q4<Q3FO1Q!tn9!tRCg01\cS4qQ!tR&!$8C%2S4r!tW+s!t2+!uGC4qg01]JS4t!s7$mQ4rO3S4u!sq&O8S4vO8!#K5:i294__x1!yp$9i2:4__x2!s4$:i2;4__p!sB%;!yi+Q1!$9^%f0O2S4wf2O!#}_$B!s0,Q1Df2f!v{$x!{`1!za$9!s+$:!s+$;f0Q2Yp+02@!$3l+j!#7p$5!#Lw$i2<6__sat1!s6$<i2=!s6%!uA%=i2>5cstr!#MN$>i2?4cstr!s4$?i2@4Hlb!sB%@g01]mS4yQ1>!#3>%>!$8i&!#9=0;O2S4z!#4Q&2S4{!$#<,7O1S4|O2S4}O2i2A1n!vB$AS4~Q4KQ4IQ4NQ!#3C/4QQ4SQ4TQ4XQ4YQ!#38$!si$50!#38+4|!#38'4}!#38151!~S&!~{%4|!~{,!~u&52!~u0!sh0!sF$3!x2-!#6=$!}Z+Q!}U$!s+'g!%Cp%S54f2!}V-55f1!sD&3O2S56O4S57!#Ri'!{u:!}`:!|s:6O6S58!{]B!{R&g01^KS59Q!#YG$!|^&!u/$:O3S5;O3S5<!|1%^nS5!#@;$LQ11Q2MO1O3S5>!}%'5?!~7c!tc%r!tU'!#rr%2S5@O3S5AQ4qQ5;!t=+B!~@J!s|%uQ!sl%C!sl$!u>+8O3S5D!~I,5E!~I=!~A%!~9'B4__x3!s4$Bi2C4__x!sH%C!~M4!~S&f!zd%Df0!$CQ$!xq%F!$?z%!~X%4x!sB&!wJ$!$O/%1DQ4xf4O2!{;4!~k4B!s+$C!~w,X!$3O-Ep+02?!}V%!$Fd+fl!}f%7!#33$!#3%$!~w'D!#3/$!uy%Di2E!s6%4!s6$E!#36$!#3-$!~~%Q4GfJO6Q!#3$/g01_QS5HQ1AQ2UQ4z!uc&{p,1SO2O!#6-$A!~Y'L!$dB/+02<!$4@$S5IO1S5J!#?P+!s7%KO2S5L!#331LQ26O1S5M!#={&7O2S5N!t+':fOO2S5OO1S5P!sw-!s7$QO2S5R!#3w53!w]$!#@1,34!#3w'35!#3w2T!#3w/34!#3w4U!#3w/!sh0!sF$V!yY1=Q4ZQ3@Q4[!#?L/3RO2S5W!s:1!u:$XQ4`O3S5YO3S5ZQ4cO2S5[!sl3!sa,^Q4_O3S5\O3S5]!sV&^!#?{+O3!#5F1!#5#$!#5K,5O2S5_f3!#5K-`O4S5a!#5<Ag01_kS5b!#3>[m!#ac%2TO2S5cO3S5dQ4qQ!#>S'!#4+I!#5d12!v{$eO3S5fO3!sw$!#@}'5g!#5Ig5@Q!#6m$hQ4qQ5f!t,+i!#A_a!su$@!su+j!su+!w,W!vl%5A!vlN5A!uO$!vS2kO7O8O8!#6gH!#6_$!#6W$i2F4__x5!s4$FQ!|%2!#3e$1Df0!xq$f!$RN'f1Q5GO2S5lf0O2S5m!s?+3!#6e$n!#6r%!zz$oO2S5p!}H%!sE%q!t%,3!t%$Q1Df4!sT%r!#7H'5rf6O2S5s!#7}$t!#7O3!#7UBFf0!#7R3A!#7R$!#B8,,1SfSp+02=p+02>O8!#7[$i2G7!#CX$9!s7$Gi2H!s7%3!#C?$Hi2I!s7&!#D3$Ii2J!s7&!wC%Ji2K5cstr!s5%Ki2L!s5$!sU%L!#89I!vJ&2e!#84,!$Vo'!#8935JQ!#7_25MQ5NQ5PQ!#7#15SQ5TQ5UQ!#5k4!#5n'5^!s/'[!#4b-S5u!#C,754f2!#4e%!x%$vO4S5wf1Q!#4`$x!#BvB!#4[\5@!#3m21\O2S5yO3S5z!|@4{!#5WI!sz%4rQ3q!un%|!~`0!#4[h:Q!#5d$}!t&$z!ts+~!#4[f:!su'60!#4[`!up%h!#4[Nh!uO$!wA161!#4[Z!#4S$i2M4__x6!s4$MQ!zw5!#3a'2Q5oO2f0O2S6!#4N&0Q1Ff1Q1fO2O2f!#n&%AQ5r!#4_%6O2S63O2S64Q1C!#4U-1Ff4!s^&Q1Df5!sQ%5!#4\'65f7O!#Po$66!#4YT!s+$M!#4_F!$O{-!~d&fR!#4n,!#4]$!#EK$G!#4X$!#4M$!#4B$!#49$!#40Og01`OS67Q1dQ!#Q7+!#Hx$A!w<$KQ1AQ4zf0O2!%k$%D!sP%p+028O1O2S68!$R_%a^!#ca=f1Q!#a&1MO2S6!#h6$!#a&-69O1S6:!#^;,3S6;!#a&?4JQ69Q6:!#_u%6:!#`7$9!sj,!#`7/!%m[$<fLO4S6<Q6;!#Fg+NO2S6=O1S6!#TY$B!t`$!s7$?O2S6@!#7#%;!#`21;!v$%A!#79$p-0!s%%Q!#6y7!#D{+X!#D{,`O3O3!#Du$6B!#EM6a!sE&!#7U/6C!#S\8!#7a05!#E9+!s2256!s,$!s\6_!sP0!#TH,!#_+-O4!#T?Y!#3kFe!#8>&!}G$DO3S6E!#7K/!#5-A@Q3K!sr&6E!#S0,5!ws%FO3!#8;n6DQ6FO3S6G!#8;/!#88e6!#S{&S6H!#88B!#X797O6S6I!s[R8O6S6J!s[<!xGV5e!x-Z5eQ5z!wv0!u%99O6S6KO7!s$$!#:&]!s+$;i2N4__p!#Bf$Ni2O4__p!#5t$O!~B<!$a,%Df1!#9%$L!#6:/6Lf4O!#:<-5FO2S6M!#:2$f8Q5Hf9Q5H!sm%f4!sj%NQ1Lf3Q1Df4Q5oO2S6OO2O2f!%6?%!#:1W;!s+$N!s+$Of0!tB+!$w%'f6!u-%6Q2\!u#$!sH,w!sH4a!sH1!#:^'!sH,e!sj2y!sH4kO!%#8+!$u,'!sF-pO!%3O'!sN'p,1S!sH-U!sh-4:!s?+p,2s!sc$!#7T%>!#<h$!$g_/!#[#&6f5p+02:!#7|$;!#<a,!#<C5O8i2P2Hx!y%$P!s+$6Q!#<=%A!#td-e!#<m%OFQ4@Q4DQ4EQ4@!%W4$Q4!#\N+!$dc+!%gc-p!#yF%6P!%W@$!s6&!%^l,!sj$!%_O8!#:=,Q!%_U'!s;-RO7S6S!sp1!%Xk8!s[-T!%Xq'!s;-UO7S6V!sp$x!sp'!%SO5!sX'6S6!%#1$z!sS%!sJ$!sF-4S6X!sF${!sC63S6Y!sC$|!#|IX!so+<S6Z!%GE&!vv$!v<,!uT,!sV-5S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2Q4y!v6$!%C%%!v<-a!s8$!w%$!$#7$=Q1nQ4zO1fLO3S6b!xs<f0!xe,7O2S6cO7i2Q1z!z/$QS6d!tD'JQ6dg01c9Q1Zp!$$B$!sz+J!%n8'!tc+p+02:fKg01dSS6eQ1=Q!tu-!tr&!tcB!sv&<O1O2O!#|$$Qp+01cQ!$w?$FO6!#Qwc!$@e2!#Q>$!vt$f!#?fB!#<NE!#L1,g!#<N'6g!#92B!us$!%0D$B!t[%h!#6{-f0p+02Dp+02>O2!#3N,!#I1U!#sI4!x2$!#s8'Q1J!#V+q!w94!#DI$hf1Q56O4S6i!w?auQ4q!#U-+5@O3S6j!wM+k!wM,k!#=YN!u6,!#O{%!w^%l!#Oj%2O2S6!#]i+1!s7%n!#<r%o!#<%:!#Nz=!|2$O4!xLa!#NW%!w~^!#?m%!w{3!|+E!#v,:n!#B?:3O6S6!$#}-!|6E!#B&$!#A`&KQ4wf1O2Q!|<1!#?y$f0Q2Y!#<z+nO3!vxa!vqT0Q51Q52Q53!v}6!{}7i!w$[p!#]>O3LQ4r!#OW$q!|H$>!#L%4!sv@!s]&!#Jh+r!|fN!$&n/f!#Yh-Q1Hf!%CO$!#w>+1Df1Q!|u$!#~T1!$&h3X!#B_6p!|]Ci2R!#ec%!t~%Ri2S!s7&!s`%S!y,AO<!#BVFJ!ud$!$>s$UQ1Vp+02;!#IA$Wf0!#7$'4!um$O2g01doS6sfLg01fES6tQ1X!#8Q$;!%F1&!#;u0f0!&Cn2!w2$1O7g01feQ1ZQ!#>R=!to9<!to3<Q6!#JB%Q6sfMQ!te-<!te6=!te=Q6c!sN$R!#?R&!tH1!#<}%uQ!&Fy%!s:$!#6'%:!#iD$!#?V$<!#:[+Xf1!tC%2S6!%HY%!tZ->!&G1$S6w!t]1!sH$N!tQ6>!#7u$xQ1Wf2!t4&>Q5Q!uv,O!uv&!tW$>O2S6y!#Bz$z!tH0?O1f2O3S6{!tH1f0!#^Y%Q!#=$+:Q1>!t]3!tQ3!#=<&!tU%zQ!s~3!s`?p!#C2&!v^'=!xH,y!vR$!st3!#`M&g01h6p!wa'g01hXS6|Q1A!s:+Q1L!wH+Q6uO3!tN$TQ!sL+?f3!sL%3!v5%2!u`2f1Q1Wf5!t`&A!#Mt+O2S6}O2S6~O2S70Q6sfR!wB&5!sQ$O2S71!z=4BO1f5O3S72!v?87!zv$@!t=&?Q7!%QF$!sT3O3f1!u7&@f4!uq$i<f5Q!t`$73!uU$L!s6&Q1AQ6}f5O2Q6~O3S74Q1Wf6!t1&B!$+5+O2O2S75!v='Lf7!sJ&C!sJ&@!ul$76O2S77Q1AQ76f7O2S78!y533O!|:$79Q6sfV!v5&9p+02EO2S7:O1S7;O2S7<!v;0FO1f9O3S7=!v;9!sh$D!td+7:O2S7>O1S7?Q!sZ3!vA%Lf8!sU&D!#@e+O2S7@O2S7A!~G%!s|11EQ7;O1S7BO2S7CO1!}D+!#3[$E!sw,Xf:!u,%2O2!#g{'Qg01i^!s[$!t$%!sS%7CQ7>!#ez&!&XJ%!s@$O2Q3!v_'!sK$!#gP+!t`%g01j;S7DQ1B!ui&!vc$F!sQ%3;!sx%!$IT+=f!#4~$6!s9-!$Cr$jX!u?&1f0!$QJ$!$IA+!tJ$Fg01k6!sw'!s%/D!s~0!s19D!sS&3!t=&k\!tH+l?!#Ed$0O2O4O2i2T1m!s]$T!~$%!u_$!wF%3!vW'CO2Q7BQ7Eg01lcS7G!#j<&!s%%E!s%$!tX9!w/+!#4E%!uY';Q7EQ7G!sA$!sr'6t!sa0EQ1=Q!w3$f0!s_'g01mHQ7:Q7!#kF&7:O2O<S7HO<OBQ7>!xJ,7>O2O<!#lw1!%@6$!xy%!u]$BO3S7IO2S7J!s5&!#m4+7JO1S7K!zn&BO1O3S7L!#m4B7JQ7K!tR'K!#6G$B!sj,!#m4/B!{j%MO<fUO4S7NQ7L!$5~5G!$5~%7OO1S7!$5,,!s7%QO2S7R!#EL%DO!#mD0D!s`%S!#E^%!#n<&!v#&H!t,$p!|J$3O2S7TO1S7U!t0-T!sf%Vg01n5!s;$Xf>p+02JO2S7WO2S7X!#_P&L!|$$W!#7b'!|9&!sK$YQ7WO3!#^p'7W!$mg%!sO%YQ1B!$T{%7Z!s^&1Xf?p+02K!s=%[Q1=!#KZA!s%+!#o8%d!#ok:g01nW!s-%o@!s-&a!%C>&4^O3!$6^$7\!#om&!sn+7\!#o~3!$6;,!$CzD!#iWP!$CvCrg020?S7]g020fS7^Q1!$3~+7_!#I/,!#j`U7_Q4qQ45!#}CHrQ7]!sS,!#oOc5:!#l,0!$DCHu!tS$!#L>&7_!#l5+!#keZ!$Cw3!{R$f4!#7g&Q1X!$O8%7`!{F/`!{F-f1!{E+Q6N!{Z&4x!$#E$1X!$3{$O2!&eR&!#juE;f0!$wf&Xf!~F$!~c$aO2S7b!s5$fE!#A5$Of6f@!$D2/!#R44Ri2U3z!$3i%Ui2V3H!s3&V!#LMA4O8Q6sQ7IQ7;O2g021Ip!#6^&Bp!#>[$;!$yn%7;!#5I$2Q1LQ7E!#5Y-!$yt8!#8t%Hp!#6@17MO<Q!#6&$7PQ!#5P/!#5>'7UQ7VQ7XQ7ZQ!#3AB!#3D9!#3;-b!~g16B!$Ar=4hf!#{g0!#z`%f4!s6454O4O4!$B4-!#{'D!#3HqmQ7]Q!#3>$!#zT'2h!#8C$cQ5@!#u_/!t296I!t2G!~ym7c!#wS,@!#WS$!#{Ge5@Q4qQ7c!#3xPm!tZ$r!#3m,!#3o[B012N!zN6!#3x00Q1Xf3f2O2!#3u%f5!s@,!#3l&1Lf4!$A@$!#xN&!#3k$Q1L!$AT$!#wmQ!#wg%!%tV$7a!#52$7b!#4%%!}R&NO1f5f6f<f@!$2^/!#3w5!#3p$!#3iH!u|$K!#M|%D!#{$-p!#Jm,C!#Qo-?!$1x3!#@~%Fp+02!#AN%3O2S7d!s2&!#C|,dO1S7e!#Au,3S7f!#C|CdQ7!%P{&7e!tT%D!sj,!#C|/D!ty$<fWO4Q7f!#Cv5I!#Cv&g!#CS,Q7g!#@,$L!u?$!#Cm1F!sB$!#Cj7J!sy$p+02H!uj%h!s|0!&1L$!#kkS6i!$0\wmQ!$OA-S7i!#?\C!~i+4m!#4]0S7!$M/+7j!#lIYKQ1A!#lI$Q1L!&|W$0f!#~U/!#lI$Q1Lf2Q6LO2!#be;Bf0!|7-;p+02Of:!#l?`O2i2W2Hj!u-$W!s+$0O6O!#Q$%!#U^-Q3OO2S7kQ7<Q!#U,:kQ!#Tn7ei2X2H!#NW$Xf0!yT%7@f8O2S7l!{['=O2S7m!tG5g022[S7nO2S7o!tL?o!tL:!tF,i2Y1bn200212Y!sK&11000!s'$i2Z2!$iE%Z!s+$Yi2[1H!se$[!u,%Lf4p+02@O2Q73Q74Q!#Y\'77Q!#Y447n!#Y4$p!u,?pQ!#XC:7AQ!v/57n!wP&q!s{?q!v&DQ7l!t+9!w0%r!t+?r!t+D!w'<!v}/!vx,!sU/1!sU;Q6=fMO6!$#F+9f1O3S7sp+023!#W:%!zx4!#fe26?O!#e:'NQ6tQ6vO1O2Q!#f937s!zx$\2Hi!tw$\!s+$1f0O:i2]2Hc!td$]Q6a!#~y&6Pp+021O6Q4@Q6SQ6`g023;S7t!$$q+!$-v06QQ6R!$~m'_!%F8c4q!%@WE1A!tL$HO2!%@_&!s9$EQ1v!tg$O2eS7u!#x2~!#x2S6gQ!#woWS7v!#wr+1Q!#wr;S7wf0Q2]!$8^+j!#wu~!#wuP!$<i9!s%'!$fy8SO2S7x!#WT&24PS7y!s1%!#wK$1HO2S7zQ5X!#WS%!$H?3S7{!$H=C!#KP&8!$-e%7O2S7|O4!#Kq'5v!sB+8O2S7}O4!$H/35`!#K{D!#=[@!$/@$!$em$iO2S7~!#>>&80!#JH`~Q7]!$V|,81!suC!$w:P:O6S82!uTB!#@'$!%$a']O1O2S83!$iM&jO2S84!$WG$!$vt+85!#L<D!tzQ;O6S86!tzHmQ!$j2&!#~:6!t\h<O6S87!vXQ2!%r\$8!$Ty$89Q5c!vU4:!$L4br!yH$e!#P_I!$l9D!$kd,6rO8O8S8;!#P4$!$IjcMi2^4__x!#mO$^i2_4__x8!s4$_!#6?$!s+$N!s+$O!#49D!$8m$7O2S8<!#Pb%8f4O3Q1Kf:!$&M%8!zp$!$&a'Kf<!s?&3!$'%%!se$=!sI0!$8V%f9!$k,$!s?'!t/$6f9O3!t&'f9O2!sm&:O2O2S8!$X%%f9O2S8?!tR+!sJ%9!sn$!%+@38@!#R<7!#RNN!$^H%!s+$^!s+$_!#Rf-!s+$Of0Q2QQ2[Q2gQ!&H3%:fWO2O1S8!$JS+!$Dx$!$7:1C!$7:$F!$Fx/!'0B%!#:a&7f;f`flftp!&6k%2?!#F;$C!#:xE!#Sh$S!#;+s!#:x5!yk<!#_-5!$[^4S8B!#:EK6Q5vO4S8Cf3!#:>&4f6!#^{-!#:91!sk9!sa&_!sa/S8DO!sr2!#R>v!%bv%1O2Q!$j5-Q6J!#6_[!#<IE8!#^^'6K!t6~!#aw+!#7I$!tC'82!#94\nQ86!v9~Q89!tt+!#;&/v!#7Hh!#7+4i2`4__p!sd%`i2a4__p!${A$aS8E!|dE!#mv$31f2O2!$V4$!$WJ$Bf6O2S8Ff8!s:%8Ff:!sD&LQ1Bf3O2f<!sA&<f>O2Q8F!#[M&Df!$+o$8G!#aP9!#6:Z!#6-/!s+$`!s+$aS8Hf0Q2VQ2YQ2]Q2lQ33!&PT,u!#6:6p+!$n@-fXf^fjfnfrp+02>OA!#5l@S8I!#5c@S8J!$L'-!%?X'!#Iz~=Q!#5T?8Cf4Q8D!#H@46!#4L[6JQ!#E1]6KQ!%=eF!sd:82Q!#B~/5E!|owS8K!|MAf6!#?,%5!#@Y28Q1AQ5l!s8-!#A+&6!#@H/64!sO$s!%<f6!|2bS8L!#?=%XQ2g!#?'J!{y'`fpftp+02?O=!{uA!s+$!#>c%S8M!|%C!%Tt$D!$a`02S8O!uy$S8P!$ak&S8Q!%+g71!&^,-!&]G$!#A0,<!st%R!#CV$!%,7+!&^t+!%,7~!#@2,!#Sy&Q7y!s+$zQ5WO3Q5\!#Sg+!sX55Y!$uD68S!$+E+!%,IZ!%+PL!%,3%!%+Bk!#Lu$y!#LuJ!%+SC!%'~a!$Oy%!%'~'!%'F&S8T!#3Hb!y'65HQ!%'2,5o!%''+NQ1=f2f6!#Ky$65Q8=!#<7$!{L%6OQ8!%Hk+8Gf8O2!$pR$!~x/S8U!#3/R!%&qH!|`-E!#Jj0!&Z9$p!%&~+:!~}F!#JV<!~2;6Q!}x%!&zS%8O!}x0!$mo'@Q4@Q6VQ6_Q!#e2-!$l806TQ6U!#e2'[Q!#cYaQ7vQ!#a\$b!$rr+f!#a\~!#a\o1=Q!#`^M9Q7}!#`T,7|f9!#`T%9O2S8V!#MA%!#Lw%vf9!#MZ/!#`aH!#`%D!#_T[86!#@3^!#\EIm!%<Y288O2S8W!#88$!#^9}=O6S8XQ!#]Ai8W!#7J2!#\Nl!s+$^!s+$_i2b4__x!sX%b!s+$!#\LR!#\O&8!#6H'9!#\L&;Q!#[h'!#Bq0!$j<&!#\L&!wj$Y!sI0!#[\&:!#\L7:O3Q!#[W}b!s+$!#[]6_Q2gQ!#[N3!&e'+!#[XAjp!#[X+w!#[X/h!#[X$Jp!#[X+D!#4tE!#[XH8JQ!#CH=w!#CH6j!#CH,Z!#CH3w!#CH~!s%&!#BI,!#5%%w!#[C'5_!#[s'7|f7!#5?-O4!#Bu~!#3h52SO2S8[!#3h'!#C3o8[!~g4T!~_i!w;9!#A[063!#A[37O3Q!#@xT!|p%f0!|9>!#A0;j!#A0,!|B'Pp+01H!#A0,;!|:F!#A0F!{r16T!#A03w!#A0;WQ6^g025b!#A2+!%,R<!#A9'W!%-%$!sWDO6e!#A`il!%4h+^!#A`a2ge!$u9r!$$+l!$u6J84O3S8\Q!$u'V!s]&!%mj+!$z#Of1!|x+!#y#$]!$ts22j!$ts:;f0!#VI-f`!x9H!#8}H!{r&!t%&g0279S8^O2S8_!t[$eQ8!%k]&4A!s5$!#9S88_!#9'/y!#9'~Q!%[=,!%hMC!#8Q;g!x]G!$IN+!#SID!#y@N!#SIV!z?&!%e~'!%eF\!#8p$!vt4HQ5m!x:$]!$|U%5pQ!%dS1jO2Q5rO2Q!%d6z!{L,O!#8A,8!{VF!#8AB8_!#8'/y!#8'5>Q4@Q6XQ6]!{J$?Q20Q1?!$}W%6b!'93-!%A06f0O2S8`!$:~$!s3%aO7i2c1!&3f$cQ6e!'IV'!#8:&1S8b!t3+!ui$!t5>8`Q8a!%:W%cp+01SQ20fyO6!se,<!se>2u!$rC%2!tk$cO7!#Tm+=!s^A8cQ4zfLf0!$;%aJQ4qQ3J!{&'!$;%>!tS'!'$D&!$;32!+3F&!sH,eS8d!$O]+4Mp+028!$OA'4O!z3&8!#zU$e!$O9B4MQ4O!&;V&O!$O9$8!sj,!$O9/!#v-$<fKO4S8fQ8e!$O<5=!$O<%8gO1S8h!#6U%1EQ8g!s>%iQ6>Q!%ZU/!%ZC&!#>%Dv!x-,fZ!#>&a!u7%8hQ!t`L!%49~!%49PuQ3K!#=sT!#Ig2J!%4p&8j!#>4/S8k!%49^LQ6l!#>621F!{#'!#HM%!%47BtQ2u!x[-\!$POG!#PKI!xgT!zI-8EQ!#xbYE!#og+Yf_fkfofsp+02?!#xbB!uEB!#@7'8Q!&:+:<O2S8l!&:++8m!wF&012A!{olQ8KQ!#rvMD!tj%G!v5,afqfup+02@!#rvN!v=B1AQ68!#Cl%4MfK!%k7-8!#V6/!#8i,!zl+Q2uO2O2S8nQ8l!#<F%m!sP,!#D%,!yl`!#@31!#D+1!#qN{u!#U6Q!#pO~!#D+$j!#pO:o!#pM|6l!#4B%!%t65!#4d'4!sH%5O2Q!%syoB!~{3!#5N0Np+02!zj$?!%ssa!#DN%n!#L0'68!{-1!|,'O@i2d2Zi!s^$dQ8bfyO6Q6XeQ4@Q6YQ6\!#ou-!'WS+!#D\3E!#>Y2;!'H%%1S8pQ1=Q3_Q1=Q6t!&k^$28G!&;7-Q1BO!xI%!#VZ+OQ8d!#Mz1!%tK$8q!#?N%6:O2S8r!}2&:O!$ge0:!#5T$s!#?UJq!%c{,Z!#q;m8qQ!tr0!t`9!#q;]1!$Sw:UO2Q5Z!#~G3!#qiC7|f:!$1S,!#qi&8V!s=/!$@#?!sn&}f:!#rB%:O2!%uR13!#r~1:Q5v!#d0H60!#q<~Q4mQ6G!#p~j8X!tAH!$?K$^O2Q!$S=3!#rIr>O6!#rFe!$X,-LO2S8t!#fh2!s}X!v+%rQ8tO3Q7]Q6G!s}J!#WQO8k!#t<-!#t@n!s+$bi2e5__x1!$mu$!$hQ$!#tGU!#tJ&3O2S8u!#tA-1Q1Df7!#t#$v!#tJ7;!#tc2?!s?,!#t@,8?!$hj&Df6!$B:$Df;f<O2O3Q8>Q!$QU1!#;e%!$QZ8!s+J!#t~Ze!s+$!#u+6gQ2o!#ET028Q!+2m'!%>j&!#u4<7Q!#8H,8f\f`ftf}p!'f1%!#t~&E!#8_E!$QXT!#8k;!$CaB!$C^=!sz=!$;ZAQ!$;:+!#vm:!#>@,!#G]+5KO!#va1!'oQ,!#d]7!#;ZH!#vbB!s%%!#;B8TO2S8w!$:o,]!$;5;8w!$;58!#;nF9!#;n/!s2,2!sO08V!sO0!$U50!#<$9!sW/!#;~0!sc-!#x{~Q4m!s/&6F!$c8+3X!xC$3S8x!#y$S!&/e,!#8l_6D!#8l$8x!#8l28o!#7vvQ!z<>!#yi08v!#yi'!$bM&Q1Df3!$,6$Df9f:!,%6$AQ8GQ8Y!sN%!#KK'5!#6d-!''f$8v!#YO&Q8vf9O2!%AN$!#6evf0!#672E!#fL$y!#i[F!#Iw3E!#Iw+z!#6_,Nf{p+01@p!#j&+!#43$!#{Ec!#4J78!&,O$!#jF,!#4J/!#{L,6Y!#Lc$ZQ6[g029g!&|$d!uV$<Q4AfK!#M++p+01KQ!$TH38N!#6y86!'-rM<O1O8!&D84g02;FS8{Q!'c:'4:Q1X!sd+O2O4Q4ZQ3`!sH+p,1Sg02<[O4S8|!sC2!&$d-!s`4!++1/!sC5!$$1&2`!sC5!+'3-!s`5!#_[&8^!s`6!xi+8pO4Q3?Q3`!%Q@&!#c{$}O3S8~O3!$OU/Q8{Q8|Q8~!s<0g02=e!uZ/Q8}!s]1!#xHe!#geU!&x6J!%8~$!&w{+!#5cF!td&6hQ1Af1Q6n!#f/6!&&1%!#bL/>!$EE~!$EE7!#>T9!vo3!%VvE!&peI!&pW%<!voP!#9T-!tv06!+1p&6nf3O2Q5l!#j:;!#7\%!#y[Fp+02=!&{J&!wQYO7O5O5!#3vO;!#3v$!&;q7!xHm!&yp:!s+-5!#B\0!#Bh0!#WK-!$bEF!#@5hm!#@5'!$$n+!}vN!s[+!#@]V!v]08u!#?o+1!&vY$xO3Q1Af2Q5n!#?13!zA;8y!#>\%8z!#=X%O6!z,_!&5l29!$lc%8lg02?9S90Q18f0O2S9!%E@$Q91Q1DQ!#oA$!+'=%O2!'?z/?!'?z9!#;M$!t2,4zQ!s{-!&XO$f3f1f2f1Q!&VQ/!#@^,>!#{2%92!#bG,Q9!%}\$!#lm6!&W;&QO2S93!s[0!%e+%!#L[H!&Uz,!$2:D!$s=W!#xy':O3S94Q!&sQM!%K3,94Q5e!&TCj!&eJ$!&9J'!#JyC!#aJ,!ux9!%MMQ6j!u@-!$3Zn!$u1%Df0f3O2S95!%M_-Q95!&Pn'!&Pc$!%Mf$3!,Lz$!%Wh&Q5o!sK%!#IqR!%N,'!$NY+!#9P'!}#%;O2!#wJ+:p!#XN+!$3w_!#U]'!&M{&!#HD%G!&-L%!&F5%!'F,%f0!+dC18R!tv,!s>0Z!+Ys=p!#ms'!+V035K!#LR+!sI$S96!+Rj3!s9$!+P=$!#X/$!s$,!u;$Qp+01J!%GH,6[e!#i7$!s$'!'IoYp!&L5E?eQ4Dep+01gQ4E!tF$i2f2M!zW%fi2g3HGR!tv$gi2h3_H!u'%h!%Jr$n2!%KR$00012!s/&!sF$[i2i3_H!%|l$i!sSEj3_!%Rd%j!sSEk2_!%Q1$k!sR?2!sR$l3A0!uC%li2m3A2!z>%mi2n3A2!%l&$ni2o3A2!#9}$oi2p3A2!$+h$pi2q3A!}W&qi2r3A!zy&ri2s3A1!t%%si2t3Hlb!s3$ti2u2bs!s2$ui2v4Wl!s4&vi2w3Wh!s3%wi2x3Ww!s3%xi2y3HI!#fU$yi2z4HOU!%~u$z!uZ+0!v-;{5Hstr!&#R${!v]E|3HP!#3a$|!sSE}3HHD!s3$}!sSE~3HPV!s3$~!sSD302HWpB0130!sRE12HS!sR$1!sRE23Hsp!sS$2!y5D333Hol!sS$3i343Hao!s3$4!w;D354Eout!sT$5!sTE63Ein!sS$6!u8E72Lh!sR$7!sRE82L!uc%8!sRE92Lw!sR$9!v7E:2HC!sR$:i3;2HM!s2$;!u_E<2Z!va%<!sRC!s+$d!sxE=2Zs!sx$=!sRE>2C!vX%>!v+E?2C!vX%?!sRE@2C!vX%@!vXEA3HS3!sS$Ai3B2HR!s2$B!u3EC2H!}M$3C!sR'10!t3;D3Hw'!sS$Di3E3Hl!tm%Ei3F2Hf!s2$Fi3G3Ho!z4%Gi3H4Hof!sA%Hi3I3HDI!s3$Ii3J2!ss&J!tZ$A!s+$ci3K1!sV%Ki3L3!sc'Li3M1X!s1$!#cj$Ti3N2m1!s8$No").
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
Proof. scalar_head6 (dsl_upd_matches s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_high_water6a : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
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
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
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
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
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
  (* speed (    ;          , the form of the placed ASan DeflAwF6a's calls,          's edit there): the same call, its
     arguments in the same order, in four sentences (pose proof + three specialize), then the destruct (one took 1.84 s) *)
  pose proof (AMEMCPY RNG m regs (W + off) (INP + a) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m INP ILEN); [exact Zi | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia)) as KMC.
  specialize (KMC ltac:(intros Hn; split;
                      [ apply HI; lia
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]|]; split;
                        [ apply (asan_win_rwin m INP ILEN); [exact WIN | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])).
  specialize (KMC RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12).
  specialize (KMC FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FIN | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FINw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FWw | lia | lia | lia]])).
  destruct KMC as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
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
