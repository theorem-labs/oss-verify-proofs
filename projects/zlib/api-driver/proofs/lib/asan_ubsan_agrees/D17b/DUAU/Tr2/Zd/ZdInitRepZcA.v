                                                                                                                   
                                                                                                                                                                                                                     
                                                                                                                   
                        
                                                                                                                                                                                                                    
                                                                                                                     
                                                                                                               
                                                                                                          
                                                                                           
                                                                                                                
                                                                                                                  
                                                                                                                    
                                                                                          
                                                                                                
                                                                                                                  
                                                            
          
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcIInitKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepZcA () := KReplay.lz_vm "##rMI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5psegsK!u1A2I!u1_5Cells4cell00K!spk5!u&<3nat!xa/!sE71!uhB1C56Stdlib6ZArith6BinInt1Z3add!zP>Z!z'I1C<!x0d3Tr22Zd8A_diStmt8adi_strm!tm@!uP=2lt!{%25Logic2eq00!s\<6modulo!s|>e!vj=pow!tA83and!|?b!yB%8!|=$_at!sr`3Mem5wr_at!u}=of_n!t5b!u%%:!u%%sizeC;!y;h5ZRepA6zsrepA!z7m6ZdRepA9zmsg_def!t%n<ZdInitRepZcA3zjA!xymwf!xyd8byte!ykd!td%;!td%!sx$!suf7cell_wfC!~a,Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;3!#@_2length!tKE<eq!tI,!#@n;3nat00!~\li9A_i2wKitA9cb8_cell!#3bli;ZiInitCellA2sl!u,xpiece_cbA!#:|2Peano2le!{'AMtrans_co_eq_inv_!xr$!}W=!w}3CPreOrder_Tran!#?Y$!#:X'5Arith8!tX$Nat3Nat;le_preord!|>/!u$$3Nat3add!t}?F!}&3!|R;!tv3B!tv+!{F-!tu&9micromega;Zify!sX&;rew_iff_rev!sQB5mkrel!#=G24Znat5Nat2Z6inj_l!t@C6mkapp2!v]?!v>$!t6=7inj_!#Dd/!#B;11I!tQ5:ZM!t\,!sx$!zZ$00K!sR56VarMap1t!sp8!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#L~<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op203K!uNA1!v5<8B!u#&C!x^@CZ!sT$Checker_sou!vj?bool!#S&-!sF81!t@A=!t@0C!yZ<4find!#O$k1C!#UR?7Z_to_bvC!#>kI6BvBase=!#B{$le_to_Z!#:3y4!#:3$!v%l2!tvlc;ZcIInitKitA8dt!#<+%!#V-Z2DU2Zc7ZcU2DtU5dt_of!vrw7unglue!#I^f5csize!#6k73and!#T%m!u6-3bv8!#SC9x00!wE\8ZlibSpec6zmodel6ZIface8MSG_NULL!#S`<opp!sC<>pow_pos_nonneg!u-84True!#UM=:pow!sf&!#3659SatDivModCZ_mod!sP&!s,&!#:a?2!#7OD2!#7OH1C!uO76eq_in!#<{:x!#[`3!s@&or01!x5s7MSG_ERR!#ZN?3!{y\2E16MemRel4cel!#Fgj3D6A6Segs6a8s6a_!#au?!#dh&2!zg=mul!sC=sub!#5px9bv8_range!#5qi;dt_of!sy%!#BEE8!{%I5!|9@!#@bE7!zrs;zs_total_inK!t&r5zstrm!|vu<!u&+out!t'wdata_type!#87szs_adler!t#s6zs_msg!#5x75proj2!#3}[6Common:Stdio_pure9wr_at_app".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation bor := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor.

Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

                                                  
Definition zjA (jz0 jz1 : list byte) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz0 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz0 40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz1 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcU2DtU.dt_of jz1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL.

                                                                          
Lemma rk_mid_zirr : forall X z z', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z'.
Proof. intros X z z'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_cs. reflexivity. Qed.

                                                              
Lemma init_zsrepZ : forall (m : mem) za zf pv S (jz0 jz1 : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 S za zf 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.zmsg_defA za zf m pv S (zjA jz0 jz1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepZcA ()) [] "#&8|p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q!sM%;O1S1<O1pB1!t=$=g002]S1>Q!s%'g003;S1?Q1<O1S1@Q1@g003[S1Ag004fS1Bf6f3g0066S1Cg006VS1Dg007`S1Eg008jS1FQ!s%~!s%Tg009IS1GO1!s$%S1H!s1,I!s1'!s9,J!s95K!s95L!s95M!s95Nf1O2g009hS1OQ1DO1O3O4Q1AQ1Bf7g00:HS1Pf4g00:eS1Q!x[2;CS1RQ!x^'SO1S1TO1S1UO1S1VO1S1W!t,$;hS1Xg00=DS1Yf3f6f5Q1YO5!t9+8Q1Pf5Q!t/0R!s%$2!t,+Z!u//[O2Q1CQ1DQ1EQ1Kf2O2Q!u8-g00=bS1\Q1Yf6!tQ$>>S1]!yX%>XS1^f7!t<$!z6$_O2Q1YO3g00?8S1`Q1Pf8g00?TS1a!tc'!tT&bQ1_O2S1cO2Q1aQ1b!sF$!{=$dO2S1eO2f5!uL&<f9!ts-Nf7!ts4@1S1fg00@LS1gQ1Bf=f:!sY08!sY/S1h!s\$AXS1i!sT&g00B_S1jg00C?S1kQ1h!vB$4Q!t#$DMS1lg00EaS1mf=f<f>f;!s\$G<S1nf9f8O2O7Q!sv%>f;!wJ1!wM+!ut&o!wF'p!s,%qO4O2f0Q!u3%?f<!u30:!uf1!t`%HWS1r!sM0;!uZ1sO1g00IcS1tQ1Bf@f=g00JmS1uQ1s!uP%!t{$Af>Q1jQ1k!ss0<!tB0!v$'Q1lQ1mfAf@fBf?f>Q1nf=f<!uq-Bf?Q!uE%!#4+$f0Q!tu2=!t$1!uD%L<S1v!sG&>O2O1!s\$!sL&1S1wQ!u<%DfAQ1u!sv0?!tx2!uN'EfB!uN6@O2S1x!uQ=EfDfFfCfBQ1nfAf@!uQ-FfC!uQ0!uW,vQ1xO1Q!tt+GfD!tt3B!tt:HfE!tt6C!wD5f@!{t&IQ1PfFQ!}q4C!y<4!ye&JQ1PfG!sW$S1y!sZ0D!yI1z!te+JQ1y!tf'z!vB3JfIfKfHfGQ1nfFfE!vB-KfHQ!{42LQ1PfI!t~5F!t~6!y@/KfG!tl1{O1!v~&MQ1PfJ!sy&uQ1{!vo-NQ1PfK!sB&!vw2KfH!{=?NfMfOfLfKQ1nfJfI!uN-OfL!{=@KfI!{=4Q!{8&KfJ!{8%!y5'QQ1PfN!u5,!sl-K!y=:RQ1PfO!uL;LO2S1|!uO=RfQfSf!sg$nfNfM!uO-SfP!{;=|!u+/TQ1PfQ!u+8N!u+:UQ1PfR!u+;O!wR7!~c'QO2O1g00MGS1}Q1>Q1?!sP$p-0i202cspB1120S1~Q1]Q1>!sS$NBS20!sP-!sA$!s4%O1S2!sI$ip-0!s%%g00OGS22O4S23O4S2!#<4&WO2Q1}Q1=!tF$~!#A}%25!su$=O1S26Q20!sC%!tL'Q24O4S27!si%O1!sg$?g00OeS28O1Q1=Q25!sq'9!th&28!th%:!sv$=Q25Q26Q27O4S2;Q1Ag00PdS2<!sR'Q29!si'=!sY$!s=+Q2:Q2;O4S2>g00QQS2?Q2=Q!s4$RGS2@!sR0;Q2@!t>'7!s2$!uB$24!s2$!v^,23g00S>!s1$2g00SoO3O4!s$&3Q1AO4Q1Bg00T`S2A!t1+1BO2O8S2BfWQ2AQ1=fWO2O8fT!s4$>fT!~i-g00ULS2CQ1<fRO2S2D!s,%E!~Y-2F!#5t/!sF$G!sF,Q2<!sC$!u-%!s-'i211l!y<$1S2Hi221a!s4$2S2I!vZ$DQ2H!wN$DO1Q!yN,!s-+21Q21O4S2JO4S2KQ2?Q2IQ2K!vB$!sc$2J!vN-!s^-g00UlS2L!z;,!vO%S2M!u?%O1Q2EQ2GQ2<g00V[S2NQ1@Q1Di232b!{B%3S2Oi241n!s4$4S2PQ20Q2NQ2OQ1]Q2N!u+&!t[$1]Q1@O1!uE'O4S2QO4S2R!u+$PQ2RQ2@!sc&2Q!u+$!s^+!t\$L!s^&!tu%SQ1EQ2DQ1Nf0fRfR!w~$@!w?%TO:!wA'!s-+!xj%!s9/O2S2UO:O;i255lemmapB0125f@!~V%!|w$VfS!xG,!xq%QO2fQ!#8F/2V!~v,K!~v%Q!~q&!}4/!sy&X!}r+!|Z'!}H+2BfX!zM&XO2O8Q1PfU!#;]$2!zf%>Q2WO2Q!z,0K!ul%X!z,1!xw&!x=1X!s@$!w3%!v`+K!v`'!vV8!vA$!v8&4!#6F$!#41$Q1PfT!#68$2VO4g00W:S2YfX!u+&jQ1G!w+%Zg00XXS2[fSQ1GQ1IO3S2\g00Z1S2]fXfU!s?'f1!#6^+S!vf'2NQ2Np-!#8G%g00[OS2^!z%%!#6A%!z%%3O4S2_Q2^g00[i!s^$^g00\c!s1+]YS2`O3O3S2ag00^AS2b!ta&2S2cg00^XS2d!sV%!zW$!s_&_K!s:'!se&eQ2cO4!y%&TO2!zG$!vG+Bg00`@S2f!sY$cQ1!vV$`Q1PQ1Y!#Jv$2gQ1WO2S2hg00`kS2!u#$1>Q2^!vZ$`g00aPS2jQ2cQ2gg00b2S2k!v+%!sQ&!#S0&bXS2l!s\$!s%%Pg00c8S2m!uR$Yg00c[S2n!sV$YO2S2oQ1IQ1_Q!s:&!t^$pOBQ1NQ1W!s<'!tl$qO<Q1Og00d5S2r!#3J$2rO1g00daS2s!#:w&e?S2t!s3+]S2ug00fAS2v!s;'flS2wg00gKS2xQ2xg00gkS2yg00hKS2z!uA%i6S2{!s1&YS2|!u&,}Q!s4&!t|$~O3g00j<S30!s>'WO2S31!zH$jcS32O7g00kCQ!tQ&Q2yO2S33g00keS34f0f2Q2ng00lWS35g00m7S36O2S37Q1]Q!s9%Wf0f2O2Q36O3dg00nC!t`%f1O3S38O4S39i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q2hf0i297__arith!s<$9O4O2O7O!#3+'Q2Z!}q%g00nbS3:g00olS3;Q19g010RS3<Q2\O1!|5%!#@4'4g011OS3=fYQ1PfV!y#$IO1S3>O2S3?Q2[fT!xm$HO3S3@Q2]fYfV!s:'f2!}8,T!}89!{:$_!s+$aQ2b!sr&2S3AQ!|I,eQ3A!|-+U!|-3CQ!|%%3A!|%0_Q1QQ14O1S3BO2S3C!xC&DQ!|+4Q2jQ3AQ3CQ!{z7Q!{u1Q2m!{W'pQ1HQ3B!{J&!t5%E!{`,!{U%Q!{P/Q!{K&Q!{F&Q2u!yi,wQ!{2$Q2yQ!{$$Q!z{$Q2~!zS&!t/%FO3Q30Q31O4Q32O7Q33Q39!yE%!y9%!y0&3Df0!x}8YQ3?!x}'12mS3GQ!xx$Q3<Q3@!xs5Q2YfZQ1PfW!ux$JO1S3!wj$IQ2[fUQ1J!#7,$3JQ2]fZfW!s:'f3!xn,U!xnJ!sr$2S3K!xn1KO4S3L!xq&V!xq3D!xq'K!xq0QQ16O1S3M!~F%3N!xq&O!xq:KQ3N!xqLJQ3M!xh'MO2!y&+OBS3P!xqs|!t5'S3QQ2~O3S3R!xtJO!xt,S3S!xw0ZQ3I!#>:%3:!xr-J!xr9[Q1PfX!uy$KO1S3TO2S3UQ2[fVQ1K!xr&VQ2]f[fX!s:'f!#LT,V!xrJK!xr&W!xr1W!~b+W!xo3E!xo'W!xo3UO1S3X!xo&Y!xo&Z!xo:WQ3Y!xoLKQ3X!xo'XO2S3[!xr-!xoy!t5$\!xo$!xlJZ!~b:[Q3U!xi7V!xi63=f\Q1PfY!us$LO1S3]O2S3^Q2[fWQ1L!#8M%_Q2]f\fY!s:'f5!xi,W!xiJL!#8M%`!xi1`!xi+X!xi3F!xi'`!xi37O1S3a!#65%b!xi&c!xi:`Q3b!xiLLQ3a!xi'aO2!#8U%!#8Jv|!t2'S3dQ!#8JMc!xf:\Q3^!xf'!#8E-_!~Q9]Q1PfZ!up$MO1S3eO2S3fQ2[fXQ1M!~Q&gQ2]f]fZ!s:'f6!xf,X!xfJM!~Q&h!xf1hO4S3i!xi&YO2S3j!xl1G!xl'h!xl3!#hY'!#lp%S3kO1S3l!~i&m!x~&n!x~:hQ3m!x~LMQ3l!x~'l!#8Z/!x~ylO2S3o!~fOn!#8T-p!y%0]Q3f!~i7g!#D=747f^!w%$Pf[!#P\$3q!v$$!#N^$3rfXQ2]f^Q3qfXQ1GQ1H!x~,K!x~LG!~f&s!x~1sO4Q3jQ1K!xq-;!xq'sQ1K!#M1-!~W%t!#65%u!xW:sQ3t!xWLGQ1YQ2o!~O0KQ3XQ3[!xOj}!~D,\!xDDu!~D:^Q3r!~D2g015VS3vfX!~H9_!xC&\!xC&wQ!#IZ$xQ2[fY!{8$!~K$yQ2]f_Q3w!s;'f7!xL,Y!#I[L!~L$z!xL1zO4S3{!~L&ZO2!xV1<!xV'z!xV0_!~/&|!xV&}!xV:zQ3|!#IVT!~#-!xVq~!}t,!xVE}!}t/~!xY0_Q3x!}t7y!xU9!vR%Pf]!xU%40Q3HO2S41Q2[fZ!#IA'42Q2]f`Q40!s;'f8!xU,Z!xUF3KQ!#H~'[!x93=!#H~,!x9&3N!x-%43!#Hk>3P!wNl!#Gg%!wCD43!|s:`Q41!w@642!w@5fZ!sZ&af^!#fZ/\O!#tt9bf_!sO0]!sO/S44!#n3'!sO$jQ1kQ44!#oo2bfafcf`f_Q1nf^f]!#oo,cf`!#th2dfa!tA0_!tj3!s_$efb!t>&!sR/`O!#wh4^!uj&fQ1PfcQ1WO2Q1XQ1Yfbfefd!$'Q'!ui'gQ1Pfd!#=,$45!sQ&cfffe!sQ$S46!tS+gQ45!ul'6!ul3gfffh!t0%nfcfb!ul-hfe!ul3iQ1Pff!tl/efhfg!tl+!s^$jQ1Pf!#_J$!us'!sQ$ffifh!sQ%!uj%b!uj&kQ1Pfh!#xT4e!x^;lQ1Pfi!}K&7!sZ0f!xi18!td+lQ47!u|'8!u|3lfkfmfjfiQ1nfhfg!u|-mfj!u|3nQ1Pfk!t~5h!xr8oQ1Pfl!#u?:i!xz5g016cS49fpQ1Pf!#BY%4:!|F,1YO2O1S4;!|_2fl!|Y%!s;1o!sS%<!s>3n!sS-4;!vS/=O3O3O3S4>fhO5!vD$!wn$pQ4:Q4=!~2+pQ1PQ4:Q1jg018?S4?Q4;O1O1S4@O2Q4>O4O2!se,qQ1Pfn!uE&A!so/q!so$AQ!s]$!tu2m!uJ7p!uJ%B!u5'<Q!u''!xD/qfpfrfofnQ1nfm!v<$!xD'rfo!xD-!tS$sQ1Pfp!zu%!tj-t!#8R%q!s@&!tq,!tM+!te+s!te%C!s>3r!s>%D!tt/49fu!t%&r!t%,S4E!s],q!s]%F!su3t!s>%G!tV'C!s~&S4Hf0!ww/uQ4E!sK'F!zY1!sF&1P!sI$jQ4?Q4F!z>$2Q4H!x#1v!tv&s!tv/!#XZ&4D!t#6!sX$4I!t#'D!t#&!u>2u!u>%J!sp'G!v>'!x2-vfufwftfsQ1nfr!v1$!x2'wft!x23x!tx&u!ws5G!tu6y!sU%Q1Pfv!sX/!u+%J!u+9x!u+%K!s>3w!s>%L!u;,49fz!t0,w!t04!sa+vO2!#N5$O2S4M!s>,y!sy%N!u:'K!t&$S4O!xU1zQ4!#ss%Q4N!u]6!tS$4M!uN'N!}Y%PO2Q4O!xX1{!t},x!v/5L!tq'Q!ur3z!tw%R!tK6!sy$4Q!sj'R!tK%S!w_,N!vO%!xb-{fzf|fyfxQ1nfw!v<$!xb'|fy!xb3}!u&,z!u&-!uV$!tu2|!tu%T!tu6~!sl+Q1Pf{!so/S!ww5}!so%U!uC%V!uC,T!uC'49p+01@!s|0|!xp={!xp,!sA3~!t:%W!t:%XO2S4YQ4UQ4=!xt0!t=%4Y!tX'U!u[5!t`+4YQ!u'$4=!xm0p+01A!u$0}!xs5T!tt8!t%$!u:'S4ZO2S4[!tY'W!tY9!t9$4[Q4X!tY&!xp+!sD$!sy$p+01Bf~f}Q1nf|!vE$!xy&!s@&!x|2p+01C!u9/!uj&!x<,X!u28B!u2,\!yN4!t]$O!#E|/S4]!uA/D!tA/!tD&A!tD/Z!tD8C!xI%^!vq&!tI$4=O4g019HS4_!v+,D!sU$p+01E!t}$!t/&n!uU$!y9$7S4`!v8,!sL%!v;$S4aQ4_!tz,E!tn&BQ1QQ1pO1S4bO2S4cQ4]O4S4d!x~0!sT-dO2S4e!v:6D!v:1O4S4f!sk;!$J\1!#HT$!w@&gO2S4h!yL'^!w4/iO4S4j!s{@3k!sl%kO2S4l!vf$S4m!sY:3MO2S4n!uC2g019cS4o!vt$Q1JO2S4p!uS5q!s{;lO2S4r!s{2Q!sv+!tB$s!sv5t!uN;[O2S4!$;U&!#b`+vf~!#ML4S4v!w:AV!v=%wO2S4!#Rc34of~!#Ve$4y!t$5zQ1fg01;;S4{!#U`&fQ1mg01;US4|f0O2!tH,F!tH&!#y:%4}!#7,20!t05~O2i2:2!$2$%:S50O2S51Q1fQ4{Q1:Q1:!s/H!ux/J!tV&GQ1Y!~2-f4!#U?1!sZ:_!sZ,Gf3!~[052!s]<3X!t9/!#3:05!t<=!#j7$!t<'1!s]14!#3q-!tp-!|Z2S!|Z-55!tU/0!sv16O4O2!s$%i2;2rs!w;$;O2i2<2ao!s4$<O2i2=2n!s4%=O2i2>2ai!s4$>O2i2?2n!s4%?S57O2S58!uQ$fQ1`Q1YQ4pO2Q1\Q4pQ1eO2O2S59!sG1s!sG&s!sG+:!sG1y!sG&y!sG+;!sG+g01<n!$U3,!$R`$!$RY%O2S5<O1S5=!|:+Q1\!s2&Q5<!ss%!{&%\Q1Y!|5$O2S5?!s9$]!{F$^!|K&!$Vw&S5@!#_'$!s>&cO2!tf$S5AO2S5!sf$CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2g01=KS5PQ!$Wh&5Q!to%Q1bO2S5R!v8&!sB%S!sB'c!$H-0S5T!sN'!s\$Ug01>3S5Vg01>OS5W!t,%f1O3pB0000i2@2H!}/%@S5XQ5UQ5V!si'!t'/!sF$YQ!to&dO2S5ZQ!td,d!w,%1Y!v6$!ta1[!s|&!tL&d!tL,!tF'\!tF1e!tF3]g01?3!#3f%!uw$^!sR%!s9$O2Q5S!sb'!x%$H!sL&_!tY3`!xM$!#^K0g01?dS5aQ1>f!yU$b!#b}O!$5M$1@BS5c!t+$3O2S5dQ3!|}$e!$#j$5fg01@eS5g!s]&5d!#n`%4bO2O3!#_AAi2A4__x1!vN$A!t4$!zg%PQ1Pf0!#6j$5h!ul&i!s;%!t$%!va$Af0!v5$O1!#`-$i2B8__sat105!s8$Bi2C!s8'!tH%Ci2D!s8'!tT%Di2E!s8'8!s8$Ei2F!s8'!u+%F!tg/!|;&!tj$j!#jC$5kQ4cO3g01ALS5l!sQ&4}!sD&m!s7$!#5D&Gf0Q4iO4i2G1z!uq$Gf<!#9V'4bO2f0O6i2H1H!tK$HQ4_Q4fQ5OQ5QQ5TQ5XQ5YQ5ZQ5[Q5\Q5]Q5^Q!xr8Q!xcQ5f!xE&nQ!x@51d!x@F!x865i!x-&o!xC&d!x-<!wz%!wn%!wb%!wV%!wJ35k!vw&pQ4eO3Q!w8+5m!s?&q!w84!#Ci4F!#=I2!wR&7!#>&+d!wR%!wM-jQ5N!wM~!wM%n!wM&r!wM64g!wMZo!wM&s!|U&g!wMep!w4&tQ4h!wM0q!s?&u!wMFE!wM:2!{y,g!wM4mQ5M!wM~!wM%r!#qX$!wJ6k!wJZs!#<j%!wG$k!wGet!w-$Q4l!wD0u!s<%!wA34=!vz+1!vz,k!vz4qQ5L!vz~!vz%dQ3QO3S5vQ5gQ5v!vjTf0!#L^$5wQ5w!vea!#7v$3HO2Q4n!vg-!v?%!s>$!{+A!#L|%BQ1JO2!{4:Z!sw,M!w84tQ5K!w8~!w8+oO3S5x!w8$x!w8XlO2S5yQ5y!w8heO2Q4r!w85e!w8NM!w8<W!sw,l!w84vQ5J!w8~!w8$!#<-2[O2O3S5zQ2}!#3\$5z!#3IT!#<1$[O2S5{!#Oj$5{!#3La4uQ!$15'Q4u!#3Q-!#;O'!t?$|!sN-!wf:!#T~+p+01A!#U%4!wc&VQ5|!wY2zQ5I!{k~!{k%z!#7y;w!#7yY{!#7y-w!#7yc4!#7c%4x!#7y/|!#7y8!{|8AQ1I!{|<U!#8H+w!{|351Q5Hg01AhS5}!v<$0Q1YQ4_Q1mQ4|!#Vq%!#Z'+5j!#`h&BB!#Pt+4|Q4|O3S5!$bL%Q1Y!#P{$60O2Q!#Yc/!sV&g01B\f0O1O3!#Rk-D4Q1SO1!#Z#$`f0Q1bO2O2g01DRg01EZQ1:g01G5S61Q!%16$0000!zv$!%#31!%#?4!s%5T!#Vi+!s$;g01GWQ1_g01H4Q1bf0!#Vp$Q1I!#~B$2O2i2I3err!w5$IO2!vv$~Q60!$=t%4|O2Q2oO4O3!{S}5eQ5gQ5e!{5R5hQ5h!z~_5jQ5jO3fA!yj%O4O4!uv$8Q5GQ5}Q1:Q57!#3$&<Q2[p!#a{$!$e\$O1O2S62!sO&!#^RLI!{9&F!#^R0!t63D!t6/O!#^m<!su-_O2Q!#^V3!sF,3XO2Q5!sf=3aO2Q!#^$0!sC,55O2Q!#]M-!wT$;!s-&<!s-&=!s-&>!vT6!$^s$!vT%3!vT?!tl/H!tO&E!vKAC!vKJ!su-!#b:-!su6!t|,!suH!vz9!sF-!vz5!sC,!vzJ!vr6K!zH-4!vr6!t[/G!t>&D!viAB!vi;S65!uU2!sx-!vl?B!vl;S66!sx<!#fC/!sx6K!tr:7!sx=!wI5!sC,!wIB!wA6L!{5-8!wA,!tJ/!#kL,YO2S69!uG<A!z~J!sx-_O2S6:!w;<A!{%J!sx,3XO2S6;!tr?K!trQ3aO2S6<!tr?L!tr<!su555O2S6=!wm6!t#/f~!$C[&!wb%>!#vx:!wY$?!ue,6!uK?!s^-!w?$@!uK,6!#nW/O4S6A!sa:!w$%!$3y,6!#on1S6C!sa;!vi$D!tD-8!sa3E!s^7!vR%!$4,,6>!s^3GO2S6HO2S6IO2!#O=~!#O=%2}O3S6JQ5gQ6J!#O=V!x$%KQ6K!#O=f!#JB+6?!#OB3!#J_<65!#Ez'\Q69!#Ep06AQ6I!vi~!vi+~O3S6L!vi$L!viX!{3$MQ6M!#S$g>O2Q6@!#S$4!#J&666!v_+[Q6:!v_2CQ6H!#Va~!#Va&\O3S6N!v_$N!#VaW!~1$OQ6O!v_hTO2Q6B!v_5T!v_77!v_+YQ6;!v_2EQ6G!v_~!v_+dO3S6P!v_$P!v_XaO2S6QQ6Q!v_h]O2Q6D!v_5]!#UZE!#?D,!#:5:!w6&XQ6<!w6-!#U\~!#U\$3Q!#U\755!#U\[!$wi$Pf0!sk&!#U\cHO2Q6F!#U\2!#blE!#>M-J!#?G9!w>&TQ6=!w>,!%?P'!s$+Q4_Q59Q5Fg01HQS6Rp!$2d%!$kf'p!$;'&S6S!$ZoL!tl$O2S6T!$kS0nQ3SO2O3!tF$:Q5EQ!tA+MQ!t/EhQ3iQ!sz6p!sz+;Q5DQ6Rf~Q1I!$\}+~!v=%!t'AzQ!$b8&!uj&!$]$0aQ3~!t5+>Q5Cg01J1f~O1!s8$?Q5B!{>_g01KDS6U!{C9!{Z@}g01KhS6VQ5d!{A&S6WQ61Q2xO1Q6WO8!{QF\Q1Y!#Z%$!s0$1!$$Z/!{N'!xF&!{SH4_Q5@Q5A!v4F!$$j6LO!}g$aQ1>f2O2f!$`K'O4!~j+!vM:!vdYQ30Q!$%A%!%_=%2S6X!#32&!vl+!t&\2~!sr3!t_G!x@'O8O8!tS`5dQ5gQ2}!y8+Y!uJc6VQ!v>6YO8!tz$!z0@i2J4__x!#KT$J!xr'`!z7&!$/='f2!$//0!#6?$f1Q1YO3!zg&3O2!s=&3!s=$!sV/!{$/!s+$J!{-&Q5_f1p!$H;&AO5!{8H!#:U^!w&X!#:[%g01LmS6Z!s:$!#n&$bO2S6[Q1;O3!$m:$!sD%6[Q19!#;#'S6\!w^,\!~dH`!#Fe%!$88&!s8&1!s8,!~t6f~!~qI!#9v4!#:+11fQ!$HY$!$Gr$!$F{$!$FN3!$FA6MPg01NlS6]Q4pQ4sQ4y!$;B&4|O5S6^O1S6_!#T6?EQ!$FF3g01PDQ!sc%`!scC!$F32g01Qa!sc&a!scCx!tH5S>!sc&b!sc7!$El3TWQ6]!#m9+JO2!s3,M!s3+@Q1IO2!#qv%@!v=&!#kK%4~!#Uv%:O2Q1fQ!$@m16_!#8l$6_!$@'%!sD1`!sD&`!sD8b!sD&b!sD45=Q6a!sD&a!$@8%Q5C!#WW&!s$7eQ4`eg01UnS6c!$Og4PQ1WQ1PQ3l!#K5%dO2S6e!w;&!sT'Fp!#Qh$WO4!s;-Q4}Q6dO4S6f!{R'!s\0!t2'WO4S6g!s>-Q5j!s_&hO2!t446eO4!st%g01VIS6!sv4Q6d!#3F3!$y,P}!%'p4!%JU$37Q38O4S6j!~Z5!$>~&WO2!$tt&!tUg!#4i$3oQ3\!#H>/!tQ>6d!tQ,O7Q4_Q6gQ6hfNQ6cQ6h!x&1Q4}Q3l!x$1!$<@%lO2S6kQ3XO4!x09Q5j!sb$S6l!s</1P!s?&2S6m!se$S6nO2Q6f!sk&6!sh2Q3X!wxho!v>I!$$t$!wim!$zw/!tF?X!w^4lQ6nf!#ZN}5z!#Nz,eQ3o!#NrS5{!x>$h!vT$!#Nk^4uQ6m!#Nc'5!#<l$!xw'G!#Ww$!#N+&EQ6k!#N+6Q1fQ4`Q4aO2ei2K3X8!$Ix$Ki2L3X7!#6r$Lf1f0O2n21110!s#$12!s/&i2M3H4!$ER$M!sS$Mi2N3X6!tG%N!s`=!sY1O3X56!s3$O!sYKP3X4!v{%P!sY'0!sY:i2Q3W8!sS%Qi2R2_H!s2$R!t:BHi2S3W!t4&S!sY100!sY;T2W!vc%T!t3KU4X104!s4$Ui2V3X9!wo%Vi2W3X8!v}%Wi2X3X4!s[%Xi2Y3X3!#@j$Yi2Z3X2!sg%Zi2[3X1!sg%[i2\2X!sf%\i2]2X!se%]i2^2J!z'%^i2_2J!s>%_i2`3_H!$LD$`i2a3_H!uB%!$QG$Ri2b2L!sE%b!v$21!uN/012H!w\2!sF<!v6;!tS%!tL1c2L!sd%c!sd+0!t+H!tLTi2d2P!tR%di2e2P!xt%ei2f2P!sj%fi2g3H!yn&g!s+$Mi2h2!vQ&hi2i3jz!vL%ii2j3jz!s@%ji2k1!yf%ki2l2pv!s2$li2m2zf!s2$mi2n2z!un%ni2o1m!s1$oo").
Qed.

Lemma init_srepI0Z {jz0 jz1 : list byte} : forall (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) za zf hdr S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 S za zf 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m H [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m B [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  let D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitRstA.dsk_placeA D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_blocksA hdr L D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_apartA pv S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) D ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_shA m D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv (zjA jz0 jz1) D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA za zf hdr S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ0 HZ48 HZ88
    HC HL HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 D PL BLK APt SH.
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  destruct (init_zsrepZ m za zf pv S jz0 jz1 HZ0 HZ48 HZ88 P0 P8 PH) as (ZS & WZ).
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)) in W47.
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)) in P47.
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))) in H47.
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)) in B47.
  unfold blk_bytes, blk_ush in W47, P47, H47, B47. rewrite !arr_len_init in W47, P47, H47, B47.
  cbn [p_window p_prev p_head p_pending_buf] in WIH, W47, PIH, P47, HIH, H47, BIH, B47.
  unfold ZdInitRstA.srep_defA_atI0, ZdRepA.dsk_wrA, ZdInitRstA.dsk_invAI, ZdRepA.dsk_bytesA, ZdInitRstA.dsizesAI,
    DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  change Segs6a.s6a_segs with psegs.
  split; [exact ZS|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold ZRepA.gzh_addrA; reflexivity|].
  split; [exact (ZdInitRepA.init_scalarsIA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [exact (ZdInitRepA.init_arraysA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold ZdInitRstA.dsk_rangesAI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split; [cbn [p_window]; eapply ZdInitRepA.blk_bytes_cellsA; [exact HW | exact LW | exact EW | lia | lia]|].
  split; [cbn [p_prev]; eapply ZdInitRepA.blk_ush_cellsA; [exact HP | exact LP | exact EP | lia | lia]|].
  split; [cbn [p_head]; eapply ZdInitRepA.blk_ush_cellsA; [exact HH | exact LH | exact EH | lia | lia]|].
  split; [cbn [p_pending_buf]; eapply ZdInitRepA.blk_bytes_cellsA; [exact HB | exact LB | exact EB | lia | lia]|].
  split; [exact BLK|].
  split.
  { cbn [p_window p_prev p_head p_pending_buf p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  split.
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    split; [lia|]. split; [lia|]. split; [exact PL | reflexivity]. }
  exact SH.
Qed.
