(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZChecksum () := KReplay.lz_vm "##b<K47Corelib7Numbers7BinNums8positive02!sK=1Z02C56Stdlib6ZArith6BinInt1Z2ltI!s`+4Init5Logic3and00!s]<4lxorC!s_8iff!s]<;!s]#_nonnegK!sd19Datatypes4list01I!sFA0K4!t3&9micromega6VarMap1t!v,#!sD>1!sD@3I!sD?0!sD6=RingM!s4'7Formula!tq87Env!sT#5PExpr!tX8!sI22!vG<6option!uc85Tauto8G!tZ'9C!sJ<B!sJ&K!x=72eq01!sb6:Z!uf+=Z!sn$CheckerI!sl;0C!vu<4find!t3AC!t30_sound!y}<6eq_dec!z^9no!{X36Specif7sumbool!{]>3pow!{z>og!wQ7!y4:1!so<<!so#_lt_pow!}p=3max!sC<9!si%xor!#3CF!tY=>pow_pos!}j&!sN<:!sN#!~63!#473N!zi8!{V27!w}85proj!tv=:max_lub_lt!#4'=e!vs#trans!t2=2!sA8!yh#indK!#6%;1!#6`=e!}VF4!sJF8!ti88!ti%_r!shF7!#8t?!#6q,!sD60!{AD3Op203!#3o;5eKind!#7}<uni!#7}8!se%4ki!w-#K!sfA1!ttI5!{}G!#8W6!#4A,;!xW%Proof00!uN=!#3Z$K!sFA!u-J1!#6]75False!tR4!sC%4True!#5&>div!sC<7div!~^#!#44=ul!~2E5!sf<B!t/#le_upper_b!#7}@shiftr!sF<?!sF%_!u&%!#69>odd!|<F5c:9OSSVerify6!xV$s4zlibNcompress_r!u##trip_full_fuzzer3libAasan_ub!s+#agrees8ZlibSpec6zmodel9Z!#:k#sum<!#AL#!ur$3!u'=8!sL$0_r!#$d~!td-2xt!#$8~!t8-4POLY!#$:~!t:-3xtn!#$9~!t9-8xt_range!~Y<3nat0!#9g2!sE,7nat_!#61>!sf$0!t,A1!#%d~!ud/crc_step!#$>~!t>3fold!#JfA2!#FU8or!#&8~!tx09xtn!xw8!tY,2!#$Y~!tY-=!vS'_co!#A;3!vX,8!vX#_!#Hb-5Lists4!s+#2In!#8}<testbi!#Bb<6bits_!#?1D5Psatz02!sOK6K!#=AL!#6a<?!tl$above_!#IC$!#=J?2!tCN1!#:tAl!sF<4la!wO#!tX;andb!#;/<sub!#9G=tb_spec!se=ltb!#4';8Bool!y|#!#O@,4!s:#!s'$<!tf#_false!#Ep7!#>_14!tR<=!yi&_neg!#;B~!#=$0!tC'high!ti<;!x$%!vbA9!x,#!sIB!z5$inj'!#Ds<prod00!#%u~!#;k-adl!#$9~!t9-7adl_ra!#S\<3ad!#45+!sC&4ZdivAZplus_mod_idemp_l!sMI!#Dn<6modulo!|z<3fst!sC=sn!#:%=!x,$!#9g~!vr/5ABASE!|`=!v&#pos!#EH$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition POLY : Z := 3988292384.

(* [comment removed for export] *)
Definition xt (c : Z) : Z := Z.lxor (Z.shiftr c 1) (if Z.odd c then POLY else 0).

(* [comment removed for export] *)
Fixpoint xtn (n : nat) (c : Z) : Z :=
  match n with O => c | S k => xtn k (xt c) end.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma lxor_bound32 : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lxor a b < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##JYp'0h07__arithh14__x1h21Hh32H0h42H1h52H2h64__ffh78__varmaph85__with9!sZ#2h:1ah;1bh<1Eh=2Hah>1si001sh?6__sat1h@!s/%2hA1zhB3Ha0hC2HbhD3Hb0hE2HnhF2Hzi011ei021np;1p;2p;4p;7p;3p;5p;6p;8g0000j18T!s/#Uj1A!s/#13j20!s/$OR0j2X!s1$jj22!s/#2Hj2;!s/$aj2R!s/#3Fj1O!s/$fj1N!s/#4Fj2H!s/$dj1k!s/#5Bj4K!s/$`j1c!s/#6>j1\!s/$ij2=!s/#7Lj2B!s/$oj1V!s/#8Qj7U!s/#95j2T!s/$Wj2I!s/#:1j2S!s/$]j3D!s/#;7j3Q!s/$Vj4G!s/#<Hj2?!s/$hj19!s/#=AR1j2@!s1$aj2M!s/#>>j15!s/$\j4>!s/#?Gj3F!s/$mj2j!s/#@Jj4i!s/$mj1h!s/#ARj2g!s/#B:j3b!s/$^j1_!s/#C<j3]!s/$_j4J!s/#D:j5[!s/$^j5^!s/#ECj4Z!s/$^j6`!s/#F:j4a!s/$Uj2Y!s/#G1j7d!s/$Uj8e!s/#H9j6W!s/$Wj6f!s/#I;R2f0R3'Yp=1%83#8!s$#p=:!s2$p=P!sJ#YR4f1R5g00J7P3C>p=CP!s4$^R6g00K=R7P7!s/#]R8P3g00L=Fdp=4f3R9P6P7P7P8f2R:P5P3Gep=7AD432p=61023p=3P4!su$L]!t'%<P4P2P9P!sV$EWp=EP5!sm'P3Efp=L%15R;g00MDR<#8R=#:R>#8#P#:!s$-AR?,05'XR@P01253#1%1:RA/;;RB[%13RC,;;12:5#1[RD129:#1RE\B1R53P3n20010!s#$12!s-%0X;4X:4PD^;4^:4P3f4RDP9P0%19RB109?f5RF#1RG%1D';P5f6RH/0?RIP0f8RJ#1RK10J?f9RL#1RM/;KPHf:RN#1ROf;RP!sR#Q!uM#iRR#ORS%NRRRP41H4:RTP5%k4RUCK%c4RV%\4RW1=42RX1B4='C,4WRY%V7RZPW1B4<R[,CX!s;#\PZPW!v^+\PYFUC7C71TW8!wu#P:g00NURYg00O5R7'IR61S3:=DY7dAQ425R7CGRYb6b7b8X14X941;AB\;\;^14^9!u~#<RAf=R]PHP:O4b0W5W4!x'#O2!vd7W3X2G!sE6!s/&O3b2PE12D9R9#1!vt#P31?92%69R9%99'@P112FD#6!s5$12HFR9/0?P3!sH$103?REXA4!w]#HPI%3!wF#D10L?!s8#PPQPIPL%1]RQf>RG!s_#SPRPUPV1=4?R^,<!vT#P8P!uh&PIP3!uHGK!uH=f7RI/2HP3CEW<P3O1!u,#I4?%A=R=%A>R9'MR_=D4?P4P_12LJR`/03XA412JIRa/0_%5`/09[%5aRb/0910`_[!uE#IRc10I?Rd%3`PFP0PO10N?R`12PN#3PJ!uR#1H45RePVPWP4P[!xU#URfPXC>,4W,LWRg!y7$\PZ1<X[,4WC7RhC!|z$P:!yN#CGR7!xl+%6!~?#P<R6[Ri%3:\;[^14P312]APHPLO3b0!vA7!s:79Fa9Pb%5JRb%5IRa'jP9PJPIP0PcPdPM!uG#%1ARj10A?RkPQPN%1GRlf?Rm!|9#n!x$$!uP%!{L#\!u+$!zh,R\P;\C^14RCP3fAR;P:O2!x:CX3`X2M!x;=!tk&K!w4$jPkPjPNP\P!t0#@RCPH!t0#X5nX4l!t2]CiPbPaP91?J2%6JRa%9aRb!{_#%6LRM%9MRH%5N/09R\!{]#NRK%53!s5#dX:4!xt#P`%39RcPJ10]?Ro!vf#mPnPcP]%1;RpfBRq!{`19!{^4c!{^Ij!u==%52/09eRcPP!{b/K10P_!u$#A!{9%P!u/#r10A!{9#!u1%APJP0PQPo%3GPP!tu$4PUP5PTCK!x]$!zr%4%h<,B4R<P!{6-!s@#1CX<!uD#ZPhC7!s$#P8P7!#4p-R7%6:P6[%3D\B\B[\i!#4z$Ri!{1#CmRBPCPFPLPAP:O6!{9F!s/&9FP91g=9R:%3=%19%3_[[RC%1=!#;q#PYRhAb=95UW=R<%1_\h^=6R6!ya%10G_PNP0Pp10;?RG10q_PmfC#1RqfD!{X#h!{X,1<[^!uY$1=4=%_>5]4,<!}u%!{k1Y105_\E!{m#EP3fFP5!{k>!s/&X3nX2l!sF=b?b@PKeCJWB!xB#!sI$!sA%211101!s'#2b>1?I2%6IRI%9I!z|#Pa!~M#L/09P3PdX;4PcPN!y1#X<M!sn#10N_RMPr[PK\\!xz'P!xz,]PPP7PiP3PBPm!we&D!weQN9P:PCP<P!w:+]!w:&PG10;_PmPYP!vF#EPF!~%%hX4q!vHbMeCJXDH!vI?D[D^CZP?P3E`b2WF!sR?CabEXC@W=!#?v$o"). Qed.

Lemma xt_range : forall c, 0 <= c < 4294967296 -> 0 <= xt c < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##;hp'0h01Hh12H0h27__arithh34__ffh48__varmaph55__with64__x1h72H1h82Hah96__sat0h:!s/%1h;2H2h<2Hch=1bi001bh>1ch?1zp;1p;2p;3p;4p;5p;6p;7p;8g0000j12T!s/#Uj1;!s/#13j20!s/$OR0j26!s1#=aj2V!s/#Q5j2N!s/#3Fj1G!s/$fj1F!s/#4Fj2D!s/#5`j1C!s/#6>j1c!s/$ij28!s/#7Lj2_!s/$oj1Y!s/#95j2X!s/$Wj2W!s/#:1j2U!s/$]j3T!s/#;7j3S!s/$Vj4M!s/#ARj2L!s/#B:j3K!tL$dj1H!s8$^j1I!s/#C<j3J!s/#QRj4E!s/#R3j2?!s/#FUj29!s8$Pj3O!s/#S3j5P!s/#D^j5Q!sJ$:j4R!sA$_j27!s/#T?j3b!s/#H9j6B!s8$hj1a!s/#1jj2A!s/#@mj13!s/#UEj7`!s/$ij4^!s/#W]j1]!s/#X?j1\!s/#>\j4@!s/#G1j7[!s/$Uj8Z!s/#I;R1f0R2'9p=1%22#2p==!s-$#!s2$4!sJ#YR3f1R!s1#J7P2C@p=:P!s4$^R5g00K=R6P6!s/#]R7P2g00L=F[p=5f3R8P5P6P6P7f2R9P4P2GZp=>P3!sf$L]!st%<%12R:g00MDR;#2R<#2#=#4!s$0;R=,02R>'6R?P3%;<R<%;;R@'VRA,N4RBP?X?3R?%1B10B=P4PAP0%14RC104=RD%19P2%18REf4RF/0=RG!t?#iRH#GRI%FHRH1D34RJ%C3RK%c3RL1831RM1_3;RN':,5LRO%Y6RPPOC>1XL7RQP2P9g00NURRg00O5RS'W1U29=TRSdAS314CMRSb3b4b5X63PC\:^63P2f6RTP9O2b2W1W0!v5#O2n20010!s#$120!s/&L<@RU101<%1@RV101ARW[[RX%1<RYg00PYRZAK<@4UW8R[%1A\Z^8YRYP0PE108=RZPWP9f5R\#1R]10T=R^PIPH%H3R_PK183<%I;5J3R<,<M,5LPQP!t~&PWP!tnDb9b:RWCEPBP4P!w:%4PWPUPXP[P!tS$PZ1?AF,9FP9!tF#PJPKPLPOPPAO3<N,:N,5LC>!tD,X631?A4,94!vI'8!vG%X1^X0]!tYADPP0PCPD109=P2!t>,183=RJ,<!t;#RNPPPN!tA2PD\>!t<$PTP4!t<%GX0E!t<6!s/&DQCR174@R>!t@%PV!t>&!vs%@,:!vk2VP!s|?!u:&9b4@EB%1>10>='6%a9PRPR17F@PRP3!|h$YiRRP1n!sa'!s`$'ARF#110F='6P2178@R8PRP4!{f#8!xt#%3;#3#2#3!s+23!|v$!s+#4!s4$!s2';R;!sv#;='6RFP417\@#117T@/0=P0f7R0!sE#0=PFPTf9#1f:!s?#!uu&PL!~Q'183;R;!v%%1<;J,5LF`!v2-F!yw$;W7!w-=!z=:!s/'91R10R='6eC^P3P8P?P41A81%]8EBn011!vC&100b=b7%\4R4!u1#4!sY#W<X>3o"). Qed.

Lemma xtn_range : forall n c, 0 <= c < 4294967296 -> 0 <= xtn n c < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##&Eh01ch11nh22Hch32IHp;2p;1p;4g00FUj23Tg000Uj19!s/#13j21!s/$Oj24!s/#[Uj25!s/#X?j1:!s/#]@j28!s/#_0j17!s/$Oj46!sn$0j12Tf0R0#2!s$%p=0g00`0R1g00IYR2!s,#;R3/3!s>#MD#0!s$29R4,10'4R5f2R6f1R7'5R8,331184'4[]0R8X11P!s}$O/57R9!sC$94'4eX25X02P6%:71870O2f3#7!sJ#7!sJ$7!sJ,X3!sl%C6W1o"). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition crc_step (c b : Z) : Z := xtn 8 (Z.lxor c b).

Definition crc_fold (c : Z) (bs : list Z) : Z := fold_left crc_step bs c.

(* [comment removed for export] *)
Definition MASK32 : Z := 4294967295.
Definition crc32_model (init : Z) (bs : list Z) : Z :=
  Z.lxor (crc_fold (Z.lxor init MASK32) bs) MASK32.

(* [comment removed for export] *)
Lemma crc_fold_cons : forall c b bs, crc_fold c (b :: bs) = crc_fold (crc_step c b) bs.
Proof.
ltac2:(KReplay.run1 (kr_t_ZChecksum ()) [] "h01bh12bsh21cp;1p;2g003fj13Tg00`nj22Tg00b^j20Tg009Wj21Tg00IYR0%30f2f1'2f0'0,10W1X00W2o"). Qed.
(* [comment removed for export] *)

Lemma crc_fold_range : forall bs c, 0 <= c < 4294967296 ->
  (forall b, In b bs -> 0 <= b < 256) -> 0 <= crc_fold c bs < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##4Ph01bh12bsh21ch32Hbh42Hch54__x1h61Hh72H0h82H1h92H2h:3Hb0h;2Hxh<2IHh=7__arithh>4__ffh?8__varmaph@5__withA1xhB1zp;1p;2p;3p;4p;7p;6p;5p;8g003fj1@Tg000Uj1=!s/#13j20!s/$OR0j24!s1#b^j29!s/#3Fj1>!s/#dNj3E!s/#`nj2D!s/#_0j12!s^$jj2A!s/#:]j3;!s/#9Wj2?!s\$nj3W!s/#4Fj2V!s/#5`j1U!s/#6>j1T!s/#7Lj2O!s8$ij28!s/#>\j47!sA$oj1H!s/#UEj7G!t$$5j2F!t:$1j2I!s/#;7j3J!s/$Vj4K!sS$ij4L!s/#eHj3C!s/#g9j3M!s/$Sj3N!s/#H9j6B!s/#iHj5P!s/#FUj2Q!s/#00j16!sA$jj3R!s/#G1j7S!s/$Uj8X!s/#I;R1f0R2'Qp=1%62#6!s$#p=3!sB#YR3f1R4;R2p=5P4g00J^R5g00K=R6P6!s/#]R7P2g00L=FSp=:f3R8P5P6P6P7f2R9P4P2GXp=<%@3R:P3%1!sS#MDR;#3#3R<!s+#!s$+=R=,02'4R>1528%14R?%=<R<,04'4R@[^031998RA#110A='4[[^23RAX1:%>3,52P!sJ$P4W3X4>X23f5RBf4RC5E3RD!sF,31D9BR@/9CP>XB3P8P@!x}#O#2!s$11A9BP9PB!u;#PBA;3BB15BC1?3B3WO2%1B10B<'4P0f6R8!tc#8<f7RE#1RF10E=RG'4P2f8#1f9RH/0<P0PFPGf;RG!sS#G='4P8%1Hf:/0=!v5#iRH#>%@H1V34%U3%T3RHP31O3;R;!w&#]RG183<C7,:H%H6RFP!sE#831!w`#7P;!s?$R!t3#H!wK'P0P3P;P!s^#=!sE$FGC<C<1FH7P2P9g00NURHg00O5R7'?1I29=;H7dAJ314CKb>b?b@X53102<%19109='4\?[^53P2f?PBP8O3b=W9W8!vE#O2n20010!s#$12!s/&W7W6!sD=b:CL3C%1@10@='4e152!w=#4A;3E41548;M2O2W;XA3O!xo#DAN9BCEB!xT'X<!xp#X03P2DPW1o"). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma testbit_high : forall v n m, 0 <= v < 2 ^ n -> 0 <= n <= m ->
  Z.testbit v m = false.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##<Ep'0h04__x1h12Hah27__arithh34__ffh46__sat1h5!s/%2h68__varmaph75__with8!sh#2h91Hh:2H0h;!s6#3h<!s,#4h=1vh>1Eh?2H1h@2HmhA2HvhB3Hv0hC1mhD1ni001nhE1si01!s'#21ep;1p;2p;3p;6p;4p;7p;8g0000j1cT!s/#Uj1S!s/#=aj22!s/#13j20!s/$OR0j2A!s1#FUj2<!s/#<Hj2R!s/$hj1=!s^$AR1j2L!s1#jAj2C!s/#:]j3;!s8$bj1b!s/#H9j6`!s/#ARj2H!s/#B:j3F!s/#3Fj1X!s/$fj1W!s/#4Fj2?!s/#5`j1V!s/#6>j1U!s/$ij2Q!s/#7Lj2:!s/$oj1P!s/#95j2O!s/$Wj2N!tU$1j2M!s/#;7j3K!s/$Vj4D!s/#>>j17!s/$\j48!s/#?Gj3J!tL$dj1T!tL$Bj4@!s/#C_j4a!s/#_0j16!s/#kBj2B!s/$kj3I!s/#lTj2_!s/#dNj3]!s/#@mj1G!s/#UEj7[!s/#m@j4\!s/#G1j7Z!s/$Uj8Y!s/#HWj6^!s/#I;R2f0R3'<p=1!s6#YR4?;32p=5P4f1R5g00J7P3C8p=9P!s4$^R6g00K=R7P7!s/#]R8P3g00L=FZp=3f3R9P6P7P7P8f2R:P5P3GYp=4P5!s='P3E^p=EP4!sw$L]!t,%>%1:R;g00MDR<#cR=#SR>/25,0:'A1<:5,A;f4R;/R2%5;R?%=?'LP1f5R1#5!s5$g00NUR?f6R@/C!sp#miRA3;P3%5@RBP4P21C3@=;?AX=4%b1f7RAP3E`W>P3O1%=BPAP11H>@RB102>RC%1Af8RD,2>RE,02[[RF%1>RGg00PYRHf9RI=F>5UW1RJ12>IRK#1\H^1GRLP0%1IRM10IEREf:RN#1ROP@f;RP#1RQf<RR12>P'0RS!ui#iRT#XRU%WTRV1?45RW%V4RX%U4RY1Q42RZ1:4<R['9,3YR\%P7R]P\C41OY8R^P3P:g00O5R_,N?R`1M3:=;?_dAK425R_CDR?b3b6b7X04%13%15Ra[^04P3f>RbP:O2b2W:W9!ws#O2n20010!s#$12!s-%0b4b512>@,0A%7D/0A[%7A/0@Rc12>A,0D[PBPFPJPLP0PMPE102NP@PUPVPWPXPYP4P[!tq#URWPZC8,3Y,EYP]PYP\P]1>Z[,3YC4C4P!uC$P`P_CD!u%,5!yw#P<R_[102:\!u2&PRP1P:O3b!u$<9JA@!tf3NKRE!th&41?4:R@P5%T4RMC@!tw#1:4=RL,>!t_#RJP]PJ!tc$!v^,X841035105:!tU#^8!vd#=RF,2>PbP5!t]#X:SX9Q!vkACaPc1H>A%1D102K[\CAF>N5VHX1G12>N!y`&P0POPE%7P/0IPA%1!yL#R,0Fg00`ORR#6#6R>!s+##6,B41B4>1B4R5I45I4g00nI'_=]T!uc$P@P5!ui$;P9PMC@!uf%%G=,:4R=!uh%!wX$4%G<!s:#<P!wr3Y!}y'19Z=,3Y19=L,3YF[!sD#19Z<!si%J!x8#!x<&!vW0X;4X<!v]#9%59P_[%11R_1<19'A10;1\_[[!vr&^;4^<!xR#bf?RbPF%7bPAPDPPP:O8b2W?W:!v~61!v~,b9C\WB!~7#!sH$1!sK$2!s,#211100bEW@WAXC4XD4X=4o"). Qed.

Lemma land_shiftl_disj : forall x y k, 0 <= x < 2 ^ k -> 0 <= k -> 0 <= y ->
  Z.land x (Z.shiftl y k) = 0.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##;:p'0h06__sat1h14__x1h21bi001bh32Hah4!s;#2h51ah61Hh72H0h87__arithh94__ffh:!si%0h;8__varmaph<5__with=3Hgeh>2Hkh?3Hlth@2HmhA2HxhB2HyhC2b0hD1khE1mhF1xhG1yp;1p;2p;3p;4p;7p;5p;6p;8g0000j1aT!s/#Uj1P!s/#=aj23!s/#13j20!s/$OR0j2=!s1#o5j2<!s/$Uj2A!s/#jAj22Tg0103j25!s8#:]j37!s8$Qj26!s/$nj2`!sA#FUj24!s8#1Pj2F!s/$mR1j3X!s1#2Qj1V!sL#ARj2E!s/#B:j3D!s/#3Fj1U!s/$fj1T!s/#4Fj2B!s/$dj1O!s/#5Bj4N!s/$`j1M!s/#6>j1L!s/#7Lj2@!s/#>\j49!s8$oj1K!tC#31j3J!sS$ij2I!s/#95j2H!s/$Wj2C!s/#:1j2Q!s/#;7j3G!s/$Vj4R!se$Tj3S!s8#UEj7_!s8#4;j5^!s/#5oj4]!sA#H9j6>!s/#jbj1\!sA#6Tj3Y!s/#77j3Z!sA#G1j7[!s/$Uj8W!s/#I;R2f0R3'4p=1g00NUR4g00miR5773p=;f1R6g00J^R7g00K=R8P!x?#K]R9P3g00L=F[p=:f3R:P7P8P8P9f2R;P6P3GWp=8P4P5P:P!s7$E>p=?!tC#YR<%1;R=g00MDR>#aR?#PR@/33,0;'=%16RA%1:f5RBf4RC/<:'A%13RDP4f7RE/26f6RF/<BRG/26RH'5122;9743X24f8RI/2;RJ1<EF/2;'5=!s?%P4166B,2F15J3#;X241`6B106B14B61F6B3X1F;FP4P110:E14E:f;R1/2BRJf:RKf9RL,6BRM'2RN'5#;P610CIf<RO/2F/5!s{%%VJPN1E@LRN102@RP%1K13@1RQ,02[[RR%1@RSg00PYRTAD@O6UW3RU13@ORV#1\T^3SRWP0f=RX#1RY10XQRQ16IO/02PKf?RZ#1R[f@R\f>R],3@'0R^PFP3P]O2X5PR]13@\,02^5PR\!w&#iR_#UR`%T_R_P<1B<;P6%O<CNRa%M<Rb%L<RcP<1@<>R>!xC#]Rd1@<?R?C9,:c%K8ReP<AJ<>?Pd1I<2Rd!s?$C81Hc9RfP3P;g00O5Rg,C41Q3;=74gdAG<26CRRgb9b;b<X1<X4<1036166;/02[^1<^4<P3fARhPXPIO3b8b0W7W6!yE#O2n20010!s#$12!s-%0b:b09SKMC?W?P3O114IC16FK,21,!wH&1C45PJP1PLPBPIPNPRPUPWP0PYPQ%1O14OI'=PKP]P\P`P_PaPbPcP<P!uq#J7RaP!um%R?Pe!s>$dPaP>!s9%>!s9$!{O&P>P?F_C8C8PfP!u[143614;:,==\A!u]+PXPhPIPZO4!u]#X7^X6[!u_AD^C?W=!u]#!sH#2!sI&!s0#!s1#!s'$bCb2PHPFPBP61E@B%1F13@ERB!z+#\PAD@I6VTX3S13@I!yu&P0%1L10LB%1CPF%1113@K,0O!y[$K!y[$102V^5P!v>#1B<6!v@$!us#>!uc2PA\D^1!uS#LPIO2!x-IC]E>1226%\6C?1AE!}|#AYEG6E>W@XE<7Z2WBW>WAXD<XG<WFo"). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

Definition ABASE : Z := 65521.
Definition NMAX : Z := 5552.

(* [comment removed for export] *)
Fixpoint adl (bs : list Z) (s1 s2 : Z) : Z * Z :=
  match bs with
  | [] => (s1, s2)
  | b :: r => let s1' := (s1 + b) mod ABASE in
              adl r s1' ((s2 + s1') mod ABASE)
  end.

(* [comment removed for export] *)
Fixpoint adl_raw (bs : list Z) (s1 s2 : Z) : Z * Z :=
  match bs with
  | [] => (s1, s2)
  | b :: r => let s1' := s1 + b in adl_raw r s1' (s2 + s1')
  end.

Definition adler32_model (init : Z) (bs : list Z) : Z :=
  let s1 := Z.land init 65535 in
  let s2 := Z.land (Z.shiftr init 16) 65535 in
  let (a, b) := adl bs (s1 mod ABASE) (s2 mod ABASE) in
  Z.lxor (Z.shiftl b 16) a.

(* [comment removed for export] *)
Lemma adl_raw_mod : forall bs s1 s2,
  adl bs (s1 mod ABASE) (s2 mod ABASE)
  = (fst (adl_raw bs s1 s2) mod ABASE, snd (adl_raw bs s1 s2) mod ABASE).
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##-gh01zh12bsh22s1h32s2h41Hh52IHh61bp;1p;2p;3p;6p;5p;4g003fj1FTg017Zj2E!s/#8:j35!s/#9ej36Tg00:]j31!s/#9Wj29!s/#3Fj1>!sJ#;Tj24!s/#<1j3=!sA#H9j6:!s8$Xj3D!s8#E^j6<!s/#dNj3C!s/#iHj5B!sJ#=?j2;!s/$_j3@!s/#><j3A!s/$Yj4?Tf0R0g01?9R1';p=0g00IYR2?@20p=8AA2!s-#7P2P2f1R3P0C?p=31430/;1p=2%F2R4P21E22R5f2R6%03R7%00R835A6630R9#8#0%79#0'331^32^22R9X141378,95%>2R:?578A6:30R:!sU%:!sU#515eX32X2!tM#4R:,23R;f5R<,46R=#0R>=120X02192;127:R?A=3:1E:A12;?P2P>%06R?/2095<0f!sd#6R@'4RA146AR656<RB!t?%B!t?&X02P2123>RB!sb#C!t0&RD!s<$=REPD192EPBAD=31E:127>R=A=3>!tE%E=P2PCf7,4:RC#0=5@014;C96@CRC!t9%C!t9-:PAP6O2%0A,2?P0E<b412?<!s0%AC2:;R;!v;%;30R;!sg%;!v;1X5!vm#X62P0DBW1o"). Qed.

(* [comment removed for export] *)
Lemma adl_canon : forall bs s1 s2,
  0 <= s1 < ABASE -> 0 <= s2 < ABASE ->
  0 <= fst (adl bs s1 s2) < ABASE /\ 0 <= snd (adl bs s1 s2) < ABASE.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##1Eh02H1h12H2h22bsh32s1h42s2h51Hh62H0h72IHh87__arithh94__ffh:8__varmaph;5__with<1bp;1p;3p;2p;4p;7p;5g003fj1ATg018:j38Tg001OR0j21!s1#F:j4I!s/#3Fj1<!sL#;Tj2?!s/#=?j2@!sA#@mj15!s/#00j1:!s/$Uj1R!sp$3j24!s/#4dj1Q!s/#5`j1P!s/#6>j1O!s/$ij2>!s/#>\j4N!s/#G1j7M!s/#95j2L!s/$Wj2K!s/#:1j2H!s/$]j3F!s/#;7j3G!s/$Vj4E!tg#@fj3=!s8#dNj3J!s/#iHj5D!s/#FUj2;!u3$_j3C!s/#><j3B!sA#I;R1f1R2';f0R3g01?9R4'4'1p=0!sE#YR5?C53p=7AB5!s-#91;13p=61434p=3%53#5p=2%A5R6P51022R7f4R8f3R9f2R:38R;#7R</0<%9;R;/0;'1\7[^45^35R;X261099%6:R<%3:R='1P2P3CI%<5?89:R>#7R?/0?%9>R>/0>'1eX17X07X45X35P8f6R>,?9R?/@4R@1?:@R@/@4P0P<P=g00MD#5#2!s$+:!s$$5#RR=,41R<P3%68f5R8#3P0f7R0#6%3!sb#8f9#6f:#3!sj#iR0#<%A0%Q5%P5%O5R!v=#J^g00K=RAPA!s/#]RAP51>51g00L]1>5=CN!s1#=FM1L0AP3P:g00NUR!sT#!si#'K1H3:=FA0dAG512CEb9b:b;P<P3b8W1W0!v&#O2n20010!s#$12!s-%0W6W5!sD=1414eR19=?4A=@41O4AJ5>8!vp$:#7R9/09%!s2#/0:!vp2X7!w[#X<5P3DDW2o"). Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition AMAGIC : Z := 983265 * 4294967296 + 221234637.

Definition mulhu (x y : Z) : Z := (x * y) / 18446744073709551616.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
