(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZChecksum () := KReplay.lz_vm "##[[K47Corelib7Numbers7BinNums8positive02!sK=1Z02C56Stdlib6ZArith6BinInt1Z2ltI!s`+4Init5Logic3and00!s]<4lxorC!s_8iff!s]<;lxor_nonnegK!sd19Datatypes4list01I!sFA0K4!t3&9micromega6VarMap1t02!sD@1!sD@3I!sD?0!sD6=RingM!s4'7Formula!tq87EnvRing5PExpr!tX8!sI22!vG<6option!uc85Tauto8G!tZ'9C!sJ<B!sJ&K!x=72eq01!sb6:Z!uf+=Z!sn$CheckerI!sl;0C!vu<4find!t3AC!t30_sound!y}<6eq_dec!z^9no!{X36Specif7sumbool!{]>3pow!{z>og!wQ7!y4:1!so<<log2_lt_pow!}p=3max!sC<9!si%xor!#3CF!tY=>pow_pos!}j&!sN<:pow!~64!t?31N!zi8!{V27!w}85proj!tv=:max_lub_lt!#4'=e_lt_trans!t2=2!sA86eq_indK!#6%;!ti=2le!}VF4!sJF8!ti88!ti%_r!shF7!#8t?!#6q,!sD60!{AD3Op203!#3o;5eKind!#7}<uni!#7}8!se%4kind01K!sfA1!ttI5!{}G!#8W6!#4A,;!xW%Proof00!uN=!#3Z$K!sFA!u-J1!#6]75False!tR4!sC%4True!#5&>div!sC<7div_pos!sd=mul!~2E5!sf<Bdiv_le_upper_b!#7}@shiftr!sF<?!sF%_!u&%!#69>odd!|<F5c6ARocqVerifyHarness?AgentSubmission4spec6zmodel9ZChecksum<lxo!uE&3!tV=8!sL$0_r!t7]2xt!sc]4POLY!se]3xtn!sd]8xt_range!|$<3nat0!#762!sE,7nat_!#3X>!sf$0!t,A1!u7^crc_step!sibfold!#G3A2!#Bz8or!u6_9xtn!wH8!t+,2!t+]=!uQ'_co!#<^3!uV,8lis!x4$!#9,'5Lists4List2In!|J<7testbi!#>,<6bits_!#:TD5Psatz02!sOK6K!#8dL!~Y=?!tl$above_!#Df$!#8m?2!tCN1!#6?Al!#F@=and!wq<4andb!sb<3su!sC=8ltb_spec!se=ltb!~#<8BoolSpec!#Jc,4Bool!s'$<andb_false!#A;7!#:&14!tR<=!yi&_neg!#7:^<!sn'high!t<<;!wS%!v5A9land!sIB!y`$inj'!v^<4prod00!uH]3adl!sd]7adl_ra!#MP<3ad!~^,!sC&4ZdivAZplus_mod_idemp_l!sMI!#>b<6modulo!{K<3fst!sC=sn!#7P=!w'$!#76]5ABASE!z\=mod_pos!#?<$".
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
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##JYp'0h07__arithh14__x1h21Hh32H0h42H1h52H2h64__ffh78__varmaph85__with94__x2h:1ah;1bh<1Eh=2Hah>1si001sh?6__sat1h@!s/%2hA1zhB3Ha0hC2HbhD3Hb0hE2HnhF2Hzi011ei021np;1p;2p;4p;7p;3p;5p;6p;8g0000j18Tg000Uj1ATg0013j20!s/$OR0j2X!s1$jj22Tg002Hj2;!s/$aj2RTg003Fj1O!s/$fj1NTg004Fj2H!s/$dj1kTg005Bj4K!s/$`j1cTg006>j1\!s/$ij2=Tg007Lj2B!s/$oj1VTg008Qj7UTg0095j2T!s/$Wj2ITg00:1j2S!s/$]j3DTg00;7j3Q!s/$Vj4GTg00<Hj2?!s/$hj19Tg00=AR1j2@!s1$aj2MTg00>>j15!s/$\j4>Tg00?Gj3F!s/$mj2jTg00@Jj4i!s/$mj1hTg00ARj2gTg00B:j3b!s/$^j1_Tg00C<j3]!s/$_j4JTg00D:j5[!s/$^j5^Tg00ECj4Z!s/$^j6`Tg00F:j4a!s/$Uj2YTg00G1j7d!s/$Uj8eTg00H9j6W!s/$Wj6fTg00I;R2f0R3'Yp=1%83#8#8#8p=:!s2$p=Pg00IYR4f1R5g00J7P3C>p=CP!s4$^R6g00K=R7P7g00K]R8P3g00L=Fdp=4f3R9P6P7P7P8f2R:P5P3Gep=7AD432p=61023p=3P4!su$L]!t'%<P4P2P9P!sV$EWp=EP5!sm'P3Efp=L%15R;g00MDR<#8R=#:R>#8#P#:!s$-AR?,05'XR@P01253#1%1:RA/;;RB[%13RC,;;12:5#1[RD129:#1RE\B1R53P3n20010!s#$12!s-%0X;4X:4PD^;4^:4P3f4RDP9P0%19RB109?f5RF#1RG%1D';P5f6RH/0?RIP0f8RJ#1RK10J?f9RL#1RM/;KPHf:RN#1ROf;RP/0?RQg00MiRR#ORS%NRRRP41H4:RTP5%k4RUCK%c4RV%\4RW1=42RX1B4='C,4WRY%V7RZPW1B4<R[,CX,4WR\PZPW!v^+\PYFUC7C71TW8R8P3P:g00NURYg00O5R7'IR61S3:=DY7dAQ425R7CGRYb6b7b8X14X941;AB\;\;^14^94P3f<RAf=R]PHP:O4b0W5W4P5P3O2!vd7W3X2G!sE6!s/&O3b2PE12D9R9#1109?P31?92%69R9%99'@P112FD#6!s5$12HFR9/0?P3!sH$103?REXA4P0%1HPI%3?RIPD10L?P0%1PPQPIPL%1]RQf>RG/0?PSPRPUPV1=4?R^,<X,4WP8P!uh&PIP3!uHGK!uH=f7RI/2HP3CEW<P3O1%991I4?%A=R=%A>R9'MR_=D4?P4P_12LJR`/03XA412JIRa/0_%5`/09[%5aRb/0910`_[P0%1IRc10I?Rd%3`PFP0PO10N?R`12PN#3PJPSPR1H45RePVPWP4P[g00OURfPXC>,4W,LWRg!y7$\PZ1<X[,4WC7RhC!|z$P:P6P7CGR7!xl+%63g00P<R6[Ri%3:\;[^14P312]APHPLO3b0!vA7!s:79Fa9Pb%5JRb%5IRa'jP9PJPIP0PcPdPMPFP0%1ARj10A?RkPQPN%1GRlf?Rm/0?Rn!x$$!uP%\PZP\!u+$!zh,R\P;\C^14RCP3fAR;P:O2!x:CX3`X2M!x;=!tk&K!w4$jPkPjPNP\PCP3f@RCPHO2b0X5nX4l!t2]CiPbPaP91?J2%6JRa%9aRb'@P1%6LRM%9MRH%5N/09R\P3%6NRK%53/09RdX:4P0POP`%39RcPJ10]?RoP0%1mPnPcP]%1;RpfBRq!{`19!{^4c!{^Ij!u==%52/09eRcPP!{b/K10P_RK%5A!{9%P/09Rr10A_[!u1'APJP0PQPo%3GPP!tu$4PUP5PTCK!x]$!zr%4%h<,B4R<P!{6-PZPW1CX<,4WPZPhC7C7!y-$!{&,X94R7%6:P6[%3D\B\B[\i!#4z$RiP312CmRBPCPFPLPAP:O6!{9F!s/&9FP91g=9R:%3=%19%3_[[RC%1=R6g00PYRhAb=95UW=R<%1_\h^=6R6!ya%10G_PNP0Pp10;?RG10q_PmfC#1RqfD/0?Rh!{X,1<[^!uY$1=4=%_>5]4,<!}u%!{k1Y105_\E^14REP3fFP5!{k>!s/&X3nX2l!sF=b?b@PKeCJWBP3O1!sI$!sA%21110111102b>1?I2%6IRI%9I'@P1PaPb%5L/09P3PdX;4PcPNP3CEX<MP3O110N_RMPr[PK\\!xz'P!xz,]PPP7PiP3PBPm!we&D!weQN9P:PCP<P!w:+]!w:&PG10;_PmPYPEP3fEPF!~%%hX4q!vHbMeCJXDH!vI?D[D^CZP?P3E`b2WF!sR?CabEXC@W=!#?v$o"). Qed.

Lemma xt_range : forall c, 0 <= c < 4294967296 -> 0 <= xt c < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##;hp'0h01Hh12H0h27__arithh34__ffh48__varmaph55__with64__x1h72H1h82Hah96__sat0h:!s/%1h;2H2h<2Hch=1bi001bh>1ch?1zp;1p;2p;3p;4p;5p;6p;7p;8g0000j12Tg000Uj1;Tg0013j20!s/$OR0j26Tg00=aj2VTg00Q5j2NTg003Fj1G!s/$fj1FTg004Fj2DTg005`j1CTg006>j1c!s/$ij28Tg007Lj2_!s/$oj1YTg0095j2X!s/$Wj2WTg00:1j2U!s/$]j3TTg00;7j3S!s/$Vj4MTg00ARj2LTg00B:j3K!tL$dj1H!s8$^j1ITg00C<j3J!u&$Rj4ETg00R3j2?Tg00FUj29!s8$Pj3OTg00S3j5PTg00D^j5Q!sJ$:j4R!sA$_j27Tg00T?j3bTg00H9j6B!s8$hj1a!vI$jj2ATg00@mj13Tg00UEj7`!s/$ij4^Tg00W0j1]!s/$Rj1\Tg00>\j4@Tg00G1j7[!s/$Uj8ZTg00I;R1f0R2'9p=1%22#2p==!s-$#!s2$4g00IYR3f1R4g00J7P2C@p=:P!s4$^R5g00K=R6P6g00K]R7P2g00L=F[p=5f3R8P5P6P6P7f2R9P4P2GZp=>P3!sf$L]!st%<%12R:g00MDR;#2R<#2#=#4!s$0;R=,02R>'6R?P3%;<R<%;;R@'VRA,N4RBP?X?3R?%1B10B=P4PAP0%14RC104=RD%19P2%18REf4RF/0=RGg00MiRH#GRI%FHRH1D34RJ%C3RK%c3RL1831RM1_3;RN':,5LRO%Y6RPPOC>1XL7RQP2P9g00NURRg00O5RS'W1U29=TRSdAS314CMRSb3b4b5X63PC\:^63P2f6RTP9O2b2W1W0P4P2O2n20010!s#$12!s-%01L<@RU101<%1@RV101ARW[[RX%1<RYg00PYRZAK<@4UW8R[%1A\Z^8YRYP0PE108=RZPWP9f5R\#1R]10T=R^PIPH%H3R_PK183<%I;5J3R<,<M,5LPQP!t~&PWP!tnDb9b:RWCEPBP4P!w:%4PWPUPXP[P!tS$PZ1?AF,9FP9PIPHPJPKPLPOPPAO3<N,:N,5LC>!tD,X631?A4,94!vI'8!vG%X1^X0]!tYADPP0PCPD109=P2!t>,183=RJ,<N,5LRNPPPN!tA2PD\>!t<$PTP4!t<%GX0E!t<6!s/&DQCR174@R>!t@%PV!t>&!vs%@,:!vk2VP!s|?!u:&9b4@EB%1>10>='6%a9PRPR17F@PRP3!|h$XORRP1n!sa'!s`$'ARF#110F='6P2178@R8PRP4P0%18108=%3;#3#2#3!s+23!|v$3#2#4!s4$!s2';R;#110;='6RFP417\@#117T@/0=P0f7R0#1100=PFPTf9#1f:/0=!uu'PL!~Q'183;R;!v%%1<;J,5LF`!v2-F!yw$;W7!w-=!z=:!s/'91R10R='6eC^P3P8P?P41A81%]8EBn01!sN%20100b=b7%\4R4#1104='6eW<X>3o"). Qed.

Lemma xtn_range : forall n c, 0 <= c < 4294967296 -> 0 <= xtn n c < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##&Eh01ch11nh22Hch32IHp;2p;1p;4g00FUj23Tg000Uj19Tg0013j21!s/$Oj24Tg00YNj25Tg00WRj1:Tg00ZLj28Tg00[Oj17!s/$nj46!sn$0j12Tf0R0#2!s$%p=0g00\OR1g00IYR2g00I;R3/30g00MD#0!s$29R4,10'4R5f2R6f1R7'5R8,331184'4[]0R8X11P!s}$n/57R9!sC$94'4eX25X02P6%:71870O2f3#7/57R7!sJ$7!sJ,X3!sl%C6W1o"). Qed.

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
ltac2:(KReplay.run1 (kr_t_ZChecksum ()) [] "h01bh12bsh21cp;1p;2g003fj13Tg00]Mj22Tg00^Pj20Tg009Wj21Tg00IYR0%30f2f1'2f0'0,10W1X00W2o"). Qed.
(* [comment removed for export] *)

Lemma crc_fold_range : forall bs c, 0 <= c < 4294967296 ->
  (forall b, In b bs -> 0 <= b < 256) -> 0 <= crc_fold c bs < 4294967296.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##4Ph01bh12bsh21ch32Hbh42Hch54__x1h61Hh72H0h82H1h92H2h:3Hb0h;2Hxh<2IHh=7__arithh>4__ffh?8__varmaph@5__withA1xhB1zp;1p;2p;3p;4p;7p;6p;5p;8g003fj1@Tg000Uj1=Tg0013j20!s/$OR0j24Tg00^Pj29Tg003Fj1>Tg00_Sj3ETg00]Mj2DTg00[Oj12!s^$jj2ATg00:]j3;Tg009Wj2?Tg00`3j3WTg004Fj2VTg005`j1UTg006>j1TTg007Lj2O!s8$ij28Tg00>\j47!sA$oj1HTg00UEj7G!t$$5j2F!t:$1j2ITg00;7j3J!s/$Vj4K!sS$ij4L!tL$Mj3CTg00aQj3M!s/$kj3NTg00H9j6BTg00c3j5PTg00FUj2Q!v7$0j16!sA$Uj3RTg00G1j7S!s/$Uj8XTg00I;R1f0R2'Qp=1%62#6#6#6p=3g00IYR3f1R4;R2p=5P4g00J^R5g00K=R6P6g00K]R7P2g00L=FSp=:f3R8P5P6P6P7f2R9P4P2GXp=<%@3R:P3%12g00MDR;#3#3R<#3!s$-=R=,02'4R>1528%14R?%=<R<,04'4R@[^031998RA#110A='4[[^23RAX1:%>3,52P!sJ$P4W3X4>X23f5RBf4RC5E3RD!sF,31D9BR@/9CP>XB3P8P@g00\n#2!s$11A9BP9PBP4P2PBA;3BB15BC1?3B3WO2%1B10B<'4P0f6R8#1108<f7RE#1RF10E=RG'4P2f8#1f9RH/0<P0PFPGf;RG#110G='4P8%1Hf:/0=g00MiRH#>%@H1V34%U3%T3RHP31O3;R;g00L]RG183<C7,:H%H6RFPHP31831g00J7P;!s?$R0PFPH!wK'P0P3P;PG183=!sE$FGC<C<1FH7P2P9g00NURHg00O5R7'?1I29=;H7dAJ314CKb>b?b@X53102<%19109='4\?[^53P2f?PBP8O3b=W9W8P4P2O2n20010!s#$12!s/&W7W6!sD=b:CL3C%1@10@='4e152BP9P4A;3E41548;M2O2W;XA3O3199DAN9BCEB!xT'X<AX1:X03P2DPW1o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##<Ep'0h04__x1h12Hah27__arithh34__ffh46__sat1h5!s/%2h68__varmaph75__with84__x2h91Hh:2H0h;4__x3h<4__x4h=1vh>1Eh?2H1h@2HmhA2HvhB3Hv0hC1mhD1ni001nhE1si011si021ep;1p;2p;3p;6p;4p;7p;8g0000j1cTg000Uj1STg00=aj22Tg0013j20!s/$OR0j2ATg00FUj2<Tg00<Hj2R!s/$hj1=!s^$AR1j2LTg00clj2CTg00:]j3;Tg00dMj1bTg00H9j6`Tg00ARj2HTg00B:j3FTg003Fj1X!s/$fj1WTg004Fj2?Tg005`j1VTg006>j1U!s/$ij2QTg007Lj2:!s/$oj1PTg0095j2O!s/$Wj2N!tU$1j2MTg00;7j3K!s/$Vj4DTg00>>j17!s/$\j48Tg00?Gj3J!tL$dj1T!tL$Bj4@Tg00C_j4aTg00[Oj16!uN$mj2BTg00eVj3ITg00f?j2_Tg00_Sj3]Tg00@mj1GTg00UEj7[!sJ$kj4\Tg00G1j7Z!s/$Uj8Y!v>$Wj6^Tg00I;R2f0R3'<p=1g00IYR4?;32p=5P4f1R5g00J7P3C8p=9P!s4$^R6g00K=R7P7g00K]R8P3g00L=FZp=3f3R9P6P7P7P8f2R:P5P3GYp=4P5!s='P3E^p=EP4!sw$L]!t,%>%1:R;g00MDR<#cR=#SR>/25,0:'A1<:5,A;f4R;/R2%5;R?%=?'LP1f5R1#5!s5$g00NUR?f6R@/C;g00gTRA3;P3%5@RBP4P21C3@=;?AX=4%b1f7RAP3E`W>P3O1%=BPAP11H>@RB102>RC%1Af8RD,2>RE,02[[RF%1>RGg00PYRHf9RI=F>5UW1RJ12>IRK#1\H^1GRLP0%1IRM10IEREf:RN#1ROP@f;RP#1RQf<RR12>P'0RSg00MiRT#XRU%WTRV1?45RW%V4RX%U4RY1Q42RZ1:4<R['9,3YR\%P7R]P\C41OY8R^P3P:g00O5R_,N?R`1M3:=;?_dAK425R_CDR?b3b6b7X04%13%15Ra[^04P3f>RbP:O2b2W:W9P5P3O2n20010!s#$12!s-%0b4b512>@,0A%7D/0A[%7A/0@Rc12>A,0D[PBPFPJPLP0PMPE102NP@PUPVPWPXPYP4P[g00OURWPZC8,3Y,EYP]PYP\P]1>Z[,3YC4C4P!uC$P`P_CD!u%,53g00P<R_[102:\!u2&PRP1P:O3b!u$<9JA@!tf3NKRE!th&41?4:R@P5%T4RMC@PXPY1:4=RL,>[,3YRJP]PJ!tc$!v^,X841035105:[^04^84P3f=RF,2>PbP5O3b2X:SX9Q!vkACaPc1H>A%1D102K[\CAF>N5VHX1G12>N!y`&P0POPE%7P/0IPA%1R12>R,0Fg00\nRR#6#6R>#6#6#6,B41B4>1B4R5I45I4g00h4'_=]T!uc$P@P5!ui$;P9PMC@!uf%%G=,:4R=!uh%!wX$4%G<,:4R<P!wr3Y!}y'19Z=,3Y19=L,3YF[P]PY19Z<!si%JC4!s$%!vW3X;4X<41039%59P_[%11R_1<19'A10;1\_[[!vr&^;4^<4P3Pbf?RbPF%7bPAPDPPP:O8b2W?W:!v~61!v~,b9C\WBP3O1!sH$1!sK$21010211100bEW@WAXC4XD4X=4o"). Qed.

Lemma land_shiftl_disj : forall x y k, 0 <= x < 2 ^ k -> 0 <= k -> 0 <= y ->
  Z.land x (Z.shiftl y k) = 0.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##;:p'0h06__sat1h14__x1h21bi001bh32Hah44__x2h51ah61Hh72H0h87__arithh94__ffh:!si%0h;8__varmaph<5__with=3Hgeh>2Hkh?3Hlth@2HmhA2HxhB2HyhC2b0hD1khE1mhF1xhG1yp;1p;2p;3p;4p;7p;5p;6p;8g0000j1aTg000Uj1PTg00=aj23Tg0013j20!s/$OR0j2=Tg00h`j2<Tg00i@j2ATg00clj22!s8$^j25Tg00:]j37Tg00j<j26!s/$Yj2`Tg00FUj24Tg00k;j2F!s/$XR1j3XTg00l<j1VTg00ARj2ETg00B:j3DTg003Fj1U!s/$fj1TTg004Fj2B!s/$dj1OTg005Bj4N!s/$`j1MTg006>j1LTg007Lj2@Tg00>\j49!s8$oj1K!tC$\j3J!sS$ij2ITg0095j2H!s/$Wj2C!uG$1j2QTg00;7j3G!s/$Vj4RTg00m?j3STg00UEj7_!s8$fj5^Tg00nmj4]Tg00H9j6>Tg00dMj1\Tg00oRj3YTg0105j3ZTg00G1j7[!s/$Uj8WTg00I;R2f0R3'4p=1g00NUR4g00gTR5773p=;f1R6g00J^R7g00K=R8P8g00K]R9P3g00L=F[p=:f3R:P7P8P8P9f2R;P6P3GWp=8P4P5P:P!s7$E>p=?g00IYR<%1;R=g00MDR>#aR?#PR@/33,0;'=%16RA%1:f5RBf4RC/<:'A%13RDP4f7RE/26f6RF/<BRG/26RH'5122;9743X24f8RI/2;RJ1<EF/2;'5=!s?%P4166B,2F15J3#;X241`6B106B14B61F6B3X1F;FP4P110:E14E:f;R1/2BRJf:RKf9RL,6BRM'2RN'5#;P610CIf<RO/2F/5!s{%%VJPN1E@LRN102@RP%1K13@1RQ,02[[RR%1@RSg00PYRTAD@O6UW3RU13@ORV#1\T^3SRWP0f=RX#1RY10XQRQ16IO/02PKf?RZ#1R[f@R\f>R],3@'0R^PFP3P]O2X5PR]13@\,02^5PR\g00MiR_#UR`%T_R_P<1B<;P6%O<CNRa%M<Rb%L<RcP<1@<>R>g00L]Rd1@<?R?C9,:c%K8ReP<AJ<>?Pd1I<2Rd!s?$C81Hc9RfP3P;g00O5Rg,C41Q3;=74gdAG<26CRRgb9b;b<X1<X4<1036166;/02[^1<^4<P3fARhPXPIO3b8b0W7W6P6P3O2n20010!s#$12!s-%0b:b09SKMC?W?P3O114IC16FK,21,!wH&1C45PJP1PLPBPIPNPRPUPWP0PYPQ%1O14OI'=PKP]P\P`P_PaPbPcP<P>g00J7RaP!um%R?Pe!s>$dPaP>!s9%>!s9$!{O&P>P?F_C8C8PfP!u[143614;:,==\A!u]+PXPhPIPZO4b8b0X7^X6[!u_AD^C?W=P3O1n2002!sI&00211000!s'$bCb2PHPFPBP61E@B%1F13@ERB,02[\PAD@I6VTX3S13@I!yu&P0%1L10LB%1CPF%1113@K,0O!y[$K!y[$102V^5PP`P_1B<6!v@$>PeP>!uc2PA\D^1<P3PLPIO2!x-IC]E>1226%\6C?1AEG/26AYEG6E>W@XE<7Z2WBW>WAXD<XG<WFo"). Qed.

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
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##-gh01zh12bsh22s1h32s2h41Hh52IHh61bp;1p;2p;3p;6p;5p;4g003fj1FTg010Xj2ETg0118j35Tg0126j36Tg00:]j31Tg009Wj29Tg003Fj1>Tg0138j24!s/$Uj3=Tg00H9j6:Tg014<j3DTg00E^j6<Tg00_Sj3CTg00c3j5B!sJ$cj2;Tg015Cj3@!s/$`j3ATg016=j4?Tf0R0g016]R1';p=0g00IYR2?@20p=8AA220p=7P2P2f1R3P0C?p=31430/;1p=2%F2R4P21E22R5f2R6%03R7%00R835A6630R9#8#0%79#0'331^32^22R9X141378,95%>2R:?578A6:30R:!sU%:#0'3515eX32X22P2f4R:,23R;f5R<,46R=#0R>=120X02192;127:R?A=3:1E:A12;?P2P>%06R?/2095<0f3R;f6R@'4RA146AR656<RB!t?%B!t?&X02P2123>RB%06RC!t0&RD!s<$=REPD192EPBAD=31E:127>R=A=3>!tE%E=P2PCf7,4:RC#0=5@014;C96@CRC!t9%C!t9-:PAP6O2%0A,2?P0E<b412?<!s0%AC2:;R;!v;%;30R;!sg%;!v;1X59X14X62P0DBW1o"). Qed.

(* [comment removed for export] *)
Lemma adl_canon : forall bs s1 s2,
  0 <= s1 < ABASE -> 0 <= s2 < ABASE ->
  0 <= fst (adl bs s1 s2) < ABASE /\ 0 <= snd (adl bs s1 s2) < ABASE.
Proof.
ltac2:(KReplay.run1z (kr_t_ZChecksum ()) [] "##1Eh02H1h12H2h22bsh32s1h42s2h51Hh62H0h72IHh87__arithh94__ffh:8__varmaph;5__with<1bp;1p;3p;2p;4p;7p;5g003fj1ATg0118j38Tg001OR0j21Tg00F:j4ITg003Fj1<Tg0138j2?Tg014cj2@Tg00@mj15Tg0000j1:!s/$Uj1R!sp$3j24Tg004dj1QTg005`j1PTg006>j1O!s/$ij2>Tg00>\j4NTg00G1j7MTg0095j2L!s/$Wj2KTg00:1j2H!s/$]j3FTg00;7j3G!s/$Vj4ETg017]j3=Tg00_Sj3JTg00c3j5D!uE$Uj2;Tg015Cj3C!s/$`j3BTg00I;R1f1R2';f0R3g016]R4'4'1p=0g00IYR5?C53p=7AB553p=91;13p=61434p=3%53#5p=2%A5R6P51022R7f4R8f3R9f2R:38R;#7R</0<%9;R;/0;'1\7[^45^35R;X261099%6:R<%3:R='1P2P3CI%<5?89:R>#7R?/0?%9>R>/0>'1eX17X07X45X35P8f6R>,?9R?/@4R@1?:@R@/@4P0P<P=g00MD#5#2!s$+:!s$$5#RR=,41R<P3%68f5R8#3P0f7R0#6%30P<P8f9#6f:#3g00MiR0#<%A0%Q5%P5%O5R0g00J^g00K=RAPAg00K]RAP51>51g00L]1>5=CNg00L=FM1L0AP3P:g00NURAg00O5R0'K1H3:=FA0dAG512CEb9b:b;P<P3b8W1W0P2P3O2n20010!s#$12!s-%0W6W5!sD=1414eR19=?4A=@41O4AJ5>8!vp$:#7R9/09%9:R:/0:!vp2X7;X26X<5P3DDW2o"). Qed.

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
