(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  TreeModel FillWinModel SendModel BitsModel RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_RefDeflateTrl1 () := KReplay.lz_vm "##Y]C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic6eq_ind!sB88!sB%_r!tVf<DeflateState7ds_strm!s~s8cs_adlerK!uE+7Numbers7BinNums8positive02!sK=1Z02C56Stdlib6ZArith6BinInt1Z3pow!sC<2ltI!vi73and00!teG1!tG=div!sC<6shiftr!yHm6wrap3!u}=4land!x/tput_byteK!vc72eq!v=>>pow_pos_nonneg!sN<:!sN#!sJ%!t429Datatypes4list01I!sFA0K4!t2&9micromega6VarMap1t02I!sD?0!sD6=RingM!s4'7Formula!t587Env!sT#5PExpr01!sIE2K!t?L!st75Tauto8G!sJ'4!sJF3!sJF5!wJ<6option!u/8!sl38C!sJ<B!sJ&C!wT<4f!#5W#!sE4:Z!v9+CZ!ss$Checker_sou!{bh@Ref!{e&HdrKit:!{b#_lo_lo!t,w>!|m'_congr!#%8~_hi!t,}hi!v?z!t,+!u4h9!t&&Lz;putShortMSBc!t#e>!u-,Trl17ta_post!#:4=eI!#6O:0!#;M?1I!#80q=d!s3%_s!s4#!#;YH3I!tq?0!uQ84True!#6d7!~5-;!vF%!uM$00!#3J;5eKind!#8[<uni!#8[8!se%4kind!#6S7!#6~03Op203K!t5A!#:2=bool!vo/!sF81!#=Ir;cs_total_in!#;V?1!}gw8!}g$sh!#4zw9!#4z$and!}jwb!}j%!#H%uwrap!#Dt<ltb!sC=opp!#CZsset!ta%!t#r:ds_pendingI!#?'B0K!#4v~e01!y8wd!y8k4Prog3blk!#7tr5cstrm!#7%3!#3{,prod00!z/=eqb!#<Xo=flush!y-'!#C\@=!#C\/!x0u:!~B&_eq!t'wa!t''!v_f7!t$&?!{='traile!#V22!xG-negbK!xeA!#8@f!#QD%4Z_OK!sum<Z_STREAM_END".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).




Section Trl.
Variables (ws hs PBL ILEN OCAP : Z).
Variable flush : Z.
Hypothesis Hflush : 0 <= flush < 16.

(* [comment removed for export] *)
Definition ta_post (s : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm s) in
  put_byte (put_byte (put_byte (put_byte s (a / 2 ^ 24)) (a / 2 ^ 16)) (a / 2 ^ 8)) a.

Definition tb_post (s : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm s) in
  let t := cs_total_in (ds_strm s) in
  put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte s
    a) (a / 2 ^ 8)) (a / 2 ^ 16)) (a / 2 ^ 24)) t) (t / 2 ^ 8)) (t / 2 ^ 16)) (t / 2 ^ 24).

Definition td_post (s : deflate_state) : deflate_state :=
  if 0 <? ds_wrap s then set_wrap s (- ds_wrap s) else s.

Lemma ta_post_eq : forall s, 0 <= cs_adler (ds_strm s) < 2 ^ 32 ->
  putShortMSB (putShortMSB s (wrap32 (Z.shiftr (cs_adler (ds_strm s)) 16))) (Z.land (cs_adler (ds_strm s)) 65535) = ta_post s.
Proof.
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##4mh02Hah11dh24__p1h34__x1h47__arithh54__ffh66__sat0h7!s/%1h88__varmaph95__with:1sh;1zp;1p;2p;3p;4p;7p;6p;8p10000p4p70R0!s3#1>!s3#10p8P0g001ZR0!s7'g0028j1<Tg003Pj1>!s/#4ij11!s/#5Nj14!s/$lj2;!s/#6Ij2:!s/$ej2B!s/#7@j1@!s/$ej25!s/#8Bj29!s/$bj1A!s/#:3j26!s/$Qj20!s/#;jj2C!s/#<Dj2X!s/$lj3W!s/#=Pj1V!s/#>0j1U!s/$Pj2T!s/$nj1S!s/#?Lj1R!s/#@7j2O!s/$Zj2N!s/#A=j4L!s/$hj7I!s/#BLj6J!s/#C0j7K!s/$Tj1H!s/#D6j8G!s/$Zj2M!s/#E<j3F!s/$[j4P!s/#FMj2Q!s/#Glj4?TP0j6=!s5#IOj2E!s/#Jnj2]!s/#LMj2\!s/#Mlj2D!s/#OEj1[!s/#P_j2Z!s/#Q;j3Y!s/$UR0f0R1'Zp=7%@1#@p=3f2R2f1R3'0/01p=2g00R3R4?Y31p=8%<1#>R5#7g00SSR6#1R7#4R8%17!s1$1R9#1#4R:';R;,:5'Bg00T8R5%<3#>R<%@6R=#1!s$$4,;8R>'5R?%<2#>R@%49R9'9#A%3=#3#3R=#4RA'69221!s9&#3#4R=,6@RB%47R7'9RC16BARB3215@>1;89R>,5@5221;87RD,5@;2@R@'8X;5P4103?R?15<>R>'0REA21CB/8@X14P415<DRD,0ERC101!s=,0C<RB181!s5#1C4B16<=R=/6AR@,0CPCP@P<1X8:1:08%7!s,#;[[%78RC!ut#VRFAW8:3UW0%7;\F^0Cp-0!sB$U2RF#V%UF1T53%S5%R5RF!s>#^R:g00V=R8P!|/#V]RGPFP:P8P8P!s0/51O5!|_#W=1N56CL!s1#dFIR6!sJ,f3R:EJFK%H8P6GG1MFGP1P!xF#XD!s'#d'CAF503CPb5b8b9X35W2%71/B3%73[^35^2CP1f4#<#>RC/:;PCP:O3b4b6b7R:,Q<C?E=19=7RC,0EPEPCPD1E<:!s=%<9#AR9!vK#A,0?P?PAP>1]<1!sD%97R71\<1E=A237A?2C@/8Be1D39/D=%[3'8eW0X:4o"). Qed.

Lemma tb_post_eq : forall s, 0 <= cs_adler (ds_strm s) -> 0 <= cs_total_in (ds_strm s) ->
  (let a := cs_adler (ds_strm s) in let t := cs_total_in (ds_strm s) in
   let s := put_byte s (Z.land a 255) in
   let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
   let s := put_byte s (Z.land t 255) in
   let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
   put_byte s (Z.land (Z.shiftr t 24) 255)) = tb_post s.
Proof.
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##7-h01dh11sh27__arithh34__ffh48__varmaph55__with62Hah72Hth81ah91tp;1p;2p;3p;4p;7p;6g0028j1@Tg003Pj1E!s/#P_j2;!s/#YDj1A!s/#:Qj20!s/#4ij18!s/#5Nj1<!s/#7@j17!sJ$3j2=!sA$lj2C!sA$ej22!s/#;jj2H!s/#=Pj1V!s/#>0j1U!s/#Z`j1T!s8$nj1S!s/#?Lj1Q!s/#@7j2?!s/#DZj2O!s/#E<j3N!s/$[j4M!s/#[>j49!s/#\[j1F!s/#8Bj26!s/#^9j1L!s/#Q;j3G!s/#A=j4K!s/$hj7P!s/#Glj4J!s/#1Zj6RTf2R0f1R1'6f0R2'=p=11001/02p=>f4R3f3R4'0/00/!s<&:g00R3R5!sM#;G2p=5AG512p=Ig00T8R6P1g00W=P2CKp=B!s4$U^g00V=R7P7!s/#]R7P2!sK#dFPp=DP5f7R8f6R9f5R:P3P4P0P1P2CJERp=31=12,00p=4!uP#UR;%@2#E';%@1#A,;;%@0R<#ER=,00R>%@4R?#ER@g00SSRA#8RB#8#8RC#<RD%7ARA#7!s$-<RE31%8!sD#C=1@ERF5>2%8A!sZ##<RA!s:$G%A?R?/=ERHA1?DERIA1?CERJD:A1?AERKP4P@%<BRB/CDRL,2@1CBCRM!s/%ARB,2@D:P?12?L12?M12?BD:R@35X0512=LRN,0>RO102FPGPHPIPJD:?5K@!sF%MRF,0ORPP2!sD7BRG,0PRQ102H?>IJ!s@&%A<R<,0QRHA>2!s<+12<LRL,0HRI102!s<-MRM,0IRJA52!s9'BRB,0JRK1I2!s8$H5KA1<AER@,0JPJP@PBP<PA!x;$U2RB#VRJ%UBRB%T6RR%S6RS%Q6RT1?6;RU1?6A'B'D1OT7!xp#P0g00XD!s'#d'HAN6;1CMRVb3b4b51;;AP2b2RWC9G3A1<CERX,0IPIPXPMP<PCP2PJPBPRPS1?6C,BU,DTP7P!sf,C!sf$M!sf&!w|#,0H!v\$LP<PD!sf0D!sf6D!sf$;!sf#1=<ERV,0QPQPVP<%F<!sz#=AE!w##PPPP<PGP=PAP1P!t~&=CERW,0OPOPWPFP=PCP1P!tZ&=DE!w2#>P>PMPNP=PDP1P!t6&=ER;!{/#NP0P;P=%F=G3A>NMWP<PV!us#!xg#@KeP=P6P?P6A431EP5160D=42!s0$4C!s0'3A!s0%A423!s7$:!sK+9!sK+8!sK$b1!s$09b8%L0'IeW7W6X15o"). Qed.

Lemma pending_td_post : forall s, ds_pending (td_post s) = ds_pending s.
Proof.
  (*                          arity-free re-proof (the replayed term destructed the record field by field); the
     replayed term named no section variable (                      ) *)
  intros s. unfold td_post. destruct (0 <? ds_wrap s); reflexivity.
Qed.

Lemma deflate_trailer_eq : forall s, 0 <= cs_adler (ds_strm s) < 2 ^ 32 -> 0 <= cs_total_in (ds_strm s) ->
  deflate_trailer s =
    (let s2 := flush_pending (if ds_wrap s =? 2 then tb_post s else ta_post s) in
     (td_post s2, if negb (ds_pending (td_post s2) =? 0) then Z_OK else Z_STREAM_END)).
Proof.
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##Bcp'0h01sh11ah22Hah31th44__p1h54__x1h61dh72sth81Eh92Hth:7__arithh;4__ffh<6__sat0h=!s/%1h>8__varmaph?5__with@1bi001bhA2s2p;1p;2p;3p;4p;7p;6p;8g0028j1DTg003Pj1?!s/#4ij1:!s/#5Nj1<!s/$lj2_!s/#6Ij2I!s/$ej2M!s/#YDj1F!s/#8Bj22!s/$bj1E!s/#Mlj23!s/#7@j1J!s/#:3j20!s/#jYj2f!s/#_Sj14!s/#k9j2G!s/$Vj17!s/#aHj1A!s/$ej2@!s/#^9j1L!s/#f[j1H!s/#Q;j38!s/#<Dj2Y!s/$lj3X!s/#=Pj1W!s/#>0j1V!s/$Pj2U!s/$nj1R!s/#?Lj1Q!s/#@7j2P!s/$Zj2O!s/#A=j4S!s/$hj7T!s/#BLj6l!s/#C0j7k!s/$Tj1j!s/#D6j8i!s/$Zj2h!s/#;jj2K!s/#m1j2e!s/#E<j3b!s/$[j4`!sA$]j3^!s/#:Qj29!s/#1>j6N!s/#OEj1]!s/#o:j2aTg010Wj1\!s8#P_j2c!s/#`kj2d!s/#c>j1[!sJ#22j1Z!s/$Pj4g!sA#QUR0f0R1'cp==%J1#Jp=;f2R2f1R3'2/01p=1f4R4f3R5'9/92/93/91p=C1d!sC#B%[1/G0#Zp=6g00R3R!s,#T8R7P3P1Cgp=51031,92p=>%D1R8#?R9#=g00SSR:#:R;#<R<%:;!s1$:R=#:#<R>'_R?,I9'M%D3#F#=P6%D2R9#?R@%<=R='2#E,32%J:RA#;!s$#RB!s-%#!sw#C,0@'31f67RDg00XDREP6PEP6%45/G<RFP5%D5RG#?RH%<BRB'0%<;R;=1HB12H=RI/0B%:A#:!t]$A!s>#DC%FGRG/0BA1G;!s'#=!s'#ABDCRJ%EI,3510HC'3n010!s#$2!s'##7RH#4RI#B%AI,@HPH!sF-101RIPEP7%6Ig0130R!s,#4?RK!sk1'5RL!u5#PF%L5RMP1!t23#HRN!sn%NPIP!sd438X661Y<>1I0<%=!s,#?[[%=<RN!wu#VROAX<>3UW2%=?\O^2Np-0!sB$U2RO#W%VO1U73%R7%Q7RO!s>#^R>g00V=RPPP!s/#]RQPOP>P!s##!s0/71P70g00W=1O7:CS!s1#dFTR:!sJ-5ElFk%jPP:Gi1hOQP1P2!w}#dRQ,KE1e12=8EQdAb703C`b;b>b?X57W4%=1/M3%=3[^57^4NP1f5RN#DR0#?RQ/I?PQP4O3b:b<b==^21P@P7PGP7103BRG,94P6122;=>1B!s0#5=!s0'4A!s0%A>14!s7$N!sK&f6/2!sL&f7/2!sM$b0!s$,R@b0b3b1%L2R?586P6PJP!z<+4!z<#JP4%D4RO#?R:!ye$:;B12:=RP!s4%A!z&$ORO!s5$O!z&#O!z&#O!z&$O%EP,3410:C'3R:!z+4P#4R>!z+#>,@PPP!z+2P!y<%P!y<7!tu$JP1P:!yu6J!s_%J!s_758DX66PFPE!s$$!ub$P1PN10QBA1Q!uT#Q=RJ!uE$Q!uT%0R0!s5$0!uT#0!uT#0!s?$EJ,3!s^#!|V7Q#4RJ!uP#J,@QPQ!uP2Q!to%Q!to7RQ=8D!ym#!wK#7ORO#4RQ!sp#Q,@OPO!sp00RO!sp%O!sp7,KD!sk%:R:#!x2#B%AO,@:!vR3R:!sk%:!sk:n01!s:#1!u3%b@%HHRH!sY%H!sY798DLePMP1ENb8%]2RM1a23ENP9g00iAR9!~}&?1RFP7%F3RLP719NGP6P!zP&PFP7121=#ER=,3!{`#03C,31RCb0b!#3X1!uX#1!zs'1R4!u]#4,@1P!sN4!u&%1!u&5,51!{v$4b0b7!so%2/G<P?PM!xH3P6%H1R1!sq<'5bARK58DeP8P9!sr%3!sr#FP7P!u^$5!u^332=P6P!uP8P!t`$X06P2O1=8DKe%\2!s-$W9W2X06o"). Qed.

Definition trl_pre (s : deflate_state) : Prop :=
  -2 <= ds_wrap s <= 2 /\ 0 <= ds_pending s <= PBL /\ 0 <= cs_adler (ds_strm s) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm s) < 2 ^ 64.

Definition trl_emit (s : deflate_state) : Prop :=
  let st := ds_strm s in
  let s1 := (if Z.eqb (ds_wrap s) 2 then
               let a := cs_adler st in let t := cs_total_in st in
               let s := put_byte s (Z.land a 255) in
               let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
               let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
               let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
               let s := put_byte s (Z.land t 255) in
               let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
               let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
               put_byte s (Z.land (Z.shiftr t 24) 255)
             else
               let a := cs_adler st in
               let s := putShortMSB s (wrap32 (Z.shiftr a 16)) in
               putShortMSB s (Z.land a 65535)) in
  ds_pending s + (if Z.eqb (ds_wrap s) 2 then 8 else 4) <= PBL
  /\ fp_ok PBL OCAP s1
  /\ -2 <= ds_wrap (flush_pending s1) <= 2 /\ 0 <= ds_pending (flush_pending s1) < 2 ^ 63.

Definition trl_ok (s : deflate_state) : Prop :=
  trl_pre s /\ (flush = Z_FINISH -> 0 < ds_wrap s -> trl_emit s).

End Trl.
