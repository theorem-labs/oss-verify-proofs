(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate RefDeflateTrl1 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflateTrl1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  TreeModel FillWinModel SendModel BitsModel RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require KReplay.
Ltac2 kr_t_RefDeflateTrl1 () := KReplay.lz_vm "##WYC:9OSSVerify6Proofs4zlib>sysfail_fuzzer3lib5Model4spec6zm!s2#6ZIface3arrC47Corelib4Init5Logic6eq_ind!sB88!sB%_r!tP`<DeflateState7ds_strm!sxm8cs_adlerK!u9+7Numbers7BinNums8positive02!sK=1Z02C56Stdlib6ZArith6BinInt1Z3pow!sC<2ltI!v]73and00!teG1!tG=div!sC<6shiftr!y6g6wrap3!uw=4land!w{nput_byteK!vW72eq!v1>>pow_pos_nonneg!sN<:!sN#!sJ%!t429Datatypes4list01I!sFA0K4!t2&9micromega6VarMap1t02I!sD?0!sD6=RingM!s4'7Formula!t587Env!sT#5PExpr01!sIE2K!t?L!st75Tauto8G!sJ'4!sJF3!sJF5!wJ<6option!u/8!sl38C!sJ<B!sJ&C!wT<4f!#5?#!sE4:Z!v9+CZ!ss$Checker_sou!{\b@Ref!{_&HdrKit:!{\#_lo_lo!t#q>!|a'_congr!u+zhi!t#whi!v,t!t#+!u$b9!s|&Lz;putShortMSBc!sy_>!tz,Trl17ta_post!#9V=eI!#5}:0!#:o?1I!#7Xk=d!s3%_s!s4#!#:uH3I!tk?0!uK84True!#647!}]-;!v@%!uG$00!~r<5eKind!#8'<uni!#8'8!se%4kind!#5{7!#6N03Op203K!t5A!#9Z=bool!vo/!sF81!#<kl;cs_total_in!#:x?1!}Iq8!}I$sh!#4Jq9!#4J$and!}Lqb!}L%!#Fyowrap!#Cr<ltb!sC=opp!#B^mset!t[%!syl:ds_pendingI!#>%B0K!#4Fz1!xrqd!xre4Prog3blk!#72l5cstrm!#6?3!#39,prod00!yc=eqb!#;\i=flush!xh'!#B<@=!#B</!wpo:!}d&_eq!s}qa!s}'!vM`7!sz&?!zk'traile!#T@2!x/-negbK!xMA!#7D`!#O^%4Z_OK!sog<Z_STREAM_END".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).




Section Trl.
Variables (ws hs PBL ILEN OCAP : Z).
Variable flush : Z.
Hypothesis Hflush : 0 <= flush < 16.

 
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
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##4mh02Hah11dh24__p1h34__x1h47__arithh54__ffh66__sat0h7!s/%1h88__varmaph95__with:1sh;1zp;1p;2p;3p;4p;7p;6p;8p10000p4p70R0!s3#18!s3#10p8P0g001TR0!s7'g0022j1<Tg003Dj1>!s/#4Wj11!s/#5<j14!s/$Zj2;!s/#67j2:!s/$Sj2B!s/$nj1@!s/#7Sj25!s/#80j29!s/$Pj1A!s/#9[j26!s/#:9j20!s/#;Lj2C!s/$fj2X!s/#<Nj3W!s/#=2j1V!s/$Rj1U!s/#>2j2T!s/$Pj1S!s/$nj1R!s/#?Yj2O!s/#@<j2N!s/$_j4L!s/#AJj7I!s/$nj6J!s/#BRj7K!s/#C6j1H!s/$Xj8G!s/#D<j2M!s/$^j3F!s/#E=j4P!s/$oj2Q!s/#GHj4?TP0j6=!s5#Hej2E!s/#J>j2]!s/#KWj2\!s/#M0j2D!s/#NCj1[!s/#OWj2Z!s/#P3j3Y!s/$MR0f0R1'Zp=7%@1#@p=3f2R2f1R3'0/01p=2!sN#kR4?Y31p=8%<1#>R5#7g00RER6#1R7#4R8%17!s1$1R9#1#4R:';R;,:5'B!sO#jR5%<3#>R<%@6R=#1!s$$4,;8R>'5R?%<2#>R@%49R9'9#A%3=#3#3R=#4RA'69221!s9&#3#4R=,6@RB%47R7'9RC16BARB3215@>1;89R>,5@5221;87RD,5@;2@R@'8X;5P4103?R?15<>R>'0REA21CB/8@X14P415<DRD,0ERC101!s=,0C<RB181!s5#1C4B16<=R=/6AR@,0CPCP@P<1X8:1:08%7!s,#;[[%78RCg00SHRFAW8:3UW0%7;\F^0Cp-0!sB%dRF#V%UF1T53%S5%R5RFg00TPR:!s,#oR8P!|/#UORGPFP:P8P8P!s0/51O5!|_#Uo1N56CLg00VVFIR6!sJ,f3R:EJFK%H8P6GG1MFGP1P!xF#W6!s'#V'CAF503CPb5b8b9X35W2%71/B3%73[^35^2CP1f4#<#>RC/:;PCP:O3b4b6b7R:,Q<C?E=19=7RC,0EPEPCPD1E<:!s=%<9#AR9!vK#A,0?P?PAP>1]<1!sD%97R71\<1E=A237A?2C@/8Be1D39/D=%[3'8eW0X:4o"). Qed.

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
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##7-h01dh11sh27__arithh34__ffh48__varmaph55__with62Hah72Hth81ah91tp;1p;2p;3p;4p;7p;6g0022j1@Tg003Dj1E!s/#OWj2;!s/#X6j1A!s/#:9j20!s/#4Wj18!s/#5<j1<!s/#6nj17!s/#9[j2=!sA$Zj2C!s/#7Sj22!s/#;Lj2H!s/#=2j1V!s/$Rj1U!s/#YLj1T!s/#>Pj1S!s/$nj1Q!s/#?Yj2?!s/#D<j2O!s/$^j3N!s/#E=j4M!se$jj49!s/#[Aj1F!s/#80j26!s/#\Yj1L!s/#P3j3G!s/#@_j4K!s/#AJj7P!s/#GHj4J!s/#1Tj6RTf2R0f1R1'6f0R2'=p=11001/02p=>f4R3f3R4'0/00/!s<&:!t-#kR5!sM#;G2p=5AG512p=Ig00RjR6P1g00UoP2CKp=B!s4$TP!s'#oR7P7!sB#OR7P2g00VVFPp=DP5f7R8f6R9f5R:P3P4P0P1P2CJERp=31=12,00p=4!tH#MR;%@2#E';%@1#A,;;%@0R<#ER=,00R>%@4R?#ER@!t\#ERA#8RB#8#8RC#<RD%7ARA#7!s$-<RE31%8!sD#C=1@ERF5>2%8A!sZ##<RA!s:$G%A?R?/=ERHA1?DERIA1?CERJD:A1?AERKP4P@%<BRB/CDRL,2@1CBCRM!s/%ARB,2@D:P?12?L12?M12?BD:R@35X0512=LRN,0>RO102FPGPHPIPJD:?5K@!sF%MRF,0ORPP2!sD7BRG,0PRQ102H?>IJ!s@&%A<R<,0QRHA>2!s<+12<LRL,0HRI102!s<-MRM,0IRJA52!s9'BRB,0JRK1I2!s8$H5KA1<AER@,0JPJP@PBP<PA!x;$SdRB#VRJ%UBRB%T6RR%S6RS%Q6RT1?6;RU1?6A'B'D1OT7!xp#P0g00W!}G#WV'HAN6;1CMRVb3b4b51;;AP2b2RWC9G3A1<CERX,0IPIPXPMP<PCP2PJPBPRPS1?6C,BU,DTP7P!sf,C!sf$M!sf&!w|#,0H!v\$LP<PD!sf0D!sf6D!sf$;!sf#1=<ERV,0QPQPVP<%F<!sz#=AE!w##PPPP<PGP=PAP1P!t~&=CERW,0OPOPWPFP=PCP1P!tZ&=DE!w2#>P>PMPNP=PDP1P!t6&=ER;!{/#NP0P;P=%F=G3A>NMWP<PV!us#!xg#@KeP=P6P?P6A431EP5160D=42!s0$4C!s0'3A!s0%A423!s7$:!sK+9!sK+8!sK$b1!s$09b8%L0'IeW7W6X15o"). Qed.

Lemma pending_td_post : forall s, ds_pending (td_post s) = ds_pending s.
Proof.
  

  intros s. unfold td_post. destruct (0 <? ds_wrap s); reflexivity.
Qed.

Lemma deflate_trailer_eq : forall s, 0 <= cs_adler (ds_strm s) < 2 ^ 32 -> 0 <= cs_total_in (ds_strm s) ->
  deflate_trailer s =
    (let s2 := flush_pending (if ds_wrap s =? 2 then tb_post s else ta_post s) in
     (td_post s2, if negb (ds_pending (td_post s2) =? 0) then Z_OK else Z_STREAM_END)).
Proof.
ltac2:(KReplay.run1z (kr_t_RefDeflateTrl1 ()) ["Trl"] "##Bcp'0h01sh11ah22Hah31th44__p1h54__x1h61dh72sth81Eh92Hth:7__arithh;4__ffh<6__sat0h=!s/%1h>8__varmaph?5__with@1bi001bhA2s2p;1p;2p;3p;4p;7p;6p;8g0022j1DTg003Dj1?!s/#4Wj1:!s/#5<j1<!s/$Zj2_!s/#67j2I!s/$Sj2M!s/#X6j1F!s/#80j22!s/$Pj1E!s/#M0j23!sS$nj1J!s/#9[j20!s/#hIj2f!s/#]mj14!s8$ij2G!s/#iFj17!s/#_\j1A!s/#`9j2@!s/#\Yj1L!s/#d]j1H!s/#P3j38!s/#;fj2Y!s/#<Nj3X!s/#=2j1W!s/$Rj1V!s/#>2j2U!s/$Pj1R!s/$nj1Q!s/#?Yj2P!s/#@<j2O!s/$_j4S!s/#AJj7T!s/$nj6l!s/#BRj7k!s/#C6j1j!s/$Xj8i!s/#D<j2h!t^$Lj2K!s/#j[j2e!sA$^j3b!s/#E=j4`!s/#kGj3^!s/#:9j29!s/#18j6N!s/#NCj1]!s/#l^j2a!s/#n5j1\!s/#OWj2c!s/#_?j2d!s/#aLj1[!s/#oJj1Z!s/$hj4g!s/#PMR0f0R1'cp==%J1#Jp=;f2R2f1R3'2/01p=1f4R4f3R5'9/92/93/91p=C1d!sC#B%[1/G0#Zp=6!sv#kR!s,#RjR7P3P1Cgp=51031,92p=>%D1R8#?R9#=!sK#ER:#:R;#<R<%:;!s1$:R=#:#<R>'_R?,I9'M%D3#F#=P6%D2R9#?R@%<=R='2#E,32%J:RA#;!s$#RB!s-%#!sw#C,0@'31f67RDg00W6REP6PEP6%45/G<RFP5%D5RG#?RH%<BRB'0%<;R;=1HB12H=RI/0B%:A#:!t]$A!s>#DC%FGRG/0BA1G;!s'#=!s'#ABDCRJ%EI,3510HC'3n010!s#$2!s'##7RH#4RI#B%AI,@HPH!sF-101RIPEP7%6Ig010HR!s,#1QRK!sk1'5RL!u5#PF%L5RMP1!t23#HRN!sn%NPIP!sd438X661Y<>1I0<%=!s,#?[[%=<RNg00SHROAX<>3UW2%=?\O^2Np-0!sB%dRO#W%VO1U73%R7%Q7ROg00TPR>!s,#oRPPPg00UORQPOP>P!s##!s0/71P70!sG#o1O7:CSg00VVFTR:!sJ-5ElFk%jPP:Gi1hOQP1P2!w}#VRQ,KE1e12=8EQdAb703C`b;b>b?X57W4%=1/M3%=3[^57^4NP1f5RN#DR0#?RQ/I?PQP4O3b:b<b==^21P@P7PGP7103BRG,94P6122;=>1B!s0#5=!s0'4A!s0%A>14!s7$N!sK&f6/2!sL&f7/2!sM$b0!s$,R@b0b3b1%L2R?586P6PJP!z<+4!z<#JP4%D4RO#?R:!ye$:;B12:=RP!s4%A!z&$ORO!s5$O!z&#O!z&#O!z&$O%EP,3410:C'3R:!z+4P#4R>!z+#>,@PPP!z+2P!y<%P!y<7!tu$JP1P:!yu6J!s_%J!s_758DX66PFPE!s$$!ub$P1PN10QBA1Q!uT#Q=RJ!uE$Q!uT%0R0!s5$0!uT#0!uT#0!s?$EJ,3!s^#!|V7Q#4RJ!uP#J,@QPQ!uP2Q!to%Q!to7RQ=8D!ym#!wK#7ORO#4RQ!sp#Q,@OPO!sp00RO!sp%O!sp7,KD!sk%:R:#!x2#B%AO,@:!vR3R:!sk%:!sk:n01!s:#1!u3%b@%HHRH!sY%H!sY798DLePMP1ENb8%]2RM1a23ENP9g00g7R9!~}&?1RFP7%F3RLP719NGP6P!zP&PFP7121=#ER=,3!{`#03C,31RCb0b!#3X1!uX#1!zs'1R4!u]#4,@1P!sN4!u&%1!u&5,51!{v$4b0b7!so%2/G<P?PM!xH3P6%H1R1!sq<'5bARK58DeP8P9!sr%3!sr#FP7P!u^$5!u^332=P6P!uP8P!t`$X06P2O1=8DKe%\2!s-$W9W2X06o"). Qed.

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
