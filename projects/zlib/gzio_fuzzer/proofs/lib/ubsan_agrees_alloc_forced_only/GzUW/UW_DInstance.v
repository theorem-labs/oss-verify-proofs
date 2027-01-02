(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UW_DInstance () := KReplay.lz_vm "##o6I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzW9DInstance6dstate00C:!t+h4GzUW<UW_!t0+8!s/'3zrd!uz25Logic3and!us/!sA-2ex!s@4!vW,4list00C!v7jLib4Step8rw_cells!t#n5Image5usegsC56Stdlib6ZArith6BinInt1Z3add!zL>Z!z#I1!u,j1U6Z_drep=zs_priv!v3&!y?~!y?%7dlay_of!v%@!u\lZ<DeflateState6cs_msg!t'y7ds_strmC!~$w4dd_x!u-y<cs_data_type!t1y8cs_adler!z{s3DST!szj2Gz;GzContracts5keepsK!#4K@2!#4k<prod!#9t-!sF81!u2m5GzRel;ZSTREAM_PUB!t&s<!t&'SIZE!t's5fp_of!|Ix7dblocks!z:s6st_lay!{9tdsBI!szr!#6r%k!#<<k!t$%kit;!t$$range!#;@<2lt!vDs5dl_A!#<Z=pow!tAx!s|yp!s|xh!s|xb!s|s4dl_SK!#Di;1K!#Di:!#AAl7Z_dview>!#DJ&!sR%!t-t<!sI$_on_sub!#BI~!#BI$;keep!uBq!#?|4s!t$|w!t$|p!t$|h!t$|b!#?rA!|6:or01!#N;9q00C4!#6?%5Lists4List2In!}%:q01!#6p;>pow_pos_nonneg!#8Z=e!t]84True00!s^<:pow!t&&!#BS;:comparison!sp>7!sL%eI!ur'9micromega:ZM!s1';!s\%!x0$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!wy,!su35eKind!#Eh<uni!t\?4ki!#6l$!t|D5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3!sj<!#[2&2!t~I3!t~E3!x]<8B!t^&!sH6!{--CZ!sT$Checker_sou!y:?bool!#K|>!sF$1!t@A=!t@0!sR6!|&&4find!uxE7!#<ts8!#<t&!#3%;6of_na!#F3j3Lib5Cells:!#?C$sizeI!t&s4cell00K!s~y1C!#eA?7Z_to_bv!#DJr7msg_pt!#V6s9Z_ZCALLOC!t$s8Z_ZCFREE!wOz2!s~z5!~S<3nat!#66=!sE$!#bts9DST!#F7%!#OJ;mul!#A&;2I!s@;!#hY85False!#;e7!#4>15!uatag_!#WH$".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The model half: plain GzW.DInstance's names (the same constants on the plain and the UBSan side). *)
Notation dstate := DInstance.dstate.
Notation mkDState := DInstance.mkDState.
Notation dd_x := DInstance.dd_x.
Notation dd_s := DInstance.dd_s.
Notation dd_w := DInstance.dd_w.
Notation dd_p := DInstance.dd_p.
Notation dd_h := DInstance.dd_h.
Notation dd_b := DInstance.dd_b.
Notation set_dx := DInstance.set_dx.
Notation dcall := DInstance.dcall.
Notation call_strm := DInstance.call_strm.
Notation cs0 := DInstance.cs0.
Notation dblocks := DInstance.dblocks.
Notation d_tin := DInstance.d_tin.
Notation d_tout := DInstance.d_tout.
Notation gd_deflate_of := DInstance.gd_deflate_of.
Notation gd_reset_of := DInstance.gd_reset_of.
Notation ofree := DInstance.ofree.
Notation ofresh := DInstance.ofresh.
Notation gd_end_of := DInstance.gd_end_of.
Notation gd_init2_of := DInstance.gd_init2_of.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.
Variable fresh : ptr -> Z -> @M St (list Z).
(** The state invariant between calls, kept in [zrd] so that the call contracts need no path premise. *)
Variable dinv : deflate_state -> Prop.



(** The kit's layout for a stream at [S] holding [d], with a call's input / output pointers. *)
Definition dlay_of (S NI NO : Z) (d : dstate ptr) : dlay :=
  mkDL S (addr (dd_s d)) (addr (dd_w d)) (addr (dd_p d)) (addr (dd_h d)) (addr (dd_b d)) NI NO.

Definition zrd (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  let L := dlay_of S 0 0 d in
  let c := ds_strm (dd_x d) in
  (exists p3 resv, rw_cells usegs m (S + 48) (zs_priv_cells L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv))
  /\ DST m L (dd_x d) /\ dinv (dd_x d).






(** An interval [keeps] names is one memory agrees on. *)
Lemma keeps_agree : forall W m m' lo hi, keeps usegs W m m' -> In (lo, hi) W -> 0 <= lo -> hi <= 2^64 ->
  agree_on lo hi m m'.
Proof.
  intros W m m' lo hi K I L H a Ha. specialize (K (wa a)). unfold wa in *.
  rewrite (unsigned_lit a) in K by lia. apply K. clear K.
  induction W as [|[l h] W IH]; cbn in *; [contradiction|].
  intros [N O]. destruct I as [E|I]; [inversion E; subst; lia| exact (IH I O)].
Qed.

(** [zrd] reads only the stream's private 64 bytes and the five allocations ([GzContracts.zrd_keep_law]). *)
Lemma zrd_keep : forall m m' S d, zrd m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd m' S d.
Proof.
  ltac2:(KReplay.run1z (kr_t_UW_DInstance ()) [] "#$a%p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG%S18O1pB1!t1$9Q19g002]S1:g003;p,3ptrO1g004YS1;f3f1f0O3g006?S1<g006ZS1=g0074S1>Q18O1S1?Q1?Q1=Q17Q!tB$7TS1@g008mS1Af6g00:DS1Bf4g00:aS1C!u>2;?S1DQ!uA'!u>'EO!sB$dS1Fg00=BS1G!sh$>lS1HQ1Hf3O4g00?JS1Ig00@gS1Jg00BES1K!u?%f3O2O1S1L!uH$C_S1MQ!s3&EBS1N!s3$!uX$6O4i204resvpB0120O2i212p3!s4$1O2Q!us$FaS1Of4Q1Gf2Q!tS%1O4Q!t>+1O2S1PO3p,4dinvQ1PO1!u<$H5S1QQ1Ag00IQS1Rg00J1Q1:Q1:O2S1Sg00JQS1T!s9%Q1Bf3g00K1S1UO2!s5'LMS1VO2!ul$MjS1W!tD%p,4addrg00O@S1X!tY&2O2O3O3f5f4O4Q1;f5f4f3O3!xj%f0!wv$!x#0Q1@Q1Af8Q1Bf6Q1EO2Q1FQ1Gf6!ua&5O4S1YQ1IQ1J!uj,5O2S1ZO1S1[O1Q1MQ!s-%N!s-$!v{'!vs'!vm-Q1Of7Q1Gf5!t,&4!vh/4O2S1\!vh-\O!s],8Q1YQ1Z!sD-ZO1Q!w#$Q1RQ1SQ!vh/7Q!vc'7Q!v^%Q!vY2Q!vT+6!vT&9f8!vT%9f8f7!vT/Of:Q1Gf8!u'&7!u'/7O2!tb-!s<'8O2!tl>:!tl+:!tlD9!tl&<f;!xs$P]g00R4f=Q1Gf;!t`&:O4S1]!tM,:O2f2O5g00SHQ1]!{d$TbQ1Gf<!sX&;O4S1^f0!v~&<g00V>S1_Q1Hg00VZS1`Q1^O1S1aO2Q1_Q1BQ1aQ!}}1Q1D!s+1D!s2'!~50!s$1S1b!|,$X0S1c!sw'!sV$S1d!s6'D!s%-!sB&e!s,%fO1S1gO1S1hO2S1iO2!u9'Q!u4'XMS1j!u4&k!u4,k!u44!s%55!t~7l!s,%mO2Q!t>8YcS1n!t>&o!t>,oQ!sY=[9S1p!sY&q!sY,q!sY>\OS1r!sY&s!sY,s!sY4!sV&]eS1t!sV&u!sV,u!u|4e!ub/vO2Q1cQ!wP&DQ!w6%wO1S1xO2S1yO2!s$/!tr/Q1`Q1Gf=!yx&<O4S1zO1S1{!tL,{Q1b!uW8Q1jQ!sT%|!sT,|!v,;Q1n!sT&}!sT,}!sT=p!sT&~!sT,~!sT=r!sT%20!sT+20!w+8Q1t!sQ&1!sQ,1Q!vc%!vH0Q1;f?f>f=O3f0!vP3?!vP&>O4O1S22!sr,2!vM@Gf@!s`&?O4S23O1S24!sc,4!v\?!sT%5!sT,5!v\?!sT%6!sT,6!v\?!sT%7!sT,7!v\<!sQ%8!sQ,8!v\9!up4A!up&@O4S29O1S2:!sk,:!up@!sT$;!sT,;!up@!sT$<!sT,<!up@!sT$=!sT,=!up=!sQ$>!sQ,>!up5Q1;fCfBfA!yL2!ux$C!ux&B!yL%?!sp,?!|E@GfD!s`&CO4S2@O1S2A!sc,A!v+@!sT$B!sT,B!v+@!sT$C!sT,C!v+=!sQ$D!sQ,D!v+7!u@4E!u@&DO4S2EO1S2F!si,F!u@@!sT$G!sT,G!u@@!sT$H!sT,H!u@=!sQ$I!sQ,I!u@3Q1;fGfFfE!xD2!uH$G!uH&F!xD%J!sn,J!uE?1GfH!s`&GO4S2KO1S2L!sc,L!uT@!sT$M!sT,M!uT=!sQ$N!sQ,N!uT5!th4I!th&HO4S2OO1S2P!sg,P!th@!sT$Q!sT,Q!th=!sQ$R!sQ,R!th1Q1;fKfJfI!w<2!tp$K!tp&J!w<%S!sl,S!tm?1GfL!s`&KO4S2TO1S2U!sc,U!t|=!sQ$V!sQ,V!t|3!t84M!t8&LO4S2WO1S2X!se,X!t8=!sQ$Y!sQ,Y!t8/Q1;fOfNfM!v42!t@$O!t@&N!v4%Z!sj,Z!t=<1GfP!s]&O!s]%[!s],[!tI/g00_:S2\!#K[;TQ1BfSQ1EO2S2]!#K^%S!t'&RO4!#K[2RO2O1S2^!#KX$!s-%N!s-$!#KX$S2_!#K[;RQ1GfQ!t&&PO4S2`!t#,PO2S2aO3S2b!#I_&2aO1S2cO2!u4<UQ2]Q!t@5!sV>1BfT!#NA-T!t]&S!ua5S!ua%d!ua&d!ua&d!#N;<fL!tB6WQ1BfU!tB/U!tB&T!tB5T!tB%e!tB&e!tB&e!tB5!t53XQ1BfV!t5/V!t5&U!t55U!t5%f!t5&f!t5&fO1f2!t5/!vg<YQ1BfX!yM&g!t?&X!t?&WO4S2h!tB3W!tB%iO1S2j!tE$!s1$k!tH$!s1$l!vv<0!tH,ZQ!t>%2hQ2jQ2kQ2lf4!s]%g00_US2m!u%9\Q1Bf[!v?/[!t~&Z!v?5Z!t{%n!v?&n!v?&n!xj;f5Q2m!t=0[Q1BfZ!t=/Z!t=&Y!t=5Y!t=%o!t=&o!t=&oO1f6!t=/f1g00_of[fZQ1BfY!wG&p!t0&Y!t0&XO4S2q!t33X!t3%rO1S2s!t6$!s1$t!t9$!s1$uf5f1O6S2vf0g00aOQ2p!t6&vO2S2w!s6%!s+$CQ15O1S2xO2f[fZg00bmS2y!#T722pQ2wO4S2z!s@2!#YS+d[S2{!tr1|!t4$|Q1b!#Tf$!s`:f5S2}!s`1~!s`$!#K>$!s`>gOS30!s`031Q1BQ31!s`ChiS32!s`13!s`$3!s`CjCS34!s`15!s`$!#J4$!z~$k]S36Q1SO1S37O3!s$'S38O3!xd$!vn$fNg00l=S39g00lWS3:Q1SQ2zQ2zO3g00m1S3;!s9&38!s9%HS3<!s9%O2!s8%bS3=Q1dQ1xO2S3>!#9U&dO2S3?g00nJS3!#Lj$x!#9T%HQ1yO2!#ck%3A!s/'BQ!sN&!sa$Cg00nfS3Dg00oBS3E!t2%f1O3pB0000i222Ha!{7$2S3FQ3CQ3D!si'!t-+pB1!sF$GQ!tt&hO2S3HQ3?!sQ'h!td,i!td,I!s/'J!t#'!tO%h!tO,!tI'K!tI1i!tI3Lf1Q3<g00ofg010L!uZ'O2Q3?eS3MO1S3NQ3If4Q!s3%OQ3Ap-0Q1:Q36g010mS3PO1Q1>Q3PO1g011YQ1:f1O2S3Qg0127S3RQ1:!sB$2US3Sg0139S3T!s;'3dS3Ug014CS3VQ3Vg014cS3Wg015CS3XQ!sQ&Q3UQ!sG$Q!sB%gS3Y!sB:6KS3ZQ1:g0176S3[!zg$HO2S3\g017YS3]g018@!s>$3O2S3^O4g018cS3_O7g019C!t%7f3O6S3`O7S3ag019gS3bQ3VO1Q!tY9Q!tT$Q!tD$:IS3cg01;0S3d!s<$^Q!th&EO2O3S3eO4Q3_O7O8g01;S!sw,WO2S3fg01<5f0f2!wy$1<gS3gg01=GS3hO2Q3:Q!s6%gf0f!x0$hO3dg01>S!uu%f1O3O4S3ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!yk$6i274__p!s4%7!xy&!#CA&f0O2!xi%j!z2'Bf1!uW%!z9/6!s+$7f0!#CY$f`!#CX+f`f?O3i287__arith!tS$8i296__sat7!s6$9i2:!s6%5!s6$:i2;!s6%4!s6$;!s<'<!s<%6!s6$<!sb%Q3>Q3BQ3FQ3GQ3HQ3JQ3KQ3L!}>&2xO2S3k!}>,2!~|-c!sH,l!}I,m!s/'n!}I02x!}I5o!}I0!sk,!}I'pQ3NQ3mQ3OQ3If7!},&q!},/Q!}$/Q3QQ!|o&Q3S!zC9!|Q8Q3`!ztB!zd2v!zd%rQ!|K$?2S3s!sG$!sD%dO2S3tQ11Q1wO!z$$!{2%7Q!|1IrQ3cQ!sx&tQ16O3S3u!{w+Q3fQ3i!zo%!zc%!zZ%!zR%!zJ2f1!ym&0!#=l$3v!#Km&3@!zO&vO2!wB3!zR1HfcO2fcfBO3!z?'=!ya%9!s6$=!ya%!y}%!z1/!z#/i2>!sZ%8!s6$>!s`%O!z?>NQ3I!xi$A!xYC!vk@e!vk$!#3V&!v[A!sW$@!vM&EO2S3wQ3w!v9$126f0f`O1!uy%!uiG!uQ~!uQ%d!uW'!z5$2xO2O3!ud$r!udQQ3w!~7%3v!ub[O9g01?US3x!#Dd'g01@oS3yg01AOS3zQ1Rg01BkS3{g01DCS3|g01E[S3}Q16g01FAQ2sO1!#rF$RQ3{Q3|Q!sC$Q1`Q2q!sA8g01GY!s>9I3!sq8H!s<,g01JL!s>&2t!s>0Kdg01M<S3~Q!s%'g01M[!#lF&f5O2!t%32u!t?0f1O1!xK${!~c$!s$31O1!#Gt$O4eQ!vV-Q3yQ3zQ2v!sH0O6O4O4i2?2PR!x,$?!#JC&f0O2i2@1xn201100001012112@000i2A1H!sP$A!#L&%!sV$!sQ7Q2\Q2bQ2cg01N:fSfRQ2`Q2afHQ2\Q3x!#vF&!#I5'PO2O1S40Q1BQ40Q1bO2S41fS!#VH$<!sY/}!sY12!sY$2Q1mO2S43!sY%S4!s\2!#I&'!s\&5!s\$5g01OT!#p]&lO1S46O2S47O2S48!sq'9!sq22!sq1:!sq$:Q!s\%;!s\'!sY04!sY1=!sY$!#hL$S4>!sY'?O2S4@O2S4AO2Q!#M%41BfQ!#O~%!s0$vO2O4S4B!sN340Q41O4S4C!s@42Q43O4S4D!s@4!v0&!#Jp%S4E!sH4!u_'!sH'F!sH4=Q4>O4S4GQ!#KJ-O3S4H!xr$!tg$fFg01P1S4IQ!#KE$4BQ4CO3g01PKS4J!s<'C!s<$S4KQ!s:,D!s:$!s7-E!s73F!s73G!t'+eS4L!#`N$O2S4MO2Q39Q4KQ4MQ!#LP$4C!#}d$Q!#Lr$4CQ4HO3e!#6zF!#?'\a!#=_I\Q3cQ3^!#=QOS4N!tg'!#Dg%f1!#=36S4O!#Db&!}P4!#Yt$4P!#uB+Q4PfH!#=V+B!#<z$!s6%Bi2C!s6%!#8?$Ci2D!s6%0!s6$D!s<'E!s<%2!s6$E!sb%!w/=kQ3nQ3oQ!#CM0Q!#CF~!#CFKbO2O3S4QQ3]!#BG,1Q1gO1O3S4R!#C9Q4Q!xX$!#C'e!#z;,!#C$'b!#C$C!xp4!#]i$4SO2Q4SfK!xh'!s+$!#=O$B!xD%!xP/!xF/!s+$!#>#%O9Q2\Q44Q4AQ2yQ!~w'2Q43fFQ!~r0D!}~0C!s7$S4T!~m1!s:$U!~p1D!~p3D!~p3!s7$!~k&S4VO2S4WO2Q4IQ4TQ4W!~w$UQ4V!~w'D!~w%!~y,D!~yMQ4NQ!|n6}!|n1!#m9,Q4XfD!w+0!v~B!|F~!|F~m!|F%YQ3]Q!|3-S4Z!|6JY!|6VS4[!|98!#p>+S4\!|<,m!|<<S4]!|?4}!|?1^O2Q4^fG!|?h9Q4@!|?/5Q48!|?2!#=b-48O4S4_!|P3_O3S4`!|P1!s:$a!|P1!s:$b!|S1_!|S3_!|S+S4cO2S4dO2S4e!|V&`Q4e!s/$aQ4d!|_$bQ4c!|_'_!|_'!|a,_!|ac!#Cj'!|a&f!|a/ff@!|a~!|ac!{ZK!|R'g01QB!#9a%!|]%4!$@v%!{zXg!u/&!{a-47!{a>h!{a3!wA+!{a&!w9$ifC!{ah<Q4?!{a/:Q4;!{a<:Q4;O4S4j!{a3jO3S4k!{a1!s:$l!{a1!s:$m!{a1!s:$n!{d1j!{d&S4oO2S4pO2S4qO2S4r!{g&kQ4r!s/$lQ4q!s/$mQ4p!{p$nQ4o!{p'j!{p,!{r,j!{rd2!{r1!$?-,Q4sf<!{r~!{r&Q4gQ!y?62!y?1tO2Q4tf?!y?e!y6,=Q4>!#?22G!x}3GO3S4u!x}1!s:$v!x}1!s:$w!x}1!s:$x!x}1!s:$y!y$&zO2S4{O2S4|O2S4}!y$&uQ4}!s/$vQ4|!s/$wQ4{!s/$xQ4z!y1$yQ4L!y1'G!y1/!y3,G!y3d4!y31!$Ac,Q4~f8!y3~!y3+[Q!#</4!tf+!y3%50O2Q50f;!y3cO4!s$%!#Tv$Q1`Q2`O1S51Q1BQ5!#G;$!#Vi-Q1j!sH&2!sH$!#V[$!sH1n!sH&3!sH$3Q47!sH3p!sH&4!sH$4!sH/3xQ1r!sE&5!sE$5!t1-!#QZ&eg01Qe!#Y3%O3eO6fG!#ZW$F2RSpB012Fi2G2Rb!s2$G!#Z,&1010!s#$12!s/&!#ZS$i2H2Rh!s2$H!sR+1!sR;I2Rp!s2$I!sREJ2Rw!s2$J!sREK2Rs!s2$K!sR=i2L1a!x+$Li2M3LAY!s3$Mi2N1K!sc$Ni2O3INV!s3$Oi2P2D!v0%P!#]''!u|:!s+$?!vJEQ1d!s1$Qi2R1!t&%Ri2S2m'!s2$Si2T1m!s1$To").
Qed.

(** The stream relation with the "not finished" flag: [zrdf true] also says the stream is not in FINISH_STATE. *)
Definition zrdf (b : bool) (m : mem) (S : Z) (d : dstate ptr) : Prop :=
  zrd m S d /\ (b = true -> ds_status (dd_x d) <> FINISH_STATE).

Lemma zrdf_keep : forall b m m' S d, zrdf b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrdf b m' S d.
Proof. intros b m m' S d (ZR & LV) K. split; [exact (zrd_keep m m' S d ZR K)| exact LV]. Qed.

Lemma zrdf_weak : forall m S d, zrdf true m S d -> zrdf false m S d.
Proof. intros m S d (ZR & _). split; [exact ZR| discriminate]. Qed.

Lemma zrdf_zrd : forall b m S d, zrdf b m S d -> zrd m S d.
Proof. intros b m S d (ZR & _). exact ZR. Qed.

End Instance.
