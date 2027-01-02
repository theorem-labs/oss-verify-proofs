(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0FuzzBase.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 6 of its 198 lines of code are new or changed and 66 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac
  FuzzLib FuzzZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1 Require Import LiaFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks Require Import CkTables.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S0FuzzBase () := KReplay.lz_vm "##3bK47Corelib4Init5Logic2eq01I!s@19Datatypes6option00!sH<4list00I45stdpp9bitvector;definitions2bv00!tM,7Numbers7BinNums1N02!sD=8positive!sKI3K!uCC1K!uCA2K!uCD1!uC>Z01C!sg@DZ_to_bv_obligation_!swA!uoH!uMC!xT3!xn,0C89OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only8PropExec3rdnC:!szh5WorldJSrc_zlib_!sd-_repro1M?loaded_segments!xoD2!wfA7!wf&C;!u8h3GzW2S1:S0FuzzBase3GFX5RO_LO!t1~FX4RO_N!t0~FX8ro_bytes".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Abbreviation RSEGS := Src_zlib_gzio_fuzzer_repro.M.loaded_segments.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



Definition RO_LO : Z := 0x1094c.
Definition RO_HI : Z := 0x11d4c.
Definition RO_N : nat := Z.to_nat 5120.
Definition CTAB : Z := 0x1094c.
Definition BTAB : Z := 0x10d4c.

Definition img_ok (m : word -> option byte) : Prop :=
  forall i, (RO_LO <= i < RO_HI)%Z -> m (Z_to_bv 64 i) = None.

Lemma img_ok_of_hyp : forall m,
  (forall j, (0 <= j < 0x1400)%Z -> m (Z_to_bv 64 (0x1094c + j)) = None) -> img_ok m.
Proof.
  intros m H i Hi. unfold RO_LO, RO_HI in Hi.
  replace i with (0x1094c + (i - 0x1094c))%Z by lia. apply H. lia.
Qed.

Lemma wview_ro_none : forall m x, (0x10000 <= x < 0x16000)%Z ->
  m (Z_to_bv 64 x) = None -> wview RSEGS m (Z_to_bv 64 x) = None.
Proof.
  intros m x Hx Hm. unfold wview. rewrite Hm. rewrite u64_lit by lia.
  rewrite ReproOSegs.rosegs_rec. cbn [find_segment seg_base seg_size Z.of_N].
  replace ((65536 <=? x)%Z && (x + 1 <=? 65536 + 24576)%Z)%bool with true
    by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma store_ok_off_ro : forall m lo (N : nat),
  store_ok RSEGS m (Z_to_bv 64 lo) N = true -> (0 <= lo)%Z -> (lo + Z.of_nat N <= 2 ^ 64)%Z ->
  (0 < Z.of_nat N)%Z ->
  img_ok m -> (RO_HI <= lo \/ lo + Z.of_nat N <= RO_LO)%Z.
Proof.
  intros m lo N Hok Hlo Hhi HN Himg.
  destruct (Z.le_gt_cases RO_HI lo) as [|H1]; [left; assumption|].
  destruct (Z.le_gt_cases (lo + Z.of_nat N) RO_LO) as [|H2]; [right; assumption|].
  exfalso. unfold RO_LO, RO_HI in *.
  set (x := Z.max lo 0x1094c).
  assert (Hx1 : (lo <= x < lo + Z.of_nat N)%Z) by (subst x; lia).
  assert (Hx2 : (0x1094c <= x < 0x11d4c)%Z) by (subst x; lia).
  apply (store_ok_all RSEGS m N (Z_to_bv 64 lo) ltac:(rewrite u64_lit by lia; lia) Hok (Z_to_bv 64 x)).
  - rewrite !u64_lit by lia. lia.
  - apply wview_ro_none; [lia|]. apply Himg. unfold RO_LO, RO_HI. lia.
Qed.

Lemma img_ok_wbytes : forall m (wa : word) bs,
  img_ok m ->
  (bv_unsigned wa + Z.of_nat (length bs) <= RO_LO \/ RO_HI <= bv_unsigned wa)%Z ->
  (bv_unsigned wa + Z.of_nat (length bs) <= 2 ^ 64)%Z ->
  img_ok (wbytes m wa bs).
Proof.
  intros m wa bs Hi Hout Hnw i Hr. unfold RO_LO, RO_HI in *.
  rewrite wbytes_outside; [apply Hi; exact Hr | | exact Hnw].
  unfold in_rng. rewrite u64_lit by lia. lia.
Qed.


Definition ro_bytes : list byte :=
  match rdn RSEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N return list byte with Some bs => bs | None => @nil byte end.

Lemma rdn_ro_rom : rdn RSEGS (fun _ => None) (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof. ltac2:(KReplay.run1z (kr_t_S0FuzzBase ()) [] "#/Sjp%1p%2p%3p%4p%5p%6p%7p%8p%9g0000g000Jg000lg001LS10g001oS11g002MS12Q!s%$g0032S13O1O1S14O1S15O1S16O1S17O1S18O1S19g003WS1:Q18g0049S1;Q17g004YS1<Q16g005<S1=g005ZS1>Q16Q1=O2O3S1?Q!sT$Q!s/?!sj&6MS1@!tf%6kS1AQ1A!tw$AQ!tk%BO1S1CO1S1DO1S1E!u-%FQ!t?&F!t?%G!s|/Q!sw$!s%-AQ!uf'HO1S1IO1S1JO1S1KO1S1L!sr'L!sr%M!sr4A!si/NO1S1O!sZ'O!sZ%P!sZ:!uB%!sY$QO1S1RO1S1SO1S1TO1S1U!sm'U!sm%V!u=:!sp+!tR&WO1S1XO1S1YO1S1ZO1S1[!sr'[!sr%\!ta7!ug$]O1S1^!sU'^!sU%_!sU4!u#$`!sM'`!sM%a!tp7T!td%b!sR'b!sR%c!sR7!xL+!u5$dO1S1eO1S1f!sj%g!sj'g!sj%h!u<7!xG+!u~$iO1S1jO1S1kO1S1lO1S1m!sm'm!sm%n!sm4!yn$o!sM'o!sM%p!t<=A!sY&qO1S1rO1S1s!u$%t!sj't!sj%u!sj7!z1$vO1S1w!sU'w!sU%x!xa=!za$yO1S1z!t9%{!sb'{!sb%|!t}:!yE%!{R$}O1S1~O1S20O1S21O1S22!sm&22!sm$23!sm'!{+>AQ15O1S24O1S2!s0$6!tb$27!ss'7!ss%8!uF=!s+%NO1S29O1S2:O1S2;O1S2<!sr%=!sr'!#3M$2>!yW=}O1S2?O1S2@O1S2AO1S2B!se'B!se%C!tY:2!{B%2DO1S2EO1S2FO1S2G!se'G!se%H!se3!t9%I!sM'I!sM%J!wK=jO1S2KO1S2L!uW%M!sb'M!sb%N!sb7yO1S2OO1S2P!sU'P!sU%Q!z]=RO1S2!s'$S!t9%T!sb'T!sb%U!sb7l!sR%V!sR'V!sR%W!t6:!vO$X!sZ%Y!sZ'Y!sZ%Z!w3:vO1S2[O1S2\O1S2]!s]']!s]%^!xQ:AQ!|x$2_O1S2`!tA%a!sb'a!sb%b!wg4!t6$c!sM'c!sM%d!xu<!{4%eO1S2!#4,$2!#4,&2!#4,$2!#4,621!sR%i!sR'i!sR%j!sR'!#5z6!xp'k!s['k!s[%l!tk:!tc$m!sZ%n!sZ'n!sZ%o!sZ:AQ!~H%pO1S2q!sb%r!sb'r!sb%s!xI9!}B%tO1S2uO1S2v!s]'v!s]%w!w14!sW$x!sM'x!sM%y!sM&!z+82A!ta%z!s['z!s[%{!vM7F!sR%|!sR'|!sR%}!t/'!#8f9!#5<$~!sc$30!sc&30!sc$31!z&:2Q2?O1S32O1S3!#<P$34!sb'4!sb%5!t>7!#?s$36!sR'6!sR%7!sR7AQ1iO1S38O1S39O1S3:!s]':!s]%;!s]4sO1S3<!sM'<!sM%=!u<:AQ1YO1S3>O1S3?!th%@!sb'@!sb%A!sb'!#;/:AQ1dO1S3BO1S3C!sk%D!sk'D!sk%E!z=<2!uN$FO1S3GO1S3HO1S3!#6-&3!#6-$3!#6-:ZO1S3K!tA%!#Bq&3!#Bq$3M!uj9!t9%NO1S3OO1S3!#6-&3!#6-$3!#6-'!#:w3!vD%R!sV'R!sV%S!yt'o!x0:AQ2DO1S3TO1S3U!tz%!#6;&3!#6;$3!#6;:2Q1CO1S3XO1S3Y!sb%Z!sb'Z!sb%[!sb4RO1S3\!sM'\!sM%]!tm9!w|%^!t%%_!sZ'_!sZ%`!va6!tU'!#6W&3!#6W$3!#6W&!#7D85O1S3cO1S3d!s^'d!s^%e!tf6!zI'f!sR'f!sR%g!sR&!uC62Q2u!s[%h!s['h!s[%i!u;7!tY$jO1S3!#6[&3!#6[$3!#6[6!yy'!#DP&3!#DP$3!#DP&!#>t43!|e$!#DY&3!#DY$3!|P72EO1S3qO1S3!#6v&3!#6v$3!#6v6!#8-%3!#Dp&3!#Dp$3!#Dp6!v0'!#7?&3!#7?$3w!wh7AQ2pO1S3x!sZ%y!sZ'y!sZ%z!wm7!v_${O1S3!#6r&3!#6r$3}!vd7!y|&~!sR'~!sR$40!t]7!}b%cO1S41O1S42!sb$43!sb&43!sb%4!te7GO1S45O1S4!#6d&4!#6d$47!yN7!#9Y$48!sR'8!sR%9!sR7!#=]$4!#7,&4!#7,$4!#7,32?O1S4!#7,&4!#7,$4!#7,4!~~%RO1S4>!t%%?!sZ'?!sZ%@!v<93TO1S4!u1&!#FC&4!#FC$4C!x{7!#=s$4!#7@&4!#7@$4!#7@&!#IH+n!tt72!#5U$4!#<R$4!#Fv&4!#Fv$4!#Fv&!vT+!#HV5AQ2O!sd%!#8,&4!#8,$4!#8,6!x`'K!sR'K!sR%L!x`7!#<o$4!#GQ&4!#GQ$4!#GQ63{!sR%!#T<&4!#T<$4!#L642Q39O1S4QO1S4!#8E&4!#8E$4S!w]7!#OD$4!#Gm&4!#Gm$4!#@g32~O1S4!#8S&4!#8S$4!#8S4qO1S4X!sM'X!sM%Y!y#91KO1S4Z!tP%!#U-&4!#U-$4\!sZ:2Q38O1S4]O1S4!}U%4!#8S&4!#8S$4`!x77@O1S4aO1S4!#To&4!#To$4!#To&!#8V42<O1S4!#8N&4!#8N$4!#8N7H!tY%!#8N&4!#8N$4g!sR4zO1S4!#8@&4!#8@$4i!sy7!z9&j!sR'j!sR%k!v8:SO1S4!#LY$4!#8E&4!#8E$4!|/72\!sR%!#8A&4!#8A$4!#8A7[O1S4!xK$!#8A&4!#8A$4s!t]7AQ2eO1S4t!t1%u!sZ'u!sZ%v!w/4`O1S4!#V3&4!#V3$4!#V332mO1S4!#87&4!#87$4!#8743O1!sJ&!s4&!sO%!#HQ4jO1S4!#8X&4!#8X$4!#8X&!#Gp'!{N6HO1S4!#8e&4!#8e$5!#8e&!#Qx'!#R%42;O1S5!tl'5!tg%52!sM49O1S5!#91&5!#91$5!#9142Q45!w%$55!sR'5!sR%6!x47!#W#$5!#Ws&5!#Ws$5!#Ws4}O1S59!sM'9!sM%:!sM45O1S5;!sM';!sM%<!tH612Q2!sS$=!tP%>!sZ'>!sZ%?!uP6!z^&5!#IT&5!#IT$5!#IT&!#A-42qO1S5!#9Q&5!#9Q$5!#9Q4SO1S5!#9L&5!#9L$5!#If33CO1S5!#eY&5!#eY$5!#eY&!#D4433O1S5H!sV'H!sV%I!sV'!#<8&!#;1'!#?X44ZO1S5J!sh'J!sh%K!sM&!#PP44AO1S5!#Jd&5!#Jd$5!#Jd&!#Bk71A!#WR$5NO1S5OO1S5!#Jm&5!#Jm$5!#Yu42!#Y9&5!#9J&5!#9J$5S!t172Q32O1S5!#d^$5!#f|&5!#f|$5V!v#3!sc0!#;^$5W!s['W!s[%X!sR32tO1S5!#Z=&5!#Z=$5!#Z=326O1S5!#9S&5!#9S$5!#9S&!#Ah54O1S5!#Z]&5!#Z]$5!#J?4EO1S5!#9n&5!#9n$5!#9n&!#7I'!#>9'!|J+!#Sh'!#9l'4!#_g31iO1S5!#Kt&5!#Kt$5!#Kt'!#>a&!~A+!#;6'!sq+!#`<'!#4h'!#=h4!#7M$1!z1$c!w;%!#;/&5!#;/$5!{I44!xF$!#;&&5!#;&$5!#;&42Q4a!sy%!#;/&5!#;/$5!#;/&!#9\7!#j<%5!#;8&5!#;8$5!vm'!#\j+!t8-3jO1S5lO1S5!#;<&5!#;<$5!#;<&!#<t52Q!#UN%5!#;E&5!#;E$5p!uD7Q!sR%q!sR'q!sR%r!u;63!#F4$5s!sR's!sR%t!wY3!t//!#Zj%5!#;o&5!#;o$5!#;o&!#`l44>O1S5!#;x&5!#;x$5!#;x&4!#Lk7!#M?$5!#<-&5!#<-$5!sR44!|j$!#kM&5!#kM$5!#kM65!#@2$5}!sR'}!sR%~!sR&!{^+!xg+!#`%45cO1S6!#]\&6!#]\$6!#<j&!#;b'5!#s<4AQ1AQ4]O1S6!#HI$6!#;x&6!#;x$6!#;x&!wp,!#5t'!#^e4rO1S6!#<6&6!#<6$6!#<632RO1S6!#<1&6!#<1$6!#<1'!#:h&!#Q5+!#BZ42Q5!#6N$6!#<Q&6!#<Q$6:!s[=A!|b'6!#<_&6!#<_$6!#<_&!#;`'!s[,YO1S6!#n-&6!#n-$6!#LV'_!th7!#7\$6!#O;&6!#O;$6!#O;&3!#3s4!#n~6!#N4%6A!sm'A!sm%B!sR34!sM$C!sM'C!sM%D!w<45O1S6E!sM'E!sM%F!sM'!zZ8!#5+$6!#O_&6!#O_$6!#O_'!#:['!#W0&!#lL+!#eN&!{/,!y`'!#6}'!#aW'!#_,'!#kp'!#i18!#:x$6!#PX&6!#PX$6!#PX4kO1S6!#PS&6!#PS$6!#9@'!x\'!#gB5WO1S6!#P`&6!#P`$6!#P`33^O1S6!#P[&6!#P[$6!#P[&!#8C'!|/6IO1S6Q!s_'Q!s_%R!ub6!#S<%6S!sR'S!sR%T!tZ4XO1S6!#>`&6!#>`$6!~H'!#j~5!sV$!#>[&6!#>[$6!#>[&3!$$b9!yz%!#a<$6!#bk&6!#bk$6!#bk&!#f043xO1S6!#bt&6!#bt$6!#`W33BO1S6!$#O&6!$#O$6!|j424O1S6!$#O&6!$#O$6!#pS&!#if45TO1S6!#Qb&6!#Qb$6!$#S33KO1S6!#=P&6!#=P$6!x3'!#5W'!#b^+!~S5AQ!#T3%6!#=p&6!#=p$6!#;~&!#7''3!#VC65NO1S6hO1S6!#s3&6!#s3$6!#=G&!#kY'!#eK'!#F|'!#8_44lO1S6!#cl&6!#cl$6!#Id&!#M|'!#F^'!#>U'!#OG'!#=['!#JB'!#BV+!yj4!#97$!#>z&6!#>z$6!#7#&!#I^'!#qw5A!$+B&6!#?'&6!#?'$6!#SJ7!#@l$6!#?'&6!#?'$6!#:9&!#D['3!#I8<3FO1S6!#?A&6!#?A$6!#?A'!#51&!w5+!#QI+!~e'!#KE+!#Xt7!#yz$6!#?n&6!#?n$6!#T_3!xb%!#?e&6!#?e$6!#?e'!#_:'!#5`6!#}R%6!#?n&6!#?n$6!#;x&!#Jt'!#DS+!#^%62tO1S6{O1S6!#Tp&6!#Tp$6!#Mp332O1S6!#T^&6!#T^$7!v;'!#DN+!#=T&!#Sq7!$+:%7!#Tl&7!#Tl$7!|''!#\f+!u-+!$6o4JO1S7!#@5&7!#@5$7!t<'!z[,!#|K4A!#x|&7!#@1&7!#@1$7!#@1&!#GN'!#BT'!$+J5AQ3NO1S77O1S7!#gg&7!#gg$7!w}'!~E+!~W+!#eB'!#9v'!#xN'!#FO'!#^~'!#r?'!}G+!#Ef'!$'c52Q!#sj%7!#hr&7!#hr$7!#hr&!#?H+!#IH'c!s/4!#_%'_!tf3!t9+2DO1S7!#iY&7!#iY$7!#6x&!#H;'!#DR'!#]r'!#fA52Q2_O1S7>O1S7!#Ac&7!#Ac$7!#ix'?!tl3!#r:5AQ!#`D%7!#Ac&7!#Ac$7!#Ac&!#?~'!~,+!#Jc5A!#\J$7CO1S7!#X'&7!#X'$7!#@:'!~e+!#4|4~O1S7!#X=&7!#X=$7!{#'!#8Y'!wR+!#[-52!#hy&7!#XT&7!#XT$7I!t}639O1S7!{v$!#@{&7!#@{$7!w5+!#C^&!}F+!#]B'!#?2'!#@6'!#u2'!#bq8kO1S7MO1S7N!t<'N!t<%O!uQ'!}4'3!#P>4!vt$!#Xx&7!#Xx$7!{27!#o{%7!#Xx&7!#Xx$7!#|c3!#sK5AQ!#d_%7!#kV&7!#kV$7!th+!#@3&!#D+'!#vE52!#ga&7!#kv&7!#kv$7!yL'!#OY'!#>U'!#pc'!#hY8XO1S7!s'$!#Yh&7!#Yh$7!zY'!#39'!#s`438O1S7!#Yz&7!#Yz$7!#Yz&!#x&'!uR+!#ok52Q!#ap%7!#Z9&7!#Z9$7!#3z&!xc+!#_O+!#Z{4A!#d]&7!#ZY&7!#ZY$7!#7a&!#Ap'!#3M'5!#l]61rO1S7aO1S7!#C$&7!#C$$7!$CU6!#S,%7!#C,&7!#C,$7!t%+!zy+!#=X&6!#ej32SO1S7!#C$&7!#C$$7!#:X4!#9r&!$:=52!#WC&7!#Z5&7!#Z5$7!xc+!#5Q&!#9B'!vd+!#C7+!#\o'!#V732!y9$!#Z]&7!#Z]$7!sq'!#Q_'!#4~+!#6q&!#9^4!~Y,!#J+'!#CR&!ws+!#4:+!#\E'!tj'!#;@'!~3+5!#4236YO1S7l!t|'l!t|%m!t4'!v^'!#3g'!#gp'7!}q45=O1S7!$9x&7!$9x$7!#P#'!#P]'!$@%6!#\K%7p!sd'p!sd%q!sR&!#T%'!#3A'!#g9'!|z6UO1S7!#qZ&7!#qZ$7!|&+!#=n'!#uA4fO1S7!$'&&7!$'&$7!$'&6!#}Y%7!$'&&7!$'&$7!}~+!#3Z&!#f3'!#DF'!#Pt'!}[+5!$@+312Q!#Zl%7!$;~&7!$;~$7!$;~&!#DF'!#39'!#A$'!#4v'!#g1'!#Gk'!#Rh'!#8?'!sw+!{B+!#T<4!#=|$!$<{&7!$<{$7!#<+&!#J<'!s/+!#QC'!$+S7!#Q;%7!#F/&7!#F/$7!#sy'!{J'!#S]'!#dW5DO1S7!#FJ&7!#FJ$8!#>X'!#3H'!#47&!#<<'!#XH+!s8+]!tF3!#F9'!~V+!#O&+!x{'!#J+'!#l0+!#6'&!#5$+!#F?&!#H&'!#^O'!#pQ'!#Fl'!x>,!#Vr32KO1S8!#H@&8!#H@$8!#v-4eO1S8!#G}&8!#G}$8!#G}3!#]\+!#6o&!#]#'!#I3'!#4T'!$'j5dO1S8!#HM&8!#HM$8!#HM'!td'!w-+6!#Y94A!#a1&8!#ax&8!#ax$8!#8?&!{1+!#^j41!u\$!#aj&8!#aj$8!#e9'!#=Y'!#=t'!s8'!#@_'!#3['!#Do+!#4J&!$&P'!xz+!$,7'!#4#'!#Eh'!#Po'!ub+!$<$77!#c8$8!#c8&8!#c8$8!w%'!{L+!#9w'!#Qp+!|V'!sS+!#Tq'!#R~'7!#C-33TO1S8!#cw&8!#cw$8!#8u'!uY'!#Tz'7!#to67J!u+%!#IL&8!#IL$8!#IL'V!t`3!sd0!#D/$8!#IC&8!#IC$8!vY'!#A/'!#h%'!#Wf'!#7<'!w@+!#f&'!#Xt'!#7r'!#ET'!#3x'!#Mr'!#n&+!#G]'!#Iw'!$@:6!$Qc%8!#e\&8!#e\$8!#e\33GO1S8!#e\&8!#e\$8!#e\&!#<b+!#P;'!#7='!y444FO1S8!#er&8!#er$8H!sq34!#6V3!#ei'!#3i+!sS'8!|@5AQ77!uS%!#eN&8!#eN$8!~<+!#ZJ67!v0&!#K_&8!#K_$8!#67&7!$NL6!yN'!#eX&8!#eX$8!#FM'!#C&'!#^C'!{0'!$TS+!xh'!$=O'!#<r'!tK+!#WC76!#N8$8!#fV&8!#fV$8!#<`'!zj'!#DF'!#O#'!#d1'!#9%'!#Q\'!#P5'!$Qj'!ug0!vy&!#g9&8!#g9$8!#g961]!sR%!#g9&8!#g9$8!#O,&!#R9'!#C-41fO1S8!#gK&8!#gK$8!};'!#:}'!#L$77!#x4$8!#gY&8!#gY$8X!sR64!#GC$8!#LQ&8!#LQ$8!#F+'!|n'!#K2'!#qf'!#`8420O1S8!#Lc&8!#Lc$8!$#_'!#6}'!#AQ&!$M#'!#U:+!wT'!#EN'!#d2'!#TE'!#=<'!w:+!$UR'!$S/'!#G:'!#bH'!|u+!|l+!#Dw'!$Kc52Q6h!v7%!#N:&8!#N:$8!#3R&!#IX'!#B\+!#4K'!#D;'!#:3'!{6'!#>X'!s/+!#de'!#Ar'!#_B'!#He'!sA+!#:r'!#<o'!#7|+!#h}'!#=}&!#GX'!#bC'!{m,i!s/3!$Ro'!}$,!#yr67M!v4%!#PY&8!#PY$8!#5A'!#L0&!{J,!$:V4EO1S8!$'q&8!$'q$8!$`@4LO1S8!$`@&8!$`@$8!#~R&!}d+!w&+!$;@41A!#3$'e!sm'e!sm%f!sd'!#95'k!um3!sA+!|{+!$%]71A!#C6%g!t8%!#Pt&8!#Pt$8!#3\'!y=+!#F43!su+3NO1S8!#PY&8!#PY$8!th+!w''!|`+!#tf+!y[+!{:+!s/'!$#t+!wO'!#KN'!|`+!#7B'8!$KM6!#3U&!#PC&8!#PC$8!#PC'!to+X!to4!#Ns'!tx'!#>,'!$PJ5A!#6/'!#Pc&8!#Pc$8!#Bj&!|;+!t#+!#T>462O1S8!#Pg&8!#Pg$8q!sV3!#5/+`!t'3!|Y+!$;M5yO1S8!#Py&8!#Py$8!#qK'!#Ou&4!#8#3!#Rv'!#Z['!#Dt'!#Jg'!#6s'!$PP'!#AJ+!#Ae'!zB7!}L'!#R$&8!#R$$8!#3|&!#;N'!#4H'!#MQ'!wq+!#Ed'!#;W'!|z+!#~a+!|&'!#FB'!#5e'!xj+!#EF'!#@K+!y6'!#Mc+!#Ch&!#Q1'!#K}'!#y:'!#DX'!#Qy'!x2+!v|,!$?f'!$fr7!$uq$8!#Tb&8!#Tb$8!wk'!$#E'!#|:+!}Z+!#8`6!#AV&!#TP&8!#TP$8!#>d&!#9X'!#L3'!};,!vE'!#Cj'!#QN+!$3|6!#3S&!#T1&8!#T1$8!#8;&!#CO'!#Nw'!#6n'!zK+!#Db'!#Og'!#3w'!#e1'!#Ba'!#Q;+!#M$'!yA+!$+''!tx43?O1S8!#U-&8!#U-$8!#<{'n!tj3!#HW5A!#MF'!#U3&8!#U3$9!xS'!xw+!#8A'!#Ij'!$Na52!#KR&9!#SF&9!#SF$9!#_T'!#qq'!wR'!$8P'!#5^+!y1'!#IL'6!$Wc7!$SR$9!#T2&9!#T2$9!#KH'!#X]'!}l'!tT+!#7|'!}7+!#IQ+!wv+!#9o'!$h|3!$F/'!$U~'!#mV+!#H@&!#[B+!#43'!}@+!#b+'!#3y'!w|'!#7P'!#R_+!w>'!xx,!#9\'!#QL'!|H'!#=^'!#9S'!#S=+!#3;&9!#@x3!#4O'!|[+!#M\+!sS'!#@x+!#_['!#Az3!#P@'!#^c'!$5l'!#8G'!#Q0'!#]L+9!tU3!#Dm'!#];'!$C7'!v++!#E]+!#?3&!zD/!$X&%9!#Y/&9!#Y/$9!#5+'!~^+!vX'6!#Fy3!#8L'!#=l'!$%+'!#@r/!#F$$9!#YS&9!#YS$9!#s<'!#6l&!vi+!#Yn'!}b+!|s,!#N8'!#=u'!$=d'!#UY'!#\7']!sA3!#8L'!#Yt+!{s'!#zx'!#5~'!$7=42!#Rj3!#O^'8!}752!#L+&9!#[e&9!#[e$9!#[e3!}@+!#<7'!#6v'!xu,!yw'!$3g'!tB+!#5~'!#Lt'!%-K'!#=x'!|++!#NR'!x[+!ye+!sw+!#LV'!#q%+!#lj'!#7^&!#MF'!#;u+!wu'!zC+!#4`+!#i+'!#R-'!{3'!#_C+!#z\34^O1S9!#]@&9!#]@$9!#aC'!#3t'!#Lc'!#4I&!#7y'!{-+!#D'+!$Aa3!ys+!#4v'!#:g+!#jM'!#]F'!#K|'!t:'!#sd'!ys+!#B4+!#4m&!$LT+!zH+!#Xo'!#ZI&!#5T'!ys,!sS'!x&+!#3G'!zc,!#M8'!#;i&6!#3G3!#E'+!#;9'!vY+!z@+!#Lv4pO1S9!#`F&9!#`F$9!$DG38gO1S9!#_~&9!#_~$9@!u03!#DG'!#9t'!#@w'!z|+!#Bh+!u#'!$-|'!$C;+!#Hx'!#ao'!#>l&!z|,!#F9'!#8N'!#F0&!#=;'!#e^+!#ey'!ux'!yS+!#C='!}g+!sw+8!#l/3!ui,!#>F'!|/+!#BO&!$A<'!#Dc+!#Ee'@!tC3!#RH+!~{+!{`'!#6:'!#k<'!#<M'!vY+!|5+!#<;'!{E+!yA,!z:'!#i#'!#`j+!y\+!#5J'!#<_'!$h|'!$?^'!~{'!#?m'!$,{+!#H}'!{3+!#;9&!#=='!#7N'!$=8'9!#8b3!{3+!vk+!#U''!#=='!#Im+o!tU3!{i+!w@,!|P+!#?w'!za'!u<+!$AQ+!%IME!#MY'5!#Yh3!#7='!#Mt+!#[}'!w7'!yz+!s/+!#3_'!|A,!y;'!#o+'!#Bk'!#lu'!#5Z'!#<{'!#H/+!#Si'!$7+'!#5?'!za+!y%'!#hv'!zF+!{?+!#d,'!$:E+!}L+!{c+j!t$3!#~X'!ty+!~r,!sn'!#5c'!#8~'!#ka'!#v1+!#9\&!#C-'!#ED'!$YI'!v5+!#r_'!#`u+!#Ar'!#Sz'!#G,'!$DO'!#oX'!#Yv'!z''!ty+!#a\'!#CI'!#>\'!#w3'!#Cm'!#R-'!$I3'!$5B'!%8#+!}U+!#;{'!$TF'!ur'!xx+!#ZM+!#gX'!#A+'!#U~'!|n4!#\r'!#};+!ui+!#A5'!#by'!#3k&!#Gc'!#Z8'!#U`'!#9>'!#TV+!#7|'!#Y@'!vk+!{?+!#;f&!#@a'!$?_+!s/'!$4t+!s8'!#;T'!|w+!#4['!#CK+!#3}'!#Al'!#J3'!#bz'!#ao'!yM'!#Ro+!#?z&!#{z+!sw'!u`+!$%o'!#DD'!y_+!u<,!$'Z'!$<Q'!xT'!{H+!#e8'!#T'+!#6q'!~<'!#NM'!uE+!$%^+!$g+'!#^m'!$Av3!#L7+!#~w'!#mm'!#ew'!|A'!#3+'!$>U'!#Si+!#X$'!{H'!#Yr'!#=I'!#Ek'!#B}+!#I3'!#Cg'!#5K&!#U['!#:L+!#F-'!#Lv'!#FR'!#=v'!#Ii&!#:$+!|/'!#J5'!#M#'!#rl'!ui+!#>]'!#Y=+!{c'!#F-'!$k''!x]+!#?D'!v}+!#x<'!{l+!#9w+!#TF'!~3+!#TO&!#7|'!$&7'!#eQ+!yD'!#4@+!$PN'!xT'!#:g+!#]h3!$R5+!v}'!#3P'!#=['!#=v'!$;[+!w7+!#OY'!yV+!~&'!|8+!#5#'!$O,'!#;{'!$I>+!#UI'!$QD'!~W'!#98+!uW'!#Nj+!#?V'!#4v'!#=v'!y;+!#T}'!#mQ'!~i+!uE+!#H/'!#59'!#6M'!#UR'V!sA3!vt+!|w+!#>0'7!#J33!#RD+!#:g'!$3i3!uE+!#Qp+!$0U'!|S+!vb+!#Ji&!#j='!$fl'!#a;+!#L7'!#@j'!ty'!#T,+!#rI'!#Mr'!~r+!$60'!#^'3!$#w'!#Qy'!#_]+!#V]3!ui+!#=-'!#;N'!|A+!#4I'!#^Y+v!sA3!$+g'!#>f'!#9/'!#R'+!#Ac'!#~y'n!se3!#:g'!#=-'!#>f+!#eK'!#Yl'!#Cp'!#>f'!#dB'!#C:'!#_e'!$5q'!{6+!#HV3!#@F'!$Xb+!$82'!s/+!#86'!tp+!#Au'!#3P'!vk+!#XZ'!#^d3!u{+!#Te'!#PH'5!#L$31!y%4!$-a+!#;r'!#fs'!sJ+!#Ug'!#?D'!$$0'!wR'!%=W+!#Fv'!w7'!#Hz'!#98'!#tI+!z='!$>l+!#T5'!$,x'!$`o'!#uw'!#=-'!$Om3!$nh+!#<Y&!#=-+!$0/'!#Zy'!xK'!#=-+!#as'!$/='!#b6'!{Z'!z|+!uW+!#=-+!#4I'!$5:'!$C3'!#b,'!#\b'!zs+!#::'q!tU37!#^03!#C^'!#a|+!z'+J!tC3!#A~'!$D2+!#<Y'!x9'3!sS4!|A+!$f6+!#R|'!#|o'!#Rj'!#Wz'!}p+!#cw'b!tC4!ur'!#9w'!#>K'!#<Y'!#5#'!$$8+!yD+!#7O'!#H;'!u<+!#?q'!#[:3!#6_'!#6q'!#=-'!tU+!#h#+!#>K&!#50'!#N++!#6q'!#S?'!wR+!$I,'!sS+!xB+!xf'!$o>+!#\E'!#8c'!#OR'!#w_'!#=['!#8?&!#>f'!#@F+4!s\3!#9/+!#@F'!#9e'!#CC'!#:U'!#[:'!{Z+!$Vo'!wm+!#zV'!#<k'!#\{'!#7X&!#C^'!#N5'!$_$+!#4v&!#5K'!wm,!#C1&!#50'!#E>'!$NB+n!sS3!#>]+!$,f'!#Pf'k!se3!zX,!#3k'!#SH'!za'!#Z2+!#Mi'!y;+!#;N'!#\H&!#>T'!%6\+!#;N'!#8~&!#JH+!wR'!#=-'!#VW'!#\Q'!#iO+c!t$3!y;+!#hz+!{,+!#N5'!#mg'!x#+!~i+!$Ql'!#Te'!uE'!#@F+!#AQ'!#7|'!vb+!u{+!#Ek'!#Cg'!#8,'!#74&!#Ia'8!#O73!vP+!#8Q'!~{+!#Bw+!#=I'!$Tc'!ui'!$Et+!s8+!#@X'!#Q;'!#6z&!#V<+!#4[&!#rz'!#\H+!#HM'!~&+!#:g'!#E>'!#Fv'!wm'!#D`+;!sw3!$%:+!z'+!zs+!#pd&!%JI+!w[+!#?h'!$mA'!#kx'!#n}'!#A,'!#<t'!#>f'!$/A3!$]W+!#kK'!#<>'!#3+'!#TJ'!#B\'!uN+!#uJ'!#Lg3!$7V+!#U:'!$&j'!z''3!tg4!%S-+!%4:'!$55'!#T/'!~<4!#9J'!#6M'!#A?'!$Bb+!yh'!#=-+!#@|'!x]'!#9J'!$xr+!#>B'!#^U'!#g1'7!s83!#5K'!|w,!s8+!#3}'!vG+!{,+!$?C'!#Hz'!$_='!#gC3!#lJ+6!s\3!#A~'!|A+!~<+!#FR'!#mp+!#7'&!#pC'!#Eb'!#C^'!$T:+!~3+!uE+!#R4'!wd'!#hN'!t$,!$o4'!{c+!|J+!~3+!#jI3!vG+!#Hz'!#8Q'!#UL'!#up+!wv'!#SH4!#oP+!$6b'!#;3'n!tU3!~{+!#3k+U!sw3!#47+!x#'!$10'!#|j+!tL+!#J6'!|e'!#VE+!#H;'!#TS'!#=-'!#<>'!#=m'!#7''!$4t'!$6`3!vP+!#9e'!$#1'!#Ij'!#:U'!#JQ'!#t,'!$]34!%Dl+!uE'!#9J+!#f\'!#}@'!#O-'!#b]'!#Up'!#Lp'!#8l'!#Fd'!yD'!u`+!#ZM'!#SH+!ty'!#]w+!#5#'!#Z_'!#oJ'!#Z%'!w@'!$@u+!zF'!$XI+!#M&'!#<b'!#9n&!#R4+!t1'!#8Z'!#;N'!x#,!#5B'!#{G'!#D<'!#K/'!%>I'!#62'!#BA'!vP+!#Xv'!#3t&!z=,!#Om&!$FP'!#;r+!#C:'!#3Y'!$pc'!#5f&!{H,!$Cr'!#eu3!#@F'!v5,!#?;'!#QM'!#?D&!$,|4!#Eb'!#O[+!vb+!#G9'!$:]'!wI+!v5'!#<k+!{?'!#Qh+!#p^'!tp+!#Wk'!$IV'!#UC'F!sS3!#E>+!#F73!#g$+!#W}'!s\'!#uz'!#F7+!wd+!#y1'!#?D'[!sw3!$%S'!~`+!%oj+!#HV&!#>o+!#Yo'!uE+!#rt'!#}c'!#Mr'!#aI'!#Ov'!#t#'!zX'!#FR'!%47+!#6M'!$7b'!yq+!#;N'!#5T'!#i>'!#8u&!#7=+!#6h'!#35&!#Hz'!#i5=!#xS+!#<P3!#50+!vP+!wI+!#;N'!u`+!#<P'!#5]'!#WP3!%|u+!$RL'!#eH'!#pU&!ty+!#>f'!#Al+!#BS&!#ch+!#lV'!#bT'!#M&'!#Tw'!#Zh'!#PK'!#<Y'!#=-'!#>f&!#@F'!#;W'!#Q;'!$Fb+!zO+!#5T'!#}K'!z4+!$8A'!s\+!#7a3!#jm+!#5]'!#P#'!#4-'!%>C'!w7+!#X-'E!s/3!#gU'!%YG+!y2+!yV+!#6h&!#Xd'!#s-+!{Z+!zs'!#G0+!#=d'!$Pi'!#_W'!xo+!#D33!$Fu+!#bK'!vP'!$2e+!#F-'!#CC&!}L+!#;N'!#yC+!#_r'!#>f'!#M<'!#py'!#\?'!t$+!#Z_'!#HV&!#Cy4!ty+!z=+!#AQ'!#y^+!#>f&!#9e'!$70+!#9e3!#v=+!#X7'!#_r'!$nz'!{Q5!#C^'!#=I'!#b#'!$,73!$g^+!#Tw'D!sS3!{,+!${{+!|J+!#3G3!ty+!#8?'!#C^+!v}+!$g/'!#]\'!#Lp'!#[X'!#7='!#35'!vk+!#gp'!$#a'!uW'!#3+'!#gU+!$Il3!#lq+!v}+!x0'!#74'!v}+!#BA+!$,I'!t1'!#>f+!tC+!$/q'!#bB'!#QD'!#=-'!#Y]'!#L$'!#:g'!yV'!$:Q+!y2+!#=-&!#w,+!#:y'!#4d'!#>f'!y_+!#Q%'!#Vi'!vY'!$h1+!#@a'!#8,'!#rP3!$1c'!#IO'!$e=+!{,'!#iG'!#I''!%Fa+!#9w'Y!s\3!$16+!#yL'!yD+!#Qz'!#C^'!#ec3!#q&+!#^C'!#;W'!u{+!#qE'!#3>'!uN'8!#sI3!vP+!#Fv'!#EY+!wm+!#QV'x!tC3!$_b+!s8'!#;N'!#{Y'!#Wk'!{l+!#=-+!x9+!yD+!u3'!$ur+!#IF'!yV+P!s\3!$tm'!#jI+!w7+!#>f'!#B\'!#8Z'!uW'3!#?D3!%R++!#W>'!#@F'!$cU'!#lq'!t$+!#8Q'!z4'!#IX+m!tU3!$EC+!}U+!v5'!$HH+!$\''!$:u'!za+!#3+'!#9/'J!se3!%WZ+!xf+!v+'!#DW+!#5o'!#Ke'!#5x'!#3Y'!vk+!v+'!%j7+!#Gx'!#Fv&!$@c+!$7fE!#<++!#gL'!#a@'!xo'!#<++!#::'!#8c'!x9'!#?V+!}1+!y%'!#DN'!#QV+!#IX'!#7''!#hW'!%3h'!#U:'!#lD'!#9J'!~3'!$yg+!#D`'!tg'!#va+U!se3!$m;+!$>}'!#g$'!s\'!#XI+E!t$3!#ME'!{c,!{6+!xx'!#I='!&4d+!#t#'!#pL'!|e+!#Lg'!#~;'!~{+!#x\'!#Q_3!#on+!#Cy'!{Z'!#]e+>!tU3!#F-'!$2J4!#{>+!#^:'!#;`'!#Om'!#3Y'!wI'!$/z4!$Lc+!}^'!#5]+!$:6'!t1+!#^y'!#k#'!#DE'!~{+!#@''!~<+!#TJ'!}p+6!sS3!$7#+!#fw'!#Lp'!#wZ3!#>B'!$XK+!tL4!$Wd+!#Cy'!#3}'!#Om'!#wu'!#G#&!|S,!#Z23!#4d'!$'{+!#Z;'!#D`'C!t13!#`}+!#Om'!#6_'!#Om'!#v='!#kK'!$:?'!u<+!#>9'!#Om&!#_N'!$,-4!z4+!#7='!xK,!#xn'!#A?3!#D<+!#<P'!#W>3!$<L+!y%'!#>K+!#3}&!$<L+!$LQ3!#;E+!}^+!#::'!$[~'L!t13!#KA+!yV+!#]w'!#pL'!~i+!#HM'!u3'!%%Q4!#6D'!#98+!$$c3!%4N+!{Q+!%V\'!#<G'!#6_'!%UR'!#eZ3!#Q2'!$-K'!#rY+3!t$3!#s@+!{H+!#4v'!#9\'^!s83!wI+!#>0'!%Q[+!yq+!#eQ'!#E5'!vG+!#VW'!$sp'!$>5'!#50'!#IX'!#@s3!$Zm+y!tU<!$16+!#C$&!#>B+!#DW'!#:g'!#DW'!#47'!yV'!~E,!#WG'!#`53!#5x'!%Q++!#]w'!yD'!#9w'!#Bw'!#s-+!~i+!$W@'!#<Y'!$CZ'!$sb'!#ds'!#}T'!ui'!x]+!#H_'!$@x+!}$'!$I0+!#sm'!#M{'!yV+!{u'!yh+!#eH+!#`t'!#xe'!#9w'!#86'!#^U'!yD+!#p^'!#Hz3!%ss+!#hW'!#OR'!#35'!#ZM'!#Z%'!#W>'!wd'!#9S+!#oA'!u3+!$Dn3!$4<+!u`+!~E+!#lD3!#Te+!#@4'!#G#3!#KS'!sA+!#KA'!#E>'!#qN'!#m4+!#vF'!t:'!$'<+!}p5!#IF'!%4M'!$<1'!$_>'!w7'!#]/+!$G5'!#Nb'!v5+!xx+!s/'!$o:+!#Tn4!#6h&!#CL+!#lh'!#:C'!tL+!za+!v}+!#=-'!{H'!$2n+!#sd'!$sl'!#{>'!$,@'!u<+!#=-&!|w+!#JH+!ty+!#9/'!#:g'!#DE'!#3b'!#XI'!w-+!#j@'!x9+;!s\3!&`U+!#{>'!#:L'!yM+!#MN'G!se3!%7d+!za+!$FN'!|\'!$ca+!$&^'!#^p'!#G#'!#_&3!#U$+!#E+'!#6z'!#RX'!#OR3!%5q+!#TA'!#k0'!#4['!#q<'!#L1'!#pg'!$Qd'!#Fd3!#=m'!#X['!$I]+!#xS'!#<b'!#7O'!#;N'!|J'!#K8'!#Q%+!$55'!#Up'!xK'1!%yV3!#Ly+!#v='!#?z&!#|7+!#<t'!y%'!%U&+!{u+!$l['!#A?'!#4@'!#LL'!t1'!u`,!#DE'!v+'!#59'!t1,!#7''!yV+!uW'!&N%4!#8Q'!#hN+!vG'!#:y'!$zG+!#{b'!#EG&!#`k'!yM,!#Wt'!#G#'!#nc'!$#F'!$++'!#3k'!xK+!|J+!#Kw'!#:1'!#wZ'!#q<'!#Q_'!#BA&!%,l+!x#'!#>9'!#]n+!#qr'!#UC'!#9w'!#Rs'!$#s'!#i}'!#eZ'!#G#'!#74'!vG'!$6I'!#\l+!~{+!#eQ'!#_<'!#>9'!#Qq'!$2w'!#Fd'!#bf'!#=['!#^p'!#nu'!|8+!#@F'!xK'!#6_'!#5K+!#@''!%Xn'!#R4'!|J+!$0='!#R''!vb+!#;`'!#J?'!%LR'!s\+!#D`3!ty,e!tL3!#Od+!sJ+!#[|'!$-0'!$nV'!%B^'!u<'!xx,^!tU3!$>t+!#i5'!#@F'!vG+!#XI'!#Yf'!#oA3!$WC+!$Z['!$%A'!#3Y'!}1'!$I94!}C+!#`k+!#W5'!xo'!#Hq'!#?;+!#c2'!#CL'!yz'!#>9'!%SC+!~r+!#;<&!#JH+!#8,'!zj+!#HM'!ui+!$9s'!#[j'!tg'!%$#+!t1'!#D<'!#UL+!#@s'!#NG3!#[X'!$|3+!#4@&!#ik+!#;N'!t^'!#`}+!z='!#3G'!'$W+!sJ'!#IX+!#9A&!#6_'!%W\+!#eu'!yz'!#D`'!#KS+!#8Z'!#3t&!#Fd'!$-9+!#zr'!$L,'!~W+!#@j'!tU'!$AD'!%9{+@!tU3!#h3'!$B|+!#T/'!yD'!#bT+!$CZ'!#3k'!#=m'!#<+'!$&$'!#OR'!#;N'!#Q;'!#7F&!#AZ'!$1~+!#Wb'!x#'!}g,!{H+!{Z+!#mj'!#JQ3!#35'!%Nd+!xo'!#X@+!#=I'!#UL'!#kB'!|n+!#9\&!vk,!~`'!#I'+!#Wk'!#Cy'!#\H'!#E+'!w-+!#Cy'!#]e'!{l+!#Ju'!$AD'!w['!&0R+!#cz'!#]/'!#Go'!#5o3!%|E+!#D{'!$0F'!{6+!#g:'!#WY'!$Ix'!#=@'!#Sc&!xT,!#Fv'!#6D&!#7|+!#ch'!#:y'!#`k3!#AZ+!sS'!#OI+!t1'!#u%4!#8H'!$Yt+!#t9'!x0+!#NG'!~E+!#CU'!|w+s!sw3!%3P+!#}f'!#5B'!#ik'!#dX'!%7%'x!s\3!#LU+!#zE'!#S,'!#qr3!$CH+!s\'!#>x'!&Uo4!#H%+!tL+!$5t'!#C:'!vt+!#RX'!z|'!%$24!$[x+!#J~'!#;W'F!se3!#AZ+!t1'!$MA+!yh+!tg+!#}0'!#Zq'!s8+!#^$'!#8,3!&7/+!#^$'!#3k'!w-'!#vj+!s/'!$+Y+!s\'!z=,!t1+!{,+J!se3!%48+!#M`'!tU+z!s/3!$WU+!sS4!#bK+!%`0'!wI+!#py'!#M<'!#lD'!#h3'!#B/'!#6%'!#7O'!v}+!#d|'!#47'!u3'!#k9'!#ch+!#Zz'!#Qh3!&hf+!$d#'!y%+!#iP'!#\?'!y%'!$n_+U!t$3!}g5!#ad'!#xA+[!s83!$Ey+!#o/'!#@j'!|A+!'5z3!#6D'!$[9+!$5+'!#VE'!#ZD'!#:g'!vY+!#HM'!~`+!#98'!#J~'!#`}'!#ds'!z'+!#NG'!#4-'!$;S'!$-]'!w-+!%{/'x!tC4!|J+!w@+!#H2'!#;<'!#=d'!#p1'!#I''!{H'!#H_'!$U~+!#mF'!#b9'!za'!%$M+!#Zz'!u<+!#dF'!#fw'!#uz'!$>P'!#>9'!#35&2!$4&3!#ch+!#Wt'!#J~'!wI+!#Di'!v+'!$>b+!w@+!#6;'!vk+!v>'!#gU+!#4m'!#A~'!#hN'!w7+!za+!#@|'!$0|'!se+!x#'!}g+!#Cp4!%0]+!#4I'!#?h'!#62'_!s83!x#+9!}p4!#Di+!#Ia'!%12'!#PK'!sS'!#AQ+!~E+!x#'!w[+!$=<+!v>+!#b]'!#iY'!#wc'!#BA'!$'3'!#RX'!#7j'!#@X'!ur+!t1+!%7b'!#@''!#^g'!#qW'!#3P&!'$-+!vP+!s/'!$Ba+!#K8'!#}]'!{H+!#>x'!#35'!#59'!xT+!#bx'!#;W'!#kK'!zX+!#SQ'!#X@'!#Yf'!$/2'!#D&'!#y1'!ur'!#>x+!#3+'!#z`'Q!t13!%<Z+!x0'!#c_'!&IZ+!#X@'!#9e'!}g+!s\'!vk+!#D{'!wd,!vG+!#Wk'!#xe't!tC3!#m'+!#ma'!#i+'!#VE'!#EY'!sw'!#35+!#Bw'!#Mi'!x0'1!#{53!vk+!$@#+!~`+!$Pt'!#u2'!#BS'!#I''9!tC3!$#a+!~r+!#6h3!~`+!%ks+!#\l'!#4d'!s\+!#?2'!#8H'!#x\'!#Rs'!#uh'6!s83!$O`+!#p:'!#Dr'!#jd'!#VE'!#mX'!v++!#3}&!#5#'!&_Z+!sw'!#G0'!#Jl+!#]S'!#?2'!#j@'!#e~'!#}0'!%3l'!$E13!#J,'!$6-+!#Ij'!$4&'!vP'!$5b+!%1_'!zX+!&'K'!}$'!$<L+6!se3!$9F+!#jd'!#^$'!x]+!~3'!#^g+!$g,'!xK'!u{+!%Z]+!#Be'!#T/'!#7s'!#\Z'!$Fr'!t:'!%Q`+!#T\'!x]+!#3b'!|n'!xK,!#O-'!t:'!#WG+!$0X3!#A?'!#H%'!sA+!%`%+!xK+!#3P'!%ZT'!v>'3!#a@3!#I|'!#QM'!%;|+!#47&!#[=+!#j['!x]'!#ds'!$Qm+!s\+!t:'!#L1'!#^U+!sn'!#yL+!}1'!#?_+!$HR'!#gp'!#H%'!vt+!z=+!#_E'!sJ'!#W5+!#it'!#gp'!$;e'!#yU'!#Ly'!tL'!#z3+!#@O3!%HN>!|w+!$Wg'd!t$3!#jd+!#=I'!zs+!#^^'!#K\'!#\l'!#7s'!#::'!#Ly'!{~'!u<,!#CL'!#WP'!#:C'!xf+!#zE'!#FR'!#<5'!v}'!#X-+!~W+!$Ep3!ui+!$X3+!#]e'!vb+!#8?'!#6z'!#5x'!ty'!%2'+!#;3'!#98'!tp'!#;`+!#:C'!#G#'!u{+!#s['!ty'!%sy+!#WY'!#lD'!{?+!%lx'!#rb'!s\'!}p+!tL+!$4i4!#Ov+!#_<'!%d%'!#]8'!#=@'!#D<'!wd'!$vB+!tp+!#`G'!#:y&!#pL+!xf'!#c2+!#M&'!#w,3!%cM+!#I''!$Q7'!#?%'!#9/'X!sS3!#4m'!&?k+!%DF'!u&'!%Ms+!#[s'!#9S'!v+'!&T2+!z|+!#a@'!#n?'!#Po'i!s/3!#cz+!#<P'!#=R'!#@a'!s\+!#yp'!#UC'!#<b'!#RX'!#Kn'!#;<'!v}'!%NZ+!#~%'!v++!#@j&!#GK'!#[a+!#P#3!$ud+!#l;'!#aR3!x0+!#Al'!{l,!#8,'!$Dn'!$;e'!#Ju&!#lq+!#Ek'!s/'!%p8+!w[+!#;N'!#[F'!#Px'!#C^'!yM+!uW'!%'/+!$0O'!#B\'!#DN'!$$,'!#5#'!#6_'!$'{3!#3k+!#IO'!#dF'!#Gf'!#wH'!#Kw'!#_`'!u<+c!sw3!xK,!#;r'!#3}'!#:U'!#Yf'!yM+!{u+!$0s'!#6D&!$C,+!$2w'!#<Y'!#Gf'!#C:'[!t$3!u<+!%L;+!#lh'!#bT'!#?z&!$Vw+!#FR'!t^+!#rP'!#UU'!ur'!#jR+!#d4'!#a7'!#;r'!#CU'!#[s'!#6;'!#mF3!%J7+!{H+!#3}'2!sw3!#7O+!#7''!#5T'k!tU3!&kg+!}p+!#>T'!#U1'!#Jl'!zs+!~{+!u3'!#KS'!#Be+!#ko'e!t13!%Tx+!$d0'!#R''!#IF'!#LC4!#UL'!#50'!#yp'!vP+!#Hh'!$Cc38!$6[3!%1%4!%>U42!#Ju3!$b++!#;{'!#v4'!#g^'!sn+!tU+!#`Y'!#7F'!#`>'!$I]'!$X{'!$%S'n!s/3!%Fe+!#50'!#m''!}g+!#A6'!$8q'!{Z+!#I4'!#lD'!wm'!#E>'!$Y>+!#mj'!#@O'!#c;'!xK+!#FR'!$rL'!$Ep'!#Cp'!#7O&!$w;+!#T8'!#5f&!$W^+!$?-'!#7j'!$#F3!xo+!&MX+!#vs'!#=R'!#Nk3!#[4+!#U:'!ur+!#^C'!}y+!#Gf'!#Is'!#DW'!w-+!#Cg3!#8,'!%sY+!sS+!#Zq'!#S~'!#m4'!#7a'!#I|'!#eQ3!#TJ+!#d='!#^g'!#<}'!|n'!&Ij4!%~f+!#<}'!zs+!#[4'!#zi'!za+!$&L'!~{+!#9/'!xx+!#G0'!#Kw'!$6I'!#HD'!#V&'!#5]'!%5y'!#6z'Q!s/3!sw+!%Py+v!s/37!#Hz3!$@9+!#vs'!#GB'!~&'!$3p+!u{+!ty'!#JQ'5!#c_3!#p$+!#Po'!$'3'!#M{'!{Q+!#RX'!zO+!#PK'!#C^'!#Px'!uW+!#8l'!#KS'!#RO'!#^$'!$O<'!}:+!#T/'!%r~4!$Sq'!s8+!#Au'!$0|'!#vX'!$1l'!u{'!$gQ+!&9\'!#47&!$4&+!#[s'!#Mr'!#<k'!}1+!$Jh'!#9e3!za,!#lz'!s\'!#tB+!t:'!#74+!$0F'!#?V'!#Hz'S!se3!&634!#<++!#7s'!#C^'!wm+!$5Y'!#U^3!#nc+!#]n4!#Wk'!#sd3!#5o+!#gL'!xT'!$nz+!#Lg'!#Yf'!$v]'!sn'!$M/+!sS+!#>0'!x9+!#Tw'!#Mi'!}1+!#a@'!#F7'!vt+`!se3!$9F+!$Q['!#J,'!%<?'!$RK4!#Q%'!$kk'!xB+!#z`'!#pp'!#@j'!#3t&!%bL+!sA'!wm,!#Al'!#:p'!#av'!#>x'!#M3'!t$+!#F@'!xo'!#6D'!#?_'!%LM+!#J,'!$0O'!#5o'!$tb'!w@5!#@=&!~W+!%ZW4!&9_+!#Tw'!#8c'!$-#'o!s\37!#F73!#pg+!#n~3!$Aq4!{?+!tC,!u{+!#A~'!#k]'!#7X'!}p+!#7''!{6'!%$2+!se'!#8,'!$4`+!#<t3!$$6+!#HM3!&9_+!#h&'!#b]'!#F7&!$]a+!x]+!#FI'!#Q2'!#Sl'!ur+!v5'!$wM+!$Ba'!vb+!#6z'!yM+!#5T'!#<k'!#Xd'!}C+!$TF3!wm,!#K8'!#uM'!#{}'!$1c'j!sS3!#QD+!#Xv'!#A,'!}g'!ur,!#KA'!#Y9'!#DW'!$IT'!#M&'!uE+!#qN'!vP'!#OR+!wv+!#u;'!#PB3!#@j'!$K4+!#OR3!&?t+Z!sA3!#PB'!#W}+!$%S'!#{>'!#9e'!#i+'!#l;'!}:+!#DW'!#;<'!$#s'!#HD'!#7O3!$kY+!x]+!#K\3!$pc+!#6z'!#Ly'!s\+!#50'!#jR'!$tP'!#rG'!#Kw'!#6z'!~&+!#6_'!#@s'!v5'!&M5+!#qi'!%&l'!z|+!#DE'!$'`3!#xn+^!tL3!$t>5!vt+!#AZ'!~r+!$<^'!#M&&!&GN4!vP+!#OR+!#@4'!#^^'!#UL'!#@j3!#pg+!}^+!xo'!#AZ'!#8H'!%f9+!#UL'!#rk'!#Y]'!|w'!#ik+!#k9'!{l'!%`~+!sS'!$LZ+!#59'!#sd'!#Fm'!%9K'!#8,'!#J,'!#_&'!$=`3!#lD+!#QM'!#M3'!#oA'!u{+!wm'!x0,!#_{'!#J6'!$CQ3!%+C+!#4I&!%Eu+!tp+!'JH3!&Bt+!wm+!#SZ'!#?z'!#K/'!$4`'!$/;'!#D&'!#u2'!$X&'!#[O'!#{t3!$n25!uW+!#ib'!v5+!xB+!}1+!#M`'!#3}&!%Lz4!$a`+!#ch'!#cV'!#IO'!#NY'!#AQ'!#wc'!#lV'!#>o'!#AZ'!#7='!{c+!$M/'!#=I&!#Wk+!#n,'!xo+1!tU38!$4i3!#@j'!#Sc+!}U+!#c2'!{u+!#=I'!#t0'!sw+!#8Q'!#JH&!#Q2+!#6h'!#7='!#D{'!x#'!%6{+!#4@'!#Y#'!v}+!#Ij'!sJ+!|e+!zj+!#it'!#7X&!$\D+!#pL'!ur+8!tU3!#a7+!#RF'!#=['!$%A'!u3'!$Az4!#7'+!wm+!#5T'!{c+!#tT'!#L^'~!sA3!$7#+!#XR'!$0X'!#\Q'!wd'!$Zd+!#5]'!#J~'!#lV3!$DS+!#3G'!#Wb3!$&C+!vt+!#U:'!#4@&!#\H+!{H+!#Y0'!#A?'!zs4!$7o=!#u2+!~<+!yq+!#i+'!#J,'!#:g'!$d]'!$IT'!#Di'!tL'!&>u4!$^l+!#35'!#Ke'!#SZ'!#I'3!#^:+!#<G3!#8H+!$4`'!#DE'!#f8'!}g+!wm+!tL'!$70+!sn'!#B85!#|I'!{c4!%uN+8!se3!$gl+!#ZM'!v++!#;&3!%vG+!$4r'!$kP'!#;r&!v}+!#C$+!#M3'!~<+!#6;'!$=&3!#:y'!&Zk+!zj+!$6I'!z=+!uE+!#v|'!|/'!&w+4!#u2+!#Zq'!#G0'!yh'!%1M+!#5f'!#J6'!v5'!$a3+!#B8&!x0,!vk+!#gC'!tg+!tC+!#8Q'!~E+!$Cu'!#?h'!tU+!t$'!$mK+!vt'!%Q`+!u{'!$hS+!#Ra'S!s84!&=|'!#:g'T!tU3!$;n'!%^;+!$&C'!#j7'!#?h'!#ms'!v5+!#{G'!#8,'!y_+!#=R'!zX'!%;a+!#SZ32!#8l36!#Rj3!x0+!$do+!#5#'!$#a'!#5T&!#am+!yz+!#Sl'!$N:'!#F@'!#5#'!s/+!za'!$gu+!#Yo'!#`5'!$9|3!ui+!#[|+!#3+'!~E+!|e+!#6M'!x]+!#Al&!#;r'!#g:'!$Bj+!$Jz'!#[j'!se+!s\'!#nc+!#=R'!#6V'!$H[3!%>$+!$3^'!#Wb'!#Ug'!#^y3!$vK+!|8+!{,+!z=+!tC'!&E_+!#::'!#UC3!&Ld+!$@]'!#b0'!~W+!v}'!%oK+!$M\'!~N'!$gZ4!#Fm'!#Po+!$mB'!}U+!v>+!zO'!$5>4!%QE+!ty'!'w`+!$DA'!$:c'!#]J'!$L,3!$Ts+!#6%'!vb'!#dF+!$%/3!#T\+!}g+!#S,'!#bK'!$F<'!#Po'!#Fd'!zs'!&5u+!$m0'!#gp'!w7+!#3Y3!$H7+!{Q'!%B]+!#JH'!z=4!#ms+!#o8'!#jI'!#R|3!#Yo+!{l+!#7s'!#GB3!#c;+!#7X'!wm+!#3}'!#Ia'!#7='!s8'!%1%+!#v|'!#<G'!#?%'!#AQ'!#hr'!#?M'!#nu'!#5]'!#4I&!$7fG!#MW&!#a[+!y%+!#nZ'!t$+!$Yb'!#RX'!#l_'!yV+!wd+!#Gf'!#aI'!$D/'!$;/'!sJ'!%8[4!#?D'!$a3+>!s\3!wv,!~N+!t$+!#;<'!#=-'!#Q_'!#F-'!#eZ'!#P0'!zO+!#DW'!wm+!x#+!%ed'!$Qd'!#L:'!}y'!#cD+!$,m'!#Bw'!v>'!~W+!$`:+!ui'!#vj+!tC'!#pU+!#X-'!}$'!$^~+!#mX'!$nz'!#4R'!$6-'!tL'!#L1+!#r+'!$?['!%k:'!$3^3!$:~4!$Vw+!#sI'!{c'!%:_+!#p1'!#<P'!$j&3!#U$+!#gp'!ui+!#Lg'!#W>'!#L$'!$AD'!#{P3!}p,!#cD't!sA4!#4['!#XI'!uW+!#pU'!#F-'!ty'!$VJ+!sw+!}:+}!tU3!$w2+!$q/'!#<}'!#K8'!#;i'!v++!#Zq'!#h&'!#Gx'!}p'!#Be+!#bf'\!tL3!#?M'!xK,!tU'!#h<+!#AZ'!#Y9'!}g'!$Az+!vP'!%=8+!#V`'!#Be'!#QD'!#bf'!#?h'!#7='!#8u3!#;N+g!tU3!'%h+!#L1'!#to'v!t13!&9>+!#U:'!wm'!vk+!%C;+!#E5'!#4d'!#>K'!#Q2'!#s[3!';M+!#J?'!#Et3!$Lc+!#=I&!&ut+!yz'!$E:4!$]X+!#EP'!$Y}'!}^'!%}^+!#C$3!#S~+!#@X'!#@4'!#_&'!#bK'!}p+!$=&'!|\+!v++!tU+k!s/3!#`5'!%xo4!#8c+!t^'!$Lu+!$-T'!z=+!%K#'!$3C3!$l[+!s\+!#6z'!#G9'!#YB'!#A,&!#;r'!&^I+!|J+!#<>'!#nZ'!#86'!$/V'!#_3'!#av'!#L^'!$xX'!|8'!$Ul+!#=v'!v>+!#>9'!wm+!#Z2'!#ME'!wd4!%Jv+!$&p'!#U:'!#Hq'!$6R'x!s/3!$:~+!v>'!$43+!#A?'!$70'!#qE'!u{'!%\74!$Xr+!v5+!#u%'!#rY'!#Wk'!v++!wd+!#4v&!$Ny+!#Su'!#G9'!#=['!u{'!%j8+!$X{3!t$+!tC+!$C6+!$Rf'!#rk'!~E'!#>o'!$bY+!#Q2'!#;W'!#9n'!#?M'!#=7'!t^+!#s7'!x#'!%&,+r!tL4!#;W&2!~N4!%]]4!~{,!#p^4!%%X'!yV+!{l'!&IC+!''T'!#J?'!#5f'!wm'!y;,!#C1'!#5f'!#Qq'!#i5'!wv+!#y:'!#[='!#3>'!$_S3!#Hz'!%4n+!t$+!$GP3!$nq+!{H+!uW'!#cV+!#Yf'!#Om'!#5T'!w[+!%QN3!#5f'!$7]+B!s83!}$,!%On'!#<+'!#3P&!#5f+!$Rf'!#:U'!~N4!&y7+!#{}'!wR'!~N+!xT+!$;w+!u<'!&T}4!#F@+!#Hz'!#C$'!#{t'!#{k'!$hw'!$55'!vb'!%o9+!#<P'!#GK'!#h&'!~&+!$'i'!#\?'!#Z;'!#;E'!#;3&!#yy+!#E5'!#F@'!y2+!vY'!$d0+!}p+!#Hh'!x9+@!tU3!$wM+!s\+!#TA'!#50'!ty+!#Cg'!#l;'!%%|3!#j7+!xK+!ty'!#m|+!~3+!#C^'!za+!#S?'!#w,'!#>]'!#Rs'!{u+!s\'!%`H+!#{+'!$KF3!#cD'!#e~'!#NP'!#4m+!#9n&!#NG+!#W>'!#QD'!#]A'!#f/'!$@#'!#E>'!#3}&!#4['!x]+!#Ov+!$;S'!#>9'!y;+!#^1'!#fS'!#S,'!#6M&!%C%+!|\'!xT+!#Yf'!$iy+!$1Q'!wm+!#;i'!#?2'N!s/3!$%e+!#pp'!zX+!%ci'!vP'!$hJ+!#:L'!%/d'!#?q'!{Q+!y%'!#el'!#l_'!$Lc+!#B/'!#rt'!t$'!#GT'!%Rb+!{?+!w@+!#G0'!$$,'!#<+'!$<:'!wd+!y;+!zX+B!s\3!&f5+!v>'!$ai+t!s\3!#6M'!+4c+!#L^'!$=3'!#U^'!#503!#d|'!$+k+!#xe'!#8l'!#Su'!#[a'!#=v'!x]+!~<'!&V0+!#5T'!#=7'!#5o'!ur+!#6z'!#ds'!~`+!yM+!$T='!#I|'!v5+!#C$'!#it'!#]\'!#S~'!#r+'!#nQ'!#;W'!%:_'!$<y'!#4['!#fe'!#Gf'!#Be'!#5]&!#NP'!$+k+!$-B'!#o8'!u3+!#Q%'!#Dr&!$H7+0!t13!%&c+!sS'!#M<+!#6%'!#4I4!#c2'!u&'!#^U+!#GT'!$XN'!u&'!#d|+!#rY3!#:y+!uE+!yM'!$CZ+!#4['!#?V'!y;+!yq+^!sS3!vt+!#|I+!tU+!#Cp'!#`P'!~3'!#gL+!}1+!$/q'!#:1'l!tU3!#7''!$i$+!t1'!&V#+!z'+!%7b'!#l2'!#:L'!za'!|w,!#Hh3!&J`+!#LL'!s\+!#?V'!#M&'!$o43!#Ke+!#G0'!#<G'!#gC'x!sA3!%{Q4!'5q+!$De'!vt+!~i+!t1+!#MW'!$U6'!uN'!#v=+!#=R'n!se3!$IB+!#Up'!~`+!$WU'!#ik'!#Wt'!$8h'!#QM'!#RX'!#R|'!#_`'!ui+!#^U'!$$?3!$\M+!#gg'!#5#'b!sw3!#[j+!#I|'!|8+!#^$'!z4'9!#B83!'#L+!}g+!$7B'^!s/3!$&y+!$Z-'!$:Q'!#D{'!#Mr'!#?;'!}y+!#z<3!&9t+!}L+[!t13!%MO+!y2+!$#a'!#Zz'!#l2'!~W+!s/'!#d4+!$x43!${^+!#Zz'!#3P'!$XN'!#nl'!$&1'!$6['!#mX&!&E2+I!sA3!tU,!#JH'!#]8'!yD'!%ed+!$2S'!#RO'!yV+!}$'!$JM+!z=+!xB+!$Ng'!#n~'!#?q'!$`g'!#3+'!$O&'!#[j'!{~+!z=+!xf'!$|&+!#BS'!#O7'!$0O'!#ec35!#I=4!|e'!#Wt+!#3}'!#k0'!#?%'!#;E'!wR'!%:;+!y;'!#>9'!+Q\+!za+H!sS3!&68+4!s\3!%'e+!#8Q'!w['!$3p+!%Lq'!xx+!#\H'!w@'!%&~+!z''1!#`Y3!+FI+!#_E'!#pp'!#Ke'!#T/'!wd'!${^+!#l_'!#Qz'!#TS'!w@+!tC+l!t$4!$YP'^!se3!$e_+!#7F'!w[+!#@''V!s/3!$Fi+!|8+!#8l'!#3+'!#8l'!#<}'!#}#'!#jR'!$ip'!#SQ'!#S,'!#?M'!vG+!wI'3!$Cu3!&OX+>!se3!#AH+!#<P'!#Q_'!#ec3!#lh+!tL+!#sv'!#3t'!#Go'!#YT'!#98&!'U<+!}:+!v5'!$%\+!$5P'!#JZ'!#hE'!#kK'!#4d'!vP'!%;|+!$lm'!$\M'!#oS'!#Jc'!#9e'!#98'!#7O'!$Ep'!#W+'!}$+!#DE'!#oS'!%M''!#Fv'!w-+!{,+!#|@'!#K8'!tL'!#;i'!&Wh+!#3}'!&sa'!xx+!#i}'!#|['!#Y9'!#uM'!}p+!#7a'!t$'!$hn+!#Od'!#OR'!#Kw'!#X-'!#7a'!#<}&!$Or+!#>]3!&1d5!#]w3!#_3+!#3>'!tp'!#`++!#vX'!#Zz'!#<b'!#<t'!#L$'!#c_'!#on'!#::'!|e'!%v}+!#HM'!#P9'!#_{3!#B8'!&#P+!|w+{!s/3!~E,!$;\'!sn'!+8@+!~N+!#Zz3!&%9+!t^'!$\h4!#F@'!&]}+!#rk'!#N5'!|S+!#Y]'!#>#'!#b#'!v>+!#5f'!#M`'!#Sc'!$W$'!#PB3!$3g+!$I9'!#?q'!#@''!#=-&3!#x\3!#E++!}:'!%x#+!$-x'!#Rj'!~3+!~<4!#D<'!&d$+!#DW'!wm+!$F<3!$;J+!t1+!#SZ'!#Mi'!}C+!#y1'!{l'!$Az+!#@O'!#L^'!#QV'L!tC3!$Cc+!#I|'!#G0'!#;r&!&ND4!$:l4!$,v+!tU+!$2/'!{H'!#f842!#Au3!{?,!#fJ'!#Rj'!#:y'!#nH'!%BT'!y2+!vb'!$q\+!#>o'!#kB'!#J,'!#:p'!#K8'!#`Y3!#L^+!#LL'!$~-'|!tC3!}U+!+[I+!%&6'!vP+!#:y3!%wm+z!sA3!$U64!}$,!vY'!#R'+c!tL3!#9/'!$6-+!#?h'!#QD'!#c2'!v>'8!#Ke3!''f+!$LZ'!|\+!#EY'!u3+!#q3'!~i+!sS+!#cz'!#Go3!#K\'!$=N+!#K8'!#{+'!#CC'!#O@'!xT'!',s5!{Q+!#Zz'!{?'!xo,@!s83!#KS'!$dx+!#Zz4!t$'!&D]+!#\?'!#=-'!{,'!#@|+!$-o'!$OE3!$3L+!se'!&+~4!#L^'!#?D'!&FF+!$Ep'!#Hq'!#>9'!#nQ'!#V3'!w[+!#Q%'!#b]'!#nu'!x]+!#7''!#3t&!}y+74g007PQ17O1O3!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$M2O2g0080Q19g008Jg009^Q10Q11Q5lO1S9AO1g00;XQ17O1pB!/Rz%<:Q9Ag00<`!sg$>CO4Q!/R;&?eO2O3do").
Qed.


Lemma rdn_ro : forall m, img_ok m -> rdn RSEGS m (Z_to_bv 64 RO_LO) RO_N = Some ro_bytes.
Proof.
  intros m Hm. rewrite (rdn_img RSEGS m RO_LO RO_N RO_LO RO_HI Hm).
  - apply rdn_ro_rom.
  - unfold RO_LO; lia.
  - change (Z.of_nat RO_N) with 5120%Z. unfold RO_LO, RO_HI; lia.
  - unfold RO_LO; lia.
  - unfold RO_HI; lia.
Qed.

Lemma ro_read_sub : forall m (off : Z) (k : nat), img_ok m -> (0 <= off)%Z -> (off + Z.of_nat k <= 5120)%Z ->
  rdn RSEGS m (Z_to_bv 64 (RO_LO + off)) k = Some (sub ro_bytes (Z.to_nat off) k).
Proof.
  intros m off k Hm Hoff Hk.
  replace (Z_to_bv 64 (RO_LO + off)) with (at_ (Z_to_bv 64 RO_LO) (Z.of_nat (Z.to_nat off)))
    by (unfold at_, RO_LO; rewrite u64_lit by lia; f_equal; lia).
  apply (rdn_sub RSEGS m RO_N); [apply rdn_ro; exact Hm | unfold RO_N; lia].
Qed.


Definition ctab_bs (i : Z) : list byte := sub ro_bytes (Z.to_nat (4 * i)) 4.
Definition btab_bs (k i : Z) : list byte := sub ro_bytes (Z.to_nat (1024 + 1024 * k + 4 * i)) 4.

Lemma rd_ctab : forall m i, img_ok m -> 0 <= i < 256 ->
  rdn RSEGS m (Z_to_bv 64 (CTAB + 4 * i)) 4 = Some (ctab_bs i).
Proof.
  intros m i Hm Hi. unfold ctab_bs.
  replace (CTAB + 4 * i) with (RO_LO + 4 * i) by reflexivity.
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.

Lemma rd_btab : forall m k i, img_ok m -> 0 <= k < 4 -> 0 <= i < 256 ->
  rdn RSEGS m (Z_to_bv 64 (BTAB + 1024 * k + 4 * i)) 4 = Some (btab_bs k i).
Proof.
  intros m k i Hm Hk Hi. unfold btab_bs.
  replace (BTAB + 1024 * k + 4 * i) with (RO_LO + (1024 + 1024 * k + 4 * i)) by (unfold BTAB, RO_LO; lia).
  apply ro_read_sub; [exact Hm | lia | change (Z.of_nat 4) with 4; lia].
Qed.



Definition ctab_ok (i : Z) : bool := (bytes_le_to_Z (ctab_bs i) =? ctab i)%Z.
Definition btab_ok (k : Z) (i : Z) : bool := (bytes_le_to_Z (btab_bs k i) =? btab k i)%Z.

Lemma ctab_bs_val : forall i, 0 <= i < 256 -> bytes_le_to_Z (ctab_bs i) = ctab i.
Proof.
  intros i Hi. apply Z.eqb_eq. apply (zallN_spec 256%N ctab_ok); [|exact Hi].
  vm_compute. reflexivity.
Qed.

Lemma btab_bs_val : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> bytes_le_to_Z (btab_bs k i) = btab k i.
Proof.
  intros k i Hk Hi.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  destruct E as [-> | [-> | [-> | ->]]]; apply Z.eqb_eq.
  - apply (zallN_spec 256%N (btab_ok 0)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 1)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 2)); [vm_compute; reflexivity | exact Hi].
  - apply (zallN_spec 256%N (btab_ok 3)); [vm_compute; reflexivity | exact Hi].
Qed.



Definition u32_ok (f : Z -> Z) (i : Z) : bool := ((0 <=? f i) && (f i <? 4294967296))%Z%bool.

Lemma ctab_range : forall i, 0 <= i < 256 -> 0 <= ctab i < two32.
Proof.
  intros i Hi. pose proof (zallN_spec 256%N (u32_ok ctab) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma btab_range : forall k i, 0 <= k < 4 -> 0 <= i < 256 -> 0 <= btab k i < two32.
Proof.
  intros k i Hk Hi.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  assert (G : forall kk, zall (N.to_nat 256) (u32_ok (btab kk)) 0 = true -> 0 <= btab kk i < two32).
  { intros kk Hz. pose proof (zallN_spec 256%N (u32_ok (btab kk)) Hz i Hi) as H.
    unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. }
  destruct E as [-> | [-> | [-> | ->]]]; apply G; vm_compute; reflexivity.
Qed.

Lemma x2n_range : forall i, 0 <= i < 32 -> 0 <= x2n i < two32.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (u32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold u32_ok in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Definition nz32_ok (f : Z -> Z) (i : Z) : bool := negb (f i mod 4294967296 =? 0)%Z.

Lemma x2n_nz : forall i, 0 <= i < 32 -> x2n i mod two32 <> 0.
Proof.
  intros i Hi. pose proof (zallN_spec 32%N (nz32_ok x2n) ltac:(vm_compute; reflexivity) i Hi) as H.
  unfold nz32_ok in H. apply negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.

Lemma ctab_bs_v : forall i, 0 <= i < 256 -> bytes_le_to_Z (ctab_bs i) = bv_unsigned (Z_to_bv 64 (ctab i)).
Proof. intros i Hi. rewrite ctab_bs_val by lia. pose proof (ctab_range i Hi). rewrite u64_lit by lia. reflexivity. Qed.

Lemma btab_bs_v : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  bytes_le_to_Z (btab_bs k i) = bv_unsigned (Z_to_bv 64 (btab k i)).
Proof. intros k i Hk Hi. rewrite btab_bs_val by lia. pose proof (btab_range k i Hk Hi). rewrite u64_lit by lia. reflexivity. Qed.




Definition FR : Z := 192.

Definition FRR (sp : word) : list (word * Z) := [(Z_to_bv 64 (bv_unsigned sp - FR), FR)].

Lemma stk_ok8 : forall (mem m : word -> option byte) (sp : word) (z : Z),
  store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true ->
  (FR <= bv_unsigned sp)%Z -> mem_grows mem m ->
  (bv_unsigned sp - FR <= z)%Z -> (z + 8 <= bv_unsigned sp)%Z ->
  store_ok RSEGS m (Z_to_bv 64 z) 8 = true.
Proof.
  intros mem m sp z Hstk Hsp Hg Hlo Hhi. pose proof (u64_range sp). unfold FR in *.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub RSEGS mem (Z_to_bv 64 (bv_unsigned sp - 192)) _ 192 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 192) with 192%Z; lia].
Qed.

Lemma fm_w8 : forall (mem m : word -> option byte) (sp : word) (z : Z) (v : word),
  (FR <= bv_unsigned sp)%Z -> frame_mod mem m (FRR sp) ->
  (bv_unsigned sp - FR <= z)%Z -> (z + 8 <= bv_unsigned sp)%Z ->
  frame_mod mem (wbytes m (Z_to_bv 64 z) (word_to_le_bytes 8 v)) (FRR sp).
Proof.
  intros mem m sp z v Hsp Hf Hlo Hhi. pose proof (u64_range sp). unfold FR in *.
  eapply frame_mod_trans_same; [exact Hf|].
  eapply frame_mod_weaken;
    [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia].
  intros a [Ha _]. split; [|exact I]. rewrite lenW8. change (Z.of_nat 8) with 8%Z.
  intros Hin. apply Ha. unfold FRR, FR, in_rng in *. revert Hin. u_norm. lia.
Qed.

Record fzH (mem : word -> option byte) (sp data : word) (n : Z) : Prop := FZH {
  Fn    : (1 <= n <= 1048576)%Z;
  Fdata : (1 <= bv_unsigned data)%Z;
  Fnw   : (bv_unsigned data + n < 2 ^ 64)%Z;
  Fsp   : (FR <= bv_unsigned sp)%Z;
  Frd   : forall i, (0 <= i < n)%Z -> exists b, rdn RSEGS mem (Z_to_bv 64 (bv_unsigned data + i)) 1 = Some [b];
  Fstk  : store_ok RSEGS mem (Z_to_bv 64 (bv_unsigned sp - FR)) (Z.to_nat FR) = true;
  Fimg  : img_ok mem }.

Section FZ.
  Variables (mem : word -> option byte) (sp data : word) (n : Z).
  Hypothesis H : fzH mem sp data n.

  Let usp := bv_unsigned sp.
  Let udata := bv_unsigned data.





  Lemma frame_off_ro : (RO_HI <= usp - FR)%Z \/ (usp <= RO_LO)%Z.
  Proof.
    destruct H. pose proof (u64_range sp).
    destruct (store_ok_off_ro mem (bv_unsigned sp - FR) (Z.to_nat FR) Fstk0 ltac:(unfold FR in *; lia)
                ltac:(unfold FR in *; lia) ltac:(unfold FR; lia) Fimg0); unfold FR in *; subst usp; lia.
  Qed.



End FZ.
End GFX.
