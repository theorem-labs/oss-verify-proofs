(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelU.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MRelO () := KReplay.lz_vm "#$'~I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C:!t~h7PlainE03GzM4MRel4soffC!v's5s_src!s}t6g_strm!x&t6gz_src!x+/4Init5Logic2eq00!uBt4zlen!t>29Datatypes4list00K!u`{1!zH<3add!tE|2!veulsub!z#ub_data!t|ug_in!wA=!uAw5s_a!tB?maxC!{\78eq_ind_r!zb<3nat00!sc23Nat3m!t?>6to_natC!s|;6length!sF,5Lists7ListDef5skip!t+>of!t+1!sd16firstn!u&7subC4!s|&9micromega;ZifyClasses;rew_iff_rev!vn>in!snB5mkrel!w;9!t,%fl!siEappK!#4\:1!seB6!se$2!u;+5!u:$8PeanoNa!x2<4Znat5Nat2Z7inj_!ua98ZifyInst@!wR%_!x_%_eq!t>@sub!t>>;inj_sub_!zm$!uS@3inj!te?7Inj_Z_Z!t<>9is_nonneg!xV<8max_spec!#9%8or!#9C93and!#>F?t!tA>in!tA$K!#9+@2I!ut5:ZM!vJ,!s}$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#AK?3!sD=8positive03!t[K2K!#5??!sEB1!vgN1!u-G2!xTB!t?76VarMap1t!ul8!sD,2!sD@1I!sD?!yH75Tauto8GFormula08I!w:C7!sQ'0C!su;5eKind!#AX<uni!t\?4kind!vD8!t|36!sJF5!sJF4K!ulL1!{_>5PExpr!xn/!y;=1!tAD3Op205K!vdA!smJ!sMJ3!t<<6option!z>8!uu2!v@F4!sIE3!yt<8B!wR&!sH6!}n-CZ!sT$Checker_sou!zQ?bool00K!sFA1!t@A=!t@0!sR6!}A&4find!sE+!#@u$4List<!#Aw$_!#A_$!sG6=!sG&!#AB%!#EGr7set_ai!t#z!#Pev8in_avail!t$t:in_advanceI!{{C0I!#U9y2RG00!#V>z7rh_bind!t-v5MRelO3efr!#M'tg_err!#HQ73not!#O^tZ_OK!#3><prod!#Vau5g_msg!s}m5GzOps5g!x^$!uC<negb!#M5<eq!#RAt;Z_MEM_ERROR!udufree!#:pC1!tFs4gret!#6Ax!y&p!t#/err!u}s7gm!sC$!z,<3snd!uDt6g_path!#KC?!#Hn=!~,$1!u%=app!#75z6rc!xN$!#gTzrg_!wR=:!{s%_map!#RZ74True!#[x3!sB%6!#\]$!#:E~free!w>}h_retK!um=1!xa~_err!tI83and!tHx!#=2$6RG_msg!#kVs5gzbuf!#;Xxout!#mVvstrm!u#v6x_nex!#8Wt3g_x!v|ux_pos!#74vsize!s~wmod!s~vx_hav!t~xski!#ft9or01!#6s75Fals!#6t:9!sC$_!#CV4!sE%7and!sC<6or_ind!t]<2!#Y%E7!#4I~!#IY;5proj1!sA=2!#7Qz5Rsom!#9z{9rh_!#Ad%!vt{7strm_eq!#==|c_path!#Dur8gz_error".
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Result relations                                                          *)
(* ------------------------------------------------------------------------- *)

(** A wrapper's result: the same on both sides, and a count is not negative. *)
Definition Rc (r1 r2 : Z + Z) : Prop := r1 = r2 /\ match r1 with inl k => 0 <= k | inr _ => True end.
Definition Rcr (n : Z) (r1 r2 : (Z * list Z) + Z) : Prop :=
  r1 = r2 /\ match r1 with inl (k, bs) => 0 <= k <= n /\ k = zlen bs | inr _ => True end.
(** write's: no more than the bytes given. *)
Definition Rcw (bs : list Z) (r1 r2 : Z + Z) : Prop :=
  Rc r1 r2 /\ match r1 with inl k => k <= zlen bs | inr _ => True end.
(** open's: the same fd, or both failed (the errnos may differ: [MRel.Ropen]). *)
Definition Rco (r1 r2 : Z + Z) : Prop :=
  match r1, r2 with inl k1, inl k2 => k1 = k2 /\ 0 <= k1 | inr _, inr _ => True | _, _ => False end.

Definition Ropt {A B} (R : A -> B -> Prop) (x : option A) (y : option B) : Prop :=
  match x, y with None, None => True | Some a, Some b => R a b | _, _ => False end.

(** An internal call's result: the states related, the C results equal; an API call's: the handles. *)
Definition Rgz {G1 G2 A} (R : G1 -> G2 -> Prop) (r1 : G1 * A) (r2 : G2 * A) : Prop :=
  R (fst r1) (fst r2) /\ snd r1 = snd r2.
Definition Ro {G1 G2 A} (R : G1 -> G2 -> Prop) (r1 : option G1 * A) (r2 : option G2 * A) : Prop :=
  Ropt R (fst r1) (fst r2) /\ snd r1 = snd r2.
Definition Rprod {A B C D} (R1 : A -> B -> Prop) (R2 : C -> D -> Prop) (x : A * C) (y : B * D) : Prop :=
  R1 (fst x) (fst y) /\ R2 (snd x) (snd y).

(** What the write side's loops leave alone: the mode, the size, [in] (its pointer and bytes), and whether
    next_in points into a caller's buffer (gz_write's large writes set avail_in again after each gz_comp). *)
Definition wkeep {ptr DS IS} (g h : gzst ptr DS IS) : Prop :=
  g_mode h = g_mode g /\ g_size h = g_size g /\ g_in h = g_in g /\ in_user h = in_user g /\ ssig h = ssig g
  /\ g_skip h = g_skip g.

Lemma in_end_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> in_end h = in_end g.
Proof. intros ptr DS IS g h E. unfold in_end. rewrite E. reflexivity. Qed.

Lemma in_user_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> in_user h = in_user g.
Proof. intros ptr DS IS g h E. unfold in_user. rewrite E. reflexivity. Qed.

Lemma ssig_strm : forall {ptr DS IS} (g h : gzst ptr DS IS), g_strm h = g_strm g -> ssig h = ssig g.
Proof. intros ptr DS IS g h E. unfold ssig, ubuf, soff. rewrite E. reflexivity. Qed.

(** What is left of the input after it moved forward [k] (from an offset that is not negative). *)
Lemma zlen_in_avail_adv : forall {ptr DS IS} (g : gzst ptr DS IS) k, 0 <= k -> 0 <= soff g ->
  zlen (in_avail (in_advance k g)) = Z.max 0 (zlen (in_avail g) - k).
Proof.
  ltac2:(KReplay.run1z (kr_t_MRelO ()) [] "#&X5p%1p%2p%3p%4p%5p'2p200p201p202g0000f2f1f0O3g001HS10g001fS11g002BS12f0O2S13Q11Q12g002`f5f4f3f2O4O2g004=S14f5f4g005TS15f6!sH%O4S16O3S17g006lS18Q18!sn%!s/$0f!s$$i201xi213offi225bytesn0112000021012120122121!t?$8FS19Q!tx$8`S1:Q10Q18g00:6S1;Q10O1!t-$8f1g00:VS1<g00<0S1=f0f6O2S1>O1g00<MS1?f1Q!s>$7O2O2i232b!tK73121g00=gS1@g00?=S1Af:g00@US1Bf:f9f8f7O4O2S1Cf0g00AkS1Dg00BHS1Ef9f8Q15!sN-3S1F!tZ%GO3Q1@f1f0Q1DQ1Ef:f9Q15f;!sT%!sR%Hf7O2S1IO3!tk:!v8$C_S1J!v}$DQ!v6'Q!v1&f1Q1@Q1Cf0Q1F!tA-H!sy>f5O2O2O3i242HopB1124f0!s~$3g00D<S1Kg00DZS1Lg00E9S1Mg00EPS1NQ1GO1S1Og00F0S1P!ww%FPS1Q!sg$NQ1=f1!uy%RO1S1SQ1CO3S1TO2S1UO2Q1LQ!xV'FnS1Vf!xG$!uV+VQ!s{'GNS1W!s{'HO1S1XQ!t4'f2O1Q1Af;Q1B!vq-2S1YO3S1ZO3O2O1!xl%O3i251npB0125Q1K!tP$M!s|$FO1S1[!t@%!t&,1O1!u'&\O2S1]!u'-!tn$!sb%IO1S1^!sb2Q1=f2!tE$1S1_Q1Y!tW$2!uX1f0!ti,!td/g00GmS1`!sz'CO2S1aQ1SO2S1b!tR4^f0!t$3!s>$X!sf'Z!tI%!t97Q1`Q1a!uc&O2S1c!t,5Q!tX,YO2Q1_!u@5!t>%!tV%!t51g00HDS1d!sz1OQ1bO2S1eO1S1f!sp4[Q1cO2S1gO1S1h!y[%iO2S1jO3!yK+HoS1k!sa'GO2S1l!so1aO1S1m!s:'RO2S1nO2O2S1oO2S1p!sT-!sn+FO2S1q!s@-!sf&f!v;$r!se%sO2S1t!te%uO2S1vO3g00ILS1w!u[$0!ts%O1Q10f0!v#$!s9/!u6%J1!s9%!#7F$O1i261y!sR$6!sX%S1xQ1fQ1pg00JOS1y!wa$0!s%'V!s%$!t--!s1-Lg00K4S1z!sP%f0O1O2!s|'{Q1e!s|%KNS1|!s|$L!t&/g00L4S1}!t2'VQ1kg00LTS1~!x&$lQ1y!sQ$!sZ+N!tM0V!s:$!vV$0!tF+20g00M7S21Q1G!s%$!tl%GO2O<Q1bQ1oQ!t\:MdS22!t\-0!t-+Q1D!v^$2S23O2i271m!t=$7!z<%S24g00NDS25!{M$m!tC'mO2S26Q1SQ1n!uCD20Q21Q1R!s%$!sf%RO2O<OBOBO<Q1jQ1v!u1$0!s%4J!wh;!s1-J!sS'z!ud%NkS27!ur+ONS28Q1J!u]%O4!vn&!uW+9!u|$2!tg'2O2S2:Q1iQ1u!tb:D!tbFD!tb/Q!t]'Q28Q23!tR5;Q1hQ1tQ!zaO{Q1g!sZ$!xa6Q!z:1Q1~!~r$q!wpKF!s%$!v/%F!yu%cQ1s!t:9!yp/24Q!y@+26!#8R'r!tGIf1f1!tE%f1O2O<S2!y9&f6f6!s?&6O2!s:%g00P2S2=Q1aO1!#Am&mO2g00PWS2>Q12f!x;$?g00Q9S2@g00QSS2Ag00QnS2B!sH&!#6X&J!sX+Cf2O3O2Q2AQ11f2!y'$!sL&2CQ1!sC$O2S2D!s[&3O2S2E!sE$>!#<m1Q1Af=Q1Bf=f<f;f:O4!#9B%!}%$FO2Q2@Q2AQ!t\$Q!s7$!t]-!s7$S2GQ2F!t_,Q2F!t`0G!t`+!#7e0!tM'>Q1Bf>!tO%!tM+1!sV%!u$+Ef>f=Q15f?!sQ%O4O3S2H!tn3H!tn3HO2S2IQ2H!tn/H!tn0I!tn4Ef?f>Q15f@!t=%O4!sd$!}e$RJf0!wL%J!tI+!s8%!tG'k!sG'Kf0!wm/f0!tB,Kf!wk+LQ1kf1!wj%M!wj/f0f?O2S2N!u[3N!u[3NO2S2OQ2N!u[/N!u[0O!wK5f1f@!w+2=f<fAO2S2P!tB3P!tB3PO2S2QQ2P!tB/P!tB0Q!tB4=f=fB!tB2!x{1GQ1BfGfFfEfD!zJ1R!ta3R!ta3RO2S2SQ2R!ta/R!ta0S!zJBHQ1BfH!tO%!zJ<DQ1EfHfGQ15fI!sT%O4O3fEO2S2T!tu3T!tu3TO2S2UQ2T!tu/T!tu0U!tu7EfIfHQ15fJ!tD%!tB$F!tj+JQ2LQ!yX%!s%Ig00RlS2Vg00SLS2Wg00T8S2Xg00TdS2Y!sI%UMS2Z!s1%V6S2[!s1&WS2\g00W5S2]O1O2S2^g00WZS2_!sH%XCS2`Q!s%Xg00XbS2aO1O1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO2S2tO3S2uQ!u`$Q!u[$Q2^Q!u7$Q2oO2S2vO3S2w!sH'!s?%kO2S2x!s4'aO2S2yO3S2zO3S2{O3g00YAS2|O2S2}Q2VQ2WQ2X!sj't!s/'v!tF4xO3S2~Q!st$30O3O3Q!sl$31!sl&!s/+!s~,}!sA3!sJ~!sJ~!sJXX!w^1jO2S32!x<:gO2S33O3S34!s9'eO2S35O3S36!w0+7!t<'!s/=!tE3pO2S38!s:1mO2S39!s:&!tb+34!s/'5!sU1dO2S3:!u&4cO2S3;O3S3<O3S3=O3S3>O3S3?O!u@$@!u,+A!ts'A!ts3!th+!t]+!t'&fO2S3BQ3<O3!z$-C!so'!s/=!uv3rO2S3D!s:1nO2S3E!s:1hO2S3FQ3:!t?0G!t,'!s/=!uB,!vg+FQ36!sk-H!sY'H!sY4!tg2lO2S3I!s:1iO2S3J!t%-5!tp%!t,+K!up4!}{43IQ!}h%!s[+L!uOE!s/,!w=F!sw+!xI>3BQ3=!tT0M!s[4!w\'3:!uv'`Q2aO1O2S3N!s`-O!tF3!tO6!vg'!v\,5Q!sk%!sm+P!sd'P!sv<!sA+!uP?!t98!{}$QO3S3R!tC0S!u2FE!t$42!t143!zl&S3T!t-0U!u#Q!}k%V!si0W!v,=!u4+K!sJ=!sA+H!s/E!ttH2Q!vb'!tq+X!vdF!sxAV!sx2Y!so'Y!uP=!tD+!#71F!#;D~!#;D~!#;Df!#;hN!wn,!#7;'!#9b&39O3S3Z!sF'BQ!#9h$[O3S3\!x&-]!t4']!t'3!#3M+s!#3M$^!s?1qO2S3_!tX-w!y'0`!sv4u!sR-{!sP-a!tQ'!s/+`!s/4!sJb!u\4!|oG!t^l7!s/j!t14!#5M7!#5'$!vz&b!sY'b!tv=!s/5!v;GK!s/F!t:GU!s/4!sJ5P!s/XO!s/F!tpG!#>$F!ur5!vP5!snG!t^G!u<5!ywk!v>>!{W>!uNG!|kG!s\4!#=l=!#5>+JO3S3c!#5>+!sF35O3S3d!#Ev'!|&-e!t>'e!udO!s\5!vTO!#F@43FQ!#C#/f!s}=!tI4!st,!#@s'3!v$,3d!ue0g!tcF!#9F3!#98+!#>?'!w2+d!s/';!#8a&bO2S3hO3O3S3i!tK%S3j!tR-k!vdN!td/3\!si+l!u=4!#4\F!t+>!#:u&!#:j'!#Uo'!#A47!u|3F!s\'!z0%[!s+$\g00YmS3mQ2]O1O1O2Q33O3Q3Q!zD,!zL0!wb<!x~?!~U}!tC'!#=S8!vD12x!sA'!#H/,!s/&N!#XD%n!ug4S3o!t2<!wG5!t2,!#ID4!#S{&3<Q!t6'S3p!v~9!xd5!#OZ'!xm,~!s8'!xR+4!u=$!s$'S3q!u;+r!vb=!zUG!#:SW!vO,!#Qf4!}n4!uD6!}n/!s/%h!uV0O3S3s!s/'t!v]8!wqA!wD,!{B0g!s/4!ucF!#>:X!yjQ!ya7!zv%u!u{%v!uF0S3w!wPF!wGJ!w>0O3S3x!t2&y!uJ'!#AW3!uSc:Q!uN%O3S3z!wp7!uM8!y%%S3{!xB0!tt+w!wmO!|%F!~tS!wj,!z42r!s/3!t$Tz!t$:!#H&4!#7R'!#52&!#7Ik!#8]4f!sA4!#=e4!#:y63@!x_>!#;SG!#c~,!#:n0!#:h8!#5^F!#Q<<!#?y+!#R&,!s/&;!#]+'!}P+|!v4F!sx5!#@j6!#S6$}!t-2~!st63j!sE'40!tM<!#5T5!#>&=!v-5!#Xa~!#Xa~!#Xa~!#Xa,!|SH!#^8<!#]YP!#=pO!#dF<!#cV=!#a~+U!sJ=S!t:O!sJ>!#<Y'M!sA4!#i7N!se,O!t^F!#8QN!#bm5!#mI-?!}Z14!y3'!s/+!u=H!#pz3!yiG!}M~!}M~!}M~!}M3!#:M4!#Ch4!#Or4!wvG!#PPO!#:u'!#s>'!#Uv'_O3S42Q2v!yZ03!si&!s/+!zoG!z8~!z84!s/H!t$5!t^F!u<6!#5GO!s/+!xX5M!s/4!v>G!s\5!#JDi!#6@+!s/+!#bl4W!s/4!s\5!t:G!vbGX!s/4Y!s/F!s\5!yVkf!s/E!|r,D!#B+534!|d04!s[&!s/>!|vH3!s/i!#Br5!s/5!uzF!#mu5!sJ5!t:F!#Dm'!#Dv+~!s/4|!s/4!#oCW!wRH!urG!z&}!#Mv3!#Nx44!$26'!#\s7yO3O3S45!zC06!st,3q!s:&!tT'!s/,!sL'!#5RY!s/4!#:&4!u2,!#V23!#fM-!#KI+O!#Nt=3x!uV+8!sE7{!sE+9!vkO2Q4!$/\14:!uP'!#6%4!{@5!#7=X!#[]F!|K5!tg'!un0t!u-+;!t+O!#7eX!sn4!ye6!{M5!tL5!|ak!t$5!tL4!~S6!s\5!urGl!s/4!sn5!#C94k!s/4!yZ5!#q#F!vt5!t^Y!tL5!tp5!s\5!#uE4!tL5!vP5!#v5E!}Z,!#ht,!$D1-4<!sP4!~+/z!sP-=!sP&!s/,!sb'!z@~!z@4!}S,!$7`43!$8s14>!tx'>!sd4!#?S4JQ33O3S4?!sg-@!sg'!s/'!#zJY!#}t4!snF!#3x'!#KM=!#8R5!#vx4!#8[-i!#8[-!#8_2!z}6O!s/F!#7KX!t:5!#hw<!wu62Q!wp%!wr+!#Ki&!#:?'!#:g'!sA+!$,JG!#4[E!y-5!y@6!#?d3!zM5!|5k!}I5!s/,=!sJN!#7OG!#eA=!wl+!#dP4FQ3[!z10S4B!tM'!s/'!#F'4!#FO5!#G,E!#FaF!v,H!t:F!wA~!wA4!t:l!#7Dj!#P}j!z5G!}qG!#S_4!#T'4!#EL4!#T=X!#ELF!#WUX!#9YF!$8=j!#\M~!#\My!#<qX!#@D5!s\5!#b#{!}:-g00ZRQ2WO1!#<x2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$AQ1;Q2WO1g00[2S4CQ10Q!s+-g00[PS4DQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00[nS4EQ10O1O4O4f1!sv/!sQ&9O2f5!s2&=!sq$3!sF0;O2f7Q!sl-O4g00\L!s6$g00\jS4Fg00]NS4G!s;'^9S4Hg00^XS4IQ4Ig00_8S4Jg00_XS4KQ!sQ&Q4HQ!sG$Q!sB$`<S4L!sB;`S4M!sB:aDS4N!vA%aoS4O!s1%bRS4PQ3mQ4P!$Ld%S4QO1O2S4Rg00c7S4SQ!sS$!sK$!sA&T!uV$c^S4UO7Q!tA9Q!t<$!sb&2]O2S4Vg00d>S4WQ4RO4Q4UO7O7Q!uD9!s|BTg00deS4X!sq,!sXBVQ4WQ4T!tF+O7g00eLS4YQ4IO1Q4F!sd9!wN8!u'Wg00enQ1!%>4%4ZQ4Sg00fQS4[!vG,3m!s%&!wS'\!w8%]!sF&!wm'2S4^O3S4_!usIR!us$_!w;b_Q4XQ4Z!tAOZ!w6-Q!w1~!w11Q!v|$Q!vw/!{L%!vt'`O2S4a!sA,4`!vr%bO3S4c!uWIT!uW$c!vrbc!vrOT!vr~!vrIg00g4!vt-\O2S4dQ!zK%e!u<Ib!u<$e!vWbe!vWOb!zK~!zKV3m!z0+f!vZ&g!u?I!se'!~c'h!uO$g!vjbg!vjOh!vj~!vjE!}h+!#5o%iQ!#:?'4P!#:d+O2S4j!uFIf!uF$i!vabj!va$i!tAOj!zM~!zME]!tyIi!ty$]!v<b]!ywOi!}c~!}cQ!#8p'QO2S4kO3S4l!u:Ij!u:$l!vUbl!vUOj!vU~!vUKd!tyIk!ty$d!v<bd!v<Ok!v<U!ufCX!uf/!sre^!sr4!s[@!#FN$h!uG'8!s$7g00gW!sk,JO2g00h9f0f2Q1zg00hkS4mg00iKS4n!%Kx$!s6%!%RU%Q4nO3dg00j!%lA$2f1O3O4i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!%]'$<i2=4__x!%hN$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x!%eE$@i2A4__x!%]k$Ai2B4__x8!s4$Bi2C4__x9!s4$Ci2D5__x1!%[F$Di2E!s5$!t\%Ei2F!s5$!t]%Fi2G!s5$!t^%GS4oQ!%NAI!%V='<f;!%Ob&f0f<!%V3,;f<!s@-;!%Oz%!%Pn-1Df8f3O2S4p!sP+=Q4p!%Pk,4p!%Pk,f=Q12O3S4q!sq76f<O2S4r!sq/r!sq/r!sq%!sd7=f6f5O2S4s!sd/s!sd/s!sd=Df=f6O2S4t!sd+5Q4t!sd/t!u=/5!%S%+!vf+=!vf->f=O3S4u!vi-=!sC-!vi6!sF$!sW-=!t=/>!t=5!u,&!wi$S4v!uk/v!u,/v!uk;!t|-=!t_%!ty'!sX011Q12!t3%wQ4w!sX&;f<O3pB1000!s+b12;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$GS4xf0f3f5f7f;f=Q1EfMfLQ15fNfMfLfKO4O3f?fA!%Yk/NQ1B!sG-!%Yk$EfJf9f1f2f4f6f8f:f<f>f@fBfDfIOHi2H7__arithpB212Hi2I2z8!s2$Ii2J2H!s2%Ji2K2z7!s2$Ki2L2H!s2%Li2M2z6!s2$Mi2N2H!s2%Ni2O2z5!s2$Oi2P2H!s2%Pi2Q2z4!s2$Qi2R2H!s2%Ri2S2z3!s2$Si2T2H!s2%Ti2U2z2!s2$Ui2V2H!s2%Vi2W2z1!s2$Wi2X2H!s2%Xi2Y2z0!s2$Yi2Z2H!s2%Zi2[4cstr!s4$[O4Q1]g00k6S4!%i$$!%zd+O6Q1UQ!s=&S!s9+!w+%!#73$[Q1\O3O2g00kWS4z!s;/!sQ2OQ1!%]7$!sL&!s6&6!%]9%!&$,%@Q1CQ1RQ1G!sR$!%]C+!sE,f1Q1FO3O2f6!xI$3S4{eQ4{epB012!#7^$1!%~Z$!&+'&0Q13!%}V0DQ1Ef;f:Q15!%hv$f9O4O3S4|f8O2S4}O1S4~!%}:51!sF$50O1S51f2O3S52O2S5!t|$!%{O+!&$&8Q!&#}+Ef<f;Q15!%jF,3S54O1S55!&$;/f3O3S56O!&#~$9O!%}$5!uI$4|O1S57!&#y5!tt%!u,$9O!&#x7DQ54!t%$1S5:!&$#7!sC&;f3O!&#~:!ti8!%~G%f!vB$<Q51O2S5=!tR35:!&#x855!t[&5!xY%!t3<5<!&#x+5>!t,5!tW,3O2Q5;O!&#w755!&#w%!t42!&#r04~Q5=O2S5?O1S5@!sk47Q5>O2S5AO1S5B!yE%CO2S5D!&#r&!%~}+4}O2S5E!sj05<O1S5F!s:&50O2S5GO!v_$HO2S5I!sT-!sn+|O2S5J!s@,5FQ!&#c%5KO2S5L!tV%MO2S5NO3Q!&#^GxQ5@Q5I!%wLQ5?!sZ$!%wLH4~Q5E!%wLI4}Q4}!%wL%4}O2O<Q5=Q5H!%wLJ5<!v5$!sf$5FO2S5OQ51Q5G!tNJ50Q5!%{#&50!%}f,5DQ5N!%}f_!%}''2:Q5CQ5M!%|x_2;Q5BQ5L!x#SA!sZ$!x#I57Q5J!x#K|Q4|!x#'|!x#%>Q5K!x#Q5O!%|M,!%{o'8f8!%{o%8!%{o&Q2=!|S$!%{j%5FO2Q2?Q2DQ!%zR9f5!%rt'5!%tW25!%tW25PO2S5QQ5!%tW-5!%tW/5Q!%rt=f6!%z-9@f?Q15fA!%xs$!#8^$!%tR25!%tR25RO2S5SQ5!%tR-5!%tR/5!%tR4EfAf@Q15fB!t=%!%z-'!%rT/!%y-,AO2S5!%t825!%t825TO2S5UQ5!%t8-5!%t8/5!%t85f1!%wj3=f<fCO2S5V!tB3V!tB3VO2S5WQ5V!tB/V!tB0WQ!%y-6D!tB2!wi-?!x~,X!tO3X!tO3XO2S5YQ5X!tO/X!tO0Y!x~?@!%xb<JfIQ15fK!%wH$O4O3fGO2S5Z!tc3Z!tc3ZO2S5[Q5Z!tc/Z!tc0[!tc7EfKfJQ15fL!tD%!tB$H!tj+!y4-4oQ!#Hk4OfNQ15fPfOfNfM!#Hk3fF!#HY%L!#HY;KOHpB212!s+%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[O4Q59Q!#G,-f2O3O6Q53!s<&5!s8'!#CT-57Q58O!#FX+!s6'!sL14~Q52!sL-!s6'!#F~2f2Q50Q4}O!#F}7f2f1Q4|O3O2f8!#@3$S5\eQ5\!#F|/!s+$3!&7g$i2\1gn0112\01021112121!&Lm$f1O1i2]2g!#J:$]!tZ1!&Ia'Q!&NN$Q!&NI&g00l9S5]!s4%!yN&!s0$6O3f2O2g00mRS5^!sG'!&Ng$7Q1<!&M2$3!#B\$!&MB'4O2S5_O2!&JW9f3O5O5O4O3Q1@Q1Af7Q1Bf7f6f5Q5]!s/&!tT%!s0$5!s9%f4O4S5`O3S5a!#C~$^!sR'!t_%4!sh%`O3Q1<Q5_!tb05O2S5b!tb=4O5O5S5cO4O2f0!tJ3Q!s?$3!&M-,Ef7f6Q15f8!s/$5]!s/&!u-%!sB/f5O4S5dO3S5ef4!u-%!sR&!u-'!sh$d!u-&b!u-+>!t}=5!va'!&N]/1!&N]/!z-4!xp-7!wA4f4!uq&5a!u],5e!&Oe>2!zq%e!y~/g00nkS5f!yq'10E!&UG%2!xf$4!tf5!sS'f3!tP$!s|'!{h%i2^2Hk!s2$^i2_1!s1%_!s+$\i2`2IS!s2$`i2a2D!s2%ai2b3ptr!s3$bo").
Qed.

(** The input moving forward keeps its end. *)
Lemma in_end_adv : forall {ptr DS IS} (g : gzst ptr DS IS) k, 0 <= k <= s_ain (g_strm g) ->
  (forall off, s_src (g_strm g) = SrcIn off -> 0 <= off) -> in_end (in_advance k g) = in_end g.
Proof.
  intros ptr DS IS g k Hk Ho. unfold in_end, in_advance. cbn.
  destruct (s_src (g_strm g)) as [off|bs off]; [| reflexivity]. specialize (Ho off eq_refl). lia.
Qed.

(** The stream kept, folded: [simpl] on the hypotheses would turn [g_strm] of a setter chain into a record, where
    the functions of the stream ([in_end], [in_user], [ssig]) no longer meet their rewrite rules. *)
Definition strm_eq {ptr DS IS} (g' g : gzst ptr DS IS) : Prop := g_strm g' = g_strm g.
Arguments strm_eq : simpl never.

(** What gz_error leaves alone. *)
Definition efr {ptr DS IS} (g g' : gzst ptr DS IS) : Prop :=
  g_in g' = g_in g /\ g_out g' = g_out g /\ strm_eq g' g /\ x_next (g_x g') = x_next (g_x g)
  /\ x_pos (g_x g') = x_pos (g_x g) /\ g_size g' = g_size g /\ g_mode g' = g_mode g
  /\ (x_have (g_x g') = x_have (g_x g) \/ x_have (g_x g') = 0)
  /\ g_skip g' = g_skip g.

(* ------------------------------------------------------------------------- *)
(* Basic tactics (they find the effect bundle [RelHyps] in the context)      *)
(* ------------------------------------------------------------------------- *)

Ltac rh_of := match goal with H : RelHyps _ _ _ _ _ |- _ => constr:(H) end.
Ltac rret := let H := rh_of in apply (rh_ret _ _ _ _ _ H).
Ltac runr := let H := rh_of in apply (rh_unr _ _ _ _ _ H).
Ltac rbind R := let H := rh_of in apply (rh_bind _ _ _ _ _ H _ _ _ _ R); [| intros ? ? ?].
Ltac rmono R := let H := rh_of in apply (rh_mono _ _ _ _ _ H _ _ R); [| intros ? ? ?].

(** [gzu] in the hypotheses, only where it can apply (rewriting every hypothesis at every step was half a long
    walk's time). *)
Ltac rgzu_hyps :=
  repeat match goal with
  | H : context [in_avail (_ _ _)] |- _ => progress autorewrite with gzu in H
  | H : context [in_off (_ _ _)] |- _ => progress autorewrite with gzu in H
  | H : context [in_end (_ _ _)] |- _ => progress autorewrite with gzu in H
  end.

(** Hypotheses: split, destruct pairs, substitute variables. *)
Ltac rhyp :=
  try (progress cbv beta in * |-); try (progress simpl in * |-); rgzu_hyps;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : True |- _ => clear H
  | H : Rgz _ _ _ |- _ => unfold Rgz in H
  | H : Ro _ _ _ |- _ => unfold Ro in H
  | H : Rprod _ _ _ _ |- _ => unfold Rprod in H
  | H : efr _ _ |- _ => unfold efr in H
  | H : wkeep _ _ |- _ => unfold wkeep in H
  | H : Ropt _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  | H : MRel.RGo _ _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  | H : Rc _ _ |- _ => unfold Rc in H
  | H : Rco ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn [Rco] in H; try contradiction
  | H : Rcr _ _ _ |- _ => unfold Rcr in H
  | H : Rcw _ _ _ |- _ => unfold Rcw in H
  | H : Rsys _ _ |- _ => unfold Rsys in H
  | H : Rsysw _ _ _ |- _ => unfold Rsysw in H
  | H : Rsysr _ _ _ |- _ => unfold Rsysr in H
  | x : prod _ _ |- _ => destruct x
  | H : context [fst (_, _)] |- _ => cbn [fst snd] in H
  | H : context [snd (_, _)] |- _ => cbn [fst snd] in H
  | H : ?a = ?a |- _ => clear H
  | H : ?x = ?y |- _ => is_var y; subst y
  | H : Rsome ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction; clear H
  | H : Rsum _ _ ?x ?y |- _ => is_var x; is_var y; destruct x, y; cbn in H; try contradiction
  end.

(** Each test's outcome also as a proposition, for the implications the walker's facts carry (at the end
    tactic only: in [rhyp] it would rescan every test at every step). *)
Ltac rtests :=
  repeat match goal with
  | H : (?a =? ?b) = true |- _ =>
      lazymatch goal with _ : a = b |- _ => fail | _ => pose proof (proj1 (Z.eqb_eq a b) H) end
  | H : (?a =? ?b) = false |- _ =>
      lazymatch goal with _ : a <> b |- _ => fail | _ => pose proof (proj1 (Z.eqb_neq a b) H) end
  | H : negb (?a =? ?b) = true |- _ =>
      lazymatch goal with _ : a <> b |- _ => fail | _ => pose proof (proj1 (Z.eqb_neq a b) (proj1 (negb_true_iff _) H)) end
  | H : negb (?a =? ?b) = false |- _ =>
      lazymatch goal with _ : a = b |- _ => fail | _ => pose proof (proj1 (Z.eqb_eq a b) (proj1 (negb_false_iff _) H)) end
  end.

(** Reduce the gz state's setters and projections, and nothing else (a plain [cbn] unfolds [Z.mul]). *)
Ltac gsimp :=
  cbn [set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_skip14 set_seek set_err set_msg set_strm set_have set_xnext set_pos
       set_src set_ain set_nout set_aout set_z set_inb set_outb out_put in_advance
       g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd is_some option_map].
Ltac gsimp_in H :=
  cbn [set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_skip14 set_seek set_err set_msg set_strm set_have set_xnext set_pos
       set_src set_ain set_nout set_aout set_z set_inb set_outb out_put in_advance
       g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level
       g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd is_some option_map] in H.

(** Rewrite the reference side's fields into the plain side's, through every [RG] in the context: in a hypothesis,
    and in the goal. *)
Ltac rsync_in E :=
  repeat match goal with
  | H : MRel.RG _ _ ?a ?b |- _ =>
      let C := constr:(rg_c _ _ _ _ H) in
      progress rewrite <- ?(rc_x _ _ C), <- ?(rc_mode _ _ C), <- ?(rc_fd _ _ C), <- ?(rc_path _ _ C),
        <- ?(rc_size _ _ C), <- ?(rc_want _ _ C), <- ?(rc_inp _ _ C), <- ?(rc_outp _ _ C), <- ?(rc_direct _ _ C), <- ?(rc_junk _ _ C), <- ?(rc_again _ _ C),
        <- ?(rc_how _ _ C), <- ?(rc_start _ _ C), <- ?(rc_eof _ _ C), <- ?(rc_past _ _ C), <- ?(rc_level _ _ C),
        <- ?(rc_strategy _ _ C), <- ?(rc_reset _ _ C), <- ?(rc_skip _ _ C), <- ?(rc_seek _ _ C),
        <- ?(rc_err _ _ C), <- ?(rc_src _ _ C), <- ?(rc_ain _ _ C), <- ?(rc_nout _ _ C), <- ?(rc_aout _ _ C),
        ?(in_avail_rg _ _ _ _ H), ?(in_off_rg _ _ _ _ H), ?(in_user_rg _ _ _ _ H), ?(ssig_rg _ _ _ _ H) in E
  end.
Ltac rsync :=
  repeat match goal with
  | H : MRel.RG _ _ ?a ?b |- _ =>
      let C := constr:(rg_c _ _ _ _ H) in
      progress rewrite <- ?(rc_x _ _ C), <- ?(rc_mode _ _ C), <- ?(rc_fd _ _ C), <- ?(rc_path _ _ C),
        <- ?(rc_size _ _ C), <- ?(rc_want _ _ C), <- ?(rc_inp _ _ C), <- ?(rc_outp _ _ C), <- ?(rc_direct _ _ C), <- ?(rc_junk _ _ C), <- ?(rc_again _ _ C),
        <- ?(rc_how _ _ C), <- ?(rc_start _ _ C), <- ?(rc_eof _ _ C), <- ?(rc_past _ _ C), <- ?(rc_level _ _ C),
        <- ?(rc_strategy _ _ C), <- ?(rc_reset _ _ C), <- ?(rc_skip _ _ C), <- ?(rc_seek _ _ C),
        <- ?(rc_err _ _ C), <- ?(rc_src _ _ C), <- ?(rc_ain _ _ C), <- ?(rc_nout _ _ C), <- ?(rc_aout _ _ C),
        ?(in_avail_rg _ _ _ _ H), ?(in_off_rg _ _ _ _ H), ?(in_user_rg _ _ _ _ H), ?(ssig_rg _ _ _ _ H)
  end.

(** An equation between the two sides' values (a side goal: the setters may be unfolded here). *)
(** The input's end after it moved forward, in the goal and the hypotheses (side conditions: the move is inside
    the input, and the plain state's offset is not negative, from any related state with that stream). *)
Ltac rwf_off :=
  let off := fresh "off" in let E := fresh "E" in
  intros off E; simpl in E; autorewrite with gzu in E;
  match goal with H : MRel.RG _ _ ?b _ |- _ => exact (wf_off _ (rg_wf _ _ _ _ H) off E) end.
Ltac radv_with ar :=
  repeat match goal with
  | |- context [in_end (in_advance ?k ?g)] => rewrite (in_end_adv g k); [| ar | rwf_off]
  | H : context [in_end (in_advance ?k ?g)] |- _ => rewrite (in_end_adv g k) in H; [| ar | rwf_off]
  end.
Ltac req := first [ reflexivity | gsimp; autorewrite with gzu gzv; try rsync; reflexivity
                  | gsimp; autorewrite with gzu gzv; try rsync; congruence ].
(** Length bounds of the byte lists the layer slices. *)
Lemma zlen_firstn_le : forall (l : list Z) n, zlen (firstn n l) <= Z.of_nat n.
Proof. intros l n. unfold zlen. rewrite length_firstn. lia. Qed.
Lemma zlen_lsub_le : forall l off n, zlen (lsub l off n) <= Z.max 0 n.
Proof. intros l off n. unfold lsub. pose proof (zlen_firstn_le (skipn (Z.to_nat off) l) (Z.to_nat n)). lia. Qed.
(** [simpl] leaves [zlen] of a literal list folded. *)
Lemma zlen_cons : forall {A} (x : A) l, zlen (x :: l) = 1 + zlen l.
Proof. intros A x l. unfold zlen. cbn [length]. lia. Qed.
Lemma zlen_nil : forall A, zlen (@nil A) = 0.
Proof. reflexivity. Qed.
Lemma zlen_one : forall {A} (x : A), zlen [x] = 1.
Proof. reflexivity. Qed.
Lemma zlen_app : forall {A} (l1 l2 : list A), zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros A l1 l2. unfold zlen. rewrite length_app. lia. Qed.
Lemma zlen_nonneg : forall {A} (l : list A), 0 <= zlen l.
Proof. intros A l. unfold zlen. lia. Qed.
Lemma zlen_in_avail_le : forall {ptr DS IS} (g : gzst ptr DS IS), zlen (in_avail g) <= Z.max 0 (s_ain (g_strm g)).
Proof. intros ptr DS IS g. unfold in_avail. destruct (s_src (g_strm g)); apply zlen_lsub_le. Qed.
Lemma zlen_firstn_eq : forall (l : list Z) n, zlen (firstn n l) = Z.min (Z.of_nat n) (zlen l).
Proof. intros l n. unfold zlen. rewrite length_firstn. lia. Qed.
Lemma zlen_lsub_eq : forall l off n, zlen (lsub l off n) = Z.min (Z.max 0 n) (Z.max 0 (zlen l - Z.max 0 off)).
Proof. intros l off n. unfold lsub, zlen. rewrite length_firstn, length_skipn. lia. Qed.
Lemma zlen_skipn_eq : forall {A} (l : list A) n, zlen (skipn n l) = Z.max 0 (zlen l - Z.of_nat n).
Proof. intros A l n. unfold zlen. rewrite length_skipn. lia. Qed.
Ltac rbounds :=
  repeat match goal with
  | |- context [zlen (skipn ?n ?l)] =>
      lazymatch goal with _ : zlen (skipn n l) = _ |- _ => fail | _ => pose proof (zlen_skipn_eq l n) end
  | H : context [zlen (skipn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (skipn n l) = _ |- _ => fail | _ => pose proof (zlen_skipn_eq l n) end
  | |- context [zlen (firstn ?n ?l)] =>
      lazymatch goal with _ : zlen (firstn n l) = _ |- _ => fail | _ => pose proof (zlen_firstn_eq l n) end
  | H : context [zlen (firstn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (firstn n l) = _ |- _ => fail | _ => pose proof (zlen_firstn_eq l n) end
  | |- context [zlen (lsub ?l ?o ?n)] =>
      lazymatch goal with _ : zlen (lsub l o n) = _ |- _ => fail | _ => pose proof (zlen_lsub_eq l o n) end
  | H : context [zlen (lsub ?l ?o ?n)] |- _ =>
      lazymatch goal with _ : zlen (lsub l o n) = _ |- _ => fail | _ => pose proof (zlen_lsub_eq l o n) end
  | |- context [zlen (in_avail ?g)] =>
      lazymatch goal with _ : zlen (in_avail g) <= _ |- _ => fail | _ => pose proof (zlen_in_avail_le g) end
  | H : context [zlen (in_avail ?g)] |- _ =>
      lazymatch goal with _ : zlen (in_avail g) <= _ |- _ => fail | _ => pose proof (zlen_in_avail_le g) end
  | |- context [zlen (firstn ?n ?l)] =>
      lazymatch goal with _ : zlen (firstn n l) <= _ |- _ => fail | _ => pose proof (zlen_firstn_le l n) end
  | H : context [zlen (firstn ?n ?l)] |- _ =>
      lazymatch goal with _ : zlen (firstn n l) <= _ |- _ => fail | _ => pose proof (zlen_firstn_le l n) end
  | |- context [zlen (lsub ?l ?o ?n)] =>
      lazymatch goal with _ : zlen (lsub l o n) <= _ |- _ => fail | _ => pose proof (zlen_lsub_le l o n) end
  | H : context [zlen (lsub ?l ?o ?n)] |- _ =>
      lazymatch goal with _ : zlen (lsub l o n) <= _ |- _ => fail | _ => pose proof (zlen_lsub_le l o n) end
  | |- context [zlen ?l] =>
      lazymatch goal with _ : 0 <= zlen l |- _ => fail | _ => pose proof (zlen_nonneg l) end
  | H : context [zlen ?l] |- _ =>
      lazymatch goal with _ : 0 <= zlen l |- _ => fail | _ => pose proof (zlen_nonneg l) end
  end.
(** The well-formedness facts of every related plain state, for arithmetic. *)
Ltac rwf :=
  repeat match goal with
  | H : MRel.RG _ _ ?a _ |- _ =>
      lazymatch goal with
      | _ : 0 <= s_ain (g_strm a) < 2 ^ 31 |- _ => fail
      | _ => pose proof (wf_xnext _ (rg_wf _ _ _ _ H)); pose proof (wf_ain _ (rg_wf _ _ _ _ H));
             pose proof (wf_size _ (rg_wf _ _ _ _ H)); pose proof (wf_have _ (rg_wf _ _ _ _ H));
             pose proof (wf_want _ (rg_wf _ _ _ _ H)); pose proof (wf_nout _ (rg_wf _ _ _ _ H));
             pose proof (wf_skip _ (rg_wf _ _ _ _ H))
      end
  end.
(** [simpl] leaves [2 ^ n] as [Z.pow_pos 2 n], which lia reads as an unknown: back to its value. *)
Ltac rpow :=
  repeat match goal with
  | |- context [Z.pow_pos 2 ?b] =>
      let v := eval vm_compute in (Z.pow_pos 2 b) in lazymatch v with Z.pos _ => change (Z.pow_pos 2 b) with v end
  | H : context [Z.pow_pos 2 ?b] |- _ =>
      let v := eval vm_compute in (Z.pow_pos 2 b) in lazymatch v with Z.pos _ => change (Z.pow_pos 2 b) with v in H end
  end.
(** [simpl] turns [2 * x] into a match on [x], which lia cannot read: back to [2 * x]. *)
Ltac rmul2 :=
  repeat match goal with
  | H : context [match ?x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end] |- _ =>
      change (match x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end) with (2 * x) in H
  | |- context [match ?x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end] =>
      change (match x with Z0 => Z0 | Zpos yy => Zpos (xO yy) | Zneg yy => Zneg (xO yy) end) with (2 * x)
  end.
(** Arithmetic side conditions, with the tests inside cased. *)
Ltac rarith :=
  rgzu_hyps; try (progress autorewrite with gzu); unfold UINT_MAX, INT_MAX, GZ_MAXPUT, GZ_READ, GZ_WRITE, GZ_NONE in *;
  rewrite ?zlen_app, ?zlen_one in *; rwf; rbounds; simpl in *; rmul2; gsimp; try rsync; rpow; rewrite ?zlen_app, ?zlen_one, ?zlen_cons, ?zlen_nil in *;
  unfold Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH, Z_BLOCK, Z_OK, Z_STREAM_END,
    Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR in *;
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
  lia.
Ltac radv := radv_with ltac:(idtac; rarith).

(* ------------------------------------------------------------------------- *)
(* The value relation's setter rules                                         *)
(* ------------------------------------------------------------------------- *)

Section Setters.
Context {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Variable RD : DS1 -> DS2 -> Prop.
Variable RI : IS1 -> IS2 -> Prop.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** A setter of fields no range and no well-formedness clause reads. *)
Local Ltac rg_ctl :=
  intros; subst;
  match goal with
  | H : RG _ _ |- _ =>
      let C := fresh "C" in let Hz := fresh "Hz" in let Hi := fresh "Hi" in let Ho := fresh "Ho" in
      let W := fresh "W" in
      destruct H as [C Hz Hi Ho W]; destruct C; destruct W
  end;
  split; gsimp; try assumption; try (constructor; gsimp; congruence); try (constructor; gsimp; assumption).

Lemma RG_err : forall (g1 : G1) (g2 : G2) e1 e2, RG g1 g2 -> e1 = e2 -> RG (set_err e1 g1) (set_err e2 g2).
Proof. rg_ctl. Qed.
Lemma RG_msg : forall (g1 : G1) (g2 : G2) m1 m2, RG g1 g2 -> option_map snd m1 = option_map snd m2 ->
  RG (set_msg m1 g1) (set_msg m2 g2).
Proof. rg_ctl. Qed.
Lemma RG_eof : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_eof v1 g1) (set_eof v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_past : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_past v1 g1) (set_past v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_how : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_how v1 g1) (set_how v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_junk : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_junk v1 g1) (set_junk v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_again : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_again v1 g1) (set_again v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_direct : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 ->
  RG (set_direct v1 g1) (set_direct v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_start : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_start v1 g1) (set_start v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_level : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_level v1 g1) (set_level v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_strategy : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 ->
  RG (set_strategy v1 g1) (set_strategy v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_reset : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_reset v1 g1) (set_reset v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_skip : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 ->
  RG (set_skip v1 g1) (set_skip v2 g2).
Proof. intros g1 g2 v v2 H E Hv. revert H E. rg_ctl. Qed.
Lemma RG_seek : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_seek v1 g1) (set_seek v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_want : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 < v1 < 2 ^ 30 ->
  RG (set_want v1 g1) (set_want v2 g2).
Proof. intros g1 g2 v v2 H E Hv. revert H E. rg_ctl. Qed.
Lemma RG_fd : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_fd v1 g1) (set_fd v2 g2).
Proof. rg_ctl. Qed.
Lemma RG_pos : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> RG (set_pos v1 g1) (set_pos v2 g2).
Proof. rg_ctl. Qed.

(** x.have dropped to 0: the read range of [out] shrinks. *)
Lemma RG_have0 : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RG (set_have 0 g1) (set_have 0 g2).
Proof.
  intros g1 g2 [C Hz Hi Ho W]. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hr. lia.
  - destruct W; constructor; gsimp; try assumption; intros; lia.
Qed.

(** avail_in lowered: the read range of [in] shrinks. *)
Lemma RG_ain_le : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> 0 <= v1 <= s_ain (g_strm g1) ->
  RG (set_ain v1 g1) (set_ain v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Hv.
  assert (Ein : (in_end (set_ain v g1) <= in_end g1)%nat).
  { unfold in_end. gsimp. destruct (s_src (g_strm g1)); lia. }
  split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - eapply agrees_mono; [exact Hi|]. intros i Hr. unfold in_rng in *. lia.
  - exact Ho.
  - destruct W; constructor; gsimp; try assumption; try lia.
    + intros bs off E. specialize (wf_uoff bs off E). lia.
    + intros off E. specialize (wf_inroom off E). lia.
    + intros off E. specialize (wf_inroomw off E). lia.
Qed.

(** The mode changed while nothing is buffered for reading. *)
Lemma RG_mode : forall (g1 : G1) (g2 : G2) v1 v2, RG g1 g2 -> v1 = v2 -> x_have (g_x g1) = 0 -> g_size g1 = 0 ->
  RG (set_mode v1 g1) (set_mode v2 g2).
Proof.
  intros g1 g2 v v2 [C Hz Hi Ho W] <- Eh Es. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hr. lia.
  - destruct W; constructor; gsimp; try assumption.
    all: first [intros _; exact Eh | intros _ Hs0; lia | intros off E Hm0; pose proof (wf_inroomw off E); lia].
Qed.

(** Bytes taken from the read buffer: x.next moves up by [n], x.have down by [n]. *)
Lemma RG_xtake : forall (g1 : G1) (g2 : G2) X1 X2, RG g1 g2 -> X1 = X2 ->
  x_next X1 - x_next (g_x g1) = x_have (g_x g1) - x_have X1 ->
  0 <= x_next X1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_x X1 g1) (set_x X2 g2).
Proof.
  intros g1 g2 X X2 [C Hz Hi Ho W] <- E1 E2. pose proof (wf_xnext _ W) as Hx. split.
  - destruct C; constructor; gsimp; congruence.
  - exact Hz.
  - exact Hi.
  - eapply agrees_mono; [exact Ho|]. intros i [Hr|(Hm & Hr)]; [left; exact Hr|]. gsimp_in Hm. gsimp_in Hr.
    right. split; [exact Hm | lia].
  - destruct W; constructor; gsimp; try assumption; lia.
Qed.

(** The shapes the gz layer takes bytes in. *)
Lemma RG_consume : forall (g1 : G1) (g2 : G2) a1 a2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_xnext a1 (set_have b1 g1)) (set_xnext a2 (set_have b2 g2)).
Proof.
  intros g1 g2 a1 a2 b1 b2 H <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 (x_pos (g_x g1))) g1) (set_x (mkX b1 a1 (x_pos (g_x g2))) g2)).
  apply RG_xtake; [exact H | rewrite (rc_x _ _ (rg_c _ _ _ _ H)); reflexivity | cbn; lia | cbn; lia].
Qed.
Lemma RG_consume' : forall (g1 : G1) (g2 : G2) a1 a2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_have b1 (set_xnext a1 g1)) (set_have b2 (set_xnext a2 g2)).
Proof.
  intros g1 g2 a1 a2 b1 b2 H <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 (x_pos (g_x g1))) g1) (set_x (mkX b1 a1 (x_pos (g_x g2))) g2)).
  apply RG_xtake; [exact H | rewrite (rc_x _ _ (rg_c _ _ _ _ H)); reflexivity | cbn; lia | cbn; lia].
Qed.
Lemma RG_consume_pos : forall (g1 : G1) (g2 : G2) a1 a2 c1 c2 b1 b2, RG g1 g2 -> a1 = a2 -> b1 = b2 -> c1 = c2 ->
  a1 - x_next (g_x g1) = x_have (g_x g1) - b1 -> 0 <= a1 - x_next (g_x g1) <= x_have (g_x g1) ->
  RG (set_xnext a1 (set_pos c1 (set_have b1 g1))) (set_xnext a2 (set_pos c2 (set_have b2 g2))).
Proof.
  intros g1 g2 a1 a2 c1 c2 b1 b2 H <- <- <- E1 E2.
  change (RG (set_x (mkX b1 a1 c1) g1) (set_x (mkX b1 a1 c1) g2)).
  apply RG_xtake; [exact H | reflexivity | cbn; lia | cbn; lia].
Qed.

(** gz_open's fresh state. *)
Lemma RG_g0 : forall (p : p1) (p' : p2) (q : p1) (q' : p2) mode fd path direct level strategy,
  RG (mkGz p (mkX 0 0 0) mode fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) direct 0 LOOK 0 0 0 0 level
        strategy 0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone))
     (mkGz p' (mkX 0 0 0) mode fd (q', path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) direct 0 LOOK 0 0 0 0 level
        strategy 0 0 0 Z_OK None (mkStrm (SrcIn 0) 0 0 0 ZNone)).
Proof.
  intros. split.
  - constructor; reflexivity.
  - exact I.
  - split; [reflexivity | intros; reflexivity].
  - split; [reflexivity | intros; reflexivity].
  - constructor; cbn; intros; try lia; try discriminate; try (split; reflexivity);
      match goal with E : SrcIn _ = SrcIn _ |- _ => inversion E; lia end.
Qed.

End Setters.

(** The setter rules, for [rg] (dispatched on the plain side's outer setter). *)
Ltac rg_step :=
  match goal with
  | |- MRel.RG _ _ (if ?b then _ else _) (if ?b then _ else _) => destruct b
  | |- MRel.RG _ _ (set_err _ _) _ => eapply RG_err
  | |- MRel.RG _ _ (set_msg _ _) _ => eapply RG_msg
  | |- MRel.RG _ _ (set_eof _ _) _ => eapply RG_eof
  | |- MRel.RG _ _ (set_past _ _) _ => eapply RG_past
  | |- MRel.RG _ _ (set_how _ _) _ => eapply RG_how
  | |- MRel.RG _ _ (set_junk _ _) _ => eapply RG_junk
  | |- MRel.RG _ _ (set_again _ _) _ => eapply RG_again
  | |- MRel.RG _ _ (set_skip14 _ _) _ => unfold set_skip14
  | |- MRel.RG _ _ (set_direct _ _) _ => eapply RG_direct
  | |- MRel.RG _ _ (set_start _ _) _ => eapply RG_start
  | |- MRel.RG _ _ (set_level _ _) _ => eapply RG_level
  | |- MRel.RG _ _ (set_strategy _ _) _ => eapply RG_strategy
  | |- MRel.RG _ _ (set_reset _ _) _ => eapply RG_reset
  | |- MRel.RG _ _ (set_skip _ _) _ => eapply RG_skip
  | |- MRel.RG _ _ (set_seek _ _) _ => eapply RG_seek
  | |- MRel.RG _ _ (set_want _ _) _ => eapply RG_want
  | |- MRel.RG _ _ (set_fd _ _) _ => eapply RG_fd
  | |- MRel.RG _ _ (set_pos _ _) _ => eapply RG_pos
  | |- MRel.RG _ _ (set_have 0 _) _ => eapply RG_have0
  | |- MRel.RG _ _ (set_mode _ _) _ => eapply RG_mode
  | |- MRel.RG _ _ (set_ain _ _) _ => eapply RG_ain_le
  | |- MRel.RG _ _ (set_xnext _ (set_have _ _)) _ => eapply RG_consume
  | |- MRel.RG _ _ (set_have _ (set_xnext _ _)) _ => eapply RG_consume'
  | |- MRel.RG _ _ (set_xnext _ (set_pos _ (set_have _ _))) _ => eapply RG_consume_pos
  | |- MRel.RG _ _ (mkGz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ => eapply RG_g0
  end.
(** [RG] of two setter chains over related states; [ext] adds rules. *)
(** A zlib state reset on both sides stays related. *)
Ltac rzlib :=
  let H := rh_of in
  first [ apply (rh_d_reset _ _ _ _ _ H); assumption | apply (rh_i_reset _ _ _ _ _ H); assumption ].
Ltac rg_with ext :=
  try rsync; repeat (first [ext | rg_step]); first [eassumption | req | rarith | rzlib].
Ltac rg := rg_with fail.

(** Modus ponens on the hypotheses, for the facts the walker leaves as implications. *)
Ltac rmp := repeat match goal with H : ?P -> ?Q, H' : ?P |- _ => specialize (H H') end.

(** More leaf rules, for the files that need them ([Ltac rleaf_ext ::= ...]). *)
Ltac rleaf_ext := fail.

(** A leaf about a state gz_error returned: its stream is the one before ([strm_eq]). *)
Ltac rstrm := repeat match goal with H : strm_eq ?a ?x |- context [g_strm ?a] => unfold strm_eq in H; rewrite H; clear H end;
  gsimp.
(** A leaf an implication in the context concludes: its premises by assumption or arithmetic. *)
Ltac rback := simpl;
  match goal with
  | H : _ -> _ -> _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  | H : _ -> _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  | H : _ -> ?G |- ?G => apply H; first [assumption | req | rarith]
  end.
(** Specialize every implication in the context whose premise [prover] shows. *)
Ltac rspec_with prover :=
  repeat match goal with
  | H : ?P -> ?Q |- _ =>
      lazymatch type of P with
      | Prop => let Hp := fresh "Hp" in assert (Hp : P) by prover; specialize (H Hp); clear Hp
      end
  end.
(** A premise: a hypothesis, arithmetic on the codes, or [in_user] of related states. *)
Ltac rprem := first [ assumption | reflexivity
                    | unfold Z_OK, Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_STREAM_ERROR, Z_ERRNO, Z_MEM_ERROR, Z_BUF_ERROR,
                        Z_DATA_ERROR in *; lia
                    | lazymatch goal with |- context [in_user _] => intros; autorewrite with gzv in *; congruence end ].
Ltac rspec := rspec_with rprem.
(** ... or arithmetic, except where [rprem] already decides: a result code at -1, a flag, [in_user], and
    [0 < in_off _] (the premise of the write side's implications on next_in's offset, which the arithmetic itself
    reads: [lia] takes implications).  [rspec_with] retries every premise it has not shown after each one it
    shows, so a failing [rarith] there costs once per round. *)
Ltac rprem2 := first [ rprem
                     | lazymatch goal with
                       | |- 0 < in_off _ => fail
                       | |- _ = -1 => fail
                       | |- _ = true => fail
                       | |- _ = false => fail
                       | |- in_user _ = true -> _ => fail
                       | _ => rarith
                       end ].
Ltac rleaf2 := first [ rstrm; first [req | rarith] | rback
                     | rspec_with ltac:(first [rprem | rarith]); rhyp; rmp; first [assumption | req | rarith | rback] ].

(** What the walker leaves: a relation between two results. *)
Ltac rfin_with rgt :=
  cbn [fst snd]; first [ exact I | assumption | reflexivity
        | match goal with
          | |- Ro _ _ _ => unfold Ro; cbn [fst snd]; rfin_with rgt
          | |- Rgz _ _ _ => unfold Rgz; cbn [fst snd]; rfin_with rgt
          | |- Rprod _ _ _ _ => unfold Rprod; cbn [fst snd]; rfin_with rgt
          | |- Ropt _ _ _ => unfold Ropt; cbn [fst snd]; rfin_with rgt
          | |- MRel.RGo _ _ _ _ => unfold MRel.RGo; cbn [fst snd]; rfin_with rgt
          | |- _ /\ _ => split; rfin_with rgt
          | |- _ \/ _ =>
              first [ right; assumption | left; assumption | left; rfin_with rgt | right; rfin_with rgt
                    | match goal with H : _ \/ _ |- _ => destruct H as [H|H]; rfin_with rgt end
                    (* a result code the walker left open: its two cases *)
                    | match goal with H : ?r = -1 -> _ |- _ =>
                        lazymatch goal with
                        | _ : r = -1 |- _ => fail | _ : r <> -1 |- _ => fail
                        | _ => destruct (Z.eq_dec r (-1)); rmp; rfin_with rgt
                        end
                      end ]
          | |- _ -> _ => let Hi := fresh "Hi" in intro Hi; try (progress autorewrite with gzv in Hi); rmp; rfin_with rgt
          | |- MRel.RG _ _ _ _ => rgt
          | |- wkeep _ _ => unfold wkeep; rfin_with rgt
          | |- in_end _ = in_end _ =>
              first [ req | apply in_end_strm; req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_end_strm in H; autorewrite with gzu in H end;
                      radv; autorewrite with gzu in *; req ]
          | |- in_user _ = in_user _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply in_user_strm in H; autorewrite with gzu gzv in H end;
                      autorewrite with gzu gzv in *; req ]
          | |- ssig _ = ssig _ =>
              first [ req
                    | repeat match goal with H : strm_eq _ _ |- _ => unfold strm_eq in H end;
                      repeat match goal with H : g_strm ?a = g_strm ?x |- _ =>
                               apply ssig_strm in H; autorewrite with gzu gzv in H end;
                      autorewrite with gzu gzv in *; req ]
          | |- _ => first [req | rarith | radv; req | exfalso; rarith | rleaf2 | rleaf_ext]
          end ].
Ltac rfin := rtests; rmp; rfin_with ltac:(idtac; rg).

(* ------------------------------------------------------------------------- *)
(* The effects with each side's arguments, and Gz/GzOps                      *)
(* ------------------------------------------------------------------------- *)


Section Ops.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

Lemma W_malloc : forall n1 n2, n1 = n2 -> RM Rsome (gmalloc ops1 n1) (gmalloc ops2 n2).
Proof. intros n1 n2 <-. apply (rh_malloc _ _ _ _ _ RH). Qed.
Lemma W_fresh : forall q1 q2 n1 n2, n1 = n2 ->
  RM (fun l1 l2 => length l1 = length l2 /\ length l1 = Z.to_nat n1) (gfresh ops1 q1 n1) (gfresh ops2 q2 n2).
Proof. intros q1 q2 n1 n2 <-. apply (rh_fresh _ _ _ _ _ RH). Qed.
Lemma W_write : forall fd1 fd2 bs1 bs2, fd1 = fd2 -> bs1 = bs2 ->
  RM (Rsysw bs1) (gsys_write ops1 fd1 bs1) (gsys_write ops2 fd2 bs2).
Proof. intros fd1 fd2 bs1 bs2 <- <-. apply (rh_write _ _ _ _ _ RH). Qed.
Lemma W_lseek : forall fd1 fd2 o1 o2 w1 w2, fd1 = fd2 -> o1 = o2 -> w1 = w2 ->
  RM Rsys (gsys_lseek ops1 fd1 o1 w1) (gsys_lseek ops2 fd2 o2 w2).
Proof. intros fd1 fd2 o1 o2 w1 w2 <- <- <-. apply (rh_lseek _ _ _ _ _ RH). Qed.
Lemma W_close : forall fd1 fd2, fd1 = fd2 -> RM Rsys (gsys_close ops1 fd1) (gsys_close ops2 fd2).
Proof. intros fd1 fd2 <-. apply (rh_close _ _ _ _ _ RH). Qed.
Lemma W_d_init2 : forall l1 l2 s1 s2, l1 = l2 -> s1 = s2 -> RM (Rsum RD eq) (gd_init2 ops1 l1 s1) (gd_init2 ops2 l2 s2).
Proof. intros l1 l2 s1 s2 <- <-. apply (rh_d_init2 _ _ _ _ _ RH). Qed.

Lemma sys_failed_ok : forall r, -4095 <= r -> sys_failed r = false -> 0 <= r.
Proof. intros r H E. unfold sys_failed in E. apply andb_false_iff in E. destruct E as [E|E]; lia. Qed.

Local Ltac rsys_tail :=
  rret; split; [reflexivity|];
  match goal with
  | |- match (if ?b then _ else _) with _ => _ end => destruct b eqn:?; [exact I | apply sys_failed_ok; assumption]
  end.

Lemma R_c_write : forall fd1 fd2 bs1 bs2, fd1 = fd2 -> bs1 = bs2 ->
  RM (Rcw bs1) (c_write ops1 fd1 bs1) (c_write ops2 fd2 bs2).
Proof.
  intros fd fd2 bs bs2 <- <-. unfold c_write. rbind (Rsysw bs); [apply (rh_write _ _ _ _ _ RH)|].
  destruct H as [[E V] B]. subst. rret. split; [split; [reflexivity|] |].
  - destruct (sys_failed b) eqn:Ef; [exact I | apply sys_failed_ok; assumption].
  - destruct (sys_failed b); [exact I | exact B].
Qed.

Lemma R_c_lseek : forall fd1 fd2 o1 o2 w1 w2, fd1 = fd2 -> o1 = o2 -> w1 = w2 ->
  RM Rc (c_lseek ops1 fd1 o1 w1) (c_lseek ops2 fd2 o2 w2).
Proof.
  intros fd fd2 off o2 w w2 <- <- <-. unfold c_lseek. rbind Rsys; [apply (rh_lseek _ _ _ _ _ RH)|].
  destruct H as [E V]. subst. rsys_tail.
Qed.

Lemma R_c_close : forall fd1 fd2, fd1 = fd2 -> RM Rc (c_close ops1 fd1) (c_close ops2 fd2).
Proof.
  intros fd fd2 <-. unfold c_close. rbind Rsys; [apply (rh_close _ _ _ _ _ RH)|]. destruct H as [E V]. subst.
  rret. split; [reflexivity|].
  destruct (b =? - EINTR) eqn:Ei; cbn; [reflexivity|].
  destruct (sys_failed b) eqn:Ef; [exact I | apply sys_failed_ok; assumption].
Qed.

Lemma R_c_read : forall fd1 fd2 n1 n2, fd1 = fd2 -> n1 = n2 -> RM (Rcr n1) (c_read ops1 fd1 n1) (c_read ops2 fd2 n2).
Proof.
  intros fd fd2 n n2 <- <-. unfold c_read. rbind (Rsysr n); [apply (rh_read _ _ _ _ _ RH)|].
  destruct a as [r bs]. destruct H as (E & V & B1 & B2). subst. cbn [fst snd] in *.
  rret. split; [reflexivity|]. destruct (sys_failed r) eqn:Ef; [exact I|].
  first [lia | split; assumption | split; lia].
Qed.

Lemma R_c_open : forall p1' p2' fl1 fl2 md1 md2, p1' = p2' -> fl1 = fl2 -> md1 = md2 -> open_pathb p1' = true ->
  RM Rco (c_open ops1 p1' fl1 md1) (c_open ops2 p2' fl2 md2).
Proof.
  intros path p2' fl fl2 md md2 <- <- <- Hp. unfold c_open.
  apply (rh_bind _ _ _ _ _ RH _ _ _ _ Ropen); [apply (rh_open _ _ _ _ _ RH); exact Hp|].
  intros r1 r2 (E & S & V1 & V2).
  destruct (Z_lt_le_dec r1 0) as [P|P].
  - assert (P2 : r2 < 0) by (apply S; exact P).
    replace (0 <=? r1) with false by (symmetry; apply Z.leb_gt; exact P).
    replace (0 <=? r2) with false by (symmetry; apply Z.leb_gt; exact P2).
    cbn [andb]. rbind (fun (_ : unit) (_ : unit) => True); [rret; exact I|].
    rret.
    replace (sys_failed r1) with true
      by (symmetry; unfold sys_failed; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    replace (sys_failed r2) with true
      by (symmetry; unfold sys_failed; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    exact I.
  - specialize (E P). subst r2.
    rbind (fun (_ : unit) (_ : unit) => True).
    + destruct ((0 <=? r1) && negb (Z.land fl O_CLOEXEC =? 0)).
      * rbind Rsys; [apply (rh_fcntl _ _ _ _ _ RH)|]. rret. exact I.
      * rret. exact I.
    + rret.
      replace (sys_failed r1) with false
        by (symmetry; unfold sys_failed; apply andb_false_iff; right; apply Z.ltb_ge; exact P).
      cbn [Rco]. split; [reflexivity | exact P].
Qed.

Lemma R_gz_error : forall (g1 : G1) (g2 : G2) err msg, RG g1 g2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ (err <> Z_OK -> g_err g1' <> Z_OK))
     (gz_error ops1 g1 err msg) (gz_error ops2 g2 err msg).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MRelO ()) [] "#0j6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10p,2p1p,3DS1p,3IS1O3S11Q!s?%2!s?$2!s?$2O3S12g001HS13g011aS14g00:6S15Q13O1O1S16g012CS17!t#&!sk'1!sq-!t8%2p,2RDp,2RIf3f2O:g013`S18p,2M1p,2M2!sjG4ops1!s,%!sx-p,2RMp,2RHQ11Q12!s+/g00QSS19Q!tsR1f0O:S1:Q19g015@S1;!v\4f6f1O5S1<Q19Q!sF%!vc0f5f0O5S1=g008FS1>Q!vj$6]S1?!ss51O4S1@Q!sA76O4S1AO3O2O2O2S1Bi202h2pB0120i212h1!s2$1!up'9Q!u0$Q!ti&=g0184S1CQ!tR$f4g018MS1DO3O1Q!s='!tI82O4S1EQ!sQ%S1FpB1000!tW%i223g2'!tI$2i233g1!s3%3S1GQ14g019cS1H!s|$Q!yN'2S1I!xd$Q1!y[$Jg01:CS1K!tK54O4S1LQ!sh2Q1Jf0g01;ZS1M!yV'!s`1!y@&g00^XS1NQ11g00hkS1O!tH&NO1g01=0S1Pg01=NS1Q!uu87O4S1Rg01=kS1SO2!s]$?HS1T!tGB1@^S1U!sF$f!uj$VO6S1Wg01A@S1X!sd@Q1Ng00c^S1YO7S1Zn010!s#$20000Q1NQ!sgD1g01BUS1[!sI4g00eLS1\Q1IO1S1]f8O5O7pB0000O9i242p0i251pi261ln2001124000121125126!tLFf4O7i271xn10112700021!sn%Q14!x?&2!y%/^!~b$Q12O1S1_Q!x|%!|\13O4S1`!sc3Q1_f0Q!xw%2!s[4!#32%!vR$2Q!xm%2!xm$Q1PQ!xc+!t716O4Q!x[%Q!xV%!s~>!xQ$2f1O2O6S1a!v:&!tWA!xD$b!xD;!sb>2Q!x?%!sD0Q1\Q1^O1S1cf7!x:/!x&>!t2?f3O7!w}71!x$$!}9,2Q1OQ1JQ1Qf!vM%S1d!zWICnS1e!sI4f4!#6L$fO7Q!~6BQ14!sA$O!sw&EGS1g!~hC<0S1hQ1hg008`S1i!#73$F_S1jp!#3e-g01G<S1k!sq4Q1fO4O3O2Q!sc$f0O2S1lO2g01HTS1mg00bRS1ng00W5S1o!#;j$pO2O6!u#/!s0%Q1Jf0!vMFQ!}y6Q1UQ1Ig01I2S1q!u30f0g01IRS1rQ13Q!uP2Q!uK8!wP66f3O5S1sO4O3Q!sq$g00RlS1t!s|$mg00YmS1uQ1nQ!s+&nQ!ug%!s$'Q!sR'!sG$!s%/!v6&v!sP'g00ZRS1w!~i%3O3S1xf2O3S1yO3O4O2Q1sO5O7!vKH!uC5Q1S!uZ85f2O5O5O7i281q!{W%5!{W'800pB0125O9!}]01!tSZf3f0!t:%93msgi2:1m!tA%9!tA':00i2;2g!#=`$;!~K$!|~-_!|~&_Q!|t+!#3/@e!sD4!|o'z!|o+!sh>!zd$2O!#?5$g!sSBh!s%$i!z1,2!z12!#4_1z!|V'lO2Q!|002!|0+2!#8#%!#5jYUQ1^Q!|'%!t[+f0Q!{~/!tsB!v_6!{~&{!{~%!z]+{!z]-!w[S!z],!t91!z]+!zXR!y'T!zX&!zL5!zF%g01Iop!{6%!sa'1!sg-1!yr+3g01KNS1|!sTE!#H6,4!tO$;O9Q1>Q16g01LkS1}Q1I!wd,!#4t0O2S1~Q1LO4Q1}!xT$!sN0!#?<-20Q1`!ws%!#E455O4!|q$IO1S21g00K4S22Q21f0O2Q1>Q21!s^86O4f0O3!sb%!sN>8!sN'>Q16Q!uJ2~f1!u7420!#A-78O4S23O4O3p,2RM!#LR0!#I`'!#Ke5<f1O5!#Kb:;f0O5!#Io&!#K=8<!}]%O2O!#K1%!#K'&!uo%Jf2!#Hi7!#=TDN!u4$!#HZ,!#Bk/!tS1=O4S2!#Bn+WQ!#G6X!#<68]f>!#AhI!#Fl?:!#Ah84!xK$!#FK89O4S25!#FK~!#FK%<!#FK,aQ!#EMncf=!#EEf9!v[7O5i2<2EmpB112<i2=2E1!s2$=f1!z;$!z63!}<<:O4!#Af$f0O2!}D<!sI&1O2!}LK:O4S26!}LV>f1O5S27!}O;=f0O5S28!}RA>O4S29!}U9!}J52!}J]29!}2|?!yUE!|Q?;O4S2:!|Q~!|Q'>!|Q~?!|Qg;!|Q9!|K%!|E&0p!|?J=!|?'Q!#Jz21f0O4!|SD!s]42f1!s]$!|gJ=O4S2;!#=L,!wS64!#RP$2<Q22Q2<f0O2S2=!uK$<!s\8?O4S2>!#=M'^!sQ>A!#=M?!uZ:7f6!uZ:f1O4S2?!#3,SF!#=S>E!#=SDFO4S2@!#3#6S2A!#=9pD!#X~2!s~>!#^Q%8!#Ij$!#3UoE!|Y/S2B!#3D'!#@6'!#3'~F!#3'}G!#3'fCO7S2C!#3-<i2>2E2!s2$>f1!vX$!vS3!|B<C!#3:%^!}@%D!|MS9f8!#3%;!s}$1O2O4S2E!|UTH!#<\$F!|X;G!#<\$G!|[AH!#G0:!#<D[@!|@S:!|@v!yn0!|272!|2qG!|2~H!|2C!#;V/>!#;V$!{BGF!{B'!#VM3!#;V%S2H!{VS<f;!{V@!t94!#<2'S2IO3Q!#v6tN!zj'!xA%Ng01MOS2J!vp%!s+%S2K!}%GK!}%%L!}%;J!}%%M!}%AK!}%;!#:2HIO4S2N!z+&S2O!|vL=!|v:!{HIHO4S2P!#mTR3!tB%b!~:oJ!{v,!|gaI!so,g01MkS2QQ13Q2NQ1!#73&!yS$2K!wbKJ!#>nT>O2S2R!w_If0!wFS!}{$SO6S2T!wL4O5i2?1z!z<$?Q2OQ1O!tB%!uo;f0!uLL?!z&E!st+!u<E5!y\8O5f0g01NG!#38q2RQ2SO@g01OgS2Up!#4>v2KQ1YQ1Yg01QFS2VODi2@!uW$12@!uW'pB212@Q2Pg01Qb!tLEfIfHQ!#c+QIfHfEO;O9O6!ti'JQ!uku!#@cJN!#6`$W!#6`:M!#6`$X!#6`@N!#6`:!#3W8LO5S2Y!#3+:KO5S2Zg01SAS2[!$0<QQ2YQ2ZO!uf<LQ2Y!#L{<KQ2Z!#L|+!u_5Q2YO4!ux8LO4S2\O3S2]O2O2S2^g01S\S2_!y4PLfKQ1]Q1cfHQ22!#>E&!#=l0cO4S2`O2O>Q2[!u@$>g01U<S2a!t:$O1g00@US2b!tu:cQ2cO3S2d!sc%Q!s^-1VUS2e!s^:fQ2fO3S2g!tC+WlS2h!sO/O2S2ig005TS2j!sm:kQ2kO3S2l!tM&13g01YFS2mg01Z^S2n!s_:oO1S2pQ2pO3S2q!sd/\3S2rQ!sG%sQ2sO3S2t!sG/]JS2u!s}:vQ2vO3S2w!sW/^bS2x!sW:yQ2yO3S2zQ19g00Q9S2{!s_+`:S2|!tY&}Q2}O3S2~!yh&2}g002BS30O3S31O2S32!s_+aRS33!t@934Q34O3S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O!~P%!xH-2O1Q!x{%!{T2O4S3=Q3=O3S3>!sY5e!sY:?Q3?O3S3@!sY'h!sJ/O2S3AQ!xl%!sc6BQ3BO3S3C!w4+Q2mQ!xb%!sU6DO1S3EQ3EO3S3F!sZ-rQ!sB%GQ3GO3S3H!sB-u!ss:IQ3IO3S3J!sR-x!sR:KQ3KO3S3LQ19Q!xN'Q2|!tE&MQ3MO3S3N!s?&3MQ!xD%OO2S3P!s<'3!t+:QQ3QO3S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3Z!tN'\Q2\O3S3[O2Q2[Q2dQ3!#]P$!}z'Q2c!sA&gQ3;!sA2f!sA&lQ3:!sA$iQ2k!s:&qQ39Q22!t4$p!s:&tQ38!s:'s!s:&wQ37!s:'v!s:&zQ36!s:'y!s:%32Q35g01bjS3\Q2~Q31!sH'}O2O3!s3&34O2O4!s$1!se$ZQ3[!s/$>Q3Y!u=,2O1Q3=!t1&@Q3X!sA2?!sA&CQ3WQ22Q3AQ3B!s:&FQ3V!tE'E!s:&HQ3U!s:'G!s:&JQ3T!s:'I!s:&LQ3S!s:'K!s:&PQ3RQ3\Q3NQ3O!sC'M!uS/Q!uS7!u{%\!sA%!}b31!}b+!~e0!#9o$2cO3!sT5e!sT;f!sT,iQ!#755!sM&k!sM+!}B/!sP5S3]O1Q2p!sU0rQ!s<%s!s<0u!t:;v!sM0x!sM;y!sM%!},0]O1S3^Q2}!#S$%3Q3^!}&$!#|P$!||+!sv63!#@+'!s$,Q!#5{HQ2ZO4Q3=!w?2!#5v9!sT&?!sT+!#5`8!sM&B!w?8!sP5S3_O1Q3E!w?3!s<$G!w?5!t:7I!w?5!sM7K!w?6_O1S3`Q3M!w?,`!w?7!sv7Q!w?6!#AX$eQ2^eO4ODi2A2H!#D_$A!s+$@i2B1a!s1$BOJ!s-$<!s+$>i2C2m!#E8$Ci2D2q!s2%Df1f0O2!#ZH%501!#ZH+!sF$5f0!#Z5?@O4S3aQ1cO!#YrQ6f5!#Yr%2`O3Q2Q!sb$U!sF,O!#CI$!$6;'p-0f0Q2Jg01cDS3bi2E1o!#dv$E0002!#N+%i2F1e!u1$FQ2VQ1\!sf'O1S3cf0O6Q3bg01caS3dp!#cL,2AQ2BQ2CO5f0O2pB2!vr'!v_&!t9'1!#f1$501f0f2!sP&>!s+$E!sV-=i2G2m!$8U$Gi2H2q!s2%H!w7L!#rv87O4Q1]!w4>]O4S3e!#rCH7O4O4O3Q23Q2<Q!#qq'!tS$!#qY02:!#qD,3eQ!#pYU@!#pY>?!#pYD@!#M?:!$+HD>O7!#nE~!#nE4@!#e9}A!#nEf=!#zJC!#n<?2;Q!#mu,3eQ!#m&UBf1O5S3f!y%;Af0O5S3g!y+ABO4S3h!y/[@O7!#k7~!#k7%A!x|~B!#k7f3aQ!#j\,3eQ2I!#7:'3c!#7-63bQ2J!#6|4!#6w,!#7q+2O2!#6v%Q!#6q3!wjFD!$FgF!wUOC!wU,!#bH5!wUaD!wU/!#9A:!s+$C!s+$!#<nN26!#<V-3e!#<$%!#^>~!#^>??!#7w>>!#7wD?O4S3i!}q7f=f<Q!#]VSf=f<!#]T<=f=!t|=<f<!t|+24Q24O3S3jO2O2S3kf9Q!#[s&!#K0@f=O4S3lQ3lO3S3m!sY5e!sY:nQ3nO3S3o!sY'!#K:7!sR%pQ3pO3S3!#Zc+!#K?9!sU%rO1S3sQ3sO3S3!#Zv+Q2rQ!sB%uQ3uO3S3v!sB-u!ss:wQ3wO3S3x!sR-x!sR:yQ3yO3S3zQ!#G;2!tE${Q3{O3S3|!s?&3{!#U[%}O2S3!#[<&!#Zt6=O4S40Q40O3S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48!#ZtL<O4S49Q49O3S4:!sY5e!sY:;Q4;O3S4!$kn$!#L%:!sR%=Q4=O3S4>!x-6!sU6?O1S4@Q4@O3S4A!x-0!sB%BQ4BO3S4C!x-3!ss6DQ4DO3S4E!x-3!sR6FQ4FO3S4G!x-3!tE%HQ4HO3S4I!s?&4H!x-%4JO2S4K!x-0!t+6LQ4LO3S4MO2S4NO2S4OO2S4PO2S4QO2S4RO2S4SO2S4TO2S4UQ3j!#V9%mQ48Q!#Z:/3l!sA&oQ47!sA2n!sA&qQ46!sA$iQ3!#ZA%3tQ45!#Vm&!#ZA%3vQ4!#Vf&3u!s:&xQ4!#W='w!s:&zQ42!s:'!#ZU&~Q41Q3\Q3|Q3}!sC'{!#W{,40!#ZP8!uU$!s/$:Q4TQ!#Z5/49!t+%4<Q4S!sA2;!sA&>Q4RQ!#ZP$4!#[#%4AQ4Q!tE'@!s:&CQ4P!s:'!#Zx%4EQ4!#Yw&4D!s:&GQ4N!s:'F!s:&KQ4MQ3\Q4IQ4J!sC'H!uS/L!#ZP<!#]@%Q3keO4OD!#;S-!#MnR!sV@=!sV'212<!#:b&B!{T$!#9AP2f1!#9A<7f2!#9A<6!#;\$!#;?$EQ1R!#;#$!#GCQ:!#<J>9!#<J$!$xV&8!$w~%Q!$w~0!vM$!s+%3!$lc15!$lc+7!$lc$4V!$$sG!#:_57f4O5S4W!$l^QQ!$lYA!$bm5!$ix@4W!$bm;!$kwo!#Wp3!$bm0!$kmT9f6O5S4X!$bm04XO!$jLt8f5!$bmW!tNAs!$bV6!$im1!z0%_Q!y~+!#H'@!#<W57f3O5S4Y!$im~!$imF4Y!$im~!$im}9f5O5S4Z!y~2ZO!$imt8f4!$im~!$im+6f2O!$im7O5f0!#8BR4f3!#8B<:f5!#77>4!$%1>!$hr$!s>6:O4S4[!#8o$!tG;;f6!tG=!td&!tG%A!t28;!zm%!#9v=!$][$28!#9H+<!#9HS9!#9H+;!#9H%\!#9HZ;f8O5S4]!#9H~!#9HG]!#9H~!#9H}=f:O5S4^!~H2^!#9Hu<f9!#9Hu!t76:!%/<$!#9_C9!#9_&\!#3ZZ;f7O5S4_!#9_~!#9_G_!#9_~!#9_}=f9O5S4`!z=2`!#9_u<f8!#9_~!#9_+:f6!#9_>!#\^78!#7^<!sC&!#9#;9O4Q!$m-$!sh;>f9!sh+4[Q3i!#kF?!#k+$3g!#81+@!#81S=!#81+?!#81%a!~+[?f<O5S4b!#81~!#81Gb!#81~!#81}Af>O5S4c!|r2c!#81u@f=!#81~!#81+>f;!#81G=!#81&a!~+[?f;O5S4d!#81~!#81Gd!#81~!#81}Af=O5S4e!z=2e!#81u@f<!#81~!#81+>f:!#81C!ti3;!#mL-3hO3!s1$1Q2<g01d@S4fQ!#mKCAO4!s>8FO4S4gO3S4hQ1!#m`E!sn$e!sn:iO!$:-@!sd%j!sd:jO!$:ECfAO4S4kO1!sF;!so$lO1S4m!st0rQ!s\%rQ!sD%nO!$:l@!tx%u!t/:oO!$;'@!sd%x!sd:!$<N%!#id/kO1S4q!s1$!tn$r!#w$%3Q4q!$;JC!t=$!s>7!t=$s!$7H2S4!#qX$9Q4hQ4t!#><%!#ntB@!yW+!s>1EO4S4uO!$<+G!sk%e!sk:!$>y+!#o@9@!yT+!sd6wO!$<ZCf@O4S4x!yT/!so6yO1S4z!yT3x!yT&!sD${O!$=%@!tx%u!t/:|O!$=@@!sd%x!sd:}!yT6xO1S4~!s1$yO1S50!yT,~!$=_C!t=$!s>7EO4S51!yT3O2O2Q!#33IB!#339GO4S52!#33BB!#339!sd$3!#33EBO4S54!#33<!so$5O1S56!x]2!s\%rQ!sD%7!#33BB!#339!t/$8!#33BB!#339!sd$9!x]554O1S5:!s1$!tn$;!x]+5:!#33DB!#339!t=$<!x]3Q!#9S-!~z;B!~z:!sy$=O3S5!$V{HB!~}:G!#>@$!~z?B!~z:!tQ$?!~zF!yC$@!~z=!so$AO1S5B!yC3@!yC&!sD$C!~zCB!~z:!t/$D!~zCB!~z:!sd$E!yC6@O1S5F!s1$!tn$G!yC,F!~zEB!~z:!t=$H!#9P35I!u4$!~y3!#?^5CO!#?v8H!xY-!#3c@C!#3c9!sh0!#3`8C!#3`9!sa/!#3]<CO4S5J!#3]<HO4S5KO1!y=3J!y=&!sA3u!to:u!toEx!sa:x!sa>!y40JO1S5L!s1$!te&!y1%L!#3NDC!#3N9!%-~,!#3M,19Q5>Q5I!s3$!~mJC!~m:!w#$M!~pCC!~p:!sd$N!~pF!xV$O!~p=!so$PO1S5Q!xY3O!xY&!sD$R!~pCC!~p:!t/$S!~pCC!~p:!sd$T!xb6OO1S5U!s1$!tn$V!xe,U!~pEC!~p:!t=$W!#95?!~$;E!~$:JO4O3S5X!~'AE!~':J!~'HEO4S5Y!~'=JO4S5ZO1S5[!xS3Y!xS&!sD$\!~1CE!~1:!t/$]!~4CE!~4:!sd$^!xS6YO1S5_!s1$!tn$`!xS,_!~:EE!~::!t=$a!xS1S5b!u2$9Q!#8CCE!#8C9!wq+5XQ5b!#36&!#?]CDO!#?]8I!#9:3!#3h:D!#3h9IO4S5c!#3hBD!#3h9I!z8:!sd4S5d!#3e<!tR$eO1S5f!z83d!z8&!sD$g!#3eBD!#3e9!t/$h!#3eBD!#3e9!sd$i!z86dO1S5j!s1$!tn$k!z8,j!#3eDD!#3e9!t=$l!#KS7!#3#-4j!~j8KO4S5!#Uh/4m!~P;!sR$nO1S5!#U=/4n!w9$!s?$!$j@/4o!~68!sm$q!sO0p!}y8!sO$r!vg24r!v_$!t<$s!v_+4r!v_14s!}\8!sx$t!vJ1!#I>4!{]6F!$iR%S5u!{`AF!$iTIfFO4S5v!$iS6!s<%!$iSB!t8%!$iRB!sL%!$iQ55vO1S5w!$iQ-5w!zCEF!$iP5S5!$Jn$!#3\,!#5=:GO!$r$952!$qj153!$qT156!$q6157!$q1158!$ps159!$p]45;!$pU-5;!ui15<!$p?<!#6rB!v9$!$p;%5uQ5x!sb&!yH/5?!yK8LO4S5y!u10B!yN;!sR$zO1S5!#Yb/5C!yQ$!s?$!#Y=/5D!yT8!sm$}!sO0E!yW8!sO$~!vd3G!yZ$zO1S6!#YI+5G!vl2H!yZ8LO4S61!};9!#@W8I!#@W9NO4O3S62!u;,!#4h9IO4S63!#@Z<NO4S64!#K_3!sY%rQ64O1S65!sD0u!tu:u!t+:!#Y?0x!sd:x!sd:7!wG22|!tk$S68!s1$!tn$9!wO+68!#@WDI!#@W9!t=$:!wd/S6;!u0$!}i2!~>7I!#@U9N!#QrKI!#Fp9!sh+62Q6;!}MNH!#AA9M!#AA75M!#8M7!sS$S6!$Uv,5N!~$8M!#@o05Q!}};MO4S6=O1S6>!sW0R!z-$!s?$!#Z:/5S!}}8!sm$@!sO0T!}}8!sO$A!}}3V!yT$!t<$B!}},V!}}2W!}}8!sx$C!y?1D!~-+!}K/5[!}-;OO4S6EO1S6F!u:0\!u|$!s?$!#;N/5]!|o8!sm$H!sO0^!|Z8!sO$I!u|3`!u|$!t<$J!u|,!$~#15a!|=8!sx$K!u|/!#4y%!#>^9J!#G@9O!yx%L!u9,!yO:JO4S6MO1S6N!sI;!tb$O!#4|4!s\$P!s1$OO1S6!#TK0u!t::R!sA8!t2$!#T0C!sg$!zO9!sg$UO!#5,4!tt$!zW%!tt$W!wY+6V!#@/D!t@$X!sA8!t@$Y!zo1Z!u6$!#4F2!#4p5K!#509P!#50KK!#509!sh0iQ5m!#;17P!#3_1o!|a;PO4S6[!xk15p!xc$!s<3q!|[8!t83r!|X8!sL+!|U,s!wz$[!#^k-s!|R2t!|R8!sr$!w\,!|U&!vr/!#8':!x\$\!sA8O!#RIK!sk$]!sA8!sk+6LQ6Z!ti+!}]/3E!}=;!wP$^O1S6_!vo/3G!wS$!s?$`!s?0I!|x8!sm$a!sO0K!|`8!sO$b!w\23M!w\$!t<$cO3Q3O!|M,Q!|58!sm$d!#5$5!#B=<MO4S6e!#B=<RO4S6fO1O3S6g!u>,2rQ!s\%rQ!sD%!sA-u!t48!s>8!t+$!#T\5!sd6x!sd:!#T\56eO1S6j!s1$fO1S6!#T\+6j!#B=DM!#B=9!t=$!#T\,S6!$sn$!#41EM!#419R!#41KM!#419!sh0!#HQ8M!#HQ9!sa+6gQ6m!}sPLO4S6n!sA8Q!}sLLO!#]>8!sh/3AQ5y!#<d7Q!#5B1{!~&;QO4S6oO1S6!#Q:0|!z{$!s?$!#Wx/5}!~&8!sm$r!sO0~!~&8!sO$s!zT260!zL$!t<$t!zL,0!zL161!~58!sx$u!#;D0v!wv+!}M/65Q2r!}~8SO4S6wO1S6x!u:/66!}N8!sT$!#R4/67!}98!sO$z!uc39!uc$!t<${!uc,9!uc2:!|t8!sx$|!uc,!#4p5!v<1NO4S6}O1S6~!sI;SO4S70O1S71O3S7!#Q'-rQ!sb$7!s1$70!#4y6!t=57!#bZ8!t5$!#Py0x!sg:6!sA8!sg$!#P>6!tq$8Q2|!tq$S7!#P>+78!#B7D!t@$:!sA8!t@$;!#5&,7!#M?$!#5&EO!#5&9T!#5&KO!#5&9T!#5&DO!#5&9T!~t16F!#:v:TO4S7=!x]16G!xs$!s<3H!|18!t83I!|-8T!#BJ36J!x5$=!#BJ,6J!|$2K!|$8T!#BJ[N!#SO9S!#7RK!yY$>!sA8S!#7U0!#7R6N!#MP9!sa+72Q7<!uK-!}Y/6Q!#5&+!se1!x2$?O1S7!#SM/6!#Sv8!sT$A!sO0U!}<8!sO$B!w}3W!w}$!t<$C!x$,W!x$2Y!|t8!sx$D!#5&7!#7T8QO4S7E!#B>$!sF7VO4S7FO1O3S7GQ!#4^1!sq4!s>8V!z~1!z{7Q!#BV9!tL$HO!#4U37EO1S7I!s1$FO1S7!#TA+7I!#BVDQ!#BV9!t=$!#TV'S7!#I8$!#4PEQ!#4P9V!#4PKQ!#4P9V!#4PDQ!#4P9!w>3m!vU$!s-$F!#4#&7GQ7L!~BRP!~B:U!~BLPO4S7!#_'8U!~BEP!~B:U!#5~1_!#=;:UO4S7N!#6z1`Q2rQ7NO1S7O!s?0a!~B8!sj$P!sO0b!~B8!sO$Q!~B3c!zy$!t<$R!~B,c!~B2d!~B8!sx$S!#C'/7T!#5#+!}\-6h!}G8WO4S7U!u20i!}58!sO$V!u23kQ2|!#327!sU$WO1S7X!uJ,k!uJ2l!}08!sa$!#Ym'!#4d5!uy1RO4S7ZO1S7[!sI;!sx$\O1S7]O3S7^Q!#4j1!sw6_!sA8W!#4m6!sd6`!sA8!tU$aO!#4p4!u4$b!s1$!tt$!%I'&3Q7b!#BGD!t@$!y59!t@$e!#4s+!%SB$!#4sES!#4s9X!#4sKS!#4s9X!#4sDS!#4s9X!#4s36wO!#VB;XO4S7g!~82x!~8$!s<3y!|%8!t=26z!{~8!sL+!{{,{!x8$g!#BJ-{!{`2|!{`8!sr$!~%,O!#7-LR!#7-9W!#7-KRO!#Rv8W!#7'DR!#7'9W!#9k4!{P$h!s1$\!#9n'^Q7f!uh0!}X/75!}@8!xL$i!t,/77!}'8!sO$j!wi279!#4f+!sU6kO1S7l!};,!#PR17;!|{8!sa$m!#4f5!yr6U!#AV9ZO4O3S7nQ!#3j1!sd6x!sd:Q!#3d1!|&7UO4S7oO1S7p!sI;ZO4S7qO1S7!$^?+7p!#B-DU!#B-9!sv$!$^?%S7!$^5&!#47CU!#479Z!#47KU!#479Z!#47DU!#479Z!{?5o!#B+%q!#Tz1r!sA&r!sA-7nQ7t!~ATT!~A:Y!~ALT!~A:Y!~AET!~A:Y!v$5?O!$<6;YO4S7u!v@17@!v;$!s<3A!~T8!sg$!$1%/7B!~T8!sO$w!~T3CQ2|!t9$S7x!{;,C!~<2D!~<8!sx$y!#7E+S7z!#4`-!}h-7H!}S8[O4S7{!ta3J!}6;!sU$|O1S7!$3D+7!#Ta17!#Ta8!sa$~!ty%!#452!uK1VO4S80!sA8[O4S81O3S8!#]O-x!sj:!sA9[!#4><!sj64O1S85!sI;!t^$6O1S87!v-+85!#ATD!t%$8!sA8!sy$!&p[%S8!%=`$!#4AEW!#4A9\!#4AKW!#4A9\!#4ADW!#4A9\!}?5W!#AR<\O4S8;!#4Y4!sY$rQ!sA37U!#:K7!tB27V!{^8\!xs47XQ2|!t3+!s9'!{@1Y!{@8!sr$!#68-!#6<KV!#6<9[!#6<KV!#6<9[!#6<DV!#6<9[!w{4!{k%<!s1$6!wf4!sD%=!s1$!sD+82Q8:!v02!}j/7a!}R8!xq$>!w`3c!}5;!sU$?O1S8@!w{,!#QZ17e!|u8!sa$A!#4=3!yA6Y!#@f9^O4O3S8BQ!#@iEYO4S8CO1S8D!sI;^O4S8E!z<-8D!#@fDY!#@f9!ss$FO3O2S8!#Su$!#3IEY!#3I9^!#3IKY!#3I9^!#3IDY!#3I9^!zL5C!#3I$!vK'!zI/C!#31%!sA3u!t?:u!t?>8BQ8G!~3VX!~3:]!~3LX!~3:]!~3EX!~3:]!#704kO1S8H!#AL:]O4S8I!#734!%%\%!sA37i!#=F7!tE27j!~T8!t:$J!~T3lQ2|!t6$S8K!~<,l!~<2m!~<8!sx$L!#7<&S8M!#470!}j17r!}J;_O4S8NO1S8O!tP,!$Sj17!$Sj8!sa$P!sN$!#3d1!tx1ZO4S8Q!sA8!si$RO3S8SQ!#@=E!sp$TO1S8U!sI;!sx$V!#3j-!$fOE!s~$!$A38!sv$X!#3m$YQ!#3mI[!#3m9`!#3mK[!#3m9`!#3mD[!#3m9`!|-5|!#@8<`O4S8Z!|'5|!|'&Z!#4,D[!#4,9!tW27{!#9r7!sL+!{',}!|=$Z!#@M-}!zh2~!zh8!sr$!#5>0!#5@IZ!#5@9_!#5@KZ!#5@9_!#5@DZ!#5@9_!#9#4T!#9#%V!#9#4!|>$[!s1$V!w{7!{q6\!sA8!tE+8SQ8Y!vm4!}y287!}Y;!yq$]O1S8^!}\,7!x7189!}D8!sa$_!#3y&!#?yB]O4S8`O1S8a!sI;bO4S8bO1S8!#fz+8a!tZ&S8dQ!#3;-!t+4!s>8!sy$eO3S8!#ftK]!#369!sq$g!#39I]!#399!sk$h!#3<B]!#3<9!sd$i!z,3`!z,&!vX$j!z03`!#3&%!sD$k!#3,B]!#3,9!tH$l!sd0x!sd:x!sd:!$ie%8dQ8f!~]X\!~]:aO4S8n!~`J\!~`:!sk$o!~cC\!~c:!sd$p!w_3!#[K=!sW$qO1S8r!ww3?O1S8s!s1$!sG$t!#3+B\O!$5&8!t2$u!sd/8>!#>77!sO$!#\?%!#39+@Q2|!tQ&w!}E,@!~y2A!~y8!sx$x!#85$S8y!#4K2!~$'8F!}k8cO4S8zO3!#3]8!t81^O4S8{O1S8|!sI;!su$}O1S8~!u>,|!#3]&90Q!#3]-!t+59!$=p8cO4O3S9!zy%!#3]E_!#3]9d!#?mK_!#3Z9d!#?mD_!#3W9d!#:[4N!#?m<dO4S93!#:s4!sY$rQ!sA4u!tW:u!tWEx!sa:x!sa>!zy,OQ2|!t]+!s9'!zv1P!z88d!#@&[^!#4K9c!#@&K^!#4H9c!#@&D^!#4E9c!xM5{!#8{%}!x55{!#8x%}!#@#D!{~$!#3|8c!x87!sd65!sA8!sd+90Q9!wN2!wR$!}e+8!$\]8!zb$6O3g01d]S97Q!#3D1!x^1aO4S98O1S99!sI;fO4S9:O1S9;O3S9<!sw&9!#ue$S9=Q!~_Ja!~_:!t/$>!~bJa!~b:!sk$?!~eCa!~e:f!y>498!y>%!up%@!yA2!sD%r!sD&A!~SCa!~S:!u'$B!~VCa!~V:!sd$C!~Y+9<Q9=!#]S?a!#DR9!so$D!~VZ`!~V:e!~VL`!~V:e!~VE`!~V:e!~V5]!#?r<eO4S9!#]s5]!xS&E!~nE`O4S9F!sA8e!~nE`O!%1I8e!#8$4^Q2|!t`+!s9'!#8$0_!~v8!sr$O2S9G!#3Y4<Q!#3-'8w!#?+:!y<$HO1O3S9I!sT,!~c%!&}6$!}v28g!~N8gO!#>/68h!~68!sS0iQ8!~69g!w&18j!#=X:gO4S9!%H~18k!xT$!s<3l!}i8!t83m!}Q8g!x#5c!x#$!%Hb-8!#jW18e!}T8!sr$!}QD8!$]h8f!}<88o!}#8f!}#18p!|j8!#6&18rQ2mQ!y/%!s<-t!vr$!s<3u!|08!sx3v!{s8f!vr-9IQ9JO2S9L!sZ'x!{[8!sZ$S9M!v]3O2S9NQ9IQ!&YXIc!#:Y9hO4S9OO3S9P!sn5e!sn:e!sn8O3S9Q!{O,!{L7c!#:\9!sd&R!va,!{d:cO4S9S!#F^<!uE$T!~A%U!st-rQ!s\%rQ!sD'V!sD-u!tx:u!tx<W!sd-x!sd:x!sd<XQ!#es19SO1S9Y!s1$!tn&!'0L&9Y!#4O%[O2S9\!yD'z!|x8!t-&]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9e!|f4!}87b!#;f9!~5$S9f!sk5e!sk:e!sk<g!}k,!}h7b!#;l9!sd&h!yN6!sg4S9i!#</<gO4S9j!w@%k!yN1i!yN&!sD&l!yN3!tx6u!tx<m!yN3!tu6n!sA8!sg&o!yQ4iO1S9p!s1$!tq&q!yQ'!$:E$S9rO2S9s!s<&!#3l6!tF$t!sA8!tF&uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}Q2[Q9PQ9dfQ!s1$QQ9cfM!s1$RQ9bfI!s1$UQ9afE!s1$VQ9`fA!s1$WQ9_f=!s1$XQ9^!&gf$9\Q9]Q3\Q9ZQ9[f1O3f!&X{1O4S9~!sQ$fQ9|fO!s1$gQ9{fK!s1$hQ9zfG!s1$kQ9yfC!s1$lQ9xf?!s1$mQ9wf;!s1$oQ9vf7!s1$sQ9u!tF$qQ9rf0O3f!&ZE3S:0O4i2I3H15pB012IQ9J!sc$eQ9}Q!td{g01e9S:1!tiA2O4!tb%f2O6i2J3H17!s7$JQ9=Q97!#9z$Q!#9='!u&%2!x,x:1!x,@:3Q:0!t}'!va0:3Q!u?1!u8%f3O6i2K3H19!s7$Ki2L3H1!sD%Lf2O5i2M3H18!s7$M!se+!wl%Ji2N3H1!s|%N!s=+Li2O3H13!s3$O!s=+Ii2P3H1!&8'$P!s=+Ni2Q3H1!',t$Q!s=+Oi2R3H1!&'&$R!s=+Pi2S2H!t{%S!s<+Qi2T2H!ts%T!s<+Ri2U2H!wr%U!s<+Si2V2H!uX%V!s<+Ti2W2H!u@%W!s<+Ui2X2H!u$%X!s<+Vi2Y2H!s2%Y!s<+Wi2Z2H!uk%Zf6!s<&X!s+$A!&<z'!#?ID!&7k6f!&4_82fAO5O5S:4O4Q4!#kWIQ!sT%!&'WB!sM&!&'@E!sP$S:5O1Q!&&y3!s<%!&&qB!t:&!&&ZB!sM&!&&C5:5O1S:6Q!&&;,:6!$1:C!sv&s!#RNX!&5D6f0!&2872f@!wn%7O4Q!&&0JQ!sT%!&%qB!sM&!&%ZE!sP$S:8O1Q!&%;3!s<%!&%3B!t:&!&$tB!sM&!&$]5:8O1S:9Q!&$U,:9!$%>C!sv%!&$>8!#BY$!&F}5FQ:4O5!&657EQ:7O5O2S::ei2[2z!+ae$[!s+$?!s+$F!u#$1Q2<Q::pB1!sD$1!sD$1!sD$1!uN,!&Gf60O4S:;f!$pr+:;Q1SO3O2S:<!sa-@f!'44&!'$4$SO3!&GI+!+cv':=!+dL@3O4S:>!sT&!&Gt$f!#aS&1EfEO3g00D<S:?Q13f!uR$!t3+GQ!+eV1f1!so0!v3%S:@!sG,F!tf+Af0i2\2Hn!sL$\Q:>f0!#9Q%A!'+g&!tR$!uP%!tN$Q1SQ:@Q:AQ1wg00SLS:BO1Q15Q:BO1g00[nQ13!s0$\L!s0&1eSg00]NS:C!sB'^9S:D!'dt$g00_8S:Eg00``Q!sI&Q!sD'Q!s?$aD!+V=$enS:F!s1%VWQ1vO1S:GO2g00d>Q!s@$Q30!'vQ$YO7O6g00gW!sz,E!sQ$h9f0f!&v|$Og00iKS:H!{#&!s6$k!&rp$Q:HO3dg00jW!s~%f1O3O4i2]4__ffpB212]i2^8__varmap!s8$^i2_5__wit!s5$_!yW'!%WB$Q3b!xO'i2`7__arith!sP$`!y;-S!wi&e!w_:n20!&@B'!s-$1!xZ+!'2H$7Q11Q:<!xc,D!&Nn2!s++!sS$!'6]+!&`v=F!s+$G!xj$!&O\J0!&O\+!y\$2S:I!&IWZEfBO5S:J!&O\~!&O\F:JO!&O\~!&O\|GfDO5S:KO4O3S:L!&HH+:K!&O_uFfCO5S:M!&Ob~!&Ob&DfAO5S:N!&OeE!zP%_Q!zF+!&I`SE!t;%O!&Oe~!&OeF:OO!&Oe~!&Oe|G!y0%P!zF%Q!zF-P!&OhuF!#3=$R!&Ok~!&Ok&Df@O5S:S!&On9B!vI+:I!+#%/!#6n7!'i6$M!#7k+I!&_[DS:T!#6p$!#4&H:K!#6K~:LO!+oM&2O2S:U!#6,~!#6,tIfFO5S:!%/S%!sq%xf!zr$W!zo'V!#67uHfEO5S:XO5O7S:Y!zrMO!~JL:P!#4k~:QO2Q!x\5!#4C~!#4CdI!w<%!$r'$!xO,!'$nvH!#<v$[!xO%\!xOKO5f0!'N-~!'N-AJ!'8b>I!'8b0H!#4XF]Q:MQ:RQ!++XT!s^$!'&K<HQ:M!ty=GQ:RO5Q:A!#NT?Q:KO4!#Ma/S:^O2O2g01f7S:!++KPCfBfFfFf>!'?x$fFO2S:`!++5%!u88!#5=7!'eg5CO4S:a!ug$O5S:b!ul=!|Y8!'el5BO4S:c!vC$O5S:dQ:^!ul$gWS:eQ:b!t,O!sm'f4fFQ:!'ko$O3Q2[Q!s~$g01h2S:f!uzO]!ub&Q:d!s|$1]Q:!s|$f3Q:MQ3\!xB?MO4S:gfF!#U/+g!#R:%`O3!'Dn'DQ2Q!#3F+!#94DfC!#@X$h!#M\6:T!#Kt~!#KtCfD!#DS%!#<l~!#<lafF!#6s1!#<D$!#;A>!#:[wl!#:S~!#:S>f2!#9h3!#8e>!#hk%6!+O$u!y/22!zR&2g01hMS:i!t4,O2Q:]!#D=Ph!#D='1O2S:j!w2&S:kO6!wjD!sK%!zw~!zwWE!#DJ03O3S:lO3S:m!x:%!'Glb!#TG$S:n!x{;!zd~!zd/!uF'[!#ADa!#OG$S:o!uF;g01ik!{;r:kO?!{@8!{5/!+Y~$Q!#lH24uQ6\!#l`54vQ6!&OB$g01kMS:p!uf4fEfJ!#?l%>Q13Q4zQ6!&WD/4{Q6!%ON/4|Q6!&VR/4}Q6!&U?250Q6!&U/,!%kD151Q6X!#k02p!#Ps=W!s+$X!#CA+L!'1PGp!}3'3!}3~!}3BH!}316O!}5$q!zh$!#Mn6KfH!&~I$!#NnqJfG!'#I:!}K/2!}Kt!ua/!z91K!ta'!#L$qJfF!ua;O5f!|225=Q6!#y2%!&9q$!|37HfMO5Q!&6x$!|t45cQ7!$Ow%!sb7IfN!|o/5fQ6~!|M/5gQ7!&sU/5hQ7!$?I/5iQ76!|o3kQ78!|o,!%Vd15lQ7!&?E/!'_BSR!#M^>Q!#M^0P!}CQ7!}C~!}CBL!}C1:!}C%r!}C<OfL!}CxNfK!}CG6!}Ctr!}C<O!ta'!}CrNfJ!}C>0!|Y13?Q7M!|Y=LfQO5Q6v!};%!sH7MfR!|{/6>Q7!&-s/6?Q7!&dx/6@Q7!&3@/6AQ7`!|{26BQ7b!|{+6B!|{16CQ7!&2%/!|yRV!|y?U!|y1T!|yQ;!|y~!|yBP!|y1>!|y%s!|y<SfP!|yxRfO!|yG:!|yts!|y<S!ta'!|yrRfN!|y@!|?7OfTO5Q7T!{g-pQ8<!{x0qQ8=!s70rQ80!s70sQ83!|B3tQ85!|B,t!|B2uQ88!|B,!|@RZ!|@?Y!|@1X!|@Q?!|@~!|@BT!|@1B!|@%t!|@<WfT!|@xVfS!|@G>!|@tt!|@<W!ta'!|@rVfR!#:;B13Q71Q8HO3Q7z!{Y,7OQ8!#9?/7PQ8!&w+/7QQ8!%uN27RQ8U!{{+7R!{{17SQ8!&za'!{yR^!{y?]!{y1\!{yQC!{y~!{yBX!{y1F!{y%u!{y<[fX!{yxZfW!{yGB!{ytu!{y<[!ta'!{yrZfV!{yG]Q8sO3Q8M!{W-vQ9!#K~/7wQ95!{h3xQ8|!{h,x!{h2yQ9!$Ay%!{fRb!{f?a!{f1`!{fQG!{f~!{fB\!{f1J!{f%v!{f<_f\!{fx^f[!{fGF!{ftv!{f<_!ta'!{fr^fZ!{fF81Q9FO3Q8y!{U,8JQ9n!{U28KQ9p!{U+8K!$pR1LQ9tO3!{STf!{S?e!{S1d!{SQK!{S~!{SB`!{S1N!{S%w!{S<cf`!{Sxbf_!{SGJ!{Stw!{S<c!ta'!{Srbf^!{SGR!$ht7!%70$9GQ19Q9LQ9M!{+Rj!{+?i!{+1h!{+QO!{+~!{+Bd!{+1R!{+%x!{+<gfd!{+xffc!{+GN!{+tx!{+<g!ta'!{+rffb!{+@!#74+~!%+]:hO4!%$z-!'\e196!$p=7iO!#@}+!$cU+9>!$|k7k!sS9?!$|P7!sS+!#Ta$!xH3k!#]z-9@!${g:kO4S:y!%$c09AQ2rQ!s<4B!${G7!u&/13Q9C!${/7!sL+!w-+9;Q2|!t3+!s9'!vq1D!$zs7!sr$!#Ul&!#LwWn!#3\>m!#3\0l!#3\PS!#3\~!#3\@h!#3\0V!#3\$z!#3\;kfh!#3\wjfg!#3\FR!#3\sz!#3\;k!ta'!#3\qjff!#3\=]!}~2O!~S8m!~S8!~P7i!%0:9n!~h?ifn!~h/!~e:iO4S:{!%/n<nO4S:|O1S:!'9a/2rQ!s\%rQ!sD%!#td/!#356i!%/n9nO4S;!#ag/!#3M6i!%/n9!sd$1!#3h12|!tk$S;2!s1$|O1S;3!#3s';2!$pfC!t=$!s>7!t=$!#433!x2Hj!x2:o!x2?jfo!x2FjO4S;5!x2=oO4S;!&%s4!sY%rQ!sA4u!u4:u!u4>!x%=j!x%:o!#8h32|!tb$S;7!s1$6!#8p,;7!w{Ej!w{:o!#9,2!#9'Qr!#9'>q!#9'0p!#9'PW!#9'~!#9'@l!#9'0ZO3O3S;8!#9';ofl!#9'wnfk!#9'FV!#9'r!ua0!xB1o!ta'!#9'qnfj!#MgB!#3J@l!#3J9q!#3J>mfr!#3JEmO4S;9!#3J<rO4S;:O1S;;!#3M29!#3M%!sD$<!#3PBm!#3P9!t/$=!#3SBm!#3S9!sd$>!#3V59O1S;?!s1$!tn$!&6k+;?!#3YDm!#3Y9!t=$A!#3\0!wF;nfs!wF/:}!w%;sO4S;B!#720:~!vy$!s<2;0!va8s!#730;1!vI8s!#6v3;!vI%B!#6n-3!v;1;!u~9s!#6Y0!#6WQv!#6W>u!#6W0t!#6WP[!#6W~!#6W@p!#6W0^!#6W$C!#6W;sfp!#6Wwrfo!#6WFZ!#6WsC!#6W;s!ta'!#6Wqrfn!#6W?!}M7pfu!#5mEqO4S;D!#5m<vO4S;!%^n4!sY%rQ;EO1S;F!#5jBq!#5j9!t+$G!#5jBq!#5j9!sd$!&x-5;DO1S;I!s1$!tn$!&x-+;!&x-Eq!#5j9!t=$!'M^0!#49+;!v_;wO4S;L!#551<!vZ$!s<3=!vB8w!#5K1>!v&8w!#5K4@!uw$L!#5K-!%zo1;A!u_8w!#5K-!#5IQz!#5I>y!#5I0x!#5IP_!#5I~!#5I@t!#5I0b!#5I$M!#5I;wft!#5Iwvfs!#5IF^!#5IsM!#5I;w!ta'!#5Iqvfr!#DzB!#5+<tO!+>8=yO4S;N!#5%3!sQ7uO4S;!++>%!sF7zO4S;P!#PlDu!#5V9!sf$Q!#5VBu!#5V9!sd$R!#5V5OO1S;S!s1$PO1S;T!~`,S!#5VDu!#5V9!t=$U!~x,!#4B,F!v?;{O4S;!&=S1;G!v&8{!#5>1!&dB8{!#5>4J!u_$!&G`-;!&c|1;!&c|8{!#5>+!#5<Q~!#5<>}!#5<0|!#5<Pc!#5<~!#5<@x!#5<0f!#5<$W!#5<;{fx!#5<wzfw!#5<Fb!#5<sW!#5<;{!ta'!#5<qzfv!#5<F!|k9x!#5<$!sC9}O4S;X!#4IDy!#4I9~O!#^7Cy!#4F9~O4S;Y!#4F5NO1S;ZQ!&,S9~O4O1S;[!}},Z!#4[Dy!#4[9!tR$\!~='!#3],Q!ud7p+01@!#4-1R!uR7!sO0!#41+T!uJ:!sU'!#4I,T!#4I1U!u57!t5+!#4JTp+01C!#4M=p+01B!#4P/p+01A!#4SPg!#4S~!#4S@|!#4S0j!#4S$]!#4S:!vh$f|!#4Vw~f{!#4VFf!#4Vs]!#4V:!ud%{!#4Yw~fz!#4YFu!wy8!}';B!#3lD}!#3l8!{N$!}@42|Q;XO1S;^!}H>C!#3o$_!}K,!,yaD!tU$!}`:CO4S;!%,3$!#3p-Y!u,;D!#3G4[!t}>D!#3G0[!#3G1\!te;!%+D%!#3ETG!#3EAF!#3E3E!#3EPk!#3E~!#3E?p+01A!#3H0n!#3H$a!#3H>D!s^%!#3Ku!yV$!}m$!#3QFj!#3Qsa!#3Q>D!tg-!#3Tp!um$f~!#3WFx!x3;!sA;F!~t7!|j:B!~i%b!sI>G!}51b!#31C!s~&!sA;G!}M%!~^1_!tO>H!tO1!+O$1;`!t7;HO!-y&Sp+01K!~\BJ!~\4I!~\Qo!~\~!~\E!%1E1r!~\%c!~\?H!s^%!~\zGp+01D!~\Gn!~\tc!~\?H!tg-!~\u!um$C!~_@!}vFE!}v%d!sI>J!|M1d!}vHF!}v=K!yW%!{6&!%2~/0frO4!}$UP!}$BO!}$4N!}$ES;e!}'/1!}'~!}'EJ!}'1w!}'%f!}'?M!s^%5S;g!}-yLp+01IO5S;hO5S;i!}4Cs!}4tf!}4?M!tm+j!}7y!uv$HO5S;kO5S;l!}=9pB112Afrp!{T4!-b;'0O2fsO4!vJ+!sK8!-&@$!|'VS!|'BR!|'4Q!#:,F!{so3!{sQ!%/m1yO3!/Hn&!zg9O!s[%!#7-%!zO,1!zOs!u<PM!u<1z!~1%m!{9?P!u?&S;n!{9y!vH$!%2:;!{3+tp!zf=3O!s2'2f0O2S;oO4!%_7~!%_7@p+01T!{gBS!{g4R!{gG!{DL4Q!xD%S;p!z`;!xG$MO5S;qO5S;r!z4N1!t++sQ;nO5S;t!%`{U;rQ;tO!vd?RQ;rO5S;u!vh>QQ;tO5S;v!vl0!%<N&S;w!s>+!%\$7!vqM5!|yQN!|y1{!#37BQ!s[%5O5!%b}2;xO2S;yO2Q!-hHPQ;qQ;nQ;pQ;sQ!%c^Pp!#:j&L!y@+!s'$!-i8$!w$%O2S;zO!%d#$!-iJ5;sO4!-iG&;uQ;yQ:eQ;u!x5=!z=8c!yv$O5f}!xD%;p!%bI,;vQ;xQ!%bD8!yU%!xL8]Q;qO5O5Q;v!s}'1]Q;sO3O3f|Q;r!%bJ@;rO4S;{!uz%!#Ex'{!%bM$;zO3!%bM+!}m$!&1/$4f0!%QO1Q1VQ1\!s1$O1O4!-?j1!#3mHR!#3mA!%EL$;w!#EI?|!#<Gp2!|6QK!|61x!#:1$}!|9?N!s^%5S;~!#:1x!t/$JO5S<0O5O7O!-Af%012A!#:@$!-+U0O1!xW-5!xW6!xT$1O!$3l$!#BP8!sI+!#BNWQ!xvBP!#9e3O!#BNi!#I48;gO5S<1!#A1~f0Q!y<&!wk%!xt^!#H{$!#GoB!wx;Q;o!}t4!|bJ!v[:!{<M!#=HN!vK/!{8/!ztD!#4T/!#B4y;eQ;iQ;l!#?,ViQ;l!#?,?NQ;i!|,@MQ;l!|-2!%^l+!#>|><1!#=C2<!#zY$!#<]PQ;hQ;kQ1SQ1S!#=@U!s'$Hp!#=E&!s'$D!#=@+L!#<u$2!u;$SO2S<3!%z?;!vM%!#8;7K!sS8IO4S<4Q;hO5O5S<!w+A!zn8K!sS8HO4S<6Q;k!s~%7Q<!vu$eQ<5!t-Rc!sk&fy!xF%<4!#?%,!t#$!#?%=N!#?%;!ug$Q<7!s}'1]Q<6O3O3fxQ;iQ:1!#?%>iO4S<8!wc%!#?%&<8!#?%$<3!#?%4!#9l>!sB6p!sB&K!s+$M!-Tz,000!-Tz$!&,U$!sF%!s+$J!sLB!-k|$L!sL+1!sL8L!s+$I!sLBI!s+$N!sLBN!s+$O!sLBO!s+$P!sLBP!s+$Q!sLBR!s+$S!v$BS!s+$T!sLBT!s+$U!t@BU!s+$V!sLBV!s+$Y!sLBY!s+$W!sLBW!s+$Z!sLBZ!s+$X!sLB!-r;%!s+$BOJ!#Cy%2!#Cy1!}F0fBO4O3g01ln!#5=DfCfB!/<;RCfBf>!/<;$!#=$-:]!&P&~!&P&EM!#sH%!%{d'!&@{~!&@{Y:!%J[$:l!&$A&!%{,$!%zD<!&'6y!&LXLR!vt<!&?;~!&?;P:[!vt2!%|[$!%{r<O9O5e!/E]%1020101!/E]$!sE$:f0O1!&>,~!&>,A!$,?>f!$,<$:=!#Ju?!#Fu4fCf@O5S<9!#Hq6fCf?O5S<:!#DKU<9Q<:!&>O<EQ<9!uC=DQ<:!#DE,fC!#\C&<;!#DE@:N!#DE3<!#DEUf@f?fCfCf;!&>\%CO2S<=!&>\<E!#C@Jf@O4S<>!ut$O5S<?!uy=!{z72>!v8$O5S<@Q<<!#Bw%?!shN1c!sh&f1fCQ<>!#Bq-@Q<<!#Bq9!uX;]!u@&Q<@!sw$1]Q2>O3O3f0Q<9!#Zn@<9O4S<A!&lC,<A!#Bh%=!#Bh-!#BF1601i2a2F4!}Q$ai2b2F3!s2$bp!$PfPE!|_?D!|_$<;!$',@!#4-+Jf@!&e0+B!#If%B!#QDYfB!}0%CO!&e0~!&e0E<CO!&e0~!&e0h:!#fq%!&]K'N!#{Ja!{:$7!#8t<!&dQT4c!sv'!&d7=!yW%_Q<B!#YJYfBf>O5S<!-{hG!#>]~<DO!&d7~!&d7h:S!yM2S!#]ea<:!yMV!t7@4e!yM7O5ei2c2_H!t#$ci2d2F!#4A$d!#M2AAi2e2F!#QZ$e!sREf2H!sR%f!sRC!s+$!#KV'!#7-/Gg01nNS<E!|3@f4f2f1O8Q!sN%!v4<f3!sN%!uz$g1!uy%g!s+$9i2h3err!s3$hi2i2g!v4%i!s+$;o").
Qed.

Lemma R_gz_error_f : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2') (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <-. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b (Hab & F1 & F2 & _). split; [exact Hab | split; assumption].
Qed.

(** An error that is not Z_OK leaves the handle in error (gz_comp's -1 returns, for gz_write's callers). *)
Lemma R_gz_error_ne : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  err1 <> Z_OK ->
  RM (fun g1' g2' => RG g1' g2' /\ efr g1 g1' /\ efr g2 g2' /\ g_err g1' <> Z_OK)
     (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <- Hn. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b (Hab & F1 & F2 & F3). split; [exact Hab | split; [exact F1 | split; [exact F2 | exact (F3 Hn)]]].
Qed.

Lemma R_gz_error_rg : forall (g1 : G1) (g2 : G2) err1 err2 msg1 msg2, RG g1 g2 -> err1 = err2 -> msg1 = msg2 ->
  RM RG (gz_error ops1 g1 err1 msg1) (gz_error ops2 g2 err2 msg2).
Proof.
  intros g1 g2 err e2 msg m2 H <- <-. eapply (rh_mono _ _ _ _ _ RH); [apply R_gz_error; exact H|].
  intros a b [Hab _]. exact Hab.
Qed.

Lemma R_gz_reset : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RM RG (gz_reset ops1 g1) (gz_reset ops2 g2).
Proof.
  intros g1 g2 H. unfold gz_reset. cbv zeta. gsimp. rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)).
  rbind (fun (h1 : G1) (h2 : G2) => RG h1 h2).
  - apply R_gz_error_rg; [| reflexivity | reflexivity]. destruct (g_mode g1 =? GZ_READ); rg.
  - rret. apply RG_ain_le; [rg | reflexivity |]. gsimp. pose proof (wf_ain _ (rg_wf _ _ _ _ H0)). lia.
Qed.

End Ops.

(* ------------------------------------------------------------------------- *)
(* The walker                                                                *)
(* ------------------------------------------------------------------------- *)

(** A side goal of a call rule. *)
Ltac rside := first [ rg | req | rarith | assumption ].
(** An error code that is not Z_OK. *)
Ltac rerr_ne := unfold Z_OK, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR; lia.

(** The effects and GzOps' runs, for [rwalk]'s binds (the relation comes from the rule). *)
Ltac rc_O :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rside | eapply (W_fresh H); rside | eapply (W_write H); rside
        | eapply (W_lseek H); rside | eapply (W_close H); rside | eapply (W_d_init2 H); rside
        | apply (rh_d_end _ _ _ _ _ H); assumption | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_write H); rside | eapply (R_c_read H); rside | eapply (R_c_lseek H); rside
        | eapply (R_c_close H); rside | eapply (R_c_open H); rside
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rside | rside | rside | exact Hn]
          end
        | eapply (R_gz_error_f H); rside | eapply (R_gz_reset H); rside ].

(** The default relation at two result types: [RG] on states, [RGo] on handles, pairwise on pairs, [True] on
    [unit], equality elsewhere. *)
Ltac rrel RD RI T1 T2 :=
  match T1 with
  | gzst ?a ?b ?c => match T2 with gzst ?a' ?b' ?c' => constr:(@MRel.RG a a' b b' c c' RD RI) end
  | option (gzst ?a ?b ?c) =>
      match T2 with option (gzst ?a' ?b' ?c') => constr:(@MRel.RGo a a' b b' c c' RD RI) end
  | prod ?A ?B =>
      match T2 with
      | prod ?A' ?B' => let R1 := rrel RD RI A A' in let R2 := rrel RD RI B B' in constr:(Rprod R1 R2)
      end
  | unit => constr:(fun (_ : unit) (_ : unit) => True)
  | ?X => match T2 with X => constr:(@eq X) end
  end.

(** The default relation of a bind head the walker walks itself, by its result type. *)
Ltac rdef m1 m2 :=
  let H := rh_of in
  match type of H with
  | RelHyps _ _ ?RD ?RI _ =>
      match type of m1 with
      | _ ?T1 => match type of m2 with _ ?T2 => rrel RD RI T1 T2 end
      end
  end.

(** Two tests that disagree on related states: a contradiction ([nrm] unfolds the caller's predicates). *)
Ltac rkill_body nrm E1 E2 :=
  exfalso; gsimp_in E1; gsimp_in E2; try nrm E1; try nrm E2; gsimp_in E1; gsimp_in E2;
  rsync_in E1; rsync_in E2; first [congruence | rewrite E1 in E2; discriminate
                                  | simpl in E1, E2; rsync_in E1; rsync_in E2; first [congruence | rewrite E1 in E2; discriminate]].
(** ... against the test just cased, [E] (each new test meets every older one once, not every pair again). *)
Ltac rkill1 nrm E :=
  lazymatch type of E with
  | _ = true => match goal with E2 : _ = false |- _ => rkill_body nrm E E2 end
  | _ = false => match goal with E2 : _ = true |- _ => rkill_body nrm E2 E end
  end.
(** Case [b], then try to kill the branch against the older tests. *)
Ltac rcase nrm b := let E := fresh "Hb" in destruct b eqn:E; try (rkill1 nrm E).
Ltac rcase2 nrm b1 b2 :=
  let E1 := fresh "Hb" in let E2 := fresh "Hb" in
  destruct b1 eqn:E1; destruct b2 eqn:E2; try (rkill1 nrm E2); try (rkill1 nrm E1).

(** A test in a bind head's arguments, cased before the head is walked at its default relation, so that [rc] sees
    each branch's arguments.  Off by default (it doubles what follows the head); a file that needs it turns it on with
    [Ltac rbind_case ::= rbind_case_on]. *)
Ltac rbind_case m1 m2 nrm := fail.
Ltac rbind_case_on m1 m2 nrm :=
  first [ match m1 with context [if ?b then _ else _] => rcase nrm b end
        | match m2 with context [if ?b then _ else _] => rcase nrm b end ].

(** A rewrite that makes the two sides' terms meet, for the files that need one ([Ltac rwalk_norm ::= ...]; it
    must make progress or fail). *)
Ltac rwalk_norm := fail.

(** One lockstep step: hypotheses, a return, [unr], a bind (a [gret] head binds its exact values; another head
    needs [rc], else it is walked at its result type's default relation), a case both sides make (on the same
    term, or on related states' fields), a [let]. *)
Ltac rwalk_step rc nrm :=
  first
  [ progress rhyp
  | progress simpl     (* reduces a projection of a setter, leaves bare setters folded *)
  | match goal with
    | |- context [in_avail (_ _ _)] => progress (autorewrite with gzu)
    | |- context [in_off (_ _ _)] => progress (autorewrite with gzu)
    | |- context [in_end (_ _ _)] => progress (autorewrite with gzu)
    end
  | progress rsync
  | rwalk_norm
  | progress (cbv beta iota)
  | match goal with
    | |- _ (gret _ _) (gret _ _) => rret
    | |- _ (gunr _) _ => runr
    | |- _ (gbind _ (gunr _) _) _ => let H := rh_of in apply (rh_unr_bind _ _ _ _ _ H)
    | |- _ (gbind _ (gbind _ _ _) _) _ => let H := rh_of in apply (rh_assoc1 _ _ _ _ _ H)
    | |- _ _ (gbind _ (gbind _ _ _) _) => let H := rh_of in apply (rh_assoc2 _ _ _ _ _ H)
    | |- _ (gbind _ (if ?b then _ else _) _) (gbind _ (if ?b then _ else _) _) => destruct b eqn:?
    | |- _ (gbind _ (match ?x with _ => _ end) _) (gbind _ (match ?x with _ => _ end) _) => destruct x eqn:?
    | |- _ (gbind _ (if ?b1 then _ else _) _) (gbind _ (if ?b2 then _ else _) _) => rcase2 nrm b1 b2
    | |- _ (gbind _ (match s_z (g_strm ?a) with _ => _ end) _) (gbind _ (match s_z (g_strm ?b) with _ => _ end) _) =>
        let Hz := fresh "Hz" in
        match goal with H : MRel.RG _ _ a b |- _ => pose proof (rg_z _ _ _ _ H) as Hz end;
        destruct (s_z (g_strm a)) eqn:?, (s_z (g_strm b)) eqn:?; cbn in Hz; try contradiction
    | |- _ (gbind _ (gret _ ?a) _) (gbind _ (gret _ ?b) _) =>
        let H := rh_of in
        apply (rh_bind _ _ _ _ _ H _ _ _ _ (fun x y => x = a /\ y = b));
        [apply (rh_ret _ _ _ _ _ H); split; reflexivity | intros ? ? [? ?]; subst]
    | |- _ (gbind _ ?m1 _) (gbind _ ?m2 _) =>
        let H := rh_of in
        first [ eapply (rh_bind _ _ _ _ _ H); [solve [rc] | intros ? ? ?]
              | rbind_case m1 m2 nrm
              | let R := rdef m1 m2 in apply (rh_bind _ _ _ _ _ H _ _ _ _ R); [| intros ? ? ?] ]
    | |- _ (if ?b then _ else _) (if ?b then _ else _) => destruct b eqn:?
    | |- _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x eqn:?
    | |- _ (match s_z (g_strm ?a) with _ => _ end) (match s_z (g_strm ?b) with _ => _ end) =>
        (* the zlib states of related handles: the same constructor, related contents *)
        let Hz := fresh "Hz" in
        match goal with H : MRel.RG _ _ a b |- _ => pose proof (rg_z _ _ _ _ H) as Hz end;
        destruct (s_z (g_strm a)) eqn:?, (s_z (g_strm b)) eqn:?; cbn in Hz; try contradiction
    | |- _ (if ?b1 then _ else _) (if ?b2 then _ else _) => rcase2 nrm b1 b2
    | |- _ (let _ := _ in _) _ => cbv zeta
    | |- _ _ (let _ := _ in _) => cbv zeta
    | |- _ ?m1 ?m2 =>
        (* a call in tail position: its rule, weakened to the goal's relation *)
        let H := rh_of in eapply (rh_mono _ _ _ _ _ H); [solve [rc] | intros ? ? ?]
    | |- _ ?m1 ?m2 =>
        (* a test inside a term both sides match on (a pair a test computes): case it *)
        match m1 with context [if ?b then _ else _] => rcase nrm b end
    | |- _ ?m1 ?m2 =>
        match m2 with context [if ?b then _ else _] => rcase nrm b end
    end
  ].
Ltac rwalk rc nrm := repeat (rwalk_step rc nrm).
Ltac nrm0 E := fail.
(** Fails, showing the goal, if any goal is left. *)
Ltac rdone := match goal with |- ?G => fail 0 "REMAINING" G end.
