(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec StoreOk SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 RefMemcpyLib LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import U9MainEntry U9LibStdioCall U9ExitBase U9ReadBase U9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9LfBase () := KReplay.lz_vm "##lLC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02I!sD+4Init5Logic2eq00I!ue?0!vG<6modulo!vK@!uY-5Lists7ListDef6Forall02I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only8SymExec23SX26kentry00C!t6t=!t6'Sound4SX2S9!t<%_okC4ELinuxProcessSemantics?!s<23Run<run_segmentsC:!tvs5WorldQTgtO_!sk9_!sg$1M?loaded!tZ,8!tZs6RunCtx6rc_inp!t-|5rc_s!t,~rc_mbK!zx~!zx-5!t6~3SX24expr!#4_-!~}$9Datatypes3nat!}~/!sE24list02!v'~!v'/6!t6~!t6/7!t6~3SX25saddr!#8P>1Z03!wZA2!y/~!y/,1!w8~!w8/4!t6~!t6/!{0C!sF3!#;n$3and01!#>r=tC!u5~SX26edenot!tk84True01I!sB=0I4!u0&9micromega:ZM!s1';!uE%!u+$!#>M-!v?80K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!|W%!stC3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#DJ:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!}4<>pow_pos_nonneg!sN<3pow!sC<:pow!sg'!tV59SatDivModCZ_mod!sP&!s,&!{x@2!{ZF8!yUE2!yUI!#9&<6option!t^H5I!#5[;!#Go~!#Go+4flatI!#;E?!#K_<3ad!yC=6of_nat!#HnJ>Riscv!sE+8store_ok!#NT@7Z_to_bv!vJ~!vJ,6estart!#Flt9SymDriveX:flat_intro!zhE3!sIE7!|@@!sgF4!{tI!#=H<3subC!{K76eq_ind!#=e~SX26a_base!t4~3SX25a_offK!#7%?!#>:/!#3kD5Psatz06!sOK2!tLN1!wW88!wW%_r!|[~!|[,7u_small!t;u4UnpW:U9ExitBase=!#3Q&_data!zg34Znat5Nat2Z9i!#:x&I!#8&B0I!#4E?2bv00C;!uPx4MrP98U9LfBase7LfEntry?lf_img_clear_of!xP87and_!#C54!#?l%or!#Ei>prod!#?l>!sF$!#GA85False!sc4!tE,!#@K+!#]R$4List2In!#ZAt!v`66lf_ivs!u03Peano2le00!#8>t8PropExec3rdn!#5W~SX26a!#L>6!{851!#=?Y@word_to_le_bytes!#C[5;ZifyClasses;rew_iff_rev!sQB5mkrel!}g>6inj_le!#=#~;!v]%_lit!z~=2!#eSB1!#6Q~!#6Q+know_ok!|E~!|E,5knLF0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition lf_ivs : list (Z * Z) :=
  [(0x10000, 0x22ed0); (0x22ed8, 0x24100); (0x24101, 0x24149); (0x34149, 0x74180); (0x741b4, 0x74200); (0x74208, 0x74220);
   (0x74228, 0x74240); (0x74250, 0x74260); (0x74268, 0x94278); (0x94290, 0x944b8); (0x944c0, 0x944c8); (0x948f8, 0x95000)]%Z.

(* [comment removed for export] *)
Definition knLF0 : list kentry :=
  [
     KAlign (EVar 0) 16;
     KRange (EVar 0) 0x7fff80000000 0x800000000000;
     KWr (SA (EVar 0) (-6144513)) 6144513;
     KRange (EVar 2) 0x7fff80000000 0x800000400000;
     KWr (SA (ELit 0) 0x23000) 0x72000;
     KImg 0x10000 0x22ed0;
     KWord (SA (ELit 0) 0x22ed0) 8 (ELit 0x944b8);
     KImg 0x22ed8 0x24100;
     KImg 0x24101 0x24149;
     KImg 0x34149 0x74180;
     KImg 0x741b4 0x74200;
     KWord (SA (ELit 0) 0x741a8) 4 (EVar 5);
     KImg 0x74208 0x74220;
     KImg 0x74228 0x74240;
     KImg 0x74250 0x74260;
     KImg 0x74268 0x94278;
     KImg 0x94290 0x944b8;
     KWord (SA (ELit 0) 0x944b8) 8 (EVar 4);
     KImg 0x944c0 0x944c8;
     KWord (SA (ELit 0) 0x944db) 1 (ELit 0);
     KImg 0x948f8 0x95000;
     KRange (EVar 5) 1 4194303]%Z.

(* [comment removed for export] *)
Definition ENVL (BL : list (list byte)) (vals : list word) : env := Env (vals_ev vals) (blobs_ev BL).
Definition valsLF (sp0 pp : word) (tid : Z) (R : bvmap 5 word) (cw : Z) : list word :=
  [sp0; pp; pp; pp; Z_to_bv 64 cw; Z_to_bv 64 tid] ++ junk_vals R ++ [Z_to_bv 64 0].

Section LfEntry.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variable sp0 : word.
  Variable BL : list (list byte).
  Hypothesis Hvsp : valid_sp sp0.
  Let SPlo : (0x7fff80000000 <= bv_unsigned sp0)%Z := proj1 Hvsp.
  Let SPhi : (bv_unsigned sp0 <= 0x800000000000)%Z := proj1 (proj2 Hvsp).
  Let SPal : (bv_unsigned sp0 mod 16 = 0)%Z := proj2 (proj2 Hvsp).

  Variables (pp : word) (tid : Z) (R : bvmap 5 word) (M : word -> option byte) (cw : Z).
  Hypothesis Mstack : stack_writable M sp0.
  Hypothesis Mimg : Forall (fun iv => img_clear M (fst iv) (snd iv)) lf_ivs.
  Hypothesis Mtid : cell M 0x741a8 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Hypothesis Mgot : cell M 0x22ed0 8 0x944b8.
  Hypothesis Mcanary : cell M 0x944b8 8 cw.
  Hypothesis Mnl : cell M 0x944db 1 0.
  Hypothesis Hpp1 : (bv_unsigned sp0 <= bv_unsigned pp)%Z.
  Hypothesis Hpp2 : (bv_unsigned pp + 8 <= bv_unsigned sp0 + 4194304)%Z.

  Let E : env := ENVL BL (valsLF sp0 pp tid R cw).

  Lemma lf_img_clear_of : forall lo hi, In (lo, hi) lf_ivs -> img_clear M lo hi.
  Proof. intros lo hi Hin. exact (proj1 (Forall_forall _ _) Mimg (lo, hi) Hin). Qed.

  Ltac kimg := split; [lia|]; split; [lia|]; apply lf_img_clear_of; cbn; tauto.
  Ltac kcell H := split; [lia|]; split; [apply flat_intro; cbn [edenot a_base a_off]; rewrite ?(u_small 0) by lia; lia|];
                 rewrite adenot_lit0; cbn [edenot];
                 first [exact H | rewrite H; reflexivity | idtac].

  Lemma know_okLF : know_ok (run_segments RSEGS rc_inp rc_sp rc_mb) E M knLF0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U9LfBase ()) [] "#&Msp%1p%2p%3p%4p%5p%6p%7p%8p'2p,4SPlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w/%hiQ10Q1?Q11!v?D!s%~1=!uj9@!s51A!s,%B!sS7!s$?S1C!uf&alg003aS1Dg004;S1Eg004YS1F!u{'<O1S1GO2S1Hg0059S1IO3g005WS1Jg0068S1Kg007`S1Lg009Og00:Hg00<Tp,4RCa1O1g00>4!s4/?S!s4+O4S1Mp,1Ep,1MO3S1Ng00A2g00BZS1Og00D@S1PO1Q!tU%Qg00D_S1RQ!tF$E?S1SQ1OQ!sI%7Q1CO3S1TQ!sG'FgS1Ug00HOS1V!sO'g00J6!zt$!wH;3!s543!s;'!s2/4!vp'W!w9A!s$'S1XO1S1YO2S1Z!w#$!s6$[O2S1\!u&%Q!uF$g00JTS1]Q1]!u$$O1S1^!uX&!zZh3Q!yOW_O3S1`!tw'UQ1Vg00K3S1aQ1IO1!tjL!v_%!}I$b!t@AcO2S1d!ukO!x%+5O1S1e!t,?!t1%fO2S1g!yH+LYS1h!t?$@O1S1i!tJ4!xu/!x~2!uC6S1j!s3/kO2S1l!t;+NAS1mQ1VQ!v`+!sG$nQ!xi&!s%/^O1S1oO1S1pO1S1q!sy'r!sc$1!tp1!tm/!v62!u9/:!si%s!s,%tO1S1uO1S1v!u$,wO!uH4xO1S1yO3S1z!xz'h!tP4!um0{!x0@!||2s!t<1|!s51}!s,%~O2S20!tM13Q!sD&21!s6'!t/23Q!su1!sT%2O2S23!sr4!sb5!tz5!s>/!#9e$24!t/3!t?55!v,=3!t1:!{/-S2!#</'S27!t&38O2S29!w^7!zn-27O1S2:!s`1;!|uC3Q!tH'S2<O1S2=!s2%>!sl/?O2S2@!tN'!{C1!y922Q!tQ3AO2S2BQ1pQ1OQ1qO1S2CO3S2D!y~<!tK1E!u973Q!tw'F!sR/GO2S2H!t#=!sS0I!v::3Q!v$%JO1S2KO!uC0LO2S2M!t/:!sb%!sX2N!u5:J!sE%O!sR/PO2S2Q!u5=!sS0R!wB4!#3&-!y2+!~U&S2S!tf/!s;'TO2S2U!uF?!tL,!sg8VQ1xO2S2W!y49!sB$XQ1r!xk$pO1S2YO3S2Z!tA=!tG+w!t0%[O1S2\!tB/]!v74!sE0^O2S2_!zl<!#8402[!uF1`O2S2a!#=:&!s_'O3S2b!#5n<!wB5!s>%uO1!s$;S2c!}QC!sp/t!sp=O1S2dO2S2e!to'SQ2C!t'$4!ui0!s%/!#H}1S2fO3S2gg00OiS2hQ1K!uk%iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3g00PIS2}g00PdS2~Q1I!#DF$30Q1DQ1EQ1FQ18Q1>g00Q@S31p,1E!#C}&O2O2S32!sX$Q!#FG%RfS33g00SBS34Q2hg00S^S35O1g00TJS36Q!s3'jS37Q1E!s3$UHS38!s3+fS39g00VJS3:!s;'W5S3;g00WTS3<Q3<g00X4S3=g00XTS3>Q1Eg00Y?S3?!u-$IO2S3@g00YbS3AQ!s<&GO2O4g00ZIS3BO7g00ZiQ!t3&Q3=O2S3Cg00[Kf0f2g00\=S3Dg00\WS3Eg00]7S3FO2Q1DQ!s6%Wf0f2O2Q3FO3dg00^C!tL%f1O3O4S3Gi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q30f0i237__arith!s<$3i247liafas!sM%4!#K5%O4Q1LQ!#Ig+Q1QO4eQ1J!zI$NQ1TQ2|g00^bS3H!{Y'!#<E$3!#7$'WO1S3JO1S3KO2S3LQ!xv%3!v`$MQ10!s4$KO2!s?%g00_JS3NQ3!s<%S3OO2pB1000!s+%S3P!s['!si$QQ34g00_gS3R!s[%f1O3pB0000i252HapB0125S3SQ!sS$!sd'!s~/!sF$Tg00`KQ1?!zc&U!sP&1?O2!s1'G!s1,H!tf3VQ33i266__sat3!vh$6i27!s6%4!s6$7i28!s6%5!s6$8S3W!ta$EQ2h!zy$Q!{%,a<S3XQ1Ef1O2S3YQ!{%,aZS3Z!yo,;Q!zr$Q3=Q39!s=9!{#&b>S3[!yY$4O2S3\g00baS3]!{#'CO2S3^O4Q3BO7S3_g00cHS3`Q3<O1Q!tBV!t#'7O2S3aQ3]Q3\!t,+bQ!t$&g00cjS3c!sn9bQ3_O7O8O8Q3CQ3G!{R%!{F%!{=%i294__x1!xX$9!t?$0f0!uE&d!ww$7f1O2g00dNS3e!s8&2O2S3fQ10f2!sR$!x?1!y,$9f0Q1?!#Vm%!#Z}%O3!|E':;!|E&_de!}#%:!|@3T!|@1\Q2{Q2}g00diS3g!#5F$ZQ1[O3!wh%fSS3h!yy%!xf%iQ10g00g2S3jf2g00gOS3kf1O!sD$lQ1[O2S3m!#3:'goS3n!tQ%Mg00hoS3oQ1>Q3jg00iUS3p!tC&O2f3O2O2f2O4Q3FO3S3q!uv/i2;1m!u{$;i2<1d!s1$<g00kAS3r!#7P-Q1YQ1[Q!{1;Q!zz,!yY<!xy+!ydB@Q3]g00lhS3s!s7$\!yx'YO2O3S3t!yt&!yC=!y;/Q17f0!~1+3jf1!so$S3u!~{0!xt-loO2!xm%!x^'!sa&Q32!sb&vO2eQ33Q34!v$5!#:1$!v,,!ucD!uU'!xT$w!uS&!uQ;!#4I&!sS$xf0!tw-4Q3xe!wi`_!wiJtQ3Ag00mKS3y!~`,!#7S$zQ1>O3S3{!wlN3dQ2~Q3uQ!#8c$11Q1=O1S3|O2S3}!wn;hiO2S3~!wq02~Q3vQ3}!wf$!v$~!v$'s!v-'wO3!x9$!umR10!yn$u!x?$Q!ub3Q!uT2!sT&v!sT,eO8!sp$hQ3iQ3m!uj,!#9e7mnS40!sV$XQ1Ef2O2f!zo+O4S4!ztKs!#4w$nLQ!}V&!ut$!#9l$!#>^%2S42O3g00no!vD,42O3!{FB!v<%i2=4__x!s4%=!uF&!#D~$3jg00oVS43f0!u~$f1O2!v5$jf0!}U$f1O2O3!v`%!s+$=f0f5Q1?!~53!sv&Q43Q1?!|a%44f3!su'!s;$YO2S45f3O!uD$103!sZ'4f4O2!te&3EQ!#77'Q3oQ1>f0O2f4!#6t%i2>1z!uA$>p,6Mstackf4f3!z``!#3]E!#<u'46!{5+46!#65JIf0O2S47Q3i!}61f6f4!vi2!z5>Q!yl/!uBW!#8S&42O3S48!uP$!#5|&S49!uP,9!uPC!yd10!yH$f!zi$:!|`%!s:%1f2O2!s7$!un/!y`'Q3kf5O1f6f3!#>d&!u{%O4!y-$5f4O2f0O6i2?2H!vE%?!y;9!y}'8!s2$1p,1Eg010OS4;Q1Z!#M5$g0125S4<!s7&!#=f1eQ3qei2@2Hm!uS$@i2A2Hd!s2$A!s+$;!s+$<!#I^4\!#@D0`Q2z!x501RQ35g013ZS4=g014FS4!#E9$14oS4!#:Q$oO2S4@Q!s?$Q!s:&!#j>%2!s6'PO2S4AO3!|N$5XS4BO2!t+%Q4=!sa1pO2S4C!s:1^O2Q!se%Q!s`$!yu&!s7$!yyj42!yk$!#G;&Q!#G3_aQ3]Q42!z_+D!sua!#A911!#kk$4EO2S4F!#9j%s!u;'!sJ+AO1S4GO!#6m-!tS^!v>&\!sr4!#ID<!uJ@\!#A',_O!vI'!#Iv$!#Iz>!}|8f1Q1CO2Q3f!}u&2Q4EO2Q3jf3Q!uz$2Q10f!#7~%!#J6&4O2S4H!s?$!tR%!#J62!#JB1!~\+1?!}f%p,2ppO2f3f4p,4Hpp2!s,%1O6!#9[0!}+1`!}+1gQ2yQ2}Q!#JE&dQ1fO!#9Y$hQ3i!uH$lQ1fO2S4I!#3K=!#Ig%d!#Ig44J!uC4;!#I]$Q!#IX&!#_D&cQ1fg016DS4K!vz$I!w$%!#G^%0Q1cO2S4LO!wO%>!#G#ms!s2'!y'%!t6$MO3S4N!#G5H3j!t|$!s^$OO2!#G=1!#6_%!vL$1IO2O2S4Pg016bS4Q!se$!u?Ic!#<x[@!u=+!sSCA!#Dq,!ul=!{-&I!uE$!#Ye&}O2S4R!ut3O2S4SO6!vG-!#9e,!#dP'2S4TO2S4U!vc&V!#LOv!{,$W!x@I!sS%X!x824XeQ!z[/2~Q4L!#G]%!zQk4N!wL0!tv<2~Q4O!tJ$!ts3PQ!w8$2~Q4V!#KR%!|`23jQ4L!uZ$!u3r!#8Z%NQ4W!#KW1!w6?3jQ4O!t],!uF:!sO&V!sO,!#KD/4I!u\1!#4[:4Lf4O2O2f3!#4R%!ut%g018O!$,\%!sW2Of3O2S4YO2S4Zf2!t5&4Y!vk&1cf0!vb,!#Gy\!#GL,!y7AM!#<d,NQ3\O3S4[O!#O^L47!u,%!uS&!}4$\!#RD2f5f3!#Kw2!}p$4ZO2S4]Q4QQ4Yg01:?f2O1!~>'kf2O1O2Q3HQ3IQ3|O2Q!#eY+|O2Q4R!#8_-!#d^%!#e-%|!#e-+!t|$5!#d}0!#QT05Q3LQ3PQ3SQ3TQ3UQ3VQ!#='%E!#Cf3!#C['@!#CS8!#CQ+0!sM$!#Q\$!{`%f2!#Qf%3O2O4!#Qh-!#M;f[!yC$4O2S4!#D/h!#Kv'^!}8%!#5H,!s}A!z>/!sH:D!#BZC!uhE!zi+!{LB[!#:'1!#B|Ni2B4__x!~9%B!y,-0Q1If2O2S4_Q!#N+&3O2!#3Y$4_Q4H!#:z+!|+%!w`$`!#;+$4`!zC$!#C3H!s+$B!#No$9O1Q1?f:f6f7f8!#`t&7!|l-!#C<$!s8%8i2C!#l1$!s<%Ci2D!s6%!sF%Di2E4cstr!s4$EO2S4aO6!#4E23j!tJ%3!}F$2d!#4Q4!#S3t!#R}$!z06!#9&E[Q42!#9&%?!ti$dO2S4b!#5-I!#Hd1Q4:!xB%!#9'%\f2!u{+!#SZ84O1f5f2!#SZ0Q4]Q4aO6O6!#9|+!#SPIQ4;Q1d!#SK$Q4<!s2&!#SF34Je!u1$@!s+$!#S:Ag!#I40lQ2xQ2}!#@@&iO2S4c!z~'k!#Bo%d!w%$!s:%if0!{/$f0Q1k!#K`$Dg01:dS4eg01;FS4fQ19Q1;O1O1S4gO!#;Q,f1O2O1Q3`Q4gO1O3S4h!vj%i2F1i!vi$FS4iO2!#C>si!#Nb'!#?';4c!#>s12}Q4dQ4i!t[h!tU%kO2S4j!#@cH4d!t^1g01;iS4kQ1iQ1kg01=fS4l!#G`$p,3ti!{S$mQ2~!s4%Q3OO2S4ng01>CS4o!wo%>]!{G%O2S4pg01?=S4q!{Z'iQ1kO4S4rQ4rO3S4sQ!s]$Q4pQ!sK,{Q1~O4S4t!sK$!sH621Q22O4S4u!sH<5Q28O4S4v!sH<;Q2?O4S4w!sH<EQ2GO4S4x!sH<IQ2LO4S4y!sH<NQ2PO4S4z!sH<RQ2TO4S4{!sH<VQ1xO4S4|!sH<]Q2^O4S4}!sH<cQ2dO4S4~!sH$g01?]S50O2!s$7S51O2Q4mQ!xI$@:S52Q4sQ51Q3!s|%rO2O3i2G2H!#:[$G!s+$?p,4HtidO5g01@TS53!sS%g01@kS54O3eO3O4!#384l!#380zQ2wQ2}g01BWS55Q1rQ1rO2S56Q3e!#U\'nQ3kQ1rO1S57O3S58!ui$eQ36!~Y$S59O1S5:g01C1S5;!#xX'1DPS5<!sj&O2S5=Q1rO4g01F6S5>Q59g01FXS5?Q1r!#Oh'y!v8'@O3S5A!#3F&g01G`S5BQ56Q10Q4EQ4EO2S5Cg01HKS5DQ3hQ1EQ55!t|$0g01I0S5EQ1rQ4EQ3DQ1!sY'F!s:&5FO<!#NZaFQ3]Q4F!~]C5C!~]'O!$&t$4S5GQ2}Q58Q5A!#XH3kQ57Q!#XC:kO2S5H!#XC}4jO3S5IO!#X8N!tc$J!#Ni>!#Aw%U!sR&K!#U#o!wHE!tP%4E!#Z'4!s?$57O2eS5L!#T|25H!#Roq5I!#T|K5J!#T|A5K!#T|;5H!uI$!#T|w5IQ!#fi'!#T|I5J!#d3%!#T|B5K!u-,eO8Q4KQ4fQ1>O1S5!#B:&!yW%NQ5MQ1DQ5:Q!#3y'f0Q1rO4S5OQ5@O3i2H1b!ut$Hp,4Mgot!sW3Q5N!sX$!sU$eQ5=g01IRS5P!}F%kO2O6!#6E6z!#6E/20Q2v!#BW,{O2S5Q!#BC&~!#BW$5RQ!#BW+{!#BW,~!#D@$h!#E_,FS5S!#Anu{!#AnD5Q!#An45RQ5S!#Anm~O2!yRI5R!yB3k!#@@$Q4l!#;z$!#<m,rQ4tO3S5T!s:-t!s:&U!s:-u!s:$!s7-v!s73w!s73x!s73y!s73z!s73{!s73|!s73}!s73~!s7%!#>h8S5VO2S5W!#>k,K:S5XQ5TQ5WQ52Q5UQ5V!#>t&tO2O3O!#>p8Q!#>k%tQ!#>f<20!{G13Q2u!{G,21O2S5Y!{3&2!}d%S5Z!{G,21!{G,22!{G8[!{Gu21!{GFY!{G6ZQ5[!{Gm22!{GLZ!{G521Q22!{G:uO3S5\!{G1!s:$]!{G1!s:$^!{J1u!{J3u!{J3u!{J3u!{J3u!{J3u!{J3u!{J3u!{J3u!{J:S5_O2S5`O2S5a!{M'Q5XQ5\Q5a!s/$]Q5`!{Q$^Q5_!{Q'u!{Q%!{SBu!{S?3!{S19Q2t!{S-5O2S5b!{?'8!{S&c!{S-5!{S-8!{S8d!{Sv5!{SFb!{S6cQ5d!{Sn8!{SLc!{S65Q28!{S:vO3S5e!{S1!s:$f!{S1!s:$g!{S1!s:$h!{V1v!{V3v!{V3v!{V3v!{V3v!{V3v!{V3v!{V3v!{V8S5iO2S5jO2S5kO2S5l!{Y0eQ5l!s/$fQ5k!s/$gQ5j!{b$hQ5i!{b'v!{b'!{dBv!{d?9!{d1@Q2s!{d-;O2S5m!{P'?!{d&n!{d-;!{d-?!{d8o!{dv;!{dFm!{d6nQ5o!{dn?!{dLn!{d6;Q2?!{d:wO3S5p!{d1!s:$q!{d1!s:$r!{d1!s:$s!{d1!s:$t!{g1w!{g3w!{g3w!{g3w!{g3w!{g3w!{g3w!{g6S5uO2S5vO2S5wO2S5xO2S5y!{j0pQ5y!s/$qQ5x!s/$rQ5w!s/$sQ5v!{s$tQ5u!{s'w!{s,!{uBw!{u?@!{u1DQ2r!yO$5Q1p!#Xk%z!#Xk,2BQ3k!$gr$5{O3S5|Q!#K&3!#XQ$2BO2S5}Q1pO4Q5>Q59Q5?Q1p!#XG&2C!v:'~O3S60!|C+5BQ5z!}F$1Q1:O1S61!#Wo$62Q!#XE3Q5EQ1pQ61!#X@%61O2!#X=k!{[%61O2S63!#S~H62!#XH2!vl$|Q60!#XE22AQ5{!#XE:2AO2S64!$1b~!~0%AO2O3S65!#XMN!tk%6!#XMG!sR%7!#XMo63!t|I61!#XM:{!#VE22~Q64!#V=q65!#XJK66!#XJA67!#XJ;64!uF$!#XJw65Q63!#XJP66!};%!#XJC67!u-,!#XJ%!#XB'!yL%8!#XB9pO4Q5~!#5L%Hp,4Mtid!#46368!sP,eQ5}Q!#X5%!{Y$!#X562D!#5b0HQ2q!#>Y,EO2S69!#>E&G!#>Y$6:Q!#>Y+E!#>Y,G!#>Y66;!#>YuE!#>YD69!#>Y46:Q6;!#>YmG!#>YJ6:!#>Y5EQ2G!#>Y9xO3S6<!#>Y0!s:$=!#>Y0!s:$>!#>Y0!s:$?!#>Y0!s:$@!#>Y0!s:$A!#>\0x!#>\2x!#>\2x!#>\2x!#>\2x!#>\2x!#>\3S6BO2S6CO2S6DO2S6!y~$FO2S6G!#>_-6<Q6G!s/$=Q6F!s/$>Q6E!s/$?Q6D!s/$@Q6CQ52Q6AQ6B!#>h&x!#>h-!#>jAx!#>j>H!|-1MQ2p!|--IO2S6!$+n&2!$=m$S6I!|--I!|--L!|-8J!|-vI!|-FH!|-6IQ6J!|-nL!|-LI!|-6IQ2L!|-:yO3S6K!|-1!s:$L!|-1!s:$M!|-1!s:$N!|-1!s:$O!|-1!s:$P!|-1!s:$Q!|11y!|13y!|13y!|13y!|13y!|12S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6X!|40KQ6X!s/$LQ6W!s/$MQ6V!s/$NQ6U!s/$OQ6T!s/$PQ6S!|=$QQ6R!|='y!|=1!|?By!|??M!|?1QQ2o!|?-NO2S6!#b5'P!|?&!#b5-N!|?-P!|?8!#b5vN!|?F!#b556ZQ6!#b5nP!|?L!#b56NQ2P!|?:zO3S6!#b51!s:$!#b51!s:$!#b51!s:$_!|?1!s:$`!|?1!s:$a!|?1!s:$b!|?1!s:$c!|B1z!|B3z!|B3z!|B3z!|B0S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6k!|E0\Q6k!s/$]Q6j!s/$^Q6i!s/$_Q6h!s/$`Q6g!s/$aQ6f!s/$bQ6e!|N$cQ6d!|N'z!|N3!|PBz!|P?!%-M02UQ2n!|P-!~w$l!|<'T!|P&m!|P-R!|P-T!|P8n!|PvR!|PFl!|P6mQ6n!|PnT!|PLm!|P6RQ2T!|P:{O3S6o!|P1!s:$p!|P1!s:$q!|P1!s:$r!|P1!s:$s!|P1!s:$t!|P1!s:$u!|P1!s:$v!|P1!s:$w!|S1{!|S3{!|S3{!|S-S6xO2S6yO2S6zO2S6{O2S6|O2S6!yz$~O2S70O2S71!|V0oQ71!s/$pQ70!s/$qQ6~!s/$rQ6}!s/$sQ6|!s/$tQ6{!s/$uQ6z!s/$vQ6y!|_$wQ6x!|_'{!|_5!|aB{!|a?U!|a1WQ2m!|a-VO2S7!$]8'x!|a%73!|a-V!#}c,x!|a774!|avV!|aE72!|a573Q74!|am1xO2S75!|dI73!|d6VQ1x!|d:|O3S76!|d1!s:$7!|d1!s:$8!|d1!s:$9!|d1!s:$:!|d1!s:$;!|d1!s:$<!|d1!s:$=!|d1!s:$>!|d1!s:$?!|g1|!|g3|!|g+S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7I!|j/76Q7I!s/$7Q7H!s/$8Q7G!s/$9Q7F!s/$:Q7E!s/$;Q7D!s/$<Q7C!s/$=Q7B!s/$>Q7AQ52Q7?Q7@!|s'|!|s7!|uB|!|u?W!|u1ZQ2lQ2}Q!$>i/2XQ57O3S7JQ!#dt:XO2S7K!$1+%!#dt'!$>='2Y!#4^%7LO3S7MO2Q!$;p$7JQ7M!$;p3x!$;p>!{B$N!#bQ}75O3S7O!#bIN!tc%P!$;pH!sR$QO2eQ!$:847N!#^_q7O!#`lK7P!#`lA7Q!#`l;7N!$:8|7O!$:8S7P!$:8I7Q!$:83!$:0+!wo$R!#`l,OQ7L!#`^+7Mcanary!{{47R!{o%7LO3eQ7K!#`a&1x!#`a:Z!}<1_Q2k!#;3,]O2S7S!#:w&^!#;3%T!#;3,]!#Dn,^!#;37U!#;3u]!#;3ES!#;35TQ7U!#Dnm^!#DnJ7T!#;05]Q2^!#;09}O3S7V!#;00!s:$W!#;00!s:$X!#;00!s:$Y!#;00!s:$Z!#;00!s:$[!#;00!s:$\!#;00!s:$]!#;00!s:$^!#;00!s:$_!#;00!s:$`!#;30}!#;3%S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7jO2S7!#NR/7VQ7k!s/$WQ7j!s/$XQ7i!s/$YQ7h!s/$ZQ7g!s/$[Q7f!s/$\Q7e!s/$]Q7d!s/$^Q7c!s/$_Q7bQ52Q7`Q7a!#;?&}!#;?8!#;AA}!#;A>_!}'1bQ2j!#yJ&!%`$&rO2S7l!#;Q-aQ3k!%v\,7mO3S7n!#;^;!v{$o!sW+!#;c-!t2&4T!#;_$pO3S7qO!#yU,7lQ!#yU%4O!#yR%7r!#yR9!u#'!sS&!#y\$!s4&!#yas!s~+S7sQ!#yfG7r!}0'!#yf-7nQ7q!#yf3`Q7m!#yf;`O2S7t!#yf~!#yf$`O2O3S7u!#>CN!tk%v!#yfH!sR$w!#yfo7s!t|I!x,+!tv2!sD%7m!#yk57t!#?}ru!#?}Lv!#?}Bw!#?}<t!uF$!#?}xuQ7s!#?}Qv!}J-!#@&Dw!u3,!#yp3!yV$x!#yp9!#3t'7p!#@=+3Mnl!#@94x!sT2eQ7o!#yy'`!#@>:b!#690eQ2i!#@>,cO2S7y!#@&&d!#@>%zQ!#@>+c!#@>,d!#@>7{!#@>uc!#@>Ey!#@>5zQ7{!t[g4b!#@6Iz!#@65cQ2d!#@69~O3S7|!#@60!s:$}!#@60!s:$~!#@60~O3S80!#@60!s:$1!#@60!s:$2!#@60!s:$!#yt1!s:$4!#@60!s:$5!#@60!s:$6!#@60!s:$7!#@60!s:$8!#@9$89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8C!#@9/|Q8!#Sk$}Q8!#Sk$~Q8AQ5XQ80Q8@!s/$1Q8?!s/$2Q8>!s/$3Q8=!s/$4Q8<!s/$5Q8;!s/$6Q8:!s/$7Q89Q52Q!ty$!#@B&~!#@B:!#@DA~!#@D>e!}11gQ!%vH%!#5T$!$s^%!|x+!#3u%!%b:%f0Q2fO2!$~b4!{=4!%U0D!%+HYA!%Hp-!sS@\!sS$!%`H$zQ19Q3JO1!%JI'O7S8!%,~`!#@J$!t\N!#3N'f!%J+/!}};!w&$!%_$$e!$xQ$!#5K+3OO2O2S8!wm31!wm%1!wm+!%$T+f0!xJ%!yD'2S8F!#3',:!%Dn-!$yb&O2Q4Q!$ya&!xZ]!w/E46!x;H{!vUP!v<%3iQ2~f1Q3}!v03Q!uw1O2O6!|;3gO4eg01KT!|=%O2O6!s$Mg01L5!su-g01MbO4ei2I2H!t|%Ii2J2H!u6%Ji2K1H!s1$Ko").
Qed.
End LfEntry.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
