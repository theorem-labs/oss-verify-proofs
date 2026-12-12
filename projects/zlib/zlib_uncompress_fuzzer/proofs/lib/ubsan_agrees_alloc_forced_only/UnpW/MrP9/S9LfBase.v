(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import ModelAmb.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec StoreOk SymExec SymExec2 SymExec2Sound SymRun SymDrive SymDriveX SymDriveH4 RefMemcpyLib LibKnowFrame. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9MainEntry S9LibStdioCall S9ExitBase S9ReadBase S9World.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9LfBase () := KReplay.lz_vm "##lQC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C45stdpp9bitvector;definitions;bv_unsigned!u,>N02I!sD+4Init5Logic2eq00I!ue?0!vG<6modulo!vK@!uY-5Lists7ListDef6Forall02I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only8SymExec23SX26kentry00C!t6t=!t6'Sound4SX2S9!t<%_okC4ELinuxProcessSemantics?!s<23Run<run_segmentsC:!tvs5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,8!t_s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mbK!z}~!z}-5!t6~3SX24expr!#4d-4Init9Datatypes3nat!~'/!sE24list02!v'~!v'/6!t6~!t6/7!t6~3SX25saddr!#8U>1Z03!wZA2!y/~!y/,1!w8~!w8/4!t6~!t6/!{0C!sF3!#;s$3and01!#>w=tC!u5~SX26edenot!tk84True01I!sB=0I4!u0&9micromega:ZM!s1';!uE%!u+$!#>R-!v?80K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!|W%!stC3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#DO:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!}4<>pow_pos_nonneg!sN<3pow!sC<:pow!sg'!tV59SatDivModCZ_mod!sP&!s,&!{x@2!{ZF8!yUE2!yUI!#9&<6option!t^H5I!#5[;!#Gt~!#Gt+4flatI!#;E?!#Kd<3ad!yC=6of_nat!#HsJ>Riscv!sE+8store_ok!#NY@7Z_to_bv!vJ~!vJ,6estart!#Flt9SymDriveX:flat_intro!zhE3!sIE7!|@@!sgF4!{tI!#=H<3subC!{K76eq_ind!#=e~SX26a_base!t4~3SX25a_offK!#7%?!#>:/!#3kD5Psatz06!sOK2!tLN1!wW88!wW%_r!|[~!|[,7u_small!t;u4UnpW:S9ExitBase=!#3Q&_data!zg34Znat5Nat2Z9i!#:x&I!#8&B0I!#4E?2bv00C;!uPx4MrP98S9LfBase7LfEntry?lf_img_clear_of!xP87and_!#C54!#?l%or!#Ei>prod!#?l>!sF$!#GA85False!sc4!tE,!#@K+!#]W$4List2In!#ZFt!v`66lf_ivs!u03Peano2le00!#8>t8PropExec3rdn!#5W~SX26a!#L>6!{851!#=?Y@word_to_le_bytes!#C[5;ZifyClasses;rew_iff_rev!sQB5mkrel!}g>6inj_le!#=#~;!v]%_lit!z~=2!#eXB1!#6Q~!#6Q+know_ok!|E~!|E,5knLF0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Import SX2. Import SX2S.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition lf_ivs : list (Z * Z) :=
  [(0x10000, 0x21c30); (0x21c38, 0x22e60); (0x22e61, 0x22ea9); (0x32ea9, 0x72ee0); (0x72f14, 0x72f60); (0x72f68, 0x72f80);
   (0x72f88, 0x72fa0); (0x72fb0, 0x72fc0); (0x72fc8, 0x92fd8); (0x92ff0, 0x93218); (0x93220, 0x93228); (0x93658, 0x94000)]%Z.

(* [comment removed for export] *)
Definition knLF0 : list kentry :=
  [
     KAlign (EVar 0) 16;
     KRange (EVar 0) 0x7fff80000000 0x800000000000;
     KWr (SA (EVar 0) (-6144513)) 6144513;
     KRange (EVar 2) 0x7fff80000000 0x800000400000;
     KWr (SA (ELit 0) 0x22000) 0x72000;
     KImg 0x10000 0x21c30;
     KWord (SA (ELit 0) 0x21c30) 8 (ELit 0x93218);
     KImg 0x21c38 0x22e60;
     KImg 0x22e61 0x22ea9;
     KImg 0x32ea9 0x72ee0;
     KImg 0x72f14 0x72f60;
     KWord (SA (ELit 0) 0x72f08) 4 (EVar 5);
     KImg 0x72f68 0x72f80;
     KImg 0x72f88 0x72fa0;
     KImg 0x72fb0 0x72fc0;
     KImg 0x72fc8 0x92fd8;
     KImg 0x92ff0 0x93218;
     KWord (SA (ELit 0) 0x93218) 8 (EVar 4);
     KImg 0x93220 0x93228;
     KWord (SA (ELit 0) 0x9323b) 1 (ELit 0);
     KImg 0x93658 0x94000;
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
  Hypothesis Mtid : cell M 0x72f08 4 tid.
  Hypothesis Htid : (0 < tid < 2 ^ 22)%Z.
  Hypothesis Mgot : cell M 0x21c30 8 0x93218.
  Hypothesis Mcanary : cell M 0x93218 8 cw.
  Hypothesis Mnl : cell M 0x9323b 1 0.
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
    ltac2:(KReplay.run1z (kr_t_S9LfBase ()) [] "#&Mkp%1p%2p%3p%4p%5p%6p%7p%8p'2p,4SPlog0000S10g000LS11g000jS12Q!s%|g001OS13Q!s%Lg0024S14O1O1S15O1!s$;S16!sC=!s$IS17g002YS18g003CS19!u<7!tZ&:O1S1;O1S1<!s7%=O1S1>p,3sp0O2S1?O!w/%hiQ10Q1?Q11!v?D!s%~1=!uj9@!s51A!s,%B!sS7!s$?S1C!uf&alg003aS1Dg004;S1Eg004YS1F!u{'<O1S1GO2S1Hg0059S1IO3g005WS1Jg0068S1Kg007`S1Lg009Og00:Hg00<Yp,4RCa1O1g00>9!s4/?X!s4+O4S1Mp,1Ep,1MO3S1Ng00A7g00B_S1Og00DES1PO1Q!tU%Qg00DdS1RQ!tF$EDS1SQ1OQ!sI%7Q1CO3S1TQ!sG'FlS1Ug00HTS1V!sO'g00J;!zt$!wH;3!s543!s;'!s2/4!vp'W!w9A!s$'S1XO1S1YO2S1Z!w#$!s6$[O2S1\!u&%Q!uF$g00JYS1]Q1]!u$$O1S1^!uX&!zZh3Q!yOW_O3S1`!tw'UQ1Vg00K8S1aQ1IO1!tjO3Q1;!s{%b!t@?cO2S1d!t#R!s/%!#41'S1e!t1?fO2S1g!yH+L^S1h!t?$@O1S1i!tJ43!y5=<!t-7j!s3/kO2S1l!t;+NFS1mQ1VQ!v`+!sG$nQ!xi&!s%/^O1S1oO1S1pO1S1q!sy'r!sc$1!tpC!sA53Q1:!si%s!s,%t!s,%u!u#/vO!uE2wO1S1xO3S1y!xw'h!tM4!uj0z!x,73!tc43Q!xy,S1{!tF3|!s,%}O2S1~!tH13Q!sD&20!s6'!um/!s++!sz2!sY%1O2S22!sw4!sg8!tz/!vt2!#9b$23!t15!t?34!v,=!t12!zu&S2!#<<7S26O2S27!wL7!tn2!s2$25O1S28O1S29!sf%:!su1;!tg<!sW%O1S2!{H-S2=O2S2>!tN'!{-1!y#22Q!t<3?O2S2@Q1pQ1OQ1qO1S2AO3S2B!yl<!tK1C!~s=3Q!u]%DO1S2E!sU%F!sb/GO2S2H!t7=!sS0I!v592EO1S2JO!uK0KO2S2L!t#:!s]%!sX2M!u=:3Q2D!sJ'N!sW/OO2S2P!u2=!sS0Q!wO4!yy2!z6/t!th/O1S2R!s73SO2S2T!uU?13Q!s]5UQ1wO2S2V!yA9!sB$WQ1r!xx$pO1S2XO3S2Y!t7=!t:%vO1S2ZO1S2[!t=/\!v24!sE0]O2S2^!zt<!vB12Z!uA1_O2S2`!#=,&!s_'O3S2a!#5d<!#3443Q!#6d-!s$1S2b!{A=!s%83Q!#7h$!s$?S2cO2S2d!tt'SQ2A!t5$4!un0!s%/!#Hu1S2eO3S2fg00OnS2gQ1K!up%hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3g00PNS2|g00PiS2}Q1I!#D>$2~Q1DQ1EQ1FQ18Q1>g00QES30p,1E!#Cu&O2O2S3!#Dp$Q!#F?%RkS32g00SGS33Q2gg00ScS34O1g00TOS35Q!s3'oS36Q1E!s3$UMS37!s3+kS38g00VOS39!s;'W:S3:g00WYS3;Q3;g00X9S3<g00XYS3=Q1Eg00YDS3>!u-$IO2S3?g00YgS3@Q!s<&GO2O4g00ZNS3AO7g00ZnQ!t3&Q3<O2S3Bg00[Pf0f2g00\BS3Cg00\\S3Dg00]<S3EO2Q1DQ!s6%\f0f2O2Q3EO3dg00^H!tL%f1O3O4S3Fi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q2~f0i237__arith!s<$3i247liafas!sM%4!#K,%O4Q1LQ!#I_+Q1QO4eQ1J!zI$NQ1TQ2{g00^gS3G!{c'!#<@$3H!s6'WO1S3IO1S3JO2S3KQ!xv%3HO2S3LQ10!s4$JO2!s?%g00_OS3MQ3H!s<$S3NO2pB1000!s+%S3O!s['!si$PQ33g00_lS3Q!s[%f1O3pB0000i252HapB0125S3RQ!sS$!sd'!s~/!sF$Sg00`PQ1?!zc%3T!sP&1?O2!s1'G!s1,H!tf3UQ32i266__sat3!vh$6i27!s6%4!s6$7i28!s6%5!s6$8S3V!ta$EQ2g!zy$Q!{%,aAS3WQ1Ef1O2S3XQ!{%,a_S3Y!yo,:Q!zr$Q3<Q38!s=9!{#&bCS3Z!yY$4O2S3[g00bfS3\!{#'CO2S3]O4Q3AO7S3^g00cMS3_Q3;O1Q!tBV!t#'7O2S3`Q3\Q3[!t,+aQ!t$&g00coS3b!sn9aQ3^O7O8O8Q3BQ3F!{R%!{F%!{=%i294__x1!xX$9!t?$0f0!uE&c!ww$7f1O2g00dSS3d!s8&2O2S3eQ10f2!sR$!x?1!y,$9f0Q1?!#Ve%!#Zu%O3!|E':;!|E&_de!}#%:!|@3T!|@1\Q2zQ2|g00dnS3f!#5F$ZQ1[O3!wh%fXS3g!yy%!xf%hQ10g00g7S3if2g00gTS3jf1O!sD$kQ1[O2S3l!#3:'h4S3m!tQ%Mg00i4S3nQ1>Q3ig00iZS3o!tC&O2f3O2O2f2O4Q3EO3S3p!uv/i2;1m!u{$;i2<1d!s1$<g00kFS3q!#7P-Q1YQ1[Q!{1;Q!zz,!yY<!xy+!ydB?Q3\g00lmS3r!s7$[!yx'YO2O3S3s!yt&!yC=!y;/Q17f0!~1+3if1!so$S3t!~{0!xt-loO2!xm%!x^'!sa&Q3!sb'uO2eQ32Q33!v$5!#:1$!v,,!ucD!uU'!xT$v!uS&!uQ;!#4I&!sS$wf0!tw-4Q3we!wi`^!wiJsQ3@g00mPS3x!~`,!#7S$yQ1>O3S3z!wlN3cQ2}Q3tQ!#8c$11Q1=O1S3{O2S3|!wn;hiO2S3}!wq02}Q3uQ3|!wf$!v$~!v$'r!v-'vO3!x9$!umR10!yn$t!x?$Q!ub3Q!uT2!sT&u!sT,eO8!sp$gQ3hQ3l!uj,!#9e7n3S3~!sV$WQ1Ef2O2f!zo+O4S40!ztJr!#4w$nQQ!}V&!ut$!#9l$!#>^%2S41O3g00o4!vD,41O3!{FB!v<%i2=4__x!s4%=!uF&!#D~$3ig00o[S42f0!u~$f1O2!v5$if0!}U$f1O2O3!v`%!s+$=f0f5Q1?!~53!sv&Q42Q1?!|a%43f3!su'!s;$YO2S44f3O2O3g0108!sZ'3f4O2!te&3DQ!#77'Q3nQ1>f0O2f4!#6t%i2>1z!uA$>p,6Mstackf4f3!z``!#3]E!#<u'45!{5+45!#65JIf0O2S46Q3h!}61f6f4!vi2!z5>Q!yl/!uBW!#8S&41O3S47!uP$!#5|&S48!uP,8!uPC!yd10!yH$f!zi$9!|`%!s:%1f2O2!s7$!un/!y`'Q3jf5O1f6f3!#>d&!u{%O4!y-$4f4O2f0O6i2?2H!vE%?!y;9!y}'8!s2$0p,1Eg010TS4:Q1Z!#M5$g012:S4;!s7&!#=f1eQ3pei2@2Hm!uS$@i2A2Hd!s2$A!s+$;!s+$<!#I^4\!#@D0`Q2y!x501RQ34g013_S4<g014KS4!#E9$154S4!#:Q$oO2S4?Q!s?$Q!s:&!#j6%2!s6'PO2S4@O3!|N$5]S4AO2!t+%Q4<!sa1pO2S4B!s:1^O2Q!se%Q!s`$!yu&!s7$!yyj41!yk$!#G;&Q!#G3_`Q3\Q41!z_+C!sua!#A911Q1;O1S4DO2S4E!#9j%r!u;'!sJ+AO1S4FO2!#6m,!tS^!v>&[!sr4!#ID<!uJ@[!#A',_O2!#;x&7O8!s$%!}|Pf1Q1CO2Q3e!}u&2Q4DO2Q3if3Q!uz$2Q10f4!#7~$!#J6&4O2S4G!s?$!tR%!#J62!#JB1!~\+1?!}f%p,2ppO2f3f4p,4Hpp2!s,%1O6!#9[0!}+1`!}+1gQ2xQ2|Q!#JE&dQ1fO!}8$!#=h$10Q3kQ1fO2S4H!#3K=!#Ig%d!#Ig44I!uC4;!#I]$Q!#IX&!#_I&cQ1fg016IS4J!vz$I!w$%!#G^%0Q1cO2S4KO!wO%>!#G#mr!s2'!y'%!t6$LO3S4M!#G5H3i!t|$!s^$NO2!#G=1!#6_%!vL$1IO2O2S4Og016gS4P!se$!u?Ib!#<x[?!u=+!sSC@!#Dq,!ul=!{-&I!uE$!#Ye&|O2S4Q!ut3O2S4RO6!vG-!#9e,!#dU'2S4SO2S4T!vc&U!#LOv!{,$V!x@I!sS%W!x824WeQ!z[/2}Q4K!#G]%!zQk4M!wL0!tv<2}Q4N!tJ$!ts3OQ!w8$2}Q4U!#KR%!|`23iQ4K!uZ$!u3r!#8Z%MQ4V!#KW1!w6?3iQ4N!t],!uF:!sO&U!sO,!#KD/4H!u\1!#4[:4Kf4O2O2f3!#4R%!ut%g018T!$,T%!sW2Nf3O2S4XO2S4Yf2!t5&4X!vk&1cf0!vb,!#Gy\!#GL,!y7AL!#<d,MQ3[O3S4ZO!#O^L4!}D%c!uS&!}4$!#ED1f0f5f3!#Kw2!}p$4YO2S4\Q4PQ4Xg01:Df2O1!~>'jf2O1O2Q3GQ3HQ3{O2Q!#eY+{O2Q4Q!#8_-!#d^%!#e-%{!#e-+!t|$5!#d}0!#QT05Q3KQ3OQ3RQ3SQ3TQ3UQ!#='%E!#Cf3!#C['?!#CS8!wm,!#QV$!s+%!{`%f2!#Qf%3O2O4!#Qh-!#M;fZ!yC$!yw$!#D/h!#Kv']!}8%!#5H,!s}A!z>/!sH:C!#BZC!uhE!zi+!{LBZ!#:'1!#B|Ni2B4__x!~9%B!y,-0Q1If2O2S4^Q!#N+&3O2!#3Y$4^Q4G!#:z+!|+%4O2S4_!#;+$4_!zC$!#C3H!s+$B!#No$9O1Q1?f:f6f7f8!#`t&7!|l-!#C<$!s8%8i2C!#l1$!s<%Ci2D!s6%!sF%Di2E4cstr!s4$EO2S4`O6!#4E23i!tJ%3!}F$2c!#4Q4!#S3t!#R}$!z06!#9&EZQ41!#9&%>!ti$cO2S4a!#5-I!#Hd1Q49!xB%!#9'%[f2!u{+!#SZ84O1f5f2!#SZ0Q4\Q4`O6O6!#9|+!#SPIQ4:Q1d!#SK$Q4;!s2&!#SF34Ie!u1$@!s+$!#S:Ag!#I40lQ2wQ2|!#@@&iO2S4b!z~'k!#Bo%c!w%$!s:%if0!{/$f0Q1k!#K`$Dg01:iS4dg01;KS4eQ19!$</&4fO!#;Q,f1O2O1Q3_Q4fO1O3S4g!vj%i2F1i!vi$FS4hO2!#C>si!#Nb'!#?';4b!#>s12|Q4cQ4h!t[h!tU%kO2S4i!#@cH4c!t^1g01;nS4jQ1iQ1kg01=kS4k!#G`$p,3tidO2S4lQ2}!s4%Q3NO2S4mg01>HS4n!wo%>b!{G%O2S4og01?BS4p!{Z'iQ1kO4S4qQ4qO3S4rQ!s]$Q4oQ!sK,zQ1}O4S4s!sK$!sH620Q21O4S4t!sH<4Q26O4S4u!sH<;Q2=O4S4v!sH<CQ2GO4S4w!sH<IQ2KO4S4x!sH<MQ2OO4S4y!sH<QQ2SO4S4z!sH<UQ1wO4S4{!sH<\Q2]O4S4|!sH<bQ2cO4S4}!sH$g01?bS4~O2!s$7S50O2Q4lQ!xI$@?S51Q4rQ50Q3C!s|$qO2O3i2G2H!#:[$G!s+$?p,4HtidO5g01@YS52!sS%g01A0S53O3eO3O4!#384l!#380yQ2vQ2|g01B\S54Q1rQ1rO2S55Q3d!#U\'nQ3jQ1rO1S56O3S57!ui$dQ35!~Y$S58O1S59g01C6S5:!#xX'1DUS5;!sj&O2S5<Q1rO4g01F;S5=Q58g01F]S5>Q1r!#Oh'x!v8'?O3S5@!#3F&g01GeS5AQ55Q10Q4DQ4DO2S5Bg01HPS5CQ3gQ1EQ54!t|$0g01I5S5DQ1rQ4DQ3CQ1E!sY&E!s:&5EO<!#NZaEQ3\Q4E!~]C5B!~]'O!$&t$4S5FQ2|Q57Q5@!#XH3kQ56Q!#XC:kO2S5G!#XC}4iO3S5HO!#X8N!tc$I!#Ni>!#Aw%T!sR&J!#U#o!wHE!tP%4D!#Z'4!s?$56O2eS5K!#T|25G!#Roq5H!#T|K5I!#T|A5J!#T|;5G!uI$!#T|w5HQ!#fi'!#T|I5!wA%!#T|D5J!u-,eO8Q4JQ4eQ1>O1S5L!#^q&!yW$MQ5LQ1DQ59Q!#3y'f0Q1rO4S5NQ5?O3i2H1b!ut$Hp,4Mgot!sW3Q5M!sX$!sU$eQ5<g01IWS5O!}F%kO2O6!#6E6y!#6E0~Q2u!#BW,zO2S5P!#BC&}!#BW$5!#z;$!s:%z!#BW,}!#D@$g!#E_,FS5R!#Anuz!#AnD5P!#An45QQ5R!#Anm}O2!yRI5Q!yB3j!#@@$Q4k!#;z$!#<m,qQ4sO3S5S!s:-s!s:&T!s:-t!s:$!s7-u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s73}!s7&!#>h7S5UO2S5V!#>k,K?S5WQ5SQ5VQ51Q5TQ5U!#>t&sO2O3O!#>p8Q!#>k%sQ!#>f=~!{G022Q2t!{G,20O2S5X!{3&21!{G&Y!{G,20!{G,21!{G8Z!{Gu20!{GFX!{G6YQ5Z!{Gm21!{GLY!{G52!vp$!{G9tO3S5[!{G1!s:$\!{G1!s:$]!{J1t!{J3t!{J3t!{J3t!{J3t!{J3t!{J3t!{J3t!{J3t!{J:S5^O2S5_O2S5`!{M'Q5WQ5[Q5`!s/$\Q5_!{Q$]Q5^!{Q't!{Q%!{SBt!{S>22!{S17Q2s!{S-4O2S5a!{?'6!{S&b!{S-4!{S-6!{S8c!{Sv4!{SFa!{S6bQ5c!{Sn6!{SLb!{S64Q26!{S:uO3S5d!{S1!s:$e!{S1!s:$f!{S1!s:$g!{V1u!{V3u!{V3u!{V3u!{V3u!{V3u!{V3u!{V3u!{V8S5hO2S5iO2S5jO2S5k!{Y0dQ5k!s/$eQ5j!s/$fQ5i!{b$gQ5h!{b'u!{b'!{dBu!{d?7!{d1>Q2r!{d-;O2S5l!{P'=!{d&m!{d-;!{d-=!{d8n!{dv;!{dFl!{d6mQ5n!{dn=!{dLm!{d6;Q2=!{d:vO3S5o!{d1!s:$p!{d1!s:$q!{d1!s:$r!{d1!s:$s!{g1v!{g3v!{g3v!{g3v!{g3v!{g3v!{g3v!{g6S5tO2S5uO2S5vO2S5wO2S5x!{j0oQ5x!s/$pQ5w!s/$qQ5v!s/$rQ5u!{s$sQ5t!{s'v!{s,!{uBv!{u?>!{u1BQ2q!yO$4Q1p!#Xk%y!#Xk,2@Q3j!$gr$5zO3S5{Q!#K&3!#XQ$2@O2S5|Q1pO4Q5=Q58Q5>Q1p!#XG&2A!v:'}O3S5~!|C+5AQ5y!}F$1Q1:O1S60!#Wo$61Q!#XE3Q5DQ1pQ60!#X@%60O2!#X=k!{[%60O2S62!#S~H61!#XH2!vl${Q5~!#XE22?Q5z!#XE:2?O2S63!$1b~!~0%?O2O3S64!#XMN!tk%5!#XMG!sR%6!#XMo62!t|I60!#XM:z!#VE22}Q63!#V=q64!#XJK65!#XJA66!#XJ;63!uF$!#XJw64Q62!#XJP65!};%!#XJC66!u-,!#XJ%!#XB'!yL%7!#XB9pO4Q5}!#5L%Hp,4Mtid!#46367!sP,eQ5|Q!#X5%!{Y$!#X562B!#5b0HQ2p!#>Y,CO2S68!#>E&!#^g$S69Q!#>Y+C!#>Y,G!#>Y66:!#>YuC!#>YD68!#>Y469Q6:!#>YmG!#>YJ69!#>Y5CQ2G!#>Y9wO3S6;!#>Y0!s:$<!#>Y0!s:$=!#>Y0!s:$>!#>Y0!s:$?!#>Y0!s:$@!#>\0w!#>\2w!#>\2w!#>\2w!#>\2w!#>\2w!#>\3S6AO2S6BO2S6!yy$DO2S6EO2S6F!#>_-6;Q6F!s/$<Q6E!s/$=Q6D!s/$>Q6C!s/$?Q6BQ51Q6@Q6A!#>h&w!#>h-!#>jAw!#>j>H!|-1LQ2o!|--IO2S6!$+n&2!$=m$S6H!|--I!|--K!|-8I!|-vI!|-FG!|-6HQ6I!|-nK!|-LH!|-6IQ2K!|-:xO3S6J!|-1!s:$K!|-1!s:$L!|-1!s:$M!|-1!s:$N!|-1!s:$O!|-1!s:$P!|11x!|13x!|13x!|13x!|13x!|12S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6W!|40JQ6W!s/$KQ6V!s/$LQ6U!s/$MQ6T!s/$NQ6S!s/$OQ6R!|=$PQ6Q!|='x!|=1!|?Bx!|??L!|?1PQ2n!|?-MO2S6!#b5'O!|?&!#b5-M!|?-O!|?8!#b5vM!|?F!#b556YQ6!#b5nO!|?L!#b56MQ2O!|?:yO3S6!#b51!s:$!#b51!s:$!#b51!s:$^!|?1!s:$_!|?1!s:$`!|?1!s:$a!|?1!s:$b!|B1y!|B3y!|B3y!|B3y!|B0S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6j!|E0[Q6j!s/$\Q6i!s/$]Q6h!s/$^Q6g!s/$_Q6f!s/$`Q6e!s/$aQ6d!|N$bQ6c!|N'y!|N3!|PBy!|P?P!|P1TQ2m!|P-!~w$k!|<'S!|P&l!|P-Q!|P-S!|P8m!|PvQ!|PFk!|P6lQ6m!|PnS!|PLl!|P6QQ2S!|P:zO3S6n!|P1!s:$o!|P1!s:$p!|P1!s:$q!|P1!s:$r!|P1!s:$s!|P1!s:$t!|P1!s:$u!|P1!s:$v!|S1z!|S3z!|S3z!|S-S6wO2S6xO2S6yO2S6zO2S6{O2S6!yz$}O2S6~O2S70!|V0nQ70!s/$oQ6~!s/$pQ6}!s/$qQ6|!s/$rQ6{!s/$sQ6z!s/$tQ6y!s/$uQ6x!|_$vQ6w!|_'z!|_5!|aBz!|a?!%-n02VQ2l!|a-UO2S71!#}O&w!|a%72!|a-U!#}c,w!|a773!|avU!|aE71!|a572Q73!|am1wO2S74!|dI72!|d6UQ1w!|d:{O3S75!|d1!s:$6!|d1!s:$7!|d1!s:$8!|d1!s:$9!|d1!s:$:!|d1!s:$;!|d1!s:$<!|d1!s:$=!|d1!s:$>!|g1{!|g3{!|g+S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7H!|j/75Q7H!s/$6Q7G!s/$7Q7F!s/$8Q7E!s/$9Q7D!s/$:Q7C!s/$;Q7B!s/$<Q7A!s/$=Q7@Q51Q7>Q7?!|s'{!|s7!|uB{!|u?V!|u1YQ2kQ2|Q!$>i/2WQ56O3S7IQ!#dt:WO2S7J!$1+%!#dt'!$>='2X!#4^%7KO3S7LO2Q!$;p$7IQ7L!$;p3w!$;p>!{B$M!#bQ}74O3S7N!#bIN!tc%O!$;pH!sR$PO2eQ!$:847M!#^_q7N!#`lK7O!#`lA7P!#`l;7M!$:8|7N!$:8S7O!$:8I7P!$:83!$:0+!wo$Q!#`l,NQ7K!#`^+7Mcanary!{{47Q!{o%7KO3eQ7J!#`a&1w!#`a:Y!}<1^Q2j!#;3,\O2S7R!#:w&]!#;3%S!#;3,\!#Dn,]!#;37T!#;3u\!#;3ER!#;35SQ7T!#Dnm]!#DnJ7S!#;05\Q2]!#;09|O3S7U!#;00!s:$V!#;00!s:$W!#;00!s:$X!#;00!s:$Y!#;00!s:$Z!#;00!s:$[!#;00!s:$\!#;00!s:$]!#;00!s:$^!#;00!s:$_!#;30|!#;3%S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7!#NR/7UQ7j!s/$VQ7i!s/$WQ7h!s/$XQ7g!s/$YQ7f!s/$ZQ7e!s/$[Q7d!s/$\Q7c!s/$]Q7b!s/$^Q7aQ51Q7_Q7`!#;?&|!#;?8!#;AA|!#;A>^!}'1aQ2i!#yJ&!%`,&rO2S7k!#;Q-`Q3j!%vT,7lO3S7m!#;^;!v{$n!sW+!#;c-!t2&4S!#;_$oO3S7pO!#yU,7kQ!#yU%4O1!#yR$7q!#yR9!u#'!sS&!#y\$!s4&!#yas!s~+S7rQ!#yfG7q!}0'!#yf-7mQ7p!#yf3_Q7l!#yf;_O2S7s!#yf~!#yf$_O2O3S7t!#>CN!tk%u!#yfH!sR$v!#yfo7r!t|I!x,+!tv2!sD%7l!#yk57s!#?}rt!#?}Lu!#?}Bv!#?}<s!uF$!#?}xtQ7r!#?}Qu!}J-!#@&Dv!u3,!#yp3!yV$w!#yp9!#3t'7o!#@=+3Mnl!#@94w!sT2eQ7n!#yy'_!#@>:a!#690dQ2h!#@>,bO2S7x!#@&&c!#@>%yQ!#@>+b!#@>,c!#@>7z!#@>ub!#@>Ex!#@>5yQ7z!t[g4a!#@6Iy!#@65bQ2c!#@69}O3S7{!#@60!s:$|!#@60!s:$}!#@60!s:$~!#@60}O3S80!#@60!s:$1!#@60!s:$2!#@60!s:$!#pl1!s:$4!#@60!s:$5!#@60!s:$6!#@60!s:$7!#@9$88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8B!#@9/{Q8!#Sk$|Q8!#Sk$}Q8@!s/$~Q8?Q5WQ80Q8>!s/$1Q8=!s/$2Q8<!s/$3Q8;!s/$4Q8:!s/$5Q89!s/$6Q88Q51Q!ty$!#@B&}!#@B:!#@DA}!#@D>d!}11fQ!%vH%!#5T$!$s^%!|x+!#3u%!%b:%f0Q2eO2!$~b4!{=4!%U0D!%+HY@!%Hp-!sS@[!sS$!%`H$yQ19Q3IO!%Z8+O7S8!%,~`!#@J$!t\N!#3N'e!%J+/!}};!w&$9!wQ&2}!%WQ%!#5K$3NO2O2S8D!wm21!wm%1!wm+!%$T+f0!xJ%!yD'2S8E!#3',:!%Dn-!$yb&O2Q4P!$ya&!xZ]!w/E45!x;Hz!vUP!v<%3hQ2}f!$\|$!v01Q!uw1O2O6!|;3fO4eg01KY!|=%O2O6!s$Mg01L:!su-g01MgO4ei2I2H!t|%Ii2J2H!u6%Ji2K1H!s1$Ko").
Qed.
End LfEntry.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
