(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Ll5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate() G4 at zlib 1.4 (                 ): TABLE's and LENLENS's leave tails, split out of InflA_Cl8a
   (       ,           ) so that TABLE and LENLENS do not import CODELENS's walks. ia_leave_tab (TABLE's NEEDBITS,
   +0x4890) and ia_leave_ll (LENLENS's NEEDBITS, +0x48c0) are byte copies of Cl8a's, with Cl8a's Section Tails
   variables and hypotheses (the generalized statements are the same). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Ll1a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Ll5a () := KReplay.lz_vm "#$3]I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!t%=N02!sD=8positive!sKI3C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!uBD1!tWG!sK>1Z!uB/!vj-4True01C!tP@4BvWfC9!u\T2E1:SymEx2Expr2zw!x=83and00C56Stdlib6ZArith6BinInt1Z2le!uN@1!s`>t!sB<3powC;!uHT4D17b3DUA3Tr27LayoutA8amem_rngC<!swa3J6A;InflA_Tab1aBia_shadow_of_range!uG=add!sC<>pow_pos_nonnegI!xx=!wN=:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sW'!u+<div!stCmod!stJ6moduloK!#3;:1!uo29Datatypes:comparison!uy>7!sL%eK!sm;4list01I!uH5:ZM!s1';!s|%!y6$!#583!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!si<6option02!t}I3!t:E3!x\<8B!v^&!sH6!{M-CZ!sT$Checker_sou!y9?bool!#=H-!sF81!t@A=!t@0!sR6!|%&4find!#8KcShadowA3SHB!srk9!#8;'C!#4q66eq_ind!#9\cD6A9!t@%Sym=!#9W+div!wG,5Lists7ListDef6Forall02I!#>DW6!#>D$8sidecond00C!snac_denot!v%g6Segs6a8s6a_segs!thY9!th%Tac3mkEC!{-;3app!#94A2!tOc6NoVal!u>d2F0!v%dF0'K!yGi5K!#EUb4e!#7+@3nat!sEC1!tTj1!v4j1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX%!}/ZMemRel<cell_read_at!#4R78!#4R$_r!#:#H!#I3<3mul!#Co<of_na!#IT<9mod_small!#8T5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!|,@!#F'@3!sD@!#D,F3!#Ue9x!#Gm=!#AP&0!#TT^3rdn!#R^ded!#CFC1C!~/:?!s<26BvBase=bytes_le_to_Z!#>Xp6sh0_r!#Pc<7add_0_r!#>rB1!#>&_9scs!#>'%!#:+a=!t^%_o!~L$!#P373a!#5y\!t7,7pins_ok!#Fl<prod00I!#9Ch!#G\=!t6$1!zxevv!v2c8vb_go!#?}e8f!soj7rg!so$!#FP_6region00K!slg1!#LnA2!|X`7flat_ok!#Es<snd!t0`6sok!t/@fs!}|d8!w}&!xnW4LibA5ExecF6acc_in!ska<rng_acc_litZ!#5~<div_mod!#>&73no!#@U<=mod_pos_bound!sMAneg!sM25!#=~$PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Sv?!#]_/3!#CwC5Psatz06!sOK4!#WK=3Pol!#ifA!t_L2!u\N2!s{K5!sOK7!tLN!#AZF7!#ZyD!#_+F6!#BI75False!#qM:or!#U-Z7!~=%F7accs_ok!sla8run_accs!#7;_3cfg01!#lAf9InflCtx6a9pca_leave!#9l_5aview0!#TNc4RVal!skc;entry_state!#8H;6length!xFa<symexF!#b%$!#[Am7s6a_rom!yE`9sym!u{%01!#?9`s!vo$!#DMZ!t]5!#_R`3runC!#Vd?7Prelude5bvmap!#@1`reg!~^]!v_+_r!#`Ve6reg!#>`X!#E=0changed!sndsr_pins!v9`5sr_i!#Cjainv_ok!z[V!#Ao,7mstepsF!#TD`4mk!#D~Z!uC&4s_pc!sh`9mem!#QU^!w_+_log!$/2=N00!$'&@;bv_unsigned!sPA5bv_eq!#{k9x01!#`f;tra!z>b6sr_ge!#Izc:!}Q%_sub!$&Qr6itab_V".
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base (the
   leftmost atom of its sum,          's base17 finding) *)
Local Ltac acc_base A := lazymatch A with ?X + _ => acc_base X | _ => A end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.

Section Tails.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP rt : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hrt : 0 <= rt < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 rt.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    rewrite shadow_of_div in R8, R24, R48; unfold SHB in R8, R24, R48.

  (** TABLE's NEEDBITS leave: s5 := a3 *)
  Lemma ia_leave_tab : forall x, getr R 13 = zw x -> 0 <= x < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itab_V) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Ll5a ()) [] "#++=p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g000hS12g001KS13g001iS14Q!s%1g002NS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0033S1<p,1Rg0044S1=Q!s~$4WS1>!su$!sm&?O1S1@g005<S1AQ!sC&>!sF+BO1S1CO1S1Dg005ZS1Eg0066S1FQ1@Q1DO2dO3O2g006YS1Gf0O1O3g007]S1Hg0088S1Ig008TS1Jf1O2S1Kg0092S1Lf1g009NS1MQ1A!td/N!s6$!uH$OO2S1PO2S1QO2p,3AmSg009kS1Rp,1S!s_'4!u-'!vT3!s;$!uF,SO1S1TO1!s4%U!s/%!s$'S1V!t2&ZQ1Rp,2ZP!t-$UO1S1W!u[$;<S1Xg00<_S1Y!tO+!wN$ZO2S1[g00=<S1\Q!u;&!tI,]O2S1^Q1LQ1JQ1NO2S1_Q1I!s4$]O2!s?'M!s`$!sS$`O2S1apB1!yF$b!s/'c!s\'!sj$dg00=dS1eg00>@S1f!sf%f1O3pB0000i202HapB0120S1gQ1dQ1e!si'!t1$h!t$%pB1!sI$iQ!u5,!v^+!vW$jO1S1kO1S1lO1S1mO2S1nQ!u=,m!u=3!sH$oO2!u1'p!s/'q!tU'!t}%m!t},!tw'r!tw1!sk+!tt'sg00>dS1t!wL%!u?$u!sT%p,1SO2S1vQ1h!s8%g00?US1w!sR-x!sw-!ta$yQ!w|0!s%%!|-$zO1S1{O1S1|O1S1}O2S1~!um-}!um3}O2S20!um+21!s/'2!um1}!um423!um0!sk,!um&24!tt4!{4$S25O1S26O2S27!ti,26!ti2!sH%8!ti,9!s/':!ti026!ti5;!ti18!ti3<g00@2S2=!{~+8O1S2>O2S2?Q1v!s_'>O2!w\+@cS2@!sV$!sN%AO2S2B!w_02C!ui'OO2S2D!w?-O!uT,P!uI,E!s/'F!w41O!uI5G!y{1P!uI3HQ2=!~f&ZO2S2I!yw'2ZPO2S2J!s`'Z!uJ'Q2@!sW/KO2S2L!uF1MQ1t!sJ&`O2S2NQ2J!zh+Q1w!sB/O!zd22PQ1tQ1Y!#4K+!#5;$BO1S2QO1S2RO1S2SO2S2T!sj&U!th'TO2S2V!t9/Q!sK+W!t73Xp,3HrtQ1H!uj+rtO2S2YQ1L!s3$!vN$S2!u^$[Q1HQ2YQ2Z!sW+Q1[O2S2\!wh$[!}x$O2f0!sL%f9g00ACS2]g00A]S2^g00BCS2_Q!#50%O2Q1_eS2`O1S2aQ2Ef=Q!s3%bQ29f@!s3&cQ21fD!s3&dQ1pfG!s3&eQ1bQ10g00BdS2fg00CDS2gO1g00D0S2hQ!s3'PS2iQ10f1O2S2jg00DnS2kQ10!sE$ELS2lg00F0S2m!s;'F[S2ng00G:S2oQ2og00GZS2pg00H:S2qQ!sQ&Q2nQ!sG$Q!sB%^S2r!sB:IBS2s!u#%ImS2tQ10Q1JO2S2ug00JPS2vg00K7S2w!sA$5O2S2xO4g00KZS2yO7S2zQ!t,9Q!t$$Q2xQ!sk$L:S2{!s7$!t4%NO2S2|Q13Q1|O1O3O4Q!sv%}O7S2~g00L]S30Q2oO1Q!uS9!tGBug00M?S31g00MfS32!t]'!tO%ZO2S33O3S34!tJ&!svA34Q2vQ!u:&!u/%lO1O3S35!sf&O7O8g00NI!sl,pO2S36g00Nkf0f2Q!z:$O]S37g00P=S38O2S39Q11Q!s9%]f0f2O2Q38O3dg00QI!wZ%f!vA$S3:i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!sr$H!#4n$f0O2S3;Q1Lf0Q2!s3$<O2S3=!|\-Yf1!vG&>!#5M$3>!|c&!#4b,4f0p,1Sp,2HSO2i257__arith!tP$5i268__sat455!s8$6i27!s8'3!s8$7i28!s8'0!s8$8i29!s8&48!s8$9i2:!s8'!sn%:i2;2H!#6V$;i2<1H!s1$<f1f0O2n20010!s#$12!s/&i2=1a!sb$=i2>!st'1!s8$>i2?!s8'2!s8$?i2@!s8'!tv%@i2A!s8'4!s8$A!tX'B!s>'6!s8$Bi2C!s8'7!s8$C!u<'D!s>'9!s8$D!uf'E!ux'!t^%Ei2F!s8'!t^%F!s+$7i2G!s>'!tR%G!s+$6O2!x#%g00QhS3?g00S4S3@Q1[O1S3A!x/&A!#>o&!#7n'jO1O1S3BO1S3CO2S3D!#5`$XQ2T!#;M%!s>%E!#;M+3C!#;M'3D!#;M'3F!s/'G!#;M/3C!#;M33H!#;M/!sk,!#;M%3IQ1^Q1cQ1gQ1iQ1nQ1qQ1rQ1sQ1uQ1yQ1~Q22Q23Q24Q27Q2:Q2;Q2<Q2?Q2CQ2DQ2FQ2GQ2HQ2IQ2MQ2NQ2PQ2UQ!#9\'!#9712VQ1L!ui$!#9+/Q2aQ2EQ2bQ29Q2cQ21Q2dQ1pQ2eQ1bfJ!#8H$3JQ3F!~x$fQ2gO1Q!#89%Q2jQ!#7}%Q2l!#3d8~Q!#5=`Q31Q!#5312SO2S3KO3S3L!#53HLQ2vQ!#4x/Q36Q3:!yr$!zP%!zD%3!#3P+!#313!tE%M!z$&M!#3192ZPp,2HZO2S3N!sz$5i2H!{:'!|<%H!{:%!{X%!|0%!|N%!s+$:!~R%!~MC!sR$=!s+$>!s+$?!s+$@!s+$!}p&!s+$B!s+$C!t0-D!tB-E!s+$!}4&!s+$!}$&i2I!u+'!tx%I!s+$H!}@'Q3?Q3@Q2TO1S3!#Df%3OQ!|n,!#B202R!}?%PO2S3QQ3EQ3GQ3HQ!{q~!{q:!}J&QO2S3R!u+$Q!{|PQ!{u~!{uW3PO2O3S3S!{rIS!{rg!x5%T!xd&T!{r6Q!{d'!yL%!yj%!y|-!{X~!{X[!s+$!{L93QO1S3U!uf&U!{L&g00TFS3V!vA$A!#?e&IQ3?f0!sQ$f0!sP&i2J1z!uV$JS3Wf2Q1YQ1wQ1[!#JK$3X!#Ym0!s%G>!s%Ck!#Z&0!s$KS3YO2S3Zg00TbS3[Q1[O1O6!v,-Z!u}&Z!~K'!ux&OQ!uQ'2WQ!sl%\Q3[Q2T!sg2\!sg&\!sg$S3]!sj,UQ!v=-3Q!v=&^!su&_Q3[!wR$!su0_!su&_!w],V>S3`g00V_S3ag00WgS3bg00XmS3cp,1Mg00ZAS3d!#``%[ES3e!#JI$[bS3fQ10p,2FAQ!s1$f:Q!s9'rt!s1%Q3\Q2f!|s$O3O3S3gO3O3g00\BS3h!s0$]IS3ig00^LS3jO4S3kO3S3lg00_PS3mg00`XS3ng00a`S3oQ!s%~og00b?S3p!xO%qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4A!{o7>Q1!su$B!zf04CQ3wQ3n!u[&!sf%DO1S4EO1S4FO4S4GQ3fQ3aQ3mQ!t%3!#ca$z!sy1H!sy,!sl%IO1S4JO4S4K!sq-JQ1J!tE$pO1g00b^S4LQ1JO1O4S4M!sO%g00cfQ38g00dnQ!sF&Q!sN-NQ2fQ3aO1O3S4OO3S4PO3S4Qg00e`S4RQ!zh%!#<6$FAQ4CO2S4SQ3w!zF$!s'&4C296g00fjS4T!zb+10Q11!s4'f0O!#7r$J!#<Y/!#<q/!#<YQ1t!}S+4UQ3R!#XQ+3^!#XF14V!#=/4Q1t!#5R'4WQ2\!sf-X!sf3!#=]7!uS+!#Y<$3!#XU';!#F1$4YQ2Ef?!s3&ZQ29fB!s3&[Q21fF!s3&\Q3FfI!s3&]!#X/$!#=n?!#Ud@g00gHS4^Q2x!#<|&!#<KC!uB$f0!wl%!#Du'rtO!sV%!#</4F!#:k,C!#<%~!#<%X!#`?$rt!#NI$g00goS4_Q1Zg00hLS4`Q3wO1S4aO2S4bO2S4cO2g00hlS4d!s`%4cg00iOS4e!xa&!#^_&4cO2S4f!#=4$!#^w-MQ1NQ!t4$!#U%$4gO2S4hO2S4iO2S4jg00j:S4kQ2YQ4f!s+$ig00jcS4l!yQ$YQ2]p-0Q2YO2O3g00kIS4m!wg$0Q1L!wj$i2K1x!w2$K!s9%!#9%$knQ1L!wC%O1i2L1y!sJ$L!sP%S4n!zh,Q2]!zx'O2Q4cQ4hg00lLS4o!t9'!s%/M!tE$!t@'!s19M!sS&!t$$g00m2S4p!tj+mUS4qQ1M!tm&4O2i2M1m!sc$Mi2N1n!s1$NQ1!s%$!sk$Q1NO2Q4bQ4gQ!tf84_!tfE!sJ$!tf+Q!ta'Q4qQ4_!t\,!tW%!tR'ZQ1Z!tR'!x5$rQ4a!yQ%n9g00n^S4s!tV-`Q4`!tN;s!tH'`f0O1!t8&KQ3wQ1ZQ4rO<OBOBS4tO<O6!#5ok4UQ4V!#VV%!zB%u!#VV+4g!#VV'4h!#VV'4v!s/'w!#VV/4g!#VV34x!#VV/!sk,!#VV%4y!#6j54WQ!#6B74j!#63':!#5W%zQ4vf>!s3&{Q2EQ4[Q29fE!s9&|Q21Q4]Q3FfL!s9&}Q1bp-0p-!y5-!#6>1g00o=S4~!zO%o[S50Q10O1f1Q!s;$Q!#gS$3O2f2Q!sB&O4O4S51!#MfC!#esC!#cZ,:O3S52!#ea&53!#NI+l!#NIZ!#85'S54!suD!#OWX2vQ!#hn%?O!u3'g0109S55!s`7f5O6O7S56!t^~!t^%!#|x%2S57!#;3&!ta:6!ta%8!#R[B54Q53O7O8!s$%!#<&@i2O4__x!~6%Oi2P4__x!sB%Pi2Q4__p!#g?$Qi2R4__p!sP%R!zl31Lf0!#q0$59Q1KQ!#gi'4O2S5:f5!#9d$5:f7!#O|'!sD%Q1Lf4!sa$!#@B0!s+2124!s+$O!s+$P!s+$Q!s+$Rf0Q1L!#wT$0O2S5;!#:p$ZP!s6&<!#\?%1S!#CP$7f8p,2HZ!#h]$!#=7$5i2S!#ZH&!s8%S!#<w$!#=7,!#=I$!#=a$B!u}$!#>q~!#>qSi2T!u8'!s\%T!s+$SO4O3O6O8g010]S5=Q2hQ12Q13Q17!#I%%5>Q5>!w\$1g0117S5?Q5>O1S5@g011YS5A!#Go'GQ1Yg012YS5BQ!#Ob$Q3eQ10Q!#OX3;Q!#O8$Q3hO3Q3iQ3jO4S5CQ4AO2S5DQ4CO2O1Q3wO4g013]Q5>f!wy$EO3!#CY$g014?S5Ff0O1Q5BQ5CQ4FO2O3O2i2U2bs!wH$UO2eQ3b!tr'3kQ4GO4eQ3`Q3aQ3lQ4KQ4PQ!#J,5HO2S5GQ3wQ3\Q3\p,4C368Q4T!uG$\!{A$1!s2%!#Ixu!#;/$!#9dL!tY'Q3\!#H|+Q4YQ2EQ4ZQ29Q4[Q21Q4\Q3FQ!#HYc!#^b2YO2S5HO3S5IQ4^Q5I!#HmPQ1Yf!sl'JQ5J!#Hy+Q2W!#Hwc1!#Hw~!#Hw?Q3\Q4cO2Q4d!s1%Q!#HA$!#NJ%\O2S5K!#ZJ%4cO2S5L!#5d%!s<+hO2S5MO2S5NQ4kQ5KQ5L!s+$MQ4l!s/$K!#H$%5KO2O3Q!#G{2!#CA&LQ4n!y7%!#C?%3\!#GI&Q!#C+w4uQ4wQ4xQ!#AmO5N!z|,zQ4vQ!#A_,Q!#AX,Q4}!{&F!#=1l5HQ31!{?,S5O!sVBI!#~023BO1O3S5P!si+QO7!#h~e!tb-R!tbG!#C&'!#hkH!#a?%YQ5JO2S5SQ1LQ5!#vs$S5T!#=I,!#i1%!}{$UO2S5V!sQ$U!#=X2!~6'fPO!t;%!~8%!#<D\!~>~!~>?!s+$!#<81Q5=Q!#;y,Q5@Q!#;g1Q5DQ4H!#:{'Q!#:o+Q!#:j0!w4$WO3!#Mp%!#:g5K!#:g0MQ4O!#:=/!tZAf1O1!#_K&!tV81J!tK/!#:~$g015<!sj&!#t,%WQ2Tp,2Zz!#;B~!#;B?2J!#;7H!#Em%!#36lz!#H_:3O6S5XO7S5Y!~?+54!||C!s+$QS5Z!#Gf&HQ3;f1O2S5[Q1K!#Fo3QS5\f0Q!#FD'2HZO!$,B$!#]k~!#]kx!#An~!#An?!$B+$WO2S5]!#AnI!yW3!#SZ%!#cKI!#OI$!#gj$!tE$^!#AbAQ5]f!wS%!xE~!xEz!$#n;!xE~!xE$I!$%V+!w'$!#tk$!xOA1b!#?A$!#3-r5XQ2}!#>%-!#H$G5^O3S5`Q31Q!#>q'!#3HH!#3E'f1Q3<O!$Hw$Yf1!v%$!$5D2!#3Q%f!#D^$!$I`&!#3X~!#3X~!#3X~!#3XJHQ1I!#Vc%!$'H%2TQ5_!$/$/!#NW_!#DXVxQ31Q!$76O5`!#DU'!#DSIf!#O-%2SO2S5a!ur%5a!s;%1WO2!#D5%!$71+!#q:~!#q:~O:Q1YQ3\!$Kv$5bg016QQ3\O1S5cO6!#D4FW!sb$!#BaA!#D9%!#zs%2!#D;>M!#D;0!#{D'!#l]&JO2!t&'B!sW$!s{'S5dQ5dO3!sw3NO4eg0172S5e!s|%O2O6!s$%g017SS5f!sV-!#}T$4GQ4QO3O4S5geQ5gg018Z!sd$!t&+5CO3!sT'N!s/'!#}k%Q!#~E'4G!#}U+!s$%S5hf0O4Q!tD,5CQ5hO4S5ieQ5ig019hS5j!u\$;Q!$g4$Q1=Q1@Q1AQ4BO1S5kQ1EO3O2S5lQ1Gp,2FAO1O3!wn&!s]6!$$V%?O1S5mO1S5nO1S5o!sm+pQ1GQ3Y!#O@$q!sn;D!sV+rQ1Gf<!sU%sQ1eO2S5tO2p,2H9Q5jQ5qQ5tp,3H25!s5$sQ1ef;Q1EO4O4O4!t/,!u7$Q!#_OC<!#_O8uQ4AO2!uq1!uB%5BQ5uQ4L!uK$S5v!sL4r!sL,3nQ4DO1S5w!sL'e!~C%S5xeQ5xeg01:CQ5u!tp%fg01;KS5y!#`L$;kS5zO2S5{g01=3S5|!z\$zQ5kQ4AO4Q3fQ5{Q!s=,oQ5v!s=51DQ5wO4Q2fQ5{!yE'S5}O3S5~eQ5~Q5j!#QZ'!x`%2S6!#g?$2FAQ28O2S61!#R#%!#hM&=O2S62Q1Lf=!#i3$63O2S6!wG$!#8<$!#ZD$3]O2S65!x8%66O2S67O2Q5jQ60Q61!#9|~!#9|?60!#9bI5ZQ5\f0Q61!v,$p,3HFAO3S6!#5e$!#>6~!#>6~!#>64!v~/!wD6!w8e1!w861fCQ2`O1!wB$!#Q@|5X!#wQP3Q25!$^6-69O7S6:!#Ex'69!#E@T!$Zi$8!~]$6;Q1Lf1!$jR2!#EB4FAO2!z62<!t5$!$En@!#>Q~!#>QZ4!~S$4Q67!s/$2Q63!#EZ~!#EZ@IQ1JfP!#EGJ!zMt4Q5X!#L_,!#XIJ!#XF+!u7%0O2S6=f1O2!#XM7!y^$fYQ1PO2fYfW!#XK~!#XK~!#XK~!#XKAfP!v\%!y=~!y=>XQ53!y=/3!#3|T59O2Q1Q!y39!y[$Y!y3~!y3~!y3'!#3^$2[Q66!s/$!x#%!#e@~!#e@>Y!y@L!$3x>Q!$3@D!$1fD!$0PD!$/7,54!$-qF!s+$O!s+$P!z%&B!$-Q66!$Yf$LQ1Jf3O2S6>f4O2S6?Q1HQ6>f6O2S6@!z>&3!$-;9!$-5@5;Q!$,t4!$,r,!#B|~!#B|~!#B|:!zx~!zx%Z!zx~!zx13!zxq3!zxo59Q6?Q6@Q1Lf3!%+-0!zZa6!zZ~!zZ~!zZ/!#CH%5Q1eQ5j!#OC$!zn~!znA5K!#=&~!#=&=O!#CA1R!#tdI6A!#CD+5Sf1O2Q5V!#ta56Bf0Q3]!#~>$!#=&b1!#4t~!#4t~!#4tY3]!#C0~!#C0@QO7S6C!y/,Q!#C3UTO2S6D!$+E%!#nG<IQ3Y!$54$6E!y?~!y?~!y?&O4!#`H'!#`J%!#LI%g01=SS6F!#`LA=!#`L76GQ4@O2S6H!#k%$6H!#S~%!t0/Q6FQ6GQ4DO2S6I!sO&I!$0Z%!sO7EO2S6J!sO&J!sO>IO2S6K!sO&K!$yH'!#a1%O2S6LeQ6Leg01>WQ6GQ3fQ5yQ4sQ10O2S6MQ5|!s4%Q4@Q28!#`a$!s=0DQ1P!s=6E!s=9IQ3D!#a7$6MO1S6N!#gY'6OO2S6PeQ6PQ1EQ1eeQ1eeg01?`!w@B>!w@7Q6NO2S6QeQ6QQ5jg01@iS6!$D%'!sxA?!x:9SQ5|g01B1S6TQ37g01C7S6UQ4AQ4C!$k43{!$j+,6VO3S6Wg01D=S6XO4S6YO4S6ZQ1HQ!td,!t0$Q!t'$Q6U!$j;%1A!$P'$3S6[Q!sb%\O4S6]!x6$Q5j!xa&4SO2S6^!#|>'FAQ6VO2!#dA%_!#ce~!#ce@^!#5_~2pQ!$1/,!$<1E!$FM14CO2O3S6`!#}MV5[!$;U-!sq$!#5}5Q6!#Ix~!#Ix~!#Ix~!#Ix>6_!yI~Q2pQ!#dn,!$LjN6VO2O3Q31!$B7,!yFO6;!$'f'!}Q+!yF7!#e-:!#Hd~!#Hdh!#9w'1YQ5BQ6S!$U<$6a!|+&!uv%Q6a!uw,O2eg01D]S6bQ6SQ6WO2eQ37p-0g01EbS6c!#5h&YO3g01F?S6d!#60+g01GCS6e!sK-S6fO4Q!su&fO2n!v4'20101eQ6ZeQ5jQ6]Q1e!$U;0HQ6=!tq&3\!#6x'!#6B&g!$AQ&!#K:%6g!#K:~!#K:gQ6AQ!#I=,R!#I=~!#I=~!#I=~!#I=?6g!#49~2pQ!#Hv,!#49E5I!$?6&!zZ'S6h!#4A_D!{V&5U!{V2!#If7!#I[$R!#I[~!#I[~O4Q5bQ5c!%4c'!#4X/JO2S6i!$1c$!#4X'i!v52O2e!#3a&[!#4X'Q!#4S+\O3Q!#4N-Q!#4I+\O3S6j!#4I+j!#4I5]e!#KM%g01G`!sm-!#Hh$!sp$O2S6kQ6YQ3fQ6kQ6\Q2fQ6k!%5V%6lO4S6meQ6mQ3`Q5y!s%$z!#IH%nQ4sO2S6oQ6o!sw$nQ4sp-0f0!sM+p-0f1g01HiS6pp,3RNGQ5|Q1;Q4s!$5%&!$-JBE!#Gh6f1O2f0O2O1f!$|,%V1si2W1k!y-$12L!#:X$12V12W!s:&=!s:'L12N!yb$=S6qQ5|!u1%Q5|!u+%!#HT$O4Q3wO4S6r!v;$o!sN:H!sN+s!sN=JQ1JO4!$7[+S6t!w/$oO1S6uO3S6vO3S6wg01InS6x!vI%!u|%!%?&75m!%59-O1S6yQ4SQ3wQ4ap,3FpF!$|V&aO2S6z!#z2~!#z2C!{[%!$~z$6{f!$ME~!$ME%6hQ31Q33!$M:B6{!$M:~!$M:~S6|!$F&~!$F&GFAQ4S!#55'4S!%lN%!#P@&yO2S6}O!$F?~!$F?H!#NP'!#;]F6`Q33!#;M$!#I%2!uG$~O3S70!$FcZ4CO2S71!vS+71!vS'f!t/&7!$Fn2FA!$o1~!$o1~O:Q!#8D[@!#Y-773!#I{$74!$x9-O2S75eQ!s&'3`Q6oQ6qQ6sQ6vQ!#6L06yQ!$wE$!#5~'6zQ!|Z~!|ZN5G!y,+5G!y,%!|M~!|MM!#X52HO2O3S76!|cN76!|c+!|J^HO2S77!|J,7!vC%!|@~!|@~!|@S74!$lo-O2S78eQ!s&'!{Y,tQ6u!#Q?/!sv7f0!$PP-!#QA'!|8'Q1YQ2OQ3YO2Q1AQ1TO1S79Q3\!sZ'Q4`!se+1S7:p,4FpZ!%=1&7:O2!#?V~!#?VK!#LF'7;!#?[~!#?[06h!#?[B7;!#?[~!#?[~g01K9S7<!&&Y+g01KZS7=!%&o&`Q1JO3S7>O1S7?!s<%!sT&YQ4_Q1`Q2OO2!&+,+`O2S7@O2O3!#P3$g01L3S7A!sE,Q1a!#Mx+7@O2Q1LQ7@!sB$!#Pi&g01LZS7B!s\/L!t\&2S7CQ!$1/%`!sg&I!sg$J!sg0MAS7D!sg-7>!uK&2O!uK$!sO,gS7E!sO77!uK%!sQ'!s_$0!t8$0Q7<!&+s&Q!v6'!s7$!v4+W!v4$!&,@'7F!v2,Q7A!sc+!v'0F!v'&F!v'0Q7B!t:,!uq/F!uq&F!uq0Q7D!sU,!uj+W!uj-Q7E!sH57FQ2T!ua,W!s:&!ua%!%VE%!ua,3Q!ua,3^!ua%!%Vj&7G!ua1!sc'!ua0G!ua&G!ua4!t:+!ua/!#<9%7G!ua4!sU+!u?'3^!ua2!sH47GQ3Q!sH+3^!s:&!ua%!%X@%!ua,1[!ua-X!ua%!%Xe&7H!ua1!sc'!ua0!#x-%7H!ua4!t:+!ua/H!ua&H!ua4!sU+!ua+X!ua2!sH47HQ1[!ua,X!s:'0Q7<!&=l'!ub+!s8%!uc'1x!~7&!&>;&7I!ud0!sf,!ue0!#zD%7I!ue3!t>-!uf/I!uf&I!uf3!sV-!uE'1x!ug1!sI67Ip,1S!sJ+1x!s;%!ui'!&9Z&Q!#5:+Z!#5:%JO1!#575Z!&9Q+ZO2S7KO2Q2K!v#2!s|+!$y?%!sP$LQ1HQ2LQ1LQ2K!s:$!v'0!sZ0!tR$2!v4'Z!t0$Q1I!s_$!v43!u9,J!uj'K!v53!sJ52K!#4{07K!s<%!xz-2>!v6/2>!v6&M!v6,!y5+2>Q!&DE%2>O2S7NO2Q2A!y55!&@D$!v3$!sO%O!v3$B!v3$A!s:$!y83!sY'!tN%!v2'2>!t-$!v2$A!y@8!u4%M!v1'N!y@6!sI12A!y@07N!s;%!u_$!#IN8Q1Yf]!%4J$7PQ1YfV!s3&QO!#FC'Q!#Af%YQ7PQ79O2O!&=V-:Q2]Q2^Q!&=G$!uu%Q7OeO1!|P+!%L9$Lf5!sE&fB!sZ0!y^%Q7L!sZ&!$b}'!s>$fJ!sS1!}8$Q1aeS7R!t2/E!t2%E!sH&fRQ!sF1!&%w$fM!sF'Z!sF2!%vc$fU!sF'b!sF2!&NX$f]!sF'j!sF2e!sF%e!tp+!$`=F!#E;-!#E%,10!s%<3fQ2gg01NMS7Sg01O9S7T!$hF$ObS7U!s1%PK!s-&l!#E7'Vg01QJS7W!sl$zO2S7XO3S7YQ!sf$Q!s?&uO2S7Z!s:1tO2Q!t$$Q7V!s:'!#H&%2S7[O3S7\!$-W$g01R3S7]Q!tb'R_S7^!s1%S!uN%ZO2S7_!sm'p!#Nh$`!t?1{O2S7a!s:'X!s/'!tQ2xO2S7bO3!sb1qO2Q!tA$Q7_Q7[O3O3S7c!$0H&g01T1S7dO2O2S7e!vm%Q7S!sj'!v++b!s|1wO2S7fQ!u^'Q!uY'Q!u1,!t~+f!t~4ZO3Q!tR,Q!tM'g!tM'!s/+e!s/4!sJ~!#Jj&!tf'!s$;!#K2'!%^t$!s+/!%_8&4!%_2%8O2O4f2!s4&5!s4$!s^7!sF%9O2f9!%_`+!s203!sP07O2f6!%`2-O4!$>0C!s=8g01T]S7h!#VhT33Q4^Q2u!#Ur&6!$0VI!%]J$BO2S7iQ4^!#Vm$g01UAS7j!t#&!%]o+7!${U$!s8'SO2S7k!$iF'O8!$MwB!%GT\!t@%2QO2S7l!#Y/G7l!&HJ3!&]{&O3S7m!#Y<,!u'B!s=9!wlW7m!wl2S7n!#yiN7iQ3KO3!wo+Q!wj%7m!wX'4!#6O'oO3Q7l!wb~!wb31zO2S7p!wbIpQ2vQ!wJf!v\J!{B-!vQ-xO3Q7p!vAMg01UdS7!vFV!x++5^O3S7rQ31Q!%gE+!saF57Q!#jW$sQ31Q7i!vWL!t|W!tn%!xD&6O2S7t!#c1Nt!$%M&V!#<+$u!u%~!u%+u!vqN!vc&t!z<M!st@k!~20!sr,!u=V5I!#gV+7oQ5HO3S7v!wCOvQ!$,Z&!$,{179O2!{Q,!%mc'!s$,!$^$Li2X4__x!s:%Xi2Y4__x5!s4$Yi2Z4__x6!s4$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x9!s4$!%5C$!s%:7Jg01VHS7w!#Pr&1Q10f5!#P@'f9O2f6!#L{,!#Fu'8!#Fu$8!#Fu&7>Q!sl'S7x!#QG&Yf7Q2S!#Jc$4_Q1`f4O2f:!sw79!sw%9!sw+!sk&f9!sc,5O2f;!#_x/VeS7y!#L>%9Q1WO2f!#kM'f7Q6yO2f9!sv%!sM':!sM%9!sM+9!|_$!td$!sM1V!sM2!st$!sM%!ti%=Q1J!%2j%!sI&!#M[$z!sg%!s3%{!sh'Q7{!$05-YQ7z!#Mm'!uG%!s+V!$c`6X!s+$Y!s+$Z!s+$[!s+$\!s+$]f0fOfjfqfNp,!$cz+FAfkfrfTf<fpf;fwp,3DZF!s+$Sp,2DSp,3HZaO!#f'$!#gG$!#fU^;i2^2H!sn%^i2_3H1!|+%_i2`3H1!#fi$`i2a3H!|@&ai2b3H!sf&bi2c3H3!$6b$ci2d3H3!{g%di2e3H3!|&%e!#pMBi2f2r!tU%fi2g2q!s2%gi2h3H3!#h3$hi2i3H3!s@%ii2j3H3!&[5$j!tM'k3H3!tt%ki2l2r!sE%li2m2q!s2%mi2n3H3!u[%ni2o3H3!tR%oi2p3H!vB&p!uT'q3H!#if%qi2r2r!u`%ri2s2q!s2%si2t3H!#j#%ti2u3H2!t:%ui2v3H2!sM%v!s+$ai2w3H!#40%wi2x2r!t~%xi2y2q!s2%yi2z3H2!te%zi2{3H1!te%{i2|3H1!wB%|!s+$`i2}3H1!tM%}i2~2r!t+%~i302q!s2$30i313H1!vY$31i323H1!tr$32i333H1!tG$!x5&_i343H1!tM$34i352r!s2%5i362q!s2%6i372H!tW$37i382H!vD$38i392H!t\$3!u&%^i3:2H!t<%:i3;1r!s1$;i3<1q!s1$<i3=2H!tK$3=i3>2H!t]%>i3?2H!u8%!{E%;!s+$<O:!$;b'!$##=73Q4JO2Q!%FP2O2S7|eQ!s&'5e!#ur$!%Dv&g01W?S7}!s~&73Q!$6u$6rQ6wO3S7~O3S80eQ80Q2]Q2h!$6e$81Q7~!#4B$81g01XES82Q3cg01YLQ6NQ2f!$:U%5z!t^$2fQ5zO1Q3f!#KY$ZOS83Q!&J='Q2fg01[gO1O5S84Q44Q38Q3fQ37Q38Q2fQ37O1O3S85Q3fQ5?!st$g01\lS86Q4F!t%%!s>&Q86Q4J!s95!%H=%!t\%!s>%!%@;'87g01^1S88!$8r,!',p'!s%+4!s+1!$95$n!$9/'89!$9@0!s$,S8:Q5}Q6Og01_=S8;Q1!$'o5A!$'o%O2Q6lO5O7Q!wG%<dQ8<g01_]p,2fxQ3cQ!vD%85Q87!t#%Q6l!%Cj%!s{2B!s{&S8=Q3h!$+m$Q8:Q1GQ8:O1S8>p,1Mg01`hS8?g01b;!vJ$!&Su7!v$1!uf?@O1S8!tR$5zQ3n!#{r$!s4,!#{x&!s9-q!s40r!s40s!s40t!s40u!s40v!s40w!s4+4!tZ/y!s=,!&K=%!sB,{!s4+5w!s=-}!sK0~!s4/40!s40!uL042!s403!s404!t9,v!s=-6!tl,F!s=-8!sb09!tu84;!sK0<!s40=!s40>!s40?!}\,O3!s$aS8B!~/%cDS8CO1Q3oQ4I!t<%!$i111!&ZrR!s%~!s%:!{I<!s$uS8DO1!$l:8!vF48DO1S8E!sc/F!$l^7!s=8IQ1AQ!sd$!sB43p!sY8!$-l&!sB8q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!wW90!s=9!w6942!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=%!$u$+!s$c!t0$TQ6W!s/'[Q2fQ6T!#66$!#A0%6TQ6T!#A0&6T!#6h%yQ6oQ5zO2S8GQ5|!s4%Q6t!&^2+Q3fQ!sB0sQ4J!s=6rQ4FO4Q2fQ8G!#7W'9S8HQ5h!#CR%2]Q5yg01dJS8IQ2h!%`X$2S8JQ5|Q!s9,Q!s[$O4S8K!#CX%Jg01eS!#?K+38!#?N%88Q!#@U&Q!#@P$8=!#@9%S8LQ!%ad&8Q8KO3dQ39Q2]Q1;Q8>O2f6f5f4f3f2Q4TQ81Q7~!s+$!#EQ&!$F@@C!$F@78Mf0O3i3@1lpB013@f1Q82!u/7LO7f0O6ONQ5=g01fTQ1@Q1;O2S8NQ8NQ1Hg01g@S8OQ8Mg01hEQ8HO1S8Pf0!#Su%2Q1@O1S8QQ!'0{%1iIS8Rf0g01jPg01kXQ5}g01l`O2Q8!$~:$6XO3S8SQ1!%bp%f2!%Ma$<p,1Rf!wU$TO3S8U!#Sd+3;S8V!t_%mcS8W!$\Z&8MQ8HO4g01ngS8X!s=$3RNGg01ooS8Yp,2fx!vb$!#CW$Q8?O5S8ZQ!sA&f0!%al%8Mg0210!uW&[O2O1g0222S8\Q8M!#D:$239!sF&]O3!sp$O4!#V5$i3A1R!w4$AO2Q5=Q!v_'Q8O!x3BD!x39^Q!w+,!up$Q!uk-^!uk$Q!uf-Q!uI7^Q!u?%Q8\Q8^!sa%!u03!u'%!u%1!s}>!#F?$_!vi+O4S8`!xx$!x:'0!%hr,4Q1C!#<t$aQ1EO3S8bO2S8cQ1GfE!%f=0!s`2{O1S8d!s[&eO2!%j3$rt!s[$!z+'Q8Rf!vp$8Q!sa-zO1S8f!sa&g!sE&8b!s/'e!~~$QO1S8h!#3%$S8i!zS+jQ!z40<O2S8k!xP%B2R'!vL$BO2f0!xMKF!xM9l!xM?l!xMIl!xM/l!xM9!trHG!tr9mQ8Pf!wk&8QQ!}g/3!}g$8!$=4'!}Y%!u=2m!u=@1!u='m!u=/m!u=7!z\1!z,-!y`%I!y'%k!{5+!wg&!umCI!%0Y78Pf3!uj86!ujF!t?AJ!w-9n!vF@4!vF'n!vF/n!vF8!u'57!u'dK!u'9o!u'@5!u''o!u'/o!u'5!xIBM!xI:!u[19!u[dN!u[9p!u[@8!u['p!u[/p!u[6!tXNO!tX9q!tX@9!tX'q!tX/q!tX3!w3BQ!w3:!u0JQ!|]9!u,><Q!%xxFR!v09r!ua/r!ua4!tA:=Q!#:[1s!&PW'!sX<!tsGS!ts9tQ8A!ts+t!tG$2fQ8C!w0%!tx@>!tx1!{@%ef0O1Q8sg024<S8uQ12!&FQ$2f1!$:k%!s3$2O1f1!#9V$1Q10g024ZS8vf3f2O2Q!s/$1O2O3S8!#sx/Q8v!#Bj%!s/$0O2!sh&2f3O1!sA$!|q&S8xQ8w!sB&4O1!t$$!#rm'25Df2!tO%f0!$VQ/!s-%0i3C2b!y{%Ci3D2b1!s2$D!wQ$NS8yQ!uR48x!~5$C!s+$DpB1!sO$zf0Q1:Q1=Q1:Q8:!#>4%{Q8>!$[q%8:!#s+&Q8v!sK${!uU$!s1$>O2O3dO!#kr$<S8|!#3Z&!su,Q1F!s2%O2dO3Q8>O3S8}Q4T!#I9$!s+$!x//!#EH+f0!x,+S8~!xF+@!xF1i3E1b!us$Ef1Q8{f0O6!sx;Q8{!sy,90!sy+?!sy1Q8yQ!v72@!v7%91Q8_!v7'@!v7291!v7,_!v7192!v71@!v7-@!v7&_O3S93!v7'_!v73!t}-B!v8-O4!ur+91!ur4!s[-AQ91!s\-g025h!#4{>Y!#4{3fBQ5j!||;B!va2!#En-BQ8bO2Q1GfXO1O3S9!sE4!#Ew1S95Q8QQ8!&1i+fD!#:A6<S96O2S97O2Q8|Q8}Q3V!u8${!ym4!yV,D!~v3013EQ92Q93!se&91!wC>E!wC72Q8_f0O!#sH$<Q8>!s3-5jQ94Q97g026BS98!ul+!#H@$8a!xz'@Q8a!xz$S99Q8QeS9:O2S9;!#6>GX!#6>79<g026`S9=Q8BQ9:O2O2O1!wP&f>Q9:O!&8V$;!wd'2O6!w;&9!s:+!zS'!y+%!s0$1Q1;f0Q1GfZO!&{s$13E!sp,Y!#~X$<fC!xi$f0O6i3F1ApB213F!v1$5Q96Q!v+5d!v+-d!v+&>!v+%?O2S9@!v+&9<Q!uK&?!uK+!yV&f>Q9?!uN-!ym'2S9A!uT,@!#M$/!uW'!s8&!uZ1!sM+!yB'A!uQ&e!uQ%!uL&!zp$f<f1g027df1Q!#MG%!#MY'e!s/'bQ!#MQ&Q8iQ39f0O5O2i3G2Hq!t2$G!s+$<!%V_&i3H3Hms!t6$!$hZ$<!s2/i3I4__rc!s:$I!sa$Hi3J4Hinv!s4$J!#~z&11!#~z40!sh$K3Hfr!sS$K!sSEL2H!#T[$L!sRC!#3@%!$$I&!sL-12K000i3M1e!u-$Mi3N5Hacc!u]%Ni3O4Hac!uK%Oi3P4Hsok!s4$Pi3Q3Hfb!s3$Qi3R3Hv!s3%Ri3S5Hpin!sk%Si3T4Hsc!#|^$Ti3U3Hs!sx%U!#T`<!#8~,1Gg028oO!#68+!~f+!#T|$3!sA-!#5L10Q99!#5L$;!#TX59>!#TBK8f!{z-f!#8|$!sF%99!s/'>!yh+!#T8%!#T53!#Ek-ei3V3R!'cI$3Vi3W3R!$&N$3Wi3X2R!s?%X!sE%!s>%!s8%i3Y4AmZ'!s4$Yi3Z4AmS!s4%Zi3[2Hx!t1$[i3\3H1!|>%\!xx$Ko").
Qed.

  (** LENLENS's NEEDBITS leave: s5 := frame 496.
      zlib 1.4 (                 ): the stub (+0x48c0) only loads ret into s7 and checks &next_out's shadow; next is
      already in s10 (LENLENS never leaves it in the frame), so the second premise is the register, not frame 496 *)
  Lemma ia_leave_ll : forall x, 0 <= x < 2 ^ 64 -> getr R 26 = zw x ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ill_V) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 26 = zw x /\ getr R' 23 = zw rt
      /\ (forall q, reg_in q [11; 26; 23]%bv = false -> getr R' q = getr R q).
  Proof.
    intros x Hx H26x. pre. unfold ill_V, pca_leave.
    symF_open s6a_segs (CFG [] [] [] [pca_leave] []) 20%nat [true]
      [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (26, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64); (35%nat, 2^60)]
      NoRegions [FA; x; rt; (ZP + 24) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x48c0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: symF_cut_pins.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try sh_sep); (try side); (try symexF_acc) end).
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LVL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LVL" T end; fail]|].
    split; [rg HR (26%bv : reg) ltac:(reflexivity)|]. split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

End Tails.
End FXG.
