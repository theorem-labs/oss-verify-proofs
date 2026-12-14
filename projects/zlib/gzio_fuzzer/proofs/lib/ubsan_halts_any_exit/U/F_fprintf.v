(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 4 of its 429 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio Driver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Printf_lib F_memset F_memcpy F_fwritex F_pop_arg Printf_mlib F_printf_iface F_printf_core F_printf_snsink F_towrite F_vfprintf F_vsnprintf Printf_pieces Printf_stdio_iface F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Printf_bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fprintf () := KReplay.lz_vm "#$Z5I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u?<6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit3Lib5Frame5munch!sskwmono!sseImage5usegs!v#,5Lists7ListDef6Forall!xa45Logic2or00C56Stdlib6ZArith6BinInt1Z2leC!v~;3snd!xS>Z!x-I1!tJ<3add!tK=fstK!{%A1!uf9ex!v$:3and!yCf4Step8rw_cells!su`1U6Layout:file!swf4Spec6Prelim7zlength!vD:q!y+>4landC!~a@;bv_unsigne!y;A1!x4=list02I!|2dCells4cell00K!sto5!u2<3nat!{f/!sE71!{C=app!yOb:Printf_lib2zb!w&B!}:=2lt!}V=pow!{Ei;GLOBALS_TOPK!}k;1K!}k<1!#7;iB!}l'_transport!uWb?F_p!wO%snsinkD!#72$_disjoint_from!w$<6of_natC!zri:!uQ%size!t@<>pow_pos_nonneg!~z84True!~|>:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uH$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Aq<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!#>\-!#9Q11!va=bool!#Dk-!sF81!tZA=!tZ0C!yQ<4find!sE6;ZifyClasses;rew_iff_rev!sQB5mkrelC!uk78!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#:C?0!z@E3!}p@2!sgE2!#6ca>!#6c'iface?sink_frame_stmtI!#AhdDriver8diag_msg00C4ELinuxProcessSemantics5Riscv7Prelude5bvma!#=`bB!#=`%stdio!uX%Cfwritex_stderr!u\$!t4uF!s2%!t9$_flush!t7g;S!t0,<!u6&wfile!#D~@7Z_to_bv!u]u9!xD$args!#?+i3stk!#Ak<sub!u:u=FPRINTF_DEPTH!#Bsh9ssp!#K9e3Lib3Mem7mem_inv!ssd2FP4frm0!yFAD!#KF,_in_rang!yyB:bv_modulus!whu7OUT_MAXC!#4;c5Monad5implM!tvb=!tv&pieces5outsk!uqu:OUT!#4X%!t~jbridge<FLUSH!t$&I!#779?!s<2>Riscv!sE+=machine_state!#UTa1U9F_f!#:%$Dv!s/&!#7J&pos!#I?d6MState2MS!#4ZjmkR!#BJ;!#_#&!#=6`6Common8PropExec7seg_rom!u8eITree?impl_epost_mono!#V,dNodes4node!#aqf!st$7at_node!~\lmbind!stfStdio=!za'!~e$!s|k<!#>},!#=MuA!|n'diag!|le!#3c2!v2'!s4%!zjj9!zj$!zd$:!swh3Exc3exc!zgg!sw$5e!vht<!uk$tforall!t$pBoutsk!#Eq%leavesK!vvr!#\c8!#XP$1!t;s2!#9tk?vf_to!|%j!~2->!{|&!t5&!t~l!~'+gen_proo!t%m@!t%/!#L-c!#Ou-6s!w#$K!svk!#Pm+1!#7&k!#7y$_usa!#4sa!#gx/;A_FMT!s|f!#J;&8bytes_a!#h;<6modulo!#Mn<opp!}b,!#uW82!xif!#pJ$3str!#W~'7Strings6!s-%6s!s,$!#XG,!sG'5Ascii5ascii!#o^>bool!se6!t-2!#k{<7div_mod!#\x73no!#lA=mul!sC=div!sC<=mod_pos_bou!#dP=:comparison!#`s=!sL/2!ywd9LiaTuning9zify_done!#]'D7!#qT;6!#v6$!#hBE8!#erH5!#ai8eq_ind_r!sD23Nat!#{a$!t&&!{S%4List:!ti%_a!{sE1!}oh>!}o'!xf%!#3ia!#p<29zb_!uH%!v@86!v@%!~4e!#?=%Formats9!#52'!#apd;!t$%Model4parg!#yxa!s{:!x;a1U;F_vsn!wB%<fmt_!#76'!y;c!$,w$:ro!sy&b!#hbA7!#k5%!x_87iff_sy!#v/34Znat5Nat2Z7inj!sf%!t5@9and_morph!#kWBeq!su$!t@'5!t?$8PeanoNa!}C,!t`B!sIA8inj_succ!sJ>9i!#w;&!u$69SatDivModCZ_mod!sP&!s,&!#6fG3!#x:75False00!wU89!sC$!}9d!#C4->!#JE$!#`=$!yC-!#5:,7!sI%b!#7F;4andb!#:d<le!sC?tb!#o4?3!#8DE6!sJF!sn7!#{`:2!#9<C5Psatz!tG8!sO82!tLN!#yyE4!xmb!#qv17args_o!#bhb!#cc0Cp!s4/!#F9e!#7037IN!#f`d!#kD'7got_ssp!$3vo1!tji9ssp_guar!#E885proj1!sA=2!#MHu2!#MHjB!y7&cannot_open!#MNlA!#MN$!t&k!#@J5?!t-o!|R3I!|R1!t5-!x@v3!x@kA!t}&read_error!x?m@!x?%!t%j!x>6>!t,n!x=3H!x=1!t4,!x<v4!szv5!y8k>!ux&too_big!y5m=!y5%!s~g!y26;!t&-!#Jsv4!#@VE5!zPpE!zP1!uRl!yQ46!szv7!v%b!#oJCstmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Ltac ienter := lazymatch goal with |- Monad.implM _ _ _ _ _ => unfold Monad.implM; apply impl_from_evt | |- ITree.impl _ _ _ _ _ => apply impl_from_evt | _ => idtac end.
Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
               lazymatch goal with |- ITree.impl _ _ (?c ?s) (epost (fun p => ?Q (fst p) (snd p))) ?ms => change (Monad.implM usegs c s Q ms) | _ => idtac end.

Section StderrSinkProofs.
  Context {St : Type}.
  Variable B : Z.
  Let SINK := SINK_stderr (St:=St) B.

  Lemma stderr_sink_frame : sink_frame_stmt RSTDERR B 80 SINK.
  Proof using .
    ltac2:(KReplay.run1z (kr_t_F_fprintf ()) [] "#$Zfp%1p%2p%3p'2g0000S10g000PS11g0010S12Q12O2S13O!s8$NS14g0021S15g002OS16Q!s%1g0034S17O1O1O1S18!s,%9!s,%:O1S1;g003YQ14Q15Q!sG'<O1pB1!tS$=Q1=Q11Q10Q12O1p,2StO2S1>!s;3p,4SINKf3f0O2g004;S1?f5f4f3O3g005HS1@g006US1Af5f4!s<$7bS1BQ13Q13g008CS1Cg008]S1Dg0099Q!ul$f0O3S1Eg009VS1F!uV/:4S1GQ!s%&!up+GQ!s;9!v$&!s$AS1HO2Q!tO$:YS1IQ1HQ!tC-!s{'G!sx,S1J!sg1KO2S1Lg00;6S1M!u;/NO2O2i202ivpB0120S1Of7O3Q!u}'Q1CQ1DQ1Ep,1B!tV$Q1Ip,1B!tR1!tU+!xK+P!tM,QO2S1RQ!t;%!t5'Sf8O3!wl'7f5O2!xR%!s+;f0!xN86g00;SS1T!sD0f1f0O4!xg$<3S1UQ1;!s%$!s//0Q1<O1S1VQ1V!s7$VQ1Vg00<MS1Wg00<hS1XQ1Af;Q1Hg00>7S1Yf3Q1R!ux&g00?HS1Z!vn$M!tN0Q!t^36f5O4O3S1[O2S1\O2!va5!y526!yD4PO1!s$?S1]!s{%Q!s~'!x{&^f2!s8$G!s%y!z&&S1_!tl?!s$=S1`f1O;O4Q!w=$@YS1aQ12g00A3S1bg00AQS1cQ1:f3O2S1d!uC$9O1S1e!xP$B;S1fO3S1gQ1WQ!sc$Q1bQ!sO&8O1S1hO2Q!sJ%i!sJ$!xF%!x3&BYS1jg00C9S1kg00DGS1lg00EUS1mQ!s%~!s%~!s%Yg00F4!wxE!s$~!s$FS1ng00FSS1oQ1<g00G0S1pQ1[O1f0O3!y%$H=S1qQ1kO1O3!yo$!y,'IQ1\Q1ZQ1<f0O2S1rO2Q1QO3!z:%H]S1sQ1Rg00I9Q1^!yW$_O1S1tO2S1uO2S1v!#71$IV!#5g$S1wO2S1xO2!s$'i214restpB0121O2i224tail!s6$!sF$34mode!s6$3O2i245flags!s7$4Q1?f9f8!#7'$@Q1Af9f8!#77+Of;!s3,Sf<!#6B+;!#3{37f6O4!#6V<f0!#5j3!#5b/!|8,=Q1HQ!#5S0Q!#5NH8f7!#5N$yO2S1z!#5N&!#4X+^f2Q!~_-Q!}{&!}]-=!sR%jQ1kQ1lQ1nQ!xg$Q1pQ1y!xb'Q!x]<zQ!xS-!wm-!we'!w]'!wU'!v/H>!v/&4!v/T9f8!v/%{O2S1|!v/F!#4~'cQ1:f4O2S1}Q1e!#5$%!sI1}Q!#5A'!t{-!v_>{!v_E|!v_PQ1?f=f<!zd%!z}$=f<!z}/?!z}/@!z},?!vI4;f:O4S1~!{$G!wn:@!wn&6!wnE~O3S20O2S!uJ$!w[Q6O2S22!w[:22!w[7@!w[=20!w[D21!w[J!v;?A!v;&7!{'T<f;!{'$23O2S24!vN73!vN?7O2S25!vN;5!vN7A!vN>3!vNE4!vNHQ1?fAf@!zb%!z{$Af@!z{/C!z{/D!z{,C!vA4?f>O4S26!z{A!w]7C!w]&9!w]T>f=!w]%!v~$8!w]75!w]?9O2S29!w];9!w]7C!w]>7!w]E8!w]B!v=6D!v=&:!v=D26O3S2:O2S2;!v&76Q1`f2!v&:!s]$<!v&;<!v&7D!v&>:!v&E;!v&@Q1?fEfD!z@%!zY$EfD!zY/G!zY/H!zY,G!y=4CfB!#>UB!w6-F!w6&<!zMTAf@!zM%=O2S2>!wI78Q1`f4!wI:<O2S2?!wI;?!wI7F!wI>=!wIE>!wI:!t/,G!v+&=!v+TBfA!v+%@O2S2A!v+79Q1`f5!v+:!vc$B!v+;B!v+7G!v+>@O1f1!v+AA!#GO%1!uy%!v31Q1?fIfH!z5%!zN$IfH!zN/K!zN/L!zN,K!v84GfF!zNC!uE$!#XH$Yf?!wBTDfCO4O3!|\$!w<4;Q1`f7!w<:!ws$C!w<;C!w<7J!w<=!tvCEfD!y:%DO1f4!#Bu@!uo$2DO2!wl&4!wl9!uH4AO2S2E!uH;E!uH7K!uH]FfE!uH%FO1f5!uHGF!uH+5!uH5Q1?fMfL!ys%!z4$MfL!z4/O!z4/P!z4,O!th4KfJ!z4C!vW1CO!#Ch:!sF%!wQ$!v[5N!v[]IfH!v[%GO1f8!v[GG!v[+8!v[7!u&4E!u&9O!u&]JfI!u&%HO1f9!u&GH!u&+9!u&3Q1?fQfP!xD%!x]$QfP!x]/S!x]/T!x],S!tf4OfN!x]QG!v99R!v9]MfL!v9%IO1f<!v9GI!v9+<!v95!t`'S!t`]NfM!t`%JO1f=!t`GJ!t`+=!t`1Q1?fUfT!wX%!wq$UfT!wq/W!wq/X!wq,W!td4SfR!#8^GU!uo]PfOO4O3O1f?!ulF!stCQfP!#9U$!v9&@!v93!sxTRfQ!sx0A!sx/Q1?fYfX!vp%!w1$YfX!w1/[!w1/\!w1,[!t64WfV!{|I!u/KTfS!u/0C!u/1WQ1vQ1wQ1?f]f\!tw%!u8$]f\!u8/_!u8/`!u8,_!t?4[fZ!u8C!t@'`f_f^!t@+`!t3/Ofb!t@/cO3g00JhS2K!#mP6!#SV9f!#^d[bfa!}>%LO2S2M!#^dVf!#Cr=L!#FxDM!#^dQ!#c2$fYQ!v@0!v7:e!v7&\!v7Taf`!v7%NO2S2O!#Z7S\O2S2P!#@{:P!#8/6e!vg>N!vgEO!vgPfU!v_$!vV:d!vV&[!vVT`f_!vV%QO2S2R!vV7W!vV?[O2S2S!vV;S!vV7d!vV>Q!vVER!vVHfQ!vN-!tH'c!vE&Z!vET_f^!vE%TO2S2U!vE7VQ1`fR!vE:ZO2S2V!vE;V!vE7c!vE>T!vEEU!vE@fMg00KBS2!t<'b!v9&Y!v9T^f]!v9%XO2S2Y!v97UQ1`fQO;S2Z!v<8YO2S2[!v<,S2\!v?1[!v?,S2]!vB,b!vB>XO1fM!vB1S2^O4S2_!vH1Y!#9x%MO!#9x&S2`!vR$S2aO2S2bO2S2cO2g00K]S2d!{'$fc!vR%2ZfIf3f2g00M7S2e!}B&K!#~I$N[S2fg00O;S2gQ2ZO1O1S2hf1g00PMQ1^Q1tO2S2iQ1sQ1fQ1^O!$%p$f!s?$!s<'u!#:V0S2j!sK'^O2S2kg00Q5S2lg00QQ!s|%f1O3pB0000i252Ha!xf$5S2mQ2kQ2l!sf'!t$/!sF$nQ1qg00R5S2oO1Q10Q2oO1g00RaS2p!xf$g00S?S2q!s3+]S2rg00TAS2s!s;'TlS2tg00UKS2uQ2ug00UkS2vg00VKS2w!#}O$W6S2x!wO$HO2S2yg00WYS2zQ2yO4g00X@S2{O7g00X`Q!t'&Q2vO2S2|g00YBf0!wA$Z4S2}g00ZNS2~g00ZnS30O2Q1aQ!s6$[Nf0f2O2Q30O3dg00\:!tD$ff!|I$S31i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!v^$H!u,$f0i297__arith!sD$9i2:7__sat33!s7$:i2;!s7&4!s7$;g00\YS3!$/M%!y_$f!#|vU!s%~!s%~!s%~!s%~!s%NnO1!s$~!s$~!s$~!s$@S33O1S34O2S35Q1L!#5\%L!s1$S36g00]DS37!}k$!sB%!}-$<1xpB012<!s9%!#3[$]iQ1Df1f0O2O1i2=1y!sJ$=!sP%S38Q!t2$g00^GS3!$<Y%!s%1I!t-$!t%'!s19I!sS&2}!tE%^m!tP+_PQ1I!tP&4O2i2>1m!s]$>i2?1n!s1$?S3:!#3I$!sh%Q1HO2Q34Q1Kg00`4S3;g00`YS3<!tg,2fQ2f!t_:3<!so&2ff0O!#A@&<S3=Q33Q1K!t5'KO2O<S3>OB!w#%!s>'LO2O<Q2iQ2jQ2mQ2nQ1qQ!#8S-Q!#8N%Q!#8I%Q2r!#7:+tQ2u!s%$vQ!#8'&a8S3?!t_$yQ!#84%KO2S3@O3S3AQ2zQ3AO4Q2{O7Q2|Q31!#6z$!#6n$!#6e%36f0!#6R$!#6G$!#6<$O4!#66,hO!u3%eQ!#6M%fQ34!#<5+!tA$BQ!yR3!yM,38!sN$f!u~'fO2S3C!wP%Q3>!v2n!u|'!t0$D!uw$@!uwDB!uw>f!ut$eO9O:Q2WQ2\Q2cfE!s1$]Q2bfA!s1$_Q2aQ!#@E,p,1BQ2^f=f3f2Q2e!#H`&Q!s?%fQ2gQ2^!}M%Ef0!uu12!ux3g00a[Q12f1O2S3F!y3Kb!}-%7O2S3G!v%$G!v%Bi2@4__x1!x$$@!x9%f0f0O2pB112@f0p,1BO1!vL5!y/'I!uW'1nO1S3HO2S3IQ1R!yC&R!s1%!y@@!sV$Q!#3;^3:p,1B!tX%}Q12!u'$2Q3HQ1QQ3;Q!~ML=Q1nQ1Q!zu'Q!~5%JOB!u@%!s>'R!~55!x24Q!w~JQ!~-%3G!{0'QO2S3KO3S3L!x2$L!x2B!x&/Q1If0!si&MQ3M!x6E!~U'!v[$3EO!uT%!~V/H!~V,!s~$N!~VG3C!wD'J!~Ko!~@&K!~@DN!~@@3E!~@/`Q1xf9Q2!#^^%f5f4O!s$6i2A2D!#8O$Ai2B2D!|D%Bi2C2WM!s2$Ci2D2MU!s2$Di2E3BLO!s3$Ei2F3BHI!s3$F!#:d$n200100001012!s/$00i2G1H!sK$Gi2H3LEN!s3$H!sX=!sS'I3BUF!s3$!#;k%n211!sS;J3FL!yN%J!t$+!sS<K4FL3!un%K!sTEL2FC!s2$L!tUC!s+$1!sx712<!sL12!sLH3!sLH4!sLCi2M2!$D/%Mi2N3buf!s3$N!s_%i2O1pi2P1li2Q1s!wZ$12O!sn'P12Qi2R3st!su%Ri2S2m'!s2$S!s+$>i2T1W!s1$Tg00b\Q1>Q1H!#8~'4SINKO5eo").
Qed.

  Lemma stderr_sink_flags : sink_flags_stmt RSTDERR SINK.
  Proof using B.
    unfold sink_flags_stmt. intros m [buf st] (flags & mode & tail & rest & FC & FL32 & _).
    exists (Z_to_bv 8 (bv_unsigned flags)). split; [eapply file_cells_flags_byte; exact FC|].
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 (bv_unsigned flags)) with ((bv_unsigned flags) mod 2^8).
    rewrite <- land_mod_low by lia. exact FL32.
  Qed.
End StderrSinkProofs.

Lemma flags40_8 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma flags40_32 : forall f, Z.land f 40 = 0 -> Z.land f 32 = 0.
Proof. intros f. apply land_sub_mask. reflexivity. Qed.
Lemma sflags_noerr_8 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 ->
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 8 = 0.
Proof.
  intros flags H. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 8) with 8.
  rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply flags40_8. exact H.
Qed.
Lemma sflags_noerr_32 : forall (flags : word),
  Z.land (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583) 32 = 0.
Proof.
  intros flags. rewrite <- Z.land_assoc. change (Z.land 18446744073709551583 32) with 0. apply Z.land_0_r.
Qed.
Lemma sflags_olderr0 : forall (flags : word), Z.land (bv_unsigned flags) 40 = 0 -> Z.land (bv_unsigned (sx32 flags)) 32 = 0.
Proof. intros flags H. rewrite land_low7, sx32_mod128, <- land_low7 by lia. apply flags40_32. exact H. Qed.
Lemma sflags_final_40 : forall (flags2 : word), Z.land (bv_unsigned flags2) 32 = 0 -> Z.land (bv_unsigned flags2) 8 = 0 ->
  Z.land (Z.lor (bv_unsigned (sx32 flags2)) 0) 40 = 0.
Proof.
  intros flags2 H32 H8. rewrite Z.lor_0_r. rewrite land_low7, sx32_mod128, <- land_low7 by lia.
  replace 40 with (Z.lor 32 8) by reflexivity. rewrite Z.land_lor_distr_r, H32, H8. reflexivity.
Qed.

Section Stderr.
  Context {St : Type}.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.

  Definition vfprintf_stderr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : mem) : St -> machine_state -> Prop :=
    fun st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary.

  Definition vfprintf_stderr_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A VA : Z) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      stderr_wfile m ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok RSTDERR (q - 352) 80 m lo q (q - VF_FRAME) slots args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk usegs m lo q -> (lo <= q - VF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      Monad.implM usegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x2a450) fc None m (seg_rom usegs)).

  Theorem vfprintf_stderr_proof : vfprintf_stderr_stmt.
  Proof using FLS FWE.
    unfold vfprintf_stderr_stmt. intros until canary. cbv zeta.
    intros -> -> -> SF BY HF P1 VAA AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    unfold VF_FRAME, VF_DEPTH, PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.

    apply (printf_model_outs usegs OUT_stderr (OUTFP_stderr (St:=St)) fmt args ps r (fun _ => FLUSH_stderr) _ _ _ PP).
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 368%nat ST.

    apply (rw_cells_split_CB usegs _ _ [] 368 junk [] [8; 8; 248; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 12 zs. do 14 zs.

    pose proof printf_core1_proof as PC1. unfold printf_core1_stmt in PC1.
    eapply evt_cut.
    { eapply PC1; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength;
        [ exact BY | exact HF | exact P1 | reflexivity | exact ST | lia | lia | lia
        | unfold ssp_cells, got_ssp, ssp_guard; split; [exact SSP1 | exact SSP2] | assumption | unfold fmt_ok; left; lia | lia | lia ]. }
    cbv beta. intros ms' P. clear PC1. unfold printf_core1_post in P.
    destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MUc & WMc & MIc & STc & SSPc).
    rewrite !unsigned_lit in MUc, STc by lia.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSPc as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. if_lit. zs. zs. if_lit. zs. zs. zs. zs. zs. zs. if_lit.
    do 10 zs.
    pose proof towrite_proof as TW. unfold towrite_stmt in TW.
    eapply evt_cut.
    { eapply TW; clear TW; rewrite ?unsigned_lit by lia; [ exact FC | | lia | lia | lia | assumption ].
      rewrite unsigned_lit; [apply sflags_noerr_8; exact FL40|].
      pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    cbv beta. intros ms' P. clear TW.
    destruct P as (x5' & x6' & x7' & c1 & c2 & c3 & c4 & c5 & c6 & c7 & x28' & x29' & x30' & x31' & mode' & m'' & -> & MUc & WMc & MIt & FCt).
    rewrite !unsigned_lit in MUc, FCt by lia. clear FC.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m'' MUc WMc; clear MUc WMc; try clear MIc end.
    fix_ret.
    zs. if_lit. do 6 zs.
    set (B := bv_unsigned sp + -352) in *.

    match goal with H : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _ |- _ => rename H into FRv end.
    apply (rw_cells_split_CB usegs _ _ [_; _] 248 _ _ [80; 168]%nat) in FRv; [|reflexivity]. cbn [app mk_CB_cells] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [APC FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [AP2 FRv]. cbn [cells_size csize Nat.add app] in FRv.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRv. destruct FRv as [BUFc FRv]. cbn [cells_size csize Nat.add app] in FRv.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8)%Z with B in BUFc by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 80)%Z with (bv_unsigned sp + -272)%Z in FRv by lia.
    replace (bv_unsigned sp + -368 + Z.of_nat 8)%Z with (bv_unsigned sp + -360)%Z in AP2 by lia.
    match type of BUFc with rw_cells _ _ _ [CB 80 ?b] => set (jb := b) in BUFc end. clearbody jb.
    match type of FRv with rw_cells _ _ _ (CB 168 ?b :: _) => set (jn := b) in FRv end. clearbody jn.
    pose proof (rw_CB_length _ _ _ _ BUFc) as LJB.
    replace (Z_to_bv 64 VA) with (Z_to_bv 64 (VA + 8 * 0)) in APC by (f_equal; lia).

    ileave.
    pose proof (printf_core_proof (list Z * St) RSTDERR B 80 (SINK_stderr B) TOPOK_none OUT_stderr (OUTFP_stderr (St:=St))
                  (stderr_sink_frame B) (stderr_sink_flags B) (topok_none) (FWE St B)) as PC2.
    unfold printf_core_stmt in PC2.
    assert (FR3 : 0 <= Z.land (bv_unsigned (sx32 flags)) 18446744073709551583 < 2^64).
    { pose proof (Z_land_range (bv_unsigned (sx32 flags)) 18446744073709551583). pose proof (bv_unsigned_in_range 64 (sx32 flags)) as R3.
      unfold bv_modulus in R3. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R3. lia. }
    eapply implM_bind.
    { eapply PC2 with (i := 0%Z) (slots := slots) (lo := lo) (VA := VA) (canary := canary) (args := args) (fmt := fmt);
        clear PC2; rewrite ?unsigned_lit by lia; unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT, TOPOK_none, zlength.
      all: try lia. all: try (unfold fmt_ok; left; lia). all: try exact I.
      - unfold SINK_stderr. cbn [fst].
        exists (Z_to_bv 64 (Z.land (bv_unsigned (sx32 flags)) 18446744073709551583)), mode', tail, jb.
        change (zlength (@nil Z)) with 0. rewrite Z.add_0_r. cbn [zb map app].
        split; [exact FCt|]. rewrite unsigned_lit by lia.
        split; [apply sflags_noerr_32|]. split; [apply sflags_noerr_8; exact FL40|]. split; [exact BUFc|].
        unfold zlength. rewrite LJB. unfold GLOBALS_TOP. subst B. lia.
      - exact BY.
      - exact HF.
      - reflexivity.
      - exact APC.
      - exact VAA.
      - cbn [skipn Z.to_nat]. eapply args_ok_vf; [exact AOK | lia | exact MU1].
      - rewrite FPC. apply Forall_nil.
      - exact STc.
      - split; [exact SSP1 | exact SSP2].
      - assumption.
      - exact FRM. }
    cbv beta. intros r' [buf3 st3] ms' P. clear PC2 MU1.
    unfold printf_core_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & apv & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SNK3 & SSP3 & APC3 & Hr).
    unfold SR in MUc. cbn [app] in MUc.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc end.
    ienter. fix_ret.
    pose proof SNK3 as SNK3'. destruct SNK3' as (flags2 & mode2 & tail2 & rest2 & FC3 & FL32 & FL8 & BUF3 & LEN3 & BHI3 & BLO3). cbn [fst] in FC3, BUF3, LEN3.
    unfold file_cells in FC3.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    ileave. unfold FLUSH_stderr, Monad.implM. cbv beta iota.
    pose proof (FLS St B) as FL. unfold stdio_write_flush_stmt in FL.
    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368)%Z |- _ => destruct (stk_split _ _ _ (bv_unsigned sp + -368 - 1024) _ H ltac:(lia)) as [ST4a ST4b]; clear H end.
    eapply impl_ebind.
    { unfold Monad.implM in FL.
      eapply FL with (lo := bv_unsigned sp + -368 - 1024) (canary := canary); clear FL; rewrite ?unsigned_lit by lia; unfold OUT_DEPTH, GLOBALS_TOP.
      all: try lia. all: try (unfold fmt_ok; left; lia).
      - exact SNK3.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact ST4b.
      - split; [exact SSP1 | exact SSP2].
      - assumption. }
    cbv beta. intros [[] st4] ms' P.
    unfold stdio_write_flush_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (z5 & z6 & z7 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & z28 & z29 & z30 & z31 & m4 & -> & MUc & WMc & MI4 & ST4b' & SNK4 & SSP4).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m4 MUc WMc; clear MUc WMc end.
    apply impl_ret_intro. cbn [snd]. fix_ret.
    cbn [fst snd] in SNK4 |- *. clear SNK3 FL.
    destruct SNK4 as (flags4 & mode4 & tail4 & rest4 & FC4 & FL32' & FL8' & BUF4 & LEN4 & _ & _). cbn [fst snd] in FC4, BUF4, LEN4.
    unfold file_cells in FC4. change (zlength (@nil Z)) with 0 in FC4. rewrite Z.add_0_r in FC4.
    clear SSP1 SSP2. destruct SSP4 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    do 9 zs.

    zs. zs. zs. zs. zs. zs. zs. zs. if_lit.

    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 9 zs.

    match goal with H : stk _ ?mm lo (bv_unsigned sp + -368 - 1024)%Z, H' : stk _ ?mm (bv_unsigned sp + -368 - 1024)%Z _ |- _ =>
      pose proof (stk_merge _ _ _ _ _ H H' ltac:(lia)) as ST5; clear H H' end.
    pose proof (rw_CB_length _ _ _ _ BUF4) as LB4.
    lazymatch goal with A1 : rw_cells _ ?mm (bv_unsigned sp + -368)%Z _, A2 : rw_cells _ ?mm (bv_unsigned sp + -360)%Z _,
                        BU : rw_cells _ ?mm B [CB 80 ?bb], FR : rw_cells _ ?mm (bv_unsigned sp + -272)%Z ?rest |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -368) ([C8 apv] ++ [C8 (Z_to_bv 64 VA)] ++ [CB 80 bb] ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact A1|];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact A2 | lia] |];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact BU | subst B; lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact FR | lia]
      | clear A1 A2 BU FR ] end.
    cbn [app] in FALL.
    release_frame FALL ST5 (bv_unsigned sp).
    apply evt_done. subst QQ. cbn [epost fst snd]. unfold vfprintf_stderr_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST5|].
    split.
    { exists (Z_to_bv 64 (Z.lor (bv_unsigned (sx32 flags4)) (Z.land (bv_unsigned (sx32 flags)) 32))), mode4, 0, 0, tail4.
      split; [unfold file_cells; exact FC4|]. split; [| split; [left; reflexivity| lia]].
      rewrite (sflags_olderr0 flags FL40). rewrite unsigned_lit; [apply sflags_final_40; [exact FL32' | exact FL8']|].
      rewrite Z.lor_0_r. pose proof (bv_unsigned_in_range 64 (sx32 flags4)) as R4. unfold bv_modulus in R4. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R4. lia. }
    split; [exact SSP1 | exact SSP2].
  Qed.

  Definition fprintf_gen_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (A : Z) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
      stderr_wfile m ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      args_ok RSTDERR (q - 80 - 352) 80 m lo q (q - 80 - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
      printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
      stk usegs m lo q -> (lo <= q - FPRINTF_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> (A + zlength fmt <= STATIC_SPLIT) ->
      Monad.implM usegs (outsk OUT_stderr ps (FLUSH_stderr (St:=St))) ([], st)
        (fun _ bs ms' => vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (snd bs) ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x29cb0) fc None m (seg_rom usegs)).

  Theorem fprintf_gen_proof : fprintf_gen_stmt.
  Proof using FLS FWE.
    unfold fprintf_gen_stmt. intros until canary. cbv zeta.
    intros -> -> SF BY HF P1 AOK PP FPC ST LO GLO QHI SSP MI FRM HA0 HA.
    unfold FPRINTF_DEPTH, VF_FRAME, GLOBALS_TOP, STATIC_SPLIT in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length fmt) as LZB. rewrite LZB in AB. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    pose proof (munch_refl [(lo, bv_unsigned sp)]%Z m) as MU1.
    destruct SF as (flags & mode & e & wend & tail & FC & FL40). unfold file_cells in FC.
    match goal with |- Monad.implM _ _ _ ?Q _ => set (QQ := Q) end.
    ienter.
    carve_frame 80%nat ST.
    do 17 zs.
    apply (proj1 (rw_cells_app usegs _ _ [_;_;_;_] _)) in FR. destruct FR as [FR VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp + -80 + Z.of_nat 32)%Z with (bv_unsigned sp + -48)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a2; a3; a4; a5; a6; a7]) in VAA.

    ileave.
    pose proof vfprintf_stderr_proof as VF. unfold vfprintf_stderr_stmt in VF. cbv zeta in VF.
    eapply implM_post_evt.
    { eapply VF with (A := A) (VA := bv_unsigned sp + -48) (fmt := fmt) (slots := [a2; a3; a4; a5; a6; a7]) (args := args) (lo := lo) (canary := canary);
        clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
      all: try reflexivity. all: try lia. all: try (unfold fmt_ok; left; lia).
      - exists flags, mode, e, wend, tail. split; [unfold file_cells; exact FC | exact FL40].
      - exact BY.
      - exact HF.
      - exact P1.
      - exact VAA.
      - eapply args_ok_vf; [| | exact MU]; [|lia].
        replace (bv_unsigned sp + -80 - 352)%Z with (bv_unsigned sp - 80 - 352)%Z by lia.
        replace (bv_unsigned sp + -80 - 368)%Z with (bv_unsigned sp - 80 - 368)%Z by lia. exact AOK.
      - exact PP.
      - exact FPC.
      - exact ST.
      - split; [exact SSP1 | exact SSP2].
      - exact MI.
      - exact FRM. }
    cbv beta. intros [] [b4 st4] ms' P. clear VF MU1. cbn [snd] in P.
    unfold vfprintf_stderr_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.

    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    zs. zs. zs. zs.
    lazymatch goal with FR : rw_cells _ ?mm (bv_unsigned sp + -80)%Z ?hd, VAC : rw_cells _ ?mm (bv_unsigned sp + -48)%Z ?rest |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -80) (hd ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact FR|]; cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact VAC | lia]
      | clear FR VAC ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    apply evt_done. subst QQ. cbn [fst snd]. unfold vfprintf_stderr_post. repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [exact ST3|]. split; [exact SF3|]. split; [exact SSP1 | exact SSP2].
  Qed.
End Stderr.

Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma vf_to_diag_post : forall St ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m (st st' : St) ms,
  vfprintf_stderr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st' ms -> st' = st ->
  fprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms.
Proof.
  intros until ms. intros (x5 & x6 & x7 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x28 & x29 & x30 & x31 & Ft & fc' & m' & E & MU & WM & MI & FRM & FOK & ST & SF & SSP) Est.
  exists x5, x6, x7, a0, a1, a2, a3, a4, a5, a6, a7, x28, x29, x30, x31, Ft, fc', m'.
  apply stderr_wfile0_wfile in SF. repeat (split; [assumption|]). exact Est.
Qed.

Theorem fprintf_diag_proof : forall St : Type, @fprintf_diag_stmt St.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_fprintf ()) [] "#+V~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p200g00d:S10g001NS11g0021S12g002OS13Q!s%1g0034S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g00eNQ!tt$:4S1<!tk$!tc&=O1Q1;O2Q11Q12Q!td%>!s;$g003Y!s>'!u-$?O1S1@O1pB1000fSg0010S1A!sS%f:g00g`g00iIf5O1g00@YS1BQ1;fNg00jaS1CQ1:g009VS1D!vH-<!s%'!s85!s;2!u,&EO1S1FO1S1G!s7%HO1!s$9S1IO2O3g00kGS1JfYf7fNfMf5g00AQS1KQ1:fWO2O6g00lcg006US1Lf8f6Q!sC%XO2O4g008]S1Mf7g00mnS1N!sD&YO2S1Og00nKO2O2Q1Mg00IVS1Pf8O2g00H]S1Q!sS&[O2S1Rg00I9S1SQ!uz&!uJ&T!s6$<!s%1!sB&U!uC'VO1S1WO2S1X!t+$okf<f9O2g011;Q1Lf=!s2$2Hf?O1g013QS1YQ1:f_!sU$<MS1Z!tr%B;S1[!tf&_O2S1\O2Q1QQ1\g014DQ!zU%]O2!s_$00S1^Q1^Q1A!tW%_g007bS1`!s;'!s-,Mg00?HS1aQ1Af0!t^$4mS1bO2i201ppB0120S1cf0O3S1dg016GS1eg000PS1f!so'feO2S1gQ1Lg00UKS1hg017US1iQ1gg018hS1jfeO1Q1hf1g01:ES1kfeO1O5g00;SS1l!sr,g00H=S1m!s5%AO4Q1hQ!t;-fO2S1ng01;_S1og01<fS1pfhfffefdfcf_f^fUfTfSfRfQfPfO!y]$LfGfCfBfEg0099S1q!sw+hf1O3f0OGi213ms'!um$1i222bs!s2$2pB0000g01>DS1rg01?OS1sfcfbfaf`!t?$]f\f[fZfYfXfWfV!tO8KfJfIfHfGfFfEOOfDQ!|u$Q!|p03!|[-<!},:=O1S1tO1S1u!|\;!s$$2S1vfCg01@ZS1wQ1;O1S1xfBg01A<S1yQ1LO1O7O7S1zg01BQg01ChS1{!x9$1E6S1|!sJ$!wF$h!wA%}g01FEf!wW+Q!x]$GSffQ!w{'2O3!sD'g01HifgQ1Tf0!sF'O4i233buf!v|$3fBO6Q1}Q!x;$J>S1~!x;MfDg00X@S20Q1qQ1h!x;+I!x4%!{%%!t+$~fg!sz&b!wv$!wf7FfBfAfDfCg00;6S2!zp$gf0O3!t,&!s2$OH!s}'rQ1s!sy&!xwZOOfEQ1vfDQ1xfCQ!wZ+S22g01KbQ1Lfff2!vy+BffQ1oQ!vBQQ20f1!v3,i242!{M&4Q22!}I$M=Q!xe$Q!x`&g01NNS23!xh%Q1nO2S24O1S25Q1iQ1nQ1jff!~1%2Q1k!s2%!}},!x{,BO4O6S26Q25!u0$Zg01O_S27!t%'!~9,hO2S28O2S29Q29!sT$pfjfhfg!ub$af`!vq8IfEfDfGQ!~2-j!wv%!t'/jO2S2:f1O3!~L%!y7/S2;!v?$4Q23Q29p-0f1g00Q5S2<Q1Bfi!t&/i!t&5iO2S2=!y2$3fEO3i251ri261qn10112500020010126O2!tH-5Q27Q24Q24!xDX!te/h!te&28!uZ%S2>!{n3O2Q!ym$Pl!xX${!x['Q25!s%$3!wY5gO2S2?O2S2@p-0f0Q!v/%h!tH:!ux%DO3!un5!uf'6!ui1!#7`MQ!uH$G!uH7RF!|41O4f0O:!uK&2@!z7%Q!z2+2=O2S2AQ2A!tR&kfi!y}&bfa!}p8JfFfEfH!un/k!xw5kO2S2B!wG'C!y~5D!y~-A!y~$!vp&j!z}72:!vp&F!vp7O2!uH-:O2S2EQ2E!y_&lfj!uJ&cfb!#4<7KfGfFfIfH!y_2l!uM5lO2S2F!|J+!yk0S2Gf2f1O4!#EC$pB1121f0!w9,29Q2;g01SfS2HQ29O!ux&<O2!sH'AQ2DQ2HQ2AO1f1!sC$!s>$EQ2G!s>$EO1f2O4f0!uh-BO2S2IQ2I!x2&mfk!uj&dfc!#7$7LfHfGfJ!uc/m!uc5mO2S2J!#3/:K!t^$IO1f3!tv$g01U7S2L!tg-JO2S2MQ2M!wQ&ofmfl!tk$ffe!#8m7NfJfIfLfK!wQ2o!tl5oO2S2N!wQ9!ti$MO1f5O4ei272H!#3r$7i282H!sK%8!z?$2n210100!y`%!s/$00i292H0!sL$9!s}%Q29!|@+!x?-IQ2Kg01USS2OQ2If1O2!xA$1BfkQ2CfGO3!zZ0FO2S2PQ2P!v/&n!v,&i!~V$!#;t6MfIfHfKfJ!v/2n!v/5nO2S2Q!v/;OQ2Pf2O!z_8h!wt%!~{4NO2S2RQ2R!yo&qfofn!x2$hfg!#=y7PfLfKfN!tx/q!tx5qO2S2S!yo;T!t{$RQ1l!tS%!|c%S2U!v{,o!y272NQ2U!sy$K!w=1!tH-pO2S2VO2S2WQ2W!wL&rfp!uO&ifh!#@J7QfMfLfOfN!wL2r!uR5rO2S2X!#3$:Y!uR$W!uR'Vf3f2O4!w\5!s+$0f0Q2F!}H0!z:-RQ!vH4Q20!vI%Z!vIFZ!vI12WQ!tl4Q20!tm9f0!vp,!yL4XO2S2[Q2[!yL&tfrfq!w%$kfj!#DM7SfOfNfQ!tx/t!vx5tO2S2\!yL9!u/$[!u/'X!wm$!#Bb+r!yY%O4S2]!v8,r!x872XQ2]!t0$N!v8$!uP/!tZ-sO2S2^O2S2_Q2_!u_&ufs!ua&lfk!#G07TfPfOfR!tG/u!u_5uO2S2`!u_>_!u_'^!u_2s!yf&4S2a!w|%Q1Bfs!t>/s!u_'^Q2a!t0$OO3!x+-\O2S2bQ2b!|'&vft!uM&mfl!#IW7UfQfPfSfR!|'2v!uP5vO2S2c!#4Q=b!uP'\!uP2tf4f3O4!zK$!#;F2`O2S2dQ2d!wN&wfu!u'&nfm!#K\7VfRfQfT!t|/w!t|5wO2S2e!wN>d!t|'`!t|2uf5f4!t|&3!wK%v!v972c!sh'c!sh2vf6f5!sh$3O3fRO3g01Vd!uQMfSf6f5f1f0OJ!vI-eO2S2fQ2!#MR&yfwfv!sz$pfo!#EU'!sz/X!sr$VfU!xL2y!vN5yO2S2g!xL>f!ud'e!ud2wf7f6!vN&5O4e!sZ$7!s+$!#===!sF$9!t4-4i2:1b!s1$:!s]%i2;1li2<1sn20011!#D`%112;12<!ti%i2=1un0112=01010!sr%=!tF'!s]1=!sW$>1a!sK$>f0O1i2?1e!#Ek$?0102011112>!sG$5O:O9Q1}!wF%fg!w=&i!#O/%d!w,$!#Rz6HfDfCfFfE!w='hfi!#U$&Q1~!#OsLfFQ!#Tl$j!#W4$q!s2+f1OI!#>H6fk!tt&!#DvKfI!tt,m!xR%fm!#6r%!u$+!#@zO!u$$n!sq&n!#5+$S2h!u7+nQ2h!u85!s+$<f0fj!u8&!#IrUhfl!tE&l!#<=%!u9%f0i2@2H!#V+$@!z3/!yQ-0!yQB!z0%>O:Q1effQ1L!#[z$X=fff2O2fBQ1~ff!}:+]f\!#Y%7EfAf@fCfBOFS2iQ22O7S2jei2A1!#Z0$Ai2B2SZ!s2$Bi2C2p!#`O$CQ1_Q1dQ1zQ2j!vX+!v^'Cg01YTfdf=f<O3g01ZofdO1Q10Q1Jf0fC!wz$A!#eX%cO2S2kO6Q1efg!uA+\IS2lfgf1O2fC!#\ZQOF!#\7%e!#\9^OOfFQ1vfEQ1xfD!#\7-mO7i2D2DA!ud$Dfd!#4-&Q1Jg01]YS2nf0O1fD!t<$B!u_&dO2S2oO6f4g01^mS2pf1O!|<$ZQ!#mB$\!#cF$g01`BS2qO2S2rO3S2sg00<3S2t!t7$@O1S2uQ2u!#[A$aXS2vQ1LfF!t6&\O2S2wg00FSS2xQ1@g00G0S2yf2O1g00BYS2zQ1@!t;$?Q1[O2S2{f0O3S2|O3O4!t_$`Q1A!s%$ZQ1QQ1[f0O2Q1Qf0!#e4,9O1O1S2}O1S2~O2O2i2E1c!y8$ES30!#3/$!#k;$1bfS31g01cFS32g00:YS33Q33Q2wQ!#jN$2O2S34O2!t/$4O1O2S35O1!s5$6O1S36O2!sQ$@f0O2S37!#B5$1QQ34Q1SQ!#m]%GO1S38O2S39!sG$g008CS3:Q1MQ33Q35Q37O2fDO2Q1M!vQ&fO2S3;Q2w!#o/%Q1P!s3&!s$'i2F5slack!uT$FO2S3!#Su%!x%%]Q2rO3Q2tQ!wa'Q!w\%G!t1&]O2S3=Q!wW$Q2yf3O1Q!w5330f3!vQ'Q31Q32!u$$3Q3=!vB&3O2S3>!vB1?O1Q!v:$!v0/>Q!uu&Q!up,?!up%E!up/gO2S3@Q3=!up-!s3%!s$'!ug,AQ!#oZ-cQ2pf3O1O3f0!u{&_!u{;J!t<&`O2S3B!u{,6!u{96!u{9B!u{&6O2S3C!u{1D!u{7C!u{6D!u{%H!u{/jO2S3EQ3B!u{/B!u{5S3!u~$G!uX6K!sq&aO2S3H!uX,7!uX97!uX9H!uX&7O2S3I!uX1J!uX7I!uX6J!uX%I!uX/kO2S3KQ3H!uX/H!uX7L!xS57!xS&!uf/MQ2k!u\,9!u\99O3S3M!u_62k!u_&9O2S3N!u_1O!u_&S3P!ub0N!ub$S3Q!ue1O!ue%K!ue/mO2S3RQ2!um$S!uh+!s6%T!uk,S3U!uI,NQ2o!uI,:O1Q!#5}$2{f1O3S3VO3O4S3W!uY0:!x782o!uV&:O2S3X!uV1Y!x7'!#4z$!s:$Z!u],X!xA6YQ3ZO2fL!uZ/nO2S3[Q2o!xA-!s3%!uR'\!x95;!x9'!uh$PQ3;!uh,<!uh/3O3S3]!uh%^!uh0=O3S3_!z|7@!uk&=O2S3`!uk1a!xC+b!un&4O2S3c!un,`!xM&d!uq1aQ3cO2fO!uq/qO2Q3@O2S3e!{4,!s6$f!ut,g!u+0>O3S3h!u+6!sx%hO2S3i!u6&>O2S3j!u61k!w{15O2S3l!u3,j!w{6kQ3lO2fP!u0/rO2S3mQ3i!w{-!s3%!u'%n!wy5?!#6a&!uA'@O3S3o!wG7K!u7&AO2S3p!u71q!wG+r!u:&8O2S3s!u:,p!wG&t!u=1qQ3sO2fS!u=/uO2S3uQ3KO2S3v!u@,!s6$!#;~%S3x!w5<lO2S3y!t|&BO2S3z!t|1{!w51!tf$|O2S3}!t|'z!w86{Q3|O2fT!ty/vO2S3~Q3y!w8/y!tq&40!w65C!w6'!v{2[!t}&DO2S41!t}042!t}1;O2S43O2S4!#5f$Q!sa&EO2S45!w,%46!u21!v<-oO2S47Q45!t318!t+&<O2S49O2fW!u^/yO2S4:Q47O2S4;!ua+!s6%<!ud%=!t\0FO2S4!#>f$S4?!t\<pO2S4@Q4!#?\/!tY&=O2S4AO2fX!tY/zO2S4BQ4@!w9-!s3%S4C!w75G!w7'!tg'HO2S4D!tg&E!tg<sO2S4F!sZ&I!t:%!vL,G!tq&@O2S4HO2f[!tq/}O2S4IQ4!uz$J!tt,!s6$KO2S4Lg01ccS4M!t|-g01dDS4Ng01eQS4Og01f2S4Pg00ZnS4Qg01fQS4RQ4QQ!s+&!s%%RO8S4SQ4OQ4P!s:+!sI6T!sI-R!s%-!sI-U!sl1Q!sI4!si1!sF5S4V!sI'!tw6!sI&W!sI-!tW2!sI'Xg01g1S4YO2S4ZO!#?1,O1S4[Q2z!vX,!#y<$!s9AfJ!sF/2xQ1AQ4N!tV$X!v54!s/0!uj,!uA3!sF6!uA2!vR=Q!sf<!sF7Y!uw3\!uD$A!zQ$t!ug,O3S4]O3S4^!s8$!ud%O1S4_O3S4`O3S4aO3S4bO3g00\YS4c!$8e$N[S4dg00EUS4eQ!s%4g00F4S4f!ss%gO1S4h!$3}&S4iO1S4j!#M;,<Q1FO1S4kO1S4lO2S4m!{k&DQ1UO1S4nQ4mO2S4og00]DS4p!#Ov&MQ1Af0i2G1xpB012G!s9%Q1Ag00]iQ1M!#W]$O1i2H1y!sJ$!#VL$GS4qQ4jQ4ng00`4S4rg00`YS4s!t&'AQ4dQ4d!t0$!t''!s1,4sg00Z4S4t!sP%f0O1!#F7%GS4uQ4iQ4nQ!sD&nO2O<Q4m!s%$!s9%!uF$vO<g00PMS4w!v'$WO2S4x!#RB$Q1TO2S4y!uH$[!sB$!s?'XO2!#X6-S4z!sK'!sY${Q2<g00QQS4|!s}%f1O3!$:E$i2I2H!#`v$IS4}Q!sS$!sd'!s~/!sF$~Q!tg%!w\$50Q!t\+4l!t\+4m!t\251!s|&!tL%4l!tL,!tF&52!tF0!v&$53!tI054!tI&1DQ19O1S55O2S56!tQ,55!v/,!ya$!sH%7!t\38!t\055!t\59!t\0!sh0!sF$:!tY&38O2S5;!tQ,38!tQ+39!tF3<!tF038!tF5=!tF0!sh0!sF$>g01gRS5?!#@@2|O2S5!#F_&R!#9c15AO1S5B!#B>$5Cg01h3S5DQ1BQ1AQ36Q1[O3O1S5E!s9'!t''4I!sy&S!sy1O1S5FQ33g01hLS5GQ36g01hiS5HQ5F!t7$O2Q31!s3'S5IO2O!x>&S5Jg01iFS5K!sF%Q4tg01imS5Lg01jSS5MO2S5N!vg'6O2eS5OO3S5P!#C:%1[Q5I!w1%5I!t>&S5QQ2Lg01k9S5R!v@3~!#>T%AfT!uB3!tq&SeS5TQ5SQ1mg00R5S5UO1Q1^Q5UO1g00RaS5VQ1A!s3$S?S5W!s3+]S5Xg00TAS5Y!s;'TlS5Z!#h9$g00UkS5[g00VKS5\!#4;$W6S5]!~k'g00WYS5^g01lNS5_Q1AQ!sD%!}x$5`Q12Q4kO1O3S5aO4Q20O7g00X`Q!tA&Q5[O2S5bg00YBf0f2!vu$0ZNS5cQ4QO2S5dQ1BQ5cg00[Nf0f2O2Q4QO3dg00\:!t:$[f1O3O4S5ei2J4__ffpB212Ji2K8__varmap!s8$Ki2L5__wit!s5$LQ4of0i2M7__arith!s<$MQ4oe!s0$8!s+$9!s+$Ai2N7__sat12!s7$Ni2O!s7&3!s7$Oi2P!s7&4!s7$Pi2Q!s7&5!s7$Qi2R!s7&6!s7$Ri2S!s7&7!s7$Si2T!s7&!tK%Ti2U!s7&!tV%UO4S5fQ1MQ4dg01m1S5g!wU$[!{G%hQ4mO2eQ1MQ5hQ1b!s2&!y[$!sK$!s:&!#Bb/!#>x'4bQ4c!t'%Q4fO1!#5&%iQ53Q!#:L2!#:G+4q!sV+1[Q4rQ!#9sKuQ4f!sZ$t!x7%!#9V-vO<S5jQ4xQ4zQ4}Q4~Q50Q51Q52Q54Q56Q58Q59Q5:Q5;Q5<Q5=Q5>Q5CQ5JQ5PQ5QQ!|$'Q!{{/Q!{v&Q!{q&Q5X!zL,!{b&Q5[Q!{X$!{5'!zd$kQ5^Q!{-+Q5bQ5!y?%J!yt%!yk&53f0!y`&53eS5l!yc5!yX%!yM%!yB%!y7%!y+%!xy%!xn%!xc'!w[&!x[%!#A-&!x`$m!wk&n!xc%m!xO$S5o!xf-!sV+!sB&peS5q!xq;aQ!sB3fJQ4`!wOgA!wR3g00a[S5rQ1Af1O2S5s!w\'g01mQS5t!wa9!wx>g00b9S5u!t<$4O2S5vg01n5S5wQ!#4P%`Q12Q1GO1O3!x:&S5xQ1wQ1h!x}Dv!xr0O8!xt;i2V4__x!#t5$V!t[$Qf0!#N>$5yQ1Mf1!#?Y012Vf0!#8;%VO2f=O!#3n$M!x5+fUO2!~<%!yge!s{,J!~q'S5z!y%24^Q4_g01n\S5{Q4sg01o:S5|!zD&4\O2!s1']O2S5}O2S5~!~\$M!#Dy%!t%$i2W1n!v#$WS60Q!#4m&Q5~O1S61!#4`+6!sV%e!s|'^O2g01oQS62!t?%Q4]O3O6!#5$,^!u5'g0200!u4-O2S63O6!s$'!#S%4JO1O3ei2X3_H4!tl$Xi2Y4LEN!#y>$Y!#xx'11!$$b$!$$k0Ai2Z3_H3!s3$Z!sSE[3_!$@8%[!sSE\3_!$@Y%\!$&B'!sS<]3_!$@`%]!t$712G!sS-^2_!#JX$^!tT=i2_3DA'!yA$_Q1ZQ2sQ3<Q1eQ2=!#yD$Q1i!s2$jfiO1Q1hQ2pf2O1Q1kfiO1O5!$+o-i!$Kx'EO4S64!sU$:!$2-%!#~DK!$-^-l!$&L%!$1l-!$]V%S65!#zG%g!$/Y7!#zKIOOfHQ1vfGQ1xfF!#zG,66O7!#qR'^!#qR:IQ1\!#g'+5!#l885!#i]71\!}O&5O2S67!#G:/68!#nn567!#`D468!#l/$GO!#Z>,iO2Q1\O!#\-+!s3%!s$'!vd$FO2S69!uH&3F!xa$J!xa-JQ1jfm!xa+6!xa%m!xa3m!xa+IO4S6:!sU$Q!xa&p!$E>%k!wi$!wY7O!wK$M!xa/p!xa?;!xa&!$/9&!xiXOOfLQ1vfKQ1xfJ!xa/<!xa$!xN/L!vq&bO2S6!#yw,8!xX98!xX86!#yw&8O2S6!#yw06!#yw66!#yw56!#yw%!#_V%3yQ6!#ym-6!#ym/S6@Q!#st=!#qD%6A!t0$!#sj'PQ!#pY&!#s,5Z!#s,%3SO2Q!#re+S6B!yR$S!yR-SQ1jfq!yR+:!yR%q!yR3q!yR+MO4S6C!sU$X!$EF_!yR?D!yR&!$Ll&!yZXOOfPQ1vfOQ1xfN!yR/E!yR%!w8$O!yL&eO2S6F!wB,;O1Q!#rv%6G!yO0<!#zq8;!yO&<O2S6H!yO1I!yO+!#rf+6H!yO6I!#rc$N!yB%4@Q3;!yO-!s3%!x;'J!sa$!#tO'bQ!#q^&!#s`5l!#s`%3eO2Q!#sC&S6K!x~$`!x~-`Q1jfu!x~+>!x~%u!x~3u!x~+QO4S6!se$2c!x~&x!$@p%!x-%!wv7W!wh$U!x~/x!x~?M!x~&!$Ie&!y-XOOfTQ1vfSQ1xfR!x~/N!#95$!xO'?O3S6O!xR7E!xR&@O2S6P!xR1Q!xR+!#sq+6P!xR6Q!#sn$RO!#8U,tO2Q3E!xY/E!xW,R!tY'rQ3|O2S6S!sw$!#tm4|!#tm%3vO2Q!#tM$S6T!xR$g!xR-gQ1jfy!xR+B!xR%y!xR3y!xR+UO4S6UQ!$ES0zO2!x^&|fzfyfxfw!wf$!wV7[!wH$Y!x^/|!x^?V!x^&!$GR&!xfXOOfXQ1vfWQ1xfV!x^/W!x^%!xK2R!xK&CO!#Zt6Q43O2S6X!xH&41!xH542Q49O2fV!xH/xO2Q3[!xH/[!xF'YQ1ZQ!#uu148Q4A!#uI%4;O2Q4<O2S6ZQ1e!wC/}O2S6[!xB,6[Q1jf}!xB+F!xB%}!xB3}!xB+YO4S6\!xB2~!xB'p+01Af~f}f|f{!wM$!w=7_!w/$]!xE-!s^%!xH>]!xH&{!yJ+!xPVOOf\Q1vf[Q1xfZ!xH/^!xH%!#v_&GO2!#OD$6_Q!#v\43mQ4D!xY/Q4HO2fZ!wq%5@Q3m!w~/!s3$S6`!wv1!#v}&AO2!#vz%4JO2S6aQ4K!w{1p+01BO2S6b!w~-bQ1j!s?%!x%'J!x%$!s:&!x+0!s:$!x/+]O4S6c!x/1p+01C!x2/E!s8$!s_$!wa$p+01@!wC$!w37!$on$a!x>2E!x>?d!x>%!s~%!yF'!xIVOOf`Q1vf_Q1xf^!xA/e!xA$!x%3u!xP&K!}c1!wS&!}y$f]!}>-!to$O2Q3u!x4%f!xD'~O2S6gg020QQ1Lfa!}m&wO2S6h!#>M+M!$2R-EO3O3S6ifAO5S6jQ!#gp'6h!tA%33Q6h!#[a&@Q6iO2!tl$57!tL%kg021eS6lfNO1Q1BQ4s!sQ&2yfN!sQ%gQ1AfNO2O3S6mg023>S6n!sO-!th'O!th/GO3S6oO3O2Q4s!tf,4!z6$p!zr'B!#sZ'!t`&!xB$Wf1Q!#VF%!t#'!tV&@Q6o!u/%qQ62!tF-!t9$6S6r!t9-:!uy+4:Q4dQ6q!uq0sQ!u<0yfP!}0%!t|-!wH%{O2S6t!vn,t!vn$|f0!sa'!uj'IO3S6!xE$!uH5!sS%AfPO2S6vf1O6S6wQ1ZQ!v'1Q5|Q6v!t#3HO3!s|2S6xfSp+01Gp+01F!|p+D!|u8!{uXQ2qg023ZS6yQ2zg0254S6zg026IfQO1Q1mQ6zO1O3S6{Q2p!s:$33!{h$3!#zp$6|O1S6}!|/&QO2S6~O2!$Ox%Mf_g027^S70feQ2qQ6yfWQ!#l>+296S71Q1LQ2qQ2yQ6yO1O3!#lK&2:HS72!zo3QO1O2S73!w2&QO2S74O3!#ra%4dQ73O1S75!s1$4O1S76O3S77Q4p!#hd&BQ4sO1Q4!tV$1AO1Q4sQ4sg02:o!sn+f1!sI$!zx$!t+$4sf1f0O3g02;L!#|{%!#[A$!#|v%Q73Q75!#i@%75O2Q74Q76!s7'6O2O<f2O4S78Q77Q72!zC,5@O2S79!y<&5@!y<&!uY%RO2S7:Q4!#^S$@fJO2S7;O1S7<O2S7=O1S7>O2S7?!yO$S7@!#>i$!sv/33!v-$:O1S7A!s4'!sj$B!#?c,2!z:,7Cg02;oQ79Q7@!sq0!#l+,33Q7AQ1AQ33!$Q8%!sn$!sD%S7DQ7BO1S7EO2S7FO1S7GO2S7H!t2$g02<X!t,$9Q4tp-0Q79O2Q1B!s1%Q79O3eO!#n3A7?Q7Hg00^GS7I!sN'!s%-33Q!#n68!u;1!#nf%t!#gc$^m!s7%g00_PQ33!xZ&4O2i2`1m!s]$`!~Q%Q5@!wt$!xP$5@O2Q7>Q7G!#ohQ7=Q7FQ7I!zE%!s`/g02=>!se&4dQ33g02=^Q7:Q7!t~&Q7AO2Q7<Q7E!tD&!se+4e!s]&7Dg02>AQ7;Q7B!s]'BO2O<OBO<OBQ57Q57!u<'7!wL$!s1%Q57O3eO<O6f1O4S7JQ!y-$>eS7K!zL&KO2S7LO1S7M!#7;&dQ7L!}\%NQ!sN'Q2yfT!s;%OO1S7P!sS-O!s>%Q!sS'AfUO2S7RO1S7S!sN-R!sN%T!#nG-g02?JS7U!#{~1p!#@&%!#p?&fX!#6Y%!#~J-7V!#|1$7W!t3&7!#Gs&!#}T$S7X!s4'1!t-6E!t-/Z!t-5!#}v%!$&'/7Y!#p<<?!t26H!t2/]!t2:S7ZQ!$%;4!sj+I!sj/^!u~7[!~9$GQ36Q5HQ7[!$%@,!s3&S7\!$%@,7]Q5K!sA%Q5OO3S7^!#4z+7\O2S7_Q1QQ7\!$$r&7`Q2LQ!$$m3p+01J!tm/_!uY<aeS7bQ7a!#wsa!#wh$!#wy$!%D~4!%Ng19!%D_8S7cO2!#xRB!v'&cO2S7d!#x]'7d!#qq_i2a5cstr1!s5$ai2b!s5$!t+%bi2c4cstr!s4$ci2d3AB!sA%di2e4LZS!s4%!#xf$[Q2qO2eQ1BQ5LQ5Mg02@;S7eO3Q6n!s9%!s+$Lp-0f0g02@aS7fQ2<Q7fn0112E0003!#mE$pB012?Q2LQ7ef0O6Q7fg02A>S7gQ7ff0!#tx%A!#8h&h!#9E%2q!#q|%6y!#9s'dO7g02A]S7iQ6y!#>l-C5S7j!#5o'CQg02Co!$d3%g02DLf0Q!$cx$!t6$ES7kQ6y!#?7&O2Q5dg00KBS7l!#kx5fQ5!#Fg,R!#fF8R!#_u-!$3b%!#ew-!#=b%!#Nt/5A!sH$S7mfd!#JC1GO2S7n!sY$!s[/7mQ1I!#Ec'1I!zi1<Q6|!zK/oO2S7p!sk8NQ1NQ7n!sf-!%Lx%S7qO2S7r!{k4!{h%=O1S7s!t3/tO1S7uO2S7v!tg+7vQ7qO2!tH'!tE/!t$6<Q!sx/O1S7wO2S7x!su,x!vm%!su%!s$1!x?$FS7yO2S7z!$=m$JhS7{Q2uQ7yfIQ7l!x6&eQ6t!x6,QO1Q6uO3O4S7|!x90QO3S7}Q!#__46tQ76!#42-S7~!#Z6'!#M|%fIO2O1S80O2S81!xk,6tO2S8!xn17~Q!sN%3fc!xn2FO2S84!s\&5O2S8!#Z?,83!xt+7p!sJ&7O2S88!sJ1!xS$84!wR$S89Q!wm$8!#M0+8:!wm%!sh%;O2S8<!se089Q!wR$8=!sZ,=!uf%!sZ%>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EfEQ7lQ7}Q8DfAQ7lQ81Q8Cf=!s1$2Q8BQ!#Fu%JQ7CQ7MQ7NQ7PQ7QQ7SQ!#=j0Q7WQ!#;o=7ZQ7]Q7^Q7`Q!#8a%!$,,3Q!$+v+Q!$+qU!#8p9!s%;!%`;;O1S8FO2Q5^Q5v!$,@&8G!$,@IkQ5w!s^,!$,@<!|'$!$,8$MQ8Ff!z'$H!zP%f1!$,84!z<'LO2S8IfD!$,>+Q!#Rp'p+01KO2S8J!$,D7S8!tJ%!$,GLa!s+$b!s+$c!s+$d!s+$e!y7$6Q8A!y7~!#J51!$3J32DiS8LQ1AQ!s+%!$3V$4O2S8Mf2!#?I&O4f1!sG0!}h$Nf3!sG,O4!z5Bg02EGS8O!$4DVa8S8P!ts$!s+-5vQ!$4Y%!%eP%2S8QO3!{$-!s;&RO3!sP'!%e^%2O3S8S!z[$!s>%!uF$T!#@h'!z[@!sX%=!{C2O7S8U!{E+8U!zsCi2f4__x!#8-$fi2g4__x!#S\$gi2h4__x!$0h$hi2i4__x5!s4$i!x=1A!#`@1f0f!#Ds/f2O2f3O2Q1Mf4f0!#:L,!sX+1f!#`i/f3O2S8Vf4!s[%5f1O2!|W1!s+$f!s+$g!s+$h!s+$i!|o/VO2S8Wfs!#9,+Y!#9,$X!#Fp+a!s8%YQ8IfEO!$C\$M!#b`28J!sW,`!sW%Z!t}/!t/,!#LV%S8[fr!#9c1UO2S8\Q8JO2!~2:]!s/$!~2k8Q8@!~2}p-0Q1!#8FV!#6},!}=9g02Ek!s?7f3O6!{|A!}I&!}1%IO2!s1&7oO2O3!|72!|%Ej4__p!#iy$j!ue&8HQ3:f!#>R%!zS:j!#su%!yS+IQ8Y!yD08XO2!tn%8IfDO!$KD$!z3'8[!#?]-!yD>^!s/$!yDk<Q8?!#8P~!#8P02zQ5Ug02FOg02G;S8_!#Js$GdS8`Q1AQ4hO2Q!s<$Q!s7&gO2!s1'eQ4f!#6>$O3g02HMO2!zG'O3S8a!zL+!#9J-8Mf2Q8NO4f1!#95%3O2O4S8b!#@8`!#7/$EO2S8cQ5^g02I9S8d!tA$T!#@W87t!#@/-eO2S8f!$FH+8g!#@-+!|Q:!#:]TQ!#9_$8c!#9TG8T!#9L3h!}lB!tLH!v4%!v:1!#G]$iO3S8j!s9'u!#;b$k!t{I!#<|$kQ8i!~C6!~EC!#;@$!#;8$!#;0$!#;$81Mf4Q1Nf3Q8eO2O2S8l!}g'Vf5!#:z&!~p$S8m!#:}2!#;E%!#:}'4O2S8n!#JZ$f5!uz&o!#JY%p!#I}+p!sA$f2O!#]_1!#;JBfsQ8WQ8XQ!#:w$kfEO7S8q!uo$!#3o-!#L&$\!tO&r!tO&s!tO,s!#L&$!#45=!$Z$$!#45g!#4+~!#4+-!#3$-!~\D!}EF!|&n!{i+w!{i%u!{iOu!sc&36O2S8v!{t~8lQ!{K+!{-%8o!#Q{%w!yS,w!tX$!z|SQ!zf88r!t-&!#WW+8!#WW%!z[>y!s/$!z[fO4!s$/Q1ZQ!#Wu$!#Wh:6~!~N/S8z!%%B0IO2S8{O2Q1ZQ!#WU18zQ8{O2S8|fcO2Q85O!sF-8|!#>v%7!s<28:O2Q8;!#H#'8|Q8=O2Q8>O!#Zi1S8}eO4Q2LO4g02I\S8~Q1I!#WL$fefcQ84Q8=Q2zQ1;f{!s-&z!s-&y!s-&x!s-&w!s-&vQ1m!&'?$90O3!s$,Q6{O9S91eg02K2fQ!#W'~!#W'W!$[|Mw!}Z&!#=i+<!s%mV!#Wi<!s$=S92!#Fb'2~O2!#?&'!#WRF5yQ1Qf1Q1NQ92!se$S93!#WS38YfI!#WF-8ZQ93!|{99!$jS$!#8Xf1QQ6~Q1Ng02LS!#gz%S95eO2Q4!%Nm$f!s%-AQ1AO2!s'2S96!$%w$96!}8$97f\!#9X~!#9X$!z?2!#WS-2O2f!#p<'!#WNC!$cKF!#9%%QQ!#Dl-98!{8+9!#8=IS99!u6'Mf0Q1Nf1!#@s%!$cl$1Nf2!s7&!#7f4S9:f0Q8Wfsfk!#L8'1Mfr!#?@%!s^%!yF8;!s/$!#>x~!#>xh!#RA_G!wJCS9<!x5$HQ!#at$!#ag1S9=f0fsfj!}<,!sM$r!vs:>!s/$!vs~!vs~!vs@!#7FE!$m4/V!$m4-9?!{|,?!wXE@!tq$Qf0Q1XO2!#5~%X!w_3A!{_%i!#5v/\!sO$!wa8B!s/$!#T_hg00<hS9CQ1Lfeg02MiS9DQ2zg00C9S9Eg02O7S9F!%^:&2PES9GO2!#5j%EO1O3S9HO4S9IQ!sm&Q9GQ2zQ9EQ9Ffb!sP/O4S9Jg02QUS9KQ9IQ9JfXO3g02R0S9L!s8,O4S9MfWfVQ!#yZ$!#l0=2}!#:m4NO1S9OQ2qO2dQ!#zD-!$v7'6y!$$0,3!s%IGO1!s$=S9PO2dOl!$HM4IO2S9Q!$HM+9Q!$HM%I!$HM'Q!$HM'I!$HM5I!$HM'dO4S9R!sn$!t10JO!$HM,L!s8$!s_$p+01Hp!$>y&!$>j$!$>T7!&0z$h!$HS1L!$HS=9S!$HS+!$@#tOOfgQ1vffQ1xfe!$Hh,9TO7ei2k2A!{l%k!s+%i2l3LZ!{[%l!s9'm2G!$$8$mi2n2DJ!s2$n!%spAAi2o3LEN!s3$o!$p$1!sS6p3SLK!s3$p!sSEq2HF!s2$q!sREr2BY!s2$r!$rV1!sR4!s+$F!sx7!$rO0s3Ha!x3%s!tM=O3Q1!xx$!$_E$lfhQ2nf1O1O2fD!&BQQOFS9U!$T&%!$q9]fHOOfGQ1vfFQ1xfE!x}/VO7!%y>$Di2t5argv!ue%t!$yj$!{2%Q1Jg02RKS9W!%lh/!%l^&2S_S9X!%l^;2U:S9YO2S9ZO3S9[Q!%h'29ZO3Q!%eW39X!%eW3!sO%!%c$&!%`\39X!%`\-!%^<$3WQ!%[q39X!%[q'3^Q!%YB$3hQ!%WF39X!%WF'3oQ!%UH$3}Q!%S^39X!%S^'44Q!%Q?$4?Q!%Ou39X!%Ou'4EQ4L!$~d2N!%MZ6!%LL/9\!%H{3Q!sI3]!%Jn9!sI-^!sI$W!%KE+!s~&U!%K19!sa-_!sU$_!tx1!sO7`!%Ju9!sI-a!tO-`!%L49!sU-b!sI$V!tO'ZO2S9c!#S]2!s$21S9dQ!%Nk`4]Q4_O3S9eO3S9fO3S9gO3S9h!%7H,e!s%@iO1S9i!#;40j!s,%kO1S9lO1S9!%3D$!#=C&<Q16!sH%!%Kq%9o!$I9@9mQ9n!$GWQ9l!sZ$tQ1AQ9n!%8A1!%8>~!%8>L9n!#|H%!%8;C9o!$>\'9!%>u6!s+$!%88\9d!yd%p!%03+9p!%=m29dO!%=m@9gQ!%8>;9f!%8>69eQ!%2m4]Q4_!z<1!%Ry$9q!y[04!%>v&9r!ySBq!sV,!%>sP!tI%!sd,!%>}$!$EL'!yg~!ygT8R!y_Jr!y_,r!y_p}O1S9s!yW-s!%DF3]!yW+!%62+S9t!%6539X!%65%!wR$X!s+$!%5~C!s+$Z!sLH[!sLH!%5iC!s+$!%5bC!s+$!%5\=!vf$_Q1ZQ9[!%5UB9X!%5U064Q65Q!%3319ZO3Q!%0lJ9X!%0l06:Q6;Q!%-J+!%+9$6AQ!%'0A9X!%'006CQ6DQ!%$f%6GQ!$~Z'!$}xA9X!$}x06LQ6MQ!${V%6OQ!$yq$6SQ!$y<A9X!$y<06UQ6VQ!$vf%6XQ!$uA'!$tw$!$th;9X!$th06\Q6]Q!$r4%6_Q!$q3$!$pj'!$pX>!{<%!$pX/6cQ6dQ!$mg%6fQ6gQ6jQ6kQ!$kN%6mQ6rQ6sQ6wQ!$fg~!$fg%9Yg02VVS9uQ6{Q9X!$fI1<Q15O1S9vO1O1Q!$fA0Q70feQ9YQ9u!$f<,Q!$f7$9YQ2yQ9u!$f7+!#[>0!$[E,S!#dv$wO1S9xQ1!$Zu&9w!s>%y!sS+fLO2S9zO1S9{!sN-z!sN%|!#\/5!#\%;!$[^,7n!$6B+\!$XT59}!#uN$9~!tB&9}O2Q7XQ7_!$Za/:0!#]$6!$W;q!&u/=<Q18O1O1S:!#Bt+:2!#C'/:3!$WFJ:3O2S:4!#9/':4!#9/d!#k]=!vv%YO2e!#Z<+9Y!#?k&uO!$UZ,Q7iQ9u!z,-jQ1AQ7kQ9u!$U$/Q7lQ7zQ2<Q!$Os07|Q!$K[R9xQ9yQ9{Q!yzP9~Q:0Q!$G6~!tjd!$=n~!tjc!$9<~!tjc!$,qx!ta`!$#wz!#}k+Q91eS:5g02X6!#|_1!u0_!#x+m95eS:6O2Q!#w:3!to`!#sUkS:7!tdm!#qFkS:8!tdm!#nIkS:9Q!#l`/9OQ9Y!#l,/9Y!#R+,u!#=P%!#k<,!#k&>!#@w%!#k&-9RQ9SQ9TO7!#;1$k!s+-!#gi%pB012!$x7$!#g]C!s+$!#gVC!s+$p!sLHq!sLH!#gCi!s+$!#g<P9W!#g<'9UQ!#e_/u4pat!$7X$u!#e^4Y]S::!#e^8[1S:;!#e^<\KS:<O2S:=O3S:>!#e^3:=!#e^6:;!#e^3!sO%!#e^;:;!#e^H:;!#e^H:;!#e^H:;!#e^H:;!#e^E!#dA$!#d|$!#d_4!&3#/!#c02:?!#c0+!#e&/!sX5!sU$@!s~-!s[$!sg%!s+%!#dH$!sy&!#dZ&!#c~C!#d&$:AQ!#c,49l!#F[$BO1S:C!#bT19vO1S:DO1S:E!#\&$:F!#\&@:CQ:E!#[}Q:B!sZ$tQ1AQ:E!#bW~!#bW[:E!#bWJ:F!#Im+F!#bWt:A!x9%G!#[~+:G!#[~2:A!#[~'!#[s5:;!#[s~!#[s~!#[s_:>!#[sB:;!#[sE:=!#[sM:;!#[sh:;!#[sh:;!#[sh:;!#[sh:;!#[sk!{<%!#[s~!#[sb:<g02]fS:HQ6{Q:;!#[s-u!#[f9:<Q:H!#[f4:<Q2yQ:H!#[f9!#E[^!#Y|~!$H'3!#YX2I!#YXKIO2S:J!#6i+J!#YX~!#YX$:<!#YX/:<!#6l&!&a_$!#YX,:H!#YX5:H!#YX0:5g02_EfQQ!#N4+:7Q:8Q!#I35:<!#I3/:<!#8`,H!#I3P!z7&!#I3~!#I3~!#I3~!#I3Z::!#I39!s+$!#I'%Jg02`kS:KfBfYfXf@Q6=O6Q7g!&z6,Q2lffQ:KO2fBQ!&y\%f0!%0w%D!sj%b?S:L!sj0f2g02cSS:M!#F9U!s8%!$'O%!$&2$S!s2$!$&m,!$+22!$'g'!&Ou6!sF4Z!#Ek@N!$&oS!$/A,!$-s5!#Gl%O!tg-!sI8!u/1R!sF<R!sFK!uo2S:PQ4OQ!s+&OQ4!$-~:!su'Y!v<7Q!un/!&U?8R!u:8!uW6!wc0!sF%!xT&!#Kb$T!tr4Q!t+/!sx&!tF$!#LB/!wN2!tR4S!t+-!#L?$@!ud7!ur4RQ4]O3S:S!$0@$:TO3S:UO3S:VO3!#L6+9jO1S:W!#L%'6}!#Kq%X!#KqAW!sQ$!$/JPj!sZ$tQ1AQ6}!#Kq27UQ1O!&V8,8O1S:YO2S:ZO2S:[!#9?%1!&kg&[Q!s?%\!s4&31Q1R!s:$!$e00S:]!#=X/!&OV$!t$%^!&OV+:YO!&OV&!s~%!#pq1`!&OY/:Y!&OY3:a!sH&:\!$M&,IS:b!#N8<?Q6=!t=&cQ!&O-':Z!&O-&:!%Zn%Q2kQ!%L>$:ZQ5HQ2k!u_&Q31!s3'S:e!%L>,:fQ5K!sA%Q5NQ:_eS:gO3S:!&nY&1[Q:e!ui%:e!st&S:i!%LB%2o!sz&jeS:kQ:j!#Onf6}!#OnKX!#@'+X!#Onei2v!&JO$2!s}%v!#P#2N!|C%l!#P#,l!#P#3N!$3XA:VQ4cQ!&J7$5jQ:[Q!z92:^Q:`Q:aQ!y&>:cQ:fQ:hQ:iQ!w@%!&GRf!ul+5neQ5oeQ5peS:m!u?;UQ!sB4:QQ:T!#3>,iO1S:n!#3>'36!#3>%!$;bA:n!sQ$!#3>Pi!&VY$Q!$q~%!#3>0!w,k!$5#`v!{?J!$;`+:!$;`f!xF+!{40Q!{4%!$;f,:!$;f3:Q!{4::SQ4_Q5{Q4s!%f/'Q:RO2Q5}O2S:qQ60!xv-kO1S:r!#^9/7O1S:!$6Z$S:t!x~BrQ:s!x~Sk!sZ$!#^1$s!x~~!x~]!#^7%s!#5GKt!y-,t!y-u:qO1S:u!x~-u!&Js/:SO2Q!&Jn$!#>w%!&Jn-!sD$!$;P2!#^X4MO3e!#iy+Z!#jI'djS:vO2S:w!%o:'31Q1OQ:!%>/&!$]B?9N!#RE-!#RO-xO3Q1eQ2?!#Y_,?Q1jfg!#Nk%MQ1kfgO1!&'J0g!#5>&fCO!&HF$8!&0W%!'swX!$\H<Q2m!#^=,\Q!ux12w!ux%!u>%YQ!'<j$!#=5+3=!#=5$3=Q!+'j$f6!&CO\!'D_-Q:vg02fBS:yQ2zQ6zg02g^Q:xO!%uu-:z!v_$!we$:DO1O1fFfEfAf2fBQ70fHQ:vQ:yf:!#YV3vQ2yQ:!%uO,Q7U!%z3%^O2S:{!#?B%|!u_&:{O2Q!#CN-3B!#CN7}!~4=!#B31F!t0&~Q!#Ax'3;!#Ax/3;!#Ax,!s3&S;0!#Ax,;1Q5K!sA%Q:gO3S;!wb-;!'E;$Q;0!#Aq&;3!%g5&@!ss&4eS;5Q;4!#[Js3!$6B,!++c,:!|59;6!#[^J;6O2S;7!#48';7!#48_!xL'v!#[@0v!#3\&y!vV%8!#[C/y!#[C6y!$5u31Z!#FE,x!#FE%x!wR+9!|t,!z+&!|t$S;:O2Q2<Q7lQ;9Q;:Q:|Q!ymJ:~Q;1Q;2Q;3Q!xEHg02i3!$qmU!x^-:xO2S;;!%4^G;;!$rM0>!%%0+!xf=;9!x[,9!x[`!'wb$LO4Q!%/b$!%;M$3i!%;M$;<Q7uO2Q7qfHfFQ3iQ1NQ;<Q7wO2!%/U%^!s-&]!s-&!'$e$;f!''f$;fZ!s-&YQ!%/u1:zO9eg02iWQ97f?!xA`99Q9:f0Q4FfQfI!$}R-P!uE$m!$}R<!vIM!tpa<Q9=f0fQfH!${D1P!te~!teE@Q9A!vW%G!$xJ-3m!$xJ:!tgN7l!$w5%HQ9DQ9HO4S;=!s9,!$wH,EO!$wH0;>Q9KQ;=Q;>f;O3Q9L!s3,O4f:f9!#gL,v!#gL+;8!#g7&i2w2R!uG%wi2x2HupB012!',h$!#coC!#bx0L!#bx-e!#bu-k:S;?!#caC;?!#ca>lNS;@!sjE@!sj9i2y1dn0112y01071112t1112u!s'$01!s$%f:O1i2z2FG!v0$zi2{2B!ws%{Q1efc!t9,cfbO2f?Q1~fc!#@5'ZfY!#?w6fBf>f=f@f?!'^P'!#@gWfFfEfDfCOOfBQ1vfAQ1xf@!$pr+O7ei2|2R!%AC$|i2}3FRM!uw$}i2~2M!'l0$~i303SSPpB0130i313QH!s@$31i323GLO!s3$2i332!s2&3i342ST!s2$!%`l$Di353Ha0!s9$5i362SF!s2$6i373FLS!s3$7i383FWE!s3$8i396canary!s6$9i3:2lo!s2$:i3;2st!s2$;!t/$`i3<2fc!s8$<i3=1!t,%=i3>2t6!s2$>i3?2t5!s2$?i3@2t!tj$3@i3A2t3!s2$Ai3B3s11!s3$Bi3C3s1!u'%Ci3D2s9!s2$Di3E2s8!s2$Ei3F2s7!s2$Fi3G2s!t<%Gi3H2s!t<%Hi3I2s!t<%Ii3J2s!t<%Ji3K2s!z2$3Ki3L2a!sn%Li3M2a!sn%Mi3N2a!sn%Ni3O2a!sn%Oi3P2a!sn%Pi3Q2a!sn%Qi3R2!$x\$3Ri3S2!w;&Si3T2s!s>%Ti3U2s!s>%Ui3V2t!sb%Vi3W2t!sJ%Wi3X2t!sJ%Xi3Y2tp!s2$Yi3Z2g!s2%Zi3[2s!s2%[i3\2ra!s2$\pB012yg02mbf0O1ei3]2S!wu%]o").
Qed.
