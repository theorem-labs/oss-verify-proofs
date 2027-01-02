(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessVlaW — the world across a VLA case of the switch on gzio_fuzzer's PATCHED ASan harness, for any
    callee into the VLA

    The VLA cases (3 gzread, 8 gzgets, 19 gzfread; harness patch 01's cell of [S] bytes, 1 to 65026) share one shape:
    the probe stores, one per page from sp1 - 96 down to [P] at or below the VLA's base (cases 3 and 8: one, at
    sp1 - 4192), __asan_alloca_poison over the VLA's data, the base stored in the frame's last-VLA cell, one call
    that writes into the VLA at the VLA's sp, __asan_allocas_unpoison back to sp1 - 96.
    - [vla_poison_preG]: the poison's premises after the probe stores.
    - [vla_world_preG]: the world at the callee's entry (env at the VLA's sp at the pushed client, the frame, the
      handle, the harness's cells with the new base, the VLA's bytes, the runtime).
    - [vla_world_preF]: the same after the VLA's data is filled before the call (case 1's memset, memcpy and NUL;
      the call then reads the data, footprint none: [vla_world_post] at [sz] 0).
    - [vla_world_postG]: the world at the join (hworldA, one more operation done, [fs ++ [fn]]), from the callee's
      post (its footprint the [sz] bytes at the VLA's data) and the unpoison's; the unpoison gives the runtime's stack
      shadow back whole ([vsh_okP]).
    - [vla_poison_pre], [vla_world_pre], [vla_world_post]: the three for one probe at sp1 - 4192 (cases 3 and 8). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit
  ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzReadContractsA I_alloca GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessWalkS HarnessVlaK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessKitEA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessVlaW () := KReplay.lz_vm "#$EdI47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!tn+7Numbers7BinNums1N02!sD=8positive!sKI3!u~<6option00C!v$h1A8RT_iface3rtsI!uU=Z!wCn6GzDefs4gzst!u@k4GzAH<HarnessDefsP7hworldA!vj25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!xY>Z!x4I1!uPi3Lib5Frame5munchK!|2A2!|R=prod!{&/!sF81!v3<3sub!tKB!uiuwmono!s|m6ImageA5asegs!s}m3Mem7mem_inv!uys3stk!|2n;!|2&VlaK5vla_R!u#jGzA<!#6T,A5env_AC!#6S?7Z_to_bv!#4|tART!uNz8ERRNO_IVK!#:j?2!sEA!|8j!#:i2owned!t%x3gzf!t#x7mode_ok!t'x6api!t&l!#9Z6cellsP!#3Pp8bytes_at!v1l5GzRel8gz_!t%$!#8q+5Lists7ListDef6Forall!#@v?Z!#8p=2l!u%m!#>c&zlen!~}k6Shadow3acc!#;+<add!sC=pow!#?672or!#F<3!s@&eq!#?O=6modulo!z^n8!z^&A=FUZZ_STACK_GZ!#6`s:U!t%%TOP!t&t6rt_sp!#Fbt9!u%%WIN!t%urt_fram!|k/!xt%Peano2le00C!#IL;length!sF23Nat!zL$!tzwcredit!z6w@HARNESS_FRAME_CRC4!{c&!#3s$4List:fold_rightC!#4;93map!uqt7rt_live!#8_z9live_us!#<sj!vy1:!~1$F!~-y!wu$S_MAX!u1}CR_GZ!#5c<of_na!zSx<!tM$LIVE!vZw8!t#$MAX!#8P9x00!{k72In!v&=shiftrC!sw73not!|$uaclient!#7swvsh!#5S;3ap!~Fl;R_glue_defs4zru!v~=3div!#3dwceil!#3dz7vsh_okP!t-mW5GzSzA5sz_ok!#Nj@;bv_unsig!#K$k3GzA8I!s>%a7apois!#QDj!w[/call!uT$ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!ugj!#IW%2wa!#P+;!#`p&2!tAq3mrd!tBD1!#9Ltaf_sp0_wi!}A=7div_mo!#HD=mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Il:1!#_p;:comparison!#J:=7!sL%e!#91'9micr!tY$;ZifyClasses7rew_iff!sMB5mkre!ve44Znat5Nat2Z6inj_l!t<C6mkapp2!v9,!sm$8PeanoNa!#F2+!t6=7inj_!sIA9is_nonneg!v;<>pow!xe$!sN%!#<g74True!w#>:pow!sf+!ul4:ZM!uw,!s_$!{w$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Tj?!t_L2!u\N!sRO1!tOK5!sOK7!sO66VarMap1t!ug8!sD,1!sD@2I!sD?!xv75Tauto8GFormula08I!u;C7!sQ'0C!su;5eKind!#lE<uni!t\?4kind!u`8!t|35!sJF4K!uHL1!zi>5PExpr!x|F3Op2!x38!sp2!#eE<!v>%!t8J!uyG7!sqI!uuF5!sIE3!y,<8B!t_&!sH6!}4-CZ!sT$Checker_sou!yb?bool!#s%>!sF$1!t@A=!t@0!sR6!|R&4f!{=5!#7_$5False!#xi~w!#Hv$!tj59SatDivModCZ_mod!#8n%!#:,&!sWBdiv!sW1K!#>AF2K!#:\<!#vPm9LiaTuning9zify_done!{UF!}3F4!smF6!u?m6MState<!#KT&_lit!tsE7!tOm!#w?$9stk_sp!tK$!#TT6and01!#To78eq_ind_r!#H>j6ZA_kit<ART_of_munch!t&sw!#Uv$_cons!#Fr8or!#J`u=!tE&static!#P+tin!#aGm!#e;-in_ffram!t%u@!t%+_shadow!xYr;!xY'n!#Wqj!#^j-RT!#nS$!}Em4Step8rw_cellsI!~EmCells4cell00K!s}x1!s}y5!#5Br?stk_of_!w''C!u,r:!s|$_siz!#Q7B;!#RM%_rev!#6[8!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#S^D!#cGk!#9R1merg!#3Di!#_Q/9!#_Q$vsh!~<urt_after!#7Otrt_pres!#jP<to_natC:!tGg!$5A2W4VlaW>vla_world_preG".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section VlaW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The poison's premises after the probe stores ([m1]: the stores changed only [P, sp1 - 96), the probes' pages,
    which reach down to [P], at or below the VLA's base), for a cell of [S] bytes, 1 to 65026. *)
Lemma vla_poison_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z) (m1 : mem),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 65026 ->
  munch [(P, sp1 - 96)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo (sp1 - 96) ->
  lo <= P -> P <= sp1 - 160 - vla_R S ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#;7qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000S10g000OS11g000oS12O1p,2Clp,2Stg002LS13g002oS14g003MS15Q!s%1g0042S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004WS1>Q13Q14Q18!s\%?O1S1@pB1!td$Ag0059S1Bp,2RTO1g006NS1CQ1CQ1=Q11Q1=O1Q!s7&1Q!se%D!u'$Q1AQ!s_+Q1>g006lp,3ptrp,2DSp,2ISO3!se0C!s4,Ag008C!sp$!s[3!v7&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!uO$p,5cr_ofp,4hpotfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3O[g009cS1Eg00:>S1Fg00:ZS1GQ16O1f3O2Q1Ff3Q1G!xE%;8S1HQ!x_4!s%$H!s%4!xo&IO1S1JO1S1K!s7%LO1!s/%M!s/%!s$'S1NO2O2g00;]g00=3S1Og00=SS1P!wU%O2S1Qg00>3S1R!s9%f3g00>SS1Sf>!tv%!te4!tV&TO1S1UO1S1V!t>'WO2O4g00?0S1XQ1QO1S1YO3f:f2O3g00?Pg00@fS1Zf;f3!s9$B=S1[Q1Zf4!tx$CSS1\Q1Zf5fEQ1SfAQ!s{%Q1FfFf7!v_%8Q1SQ1SfC!to:5!tr+]!s,%^O1S1_!tt'`!t8$DgS1af9O1O2O2Q!wy$FDS1b!zY1!zO/!ye$!yT92RTfIfLfKfJQ1XQ1P!sg%!w%$O1S1cg00GaS1dQ1<fGO2S1efFfHO@!tG%HGS1f!sl'JO3Q1E!zw'!s{$AfJf@Q1eg00I\S1gO7Q1EQ!tz^?!{W,fLQ!xj&0fCg00K<S1hg00K[S1iO1O4S1jO2S1kfAf@g00L:S1!~N4!}77f>O6Q!uh$Q1SfD!x7$S1mO2S1n!us/MUS1oQ1Z!~r:!~mj!}p$=f>OB!tD%NnS1p!t<3f>O4!sE%PKS1q!sE=QgS1rf@fG!~u$EO5!s=%SGS1sQ1Zf@f<g00T^S1tf;O1!s]'V6S1u!#5`&EQ!~~$VWS1vf0O2S1wg00W5S1xf0!{@-;O1S1yO1S1zO1S1{O2O2i201xpB0120S1|f;!yI$Q1xQ1vg00WQS1}Q1Cf;O2S1~O2S20g00XfS21Q1ZfAf=Q!sG%<O2O4!#8d$!z2$!#5{%Q1kfAQ1nf<Q1~!uS$!t&%f<O2S22!u2+Z9S23!sK%2fH!|U$!sO$~g00ZVS24!u='!}E%25!s6$KO1S26O2S27!}0'[3S28g00[MS29Q1CfDQ1SfGQ!ud$3Q!s:1G!~O48O1S2:!#5P,2;O2O3!t_%!sc$g00[gS2<fD!sf$:O1S2=O2Q1v!vY%!sK$Q2<!t-&9O1S2>!sF-1FQ23fHg00\GS2?O2fG!ue&!s?$GQ2>O2g00]iS2@!v#,vfCO2S2A!t10!#4e$;O1S2B!t14!sC%yO1S2!sa$DQ1Sg00_ES2E!#3$%O2S2Fg00`]S2GO2S2!w@&28!sj$D!#5l6!s%8!#9P'!#9e7!s%%LO!#9J/O1S2I!s93!s$5S2JO2Q1F!tYL!tb5!s%J!se2zO1S2K!tU,LO1!s$aS2MfC!#8q%Q!#7K&?f@!wz&[!~L$!sD&\!~Y%HQ1m!~P$!xa$1Q!#<\%0O2S2NO1S2Og00b8S2P!st&O2Q1OQ2NQ1jQ!s;'!xT$QO3!z]0E!sW,2F!s@$g00cSS2Rg00cmS2SQ12fM!zH$dMS2TQ1hQ1iO1fN!u9+FQ23!yj%ddS2U!t<-VQ!s5'?O2O2!#A3&>O1O2Q23g00f?S2Wg00gdS2X!#4v%23!#3{$hCS2YQ12Q1C!#Au&fMO4O5!tH'2RQ2SQ1Qg00h_S2Z!t9-Q2T!sB%Q!s='IO2O2S2[g00j8S2\fN!#=?'!u9$H!#3u&2R!sc&2NQ2Q!up$kZS2]!s0$m9S2^O!#4^+nUS2_Q2V!v%-g0104S2`Q2[O1g010TS2aO2g0125S2b!t3&0g013OS2c!uk'!s/'1Eg013iS2dQ1Q!#<7&Cf1f0O4S2e!#<r+fOO1!~F'f1!xb%!~O$?!#71%>O2S2fO2S2gQ23!sh$2S2hO2!#8>$11npB0121O2i221p!s3$2O2!#7c'!te$8!t/&Df0O2Q1xf0Q23fDQ2!{%$!um14@S2i!#5f%!#C\'2jO2!}kW!~sES2kO1S2lO2S2m!tm/Q2mQ2>!tn%!w?$4`S2ng0159S2o!y$+KO2S2p!|-+!s5$qQ1SfFQ1WO2f1O4O1!v+%pB1120!|F'Dg016RS2r!z/+g017jS2sQ1?fBQ!s-$g018GS2tg019`S2u!|0$1:=S2v!|0-wfD!v=&8O1S2xO2O1Q!t#'IO2O3!}g&g01;VS2yfBO1!wY&GQ2w!tI$=6S2z!#?A6!uy'!s$k!#3?,<!#GX%E!xx$Q1af;O1O2S2{Q!#;M/1Fg01>MS2|Q1<!#CC'!s`%1`!s`-O2S2}O2Q1SQ!sj&!ys1?7S2~Q2{f;O2!sE$S30Q!vj'@!sT+xQ30Q24Q!#>X%!#7|']O1S31O1S32O1S33O1S34O2S35O!#7//@f9O3g01@RS36!s9+Q2}fI!#4#$!s$%f7!#GS^KfNfMfLQ1c!v0%fIO2fHfJO@!tY/LfM!#I/0OfNfDfMfC!s\&JO2Q!#I1eB!#I1,O!#I1+F!#89&O4S37O2S38fDfCQ!#HzIA!#Hz-G!#Hz$39O2S3:fIfK!ua&!#Hu~!#Hu%DfCf@fAOB!t?$!#Hp4A!#<H$!#Hk5!s@'rfCfJfGfFfH!#F9%sQ1ZfCf?Q1!#:l$!sN%!#HW$|f>!#Gc,Q2fO2S3;Q!#GO$Df@!#7D%?O2S3<!#GR738fDQ3:f?Q2f!#GR-?!{x,gfK!{W+2fQ!#Fv%Q28!#FX%GQ1SfJ!#Fl0!s:&!#FH3!#E{$!#F;8JQ!#F35KQ2?O2!z=%!s:'!sO&!#F%0F!t42FQ!#Ev5FQ2CO2S3=!~Y$!#?w%LO2S3>Q2GO2S3?!uS+1FQ3=Q!#D9&2MfFO!#B#1BfC!#B#-C!sD&\!ww%KQ39!#B#'2O!#8J'!td$OQ2NQ37!s;+!tR$@!#Ag8BO2Q3!xV&!#?m%2fP!#?^$!#AX&QO!#AX1!#AD'!t$$A!s5+BO!#AS,A!#AS%Q2WQ!#AI0Q!#AD3P!#AD6!#:~'!s}$!#A?4LO2O2S3BQ2\fQ!#A:/3?!yl'!#A:-3@O2Q2]O2Q!#A0+Q2_Q3A!uT/2`Q3BO1Q2aO2Q!#@t&3;Q!#@o6Q!#@j$!#@[/R!#@[/B!xO&3fB!|=&A!uC%!#@L%!#@G&!#@B@G!#@B/G!y~&C!w]12ifGQ2jO2Q2lO2S3!#@w/Q3D!#?0,Q2nQ!#>~,NO2S3E!yE+!s5$FQ1SfI!#>~B!#=x'BO2!#>l$fE!s-%Q2tQ2u!yB$v!yB-GfGO2Q!#>]1L!#>],Q2yfE!#>X'JQ3!sV$z!#5%6O2!s$qQ!}4-MfN!#:Q0PfOfEfNfD!#:Q%!yv$!#:QdC!#:Q,P!#:Q+G!#:Q-HO2S3IfEfD!#:QJB!#:Q-H!#:Q%JO2S3KfJfL!#:Q~!#:Q0EfDfAfB!#:Q;B!#:Q;!s@'rfDfKfHfGfI!#:Q-Df@Q1tf?!#:Q3?!#:Q-3<O2S3L!#:Q%EfA!}:&@!#Zz93IfEQ3Kf@Q3<!#:N-@!|v-!sC%2fL!s:&xQ3<!#:U4HQ1SfK!#:U0!s:&!#:U7H!#:U9K!#:U6L!#:U$K!td/K!#:U6GO2S3MQ!#;f1!#:X13C!#:N-MO2S3N!#:N%O!uL+!sN%!#:N,G!|@3CfD!#:N-D!sD&\!wt%LQ3J!#:N6CO!#:N'H!s;+!tR$P!#:N8CO2Q3N!#:N1Q!#:N0RO!#:N:!t$$Q!s5+CO!#:N,B!#:NMQ!#:N?!#7?$!#:N3MO2O2S3RQ2\fR!#:N0O!ye'!#:N/P!#:N9Q!uT/2`Q3R!#:N3L!#:NKS!#:N/C!xO&3fC!|:&BO2S3SO2S3T!#:TQH!#:T/H!#Sp4Q2ifH!#:Q-U!#:Q0U!#:Q<OO2S3V!yH+!s5$W!#DY%!#:QIC!#:Q'F!#:Q:!yE$XfH!#:Q4M!#:Q1F!#:Q'KQ3X!#:Q8B!#:QrQ1!#Q|3I!#Q|'?O1O2S3Y!#Q|2Q!#Qw4I!#Qw'?!#Qw%3ZO2Q1SQ!se&!wz0~Q3Y!#_N$=O2S3[!vL+D!sO+xQ3[Q!#QG2Df=O3Q!#QB&Df=Q3ZfM!#QB/0!sS+OfPO3S3\!#<q-SfRfHfQfG!#<q%NO!#<qgF!#<q,S!#<q+J!#<q-]O2S3^fHfG!#<qJE!#<q-K!#<q%_O2S3`fMfO!#<q~!#<q0HfGfDfE!#<q;E!#<q;!s@'rfGfNf!#>x$!#<q,GfCQ1!#65$!#<q0B!#<q/SO2S3a!#<q%HfD!#3]%CO2S3b!#<t8^fHQ3`fCQ3S!t?%!#m<$1FQ3!~I$!yz'S!#<f4KQ1SfN!#<f0!s:&!#<f7K!#<f9N!#<f6O!#<f$N!{u-!sO'!#<f0J!t42J!#P=6J!#I=%c!#<m-PO2S3d!#<m%e!uS+1FQ3c!#<m-JO!#<m1FfG!#<m-!#q9&\!wp%OQ3_!#<m6FO!#<m']!s;+!tR$f!#<m8FO2Q3d!#<m1T!#<m0UO!#<m:!t$$g!s5+FO!#<m,E!#<mMT!#<m?!#SQ$!#<m3P!#50$hQ2\fU!#<m0e!yl'!#<m/f!#<m9g!uT/2`Q3h!#<m3a!#<mKV!#<m/F!xO&3fF!|6&E!uC%!#<gOK!#<g/K!y~&i!#7n1ifK!#<j-j!#<j0j!#<j<RO2S3k!yE+!s5$lQ1SfM!#<jKF!#<j'I!#<j:!yB$mfK!#<j4P!#<j1I!#<j'NQ3m!#<j8E!#<ju!#:7'TfSfIfRfH!#:7%!yc$!#:7dG!#:7,T!#:7+K!#:7-nO2S3ofIfH!#:7JF!#:7-L!#:7%pO2S3qfNfP!#:7~!#:70IfHfEfF!#:7;F!#:7;!s@'rfHfOfLfKfM!#:7-HfDQ1tfC!#:73C!#:7/bO2S3r!#:7%IfE!}#&D!#P&:ofIQ3qfDQ3b!#P&-D!|c-!sC%!#^~$!sG%3b!#:B4LQ1SfO!#:B0!s:&!#:B7L!#:B9O!#:B6P!#:B$O!td/O!#:B6KO2S3sQ!#;S1!#P&2i!#:;-QO2S3t!#:;%u!uL+!sN%!#:;,KO!#:;1GfH!#:;-!$/5&\!wt%PQ3p!#:;6GO!#:;'n!s;+!tR$v!#:;8GO2Q3t!#:;1U!#:;0VO!#:;:!t$$w!s5+GO!#:;,F!#:;MU!#:;?!#S>$!#:;3QO2O2S3xQ2\fV!#:;0u!ye'!#:;/v!#:;9w!uT/2`Q3x!#:;3r!#:;KW!#:;/G!xO&3fG!|:&FO2S3yO2S3z!#:AQL!#:A/L!#P&8L!#:>-{!#:>0{!#:><SO2S3|!yH+!s5$}!#DF%!#:>IG!#:>'J!#:>:!yE$~fL!#:>4Q!#:>1J!#:>'OQ3~!#:>8F!#:>pQ1!#P$3M!#P$'CO1O2S40!#P$EM!#P$'C!#P$%41O2Q1SQ!se&!wx0~Q40!#S]$=O2S42!vJ+H!sO+xQ42!#P$3HfA!#P$,HfAQ41fQ!#P$0!#<['VfUfKfTfJ!#<[%QO!#<[gJ!#<[,W!#<[+N!#<[,43O2S44fLfK!#<[JI!#<[-O!#<[$45O2S46fQfS!#<[~!#<[0LfKfHfI!#<[;I!#<[;!s@'rfKfRfOfNfP!#<[-KfGQ1!#5w$!#<[0F!#<[/yO2S47!#<[%LfH!#3G%GO2S48!#<^744fLQ46fGQ3y!t?%!#cP$1FQ3zfS!yf+3y!#<P4OQ1SfR!#<P0!s:&!#<P7O!#<P9R!#<P6S!#<P$R!{a-!sO'!#<P0N!t42N!#Ol6N!#Hl$49!#<W-TO2S4:!#<W$4;!uS+1FQ49!#<W-!$9q+!|X&JfK!#<W-!#gH&\!wp%SQ45!#<W6!sw$OQ2NQ43!s;+!tR$<!#<W8JO2Q4:!#<W1X!#<W0YO!#<W:!t$$=!s5+JO!#<W,I!#<WMX!#<W?!#S$$!#<W3T!#4t$>Q2\fY!#<W/4;!yl'!#<W-4<!#<W84=!uT/2`Q4>!#<W247!#<WKZ!#<W/!xO'3fJ!|6&I!uC%!#<QOO!#<Q/O!y~&?!#7Z1ifO!#<T,4@!#<T/4@!#<T<VO2S4A!yE+!s5$BQ1SfQ!#<TKJ!#<T'M!#<T:!yB$CfO!#<T4T!#<T1M!#<T'RQ4C!#<T8I!#<Tt!$5S^!#9i,X!#9i+O!#9i-DO2S4E!$5z$!#9iHJ!#9i-P!#9i%FO2S4GfRfT!#9i~!#9i0MfLfIfJ!#9i;J!#9i;!s@'rfLfSfPfOfQ!#9i-LfHQ1tfG!#9i3G!#9i-48O2S4H!#9i%MfI!|Y&H!#OF94EfMQ4GfHQ48!#OF-H!|=-!sC%!#^/$!sG%48!#9t4PQ1SfS!#9t0!s:&!#9t7P!#9t9S!#9t6T!#9t$S!td/S!#9t6OO2S4IQ!#;,1!#9w14?!#9m-UO2S4J!#9m%!$/g&!#9m$?!#9m-OO!#9m1KfL!#9m-!#{a&\!wt%TQ4F!#9m/q!#9d&D!#3E'!tI$L!#9d8KO2Q4J!#9d1Y!#9d0ZO!#9d:!t$$M!s5+KO!#9d,J!#9dMY!#9d8p!#9[6UO2O2S4NQ2\fZ!#9[0K!yS'!#9[/L!#9[9M!uK/2`Q4N!#9[3H!#9[K[!#9[/K!x=&3fK!|$&JO2S4!yM$P!#9aQP!#9a/P!#O48P!#9^-Q!#9^0Q!#9^<WO2S4R!y?+!s5$S!#Cf%!s3$T!#9aFK!#9a'N!#9a:!y?$U!$:Z$!#9a0U!#9a1N!#9a'SQ4U!#9a8J!#9anQ1!#O53Q!#O5'G!#O5$V!#O5EQ!#O5'G!#O5&WO!#O5$V!#O57V!#Rh$=O2S4X!$6J$!#3g$4X!#O+3LfE!#O+,LfEQ4WfU!#x-2!#;u\M!#;u,Z!#;u+Q!#;u+O2fOfN!#;oJL!#;o'4TO2fTfV!#;b~!#;b0PfOfLfM!#;b;M!#;b;!s@'rfOfVfSfRfT!#;b-OfKQ1!#5/$!#;b0J!#;b/!~D$Y!#;b%PfL!~`&KO2S4Z!#;e6!wB-[!wB,R!#@9-[O2fP!#?a+S!}U&\O2fKQ4O!#O&%s!yw&4PfW!yd,O!#<44!zo$V!#<40!s:&!#<47S!#<49V!#<46W!#<4$!$]D-!sO'!#<40R!t42R!#O&6R!#H&%]!#<;-XO2S4^!#<;%_!uS+1FQ4]!#<;-!$3s+!|V&NfO!#<;-!#fH&\!xM%WQ4\!#<;-3F!#<;&[!#5z'!tI$`!#<;8NO2Q4^!#<;1\!#<;0]O!#<;:!t$$a!s5+NO!#<;,M!#<;M\!#<;73E!#<;6X!#4W$bQ2\f]!#<;0_!yZ'!#<;/`!#<;9a!uK/2`Q4b!#<;3Y!#<;K^!#<;/N!x=&3fN!|Y&MO!#NpTS!#<5/S!yl&c!#7=1ifS!#<8-d!#<80d!#<8<ZO2S4e!y<+!s5$fQ1SfU!#NpKN!#<5'Q!#<5:!y9$gfS!#<54X!#<51Q!#<5'VQ4g!#<58M!#<5r!#8+~!#8+&QfPfMfN!#8+;N!#8+;!s@'rfPfWfTfSfU!#8+-PfLQ1tfK!#8+3K!#8+/!xH$h!#8+%QfM!zQ&L!#Lh8!#8%,\!#8%+S!#8%-iO2fQ!#8%+T!#8%%jO2fLQ4Z!#ME-L!zj-!sC%!#[`$!sG%4Z!#874TQ1SfW!#870!s:&!#877T!#879W!#876X!#87$W!td/W!#876SO2S4kQ!#9H1!#ME2!$0z/YO2S4l!#80%m!uL+!sN%!#80,S!z:'3\!sn$[!x9$!tK&\!xF%XQ4j!#7}/W!#7}&i!}g+!t>$n!#7}8OO2Q4l!#7}1]!#7}0^O!#7}:!t$$o!s5+OO!#7},N!#7}M]!#7}8V!#7}6YO2O2S4pQ2\f^!#7}0m!yH'!#7}/n!#7}9o!uK/2`Q4p!#7}3h!#7}K_!#7}/O!x2&3fO!|R&NO2S4qO2S4r!#8'QT!#8'/T!#M:8T!#8$-s!#8$0s!#8$<[O2S4t!y?+!s5$u!#Av%!#8$IO!#8$'R!#8$:!y<$v!$7T$!#8$0Y!#8$1R!#8$'WQ4v!#8$8N!#8$lQ1!#M53U!#M5'K!#M5$w!#M5EU!#M5'K!#M5&xO!#M5$w!#M57w!#Pf$=O2S4y!$3B$!#3W$4y!#M53PfI!#M5,PfIQ4xfY!#M52!#:<~!#:<%SfRfOfP!#:<;Q!#:<;!s@'rfSfZfWfVfX!#:<-SfOQ1!#37$!#:<0N!#:</!|L$z!#:<%TfP!|h&OO2S4{!#:?A_!#:?+V!#:?-|O2fT!#:?+W!#:?%}O2fOQ4q!tt%!#^L$1FQ4rf[!wq,q!#:14WQ1SfZ!#:10!s:&!#:17W!#:19Z!#:16[!#:1$Z!yc-!sO'!#:10V!t42V!#KB6V!#DT%~!#:8-\O2S50!#:8$51!uS+1FQ4~!#:8-!$/3+!zc&RfS!t'&[!x@$!sD&\!xM%[Q4}!#:C/l!#:C&!$&L+!tI$2!#:C8RO2Q50!#:C1`!#:C0aO!#:C:!t$$3!s5+RO!#:C,Q!#:CM`!#:C8k!#:C6\!~d$54Q2\fa!#:C/51!yZ'!#:C-52!#:C853!uK/2`Q54!#:C3z!#:CKb!#:C/R!x=&3fR!|Y&!$p~$!#:=PW!#:=/W!yl%55!#5J1ifW!#:@,56!#:@/56!#:@<^O2S5!$sX+!s5$8Q1SfY!#:@KR!#:@'U!#:@:!y9$9fW!#:@4\!#:@1U!#:@'ZQ59!#:@8Q!#:@p!#6i5R!#6i;!s@'rfTf[fXfWfY!#6i-TfPQ1tfO!#6i3O!#6i/{O2S5:!#6i%UfQ!y6&P!#J#C`!#6f+W!#6f,5;O2fU!#6f+X!#6f$5<O2fPQ4{!#J#-P!yO-!sC%!#Vf$!sG%4{!#6t4XQ1Sf[!#6t0!s:&!#6t7X!#6t9[!#6t6\!#6t$[!td/[!#6t6!uG$=Q!#8,1!#6w155!#6m-]O2S5!$}:%5!$}:/55!#6m-WO!#6m1SfT!#6m-!#s]&\!xQ%\Q5<!#6m/}!#6m%5;!|W+!tI$!$}19SO2Q5!$}12a!#6m0bO!#6m:!t$$!$}1+SO!#6m,R!#6mMa!#6m8|!#6m6]O2O2S5BQ2\fb!#6m0?!yS'!#6m/!$}$95!$}$25!$}$35:!#6mKc!#6m/S!x=&3fS!|]&RO2S5CO2S5D!#6sQX!#6s/X!#J28X!#6p-E!#6p0E!#6p<_O2S5F!y?+!s5$G!#@f%!#6pIS!#6p'V!#6p:!y<$H!$1r$!#6p0]!#6p1V!#6p'[Q5H!#6p8R!#6pjQ1!#J03Y!#J0'OO1O2S5I!#J0EY!#J0'O!#J0%5!~,$SQ!se&!wr0~Q5I!#M_$=O2S5K!$,^$!#3`$5K!#J03TfM!#J0,TfMQ5Jf]!#J02!#9+4T!#9+;U!#9+'Wf^f[fZf\!#9+-WfSQ1!}t%!#9+0R!#9+-!{1%!${;&XfT!{M&SO2S5M!#9/Ac!#9/+Z!#9/-NO2fX!#9/+[!#9/%OO2fSQ5C!#Ho%k!vk&5Df_!vX,C!#8y4[Q1Sf^!#8y0!s:&!#8y7[!#8y9^!#8y6_!#8y$!#3X,3!sO'!#8y0Z!t42Z!#Ho6Z!#B%%P!#9$-`O2S5Q!#9$%!#mz&!#9$$P!#9$-!$$e+!yJ&VfW!#9$-!#]n&\!xM%_Q5O!#9$-4B!#9$&N!~g+!tI$S!#9$8VO2Q5Q!#9$1d!#9$0eO!#9$:!t$$T!s5+VO!#9$,U!#9$Md!#9$74A!#9$6`!}K%UQ2\fe!#9$0R!yZ'!#9$/S!#9$9T!uK/2`Q5U!#9$3!${ZLf!#9$/V!x=&3fV!|Y&!$iX$!#8zP[!#8z/[!yl&!$W512if[!#8}-!#IL/Q5W!#8}<bO2S5X!y<+!s5$YQ1Sf]!#8}KV!#8}'Y!#8}:!y9$Zf[!#8}4`!#8}1Y!#8}'^Q5Z!#8}8U!#8}n!#6M5V!#6M'Xf_f\f[f]!#6M-XfTQ1tfS!#6M3S!#6M/MO2S5[!#6M%YfU!xr&T!#HSCd!#6J+[!#6J-\O2fY!#6J+\!#6J%]O2fTQ5M!#HS-!{</!sC%!#Sw$!sG%5M!#6X4\Q1Sf_!#6X0!s:&!#6X7\!#6X9_!#6X6`!#6X$_!td/_!#6X6[O2S5^Q!#7i1!#HS2V!#6Q-aO2S5_!#6Q%`!uL+!sN%!#6Q,[O!#6Q1WfX!#6Q-!#nk&\!xQ%`Q5]!#6Q/S!#6Q&\!|;+!tI$a!#6Q8WO2Q5_!#6Q1e!#6Q0fO!#6Q:!t$$b!s5+WO!#6Q,V!#6QMe!#6Q8R!#6Q6aO2O2S5cQ2\ff!#6Q0`!yS'!#6Q/a!#6Q9b!uK/2`Q5c!#6Q3[!#6QKg!#6Q/W!x=&3fW!|]&VO2S5dO2S5e!#6WQ\!#6W/\!#HS8\!#6T-f!#6T0f!#6T<cO2S5g!y?+!s5$h!#@J%!#6TIW!#6T'Z!#6T:!y<$i!$'L$!#6T0a!#6T1Z!#6T'_Q5i!#6T8V!#6ThQ1!#HQ3]!#HQ'S!#HQ$j!#HQE]!#HQ'S!#HQ&kO!#HQ$j!#HQ7j!#K~$=O2S5l!$#?$!#3^$5l!#HQ3XfQ!#HQ,XfQQ5kfa!#HQ2!#8h4X!#8h'[fbf_f^f`!#8h-[fWQ1!}X%!#8h0V!#8h/!zm$m!#8h%\fX!{1&WO2S5n!#8kAg!#8k+^!#8k-oO2f\!#8k+_!#8k%pO2fWQ5d!tt%!#X-$1FQ5efc!v>,d!#8]4_Q1Sfb!#8]0!s:&!#8]7_!#8]9b!#8]6c!#8]$!#3--!sO'!#8]0^!t42^!#H76^!#AI%q!#8d-!w%$r!#8d%s!uS+1FQ5q!#8d-!#{b+!y0&Zf[!#8d-!#[~&\!xM%cQ5!$sy/4f!#8d&o!~K+!tI$t!#8d8ZO2Q5r!#8d1h!#8d0!%&N1!#8d,!t$$u!s5+ZO!#8d,Y!#8dMh!#8d8e!#8d6d!}1%vQ2\fi!#8d0s!yZ'!#8d/t!#8d9u!uK/2`Q5v!#8d3m!#8dKj!#8d/Z!x=&3fZ!|Y&!$a{$!#8^P_!#8^/_!yl&w!#3o1if_!#8a-x!#8a0x!#8a<fO2S5y!y<+!s5$zQ1Sfa!#8aKZ!#8a']!#8a:!y9${f_!#8a4d!#8a1]!#8a'bQ5{!#8a8Y!#8al1rf\fcf`f_fa!#61-\fXQ1tfW!#613W!#61/nO2S5|!#61%]fY!xV&X!#GsCh!#6-+_!#6--}O2f]!#6-+`!#6-%~O2fXQ5n!#Gs-X!xo-!sC%!#R{$!sG%5n!#6<4`Q1Sfc!#6<0!s:&!#6<7`!#6<9c!#6<6d!#6<$c!td/c!#6<6_O2S60Q!#7M1!#Gs2w!#65-eO2S61!#65$6!#3#&!#65$w!#65-_O!#651[f\!#65-!#l_&\!xQ%dQ5~!#65/u!#65&}!{w+!tI$3!#658[O2Q61!#651i!#650jO!#65:!t$$4!s5+[O!#65,Z!#65Mi!#658t!#656eO2O2S65Q2\fj!#65/6!yS+!#65-63!#65864!uK/2`Q65!#653|!#65Kk!#65/[!x=&3f[!|]&ZO2S66O2S67!#6;Q`!#6;/`!#Gs8`!#68,68!#68/68!#68<gO2S69!y?+!s5$:!#@-%!#68I[!#68'^!#68:!y<$;!$#}$!#680e!#681^!#68'cQ6;!#688Z!#68fQ1!#Gq3a!#Gq'WO1O2S6<!#GqEa!#Gq'W!#Gq%6!sZ$SQ!se&!wn0~Q6<!#KD$=O2S6>!#{n$!#3\$6>!#Gq3\fU!#Gq,\fUQ6=fe!#Gq2rf^fefbfafc!#8L-_f[Q1!}<%!#8L0Z!#8L-!zQ%?!#8L%`f\!zm&[O2S6@!#8OAk!#8O+b!#8O,6AO2f`!#8O+c!#8O$6BO2f[Q66!#GW%^!v7&67f!#Jo+66!#8A4cQ1Sff!#8A0!s:&!#8A7c!#8A9f!#8A6g!#8A$f!wn-!sO'!#8A0b!t42b!#GW6b!#@i$6!%eV/hO2S6D!#8H%E!uS+1FQ6!%eV/!#y/+!xn&^f_!#8H-!#[&&\!xM%gQ6B!#8H-58!#8H%6!$xQ+!tI$F!#8H8^O2Q6D!#8H1l!#8H0mO!#8H:!t$$G!s5+^O!#8H,]!#8HMl!#8H757!#8H6h!|o%HQ2\fm!#8H0E!yZ'!#8H/F!#8H9!&Ed-Q2`Q6H!#8H26?!#8HKn!#8H/^!x=&3f^!|Y&!$ZY$!#8BPc!#8B/c!yl&I!#3U1ifc!#8E-J!#8E0J!#8E<jO2S6K!y<+!s5$LQ1Sfe!#8EK^!#8E'a!#8E:!y9$Mfc!#8E4h!#8E1a!#8E'fQ6M!#8E8]!#8Ej!#5u$`f\Q1tf[!#5u3[!#5u/@O2S6N!#5u%af]!xB&\!#GCCl!#5r+c!#5r-OO2fa!#5r+d!#5r%PO2f\Q6@!#GC-\!x[-!sC%!#R/$!sG%6@!#6$4dQ1Sfg!#6$0!s:&!#6$7d!#6$9g!#6$6h!#6$$!%Xy-!sO'!#6$0cO2S6QQ!#791!#6'16I!#5y-iO2S6R!#5y%!%1i&!#5y$I!#5y-!$__+!#5y%_f`!#5y-!#kO&\!xQ%hQ6P!#5y/G!#5y&!%6$+!tI$T!#5y8_O2Q6R!#5y1m!#5y0nO!#5y:!t$$U!s5+_O!#5y,^!#5yMm!#5y8F!#5y6iO2O2S6VQ2\fn!#5y0S!yS'!#5y/T!#5y9U!uK/2`Q6V!#5y3N!#5yKo!#5y/_!x=&3f_!|]&^O2S6!{n$X!#6#Q!$eA/fd!#GC8d!#5|-Y!#5|0Y!#5|<kO2S6Z!y?+!s5$[!#?r%!#5|I_!#5|'b!#5|:!y<$\!#~Q$!#5|0i!#5|1b!#5|'gQ6\!#5|8^!#5|dQ1!#GA3e!#GA'[!#GA$]!#GAEe!#GA'[!#GA&!yy$SQ!se&!wl0~Q6]!#Jj$=O2S6_!#z@$!#3Z$6_!#GA3`fY!#GA,`fYQ6^fi!#GA2sQ1Zfbf^Q1!#?{$!#880^!#88/!z=$`!#88%df`!zY&_O2S6a!#8;Ao!#8;+f!#8;-bO2fd!#8;+g!#8;%cO2f_Q6W!#8;$!#VF$1FQ6Xfk!uj,W!#8,4gQ1Sfj!#8,0!s:&!#8,7g!#8,9j!#8,6k!#8,$j!w\-!sO'!#8,0f!t42f!#G/6f!#@A%d!#84-!}6$e!#84%!sm'!#84$d!#84-!#wc+!x\&bfc!#84-!#Z>&\!s3$fkQ6c!#84/Y!#84&b!}s+!tI$g!#848bO2Q6e!#841p!#840qO!#84:!t$$h!s5+bO!#84,a!#84Mp!#848X!#846l!|]%iQ2\fq!#840f!yZ'!#84/g!#849h!uK/2`Q6i!#843`!#84Kr!#84/b!x=&3fb!|Y&!$VF$!#8-Pg!#8-/g!yl&!#]#12ifg!#81-k!#810k!#81<nO2S6l!y<+!s5$mQ1Sfi!#81Kb!#81'e!#81:!tc$nfg!#814l!#811e!#81'jQ6n!#818a!#81h!#5]'_!#5]/aO2S6o!#5]%efa!x&&`!#FoCp!#5Z+g!#5Z-pO2fe!#5Z+h!#5Z%qO2f`Q6a!#Fo-`!xC-!sC%!#QG$!sG%6a!#5h4hQ1Sfk!#5h0!s:&!#5h7h!#5h9k!#5h6l!#5h$k!td/k!#5h6gO2S6rQ!#6y1!#Fo2j!#5a-mO2S6s!#5a%t!uL+!sN%!#5a,gO!#5a1cfd!#5a-!#jK&\!#:T$lQ6q!#5a/h!#5a&!&aB+!tI$u!#5a8cO2Q6s!#5a1q!#5a0rO!#5a:!t$$v!s5+cO!#5a,b!#5aMq!#5a8g!#5a6mO2O2S6wQ2\fr!#5a0t!yS'!#5a/u!#5a9v!uK/2`Q6w!#5a3o!#5aKs!#5a/c!x=&3fc!|]&bO2S6xO2S6y!#5gQh!#5g/h!#Fo8h!#5d-z!#5d0z!#5d<oO2S6{!y?+!s5$|!#?Z%!#5dIc!#5d'f!#5d:!y<$}!#}1$!#5d0m!#5d1f!#5d'kQ6}!#5d8b!#5dbQ1!#Fm3i!#Fm'_!#Fm$~!#FmEi!#Fm'_!#Fm%7!w>$SQ!se&!wj0~Q6~!#J<$=O2S71!#xv$!#3X$71!#Fm3df]!#Fm,df]Q70fm!#Fm2!#7x&a!#7x/xO2S72!#7x%hfd!zA&cO2S73!#7{As!#7{+j!#7{,74O2fh!#7{+k!#7{$75O2fcQ6x!#FW%Q!ug&6yf!$~P&xQ6x!#7m4kQ1Sfn!#7m0!s:&!#7m7k!#7m9n!#7m6o!#7m$n!wF-!sO'!#7m0j!t42j!#FW6j!#?i$76!#7t-pO2S77!#7t$78!uS+1FQ76!#7t-!#@F+!xF&ffg!#7t-!#YR&\!s3$foQ7!%f[/5z!#7t%74!}[+!tI$9!#7t8fO2Q77!#7t1t!#7t0uO!#7t:!t$$:!s5+fO!#7t,e!#7tMt!#7t8y!#7t6p!|G%;Q2\fu!#7t/78!yZ'!#7t-79!#7t87:!uK/2`Q7;!#7t272!#7tKv!#7t/f!x=&3ff!|Y&eO2S7<O!#FZR!#E}/fk!yo&!#302ifk!#7t,7>!#7t/7>!#7t<rO2S7?!y?+!s5$@Q1Sfm!#7tKf!#7t'i!#7t:!y<$Afk!#7t4p!#7t1i!#7t'nQ7A!#7t8e!#7tf!#5N$73O2S7B!#5N%ife!ws&d!#FHCt!#5K+k!#5K-CO2fi!#5K+l!#5K%DO2fdQ73!#FH-d!x1-!sC%!#P`$!sG%73!#5Y4lQ1Sfo!#5Y0!s:&!#5Y7l!#5Y9o!#5Y6p!#5Y$!%6U-!sO'!#5Y0kO2S7EQ!#6j1!#5\17!&o4/qO2S7F!#5R%G!uL+!sN%!#5R,kO!#5R1gfh!#5R-!#QA&\!#:E$pQ7D!#5R-6:!#5R&C!{9+!tI$H!#5R8gO2Q7F!#5R1u!#5R0vO!#5R:!t$$I!s5+gO!#5R,f!#5RMu!#5R769!#5R6qO2O2S7JQ2\fv!#5R0G!yS'!#5R/H!#5R9I!uK/2`Q7J!#5R3B!#5RKw!#5R/g!x=&3fg!|]&fO2S7KO2S7L!#5UQl!#5U/l!#FH8l!#5R-M!#5R0M!#5R<sO2S7!$e7+!s5$O!#?K%!#5RIg!#5R'j!#5R:!y<$P!#{z$!#5R0q!#5R1j!#5R'oQ7P!#5R8f!#5R`Q1!#FF3m!#FF'cO1O2S7Q!#FFEm!#FF'c!#FF&RO2Q1SQ!se&!wh0~Q7Q!#Ik$=O2S7S!#we$!#3V$7S!#FF3hfa!#FF,hfaQ7Rfq!#FF2!#7f$<O!#F3&kfgQ7K!#7\Aw!#7\+n!#7\-TO2fl!#7\+o!#7\%UO2!s|%!#F%$r!uJ&7Lfs!u7,K!#7N4oQ1Sfr!#7N0!s:&!#7N7o!#7N9r!#7N6s!#7N$r!w%-!sO'!#7N0nO2S7V!sw0n!#F+6n!#?;%W!#7X-tO2S7X!#7X%Y!uV+1FQ7W!#7X-!#u0+!x+&jfk!#7X-!#Xg&\!wj%sQ7U!#7X/L!#7X&T!}?+!tI$Z!#7X8jO2Q7X!#7X1x!#7X0yO!#7X:!t$$[!s5+jO!#7X,i!#7XMx!#7X8K!#7X6t!|,%\Q2\fy!#7X0Y!y]'!#7X/Z!#7X9!%/%-Q2`Q7\!#7X2!{z&!tU$!#7`Iz!#7`/j!xE&3fj!#7`%iO2S7!t[$!#7]Oo!#7]/o!yw&!%Q?12ifo!#7`-!$O#/Q7_!#7`<vO2S7`!yG+!s5$aQ1Sfq!#7`Kj!#7`'m!#7`:!yD$bfo!#7`4t!#7`1m!#7`'rQ7b!#7`8i!#7`c!#5#6x!#5#+o!#5#-cO2fm!#5#+p!#5#%d!#TA$!xI$gO2S7e!#Eg-!#lW-fhQ7eO!#Op$!sG%7e!#5?4pQ1Sfs!#5?0!s:&!#5?7p!#5?9s!#5?6t!#5?$s!td/s!#5?6o!t42o!#Ed4^!#52-uO2S7f!#52%!$7y&!#52$^!#52-oO!#521kfl!#52-!#hE&\!s3$ftQ7d!#52/[!#52&c!zi+!tI$h!#528kO2Q7f!#521y!#520zO!#52:!t$$i!s5+kO!#52,j!#52My!#528Z!#526uO2O2S7jQ2\fz!#520g!yP'!#52/h!#529i!uK/2`Q7j!#529e!#52M{!#52/k!xE&3fk!{g&jO2S7kO2S7l!#55Qp!#55/p!#El8p!#52-!'Mu07m!#52<wO2S7!&W^+!s5$!#?6&!}z$p!#55Fk!#55'n!#55:!yG$q!#zb$!#550u!#551n!#55'sQ7q!#558j!#55^Q1!#Em3q!#Em'g!#Em$r!#EmEq!#Em'g!#Em&sO!#Em$r!#Em7r!#I8$=O2S7t!#vK$!z&%7t!#Em3lfe!#Em,lfeQ7sfu!#Em0!#7I6z!#7I+q!#7I+O2fo!u2&7pO2fjQ7!%$3%!#Sa$1FQ7lfw!t_,k!#6|4sQ1Sfv!#6|0!s:&!#6|7s!#6|9v!#6|6w!#6|$!#oX-!sO'!#6|0r!t42r!#E:6r!#>A%u!#7--xO2S7v!#7-%w!uS+1FQ7u!#7--!#sS+!wQ&nfo!#7--!#WY&\!s3$fw!#:3%!'tT%!#75'm!#75%!wU+r!wU,!|~+!tb$x!#7G8nO2Q7v!#7G1|!#7G0}O!#7G:!t$$y!s5+nO!#7G,m!#7GM|!#7G8l!#7G6x!{k%zQ2\f}!#7G0w!ys'!#7G/x!#7G9y!uK/2`Q7z!#7G9k!#7GM~!#7G/n!x^&3fn!#7G%!$P#$!#7AP!%j[/fs!z5&{!~Y2ifs!#7D-|!#7D0|!#7D<zO2S7!$c{+!s5$~Q1Sfu!#EPKn!#7A'q!#7A:xO2S80fs!#7A4x!#7A1q!#7A'vQ80!#7A8m!#7Ab!~F%l!v`-fl!wi&kO2S81O!#NB$!sQ%81!#4X4tQ1Sfw!#4X0!s:&!#4X7t!#4X9w!#4X6x!#4X$!&i8-!sO'!#4X0s!t42s!#DV4{!#4N-yO2S82!#4N$8!tq'!#4N${!#4N-sO!#4N1ofp!#4N-!#fS&\!s3$fxQ1Sft!#4N4|!#4N2s!#4N5!tb$4!#4N8oO2Q82!#4N1}!#4N0~O!#4N:!t$$5!s5+oO!#4N,n!#4NM}!#4N8{!#4N6yO2O2S86Q2\!~l$!tj,83!yi'!#4N-84!#4N885!uK/2`Q86!#4N881!#4NLp+01@!#4Q/o!xa&3fo!{f&nO2S87O2S88!#4WQt!#4W/t!#Dr8t!#4T,89!#4T/89!#4T<{O2S8:!yJ+!s5$;!#>k%!#4TIo!#4T'r!#4T:!yG$<!#xz$!#4T0y!#4T1r!#4T'wQ8<!#4T8n!#4T\Q1!#Dm3u!#Dm'kO1O2S8=!#DmEu!#Dm'k!#Dm%8>O2Q1SQ!se&!wd0~Q8=!#H6$=O2S8?!#t^$!z$%8?!#Dm3pfi!#Dm,pfiQ8>fy!#c\1!#`=$1FQ88f!$'r+87!#6P4wQ1Sfz!#6P0!s:&!#6P7w!#6P9z!#6P6{!#6P$z!uf-!sO'!#6P0v!t42v!#D&6v!#<s$8@!#6Z-|O2S8A!#6Z%B!uS+1FQ8@!#6Z-!#q5+!vf&rfs!#6Z-!#Ut&\!s3$f{!#9_%!#6Z17@!#6Z2v!#6Z5!tb$C!#6Z8rO2Q8A!#6Z0p+01A!#6]/p+01BO!#6`:!t-$D!s5+rO!#6`,q!#6`L!tE%!#6c67?!#6c6|!{1%EQ2\!tn%!#6f/B!z#'!#6f/C!#6f9!'-4-Q2`Q8E!#6f97!#6fPC!#6f/r!xm&3fr!#6f%!#uN$8F!#6cQw!#6c/w!zG&G!~$2ifw!#6f-!'PN/Q8H!#6f<~O2S8I!yV+!s5$JQ1Sfy!#6fKr!#6f'u!#6f:!yM$Kfw!#6f4|!#6f1u!#6f'zQ8K!#6f8q!#6f`!w]%p!w]&oO2S8LO!#Lt$!xk%8L!#4[4xQ1Sf{!#4[0!s:&!#4[7x!#4[9{!#4[6|!#4[${!tn/{!#4[6w!t42w!#4[38G!#4Q-}O2S8M!#4Q%!&w;&!#4Q$G!#4Q-!%8q+!#4Q%sft!#4Q-!#dq&\!s3$f|Q1Sfx!#4Q4O!#4Q2w!#4Q5!tb$O!#4Q8sO2Q8M!#4Q4B!#4Q3!'l01!#4Q,!t-$P!s5+sO!#4Q,r!#4QPB!#4Q8N!#4Q6}O!~=$Q!#4Q%C!#4Q0N!yu'!#4Q/O!#4Q9!%yw-Q2`Q8Q!#4Q9L!#4QPD!#4Q/s!xm&3fs!{r&rO2S8RO!#QgR!%?$/fx!#D68x!#4N-!&OU/Q8S!#4N;!#F?$2S8!#vZ'!s8+U!#>}%!#4TIs!#4T'v!#4T:!yP$V!#w2$!#4T0}!#4T1v!#4T'{Q8V!#4T8r!#4TZQ1!#D:3y!#D:'o!#D:$W!#D:Ey!#D:'o!#D:&XO!#D:$W!#D:7W!#GY$=O2S8Y!#rd$!z%%8Y!#D:3tfm!#D:,tfmQ8Xf}!$$p2FQ8Ff~!sn,R!#6W4{Q1Sf~!#6W0!s:&!#6W7{!#6W9~!#6W5!yB$!#6Z$~!uc-!sR'!#6Z0z!t72z!#D76z!#<n%Z!#6d,!#Az%S8[!#6g%!%~,&!#6g$Z!#6g-!#oc+!vf&vfw!#6g-!#UX&\!s3$!u6%!#9o$!#6j2a!#6j2z!#6j4!th+]!#6m8vO2Q8[!#6m4E!#6m3FO!#6m9!t1+^!#6p'vO!#6p,u!#6pPE!#6p8`!#6p5!tH&O2S8_!#6s%F!#6s0\!#32%Q!#6v2]!#6v9!s4-!#6v$_!#6v9R!#6vPG!#6v/v!x|&3fv!#6v%uO2S8`!#6vS!'C^/f{!zY&!&?,12if{!#6y-b!#6y0b!#6y?!sw$c!ye/!s8$dQ1Sf}!#6yKv!#6y'y!#6y9!y\+ef{!#6|3!xW'!#7#-y!#7#'~Q8e!#7#8u!#7#^1x!wb&sO2S8!+5t5|Q1S!}V&!#4i-!s=,!#4l7|!#4l8!sX&!#4o7AQ2?O2!{1-!#51-!#4u4{!t@2{!#DQ4a!#4k1BO2S8g!#4k%!%%3&!#4k$a!#4k-!#hQ+!#4k%wfx!#4k-!#do&\!s3$!u2%1Sf|!#4k4o!#4k2{!#4k8!th$i!#4k8wO2Q8g!#4k4F!#4k3!#MC1!#4k0!t1$j!#4k'wO!#4k,v!#4kPF!#4k8n!#4k9BO2O2S8k!#4k%G!#4k0h!{]&Q!#4k2i!#4k9!$z0-Q2`Q8k!#4k9f!#4kPH!#4k/w!x|&3fw!|/&vO2S8l!#4kS!#no/f|!#Dc8|!#4h-!$#g08m!#4h?DO2S8n!yb/!s8$o!#?T%!#4hIw!#4h'z!#4h=!yY$p!#vE$!#4h3B!#4h1z!#4h&!}x%8p!#4k8v!#4kXQ1!#Dj3}!#Dj's!#Dj$q!#DjE}!#Dj's!#Dj&rO!#Dj$q!#Dj7q!#H/$=O2S8s!#q~$!z0%8s!#Dj3xfq!#Dj,xfqQ8r!vI%!$F_38`!#6x3!vV%!#6d$C!#6{/!s@1!#6~6!sH%!#7%;C!#7%9D!#7%'C!un-!sX-!#7%0~!tC1f~!#Dx6~!#=E%t!#731EO2S8u!#73%!#b{&!#73$t!#73-!#ol+!vt&zf{!#73-!#VK&\!s3$!u<%!#:P'!#762~!#762~!#768!tk$w!#768zO2Q8u!#764I!#763JO!#76=!t1$x!#76'zO!#76,y!#76PI!#768}!#769E!{N%y!#76%J!#760v!va$!sr,!#76'w!#769x!uZ/2`Q8y!#769l!#76PK!#76/z!y#&3fz!#76%!$Ir$!#73O!y+$!#6\-!y=%!z_%!$<^12i!sC&!#7?+!'b>08{!#7??!{>$|!yk/!s8$}!z[&B!#7BKz!#7B'}!#7B=!ye$~p!#At%!#7E4E!#7E1}!#7E-CQ8!'bS9y!#7E]!#4v,A!ul&D!#4v3!s@,!#4v:A!#4v<D!#4v9E!#4v'!#i{-!sX-!#4v/p!#MT,!#6>0!#E#2z!#4r1FO2S9!&e[%91O!#4r-z!#4r,!t/&O!#4u/{f|!#4u-!#el&\!s3$!u;%!v8%A!#4u38;!#4u1!t}%!#4x7!tq$2!#4x8{O2Q90!#4x4J!#4x3!'qe+!#4x5!t1$!&f4+{O!#4x,z!#4xPJ!#4x78:!#4x9FO2O2S94!#4x%K!#4x/9!u0$EO!#4x392!#4x893O!#4x094!#4x8!#4-$!#gr$!#5#ML!#5#/{!y4&3f{!sw&zO2S95!#5&VA!#5&2A!#E=7!s@&!#5#'9!&f[096!#5#?HO2S97!yr/!s8$8!#@1+!#5#I{!#5#'~!#5#=!yl$9p!#J;%!#5#4F!#5#1~!#5#-DQ9!&fp9z!#5#VQ1!#ED2p+01B!#EG'wO1O2S9:!#EGD!s^%!#EJ&w!#EJ%9;O2Q1SQ!sh&!w|0~Q9:!#Hn$=O2S9<!#s4$!zJ%9<!#EJ3|fu!#EJ,|fuQ9;!vM%!#EJ0!#7D-C!tg&F!#7D3!s@,!#7D:D!#7D<G!#7D9H!#7D'!%df-!sX-!#7D3C!tF5C!#EB5!s>&CO2S9=!#7Q1IO2S9!&f?%9!&f?/9=!#7Q1!#q%+!vr&!#<E%!#7T+p!#WK,\!s6'!uQ%!#;-'!#7Z2J!#7Z5C!#7Z8!tz$!&fp9~O2Q9>!#7Z4M!#7Z3!,#[3!#7Z-!t1$!&fy+~O!#7Z,}!#7ZP!,#M7Q8I!#7Z9!,#B$9B!#7Z%!,#@09?!vd$!sr,!#7Z'@!#7Z9!&g,29B!#7Z8!#6W$!#7SL!+~o0~!y6&3f~!#7S%!$Is$!#7PSD!#7P2!+~\$S9!#x61!#7S$D!#7S-!+eC09D!#7S?KO2S9E!yk/!s8$F!~H,!#7SI~!#7S&p!#5H$!#7V;!yh$Gp!#BR%!#7V4I!#7V0!su$!#7Y-GQ9!+e^9}!#7Ybp!#DA$!#4V:H!#4V9I!#4V'!'f_-!sX-!#4V3D!tF5D!#4V39C!#4I1JO2S9H!#4I%!$}C%!#4I%C!#4I1!+R^+f!se+@p+01A!#4L1!{}'!#4L&A!uG%!xl%E!#4L4U!#4L5D!#4L8!t}$J!#4L7p!#5n%9H!#4O4N!#4O3!'gJ+!#4O5!t4$K!s8/@O!#4R,~!#4RPN!#4R8T!#4R9JO2O2S9L!#4R%O!#4R0Ip!#UD%!#4R2J!#4R9!+dt-Q2`Q9L!#E->!#hL$!#4YMP!#4Y-!wI'!zj+!+|2&~O2S9M!#4bVE!#4b2E!#E4;E!#4_-N!#4_0N!#4_?LO2S9O!y~/!s8$P!zq&G!#4_J!uv'!#4b'C!#4b=!y{$Qp!#xX&!#4b3J!#4b4C!#4b-HQ9Q!#4b8~!#4bTQ1!#E;6F!#E;'{!#E;$R!#E;HF!#E;'{!#E;&SO!#E;$R!#E;7R!#Hf$=O2S9T!#sr$!zW%9T!#E;2p+01Afy!#E>+!s7&Q9!tI$J!#EA2!#DB0!#7,:K!#7,9L!#7,'!|V/!sX-!#7,3G!vk1!tF&!#D]7!+{/%9U!#7:1MO2S9V!#7:%!'\0&!#7:$U!#7:1!+ne2p+0!#Gc$D!#7:1!+nn-!s6$!uT%!wv%H!#7:4d!#7:5G!#7:8!t}$X!#7:;CO2Q9V!#7:4Q!#7:3!+o>;!t4+Y!s8/!~e$!#7:%p!$EG&!#7=L!+oJ88c!#7=9!+oD$9Z!#7=%!+oG09W!vm$!sr,!#7='X!#7=9Y!u`/2`Q9Z!#Di9M!#76PS!#762CO!#76,!+o[%p!#uo&!#76TH!#762!+o^$S9[O!#795!+od-9!&d7/Q9\!#79?OO2S9]!y}/!s8$^!zp&J!#79NC!#79-F!#79=!yz$_p!#BS%!#794M!#794F!#79-KQ9_!#797!w7%!#7<_p!#4<$!#4T7M!#4T'!']u-!sX-!#4T3H!t'5H!#D[4[!#4G1NO2S9`!#4G%aO!#4G-[!#4G1!+G9+!#4G+Dp+01E!#4G1!#^b%!#4G'E!uG%!xU%I!#4G4o!#4G5H!#4G8!t}$b!#4G;DO2Q9`!#4G4R!#4G3!'^`'!#4G6!t4$c!s8/DO!#4G0C!#4GPR!#4G8!$$p:NO2O2S9d!#4G%S!#4G0ap!#TN%!#4G2b!#4G9!&UF-Q2`Q9d!#D^=p!#h''!#4QMT!#4Q2DO!#4Q,D!t$,CO2S9e!#4TVI!#4T2I!#Dd;I!#4Q-!&q009f!#4Q?PO2S9g!z//!s8$h!zz&K!#4QND!#4Q-G!#4Q=!z+$!u/%!#4Q7N!#4Q4G!#4Q-LQ9i!#4Q;C!#4QRQ1!#De6J!#De&p!y5$1O2S9j!#DhHJ!#Dh&!sa+O2S9!&qG%9!&qG79jp!#HE&=O2S9l!#sV$!zg%9l!#Dn6Ef}!#Dn0Ef}Q9k!v^%!#Dn<N!#6}9P!#6}'!+bu-!s6$!#6}9K!vY1!s9$!#DS9!+oE%9m!#721QO2S9n!#72%!%9P&!#72$m!#721!+c62p+01Gp+01H!#721!+c?-!s6$!uT%!wa%L!#724}!#725K!#728!t}$p!#72;GO2Q9n!#724U!#723!+cg;!t4+q!s8/!+cm-p!#=F$!#72N!+cs88|!#729!+cm$9r!#72%!+cp09o!vm$!sr,!#72'p!#729q!u`/2`Q9r!#DS9e!#7$PW!#7$2!+d%'!s3$!#7$+!+ya%!#6}RL!#6}2!+d/$S9sO!#7$5!+d5-9!$t]/Q9t!#7$?SO2S9u!y}/!s8$v!zp&N!#7$NG!#7$-J!#7$=!yz$wp!#BK%!#7$4Q!#7$4J!#7$-OQ9w!#7$;F!#7$V!x$+Q!#47'P!s@2P!#479!#Ky&!#E;0!#D62s!#4&1RO2S9x!#4&%!%1%%!#4&%s!#4&1LO!#4&4Hp+01I!#4&1!%`w&!#4&&I!uG%!x8%M!#4&398!#4&5L!#4&8!t}$z!#4&;HO2Q9x!#4&4V!#4&3WO!#4&=!t4${!s8/HO!#4&0G!#4&PV!#4&797!#4&9RO2O2S9|!#4&%W!#4&0!zF$QO!#4&4z!#4&9!$i^-Q2`Q9|!#D6A!#gE$!#44MX!#442HO!#44,H!t$,!y}$}!#47VM!#472M!#D6;M!#44-~!#440~!#44?TO2S:0!z//!s8$1!zz&O!#44NH!#44-K!#44=RO2S:!#v{+!#443R!#444K!#44-PQ:2!#44;G!#44PQ1!#D46N!#D4-DO1O2S:3!#D4HN!#D4-D!#D4%:4O2Q1SQ!sk&!x00~Q:!#J[$O!#D4%:5!#r0$!ze%:5!#D46Ip+01B!#D70!s:%Q:4!vb%!$dX3!y\%S!#6f'!+jD-!s@&!#6f7O!vD1!s9$!#Cw9!+cP%:6!#6s1UO2S:!&&v%:!&&v/:6!#6s1!+Wg2p+01Kp+01L!#6s1!+Wp-!s6$p+01T!wL&P!#6s4F!#6s5O!#6s8!t}$9!#6s;KO2Q:7!#6s4Y!#6s3!+XI;!t4+:!s8/!+XO-p!$DP&!#6sL!+XU89E!#6s9!+XX$:;!#6s%!+X[0:8!vm$!sr,!#6s&:!&'p9:!&'p2:;!#Cw9}!#6iP[!#6i2!+Xl'!s3$!#6i+!+ml%!#6fRP!#6f2!+Xr$S:<O!#6i5!+Xx-:=!#6i/:=!#6i?WO2S:>!y}/!s8$?!zp&R!#6iNK!#6i-N!#6i=!yz$@p!#B4%!#6i4U!#6i4N!#6i-SQ:@!#6i;J!#6iT!w~+T!#3s9!#K%&!#3s,P!#3s3:<!#3f1VO2S:!%5@%:!%5@/:<!#3f1PO!#3f4Lp+01M!#3f1!%v>&!#3f&!sd$U!wt&Q!#3f4P!#3f5P!#3f8!t}$C!#3f;LO2Q:!%5^5Z!#3f3!#i/1!#3f0!t4$D!s8/LO!#3f0K!#3fPZ!#3f8O!#3f9VO2O2S:!%5j&[!#3f0Bp!#S%%!#3f2!%5m9:!%5m2:E!#C[A!#fE$!#3pM\!#3p2LO!#3p,L!t$,KO2S:F!#3sVQ!#3s2Q!#C[;Q!#3p-!,s+/Q:G!#3p?XO2S:H!z//!s8$!$-D&S!#3pNL!#3p-O!#3p=!z+$Jp!#us&!#3p3V!#3p4O!#3p-TQ:J!#3p;K!#3pNQ1!#CY6R!#CY-H!#CY$K!#CYHR!#CY-H!#CY&!y3$SQ!sk&!x-0~Q:Kp!#G8&=O2S:M!#pl$!zc%:M!#CY6Mp+01F!#CY0!s:%Q:L!v`%!#CY9V!#6J9S!v&1!s9$!#C?9!+Ww%:N!#6W1YO2S:O!#6W%!#7B&!#6W$N!#6W1!#n#+!uJ,Op+01P!#6W1!+Mu-!s6$p+01X!w2&T!#6W4^!#6W5S!#6W8!t}$Q!#6W;OO2Q:O!#6W4]!#6W3!+NN;!t4+R!s8/!+NT-p!$B;&!#6WL!+NZ89]!#6W9!+N]$:S!#6W%!+N`0:!vm%!sr,!#6W'Q!#6W9!#I~-Q2`Q:S!#6W8!#5H$!#6ML_!#6M2!+Nq'!s3$!#6M+!$GW$!#6JST!#6J2!+Nw$S:TO!#6M5!+N}-:!,nK0:U!#6M?[O2S:V!y}/!s8$W!zp&V!#6MNO!#6M-R!#6M=!yz$Xp!#HR%!#6M4Y!#6M4R!#6M-WQ:X!#6M;N!#6MR!#3Y'!#J/&!#3Y,T!#B}4T!#3L1ZO2S:Y!#3L%!'}p&!#3L$T!#3L1!x&,!#3L+!{8$Q!#3L1!,v#&!#3L&Q!v4$!wZ&U!#3L4h!#3L5T!#3L8!t}$[!#3L;PO2Q:Y!#3L4^!#3L3!'O%+!#3L5!t4$\!s8/PO!#3L0O!#3LP^!#3L8g!#3L9ZO2O2S:]!#3L%_!#3L0!vr$YO!#3L4[!#3L9!'4S-Q2`Q:]!#B}A!#e4$!#3VM`!#3V2PO!#3V,P!t$,OO2S:^!#3YVU!#3Y2U!#B};U!#3V-!&5m0:_!#3V?\O2S:`!z//!s8$a!zz&W!#3VNP!#3V-S!#3V=!z+$bp!#tE&!#3V3Z!#3V4S!#3V-XQ:b!#3V;O!#3VLQ1!#B{6V!#B{-L!#B{$c!#B{HV!#B{-L!#B{&dO!#B{$c!#B{7cp!#FX&=O2S:e!#o<$!za%:e!#B{6Qp+01J!#B{0!s:%Q:d!v^%!#B{1!#60&!+V$1p!xP$!#Bc8!+O@%:f!#6=1]O2S:!%5U%:!%5U/:f!#6=1!#lT+!u2,!#B6$!#6=1!+FN-!s6$p+01\!vr&X!#6=4v!#6=5W!#6=8!t}$i!#6=;SO2Q:!%5m5a!#6=3!+G#;!t4+j!s8/!+G,-p!$@5&!#6=L!+G389u!#6=9!+G6$:!%5s&!+G90:h!vm$O!#6=4!%5s9:!%5s2:!%5s9!#5-$!#63Lc!#632!+GJ'!s3$!#63+!$EW$!#60SX!#602!+GP$S:lO!#635!+GV-:!%6,0:!%6,@_O2S:!%6,/!s8$o!zp&Z!#63NS!#63-V!#63=!yz$pp!#Gv%!#634]!#634V!#63-[Q:p!#63;R!#63X!ve&!#BQ2l!#3:1^O2S:q!#3:%!&2]&!#3:$l!#3:1XO!#3:4!s'$U!#3:1!'D9&!#3:&U!uz$!wH&Y!#3:3:1!#3:5X!#3:8!t}$s!#3:;TO2Q:q!#3:4b!#3:3!,&p1!#3:0!t4$t!s8/TO!#3:0S!#3:Pb!#3:7:0!#3:9^O2O2S:u!#3:%c!#3:0rp!#QA%!#3:2s!#3:9tO!#3:1u!#BQA!#d&$!#3DMd!#3D2TO!#3D,T!t$,SO2S:v!#3GVY!#3G2Y!#BQ;Y!#3D-!%n5/Q:w!#3D?`O2S:x!z//!s8$y!zz&[!#3DNT!#3D-W!#3D=!z+$zp!#rw&!#3D3^!#3D4W!#3D-\Q:z!#3D;S!#3DJQ1!#BO6Z!#BO-P!#BO${!#BOHZ!#BO-P!#BO&|O!#BO${!#BO7{p!#F&&=O2S:}!#ml$!z_%:}!#BO6Up+01N!#BO0!s:%Q:|!v\%!$@;<Z!#B?9!+Hh%:~!#6'1aO2S;!%2m%;!%2m/:~!#6'1!+@12p+01Wp+01X!#6'1!+@:-!s6$p+01`!vb&\!#6'4?!#6'5[!#6'8!t}$2!#6';WO2Q;!%2|5e!#6'3!+@k;!t4+3!s8/WO!#6'0V!#6'P!+@w8:>!#6'9!+@z$;!%3&&!+@}0;!u6$`O!#6'3;2!#6'8;!%3&2;!%3&9!#4t$!#5yLg!#5y2!+A6'!s3$!#5y+!$CC$!#5vS\!#5v2!+A<$S;5O!#5y5!+AB-;!%3+0;!%3+@cO2S;!%3+/!s8$!%3+&^!#5yNW!#5y-Z!#5y=!yz$9p!#GR%!#5y4a!#5y4Z!#5y-_Q;9!#5y;V!#5yN1FQ;5!~u2bO2S;!,qa%;!,qa/;5!~u2\O!~u5!~P$Y!~u2Y!~u2Y!u]$!w'&]!~u5I!~u6\!~u9!t}$<!~u<XO2Q;:!~u5f!~u4!'EB+!~u6!t4$=!s8/XO!~u1W!~uQf!~u9H!~u:bO!~u$>!~u&g!~u1;p!#PX%!~u3!,rI9;=!~u3>!#AzA!#c#$!#3#Mh!#3#2X!#3#-X!t$,WO2S;?!#3&V]!#3&2]!#Az;]!#3#-!,rp0;@!#3#?dO2S;A!z//!s8$B!zz&_!#3#NX!#3#-[!#3#=!z+$!v<$]!#3#7b!#3#4[!#3#-`Q;C!#3#;W!#3#HQ1!#Ax6^!#Ax-TO1O2S;D!#AxH^!#Ax-T!#Ax%;EO2Q1SQ!sk&!x$0~Q;Dp!#EQ&=O2S;F!#lM$!z]%;F!#Ax6Yp+01R!#Ax0!s:%Q;E!vZ%!#yF9!uQ'!#5c/!x[$GQ2!$vt'!#5`$!sX%!+Bh$!#5j1!+9w2p+01[p+01\!#5j1!+:$-!s6$!t>$!vK&`!#5j4W!#5j5_!#5j8eO2S;H!#5j;[O2!s5/!sT$I!#5y4i!#5y3!+:h;!sm+J!s8/!+:n-p!$;r&!#5yL!+:t8:V!#5y9!+:w$;K!#5y%!+:z01SQ;I!x5$!w+$O!#6%4!'3U9;JO!#6%1K!#6%8!#4r$!#5wLk!#5w2!+;;'!s3$!#5w+!$AD$!#5tS`!#5t2!+;A$S;LO!#5w5!+;G-;!'3o0;M!#5w?gO2S;N!z</!s8$O!{/&b!#5wN[!#5w-^!#5w=!z&$Pp!#G3%!#5w4e!#5w4^!#5w-cQ;P!#5w;Z!#5wM!#AN$L!~b2`O!~b5!zS$]!~b2]!~b2]!u3$!vY&a!~b5a!~b6`!~b9fO2S;!$+C<\!~b1!sT$R!~b5j!~b4!'@W+!~b6!sm$!s80\O!~b1[!~bQj!~b9!&,O:fO!~b$T!~b&k!~b4R!~b+e!~b6!$+Z9;S!~b3T!#AeA!#b;$!~lNl!~l3\!~l/\!t$,[O2S;U!~oWa!~o3a!#Ae;a!~l/V!~l1V!~l@hO2S;W!zF/!s8$!$4V&c!~lO\!~l/_!~l>!z4$!#Jq$!~l8f!~l5_!~l/dQ;Y!~l<[!~lGQ1!#Ac6b!#Ac-X!#Ac$Z!#AcHb!#Ac-X!#Ac&[O!#Ac$Z!#Ac7!#Yw'!#Ac$\!#kM$!z[%;\!#Ac6]p+01V!#Ac0!s:%Q;[!vX%!#\]1!#A4,b!#A46!+Bc2!w2$p+01`!#5P1!#Wk%!#5P'`p+01!$|7&d!#5P4!%+36c!#5P8iO2S;]!#5P;_!#5P0!sT$^!#5P4m!#5P3!+4Y;!sm+_!s8/!+4_-p!$9g&!#5PL!+4e8:!%+B:!+4h$;`!#5P%n!#5P3^!#5P'!+4v5;]!#5P9!+{_-Q2`Q;`!#A49U!#5FPo!#5F2!+5+'!s3$!#5F+!$?9$!#5CSd!#5C2d!#5C;!+55-;!#5{/Q;a!#5C?kO2S;b!z9/!s8$c!{+&f!#5CN_!#5C-b!#5C=!z#$dp!#FD%!#5C4i!#5C4b!#5C-gQ;d!#5C;^!#5CJ!~=-!}p$a!~=2a!~=2a!ti$!v7&e!~=5y!~=6d!~=9jO2S;e!~=<`!~=1!sT$f!~=5n!~=4!';Z+!~=6!sm$g!s8/`O!~=1_!~=Qn!~=9x!~=:jO!~=$h!~=&o!~=4f!~=+i!~=6e!~=:!-w_2;h!#@gA!#a$$!~GM20!~G3`!~G/`!t$,_O2S;i!~JWe!~J3e!~J<e!~J/!-x-0;j!~J@!sX$k!zF/!s8$l!{9&g!~JO`!~J/c!~J>!z4$mp!#o+&!~J4j!~J5c!~J/hQ;m!~J<_!~JEQ1!#@e6f!#@e-\!#@e$n!#@eHf!#@e-\!#@e&oO!#@e$n!#@e7np!#D:&=O2S;p!#is$!zY%;p!#@e6!t+$Z!#@e0!s:%Q;o!vV%!#[J1!sb,b!vc%!#4|0!+,=-!s6$p+01!xi'h!#4|3;!%$86g!#4|8mO2S;q!#4|;c!#4|0!sT$r!#4|321!#4|222O!#4|=!sm$s!s8/!+-'-!u}$!#4|O21!#4|7;!%$G:!+-4$;t!#4|$22!#4|3r!#4|'!+-B5;q!#4|9!'Mf-Q2`Q;t!#@;9i!#4rP3!#4r2!+-P'!s3$!#4r+!#F|$!#4oSh!#4o2h!#4o;!+-Y-;u!#4o0u!#4o?oO2S;v!z9/!},%p+01j!#4lNc!#4l-f!#4l=!y|$wp!#EH%!#4l4m!#4l4f!#4l-kQ;!%5M<b!#4lH!}y+e!}y2e!tP$!uv&i!}y5B!}y6h!}y9nO2S;!'B71;G!}m/!sH$y!}m52!}m43O!}m>!sm$z!s8/dO!}m1c!}mQ2!}m9A!}m:nO!}m${!}m&3!}m4y!}m+m!}m6!'B`9;z!}m3{!#?kA!#_E$!}wN4!}w3d!}w/d!t$,cO2S;|!}zWi!}z3i!}z<i!}z/}!}z1}!}z?20O2S;~!z:-20!}z+k!}zOd!}z/g!}z>nO2S<!{c$i!}z8n!}z5g!}z/lQ<0!}z<c!}zCQ1!#?f6j!#?f-`O1O2S<1!#?fHj!#?f-`!#?f%<!t8$SQ!sk&!ww0~Q<!#F4'2=O2S<3!#ga$!zT%<3!#?f6ep+01^!#?f0!s:%Q<!#KC%!#?f1!#4T&!+4p-p+01h!xR$!u3&l!#4T4O!#4T5k!#4T72!vE$4!#?O;gO!#?O-!sT%5!#4`45!#4`36O!#4`<!sm%6!#4`-!+#2-p!$4O&!#4`L5!#4`8N!#4`82!xO&7!#4`%6!#4`2<5!#4`&!|X%!#4`0<!'Br9<6!y:0`Q<7!#?O9|!#4VP7!#4V2!+#W'!s3$!#4V+!$9y$!#4SSl!#4S2l!#4S;!+#`-<!,/80<8!#4S?3O2S<9!z9/3O!#4S&n!#4SNg!#4S-j!#4S<!y|%:p!#D\%!#4S3!xt$!#4S1j!#4S-oQ<:!#4S;f!#4SF!}g+i!t>$!ud&m!}g5X!}g6l!}g9!zx$;!}g<h!}g1!sT$<!}g56!}g47O!}g>!sm$!$4V/!yz$!}g-g!}gQ6!}g9W!}g:!vp$S<!$4V%!{w$!}g1<!}g+1!}g6;!}g:!$4^2<!$4^BdO!#?IQ8!}q3h!}q/h!t$,gO2S<!$4^Wm!}t3m!}t<m!}t/!$4^0<!$4^?24O2S<!$4^-24!}t+!++k%<B!}wJh!}w/k!}w>!xb$!v<$m!}w82!}w5k!}w-20Q<!$4^<g!}wAQ1!#?J6n!#?J-d!#?J$!$4VIn!#?J-d!#?J&!$4V%<!$4V7<Dp!#Bs&=O2S<F!#ez$!zU%<!$4V7!xU$b!#?J0!s:%Q<E!vR%!#?J1!#4Q&kp+023Q<!,4l/;c!#4G5o!#4G85O2S<G!#4G;k!#4G0!sT$!&;g429!#4G3:O!#4G=!sm$I!#4G-!'xV-p!$1g&!#4GL9!#4G8b!#4G9!sQ$S<J!#4G%:!#4G3H!#4G'4O!#4G4G!#4G9!+?S2<J!#4G8<!$2|P2;!#4=2!'xs'!s3$!#4=+!$79$!#4:R20!#4:120!#4::20!#4:-!/_//Q<K!#4:?7O2S<L!z9/7O!#4:%22!#?0Nk!#47-n!#47=!y|$Mp!#D=%!#4745!#474n!#47-3Q<M!#47;j!#47G2OQ;l!}C520!}C96O2S<N!}C<l!}C1!sT$!%7142:!}C4;O!}C>!sm$P!}C/lO!}C1k!}CQ:!}C9k!}C:6O!}C$!'G{%2;!}C4O!}C+5!}C6N!}C:!'H-2<Q!#>dA!|D$!}MO<!}M3l!}M/l!t$,kO2S<R!}PW1!}P31!}P<1!}P/!'HJ0<!'HJ?28O2S<!'HJ-!s8%!%Nf%23!}SOl!}S/o!}S>!z4$Vp!#ie&!}S46!}S5o!}S/4Q<V!}S<k!}S?Q1!#>b522!#>b-h!#>b$W!#>bG22!#>b-h!#>b&!'HU%<!'HU7<W!z0&!#>b%Y!#dL$!zS%<Y!#>b6mp+01f!#>b0!s:%Q<X!vP%!$1U1!#4,$x!#4,52!#4,,<U!#3v;o!#3v09O2S<Z!#3v4=!#3v3>O!#3v=!sm$[!#3v-!'qz-p!$-n&!#3vL=!#3v8v!#3v99!wf%\!#3v%>!#3v3Z!#3v'8O!#3v3!|4-!so$!#4&7!+FB2<!+FB9<!'E:P2?!#3x2!'rH'!|}%!#3x'!$4L$!#3uS4!#3u24!#3u;4!#3u-!$Ys/Q<]!#3u?;O2S<^!vg/!&mX$p+026!#3rNo!#3r,22!#3r=!z0$_p!#CT%!#3r49!#3r322!#3r-7Q<!&Bv<n!#3rI!|V,0!|e1:O2S<!&?-42>!|e4!/QS1!|e1!sm$a!s8/0O!|e1o!|eQ>!|e9~!|e::O!|e$b!|e&?!|e4`!|e+9!|e@!#JX$!|e7a!|e3b!#=iA!%0O$!|oN@!|o2!#b#$F!#G='!t$+oO2S<c!|rW5!|r35!|r<5!|r/!///0<d!|r@<O2S<e!vt/<!|r+7!|rN!zj%!|r'3!|r>!z=$!#fT%!|r7:!|r53!|r/8Q<f!|r<o!|r=Q!#=d76!#=d-l!#=d$g!#=dH6!#=d-l!#=d&h!v]$Q!sk&!wq0~Q<g!z'&!#=d%i!#ba$!zN%<i!#=d521p+01j!#=d/!s:&Q<h!vN%!#=d31CQ<<!#3@-<O2!#3=4!'x832!'x8;p!#=S$S<!%>B-!#zT$!#3=+!$'W$!#3=L!'xA8<9!#3=9!vl$S<!%>B%2B!#3=2!ue-=O2!#3I'<O!#3I>!wi%!#3I6jO!#3I1!%>b9!~:%!#3?LC!#3?23O!#3?,3!#3?'!$1A%!#3<S8!#3<28!#3<;8!#3<-!#m;/Q<l!#3<??O2!vd/?O!#39&:!#39N3!#39-6!#39=!z9$mp!#BF%!#394=!#3946!#39-;Q<!$:o;22!#39A!|@-B!|@4CO!|@>>O2S<n!s8/!t8$!|@-3!|@Q!'t08<!$'?9!x/%S<o!|@&C!|@>>!|@-=!|@@!#I$$!|@7n!|@3o!#<c@!#?]$!|JOD!|J34!|J/4!t$,3O2S<p!|MW9!|M39!|M<9!|M/q!|M1q!|M@@!|M1@!|M+;!|MO4!|M/7!|M>!zF$rp!#eT&!|M4>!|M57!|M/<Q<r!|M<3!|M;Q!#<^7:!#<^,20!#<^$s!#<^H:!#<^,!sa%O2S<t!v[$Q!sk&!wl0~Q<sp!#@%&=O2S<u!#`7$!zI%<u!#<^65!#Hy$!#<^/!s:%Q<!}j$>!#<^2!#3#,D!#3#3EO!#3#=AO2S<v!s8/7O!#3#06!#3#P!'p?8<L!#3#9!'p?$<w!#3#%F!#3#=A!#3#,@O!#3#>!0pf%!#3#5!,Ic2<w!#<A9p!~uQG!~u37O!~u-7!~u,!$-3$!~rT<!~r3<!~r<<!~r/!-AB0<x!~r@C!~r1!%#:$p+02>!~rO7!~r/:!~r>!z9$!~I$<!~r8A!~r5:!~r/?Q<y!~r<6!~r?!{o7BO2S<!$@1-28O!{o17!{oQ!'kC8<!'/19!#Fw$S<!$@1&G!{o>B!{o-A!{o@!&uO%!{o6!$@I2<!$@IA!#>v$!{yOH!{y38!{y/8!t$,7O2S<!$@IV2=!{|3=!{|<=!{|/!$@I0<!$@I@D!{|1D!{|+?!{|O8!{|/;!{|>!zF$~p!#Ja&!{|4B!{|5;!{|/@Q<~!{|<7!{|9Q!#;n7>!#;n-4O1O2S=0!#;nH>!#;n-4!#;n%=1!vY$Q=!0>m7=0p!#?7&=O2S=2!#]^$!zG%=2!#;n69p+022!#;n0!s:%Q=!#P[%!$#p1!~V6DO2Q<a!~G09!~GQH!~G9^!~G:!'fT$=3!~G&J!~G>E!~G-!'fh5!zT-!0[a%!~G5!u`-!#>F12`Q=3!#;D9!$><QK!~I3;O!~I-;!~I,!#^m%!~FS!'g122@!~F<!'g--=!#gI/Q=4!~F@G!~F1GO!~F'B!~FO;!~F/>!~F>EO2S=5p!#HY&!~F4E!~F5>!~F/CQ=5!~F<:!~F>!z_+e!z_:!'`;$=6!z_&K!z_>F!z_-E!z_@!&j|%!z_@!+7:12`Q=6!#:4A8O!#:4QL!zi3<!zi/<!t$,;O2S=7!zlW!'`s22!'`s;2!'`s-=!$F&0=!$F&@HO2S=!$F&/H!zo+C!zoO<!zo/?!zo>FO2S=:p!#HW&!zo4F!zo5?!zo/DQ=!$F&;2;!zo7Q!#:57B!#:5-8!#:5$;!#:5HB!#:5-8!#:5&!#h<$Q!sk&!wk0~Q=;p!#=T&=O2S==!#Zf$!zH%==!#:56=p+026!#:50!s:%Q=<!vH%!#N}3<o!}A,=9O2!}2&M!}2>I!}2-!'Z#5!y0-!0D`%!}2@!-DQ2`!~v5!sI$!}F9=!+\IP2O!}<3!1ZG'!s3$!}<,!#[1%!}9S!'Z\22D!}9<!'ZY-=!,_K0=>!}9@KO!#9#/KO!}6'F!}6O?!}6/!'ZV=2IO2S=!sL$!'ZV72!'ZV42!'ZV-2GQ=?!}6<>!}6;!z54J!z5-I!z5@!&_F%!z5@!+&X1!z57!sI$!#8UA!&_a$!z?N!'T922!'T9-2@!t$,?O2S=@!zBW!'T<22!'T<;2!'T<-=!#95/Q=A!zB@L!zB1L!zB+!'T6N!#?h$!zB'!'T6=2JO2S=Bp!#Eq&!zB4!'T642!'T6-2HQ=B!zB<?!zB5Q!#8P7F!#8P-<!#8P$C!#8PHF!#8P-<!#8P&!#O:$Q!sk&O!#8P1!yx'!#8P%E!#Vu$!zC%=E!#8P6Ap+02:!#8P0!s:%Q=D!vF%!#K_3!|t1L!|t-!'5W&!|t9!0,s%!|t@MO!|tD!sI$!#8'9@!|jQ!'Mm2!ws%!|j'!'Mm+2!'MmX2!'Mm22H!|g<!'Mj-=F!|g1F!|g@O!|g1OO!|g'!'MdN!#_8$!|g'!'Md=2MO2S=Gp!#=a%!|g5!'Md42!'Md-2KQ=G!|g<B!|g:!yg9!&Sd%!yg@!'ta1!yg7!sI$!#7]A!'G5R2!'G522!'G5-2!'G5+2CO2S=H!ytW!'G522!'G5;2!'G5-=!s^0Q=I!yt@P!yt1PO2S=J!yw&!'G2N2!'G2-2!'G2=2NO2S=Kp!#Df&!yw4!'G242!'G2-2LQ=K!yw<!'G23Q!#7^7!'Fj-2!'Fj$=L!#7^H!'Fj-2!'Fj&=M!}L$Q!sk&O!#7^1Lp!#:y&=O2S=N!#S7$!zD%=N!#7^6Ep+02>!#7^0!s:%Q=M!vD%!#q/4!|Q'=J!|ED!1d'1!|E7!sI$!#7-9H!|;Q!'@H22!'@H-2!'@H+2!'@HX2!'@H22L!|8<!'@E-=!0h[/Q=O!|8@S!|81!'j9$!wQ$!|5O!'@?-2!'@?=2QO2S=Pp!#<p&!|54!'@?42!'@?-2OQ=!%e5;2F!|57!y;4R!y;ER!y;=!xC+!'9YR2!'9Y22!'9Y-2!'9Y+2GO2S=Q!yHW!'9Y22!'9Y;2!'9Y-=R!yH1R!yH@T!yH1T!yH+!'9SN2!'9S-2!'9S=2RO2S=!t-$!'9S72!'9S42!'9S-2PQ=S!yH<!'9S1Q!#6U7!'93-2!'93$=T!#6UH!'93-2!'93&=U!vQ$Q!sk&O!#6U1!uL$!'93'=V!#Pe$!z?%=V!#6U6Ip+02!'930!s:&Q=U!vB%!#kn4!{z0!&kh2!{z6UO!{z<!zk%!{pM!'2`22!'2`-2!'2`+2!'2`X2!'2`22P!{m<!'2]-=!/a80=W!{m@W!{m1W!{m+!'2WN2!'2W-2!'2W=2UO2S=Xp!#@j&!{m4!'2W42!'2W-2SQ=!&n>;2J!{m5!xw=V!xw=!x#+!''qR2!''q22!''q-2!''q+2KO2S=Y!y+W!''q22!''q;2!''q-=Z!y+1Z!y+@XO2S=[!y//X!y/+!''nN2!''n-2!''n=2VO2S=\!u+$!y/8!''n42!''n-2TQ=\!y/<!''n/Q!#5t7!''N-2!''N$=]!#5tH!''N-2!''N&=^!vO$Q=!-nJ7=]p!#93&=O2S=_!#NV$!z@%=_!#5t6Mp+02!''N0!s:&Q=^!v@%!#zd6!{a+=[!#5N;Y!{KQ!&|o22!&|o-2!&|o+!#Jk$`!{KW!&|r22T!{K<!&|o-=!%hl0=!%hl?2[O!#5Q/[!{H+!&|iN2!&|i-2!&|i=2YO2S=bp!#?a&!{H4!&|i42!&|i-2WQ=b!{H<N!{H3!#4x1!&ulR2!&ul22!&ul-2!&ul+2!'M/$!xPT!&ui22!&ui;2!&ui-=!/4$/Q=c!xP@\!xP1\!xP+!&ucN2!&uc-2!&uc=2ZO2S=d!u%$!xP8!sF$e!xS3!&uf-2XQ=!%n;;2!&uf,Q!#4s7!&uF-2!&uF$=f!#4sH!&uF-2!&uF&=g!vP$Q!sk&O!#4s1fp!#80&=O2S=h!#LC$!#4s%h!#4s6Qp+02!&uF0!s:&Q=g!vA%!#4s1!#4P$`!z{Qb!z{3R!z{/R!z{,!0FuU!wl$!z{3X!z{<!&nY-=!%Rb/Q=i!z{@_!z{1_!z{+!&nSN2!&nS-2!&nS=2]O2S=jp!#>%%!z{5!&nS42!&nS-2[Q=j!zx<R!zx1!vm2!&f&22!&f&;2!&f&-=!-w-0=k!vm@`!vm1`!vm+!&e|N2!&e|-2!&e|=2^O2S=l!u%$!vm8!&e|42!&e|-2\Q=l!vm<!&e|'Q!~e8!&e\-2!&e\$=m!~eI!&e\-2!&e\&=n!vK$Q!sk&O!~e2mp!#5{&!~e$o!#Hq$!~e&o!~e7Up+02!&e\0!s:&Q=n!v<%!~e2!yG1[!yG3[!yG<!0/B-=!-13/Q=p!yG@b!yG1b!yG+]!yGO!&]J-2!&]J=2aO2S=qp!#:T&!yG4!&]J42!&]J-2_Q=q!yG<V!yG3!tr0!&S=-2!&S==2bO2S=r!uz$!tr8!&S=42!&S=-2`Q=!$YU<!&S=%!{99!&Ru-2!&Ru$=!$YCI!&Ru-2!&Ru&=!$YC%=!$YC7=sp!~J'!{9$u!#BY$!{9&!$YC7Yp+02!&Ru0!s:&Q=t!v:%!$n{4DQ=e!w@,]!w@>d!#x2$_!w=8d!w=5!&H[-2c!sp/!0<{$!wI9Z!wI-!sm$!&=\-2d!sm/fO2S=v!sp<[O4!x9;!&=K-2!&=K$=w!x9I!&=K-2!&=K&=!0k7%=!0k77=wp!{H'!x9$y!#:E$!x9&y!x97]p!|@$!x90!s:%Q=x!ur%!x92!vJ$a!vJ/g!vJ/i!w9>^!vG'!s^%h!s^/jO2S=!&wR;2!2&=+!w$2!&#f-2!&#f$=!&w+H2!&#f-2!&#f&=!&w+%=!&w+7={p!#4c&!w$$}!#47$!w$&!&w+62!t+$!&#f0!s:&Q=|!up%!#R&2!s<$!v;/l!vs>bO4fi!%O7'2ep+02!%ty%2!%ty-1F!';T$2!$l?+!sK%!%x>$!2cR%2BO2S=~O2!#EJ%!t[%!-Q^,!sZ%!%mv$!|N+n!w_$@g01AkS>0!tY&hg01BhS>1f1O1O3g01D9S>2!36R$>3O3O1Q2cQ1?!~g$!sg&D[S>4!sg&iQ>1f2!sb&EmQ1?f0O2S>5O3i231bpB01!$zM%B1000i241apB112!}G<k!yE/a!yE$>6!yEIk!yE/!0id%S>!%KK$Q!sk&!yE2>6!sR%!yE&>8Q=!$d\&xQ>8!yE7fp!{T$!yE0!s:%Q>7!wR$!$/N5vp+030!xF2!%bO$Q!x;332!vc%9!x>/!%ea$S>:!xA3Q!x<+kQ!x7'Q!x&8Q!w}+l!w}+Q>5O3!wl3!wg/1FQ>:!tq53!z-3o!z-8!tk,l!tkLm!tkG!yR9o!yR/e!yR%!$GLIo!yR/!0NG%S>!$GL%>!$GL7>;!sR%!yR'=Q=z!yR,!$GL7jp+02c!yR1!s:%Q><!vv$!$5z6!yR$!yB:6!wO232!wOBo!wOK30!wOGg01FO!uB%,2A!ta$7p+038p+02WO5!u8$!2xBR5Q2k!2xBBO1S>>!$94,37O2S>!2w$$GkS>@!#H[%iQ!%js$=O2!v+'CQ2=!y#$S>AO1S>B!s<'!sW$j!sW$S>C!2st$HLS>DQ2=Q2uQ>!$;r'2<!s3,O3!v/%g01HiS>E!s@'!#V,%!y3%F!~X'vQ2<!t8&k!t8&!+hE$S>H!sZ%>!2Wr$!w-'g01IPS>IQ!sN&Q1x!u6&2S>J!z,&2=!s},l!s}&!'k:$S>!#ld%>L!sZ$!s}-J7S>MQ!sN&Q>A!u}'u!so&m!so&N!so&O!vS$!se,]S>PQ!sD&!se-!tV'n!se&!-q>%>Q!sb'!vi$!s<%S>R!sZ0o!sZ&!1L;&CQ>@Q!wF$f!~+$!#xq%!wy+!sA%!}b$UQ23Q!wq,U!wq/U!wq2Q>E!s;'Q!wa2!sx%3O2S>!1Ui$S>W!w^&W!w^0Q>IQ!sI&Q!wN2!sj%4O2S>!0rB$S>Y!wK&Y!wK0Q>MQ!sI&!wF0!sg%5O2S>!&\0,!sZ'PQ!s<'!w;/!sZ%!v\$!0ad%>[!w80!0az&!sT-!|B$\!w2/!#I_/3FO2p+03AO2S>]Q2x!|R0x!|R&^O1S>_!s<&!sf1!$CS$3BO2S>`!wf'x!t\$`!#JY$!wf%!s3'!wf0!s;%!|T'xO2S>a!wq0!t:1H!t:%CO2S>b!sV&c!x$&c!t-&!x$-b!t++!u?%2S>d!x3'x!t+5I!t+%DO2S>e!t+&!/52%>f!xB5!sI%Q>^!xB,!sv1J!sv%EO2S>g!sv&h!xT3g!sl3!td3K!sl%FO2S>i!sl&jQ>i!xf0!s?'k!si8L!si%GO2S>l!sP&m!x{%!s>$!'>d$!xd,B!xd&nO1S>o!s<%!wE$!xM'BQ2u!s7&!$Fj%<!s5/!xQ-!s=,!xS'!y?$p!xS/!wB$!s?&qO2S>r!x?$q!st&S>s!xB+!sQ,!x3$B!xD&t!xD'B!su&!2P[$S>u!x,&u!x,3!sK,Q>!un+!uJ$!+Yz,!wm+!s>-!sT,!t7$!+M?$S>v!w-%!wZ,!sC/w!sV,M!s9&x!wE,!$2T$S>y!wH->!wH&zO1S>{!wH,S!wH'>!t1&!%aK&!t,&!s5%S>|!wK,S>}!wN&!1pz&!wN%!sN$~!wN3!+3U$S?!#?X$Q?0!t-&!wH0T!so+!tw%2S?1!wH'>!so&!'sQ$S?2!wH%?2!wH7!sK%Q>z!wH0!&nN$S?3!wK5V!sW3!t:$!$,G$!s0$!wH2!s@%S?4!sS,X!s9&5!wH,!#8S%?6!#9k'!sb&!#9c+!s7&=!w2-!s5%S?7!w2-?8!w2&W!#9o6!tM&!s\$9!w#&9!#9g2!sK,!#9i1p+0!2bI%S?:!vt&:!vt7Y!#9c3p+03!#9[6!s>-!#9],p+03!#9?$!s0$!vq2!s@%S?;!sS,!#9T$S?<Q1Cf5g01KCS?=g01K]S?>g01LCS??!#A_&!v5$eS?@O1S?!2]K$w!#dQ%!sD$S?Bf=Q?=Q?>Q!s\&!{I%>~eS?CO1S?D!vt+f8!vf$f!$mk&S?EfE!sc1!#4P$>peO1S?!wV,!2t_$xf@!#3m&?GfM!s`1!#:[$>aeS?H!#Yb&Q!1{u$S?IQ1xfH!sK&fUQ?@!sI/PO2S?JQ1x!1{@%O2f]!sI$S?K!sL,XO2S?LQ1x!12F%O2S?Mg01LdS?N!$Q~93h!sN%OQ2]O2S?P!$He%!$&[&?OO1S?QQ2`Q2]O1O2S?R!s3$^!s3%Sg01MKS?TQ1!#i]$!sD$1Fg01N0S?UQ?PQ?Rg01NRS?V!sK$!s%%!#uX$Cg01O8S?W!sz$!s%%3g01OXS?XQ?OQ?QQ?=Q1CQ?!&|j$!tW'!s<&!te-YOBQ2^!tj'!sF-!tx&ZO<p+01HO4Q?SQ!v/&!$5l13_!v+%[!$x@6!2Zm$S?!%gL%3n!s~%]!vM&`Q?[O1S?^!vX'\O1S?_!tQ$!sV+1S?`O2S?aO2S?bQ!vU4Q?UQ?[Q?^!ul'^O2Q?]Q?aQ!v\7Q!vW1Q?XQ?\Q?_!sd'_O2!tK,Q?`!s>'`O2OB!v-%QO4Q?b!v--!}]$nO2S?cQ!%@p/3oO2S?d!ue,cO1S?eQ2!3g%$6O1Q2`!sN%!v7$fO2S?g!uZ:cQ?e!t\'eO2Q?dQ?f!uZK!tb&!tE+!sn%!s4&O2S?h!tU$!t],!x|+!tm+!uu'ZO4Q?gg01P;S?ip+040O1!#6a&`!s6&O2Q?i!v;+40O2S?j!sM-Q?j!sK/!yK0!&]a$?k!sU0k!sU<!0\c$?l!sU0l!sU+^!s>/!{@'m!sp&!~7040!sp%n!sp0n!sp+]!sp0!|R&o!sA$\p+047O1!sH0!s;,O2g01P`S?pQ25!#N<$?q!#>F&5O2S?r!s^'6!#>_+7!#9M&S?!#B_%S?t!sN'!s\$ug01QHS?vg01QdS?w!t,%f1O3pB0000i252HapB0125S?xQ?uQ?v!si'7O2S?y!t$%pB1!sI$zf1!#7%05!v2%{Q?reS?|O1S?}Q?s!z&,!s%&Og01RHS?~g01S4S@0g01S`S@1!#4`$TIS@2!s1%U2S@3!s1&SS@4!zA'@5g01V1S@6!sw$h!s%4i!~l$@7O1S@8O1S@9O1S@:O1S@;O2S@<O3S@=Q!sf&iO2S@>O3Q@0Q!tT$Q!t#/@;O1S@?O1S@@O2S@A!sD&@?O2S@BO3g01VZS@C!sb4i!t{%DQ@>O3S@Eg01WFS@FO!#[V%OQ?~!tB$>Q!sd'g01X2S@G!s1&[S@H!|j$=O2S@I!so&J!t80@:O2S@K!s:19O2S@L!s4'8O2S@MO3S@!&-j$!tQ%!tO8Q!t+,<!s/'2!s+$5Q@LO3S@O!s|'7O2S@P!#sc%!sy'XQ?~O1!#sx&1!s4$g01YDS@Q!s\$!s+3g01YbS@RQ1CO1f5g01Z@S@SQ1Cf3O2S@TO4f5!sW'!sL'Q!sG%5O2S@UO4O4f2!sC'O4f1!sU5!tD/!sk24O2S@V!t4%!si'O4O4g01Z^S@W!s9$g01[<S@Xg01[`S@Y!s;'\KS@Zg01\jS@[Q@[g01]JS@\g01]jS@]Q!sQ&Q@ZQ!sG$Q!sB$^NS@^!sB:_2S@_!v7%_]S@`Q1C!#I/$@ag01`@S@bg01`gS@!$4Y$5!{|+d!u'$aJS@eO7Q!t/9Q!t&$Q@dg01ajS@fQ!t0%!yx%gO4Q@eO7O7Q>2Q@[O1Q@X!sm9X!u5:bQS@h!sY9!t_@gg01c5S@iQ@a!tT'6S@j!tW,!se>g01c\S@k!sp%Q!v8&6O2S@lO3S@mQ@ig01d?S@n!sJ$!sP2!#cn$IO1S@!#:_$3Q@dO3!tV'8!v+D]!uhVaQ@b!tO'!3Wr$T!#8P$S@p!tH&!shBpQ@fQ!w{dQ!w'JQ!vZ&!u$%VO2S@q!yT'!w1$rO3Q@i!sM'mQ@p!va~!va$!|'%!#@%&!vn$q!vYIq!sS$!sf%NO2!va6]!tumg!t;$m!thIm!th-!4$B7!4'B2@sO2S@t!u9,!~XBQ!|r07O8!s$'g01db!sa,\O2S@ug01eDS@vf0f2Q?=g01f6S@wg01fVS@xO2S@yQ29Q!s9$g6f0f2O2Q@xO3dg01gb!u>$vf1O3S@zO4S@{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!$A}$:i2;4__x!#os$;i2<4__x4!s4$<i2=4__x5!s4$!#FB$!s%/!#O>&!|~$|Q1xf!&hO'>Ag01hAS@}!#B&%@~!#Sw%!#iL%[f3!#^x,!sq+5!#Q\$5!sn'!s]+23f6!#o^%3Q>Xf7!sd5!41n%6O2Q1Ff6Q!,p`,!#u:$=Q>!0z-%>ZQ@!,0g$!t+$f6!#\o$A0!#ri,!s+;129!s+$:!s+$;!s+$<!s+$=f0fbfhp+03hfafif@fgf?fn!#G^$:i2>7__arith!w]$>i2?7__sat98!s7$?i2@!s7&7!s7$@!s='A5cstr6!s5$Ai2B!s5$5!s5$Bi2C!s5$4!s5$Ci2D!s5$3!s5$Di2E!s5$2!s5$Ei2F!s5$1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I4LEN!sB%Ii2J3LV!s3%Ji2K2B!s2%Ki2L2H!s2%Li2M2H!tf%Mi2N3H1!s?%Ni2O3H1!s@%Oi2P3H2!s@%Pi2Q3H2!s@%Qi2R2!uN&Ri2S2q!uK%Si2T3H2!vD%Ti2U3H2!v@%Ui2V3H2!v8%V!sk'W3H2!s`%Wi2X2!v9&Xi2Y2q!v6%Yi2Z3H2!s3%Zi2[3H2!vA%[i2\3H2!v?%\!tr']3H19!s3$]i2^2!v|&^i2_2q!s^%_i2`3H1!tr%`i2a3H1!tr%ai2b3H1!tr%b!s+$Oi2c3H1!tf%ci2d2!wg&di2e2q!tK%ei2f3H1!t9%fi2g3H1!sL%gi2h3H1!sM%!yc%Ni2i2H!tq%ii2j2!xQ&ji2k2q!w2%ki2l2H!tp%li2m2H!to%mi2n2H!tn%n!s+$Mi2o2H!tm%oi2p2!y8&pi2q1q!s1$qi2r2H!tk%ri2s2H!tj%si2t2H!tK%!#4,$Li2u1H!s1$u!}D0!$$%$iO1!}K%!s5+!}R0Q2<!s@-!#`c'O2SA1eQA1g01h^!#QU'9p+02op+034p+032fDf@Q!#\K<9O2SA2O2SA3!#\N$A4!#\N1A3O1SA5!#Q;,A6!#R:,A7!#V>8A4QA6!#V,JA3QA5!#UY%A5!#\51!#[}2ZO<fXO4QA7!#[j:!#S_$A8!#[j7!&:Q$A9!#Ym%!3II$A:!#Y''A8O1SA;!ut'9O1SA<!#Sg'!sV$1SA=O2SA>O2SA?!uv:8QA;!uI';O2QA:QA>!v/L9QA<!sd'<O2SA@!tN,QA=!sA'=!#Xv$faO4QA?!#[j2?O2SAA!#[j1@O2SAB!ue,AO1SAC!#[j4!%-V$ADO2SAE!uZ:AQAC!tY'CO2QABQAD!#[j[h!tE$!tM,!#[Z/!%/R$BO<fjO4QAEQ?ip+03A!#[R03AO!#[R13AO2SAF!#Xx-AFO!#Z{:!#gz$AG!sU0G!sU<!#WT$AH!sU0HO!#[R-!#[B83!%x=$AI!s`0IO1SAJ!#[E,!#[5,3H!#[55!s;%O2g01j>SAK!#3-$35!#3-'!sT$!s;+!s8+2!z}$L!s4'!#3f%37!s^&!#>B0QAKp+03!-SI&F!$:X%C!st,!{n$M!st+p+03E!#sN/!so0A!tj-!v%&Q!tZ-!t:&!tU5?qQ?tQ?xQ?zg01joSAN!#}''!sc%>e!tb,xO2SAO!s?'k!tX8!-$y&!tX'!{R$P!sh'BO2SAQ!tf0!3tQ$!sr2>@!#|~&Q!$%i'>lQ!$%P/l!#ms'm!$%H1lQ2x!#^A$g01k`O2SA!1i0&!u1%mO!$$~$m!si&g01lFSASg01lbSAT!#~:1M!#q|$HO2SAU!td&@p!#}+'SAVQ!#}y-IQ!#}y1I!#pO'q!#u>,AW!#u>%IQ2BQ!tp$>sQASQA!tC$!#|H&!t7$!%:h%!#vY-M!#vY2M!#F]&!#{l'!zP$X!$#23MQ2=Q!v01AXO2SAYQ1xQA!#pU&!tY,!$4%&yQ!#{N/!sj2>|!vt&!/Rm&!sg,!#{3%>@!{{&H!|['!$3g'!s>%IO1!uL/!s</!$3k'!s:1SAZ!xk1!sE/!u[3Z!to%AZ!uX0!sY&J!sx&f0Q?vQ?ufCf0f!$g>&4SA[Q?uQ?y!$<}$SA\fDQ?{O1Q?sp-0!s%%Q!#L:2!s%8!#`k$!#`e'BQ@E!#`6%SA]!sE&A]!#`@-!#`>&Q!#`99!#^y'6!#^y%9O2SA^O4f<!sM1!sC$;O2SA_f<!#_<+SA`!s51a!#`G$V!#`B-!t=67!sx&:O2SAbO4f3!t=6<O2SAc!t-/!t:1d!tu/!sX$8O2SAe!#a,-SAfO4O4Q!#a'%!#WQPg01n@SAg!sB7f>O6SAh!#THA!#[Q'U!#=V$i!#Z}R!#WB8!ta:?O6SAj!taH!vH$kQ!#ac+>O2SAl!#\fc!#a^UAl!#We06SAm!#]TI!uB%TO2SAn!#]>,k!s}'!wE+!#Y]$7O1SAoO1SAp!wU%qO3QAk!#]iN!#_Ual!tt3!#c7-!td'rO3!s;'IO2SAsO3SAt!#_]c!#]}\!#_g&SAu!z9;@O6SAv!#]@BAi!xY0SAw!z$F!#aeD>>!#a`%!vS$3!vc$x!t2+y!t0`An!t$$d!#`x&!sr^g01ndSAz!s}$x!#aG<!$N#1!4ex&A{!s,%|!#a_,A}O1SA~O2O3SB0!#hL,]O2SB1!uz'B2!w+aaQ@f!t$&Ao!#e1'SB3!s}a!{n$B1!v$,A|O1SB4O2SB5O3Q@bQAn!t;+6!x6ak!z91B!z7aAs!su2!}MCg01oGSB9!vEVlQ@iQ!yM&n!vK'{O2SB:O3SB;!zY'!slU2;O2SB<O3SB=!#8I'SB>!#4|L!|%-SB?!#hG+!s$3Q@uQ!#h@%@yQ@zO!#Zk$!#['$!#[=$8!#g5$!#g,$!#f}$!#fu$!#fm$i2v4__x6!s4$vi2w4__x7!s4$wi2x4__x!sh%xi2y4__x!sp%yi2z5__x10!s5$zi2{!s5$!#hK${i2|!s5$!#C3$|i2}4__p!sC%}i2~4__p!sB%~i304__p3pB0130!#CAQEf<Q1xf!$>n&Q1Ef>Q1xf!+Wt&Q>zQ!#hk'B@!#g-'!$D_&f>O2f8!#F/,!#hX&f4!#Fv'f>O2SBA!sM0!#]v,f<O2!49|$!s^$!$YW$!#N/$>>f!&,G$f9!4p5%Q1Sf>QA~O2SBBf!$@}%1v!t1%C!sw$3f;QB4O2!sa$!sz%?!#i-$BDQBDQ!/7%'<Q1Sf?!/6~0!s:&!-`e+Ff!u6$!#O2-!s+h!#j==!s+$v!s+$w!s+$x!s+$!#Hw$z!s+${!s+$|!s+$}!s+$~pB1130!$a0%ap+03OO!#aY$!#QS/!-:z$SBE!s>-!sV-2=O2SBFO2!#NA%!sU%!s3&!$D1%B!t//!$_-,^!#Pc$XQBEQ?:!sd$p+03]!#Q/-!sJ&Yf5f8f9f<fUfVfap+01Bp+022p+02:p+02>p+02!s:$FOL!}>$>i318__sat100pB2131i32!#lw%9!s7$2i332zh!s2$!#g6%!s+$g!s+$!#g$%!s+$i!s+$l!s+$m!s+$!#fP%!s+$o!s+$!#lN$s!s+$!#ey%!s+$u!s+$!#n3%p!tF$p!t]&4!to'1!s8$4i35!s8'!sJ%5i36!s8'!tp$3!#nl%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#gH$I!s+$J!s+$K!#SY%4!#V]0p+035!#V_-!s7&x!#SY,!s5'!#SV1!s=%Q!$Y+0p+036!#Y%$BG!}/%BG!sf&!sd'I!sK,Q!$Xd0p+037!sd&!%^i%BH!$K-6!sK%!$XO-p+038!#Z`%!$K-28!sT3!t7$9!s<$!s0$!$K-1!s@%!sP,:!s6+!$]Y3@!sh%;O2!vv1!sM2A!sM%<O2SBI!#Zn/BI!w3,!s3,!#U1-!s;&Q!$]5?B!t/%!}O$J!v`&K!wF&K!wF3Q!sI&Q!$]&?C!sy%!~g$L!sy&M!w[&M!w[3Q!sI&!$]&=DO!#gp'BN!wp6Q!s<'!$]#<E!si%@O2SBO!sS%BO!x'-Q!s<'!sc%!$b3&!x#&ap+038!#Yz99!#Yz79!#Yz5!s:,!#Yw4!sB'!$fu2!sD%:!#6:'PO2SBQ!wd$!$Nc&!wd,!sS1!$f|2!sD%;!sq+!%C5%BR!wY4!sP1!$g$/!sA%<!sA'!wN1!sC2!$g+-!sA%=!s^+!s5'!wJ/!sJ3!s_->!s;-AVQ!#aA/O2Q!$`&-!$^~$xQ>u!#dW/!#3D%!#a\&!$_d3!$^i$SB!,5y%BS!#3D6!$_62>w!#3:4L!sJ3xp+03M!#301!$_:$!#30+!3az$SBTQ!$[$'!$^9%!$_1-TQ!$_11T!#B#&?0!#6e3!#a{&!$^n,!$]p$xQ?2!#j9/!v:&!$]p%!$^V4!$]s%BU!v:&U!v:7!$]}2?4!v:5W!sJ35p+03X!v:2!$^+$!v:,Y!s6+!v7%W!}>1!sY&!#f[0!#ek'?9!v74X!|x5!$]3$xQ?:!|c3p!$]3,!$]q3!#dG$SB!2Jh%BV!v77!$]C2?;!v75[!sJ3!#B+$!v72!$ox+!tM%!%^y&CQ?AQ?BQ?DQ?EQ?FQ!$[]$@O1SBWQ1EQ!$[?'!$ZN$BXfUQ?HO1SBY!sE$!$[;&x!sE%Zf]Q!$\+&!$[1'!#9b$!#}\<!$W^$B[!#}Y$B\!#}Y1B[O1SB!#|A'O2SB!#|>'O2SB_!#x,8B\QB^!#wtJB[QB]!#wX%B]!#}YDp+01IO4QB_!#}\:!2Q}$B`!#}\7!+@\$Ba!#u^%!$W7$Bb!ul&`QB`O1SBc!uw'aO1SBd!#v6+oO1O1SBeO2SBfO2SB!$Wl9B`QBc!uL'cO2QBbQB!$WlKBaQBd!sd'dO2SBh!tN,QB!$Xm&Be!$WT+RO4QBg!#}_2oO2SBi!#}_040O2SBj!uh,iO1SBkQ!#}_2!$X,$SBlO2SBm!u]:iQBk!t\'kO2QBjQBl!#}__40!tM,!#}_-!t]%!ue'[O4QBm!#}b$41!#}b041!#}b24!u?$!$X>/Bn!#}3;!+-&$Bo!sU0o!sU<!+lk$Bp!sU0p!#}bE4!%27$Bq!s`0qO1!#}_848!#}_5!s;%O2!#{'-Q!$W`8C!$S9,!#qL$=!s/'L!s/'M!$S<3PO3SBr!s7-DO3SBs!$S&$O3SBt!sw-B!s/'O!sw4P!s`$!s['u!#rz,G!s+$!$V$$>O2SBv!t3&w!sB&Bv!$V9$Bx!$TY'O2SBy!uF&By!#sMP!#q;,6O2SBzf6!#qm,4!s2-6!s21T!#s0-!sf$!tV${f6!#tV:U!sk1!#r=G!s=9!#m~J!#ms>:O2!#m[S!$P%\!#qW&SB|!#`&D!#r:'xO2SB}!#`o'!#r:~!#r:1B}!#r:1!w7IB1!w73B}Q@pO3Q@l!w/N!#fbD!#efV!tk%!#eMI!sS&!#e4-~!#e4L!vY/8SC0O8SC1!#e#,{pB!#dsP!#dk$Q!#4t4!#bQ'3!#bQ+6O2f4!#b&0!$M,'!$/f%^!#c;'!se&!#bl'xf7O2!$M'/A!/C<+f5Q1Sf6!#aI0!s:&!#aI'!s<+!#DQ'!s+%SC!#a\8!#`xCf0fMfifLp+046p+043fhfR!$L@%2Xp+02`O;!ve$>p!#\c'!#\o-!#\,`!s+$!#]q$!#^=$!#^a$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sJ-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sz-]!s+$^!s+$_!s+$`!s+$a!s+$!$I7%!s+$c!s+$d!s+$e!s+$!#`e@j!s+$k!s+$!#`q@!$Tv$!$H8$!#`};O9!#S+&!%S}+!+LB'34!%Fu$3g01ok!%IM'35!%IM-!0MX$C3!#Hk=!$D_$C4!#Hk$C5!#Hk1C4O1SC!$G9$!#Hk$C7Q!#Hk+C8!#C98C5QC7!#C$JC4QC6!#Bd%C6!$GFEYO4QC8!#Hh:!#A#$C9!#Hh7;!sC%:!#Fh%!$D5$C!&zg&`QC9O1SC<!ut':O1SC=!#A?'!sV$1SC>O2SC?O2SC@!uv:9QC!$F`&C<O2QC;QC?!v/L:QC!$G'&C=O2!tK,QC>!s>'>!$D_%bO4QC@!#Hb2@O2SC!$GC2AO2SC!$GC+CAO1SC!$GC5A!v4%DO2SC!$GC9CAQC!$GC&CCO2QCBQC!$GCaA!tM,!$GC/A!#Hb&fkO4QC!$GC&B!$GC1B!#H_23BO2SC!$GC/CFO1SCG!#H39?!y3%HO1SCI!s[-!&3V$CJ!s[8!'x:$CK!t50K!#HhE3!%0w$CL!s`0L!#Hh:3I!$GI6!s;$SCMO2Q!$GG'6!#^Q'!sR$!s;+!$E`0!s>&!#cC&!$Dq:>O2QAPQ!$G#1F!#[l/!sZ0B!tJ-!u\&!$G#2D!t@7!$}e%BO2Q?rQAQ!#v_$Q=~!sN'SCN!sQ'uQ?vQ!$}7%B!$}7+pB0125!$}-/=~O2SCO!#;[,5!#L4/AN!$F=&SC!$GB&>lO2Q!$H+'!#hC3N!#gX$IO2SCQ!sa&R!uC1SCS!v+&!%D|$SCT!v/,GO2QAQQ>r!sX1UQ>@Q!sw&!#lb:O!tI%JO2SCVQ!#lb-CV!#?j&2<!s3'SCW!#gw0!s>$QARQ>aeSCX!$Bp-C!%OY%CW!sn'!$Bp%!tN0PO2SCYp!%HV$SCZ!t5&[eQC[!#_i%!#d7&!$HT,L!tx'BQ>wO2Q>v!#__3L!$HG$Q>peSC\!$FJ/v!tg%>!%:Z'!$FJ'!%Dl%C]eQC]!tM&O!#a84PQ!#a81!#j=&!zL&!s5%SC^!td4P!$F8$Q>FeSC_!vM0^!vM&^!sr'!td+!%U=%C`eQC`!td&U!#f/4!x,+>Q?3O2QBU!tM4V!$IP$Q>~eSCa!tM/!#eF$xQB!-9Y&!tM,!%Cj%CbeQCb!#nb+KO!#nb8LO!#nb6LO!#nb4!s:'SCc!#ne6!sE%Q!vE2!%QE%Cc!vE0!sY&M!sx+deQCd!$Ie$A[Q!$IH$|O1SCeQ?sf3!$I}%H!$I}-Q?uQ!~6$124fI!sU$QCNQ!#I@4!s%6!#WH1!%/I9@@O1SCfO1SCgO1SChO1SCiO1SCjO1SCkO2SCl!#Wq3!ss$CjO2SCmO3SCn!t40CfO2SCo!s\4MO3SCp!s=&Bs!#W1$Cq!#Wr&!#Wo+Bx!t@91hQCkO1SCrO2SCsO3SCt!sP&!ts,!tQ%hO2SCu!u/:gO2SCvO3SCw!se'!t|+A!s/'KQ@L!ti'!tq,!'8_$Cx!v~4!t1%3!s+$4Q19!#<<$y!tA'iO2SCzO3SC{!#ZL/BvQ@KO3!sl0CyQ@PO3QBwO3SC|!v:1!%0f'Cm!s/'z!sA'M!#[5$C}!t|0!$Oi2!v5,KQ@E!sO+!sM&Cx!%130!#[N?Bz!$N#/2!#ZV14QAaO4!$O<CA^!$O23Ab!$O$;C~!$O$,Aef5QAd!#[W_!$HVKd!$HV<HQ1HQAoO1SD!#e3$3SD1QAi!$JDd!#]Ef5Q!td'!$L#~!$L#H!$MU$sO3SD2!#^{c!$Kd\!$?f'D3!xdEbQ!%&5-!$KFF!$J^D!$H+D!$GOgAnQAl!$G<$!$JYI!s%MA}O1!s$SSD4O2SD5!wE+!$HoC!$I9D!#a$E!#alD!$F=,!#f$[!$GO%z!{c'!w7%`O2SD7!%8Y%SD8!#ayGD8Q@fg021ISD9!sv$!#fT$5O2SD:Q1<!}},7!$Ge?!#adY!s+$w!s+$!6'|$y!s+$z!s+${!s+$|Q1!#?nE!$EI'2!#Ba'f<O2SD;f!$$%,SD<!#bl+!$;^'>f<O2!%/L-SD=!sw,3Q23QD;!sF1>Q1!$F;,!z&$?Q1Ff4!%/R0!$#j$SD!';1%>>f;O2SDAQ1FQ1Sf<QA~!tH%SDBQ2!#[q%f:!#F`$!{%%!$FN&:QB!s6$D!si%!&$O%f!%fM%DFQDF!#d1+;!$GI$!#d1/!s:&!#d1&SDG!#E2+1S!t]%1`O2f=O2SD!%yD%DHQ=~!#Pm2!s+b!$Ftgf!$4:,U!#H^&!#KY$!35Z&!s3$!36P%!#HH'!sR,!$F2+!&?7$3^!#L2%!sf%SDI!s6&!si%!s@$p+03c!sp,!sD$f9f<f?f[f\p!/93%28p+0!sb$2@p+02Dp+02!s?$LO!#f9$>pB2135!s+$4p!$F$'3!$D`$!$DT$3!we2p+03X!#bo,3NO1O2SDJ!wp&J!wp&!#e3F!$Frqp!u>,!uJ%6i37!$F`&!s>%7i38!s8'!sJ%!%0&$!#ik_!|v'!&0c/C!,/=$C3O3Q>@Q2!}v$!v`+!+7`$SDK!#Ne+!&$Q%!{L$!&<;$!&'{,!&'e,!sn07!&2K$!sk%>O!sc'm!sc&SDL!#Oq/DL!#Oj,!s3+!#O`-!s;&!$?@2!tE28!tE0R!tE'n!tE+!$uv%DN!y+&!$u;$!$?e-!sI&!$?^2!t72!+%7$SDO!vF-S!vF0o!tB+!#UK%DQ!#5<$DQ!$@93!sI&!&+T1!t?0:!uP/!&+s&30!wQ,!tF&30!tF+!/rM,!t9'PQ!s<'!&,$0!t90;!t981!t951!t9+!&,$%DS!$8:,QD!&,>+!t35!'x|$SDT!t63!sy'U!t902!z40!$FP$!sV%3!sV&!&+[&!&36/34!sD&!%sY/QD!%sW,!s3'SD!${z0!s>'Q!&2|63!%`[%D!%ru%D!$y[%D!$y[&!yf-!$<f7!sm&!%Dv$SD!%r9%D!,h8%D\!y95!$<K2!vO+7!sj&!$<6$SD^!x`3]!x`7!|<&!s`$!#7h$SD`QD_!x/0_!x/1!{_&!wM2!&&m'!%'9'g!w3'xQ>h!w'%!&&L%!w$1!&&a'!$OA,>j!vh%>j!sW&!vh,!%+J'!$Nu,!%'[$FQ>m!vP4!#eB%!$NQ/!%'O&!v@1!%'e'!$N8,!#dL&C!&5o+CRQ1CQCW!un'DQ2=f8O2SDa!z:2!sA%9O2SDb!z71b!z7/!s3'!z40b!z48!sx%:O2SD!#]v$SDd!z1&d!z15c!z18!sj%;O2SDe!sj&!&03%D!&034!sI&!z-0D!&C5,!yv-;!yv5!t9%!t1$!+In%Dg!yp0g!yp/BA!yf-p!#c^$!#fW2R!vf'!%0,&R!#ez&!#?l$!s5'!vj-!s=,Q!&-u4!/#,$SDh!vd&h!sf&SDi!vg+!sN,!$N%5!-s;$SD!$>v%Dj!$G\6T!$M]1!u1%U!$MM%!$Gf2U!sT3!t7$!4<G$!s0$!va-!s@,!sP,!-el&!ve'!$cN%Dk!#g4/]Q!$N=1!+[v&!$H^+!s\$l!#IG-m!vn&!sC%Q!&-=4!3tq$SDn!vn&n!#ql/!vk&!3u>%!$NZ4!-n,$SD!+_7%Do!vk7!3fJ%!&-21`!s<%!vk4`!sT3!t7$!&}}$!s0$!vk2!s@%Q1CQDI!va,`!~81!sO&!#lR0!~\%SDp!va+!s8'q!zN4a!~<7p!#G|$!sY$r!v^&r!~43!sK,!$O%5!~r'!$i@%Ds!v^7c!~04p+03d!~26!s>-!&,t1!~t%!s0$!v^2e!~0-p+03!&xV$SDtQ!$O@6QBWQBXQBYQBZQ?KQ?Mfe!$OR$Du!v9+!2dt$x!3L#%O2SDv!$,4<43!sI%w!$,4$Dx!$,41DwO1SDyQ!$,4+DzQ!$,4+D{!$#c8DxQDz!$#RJDwQDy!$#6%DyO!$NyGSO4QD{!uN&Ba!$+x644!uQ%!/[c%4!#iL$D}!uU%Bd!uX'|O1SD~!#}G'!sN$1SE0O2SE1O2SE2!$K{9aQBdQBhQD}QE1!ucL|QD~!uc'~O2!tC,QE0!s>&E0!$Kh+\O4QE2!$+k149O2SE3!$NO1:O2SE!+KM&`QE3O1SE5Q!$NO3:!v#$E6O2SE!%R\9E3QE!%R/&E5O2QE4QE6!$NO`:!tM,!$NO/:O!$NO,eO4QE7!$NO%;!$NO1;!$+n24;O2SE8!$&S-E8O!$Mx948!x~$E9!sU09!sU;3o!sU%:!sU0:!$+eE4!$41$E!u5/QE;!$+e:4BO!$NO5!s;$!$NOJ!s%2!#r<0!#s-5!#sY'BO3SE<!#pa,!s/%!$O/&CpQ!$Nb,E=!#p~$!t#'!#u@4CzO3SE>!#qb3!sv-@PO3SE?O3SE@!#rH&!%|k$0!#rz2@<Q@NO3SEA!#v^8!$OX$I!#s>$E!$PC&Cs!td4lO3SE!sf'!ue,<!v#-KO3SED!u]%EO!#v00O!&$92!tM-BvQCu!#uY+!#um'A!s:6!w3$F!s=4<O3SEG!u'0Cy!&#N$EH!sN-!vW$IO!#wv,!vV1!w>+EDQE?O!#z38!vE+!v-+!w50!sf'!#y40!u~-SEJ!v#&!s/+!x#,v!sp'MQ@EO3SEK!yE8!#xB+!wh+uO3SE!$V='!$UM,Br!wZ%M!uj9!#}S'!sz+!{T+!#{S+!$VM'=Q@O!uJ'SEN!vAC!#}65!sq/K!sm%OO!yD9!#y~K@Uf;!#y60_f;!#y6,!s2-!#zE53!s62;QA^!#yH$!#zW?;!$Vy%7O2SEP!t4%!sn3e!sl$;!sl6Ab!tp;f4!sI&Bz!u/1!#{&~!#{&/!%C~N!#zT|HQ!,B?%!$Xx~!$Xx0!&'L'J!#=v$Q!#qbGEQ!&%v~!&%v@32O2SERQ!&%k1!#|\'iO3SESQEQ!&,\~!&,\4!&-}$SET!v_IT!v_~!v_=!#{g$!#wZ-d!#ve&CO2SEUO3SEVQESO3QERO3!w'3mQET!$\Gp!sjE!%CQVd!$\iM!sS&!$\i,EW!vsJmQ@iQEV!v-+!#z,~!#z,0Q!#CVC!#y|0De!$]9/!#yo'!$\v'>f;O2f6!sJ-!#P$'!${0$f!0zS'!&&{-!#c%&3QDcf<!sd7;!sd%;!sd6Q!#hs&f!#o%%D;O2!6h[$!&'x&[f=!s{-!u&%:!#y^$EXQEX!#y^+9Q1Sf:!%I#$EY!#ya'!s=&2;O2SEZ!$^o+QDb!s@&C!t/,!s+V!#y8af0fGfNfifpfjp+043fMfFp+04@p+04=fqfLfSf@fof?fvp+02bp!'&D&jO!#tM$!$_j~!$_j?i393H3!%@I$9i3:2!&-$$3:i3;2q!#vX$;i3<3H!#yI%<i3=3H!#wP%=i3>3H!#wW%>!sk'?3H2!%A2$!u;%!$`q~!$`q~!$`qa!zb&!#qe,!|:&D!$T{%2!,1`$E[!#xu3O2QDKO3e!|t'~Q!sK,DKO3SE\eQE\g021l!'/V&p+03;!#yG-!$ab,m!t7%]!sB,WO2SE^p+02e!$aw=<!#Io$_!#[i$E`!#[i1E_O1SEaQ!#[i+EbQ!#[i+Ec!#Va9`QEb!#VPJE_QEa!#W6&a!#[iDf[O4QEc!$aw:!#^3$Ed!$aw7!#^s$Ee!$Yv%B!u<%f!#YN+dO1SEg!ut'eO1SEh!#Tg'!sV$1SEiO2SEjO2SEk!uv:dQEg!uI'gO2QEfQEj!v/LeQEh!sd'h!#\5&3BO1QEi!s>'i!$_;%dO4QEk!v'&CF!$aj1CO2SE!,Tt%CG!#[u33C!uw%mO2SEn!$ab9!s`$!$ab%GO2QElQEm!$ab`C!tM,!$ab/C!#[u&fmO4QEn!$ab%D!$ab1D!#[r23DO2SE!%&l/E!%&l<!&$n$E!%&l/Ep!sU<!#\I%!%&a/EqO1SEr!$a\DD!sc%s!sc0s!#[u:3K!#[u5!s;%!$aY-8!$aY6!#^Z$ALQBQ!#;C-!$]`%!$a%$!sW%!s6$O2!$aL2H!#n^/!sd0D!t=%AP!$aB2F!#kZ/!sZ&!#]m-CPQCSQCTQCUf3!$Um$Et!%x:$Q!#AM;!%x$1!#]Z->!#T<'!#T4+!%w}K4QAeO4f8!$O@=8!s6&EP!sM/SEu!#S|6U!sq03!#R|+!sa0v!%vq\!$J#^!$N~'!&XK$Ew!#L`Hw!$J43!%oI8:O6SExO7SE!$J0C!%n2a!&QA$!#L}1D7O3QEwO3SEz!uO'!t3`l!%r:0E{!su`Ak!#Te/3!}w$SE|!tyg!%o@%!%/c'E}!#N[C!$N/f@lQB5O3SE~!wU$k!uA4]!w<[!x0,!zYAz!xv,!#Ro'1WO2SF0!$JS=!#ODo}!#4f?!$Ho,2O2Q1Ff2!$Hl%!&}q$FQ>>!&Qx&9!#Mj%3!$G%$!'[A%Ff3!#O/$Ff7!s/&!#Ln$A~O2!&SF%!#OS'FQ23f7!%hD$!0A_'!7Z0'9!t#%:O2SF1!sU%F1!s?&!'GX%!#M_~!#M_'}f!/NF+!#:I%A!$ga&F!#|T%+03@QCY!$GI-P!$p;%p+03N!s^,p+03Kp+03OfGfHp!'HM'fSfsp!-Wb'O!#Ml$>i3!&Sy%!&Pl$3@i3A!s7&!#Lg$Ai3B!s7&!#M+$Bi3C!s7&!y>$3C!s_'D!s=&!#Lf$Di3E!s7%!#Mq%Ei3F!s7&!#MC$!#Ny$!$ED`!6@3$\!#Iw0E]O4!s;-QE]QE!']_+!s>'lp+03<!$CN-!#JL,!&~{$F3!so/lQF3!sR,!-8$-!x%&SQDO!sf&!#_'$F4!$%_+!{`'!'Pz539!tI/!27<&F!{3$SQ!sk&O!'Pz0F4p!$Cw&!y>$6!$tv-!'dU'1xQF6!'Q-53!sd$m!'Q-/!s:&QF5p+03=!'Q-2!u|'np+03>!$DS-!$Ln,!$bJ$!vR-o!$Ci-!sO-!#C6$!s?+!vk$g023FSF7!vp1!$p\&2!vp%8!vp,SF9!vs?<!t>/!sd&!~J$;O2SF!sO$!st&O2SF=!v|18!s[%2SF>!w#&?!w#/7O2SF@O2SFA!w,'!2Xf$SFB!w02!}4$0O3SFC!w3/!s=%QF;p+03@O5SFDO2SFEO2SFFO2SFGO2Q>@Q!$Ej%SFH!$>%+D!$v['!$=w$!5zH'2<!s3,!$6F'FIQ>E!s>'SFJ!$2g/DXO!$2Z$X!#E~/SFKQ>I!$E}'FL!$2^/!$EP$FQDZ!$2Q/SFMQ>M!$ES&SFN!$=_0!5-0,!sV'OQ>P!s?'SFP!$=e/!$Dq&D]!sV,QQD^!uw$!&1=$@!x[,!#fw$Q>!'o{&!$xV,!sI'!+uS$Q>UO2SFR!v`0FR!v`-!s3+!$6E,!s;'!%h33!t''!7Kr%>VO2SF!$KJ$SFT!vz%FT!vz0Q>IQ!sI&!%h73!su'!+lJ%>XO2SF!xp'!%^j%F!%^j3Q!sI&!%h>0!sr'!1>2$Q>ZO2SFW!wK3Q>PQ!s<'!%hE/!se'!+g}$Q>[O2SF!%a7%F!%bW-Q!s<'!s_2!6|#%>!'kA&!wy&!%'C&FY!$I4+CZ!wU'!%'s$Z!%'s-Z!$I<1SFZQ>E!s>'SF[!%q]@Q!#;m$LO2SF\!sY&]!w_&]!$If/SF^!wb$!sL'_!%qc@R!t#%MO2SF!'QP$SFa!wi&a!|#2b!wl$!sL'c!%qi=S!s|%NO2SFd!sV&e!|C0f!wy$!sB'g!%qr=T!sr%OO2SFh!sV&iQFh!sr,j!x-$!sB'!'Ov8U!sl%PO2SF!%2i%F!'Ov%!$HB%!7$I'Fn!$KV2@O2SFo!|{1o!|{/o!|{2SFp!|~$!s>%SFq!$K\8AO2SF!$@>$SFs!x=&s!|v0SFt!x=$!sL'u!$Kb8BO2SF!&Xc%F!24u%Fw!x-2x!x-$!sL'y!|w0!sm%CO2SFz!|l3SF{!wt$!s?%SF|!$Kx5DO2SF}!|g&}!s`,~!vK$!s?%SG0!sZ0E!w8'G1Q!%lL-BO2SG!$L30!%lO'B!%lO+!$L3-X!$L31SG3!%l\+!sv$4!$L95Y!sB&!#H?%G!%:8$!vO+G6!%lo+!sN$7!$L<5!/n-$SG!#Ip%G8!w;1G9!%lu+!sN$:!$LB2[!$LB2SG;!%m,+!sZ$<!$LH2\!$LH'!%m:'SG=!%m=+!s\$>!sV,]!s9&?!w-,!$h[%G@!$LQ/cQ!$LQ1c!$LQ0!+CQ'!tD+A!w-&!s@%SGB!$LQ5!,xB$SGC!w-&C!#\q/SGD!w-&!sN'E!$LW5e!sB&!6{Q%GF!w-2G!w-&!sN'H!$L]2!1:3$SGI!w10J!w1&!sD'K!$Lf2g!$Lf'!$T6'SGL!sz&!sC%SGM!sV,h!s9&N!w1,!$IG%GO!$L|/gQ!$L|1!,wI'!tG+!#3Z0GP!w1&!s@%SGQ!$L|5!4-[$SGR!w1&R!#3T0GS!w1&!sN'T!$M&5i!sB&!%x>%G!%x>0SGV!w1&!sN'W!$M02j!#3H3GX!w-&!sA%SGY!$M62!3wu$!s0$!s\,Z!sw&!sC%SG[!sV,!3ir$SG\Q!$M<HQDuQ!$Lt?!-5u$G]!#p1$G^!#p11G]O1SG!'M@$!#p1$G!#iv$!#p1$Ga!#ju8G^QG`!#jdJG]QG!'M,&G_O!$LtGYO4SGbQGa!#p79!'H1%Gc!$M67!%Uo$G!1G'%4!&sP$G!&hR%2`QGcO1SGf!uz'dO1SGg!#i%'!sV$1SGhO2SGiO2SGj!u|:cQGf!uO'fO2QGeQGi!v5LdQG!#pu&Gg!#p7&4?O1QG!#pO&Gh!$J_+bO4SGkQGj!$MI2?O2SGl!$MI1@O2SGm!uh,lO1SGn!#pR34!%VD$GoO2SGp!u]:lQGn!t_'nO2QGmQGo!$MI`@!tM,!$MI/!&sS'p!-C~$SGqQGp!$ML%!&sY14!%UB$Gr!$MO/AO2SGsO1SG!'LQ'`QG!2Gn$Gu!$MU7!&sb$GvO1SGw!s[-v!s[%x!s[8!&sh$GyO1SGz!s[-y!s[%{!$MaB!#q~$G|O1SG}!sf-|!sf%~!$Mg7H!zX$H0!sV,!s>-O2SH1!$MmQ!$Ip1!%tN,EKO!$M&8!$N'5AO3Q!$FG4EN!$Hu?!$Mc,!$EA;!tm'E=!$N[?oO3SH2!s='AQ!$N?;!$I>&E<QEAO!$GLB!$HH&ELQ!$MQ;!%vWHUf9!$E=0ef9!#q3,9!$G//9!%vH1!#rj59QBz!#r^-!s{%^!s{A!#sT1!sx3EP!$FL~!$FL,!%pV$!%>fN!#qP9!$FL^Ar!$F?2SH!#n#D!#m<8!%wgI!$B#~!$B#/!#st-B1QEUO3!$Ae$!%Fg;KO2SH4O!%w:t!sj,C0!$?\|Q!#59=!$?J1b!$?JC9!$?J:!~N$xf!$4q'!$>d'!#nq$!-D#$QDbO!$?R&4!$>U38!#dK$H5QH5!$>U+7Q1Sf8!%950!s:&!%95'H6!s?,!%vC1!s+D!$>>U!$>2%jfq!$>'&!s'$Cfi!$>'&p+02h!#kr'0O!$=m$!%vk~!%vkC3!#oD$:!s+$;!s+$<!s+$=p!$=W,p!$=P~!$=P~!$=PlF9eQF7QF=QFGg023aSH7Q1CQF:!{5$Ff0!{:%!#ad%!,yj$SH8!#kw%!-;W%!{l$i3G1zpB013G!#KL+AI!#K5$H9!#K5-AJQ!#K,+H:Q!#K,+H;!#EP8H9QH:!#E?JAIQAJ!#D{%AJ!#K,Df`O4SH<QH;!u/&Eq!$;|7!$~E$H=!$4>%!6hO$H!$3V%Er!#Jc%H=O1SH?!#Bq'!sN$1SH@O2SHAO2SHB!$;t9qQEr!$:v&rO2QH>QHA!ukKH=QH?!sd&H?!#Jc&3GO1QH@!s>'@!$9M%iO4SHCQHB!%vp2GO2SHD!$<+1HO2SHE!#J`'HDO1SHF!#J`33!%sh$H!sj$H!x6:DQHF!t\'FO2QHEQHG!$<4`H!tM,!$<4/H!#J`&frO4SHIQHH!$<7%I!$<71I!u/%J!$<:/IO2SHKO1SH!$8:'`Q!s7%MO2SHN!$;l7!%av$HOO1SHP!s^-!5}S$HQQ?i!$B-$HR!sD&EhO2SHS!$<0B!2E9$HTO1SHU!t#-!+bf$HV!$<67P!z9%W!#JD1!s>%O2SHX!$<<+!&VW&SHY!sU&!s>+!%vr7?!%vr7SHZ!$;s%!-y+$SH[!s_%p!%p~%H\!$<_2M!$<_5SH]!sm&!6$>$SH^!sm,I!%w34K!tY8_!%u|2!#mL&H`!sd&F\!%u|-Fe!sh3a!tT&!+7]%Hb!tT,L!%uX$!s`%BT!s`3cQEt!#N2,!#J<$!#J81B{f1!#Hj+!#H;+!#CY>D8!$8U2!%W6'EUO3SHdQ@dO3Q@g!#CF'!#BAF!tv'F!#@R%0!$0E$!#~>$!s:+!#8L$ef!#8D+!#?;-f0!y1&F!#3>$PO!'S4$!#<]$@!s+$A!s+$Bp!$,j,!s+$D!s+$Ep!$,IiQF<f6O6QF7QFAQFFQ!#:u$DT!u[&23!+3b%SHf!#pU-!-:f$!#:c$!sY%!$$5'WO2SHg!sf+QH!$#}$f0!sW,<QH;Q!#6V$!#3u2HJQHLQHNQHPQHQQHRQ!~Q1HUQ!}z1HWQHXQHYQHZQH[QH]QH^Q!{82H`QHaQHbQ!z+0!z%3SQ1C!wx$!yvH!#J5$Hd!yW$SHh!$9c,lQ!$9X,!ykA!vE-!%1u&!yj$W!yJ,f0!y:%!'Y<$!y:~!y:=@f7O6QF>f5!yA&BQFE!yA1xQHfQ35!xR~!&+b%34!&+b$!#3V$!s4$!&+j$!tK%!#3[$!%?$&!&+j-34!&+j?35O2SHj!#Iy,5!#8B+!#7j&SHk!#8B/?!#8B0F!#6X3l!#5n%!#7b$SHm!#5n+M!$Mi4O!#807n!#8w+!tQ$oQH\QALQAY!sN1p!#7l3!#|E%Hq!tn'dO!&-j0!#{I%!t@3r!t@&!&gt%Hs!u+,N!#7t-!u+%P!#v+/!sj'tQ>@!t-'SHu!&-c:V!#lZ$QO2SHvQ!$%n-H!+?+'2<!s3'SHw!#oo,HxQ>E!sA%QCXO3SHy!#om+Hw!y0%Hw!sm&SHz!&-e7W!tP%RO!&v@$SH{eSH|QH{!+K&+!u{$}!#z#/!+Jl'!#z#&!%E}$O2QDh!tq/~!'N7+BQC\O3SI0QDi!'Mz/BO2SI1eSI2QI1Q?6Q!+G1/QC_O3SI!%_T,?7!uQ%?7!#9S%SI4!sw,!+GL%I5eSI6QI5QDkQ!%Dl/QCaO3SI7!sw,Dl!sw%D!-dM&SI8!sw,!%E/%I9eSI:QI9!&,>+R!{}'I;!&,A2SO!&,A6SO!&,A4!s:'SI!$n$,SI=!&,D+!sH%!u~&>!u,,I<!u,%I!5X+&SI?!&,J/T!t%+@eSIAQI@!&,M,Q!&,F0K!&,F2!~j$124fL!&,F$Hi!'3yB!&%@6CyQ@BO!%1w4LO3Q!&$a;@AQ!&$J$!&$H9@L!'Q3+!'Q#W5!#e++!&[S/!$WG/8!#e+0B{!$X<'!#dA2Eu!s_/O!&\D~!&\D&!&X34!%&O+_O2SIBO3SICQAs!%}~~!%}~<D1QAn!%$:e!'Q99uQEx!$Yc<;O6!$X-baQ@f!$Td6!$Uf[B1!%|o'!%{<'!#d;M!tGW!#i=%a!t<K!'DMaB1QB:!#C~,!s^O!%ze-!z'IHhQ@fQ!%{Z$D:Q14Q33!~d$!z0'!$W}~!s+$~!#5fA!#gQ'!%{8'>f8O2SID!#ff/!#h=1a!&^t2!#8=$!+kT$f:!%#1%!$W}$!-d?'f5Q2!%z0&Q!#gR$H6Q1xQ23!#g<%C!#NH%!#DU,!s+P!$WoU!s+$~!$Wu4\!$kU'vO3Q1F!s=-@sO!%xf&!,JN$!$3z+!sW$!sO'p!$4O$<!sO-Dt!s3$!sT$f<f?fbp+02!-6|$p+02Kp+02Op+02SO!#J#$!#Ji$!$X8$!$Wc$!%x27!vc&p!%[F$!vf0!%wp~!%wpKp!u6,!%wXe!#LT-CQFDg024?!#DZ$!+}W330Q1OQ!8y3,p+031QHgO4Q1Y!$]>%p+01!#MB&!$]F,AO2SIE!s]$F!#V2%!+rl%!s@$F!#M]$fdQ>?ftO6p+02mp+02lg025[!t7'Q1Y!#_;-7O2SIG!#^L-!s8$H!tW$!t:$EQ!,/^/3=!$`k'g027!#DA%p+03B!#Wy$xf1Q!-0a$SIIQ28g027Qf1O1!s2%90!tM/9!#XW%!sA$:IQA!s5$g02;d!s2&!s$%!%#F=C!t9%J!#j+$IK!$6;1IJO1SILQ!#j4+IMQ!#j4+IN!#d|8IKQIM!#dkJIJQIL!#dO%IL!#j4EbO4QIN!uK&A!&b$8!$w~$IO!#b6%!#dw$I!,_M%A!&ax&IOO1SIQQCMO2SIRO2SIS!uH9!+%K$A@QIPQIR!uQLOQI!+bA&IQ!#ir'IO1QCM!$}J&M!&^},I!+ar&HK!#ib1JO2SI!1<x%HM!#iZ4!%Dg$IUO2SIV!#iZ9KQH!tD'HMO2QITQIU!#iZ`J!tM,!#iZ/J!#iZ'tO4QIV!#W4%K!#iW1!&_p+!#iT&KO2SIW!$|S-IWO!$~9:H!xT%X!sU0X!sU$CIQ!&aI%!#i2=K!sf%Y!sf0YO!$~<:R!$~<6R!$~<%HkQHlQHmQHnQHoQ!#Ut1HqQHrQHsQHtQHuQHxQHyQHzQ!#RW$H}QH~Q!#Q_$!#QK-I3QI4Q!#Pd-I7QI8Q!#O}$I;QI=QI>QI?Q!#N'8!'ZRN!$}n3!&Nf+o!$}n-SIZ!%V;3s!$3V+!$6S$SI[!$4}6!&Rk'rO1SI\O2SI]!sa't!$5&'SI^!#O<5I]!#O<'!%Z#'!%YZ/M!$4n+!%[v'B!#OP3!$6P$!&RM'!9Ag&O2SI_!&Vk/I\O1SI!00t$!#P]0!'-#%5O2SIa!sZ&I`O2SIbO!&Ro0I_Q@<!sd2Ia!&S?%!sH+!&T\1!$6},!w/,!vn%I^!#Qs6!so'!tM-!vu+!$;6+!t=+!&Td,LQCpO3SIc!tL6!tJ&IZ!%X]N!#Qd/!'/:&Acf:!#RS/=!#RS,2!#RA9A^!sM/O!&T;D!s6&SQ1Cf=O2!%Yq13!tA-=Q!'{mI!#S8`!'wKA!#<0%d!&R:~!&R:5!#Tv4@gQIB!&R:%!#SEc!#NB?!+Vr$d!#NoHdQ@f!#No+!%#%/!#U2p!tUAgQ@bQAi!u&'AjO7QAv!&SOf!%-AbnQ@bQ!%-1K!%,\fD!'tC`!%,p%!'u:'Ie!taD!%W`f!'40,!$@k9?!zIG!#Y;'!&Qn<O!&Qr~!&Qr%i3H5__x1!'qO$H!#UuM!s%2!$>W6=!$>W1!'q,0Dg!$>t4f;!9eA$xf3Q1Sf4!,Nl/!#VH'=O2f@O2fAO2QDAQ1Ff5f!$3e$f9!s/&QBBf7O2Q!'p}'<!#V`,1FQDDf=O!&Rd&@!$?K$IfQIf!$?K+?Q1Sf!4%01!s:&!3Ro-1Ff>!99$$xf?!t-$!#WGW!#Wkx!'qE93H!#X1@Y!#X18YO!#X1%GI!$g=+!#X#+Y!#Jy$X!#qT-!0=/03h!#S&$b!#XJ%!6@k%Ds!s3$!sw$fVp+03g!'q,%_f`p+03Pfkp!2GJ%!s_$!&Qm3p+02PO!#W@$!#Xf$!&Q`5!t-%!$d@$fR!wq&!#XR~!#XRO!#XFaIIeO3i3I2H!~J$3I!}{$0g02=FQIGQ!#VD%O3O8O<Q!$@L/!%2e+3!'2X$f0!,eI+!-hQ-38O2!#X6-!}H'3!s6$g02>aSIgO2SI!0`S%!sE&f!,AA$!2>\$!z%'!s;'1vO3!#Ew&p!$,h-!#YU%!tl4!$BE-!%/;,3!#A7$i!u1%I!$j0&IhQI!5,M/Ii!t[6!s<+!t\6F7!tP,0!vc$QF:O4SIj!vB,IE!v6+@O2SIk!v90@Q1GQA{O1SIlO2QF:O2SIm!ta,F!&_7$SIn!&_:$Io!tg,!sB&!#4P%pO2SIqO2SIrO2f1QF7QIkQIrfd!s1$mQIq!$0m~!$0mD>@!$$E'Is!#~s+Fh!#8d&xQFkO2QFi!#x{-tQ>E!$}P$!#~G$I!&9y+!sP$Q1xQFi!#~G&Iv!#xt%!$$,&IweSIxQIw!#~1%!$$`$SIy!#~1/QQ!#~11Q!#~1&!#4;$!s5%SIz!th/{!#|g%Q!#~>+|!tj,Iz!tj%I!4G-$O2SI}!#|g+!$#`%I~eSJ0QI~!tl&!%/g$SJ1!$re/!,Z>/!s7&!$re-!%/^%J2!tl-J!$z{&U!#|N'J!,p:+QJ!$T-$QJ!$9{&SJ5!tl,!%5Y%J6eSJ7QJ6!tl&!-JJ$SJ8!$x^/[Q!$x^1!7M2$!tl+!s5%SJ!&iA-J:!tl&[!$$C'J;!tl-!+/>%J!4oG&SJ<!tl,!&G`%J=eSJ>QJ=!$$C+P!#~S&J?!$$C2Q!$$C7Q!$$C5!s:'SJ@!u$/A!$$C+Q!$$C,JB!u,-!,Fz$QJ@!vs+C!$$C/!$&3'JDeSJEQJD!#Y>6Q!#B%;!#~i1!#Sw'MQ!'+Q$!#Y+$JF!sP&JF!$#$b8!$#$;!+PZ1Evf3Q!%X%$!#RJ~!#RJ1IC!$bT1JG!#KcC!%Vbe!#LOf!#KXf!%zUK!%S|&!%RG$Il!#\V$!%S5,!#Jy~!%RH@!#J:0IDf5!#xq9!+:'%3!%Re&9!s6$Q>>!%Ro&1Sf9!%R;$!#JE$Q1v!sK'23f5!%R;$8O2!%y;/8Q!%y1,8Q!%y#%!sY%8!vH$QF1!#yL~!#yL-!#H;4W!#37'H!#H>$!#6`$!%/'%JI!#B_-fO2SJJp+03`QGC!sM%!sl+p+03!s2$ef9f]f^p+01Jp!+9b&!+9]$p+02N!%RN&p!#GO5!#@B&a!v7%!#BJ']!#BJ-!71V$JK!#Ge~!#Ge~!#Ge4F7QIoQIp!#At~!#AtDIsQItQIuQIvQ!#@_$IyQI{QI|QI}Q!#?'$J1QJ3QJ4QJ5Q!#=O$J8QJ:QJ;QJ<Q!#;s$J?QJAQJBQJCQ!#9yU!s%/!#ka1!&A[3H2!#kj%O3SJL!sP-!'=6&!&Ef5MO3Q!&EU&!$yF,w!#hY2!#lw'!&E84!&C'+!&J8&EDQ!#hG-!#hM8@0QJL!$za5!&Bu'!uW,!s~'!&Ea+<!&Cz,!t'-!+fqYA`!'=#0!+f8I!#=L$c!$zK1!#h^-!'=j/C~O!'=j~!'=j?!#h[$!'=RN!#=qD!tvc!$=91s!$=9{D3QAh!';+~!';+S!'8q~!'8qZ!#@`DD8!$>v4O!#d[~!#d[=!#@xD!s%/D<QD=Q!'6H'D?f?O2QD@!#c;$!'5f$DCQDEQ!'53$DG!#Ue%DH!#c2+!#?{U!#@;l!+T;;!+T/-WO!$:V'!#@_1QJIQDpQJHQ!#@A+QDqp+03dp+03e!#@I1f6f9f<!#@H4>!#@M0!s?$NO!#=V$!#@R;QJK!vd,!#@4~!#@4~!#@43HQFIQFJQFKQFLQFMQFNQFOQFPQ!%aE?1`!%aE'>O!'\I+!sI,D!sI&UO2SJM!#UC-QJM!#UA+!s3,!#I5'>E!s;'!%No1!t',!:,W%>VO2SJ!3Zc$SJO!#SM%!$^20Q>IQ!sI&!%Nz1!su,!/N-%>XO2SJ!3Mo$SJ!'1Q%J!'1Q4!sI&!%O,-!sr,G!sr&ZO2SJ!9&m,!se'PQ!s<'!%O5,!se,H!se&[O2SJ!+GO%J!'0Q/!s<'!s_2!9]i%!%aE$!sF&FYQFZQF[QF^QF_QFbQFcQFfQFgQFjQ!%\~$!%\Z$FnQFpQFqQFtQFuQFxQFyQF{QF|QF~Q!%Xl$!%XZ$G2QG3QG4QG6QG7QG9QG:QG;QG<QG=Q!%U1$!%T|$G@QGAQGBQGDQGEQGGQGHQGJQGKQGLQ!%QP$!%QC$GOQGPQGQQGSQGTQGVQGWQGXQGYQGZQ!%Mr$!%MeEf]Q?CO!+Cc0!y~%!%Mx$!%KS$!%HN$!%Ej2GrQGtQGuQGwQGxQGzQ!%D,0G}Q!%CV0H0Q!%C0M!#DY&!+8X$!+8%:1GQ!/o/$SJTQ@DO3!sD&JT!$4N-!#[i$U!#ZL&U!#D\JV!$,Z+!#Ys$Pf7!#Ck,7!#D,/7!%@OD7!+7b$2!sj1!#E47!s6,Bz!$ZmJ!%=a~@fQ!,%Sd!#\iK!%=a0!&2W$!%=a5AlQ!%=V=!+3/f!#?x$Q!za8!+3867!+38=!|g%!s\'!$zF%4!#43-3QID!+38/!+2GZ!#?+$f0!%:k&!%:i/!%:g/30O<!v,$!%:b~!%:b~!%:b~!%:b~!%:bXIpe!~l+1EQ!#uU$!#u@3Ig!#u8%!s>&In!#vh$Ip!#5b$O2e!$R2%!%#b'D!s~+O4i3J2_HpB013Ji3K3STV!s3$K!:M,$n200100001012!s/$0!,VK$4i3L3AR!#BU$Li3M2E!wV$3Mi3N2C!${S$Ni3O2R!${w$OQ!-X2633!$X1$1ap!,VL&SJ!8{AE!sa%!&-6,!sa$O2SJ!/A[$QJ!8{G7JV!sR%!%n~%J!$%q-2!1{h+xQJX!-X>6np+02g!-X>0!s:%QJWp+037!&-6-ei3P2W!&3E$Pi3Q3_H0!vz$Q!w5%!w$+1!w$5012ui3R3LO!sY%R!sS?2!sS$S3SZ!sS%Si3T2C!s2%T!x6?!t4%U3LVS!sS$U!sSEV3VS!yE%V!sS'1!sS<W3NFA!sS$W!sS+!uc<X3INC!sS$X!v8EY2B4!sR$Y!sREZ2B!$6+$Z!sRE[2B!$#m$[!sRE\3LOW!sS$\!sSE]2L!|g%]!sRE^2CR!sR$^!sRE_3LEN!sS$_!sSE`3SP!y,%`!sSEa3FR!y,%a!sSEb3STK!sS$b!sSEc2MI!sR$c!sREd2A!v&%d!sREe2F!y'%e!z+Ef2F!y'%f!s~Eg2F!y'%g!sREh2F1!sR$h!sREi2S5!sR$i!sREj2S!uR%j!sREk2S!uR%k!sREl2S!uR%l!sREm2S!uR%m!sR=i3n4HW16!sN$ni3o4D!z_'o!t0Ep3DLO!sS$p!sSEq4DPO!z`%q!sTEr2CL!sR$r!sREs3AC!#49$s!sSEt4DRNG!sT$t!sTEu4DAT!#5j$u!sTEv2H!tV%v!sREw3AP!|e%w!sSEx3MO!}f%x!sSEy3GZ!$j?$y!sSEz2!x]&z!sR'!};={2F!~;%{!s~E|2A!s2$3|!sRE}2E!sR%}!zg?~2P!#79$~i402LPpB0140i414ST9!{#$41i423MI!{\$42i432WM!s2$3i442MU!s2$4i452H!zG$45i462HW!s2$6i472m!sb%7i481!t0%8i491!sT%9i4:4rest!s4$:i4;2dp!s2$;i4<4file!s4$<i4=1r!s1$=i4>2Σ!s2$>i4?1m!s1$?i4@1s!s1$@i4A3vsh!s3$Ai4B1f!s1$Bi4C3s!,=D$4Ci4D4rsav!s4$Di4E2t!tH%Ei4F3us!s3%Fi4G2lo!s2$Gi4H3Σ!vw$4Hi4I3m!w8%4Ii4J4s0!u=&Ji4K1c!s1$Ki4L2f!te%Li4M1i!s1$Mo").
Qed.

(** The probe store's page as one writable stack range (cases 3 and 8: one probe at sp1 - 4192). *)
Lemma probe1_stk : forall (m1 : mem) lo sp1 (jp : list byte), lo <= sp1 - 4192 ->
  stk asegs m1 lo (sp1 - 4192) -> rw_cells asegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] -> stk asegs m1 lo (sp1 - 96).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#%wcp%1p'2g002LS10g002oS11g003MS12Q!s%1g0042S13O1O1O1S14!s,%5O1S16O1S17O1g004WQ10Q11Q!sG'8O1pB1000g006NS19Q19g000OS1:Q18!s[$:>S1;f2g00>SS1<f!s:$ZS1=!tR5;8S1>Q1>Q15!tX%!s$,S1?O2S1@O2g00CSS1Ag00@fS1Bf4f3Q1<f2Q!sI%CO4g02@;Q1Bf5Q1<f3!s?$g00=3S1Dg02ASS1Eg02Bjg00GaQ17g00VWS1FO2O1S1GQ1DQ!sH$DAS1Hg00K<S1IQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00K[!$\'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1Jf2O2g00?0S1KQ1EO1O3O3O4g02EXQ1Bf6Q1<f4!%`q%L!%`/$Q!%`8&Q1HQ1Jf3O2Q!sd-S1Mf0O5Q1A!sg&Lg00Z9S1N!s1$104S1Og02G8Q1M!tW$2!t?$HSg00[MS1PQ19Q1<f5Q!%c33Q1>Q!%d]&!u<,QO2S1RQ1N!s\&!t{$SQ1O!$-o<J!v&5TO1S1UO2S1VO3S1WQ!tW&!t#%S!t[72Q16!sm3XO2S1YO3g01MK!sg$9!sp%O1Q19f0i201xpB0120!s>-Q19g02I>!s9%f1f0O3O1i211y!sR$1!sX'RQ1Rg01KCS1Z!tm%O2Q1VQ1Yg01NR!t?'!s%/N!tF$!sg'!s19N!sS'Z!tX&\!tc+J?Q1N!t`$2O4O2i221m!s]$2i231n!s1$3!v?$S!se%Q1SO2Q1UQ1Xg02Jcg0000S1[!ta-O!s%$!tY9[!sl'Of0O1O2!s>'TQ1X!sA'XO2O<OBO<!s4$Kg01RHS1\O1Q1:Q1\O1g01Z@S1]!vk$O2g01Z^S1^!w5$g01^NS1_g01[`S1`!s;'\KS1ag01\jS1bQ1bg01]JS1cg01_2S1d!v,$1ndS1e!s1%`gS1f!tP$3O2S1gg01_]S1h!s9$!zS$i!xv$c5g01d?!s=$e!s+$gQ!sL&!zi$jO3!s6'XO2!}6%1aJS1kO7g01dbQ!ts&Q1cO2S1lg01eDf0f2Q1Zg01f6S1mg01fVS1nO2!yZ$mg01g6f0f2O2Q1nO3dg01gb!t3$Ff1O3O4S1oi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!zK%7!sr$!}c'0!uh$!}:&0!uO$!uD&pB1127f0f6O1i287__arith!sx$8O4Q1Wg023a!sn$!sd$6!v5&pQ1UO2!s>$AQ1Bf!t6$7!sC&qf0O4i291z!t[$9f1!sa&!w>$rf0O6!s]&8Q1pQ1rO4g02KH!so$f8Q1q!st&QO2f4f0!zX'KQ!y]2YD!s>$!y`$2O2f!s:$b!wU$O4Q!yi,[<!wl,aQ!yW$Q1cQ1_!s=9d!xv%g01`@S1s!y/'!ye%2!#5;$2S1tQ1jO3S1uO4Q1kO7S1vg01D9Q1b!tD$]j!t,9v!tGBuQ!tB,tQ1iO3!t/&O7O8Q1lQ1o!y&%!xv%!xm%!xe%i2:4__x!}N%:!vV';f0Q!%s,%9cQ1;f1Q1CO2Q1;Q1C!%s-%QO2O2O2!%ti$!y,%!s+$:f0f8f9f6O3!y+&8i2;2SF!s4$;i2<1H!s1$<!s7'=3FR!zD%=i2>3ST!s3%>i2?2LP!s2$?i2@2jp!s2$@i2A3sp!sK%Ai2B2lo!s2$Bi2C2m!s>%Co").
Qed.

(** The poison's premises at the probe's memory [m1], for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_poison_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z) (m1 : mem)
    (jp : list byte),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 256 ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo (sp1 - 4192) ->
  rw_cells asegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  intros until jp. intros HW HS MU WM MI1 ST1 FR1.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  assert (RB : 32 <= vla_R S <= 256) by (unfold vla_R; Z.div_mod_to_equations; lia).
  exact (vla_poison_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S (sp1 - 4192) m1 HW
           ltac:(lia) MU WM MI1 (probe1_stk m1 lo sp1 jp ltac:(lia) ST1 FR1) ltac:(lia) ltac:(lia)).
Qed.

Lemma stk_eq3 : forall (m : mem) lo hi hi', stk asegs m lo hi -> hi = hi' -> stk asegs m lo hi'.
Proof. intros m lo hi hi' H E. subst hi'. exact H. Qed.

Lemma stk_eq3b : forall (m : mem) lo lo' hi hi', stk asegs m lo hi -> lo = lo' -> hi = hi' -> stk asegs m lo' hi'.
Proof. intros m lo lo' hi hi' H E1 E2. subst lo' hi'. exact H. Qed.

Lemma size_map_C8_3 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.

(** The harness's cells lie in the stack from the mode cell's VLA [sp1 - 96] to the entry's sp. *)
Lemma hcells_stk3 : forall (m : mem) (usp sp1 f : Z) (rsav : list word),
  hcellsP m usp sp1 f rsav -> sp1 + 136 <= usp - 104 -> stk asegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f rsav HC SU.
  destruct HC as ((j0 & j1 & j2 & H1) & (vb & HV & _) & (jb & H2) & H3 & H4 & _ & _ & _ & (jv & H8) & _).
  pose proof (stk_of_rw_cells asegs m _ _ H8) as K0.
  pose proof (stk_of_rw_cells asegs m _ _ H1) as K1.
  pose proof (stk_of_rw_cells asegs m _ _ HV) as KV.
  pose proof (stk_of_rw_cells asegs m _ _ H2) as K2.
  pose proof (stk_of_rw_cells asegs m _ _ H3) as K3.
  rewrite size_map_C8_3, H4 in K3.
  cbn [cells_size csize Nat.add] in K0, K1, KV, K2.
  rewrite ?Nat.add_0_r, ?Z2Nat.id in K2 by lia.
  assert (E0 : stk asegs m (sp1 - 96) sp1) by (eapply stk_eq3; [exact K0 | lia]).
  assert (E1 : stk asegs m sp1 (sp1 + 128)) by (eapply stk_eq3; [exact K1 | lia]).
  assert (EV : stk asegs m (sp1 + 128) (sp1 + 136)) by (eapply stk_eq3; [exact KV | lia]).
  assert (E2 : stk asegs m (sp1 + 136) (usp - 104)) by (eapply stk_eq3; [exact K2 | lia]).
  assert (E3 : stk asegs m (usp - 104) usp) by (eapply stk_eq3; [exact K3 | lia]).
  apply (stk_merge asegs m _ sp1 _ E0); [| lia].
  apply (stk_merge asegs m _ (sp1 + 128) _ E1); [| lia].
  apply (stk_merge asegs m _ (sp1 + 136) _ EV); [| lia].
  exact (stk_merge asegs m _ (usp - 104) _ E2 E3 ltac:(lia)).
Qed.

(** The world at the callee's entry, from the world at the case, the probe stores ([m1]: only [P, sp1 - 96) changed,
    still writable stack), the poison ([Σ1], [m2]) and the store of the VLA's base [V] in the last-VLA cell ([m3]):
    env at the VLA's sp, the frame across, the handle, the harness's cells with the new base, the VLA's bytes, the
    runtime, and every byte of client memory kept but the probes' and the cell's. *)
Lemma vla_world_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono asegs m m1 ->
  stk asegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 ->
  rw_cells asegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 1%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f rsav
  /\ (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk asegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono asegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF2, RP2.
  destruct RAF2 as (AR2 & MI2 & WM2 & ST2).
  (* every byte of client memory at Σ and V, but the probes' and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3 x = m x).
  { intros x Hc Hp Hs. rewrite (MU3 x) by (cbn [outside]; split; [exact Hs | exact I]).
    rewrite (RP2 x Hc). apply MU1. cbn [outside]. split; [exact Hp | exact I]. }
  assert (WM03 : wmono asegs m m3) by exact (wmono_trans asegs _ _ _ (wmono_trans asegs _ _ _ WM1 WM2) WM3).
  (* the fake frame, its shadow and musl's errno lie below lo *)
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 16 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (AGF : forall x : word, f <= bv_unsigned x < f + 120 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; left. exists f, 1%nat.
    split; [exact INF | rewrite fs_size_1; lia]. }
  assert (AGS : forall x : word, shad f <= bv_unsigned x < shad f + 16 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; right. exists f, 1%nat.
    split; [exact INF | rewrite fs_size_1, FS1; lia]. }
  assert (AGE : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3 x = m x).
  { intros x Hx. apply AG; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia].
    right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (AGT : forall x : word, sp1 - 96 <= bv_unsigned x < sp1 + 128 \/ sp1 + 136 <= bv_unsigned x < 2 ^ 47 ->
                  m3 x = m x).
  { intros x Hx. apply AG; [left; unfold USTACK_TOP; lia | lia | lia]. }
  (* the harness's cells, the last-VLA cell now V *)
  assert (HC3 : hcellsP m3 usp sp1 f rsav).
  { destruct HC as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ V (conj CELL3 _)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _)
              (ex_intro _ ve _))))))))))).
    - apply (rw_cells_agree_nw asegs m m3 sp1 _ H1). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - unfold vb_okP, FUZZ_STACK_GZ. split; [subst V; unfold vla_R in *; Z.div_mod_to_equations; lia | lia].
    - apply (rw_cells_agree_nw asegs m m3 (sp1 + 136) _ H2). intros x Hx. apply AGT.
      cbn [cells_size csize Nat.add] in Hx. rewrite ?Nat.add_0_r, ?Z2Nat.id in Hx by lia. lia.
    - apply (rw_cells_agree_nw asegs m m3 (usp - 104) _ H3). intros x Hx. apply AGT.
      rewrite size_map_C8_3, H4 in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m3 f _ H5). intros x Hx. apply AGF. unfold hw_hd in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m3 (f + 32) _ H6). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - rewrite FS in H7 |- *. apply (rw_cells_agree_nw asegs m m3 (shad f) _ H7). intros x Hx. apply AGS. unfold hw_sh in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m3 (sp1 - 96) _ H8). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m3 (f + 64) _ H9). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m3 D_defs.ERRNO_A _ H10). intros x Hx. apply AGE.
      cbn [cells_size csize Nat.add] in Hx. lia. }
  (* the VLA's bytes: from the probes' stack, kept by the poison (stack above V) and the cell's store *)
  assert (VLA3 : exists jv, rw_cells asegs m3 V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_split asegs m1 P V (sp1 - 96) STP ltac:(lia)) as [_ SVV].
    destruct (stk_carve asegs m1 V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVV ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. apply (rw_cells_agree_nw asegs m1 m3 V _ FV). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    rewrite (MU3 x) by (cbn [outside]; split; [lia | exact I]). apply RP2. left. unfold USTACK_TOP. lia. }
  (* the stack below V (the poison's own frame) and the runtime after the cell's store *)
  assert (STK3 : stk asegs m3 lo V).
  { apply (stk_transport_disjoint asegs _ m2 m3 lo V ST2 MU3 WM3). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (AR3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m2 m3 [(sp1 + 128, sp1 + 136)] lo AR2); [rewrite SP1, SP0; exact LOW | exact MU3 | exact WM3 |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (AP : apois_R (sp1 - 128 - vla_R S) S = sp1 - 128) by (unfold apois_R; Z.div_mod_to_equations; lia).
  assert (CE1 : rt_ceil RT Σ1 = V).
  { rewrite (apois_ceil RT Σ Σ1 (sp1 - 128 - vla_R S) S VS1); [lia | Z.div_mod_to_equations; lia | lia | rewrite AP, CE; lia
      | rewrite CE; Z.div_mod_to_equations; lia]. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all three changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 1%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk asegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk asegs m3 lo usp).
  { destruct VLA3 as (jv & VL). pose proof (stk_of_rw_cells asegs m3 _ _ VL) as SV. cbn [cells_size csize Nat.add] in SV.
    rewrite Nat.add_0_r, Z2Nat.id in SV by lia.
    apply (stk_merge asegs m3 _ V _ STK3); [| lia].
    apply (stk_merge asegs m3 _ (sp1 - 96) _); [eapply stk_eq3; [exact SV | lia] | exact (hcells_stk3 m3 usp sp1 f rsav HC3 ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3 a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | lia] | lia | lia]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3 (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03 MI3
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3 (owned r) (wz V) tp lo).
  { apply (L_push c s m3 m3 (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MI3]. }
  assert (INF1 : In (f, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3 f 1%nat AR3 INF1) as (_ & _ & _ & APF). rewrite fs_size_1 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 1%nat)) s m3 (owned r) (wz V) tp lo).
  { apply (P3 c (f, 1%nat) s m3 (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_1;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 1%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3 file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3 file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HC3 (conj VLA3
            (conj AR3 (conj STK3 (conj CE1 (conj AG WM03))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG]'s world after the VLA's data is filled (cases 1, 2, 11/3-4: patch 03's memset, the memcpy of
    the input, the NUL): from [m3] to [m3f] only the data [A, A + S) of the client's memory at V changes, and the
    runtime's state [Σ1] and its stack facts hold at [m3f]. *)
Lemma vla_world_preF : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 m3f : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono asegs m m1 ->
  stk asegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 ->
  rw_cells asegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  (* the fill *)
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 128 - vla_R S <= bv_unsigned x < sp1 - 128 - vla_R S + S) -> m3f x = m3 x) ->
  wmono asegs m3 m3f -> mem_inv asegs m3f -> ART RT Σ1 m3f -> stk asegs m3f lo (sp1 - 160 - vla_R S) ->
  stk asegs m3f (sp1 - 160 - vla_R S) (sp1 - 96) ->
  envA Σ1 (cl_push c (f, 1%nat)) s m3f (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3f (wz usp) []
  /\ gzf s m3f file r
  /\ hcellsP m3f usp sp1 f rsav
  /\ (exists jv, rw_cells asegs m3f (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3f /\ stk asegs m3f lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3f x = m x)
  /\ wmono asegs m m3f.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3 FL WMf MIf ARf STf SVf.
  destruct (vla_world_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S P m1 m2 m3 Σ1 HS HW MU1
              WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (_ & _ & _ & HC3 & _ & _ & _ & CE1 & AG3 & WM03).
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* every byte of client memory at Σ and V, but the probes', the data's and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3f x = m x).
  { intros x Hc Hp Hs. rewrite (FL x Hc) by lia. exact (AG3 x Hc Hp Hs). }
  assert (WM03f : wmono asegs m m3f) by exact (wmono_trans asegs _ _ _ WM03 WMf).
  (* the harness's cells: client memory at V, apart from the data *)
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 16 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (FK : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 \/ f <= bv_unsigned x < f + 120
                 \/ shad f <= bv_unsigned x < shad f + 16
                 \/ D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3f x = m3 x).
  { intros x Hx. apply FL; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia].
    destruct Hx as [Hx | [Hx | [Hx | Hx]]].
    - left. unfold USTACK_TOP. lia.
    - right; right; right; left. exists f, 1%nat. split; [exact INF | rewrite fs_size_1; lia].
    - right; right; right; right. exists f, 1%nat. split; [exact INF | rewrite fs_size_1, FS1; lia].
    - right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (CELLf : rw_cells asegs m3f (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw asegs m3 m3f _ _ CELL3). intros x Hx. apply FK. left.
    cbn [cells_size csize Nat.add] in Hx. lia. }
  assert (HCf : hcellsP m3f usp sp1 f rsav).
  { destruct HC3 as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _)
              (ex_intro _ ve _))))))))))).
    all: first [ apply (rw_cells_agree_nw asegs m3 m3f _ _ H1) | apply (rw_cells_agree_nw asegs m3 m3f _ _ HV)
               | apply (rw_cells_agree_nw asegs m3 m3f _ _ H2) | apply (rw_cells_agree_nw asegs m3 m3f _ _ H3)
               | apply (rw_cells_agree_nw asegs m3 m3f _ _ H5) | apply (rw_cells_agree_nw asegs m3 m3f _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw asegs m3 m3f _ _ H7))
               | apply (rw_cells_agree_nw asegs m3 m3f _ _ H8) | apply (rw_cells_agree_nw asegs m3 m3f _ _ H9)
               | apply (rw_cells_agree_nw asegs m3 m3f _ _ H10) ].
    all: intros x Hx; apply FK; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia; lia. }
  (* the VLA's bytes and the stack *)
  assert (VLAf : exists jv, rw_cells asegs m3f V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_carve asegs m3f V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVf ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. exact FV. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all the changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 1%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk asegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk asegs m3f lo usp).
  { apply (stk_merge asegs m3f _ V _ STf); [| lia].
    apply (stk_merge asegs m3f _ (sp1 - 96) _ SVf); [exact (hcells_stk3 m3f usp sp1 f rsav HCf ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3f a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | lia] | lia | lia]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3f (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03f MIf
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3f (owned r) (wz V) tp lo).
  { apply (L_push c s m3f m3f (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MIf]. }
  assert (INF1 : In (f, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3f f 1%nat ARf INF1) as (_ & _ & _ & APF). rewrite fs_size_1 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 1%nat)) s m3f (owned r) (wz V) tp lo).
  { apply (P3 c (f, 1%nat) s m3f (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_1;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 1%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3f file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3f file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03f].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HCf (conj VLAf
            (conj ARf (conj STf (conj CE1 (conj AG WM03f))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z)
    (m1 m2 m3 : mem) (jp : list byte) (Σ1 : rts RT),
  1 <= S <= 256 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono asegs m m1 ->
  rw_cells asegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono asegs m2 m3 -> mem_inv asegs m3 ->
  rw_cells asegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 1%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f rsav
  /\ (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk asegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono asegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#3K6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002LS13g002oS14g003MS15Q!s%1g0042S16O1O1O1S17O1S18O1S19O1S1:O1S1;O1S1<g004WS1=Q13Q14Q17!sW%>O1S1?pB1!ta$@g0059S1Ap,2RTO1g006NS1BQ1BQ1<Q11Q1<O1Q!s7&1Q!se%C!u$$Q1@Q!s_+Q1=g006lp,3ptrp,2DSp,2ISO3!se0B!s4&@!s%'CQ!tJ/9cS1Dg00:>S1Eg00:ZS1FQ16O1f5O2Q1Ef5Q1F!v''!uc$GO1S1HO1S1IO2O2g008CS1J!tp$!t[3!w4&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!ud$p,5cr_ofp,4hpotfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7O[g00;]S1Kg00=3S1Lg00=SS1M!w&%O2S1Ng00>3S1O!s9%g00>SS1PfA!vX-!yc,;8S1QQ1QQ19!yi%!s$,S1RO2Q!s`9!sX$!zC$S1S!sY/TO2O4g00?0S1UQ1NO1S1VO3f=f6O3g00?PS1Wg00@fS1Xf>f7O3g02@;S1YQ1Xf8Q1PfCQ!tH%Lg02ASS1Zg02BjS1[g00GaS1\Q1;g00VWS1]O2O1S1^Q1LQ!sN$DAS1_g00K<S1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00K[S1a!$\-$bO1S1cO1S1dO1S1e!$]'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$qS1f!%ew$UQ1ZO1O3O3O4g00[MS1gQ1Cg016RS1!%d&$f5O2g017jS1iQ1>g02LbQ1PQ1PfDQ1FQ!%fQ$jO2g00DgS1kf:O1O2f:g01:=S1l!sl%?O2O3Q!sz'!s4$O3Q1gQ11Q1NO1g00h_S1m!sF%6O2Q!s2'@!s`%!sP%!%dh$0O2S1nO1S1og00b8S1p!sR%7O2Q!s2'A!s^+Bg00_ES1q!s?%8O2Q!s2'BO2O3g02N?!s6%9g01>MS1rQ1;Q1\!s+$!ub$H!%e+95!%e/%!v~1sO2Q1kf>O1O2O2O2fLf=f<O6g02OY!uP+D!t|-!s2$!tD4IQ!sq'?!sq+>f=O5Q1KQ1LQ1NQ!%g`,Z9S1tfJQ1jO2Q!s0%F!t|17!tq,uO1S1vO2O4Q1VO3!s}$3Q1WQ1Xf?f>O3g00B=S1w!s7$O2Q!%fq$@Q1tfM!t1&LQ1ZQ1[!u%0M!u%+C!u%&1!z#-4f=Q!%l]~!%l]wXfWfVfUfTfSfRfQfPfOfNfMfLfK!%ly-O[Q1Dg00FDS1x!uY1!uO/!te$!tT92RTfT!t;%!vR$M!sg%Q1B!%jW$y!w0%fRO2S1zfQfSO@!tB%HGS1{!sg'UO3Q1D!ur'!sv$LfUfKQ1zg00I\S1|O7Q1DQ!tu^J!vR,fW!zC'0fNQ1`Q1aO1O4S1}O2S1~fLfKg00L:S20!xb5!x$5fIO6!yh+fOQ1TO2S21O2S22!ui/MUS23Q1X!yc:!y^j!xS$HfIOB!tD%NnS24!t<3fIO4!sE%PKS25!sE=QgS26fKfR!yX$PO5!s=%SGS27Q1XfKfGg00T^S28fFO1!s]'V6S29!%w>&DQ1EQ1]f0O2S2:g00W5S2;f0Q!%vQ$i201xpB0120S2<fF!xz$Q2;Q1]g00WQS2=Q1BfFO2S2>O2S2?g00XfS2@Q1XfLfHQ!sG%GO2O4!%yo$!yc$!|O&Q1~fLQ22fGQ2>!u6$!t&%fGO2!tj't!sC%2fS!s:%2;Q2>g00ZV!#4?&6O1O1!s3$Q!s%-!#6G'S2AO1S2BO2S2C!sj$g00[3S2D!#7v$fOQ1PfR!uh%3!s:2!t0%u!sn%EO2O3!th&!#8X%[gS2FfO!sO$9O1S2!u0$]!vF%!sK$Q2F!so&8O1S2H!sF/!uU$Sg00\GS2IO2fR!un/RQ2HO2g00]iS2J!ut+1]fNO2S2K!t10N!t1$:O1S2L!t14NQ1jO2S2MQ1P!#:L'!{p$Ng00`]S2OO2S2P!t2&!s]$2M!#:C6!s%8!w:+5!wI1!s%42A!vg%Q!#;'32R!s93!s$5S2!xq$E!tfL!to5!s%J!se2H!tP,TO1S2UO1!s$aS2VfNO2!x[&!#6i%JfK!wz&w!}t$!zi'CSS2W!~-%SQ2!}}%!xf$o!#>-'J!#<-%nQ1}!s;+!xN$X!#AP$!y?'!xj'JO2Q2N!s@$g00cSS2Yg00cmS2ZQ12fX!z5$dMS2[!#7%&fY!t~+EQ1tQ1Pg00ddS2\!t<-]Q!s5'JO2O2!#;9&IO1O2Q1tg00f?S2^g00gdS2_!#43&t!#3U$hCS2`Q12Q1B!#;{&fXO4O5!tH'2YQ2ZQ1N!#A&'!t4$Q2[!s=2!tZ$aO2S2bg00j8S2cfY!#>~$!u7&2P!#3U'Y!sf'nQ2!un%kZS2d!s0$m9S2e!s['g00nUS2fQ2]!v#-g0104S2gQ2bO1g010TS2hO2g0125S2i!t3&?g013OS2j!ui&!s/+1Dg013iS2k!#B]-f1f0O4S2l!#;{+fZO1!~1'f1!x`%!~:$J!#6a%IO2S2mO2S2nQ1t!sh$2S2o!#Cn$i211npB0121O2i221p!s3$2O2!#7;'!te$D!t/&Of0O2Q!#8W$tfOQ1j!sn%!um/4@S2p!#5Q%!&+@'2qO2!}VW!~^IrO2S2s!tj/Q2sQ2H!tk%!w<$4`S2tg0159S2u!y$+VO2S2v!|%+!s5$wQ1PfQQ1TO2f1O4O1!v%%pB1120!|A'C!#K+'!w8$iQ1>fM!s-%g018GS2xg019`S2yQ1PQ!#Kg&!z@$zfO!v'&7O1S2{!#F<$h!sH+O3!}S&g01;VS2|fMO1!wG&RQ2z!uF$=6S2}!#>B6!uj'!s$k!tG$!#CI\A!#CI,X!#CI+O!#CI+O2fMfCQ!#C>IJ!#C>,Q1PfP!#J$'FO1O2S2~O2fRfTO@!#Et-XfMfMfLfC!#FZ%!~C$V!#Ev$!#Cf~!#Cf&MfCfIfJOB!t?$6fCfSfPfOfQ!#@k%j!yh$C!#Lm%D!uR&Q!uR+G!uR$30!#L|&_g02Q2S31Q1t!sF&Q2LO2O!~=$!#Ly-i232jv!~4$!#@1&!#9N%AfC!#C=%WQ1XfCfTQ2~!#9<+B!zs+AO2Q2~!#3k%<Q!|M-LO!#Pj+LO2Q30!#Pm$f0O2S32O4Q2t!~y'PfR!&7&%!sH$!uF$3!}g$Q33!sE&TO2S3!{$%1!sa-tfS!#@7$35!sd&2O2S36!sd&6!sH&v!zq&1!u6$?fGf3O1fPf3O1O3!}{+!s+/!~/$!ut$LfCO3!{c5f0!{b_VfYfXfWQ!#Mi'TO2fSfU!zZ$!wN+WfX!#Ma0ZfYfOfXfN!s\&UO2Q!#MceM!}@-Z!}@,Q!#Mc,37O2S38fOfN!}FKL!}F+34O2S39fTfV!uW%!|g~!|g+OfNfKfL!|g&!#MJ4L!{7%!#ME5!s@'6fNfUfRfQfS!}C&7Q1XfNfJQ28fI!#M6%Q!#M1$2<fI!#LZ,Q2mO2S3:Q!#LF$OfK!#<c%JO2S3;!#LI738fOQ39fJQ2m!#LI-J!#<4'2nfV!#>^%;Q2mQ!#Kd%Q!#K_'RQ1PfU!#K_0!s:&!#KR3!#K,$!#KE8UQ!#K=5VQ2IO2!z3%!s:'!sO&!#K30Q!t42QQ!#K$5Q!}o&<!#K$-WO2S3=Q2OO2S3>!uS,EQ3<Q!#IC&2VfQO!#G11MfN!#G1-N!sa&!}x$NfVQ34!#G+6MO!#G+&37!s;+!tR$?!#G+8MO2Q3=!xV&!#E2$2f[!#E$$!#Fu&\O!#Fu1!#Fa'!t$$@!s5+MO!#Fp,L!#Fp%Q2^Q!#Ff0Q!#Fa3[!#Fa?!s}$!#Fa4WO2O2S3AQ2cf\!#FY/3>!yl+!#FY,3?O2Q2dO2Q!#FO+Q2fQ3@!uT/2gQ3AO1Q2hO2Q!#F;&3:Q!#F66Q!#F1$!#Ez/]!#Ez/!wV$!y4$M!|=&L!uC%!#Ek%!#Ef&!#Ea@R!#Ea/R!y~&B!w]12pfRQ2qO2Q2rO2S3C!#DR/3C!#DR,Q2t!#:y-YO2S3D!yE+!s5$EQ1PfT!#DHK!u^$iQ1>fP!s-%Q2xQ!#D>0!yB$FfRO2Q!#D61W!#D6,Q2|fP!#D1'UQ3FO2Q!#D+5L!#D+y!}4&XfY!#:G0[fZfPfYfO!#:G%!yv$!#:GdN!#:G,[!#:G+R!#:G-GO2S3HfPfO!#:GJM!#a#-S!#?R%IO2S3JfUfW!#:Q~!#:Q0PfOfLfM!#:Q;M!#:Q;!s@'6fOfVfSfRfT!#:Q-OfKQ28fJ!#:Q3J!#:Q-3;O2S3K!#:Q%PfL!}:&K!#_q93HfPQ3JfKQ3;!#:N-K!|v-!sC%2fW!#3g%;Q3;!#:U4SQ1PfV!#:U0!s:&!#:U7S!#:U9V!#:U6W!#:U$V!td/V!#:U6RO2S3L!sw0R!#:X33B!#:N-XO2S3M!#:N%N!uL,!sN$!#:N,R!|@3NfO!#:N-O!sa&W!wt%WQ3I!#:N6!t0$!#:N$G!s;+!tR$O!#:N8NO2Q3M!#:N1\!#:N0]O!#:N:!t$$!s5,NO!#:N,M!#:NM\!#:N?!#]m$!#:N3!tK$QO2S3RQ2cf]!#:Q0N!yh+!#:Q-O!#:Q9P!uW/2gQ3R!#:Q3K!#:QK^!#:Q/!wY$!yj$N!|=&MO2S3SO2S3T!#:WQS!#9z+35O!#:M2S!#:M-U!#:M0U!#:M<ZO2S3V!yD+!s5$W!#DU%!#:MI!uZ$iQ1>fQ!#:M:!wt$XfS!#:M4X!#:M1Q!#:M'VQ3X!#:M8M!#:Mr!t@$!#9n\E!#9n,\!#9n+S!#WQ/QfG!#9hJN!#WQ1T!#T}'J!#T}$YO2fVfX!#WQ0\fQfQfPfG!#<C%!{h$!#WQ~!#WQ1QfGfMfN!#WQ'GfWfTfSfU!#WQ7H!uR&U!uR+K!uR%Z!#WQ'Q!#WL'K!#WL;!#WF6EfG!ye&WQ1XfGfXQ3Y!#WF6EO2Q3!#@%$!#WF1!~p$p!s2,3ZQ!#W<3V!#W<$!#W20V!#>^%[!yo$!#W20W!#EA%\Q!#W$0W!#W$4Kf3O1fT!#W$GPfG!#W$:!v/&Zf[O3S3]!yD/^f]fSf\fR!yD&YO!#BagQ!{q-^!{q,U!#Ba-^O2S3_fSfR!{wKP!#V&+[O2S3`fXfZ!#BW~!#BW0SfRfOfP!#BW;P!#BW;!s@'6fRfYfVfUfW!#BW-RfNQ28fM!#BW3M!#BW/SO2S3a!#BW%SfO!#9@%NO2S3b!#BZ8_fSQ3`fNQ3!#WC&!#x+$EQ3TfZ!#;b%;Q3S!#BL4VQ1PfY!#BL0!s:&!#BL7V!#BL9Y!#BL6Z!#BL$Y!#:[,!sO'!#BL0U!t42U!#U{6U!|`&c!#BS-!y8$d!#BS%e!uS,EQ3c!#BS-UO!#BS1QfR!#BS-!#|%%!#3K$RfZQ3[!#BS6QO!#BS'^!s;+!tR$f!#BS8QO2Q3d!#BS1_!#BS0`O!#BS:!t$$g!s5+QO!#BS,P!#BSM_!#BS?!#Y7$!#BS3[O2O2S3hQ2cf`!#BP0e!yl+!#BP-f!#BP9g!uT/2gQ3h!#BP3a!#BPKa!#BP/!wV$!y4$Q!|6&P!uC%!#BJOV!#U{/V!y~&iO!#BT2V!#BT-j!#BT0j!#BT<]O2S3k!yE+!s5$lQ1PfX!#BTK!u^$iQ1>fT!#BT:!yB$mfV!#BT4[!#BT1T!#BT'YQ3m!#BT8P!#BTu!#:,'_f^fTf]fS!#:,%!yc$!#:,dR!#:,,_!#:,+V!#:,-nO2S3ofTfS!#:,JQ!#Uh-W!#>0%pO2S3qfYf[!#:7~!#:70TfSfPfQ!#:7;Q!#:7;!s@'6fSfZfWfVfX!#:7-SfOQ28fN!#:73N!#:7/bO2S3r!#:7%TfP!}#&O!#Uh:ofTQ3qfOQ3b!#Uh-O!|c-!sC%!#dd$!sG%3b!#:B4WQ1PfZ!#:B0!s:&!#:B7W!#:B9Z!#:B6[!#:B$Z!td/Z!#:B6VO2S3s!sw0V!#Uh4i!#:;-\O2S3t!#:;%u!uL,!sN$!#:;,VO!#:;1RfS!#:;-!$,C&W!wt%[Q3p!#:;6!'-9$Q1nQ3n!s;+!tR$v!#:;8RO2Q3t!#:;1`!#:;0aO!#:;:!t$$w!s5+RO!#:;,Q!#:;M`!#:;?!#X|$!#:;3!tK$xO2S3yQ2cfa!#:>0u!yh+!#:>-v!#:>9w!uW/2gQ3y!#:>3r!#:>Kb!#:>/!wY$!yj$R!|=&QO2S3zO2S3{!#:DQW!#Uh,!#mn12pfW!#::-|!#::0|!#::<^O2S3!$7\+!s5$~!#DB%!#::I!uZ$iQ1>fU!#:::\O2S40fW!#::4\!#::1U!#::'ZQ40!#::8Q!#::p!t>$!#9l\I!#9l,`!#9l+W!#Uf/UfK!#9fJR!#Uf1X!#S:'NO1O2S41O2fZf\!#Uf0`fUfUfTfK!#<A%!{f$!#Uf~!#Uf1UfKfQfR!#Uf'Kf[fXfWfY!#Uf7L!uR&Y!uR+O!uR%2!#Uf5O!#UfOI!$@V&!$@D&\Q41!#Uf6IO2Q4!}b'<Q2uQ2aQ2XQ42!#UT4Z!#UT6Z!#>J$4!#T=$!#UT0[!#Dr$44!#UT1[!#UT4Of3O1fX!#UTGTfK!#UT8!xv+af`fVf_fU!xv&\O!#B9gU!{K-b!{K,Y!#B9,45O2S46fWfV!{QKT!{Q+43O2S47f\f^!#B/~!#B/0WfVfSfT!#B/;T!#B/;!s@'6fVf]fZfYf[!#B/-VfRQ28fQ!#B/3Q!#B//zO2S48!#B/%WfS!#8p%RO2S49!#B2746fWQ47fRQ3z!t?%!#nb%EQ3{f^!#;:%;Q3z!#A|4ZQ1Pf]!#A|0!s:&!#A|7Z!#A|9]!#A|6^!#A|$!$Eq-!sO'!#A|0Y!t42Y!#U@6Y!|L&:!#B'-_O2S4;!#B'$4<!uS,EQ4:!#B'-!$JH+!~p&UfV!#B'-!$$m&!|_$Vf^Q43!#B'6UO!#B'&45!s;+!tR$=!#B'8UO2Q4;!#B'1c!#B'0dO!#B':!t$$>!s5+UO!#B',T!#B'Mc!#B'?!#XT$!#B'3_O2O2S4?Q2cfd!#B$/4<!yl+!#B$,4=!#B$84>!uT/2gQ4?!#B$248!#B$Ke!#B$/!wV$!y4$U!|6&T!uC%!#AzOZ!#U@/Z!y~&@O!#B+2Z!#B+,4A!#B+/4A!#B+<aO2S4B!yE+!s5$CQ1Pf\!#B+K!u^$iQ1>fX!#B+:!yB$DfZ!#B+4_!#B+1X!#B+']Q4D!#B+8T!#B+~!#B+SV!#9_,c!#9_+Z!#9_-EO2S4FfXfW!#9_JU!#Tr-[!#=N%GO2S4Hf]f_!#9i~!#9i0XfWfTfU!#9i;U!#9i;!s@'6fWf^f[fZf\!#9i-WfSQ28fR!#9i3R!#9i-49O2S4I!#9i%XfT!|Y&S!#Tr94FfXQ4HfSQ49!#Tr-S!|=-!sC%!#c[$!sG%49!#9t4[Q1Pf^!#9t0!s:&!#9t7[!#9t9^!#9t6_!#9t$^!td/^!#9t6ZO2S4J!sw0Z!#9w34@!#9m-`O2S4K!#9m%L!uL,!sN$!#9m,ZO!#9m1VfW!#9m-!$$1&W!wt%_Q4G!#9m-2w!#9d&E!#3E'!tI$M!#9d8VO2Q4K!#9d1d!#9d0eO!#9d:!t$$N!s5+VO!#9d,U!#9dMd!#9d72v!#9[6!tB$!vd$PQ2cfe!#9^0L!yV+!#9^-M!#9^9N!uN/2gQ4P!#9^3I!#9^Kf!#9^/VO!#9^&V!|'&UO2S4QO2S4R!#9dQ[!#9/+44O!#9Z2[!#9Z-S!#9Z0S!#9Z<bO2S4T!y;+!s5$U!#Cb%TO2S4V!#9]F!u]$iQ1>fY!#9]:!ww$W!$Eh$!#9]0`!#9]1Y!#9]'^Q4W!#9]8U!#9]n!t<$!$QZhd!#9[+[!#Ta/Y!$>3LV!#Ta1\!#R5'R!#R5$XO2f^f`!#Ta0dfYfYfX!$@f'!{g$!#Ta~!#Ta1YfOfUfV!#Ta'Of_f\f[f]!#Ta7P!uR&]!uR+S!uR%Y!#Ta5S!#TaOM!$:^&!$:Q&`Q4X!#Ta6MO2Q4!$Wm$!#Ta%3QQ3OQ4Y!#Ta4^!#Ta6^!|1&Z!y]$!#Ta0_!#D;%[!#Ta1_!#Ta4Sf3O1f\!#TaGXfO!$[9tX!{#-e!{#,\!{#0ZfY!{#KW!#T7+VO2f_fa!#AI~!#AI0[fZfWfX!#AI;X!#AI;!s@'6fZfaf^f]f_!#AI-ZfVQ28fU!#AI3U!#AI/QO2S4\!#AI%[fW!#8D%VO2S4]!#AL6!wB-f!wB,]!#Ex-^O2f!%2i&4ZO2fVQ4!$e[%!#mY%EQ4Rfb!#;9%;Q4Q!#Ai4^Q1Pfa!#Ai0!s:&!#Ai7^!#Ai9a!#Ai6b!#Ai$a!#:2,!sO'!#Ai0]!t42]!#T_6]!|J&_!#Ap-cO2S4`!#Ap%a!uS,EQ4_!#Ap-!$Db+!~n&YfZ!#Ap-!$#Q&!|]$ZfbQ4Z!#Ap-3E!#Ap&!$&p+!tI$b!#Ap8YO2Q4`!#Ap1g!#Ap0hO!#Ap:!t$$c!s5+YO!#Ap,X!#ApMg!#Ap73D!#Ap6cO2O2S4dQ2cfh!#Am0a!yZ+!#Am-b!#Am9c!uK/2gQ4d!#Am3\!#AmKi!#Am/YO!#Am&Y!|O&XO!#TMT^!#TM/^!yl&!#FF12pf^!#Aq-f!#Aq0f!#Aq<eO2S4g!y<+!s5$hQ1Pf`!#TMK!u^$iQ1>f\!#An:!y9$if^!#An4c!#An1\!#An'aQ4i!#An8X!#Anr!#7z~!#7z&\f[fXfY!#7z;Y!#7z;!s@'6f[fbf_f^f`!#7z-[fWQ28fV!#7z3V!#7z/]O2S4j!#7z%\fX!zQ&W!#RE8!#7w,g!#7w+^!#7w-kO2f\!#VA+_!#?-%lO2fWQ4]!#Rz-W!zj-!sC%!#a=$!sG%4]!#874_Q1Pfb!#870!s:&!#877_!#879b!#876c!#87$b!td/b!#876^O2S4m!sw0^!#Rz4e!#80-dO2S4n!#80%o!uL,!sN$!#80,^!z:'3]!sn$w!x9$!sV&W!xF%cQ4l!#7}/W!#7}&!$5P+!t>$p!#7}8ZO2Q4n!#7}1h!#7}0!$781!#7},!t$$q!s5+ZO!#7},Y!#7}Mh!#7}8V!#7}6!tB$rO2S4sQ2cfi!#8$0o!yK+!#8$-p!#8$9q!uN/2gQ4s!#8$3j!#8$Kj!#8$/ZO!#8$&Z!|U&YO2S4tO2S4u!#8-Q_!#Ro,[O!#7|2_!#7|-v!#7|0v!#7|<fO2S4w!y;+!s5$x!#Ar%!#7|I!uZ$iQ1>f]!#7|:!wt$y!$BY$!#7|0d!#7|1]!#7|'bQ4y!#7|8Y!#7|l!t:$!$NBhh!#5T+_!#Ji/]!$;5LZ!#Rj1`!#P>'V!#P>$zO2fbfd!#Rj0hf]f]f\!$=h'!{b$!#Rj~!#Rj1]fSfYfZ!#Rj'Sfcf`f_fa!#Rj7T!uR&a!uR+W!uR%{!#Rj5W!#RjOQ!$7`&!$7S&dQ4z!#Rj6QO2Q4z!}^&!#Rj$xQ3vQ4{!#Rj4b!#Rj6b!#:b%|!y]$!#Rj0c!#BX%}!#Rj1c!#Rj4Wf3O1f`!#RjG\fS!#Rj9!xR~!xR+^f]fZf[!#?{;\!#?{;!s@'6f^fefbfafc!#?{-^fZQ28fY!#?{3Y!#?{/tO2S4~!#?{%_f[!#6L%ZO2S50!#?~Aj!}P,a!#?~,51O2f_!#Pw&|O2fZQ4t!tj%!#i^%EQ4uff!#9A%;Q4t!#?f4bQ1Pfe!#?f0!s:&!#?f7b!#?f9e!#?f6f!#?f$!#:M+1t!sO'!#?f0a!t42a!#Pw6a!zW%52!#?m-gO2S53!#?m$54!uS,EQ52!#?m-!$?q+!|{&]f^!t'&w!x6$!sa&!zj$^ffQ4|!#?x/l!#?x%51!#9c'!tI$5!#?x8]O2Q53!#?x1k!#?x0lO!#?x:!t$$6!s5+]O!#?x,\!#?xMk!#?x8k!#?x6gO2O2S57Q2cfl!#?u/54!yZ+!#?u,55!#?u856!uK/2gQ57!#?u3~!#?uKm!#?u/]O!#?u&]!|O&!$@Z$!#?oPb!#Pw/b!yl&8O!#?y2b!#?y,59!#?y/59!#?y<iO2S5:!y<+!s5$;Q1Pfd!#?yK!u^$iQ1>f`!#?y:!y9$<fb!#?y4g!#?y1`!#?y'eQ5<!#?y8\!#?yp!#6_5]!#6_;!s@'6f_fffcfbfd!#6_-_f[Q28fZ!#6_3Z!#6_-50O2S5=!#6_%`f\!y6&[!#O\Ck!#6\+b!#6\->O2f`!#O\+c!#;x$5?O2f[Q50!#O\-[!yO-!sC%!#\C$!sG%50!#6t4cQ1Pff!#6t0!s:&!#6t7c!#6t9f!#6t6g!#6t$f!td/f!#6t6bO2S5@!sw0b!#6w358!#6m-hO2S5A!#6m%B!uL,!sN$!#6m,bO!#6m1^f_!#6m-!#x?&W!xQ%gQ5?!#6m/~!#6m&>!|W+!tI$C!#6m8^O2Q5A!#6m1l!#6m0mO!#6m:!t$$D!s5+^O!#6m,]!#6mMl!#6m8}!#6m6!tB$EO2S5FQ2cfm!#6p0B!yV+!#6p-C!#6p9D!uN/2gQ5F!#6p25=!#6pKn!#6p/^O!#6p&^!|`&]O2S5GO2S5H!#6vQc!#Og,}O!#6l2c!#6l-I!#6l0I!#6l<jO2S5J!y;+!s5$K!#@b%!#6lI!uZ$iQ1>fa!#6l:!wt$L!$=$$!#6l0h!#6l1a!#6l'fQ5L!#6l8]!#6lj!t8$!$Hghl!#5]+c!#Oe/a!$6$L^!#Oe1d!#M9'ZO1O2S5MO2fffh!#Oe0lfafaf`fW!#Oe%!{`$!#Oe~!#Oe1afWf]f^!#Oe'Wfgfdfcfe!#Oe7X!uR&e!uR+[!uR%N!#Oe5[!#OeOU!$2S&!$2F&hQ5M!#Oe6UO2Q5!$xG%!#Oe$4OQ4MQ5N!#Oe4f!#Oe6f!#:k%O!y]$!#Oe0g!#AF%P!#Oe1g!#Oe4[f3O1fd!#OeG`fW!#Oe:!#>k4_!#>k;`!#>k'bfifffefg!#>k-bf^Q28f]!#>k3]!#>k/GO2S5Q!#>k%cf_!#51%^O2S5R!#>nAn!|7,e!#>n-SO2fc!{e&5OO2f^Q5G!#NL%!#e0$EQ5Hfj!#7~%;Q5G!#>V4fQ1Pfi!#>V0!s:&!#>V7f!#>V9i!#>V6j!#>V$i!#6w,!sO'!#>V0e!t42e!#NL6e!y>&T!#>]-kO2S5U!#>]%V!uS,EQ5T!#>]-!#r4+!{b&afb!#>]-!#u/&!yQ$bfjQ5O!#>]-4C!#>]&S!#8H'!tI$W!#>]8aO2Q5U!#>]1o!#>]0pO!#>]:!t$$X!s5+aO!#>],`!#>]Mo!#>]74B!#>]6kO2O2S5YQ2cfp!#>Z0V!yZ+!#>Z-W!#>Z9X!uK/2gQ5Y!#>Z3Q!#>ZKq!#>Z/aO!#>Z&a!|O&!%#s$!#>TP!#wh/ff!yl&ZO!#>^2f!#>^-[!#>^0[!#>^<mO2S5\!y<+!s5$]Q1Pfh!#>^K!u^$iQ1>fd!#>^:!y9$^ff!#>^4k!#>^1d!#>^'iQ5^!#>^8`!#>^n!#6C5a!#6C'cfjfgfffh!#6C-cf_Q28f^!#6C3^!#6C/RO2S5_!#6C%df`!xr&_!#N0Co!#6@+f!#6@-`O2fd!#N0+g!#:C%aO2f_Q5R!#N0-_!y3-!sC%!#YT$!#6X%R!#6X4gQ1Pfj!#6X0!s:&!#6X7g!#6X9j!#6X6k!#6X$j!td/j!#6X6fO2S5b!sw0f!#N04Z!#6Q-lO2S5c!#6Q%d!uL,!sN$!#6Q,fO!#6Q1bfc!#6Q-!#sX&W!xQ%kQ5a!#6Q/U!#6Q&`!|;+!tI$e!#6Q8bO2Q5c!#6Q1p!#6Q0qO!#6Q:!t$$f!s5+bO!#6Q,a!#6QMp!#6Q8T!#6Q6!tB$gO2S5hQ2cfq!#6T0d!yV+!#6T-e!#6T9!#Sb-Q2gQ5!%3\35_!#6TKr!#6T/bO!#6T&b!|`&aO2S5iO2S5j!#6ZQg!#5}+5PO!#6P2g!#6P-k!#6P0k!#6P<nO2S5l!y;+!s5$m!#@F%!#6PI!uZ$iQ1>fe!#6P:!wt$n!$6Z$!#6P0l!#6P1e!#6P'jQ5n!#6P8a!#6Ph!t6$!#N-\Y!#5[,p!#5[+g!#N-/ef[!#N-Jb!#N-1h!#KZ'^!#KZ$oO2fjfl!#N-0pfefefd!$?J&!{^%!#N-~!#N-1ef[fafb!#N-'[fkfhfgfi!#N-7\!uR&i!uR+_!uR%p!#N-5_!#N-OYf[!y[&!$,]%lQ5o!#N-6YO2Q5o!}Z&!#N-$rQ4pQ5p!#N-4j!#N-6j!#:i%q!y]$!#N-0k!#A$%r!#N-1k!#N-4_f3O1fh!#N-Gdf[!#N-:!#>O4c!#>O'ffmfjfifk!#>O-ffbQ28fa!#>O3a!#>O/iO2S5s!#>O%gfc!#4m%bO2S5t!#>RAr!{u,i!#>R-uO2fg!#Ml&qO2fbQ5!y?&!#c@%EQ5jfn!#7b%;Q5i!#>:4jQ1Pfm!#>:0!s:&!#>:7j!#>:9m!#>:6n!#>:$m!#6[,!sO'!#>:0i!t42i!#Ml6i!x|&v!#>A-oO2S5w!#>A%x!uS,EQ5v!#>A-!$4Q+!{H&eff!#>A-!#q|&!y7$ffnQ5q!#>A/h!#>A&u!#8+'!tI$y!#>A8eO2Q5w!#>A1s!#>A0tO!#>A:!t$$z!s5+eO!#>A,d!#>AMs!#>A8g!#>A6oO2O2S5{Q2cft!#>>0x!yZ+!#>>-y!#>>9z!uK/2gQ5{!#>>3s!#>>Ku!#>>/!t7$!xz$e!|O&!$xG$!#>8P!%J?/fj!yl&|O!#>B2j!#>B-}!#>B0}!#>B<qO2S5~!y<+qO2S60Q1Pfl!#>BK!u^$iQ1>fh!#>B:oO2S61fj!#>B4o!#>B1h!#>B'mQ61!#>B8d!#>Bl26fgfnfkfjfl!#6#-gfcQ28fb!#6#3b!#6#/tO2S62!#6#%hfd!xV&c!#MPCs!#5|+j!#5|,63O2fh!#MP+k!#9e$64O2fcQ5t!#MP-!$O,-!sC%!#XX$!#6<%!$+P5kQ1Pfn!#6<0!s:&!#6<7k!#6<9n!#6<6o!#6<$n!td/n!#6<6jO2S65!sw0j!#MP4|!#65-pO2S66!#65$67!uL,!sN$!#65,jO!#651ffg!#65-!#qA&W!xQ%oQ6!&1:/4x!#65%63!{w+!tI$8!#658fO2Q66!#651t!#650uO!#65:!t$$9!s5+fO!#65,e!#65Mt!#658w!#656!tB$:O2S6;Q2cfu!#68/67!yV+!#68,68!#68869!uN/2gQ6;!#68262!#68Kv!#68/fO!#68&f!|`&eO2S6<O2S6=!#6>Q!#L},5rO!#642k!#64,6>!#64/6>!#64<!sU$?!y;+!s5$@!#@&%!#64I!uZ$iQ1>fi!#64:!wt$A!$33$!#640p!#641i!#64'nQ6A!#648e!#64f!t4$!#MN\]!#5Y,t!#5Y+k!#MN/if_!#MNJf!#MN1l!#Jz'bO1O2S6BO2fnfp!#MN0tfififh!$;y&!{\%!#MN~!#MN1if_feff!#MN'_foflfkfm!#MN7`!uR&m!uR+c!uR%C!#MN5c!#MNO]!$'Q&!$'D&pQ6B!#MN6]O2Q6B!}X&<Q2uQ5EQ5CQ6C!#MN4n!#MN6n!#:g%D!y]$!#MN0o!#@b$6E!#MN1o!#MN4cf3O1fl!#MNGhf_!#MN:6fifpfmflfn!#>3-jffQ28fe!#>33e!#>3-!#45$F!#>3%kfg!#4Q%fO2S6G!#>6Av!{[,m!#>6-HO2fk!{1&6DO2ffQ6<!#M4%!#bD$EQ6=fr!#7F%;Q6<!#=v4nQ1Pfq!#=v0!s:&!#=v7n!#=v9q!#=v6r!#=v$!$Va-!sO'!#=v0m!t42m!#M46m!xb&I!#=}-sO2S6J!#=}%K!uS,EQ6I!#=}-!$1v+!{-&ifj!#=}-!#pd&!xu$jfrQ6D!#=}-5;!#=}&H!#7h'!tI$L!#=}8iO2Q6J!#=}1w!#=}0xO!#=}:!t$$M!s5+iO!#=},h!#=}Mw!#=}75:!#=}6sO2O2S6NQ2cfx!#=z0K!yZ+!#=z-L!#=z9M!uK/2gQ6N!#=z3F!#=zKy!#=z/!sf$!xz$i!|O&!$p}$!#=tPn!#M4/n!yl&OO!#=~2n!#=~-P!#=~0P!#=~<uO2S6Q!y<+!s5$RQ1Pfp!#=~K!u^$iQ1>fl!#=~:!y9$Sfn!#=~4s!#=~1l!#=~'qQ6S!#=~8h!#=~j!#5k$kfgQ28ff!#5k3f!#5k/GO2S6T!#5k%lfh!xB&g!#LxCw!#5h+n!#5h-UO2fl!#Lx+o!#97%VO2fgQ6G!#Lx-!%xh-!sC%!#Wd$!#6$%!$&|5oQ1Pfr!#6$0!s:&!#6$7o!#6$9r!#6$6s!#6$$r!td/r!#6$6nO2S6W!sw0n!#6'36O!#5y-tO2S6X!#5y%Y!uL,!sN$!#5y,nO!#5y1jfk!#5y-!#p1&W!xQ%sQ6V!#5y/K!#5y&U!{c+!tI$Z!#5y8jO2Q6X!#5y1x!#5y0yO!#5y:!t$$[!s5+jO!#5y,i!#5yMx!#5y8J!#5y6!tB$\O2S6]Q2cfy!#5|0Y!yV+!#5|-Z!#5|9!$Il-Q2gQ6]!#5|3T!#5|Kz!#5|/jO!#5|&j!|`&iO2S6^O2S6_!#6&Qo!#5M+6EO!#5x2o!#5x-`!#5x0`!#5x<vO2S6a!y;+!s5$b!#?n%!#5xI!uZ$iQ1>fm!#5x:!wt$c!$1_$!#5x0t!#5x1m!#5x'rQ6c!#5x8i!#5xd!t2$!#Lv\a!#5W,x!#5W+o!#Lv/mfc!#LvJj!#Lv1p!#JJ'f!#JJ$dO2frft!#Lv0xfmfmfl!$:K&!{Z%!#Lv~!#Lv1mfcfifj!#Lv'cfsfpfofq!#Lv7d!uR&q!uR+g!uR%e!#Lv5g!#LvOa!$&?&!$&2&tQ6d!#Lv6aO2Q6!&6F%!#Lv%gQ5eQ6e!#Lv4r!#Lv6r!#:e%f!y]$!#Lv0s!#@L%g!#Lv1s!#Lv4gf3O1fp!#LvGlfc!#Lv:7Q1XfmfiQ28fh!#=w3i!#=w/^O2S6h!#=w%ofk!#4=%!u$$i!#=zAz!{I,q!#=z-jO2fo!#Ld&fO2fjQ6^!xk%!#aX%EQ6_fv!#72%;Q6^!#=b4rQ1Pfu!#=b0!s:&!#=b7r!#=b9u!#=b6v!#=b$u!#6',!sO'!#=b0q!t42q!#Ld6q!xP&k!#=i-wO2S6l!#=i%m!uS,EQ6k!#=i-!$0R+!zt&mfn!#=i-!#o\&!xc$nfvQ6f!#=i/]!#=i&j!#7T'!tI$n!#=i8mO2Q6l!#=i1{!#=i0!#nD1!#=i,!t$$o!s5+mO!#=i,l!#=iM{!#=i8\!#=i6wO2O2S6pQ2cf|!#=f0m!yZ+!#=f-n!#=f9o!uK/2gQ6p!#=f3h!#=fK}!#=f/!xN$!xz$m!|O&!$lj$!#=`Pr!#Ld/r!yl&!$6c12pfr!#=j-!s[0Q6r!#=j<yO2S6s!y<+!s5$tQ1Pft!#=jK!u^$iQ1>fp!#=j:!y9$ufr!#=j4w!#=j1p!#=j'uQ6u!#=j8l!#=jh!#5S'j!#5S/iO2S6v!#5S%pfl!x&&k!#LLC{!#5P+r!#5P-wO2fp!#LL+s!#8e%xO2fkQ6i!#LL-k!xC-!sC%!#V|$!#5h%!$%\5sQ1Pfv!#5h0!s:&!#5h7s!#5h9v!#5h6w!#5h$v!td/v!#5h6!z3$y!sw0r!#LL4q!#5a-xO2S6z!#5a%{!uL,!sN$!#5a,!#l6+!#5a%nfo!#5a-!#o,&W!#:J$wQ6x!#5a/m!#5a&!%2N+!tI$|!#5a8nO2Q6z!#5a1|!#5a0!$cM1!#5a,!t$$}!s5+nO!#5a,m!#5aM|!#5a8l!#5a6!tB$~O2S70Q2cf}!#5d0{!yV+!#5d-|!#5d9}!uN/2gQ70!#5d3v!#5dK~!#5d/nO!#5d&n!|`&mO2S71O2S7!#5jR!'AH,6gO!#5`2s!#5`,73!#5`/73!#5`<zO2S74!y;+!s5$5!#?V%!#5`I!uZ$iQ1>fq!#5`:xO2S76!$0?$!#5`0x!#5`1q!#5`'vQ76!#5`8m!#5`b!t0$!#LJ\e!#5U,|!#5U+s!#LJ/qfg!#LJJn!#LJ1t!#Iv'jO!y@$7O2fvfx!#LJ0|fqfqfp!$9%&!{X%!#LJ~!#LJ1qfgfmfn!#LJ'gfwftfsfu!#LJ7h!uR&u!uR+k!uR%8!#LJ5k!#LJOe!$%9&!$%+&xQ77!#LJ6eO2Q77!}T&<Q2uQ6:Q68Q78!#LJ4v!#LJ6v!#:c$79!y]$!#LJ0w!#@2$7:!#LJ1w!#LJ4kf3O1ft!#LJGpfg!#LJ:!#=_&l!#=_-!#3a$;!#=_%sfo!#3}%nO2S7<!#=bA~!{3,u!#=b,7=O2fs!za&79O2fnQ71!#L4%!#`l$EQ72f!$8x%2;Q71!#=J4vQ1Pfy!#=J0!s:&!#=J7v!#=J9y!#=J6z!#=J$y!#5k,!sO'!#=J0u!t42u!#L46u!x:&>!#=Q-{O2S7?!#=Q$7@!uS,EQ7>!#=Q-!$/6+!z^&qfr!#=Q-!#n\&!xM$rfzQ79!#=Q-6!'J4$nQ7=!#7<'!tI$A!#=Q8qO2Q7?!#=Q0p+01@!#=T/p+01AO!#=W:!t-$B!s5+qO!#=W,p!#=WL!tE%!#=Z7~!#=Z6{O2O2S7CQ2c!tn%!#=Z-7@!yf+!#=Z,7A!#=Z87B!uQ/2gQ7C!#=Z27;!#=ZJp+01B!#=]/qO!#=]&q!|^&pO2S7DO!#=ZR!%Nl/fv!y~&!#c24v!#=d-F!#=d0F!#=d<}O2S7!',|+!s5$HQ1Pfx!#=dK!ua$iQ1>ft!#=d:!yE$Ifv!#=d4{!#=d1t!#=d'yQ7I!#=d8p!#=df!#5S%<O2S7J!#5S%tfp!ws&o!#L4B!zx$!#5S+v!#5S-KO2ft!#L7+w!#8R%LO2foQ7<!#L7-!#S]-!sC%!#VO$!#5k%!$$_5wQ1Pfz!#5k0!s:&!#5k7w!#5k9z!#5k6{!#5k$!$I7-!sO'!#5k0vO2S7M!sw0v!#5n37E!#5d-|O2S7N!#5d%O!uL,!sN$!#5d,vO!#5d1rfs!#5d-!#nD&W!#:M${Q7L!#5d/@!#5d&K!{<+!tI$P!#5d8rO2Q7N!#5d4A!#5d3!'E11!#5d,!t-$Q!s5+rO!#5d,q!#5dPA!#5d76?!#5d6!tE$RO2S7S!#5g%B!#5g0O!yb+!#5g-P!#5g9Q!uT/2gQ7S!#5g3J!#5gNC!#5g/rO!#5g&r!|r&qO2S7!|$$U!#5jQw!#55+7:O!#5`2w!#5`-!&sG/Q7V!#5`<~O2S7W!yJ+!s5$X!#?h%!#5`I!uZ$iQ1>fu!#5`:!wz$Y!$/Q$!#5`0|!#5`1u!#5`'zQ7Y!#5`8q!#5``!t-$!#LD\i!#5e0A!#5e+w!#LG/ufk!#LGJr!#LG1x!#Is'n!#Is$ZO2fzf|!#LG/!tK$fufuft!$8?&!{_%!#LJ~!#LJ1ufkfqfr!#LJ'kf{fxfwfy!#LJ7l!uU&y!uU+o!uU%[!#LJ5o!#LJOi!$$c&!$$V&|Q7Z!#LJ6iO2Q7!%~M&!#LJ$\Q6ZQ7[!#LJ4z!#LJ6z!#:v%\!yc$!#LJ0{!#@6%]!#LJ1{!#LJ4of3O1fx!#LJGtfk!#LJ:!#=e$DO!$V8&vfrQ7T!#=[DC!zt,y!#=[-^O2fw!#L0&\O2!su%!#L0$!#`P$EQ7Uf~!#6_%;Q7T!#=C4zQ1Pf}!#=C0!s:&!#=C7z!#=C9}!#=C6~!#=C$!#\z-!sO'!#=C0yO2S7_!sw0y!#L36y!w{&`!#=M,!#J7%S7a!#=P%b!uY,EQ7`!#=P-!$-L+!zJ&ufv!#=P-!#n-&!x9$vf~Q7\!#=P/R!#=P&!&,E'!tL+c!#=S8uO2Q7a!#=S4D!#=S3!#GW1!#=S+!t1+d!#=V'uO!#=V,t!#=VPD!#=V8Q!#=V5!tH&O2S7e!#=V%E!#=V0b!yu+!#=V-c!#=V9d!uW/2gQ7e!#=V2!|3&TO2!#=^NF!#=^/uO!#=^&u!#=^%tO2S7fO!#LGRz!#LG/z!z:&!#c,4z!#=e-h!#=e0h!#=e;!#C7%S7i!yb/!s8$jQ1Pf|!#=kK!ug$iQ1>fx!#=k9!yY+kfzO!#=n2!xT'!#=q-x!#=q'}Q7kO!#=q7t!#=qc!#5G9D!#5G+z!#5G-lO2fx!#K|+{!#8+%mO2fs!xX&!wI$n!#L--s!ws-fsQ7nO!#VI'!#5l%n!#5l4{Q1Pf~!#5l0!s:&!#5l7{!#5l9~!#5l5!tL$!#5o$~!tj/~!#5o6z!t72z!#L14g!#5b1AO2S7o!#5b%p!uO,!sQ$!#5b,zO!#5b1vfw!#5b-!#n+&W!s3$!u+%7m!#5e/b!#5e&l!{%/!tO$q!#5e8vO2Q7o!#5e4E!#5e3FO!#5e=!t1$r!#5e'vO!#5e,u!#5ePE!#5e8a!#5e9!tH$sO2S7t!#5h%F!#5h0p!yt/!#5k-q!#5k9!$D`-Q2gQ7t!#5k9n!#5kPG!#5k/vO!#5k&v!|9&uO2S7!s'$v!#5nQ{!#LK,!'`C12pf{!#5d-w!#5d0w!#5d?CO2S7x!ya/!s8$y!#@1%!~K$z!#5gF!uc$iQ1>fy!#5g=!x9${!$/D$!#5g3A!#5g1y!#5g'~Q7{!#5g8u!#5g^!t+$!#LX\m!#6A0E!#6A+{!#LX/yfo!#LXJv!#LX1|!#J%'r!#J%$|O2f~!vK%!#L[2Efyfyfx!$86&!{z+!#L^~!#L^1yfofufv!#L^'o!tS$f|f{f}!#La7p!u^&}!u^+s!u^%}!#La5s!#LaOm!$$x&!$$k%!vS$Q7|!#Ld6mO2Q7|!}q&!#Ld$~Q6|Q7}!#Ld4~!#Ld6~!|9&~!yo$!#Ld/!uy$!#@V$80!#Lg0!sA&!#Lj2sf3O1f|!#LjGxfo!#Lj8!#=~9F!zc,|!zc0z!#LD&zO2fuQ7f!wv%!#`]%EQ7v!~{&Q!#=Y%u!#=Y4~Q1Pp+01B!#=\0!s=,!#=_7~!#=_8!sX&!#=b7CQ2I!#?:$!#kv-!sX-!#=h0}!t@2}!#LV6}!wj&1!#=r1DO2S82!#=r$83!uh,EQ81!#=r-!$-V+!z?&yfz!#=r-!#nD&!w}$z!u<%7~!#=r/t!#=r%!wi+}!wi,!#7I-!ta$4!#>+8yO2Q82!#>+4H!#>+3IO!#>+=!t1$5!#>+'yO!#>+,x!#>+PH!#>+8s!#>+9DO2O2S86!#>%%I!#>%/83!zD/!#>%,84!#>%885!uZ/2gQ86!#>%9u!#>%PJ!#>%/yO!#>%&y!#>%%!$hv$!#={P~!#Lk/~!zO&7O!#>,2~!#>,,88!#>,/88!#>,?FO2S89!yb/!s8$:!}X&A!#LnK!ug$iQ1>f|!#>,=!y\$;f~!#>,7D!#>,1|!#>,&p!}~$8;!#>08x!#>0b!~r%!'I{-fw!w{&vO2S8<O!#V+'!sT%8!#q#4p!#7`$!vS$C!#5D/!s@1!#5G6!sH%!#5J;C!#5J9D!#5J'C!u1-!sX-!#5J0~!tC1f~!#5J387!#5@1EO2S8!+</%8!+<//87!#5@-~O!#5@1zf{!#5@-!#mu&W!s3$!u2%!v/%@!yv$!#5J-75!#5J2~!#5J8!tk$!+<H9zO2Q8=!#5J4I!#5J3JO!#5J=!t1$!+<Q+zO!#5J,y!#5JPI!#5J774!#5J9!tH$AO2S8B!#5M%J!#5M0>p!zP-!#5M-!+<W98!+<W28B!#5M88<!#5MPK!#5M/zO!#5M&z!|P&yO2S8CO2S8D!#5SP!y5$!#4y+80!wp12!#OJ$!#5O-E!#5O0E!#5O?GO2S8F!yg/!s8$G!#@@+!#5OI!ui$iQ1>f}!#5O=!x?$Hp!#HQ%!#5R4E!#5R1}!#5R-CQ8H!#5R8y!#5R\!t,$!#LZ\q!#Du0I!}f+!w]%!#Dx-}fs!#L]Jz!#L]0p!#9y$!#J$%vO1O2S8!#5K&!vU%!#Lc2If}f}f|!$8e&p!|5'!#Lc~!#Lc1}fsfyfz!#Lc's!tS$!uB$!v;$!yv$!#Ll7t!um,B!um+w!um%J!#Lo5w!#LoOq!$%X&!$%K%!v_$Q8I!#Lo6qO2Q8!+Q:%!#Lo$7RQ7PQ8J!#Lo3!z`%!#Lr4!s>&TO2S8K!z2$!#Lu3D!#@`%L!#Lu4D!#Lu4wf3!$9#%!#LxG|fs!#rd9!#oL%EQ8!w\$G!#5V'8C!#=o7C!uD&F!#=o3!s@,!#=o:C!#=o<F!#=o9G!#=o'F!#5H,!sX-!#=o/p!#Lc,!#M@0L!t'7B!w9&M!#>&1HO2S8!$0F%8!$0F/8M!#>&,p!$-`/!yo&}f~!#>,-!#nL&!wL$~!uH%8K!#={/H!#={1!th&!#=~6!tg$!$0d9}O2Q8!$0d5L!#=~3MO!#=~=!t1$!$0g+}O!#=~,|!#=~PL!#=~8G!#=~9HO2O2S8R!#={%M!#={0Op!z\-!#={-!$0j98!$0j28R!#={9C!#={PN!#={/}O!#={&}!#={%|!u=%S!#=xT!+S0/!s7$!z^&TO!#>,5C!#>,-!+@D08U!#>,?JO2S8V!yn/!s8$W!}v&E!#>,K!us$iQ1>p!#::$!#>0;!yk$Xp!#Hm%!#>04H!#>00!su$!#>3-FQ8!+@_9|!#>3a!x%${!x%&zO2S8YO!#Ui'!#5_%Y!#5_7!#I,&G!#5_3!s@,!#5_:D!#5_<G!#5_9H!#5_'G!u1-!sX-!#5_3C!tF5C!#LV4T!#5R1IO2S8Z!#5R%[!um,!sQ$!#5R0CO!#5R1~p+01@!#5U,p!#n9,W!s6'!uD%!vA%D!#Lb4X!#5e5C!#5e8!tz$\!#5e8~O2Q8Z!#5e4M!#5e3NO!#5e=!t1$!,&&+~O!#5e,}!#5ePM!#5e8W!#5e9!tH$^O2S8_!#5h%N!#5h0[p!ze-!#5h-\!#5h9!'bo-Q2gQ8_!#5h9Y!#5hPO!#5h/~O!#5h&~!|e&}O2S8`O2!#5hTD!#Lb,LO!#5[5D!#5[-a!#5[0a!#5[?KO2S8b!yd/!s8$c!#@m+!#5[I!uf$!#5[&B!#5[=!x?$dp!#HS%!#5[4I!#5[4B!#5[-GQ8d!#5[8}!#5[Z!t'$!#Lf\u!#Lf0M!}j0D!#Lf-!uC$fw!#LiJ~!#Li4E!#Iz'z!#Iz$e!#5d%!vY%!#Li2M!t@$!s'+A!$9O&p!|B'!#Lr~!#Lr0!ur&f}f~!#Lu'w!tV$!uN$p!#M#&F!#Lu7x!uy,F!uy+{!uy%f!#Lu5{!#LuOu!$&A&!$&4,IQ8e!#Lu6uO2Q8!%VB%!#Lu%sQ7qQ8f!#Lu7G!#Lu9G!#Lu%g!zA$!#Lu3H!#A&%h!#Lu4H!#Lu4{!#Lu&E!#LuF!xx&!#Lx91EQ8Sp!#AD$!v1$;Q8`!#>97!#Xg&J!#>93!s@,!#>9:G!#>9<J!#>99K!#>9'J!#5X,!sX-!#>93F!tF5F!#Lr9F!w6&i!#>F1LO2S8j!#>F%k!uz,EQ8i!#>F1!$/@+{!se+!#Ox$!#>I1!vi'!wR'C!uT%8g!#>?/j!#>?5F!#>?8!ts$l!#>?7p!#Oq%8j!#>B4P!#>B3!+{=+!#>B5!t4$m!s8/BO!#>E+p!#F'$O!#>HMP!#>H8i!#>H9LO2O2S8n!#>E%Q!#>E0k!vc$!sr,!#>E'l!#>E9!&+H-Q2gQ8n!#>E9`!#>EPR!#>E-!wE'!y~+B!#>K$!vL%2S8o!#>NVG!#M82G!z|&!&RK1!#>[$G!#>[-q!#>[0q!#>[?NO2S8r!z$/!s8$s!~<&I!#>[J!u|+!#>^&E!#>^=!y}$!uL%!#>^7L!#>^4E!#>^-JQ8t!#>^7!w:%!#>a]2;!#CP%~O2S8u!#5j7!#IH&K!#5j3!s@,!#5j:H!#5j<K!#5j9L!#5j'!+uk-!sX-!#5j3G!tF5G!#L}4p!#5]1MO2S8v!#5]%w!um,!sQ$!#5]0GO!#5]4Cp+01D!#5]1!#ni&!#5]&D!uG%!vD%H!#M$4y!#5g5G!#5g8!t}$x!#5g;CO2Q8v!#5g4Q!#5g3!+vV+!#5g5!t4$y!s8/CO!#5g0B!#5gPQ!#5g8x!#5g9!tN$zO2S8{!#5j%R!#5j0wp!#^7%!#5j2x!#5j9!$z2-Q2gQ8{!#5j9!$%?QS!#5j2!|H$!zi'C!#5j+BO2S8|!#5jVH!#M:,!'ZI1!#5]$H!#5]-!&5i08}!#5]?!{[$~!yv/OO2S90!#A5+!#5]L!uo$!#5]&F!#5]=MO2S9!vJ$H!#5]7M!#5]4F!#5]-KQ91!#5];B!#5]X!t+$!#M>\y!#M>0Q!~$0H!#M>2Ff{!#M>I!vv%!#MA3!,r{+~O1O2S92!#6$%!v]%!#MA2Q!tC$!s'+Ef{!#MA+!|R$!#MA~!#MA4F!$%L$!#Do%!#MG&!s:$L!uT$p!#MQ&J!#MG7|!v#,J!v#'p+01@!v&%3!#MJ4!sD&!#MMMy!$'Z&!$'M,MQ92!#MM6yO2Q9!$9&%!#MM$8AQ8?Q93!#MM7K!#MM9K!#MM$9!z~%!#MM3L!#A?$95!#MM4L!#MM3!ug$!#MP&I!#MPJEf{!$g0<8o!#>T7K!u4&N!#>T3!s@,!#>T:K!#>T<N!#>T9O!#>T'!+%K-!sX-!#>T3J!tF5J!#M@9!,|-$S96!#>a1PO2S97!#>a$98!uz,EQ96!#>a1!$00+!#>a+!#?p$!#>a1!#oO&!wB'G!uT%9!&=?/8:!#>W5J!#>W8!ts$9!#>W;FO2Q97!#>W4T!#>W3!+rZ+!#>W5!t4$:!s8/FO!#>W0E!#>WPT!#>W789!#>W9PO2O2S9;!#>T%U!#>T/98!vc$!sr,!#>T&99!#>T89:!u`/2gQ9;!#>T9|!#>TPV!#>T2FO!#>T,F!#>T+!$ja$!#>QSK!#M=2K!zy&<O!#>^5K!#>^,9=!#>^/9=!#>^?RO2S9>!y}/!s8$?!~9&M!#>^N!uy$!#>^&I!#>^=!yz$@p!#Ip%!#>^4P!#>^4I!#>^-NQ9@!#>^;E!#>^\!#5M-!#IC&O!#5M3!s@,!#5M:L!#5M<O!#5M9P!#5M'!+l~-!sX-!#5M3K!tF5K!#5M39<!#5@1QO2S9!'@{%9!'@{/9<!#5@1KO!#5@4Gp+01H!#5@1!#o#&!#5@&H!uG%!vD%L!#L{38G!#5J5K!#5J8!t}$C!#5J;GO2Q9A!#5J4U!#5J3!+mi+!#5J5!t4$D!s8/GO!#5J0F!#5JPU!#5J8F!#5J9!tN$EO2S9F!#5M%V!#5M0!z6$PO!#5M4C!#5M9!'Au29F!#5M8!#4U'!#xW$!#5WMW!#5W2!{X$!zs'G!t$,FO2S9G!#5ZVL!#4w+95O!#5M5L!#5M-H!#5M0H!#5M?SO2S9I!z$/!s8$J!#@z+!#5ML!uo$!#5M&J!#5M=!xU$Kp!#Hb%!#5M4Q!#5M4J!#5M-OQ9K!#5M;F!#5MV!t&$!#M'\}!#M'0U!~00L!#M'2Jp!$Ex$!#M-KG!#M-4M!#J,-C!#J,$L!#66%!va%!#M12U!tI+!s'$I!tS%!#M4'!|c$!#M4~!#M44!u~%p!#Df+!#M7%!s=+!u`%p!#MD&N!#M:6p!$0}$P!zo,!v6,D!v6%M!#M=8D!#M=O}p!$+>+!$+-0QQ9L!#MC6}O2Q9L!~z&!#MC$^Q8\Q9M!#MC7O!#MC9!-=s%9N!zh$!#MC3P!#AE%O!#MC4P!#MC7D!#MC&M!#MCJ!yA%!#MF:!#>i,N!u%&Q!#>i3!s@,!#>i:O!#>i<R!#>i9S!#>i'R!#5i,!sX-!#>i3N!tF5N!#M89!-9R%9P!#>v1!wR$Q!#>v%!tF&!#>v%P!#>v1!-5a2p!{Z'K!#>v1!#oX&!w7'K!uT%9N!#>l/W!#>l5N!#>l8!ts$S!#>l;JO2Q9Q!#>l4X!#>l3!-5t3!#>Z-!t4$T!s8/!-5u-p!#F'$O!#>lM!-5l88V!#>l9TO2O2S9U!#>i%!-5a09R!vc$!sr,!#>i'S!#>i9T!u`/2gQ9U!#>i8!#=Z$!#>_LZ!#>_2!zT$!y~'J!#>_+!$k-$!#>\SO!#M82!-5-$S9!#Cq1!#>i$O!#>i-W!#>i0W!#>i?VO2S9X!y}/!s8$Y!~S,!#>iL!uy$!#>i&M!#>i=!yz$Zp!#J,%!#>i4T!#>i4M!#>i-RQ9Z!#>i;I!#>i[!#3G,P!#4g<S!#4g9T!#4g'SO!#4g0S!#4g9O!tF5O!#LR4V!#4Z1UO2S9[!#4Z%\O!#4Z-V!#4Z1!&Sf+!#4Z+!#C$%!#4Z0!#nH&!#4Z&L!uG%!xr%P!#LR4c!#4d5O!#4d8!t}$]!#4d;KO2Q9[!#4d4Y!#4d3!'K#1!#4d0!t4$^!s8/KO!#4d0J!#4dPY!#4d8b!#4d9!tN$_O2S9`!#4g%Z!#4g0\p!#]C%!#4g2]!#4g9!+iU-Q2gQ9`!#LRA!#x+$!#4qM[!#4q2KO!#4q,K!t$,JO2S9a!#4tV!&Z`,9!&[33!sG$!#4g-!'x5/Q9b!#4g?WO2!y}/!s5$!zm$R!#4aN!ui$!#4a&N!#4a=!xO$!xG$P!#4a7U!#4a4N!#4a-SQ9c!#4a;J!#4aT!t$$!#LJ[p+01B!#LM0Y!~'0P!#LM2Np!$Ec$!#LMKK!#LM4Q!#I=-!->|$9d!#61%!vb%!#LM2Y!tI+!s'$M!tS%!#LM'!|^$!#LM~!#LM4!u~%p!#C{+!#LM,!s=$!vz$Qp!#LW&R!#LM:E!v6,R!v6/H!v6%e!#LM8H!#LMNp!#tT&!$'f%!$'V0UQ9!&MR6p!$20%9!&MU/8zQ8xQ9e!#LS7S!#LS9!-%G%9!&M[5!vH$!#@`%g!#LS4T!#LS7H!#LS&Q!#LSJ!yG%!$AE:!#KT0!#>-:V!#>-9W!#>-'!,~^-!sX-!#>-3!#L?&!tF1!#Ko7!-3A%9h!#>;1XO2S9i!#>;%!&pN&!#9X$h!#>;1!,~w2p!z|'O!#>;1!-#$-p!#Vi&WQ9!&K]/8s!#>15R!#>18!ts$k!#>1;NO2Q9i!#>14\!#>13!-#F;!t4+l!s8/!-#L-p!#Db$O!#>1M!-#R88r!#>19XO2O2S9m!#>-%!-#L09jp!#:3&!#>-1k!#>-9lO!#>-1m!#Ko9a!#=|P^!#=|2!-#]'!s3$!#=|+!-=S%!#=yRS!#Ko2!-M,%9nO!#>-5!-#p-9o!#>-0o!#>-?ZO!#>-/!s5$Pp!#_~$!#>-L!-#v'p!#:-$!#>-;!yt$!u%%!#>-7X!#>-4Q!#>--VQ9p!#>-;M!#>-Y!#3?,W!#4D9X!#4D'!+]0-!sX-!#4D3S!t'5S!#KL4n!#471YO2S9q!#47%!&2k&!sQ'!#470SO!#474Op+01P!#471!#lq&!#47&!xM$X!xU&T!#KL390!#4A5S!#4A8!t}$s!#4A;OO2Q9q!#4A4]!#4A3!+]s'!#4A6!t4$t!s8/OO!#4A0N!#4AP]!#4A8~!#4A9YO2O2S9u!#4A%^!#4A0rp!#[T%!#4A2s!#4A9tO!#4A1u!#KIA!#vR$!#4KM_!#4K2OO!#4K,O!t$,NO2S9v!#4NVT!#KI,!%g/3!sG$!#4A-!%XL09!%XL@[O!#4A/!s5$!zj$V!#4AN!ui$!#4A&R!#4A=!yt$xp!#Fv%!#4A4Y!#4A4R!#4A-WQ9x!#4A;N!#4AR!s~$!#KG_F!#KG0]!}~0T!#KG2Rp!$Cp$!#KGKO!#KG4U!#H7-!-2r$9y!#6+%!v`%!#KG2]!tI+!s'$Q!tS%!#KG'!|\$!#KG~!#KG4!u~%p!#CS+!#KG,!s=$Xp!#rv&!w+$V!#KG:I!v6,V!v6/L!v6%z!#KG8L!#KGRFp!$&2+!$%z0YQ9y!#KG9FO2Q9y!~y&<Q2uQ9EQ9CQ9z!#KG7W!#KG9!,v~%9{!zq$!#KG3X!#@8%|!#KG4X!#KG7L!#KG&U!#KGJ!yG%!#KGEY!#=f9[!#=f'!,sz-!s6$!#=f9!#KT&!#L10!#K+7!-$J%9}!#=s1\O2S9~!#=s$:0O!#=s-}!#=s1!,t;2p!za'S!#=s1!#k{&!v8'S!uT%9{!#=i/?!#=i5V!#=i8\O2S:1!#=i;RO2Q9~!#=i4`!#=i3!,tb;!t4+2!s8/!,th-p!#C}$O!#=iM!,tn89>!#=i9\O2O2S:3!#=i%a!#=i/:!v>$!,tk5:1!#=i8:!#;F0gQ:3!#K+9v!#=_Pb!#=_2RO!#=_,R!#=_+!-2\%!#=\RW!#K+2!-A#%:4O!#=i5!,u4-:5!#=i/:5!#=i?^O!#=i/!s5$Pp!#^]$!#=iL!us$!#=i&U!#=i=!yt$6p!#H|%!#=i4\!#=i4U!#=i-ZQ:6!#=i;Q!#=iW!wz'\!#4#'[!s@2[!#4#9!#K7&!#Kl0!#4#1:4!#3r1]O2S:!$J{%:!$J{/:4!#3r1WO!#3r4!u`$T!#3r1!#k-&!#3r&!vj%Q!#Jo'!#Jg2J!#3|5W!#3|8!t}$!$K,<SO2Q:!$K,5a!#3|3bO!#3|=!t4$!$K,/SO!#3|0R!#3|Pa!#3|8I!#3|9]O2O2S:!$K,&b!#3|08p!#ZL%!#3|2!$K,9:!$K,2:;!#JgA!#mB$!#4-Mc!#4-2!yO&!#W9&!t$+RO2S:<!#41VX!#Jg,!'qM3!sG$!#3|-!$K,0:!$K,@_O!#3|/!s5$!zj$Z!#3|N!ui$!#3|&V!#3|=!yt$!sL$X!#3|7]!#3|4V!#3|-[Q:>!#3|;R!#3|P!s|$!#Je_J!#Je0a!}|0X!#Je2Vp!$AP$!#JeKS!#Je4Y!#GU-!-#q$:?!#6&%!v^%!#Je2a!tI+!s'$U!tS%!#Je'!|Z$!#Je~!#Je4!u~%p!#C4+!#Je,!s=$\p!#q6&Xp+01Z!#Je:M!v6,Z!v6/P!v6%@!#Je8P!#JeRJp!$$E+!$$50]Q:?!#Je9JO2Q:?!#Je/_Q9]Q:@!#Je7[!#Je9!,lq%:A!zq$!#Je3\Q1jO2!#Jb4\!#Jb7P!#Jb&Y!#JbJ!yD%!%1J<!t<%^!#=F'!%@T-!s@&!#=F7!#Jo&!#=F,Z!#JG9!,uQ%:B!#=S1`O2S:C!#=S%!$xD&!#8s$B!#=S1!,ih2p!zC'W!#=S1!,iq-p!#TH&_Q:A!#=I/Y!#=I5Z!#=I8!ts$E!#=I;VO2Q:C!#=I4d!#=I3!,j@;!t4+F!s8/!,jF-p!#C@$O!#=IM!,jL89X!#=I9`O2O2S:G!#=I%!,jO0:Dp!#9N&!#=I1E!#=I9!%\;-Q2gQ:G!#=I8:!%lpQf!#=?2!,j`'!s3$!#=?+!-#c%!#=<R[!#JG2!-5r$O!#=F5!,jp-:!$R~0:!$R~@bO!#=F/!s5$Pp!#]Z$!#=FL!,js'p!#9J$!#=F;!yq$Ip!#HY%!#=F4`!#=F4Y!#=F-^Q:I!#=F;!,k0Qg01Gk!#O=+BO2!#|$$2t!#3O&GQ1]O3S:J!#5L%B!#Bc+BO2S:K!/Mh$HLS:LQ2GQ2yQ:!$op$O2Q2F!s3,!#5r&g01Hi!s='!#DX&GO2S:!&2|&1]Q2F!t5&T!t5&N!sJ&O!sZ%:!$Ji$!yP'g01IPQ!sK&Q2;!u,&!{?'2G!sw,U!sw&!$=i$S:!-[K%:Q!sW$!sw-J7Q!sK&Q:J!v+'y!{@,!sl$!$#O,!s_,]Q!s>'!s_,!tM'W!s_&!/#_%:S!s_'!vW$!/#u&!sW-X!w\-1Bf5g01KCS:Tg01K]g01LC!v_'O2Q:M!+Mc%2:!{c%!s>&!}|&BQ1Lg01RHS:Ug01S4S:Vg01S`S:WQ1Bg01V1S:X!sO$eO2S:YQ!s?'TIS:Z!s1%U2!s-&S!/S@$2S:[Q!s\&cO2S:\O3!s6'!#7g%2S:!$>2$:VQ:]g01VZS:^!t'%Q:]!sT'aO2S:_O3g01WFS:`!zb%Q1LQ:U!sa$_Q!s\'g01X!tV&X[!zg%O2Q:_O3!s|'!u2&!t&'dO2Q:\!|g&!t%%Q1UQ:UO!#\c%1!s2$g01YDS:a!s`$!s+,g01Z@S:bQ1Bf3O2S:cf3g01YbS:dQ1BO1O4f2Q!s2,1!s2,g01Z^S:e!s5$g01[<S:fg01[`S:g!s;'\KS:hg01\jS:iQ:ig01]JS:jg01]jS:kQ!sQ&Q:hQ!sG$Q!sB$^NS:l!sB:_2S:m!u1%_]S:n!u|$]O2S:og01`@S:pg01`gS:q!sA$7O2S:r!t~$aJS:sO7Q!t&9Q!s}$Q:rg01ajQ!t$%!|[%tO4Q:sO7O7g01D9S:uQ:iO1Q:f!so9f!u2:bQ!sV9!t^@tg01c5S:vQ:o!tV'6Q!tQ+!sb>g01d?S:w!sm$!v+%5!{B+x!uX'BO2O3Q:vQ!sO$g01c\!tF%!sZ'6O2S:yO3S:zQ:rO3!tS'8Q!u~Ck!ueV!x?%F!tv+{Q:pQ:x!tC&!scBx!sS$!si%IO2S:|!s^&S:}O7!t~,!tgWt!t&$z!tWIz!sS$!tL'O7O8O8O8g01db!s],jO2S:~g01eDf0f2Q:Tg01f6S;0g01fVS;1O2Q1gQ!s6$g6f0f2O2Q;1O3dg01gb!{a%f1O3O4S;2i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#@I$8i294__x3!s4$9Q!#6f+!#:g%!tW$2;f2!#7H'Jg01hA!#A#&g!sS$tf3!#84$1tQ:LQ2Gf2O2f4!#;z+!sv'!2m'%3O2Q1Ef3!$_i$!#Cn'G!sc&3O2S;!sJ%Q;!sK'!#K_97!s+$8!s+$9f0f!#RU$f3f1f8!#?6$6i2:7__arith!v/$:i2;2H0!s2$;i2<2r!s2%<i2=1q!s1$=i2>2H3!s2$>i2?2H2!s2$?i2@2H1!s2$@!sg'A1H!s1$A!u>,!#Pd$!#^S%E!s5,!uB&S;4eQ;4g02EX!#Ju%R!#C9+RO2S;5!#Q_&^!#Qh+1fp!#}7&!#QW'3S;6p+01IO5!#Kj+RQ;5Q1tQ;5Q2gg02G8Q;!/w:$2O4g02HS!x$'!tB$!-#?%;7!#Je$!s9&!tU$8Q2!+aT$!s%8f!/gM3;9O1S;:O2S;;O3S;<!t7&!t&%;8Q1FQ2TO1S;=O2S;>O3g01MK!z4'!|?&1Bf0!zP$0!s9-Q1Bg02I>!s9%f1f0O3O1i2B1y!sR$B!sX&;7Q;7Q:T!tE%O2Q;;Q;>g01NR!{F-!s%+t!t<0!s19t!sS&!s{$g02I\!t^+J?Q2oO4O2i2C1m!sW$C!#J<$Q;8Q;8!tW'8O2Q;:Q;=g02JcQ10!tQ,2g!w'$!tI90!sg&2gf0O!#K8&0Q;9Q;=!t&'=O2O<OBO<!sw$!#>R$!#>N&Q!#>2$1O2S;?Q!#=\%!#9CBndS;@!ug$y!#6c&T!#93/Q!sE3!yC$AO3S;!#8$&!td$!#99&Q:~Q;!|Q%4!#4R$!#4I$!#4A$Q!xi'Q1Pf0!t:$!zH%f0!#XQ$!sr%!~N%f0p!$0x$!~&%O4Q;<g023aQ!x<&!z~$_!ta&CQ;:!#Eg%!#Wf'!sI&`!sI&Df0O4i2D1z!t\$Df1!sj,!{}$Ef0O6!#l+,Q;CQ;E!|W$QRp+01jp+01ip+01hp+01gp+0!}a%ep+01dp+01!#i-$p!#_b&`!t-$p+01^p!$']&\p!#`?&Zp!#^&/Wp+01VQ;!$LU$p!#mW&!#pc$!xa7!xW/!#=Gm!#=7$y!#<W&;F!sVBy!#;a1!#=+B!swJ!#>v'5!/~n6!s%$!0$s4!#4K$GO2!#=?,!zSF!#:T/0!#:T$0!#:T0!sD'!#89$f1Q;G!#:M/!zq+!x5$QO!t?%:p!$>t&!$U`$f!~n-!#JM%^!#Iv0bO2!s7'Z!s+$[Q:]O3Q:_!#J0'S;H!sc&;H!#J:6!#J/-!#IV&f2Q:c!#Ig0!ySD!wk@wQ!~w0!/z,3!0'H0S;!$w'$:p!#E[&SO2S;J!#3>'!#EO?g01oG!trVxQ:v!#4q%;JQ:|!#4V,!s^O!#G}$E!#5>,!u$/!{1E!#6C%xQ;A!#H;,!zWC!s+$8!s+$!#C7-EQ1tf0Q;IO2!#C;$!#b:%f2Q1P!#BI&3!s:1!${-+E!sM+R!#BK5!#BE3p!#5-&ap+01ef6fBO!ts%:p-!{1+!#:$2!z6%b!tO$O2!z1P!#PO:n@!s?7f4O6Q!#J#0!wT?;B!wT,!#:w2s!z]%x!#L|/!weEi2E4__p!#HB$E!v2-Df!#3,%!#3K&EQ1Pf1!#;-$1P!s3&s!x3%!#3M0!wI-E!#k1$!#E@'W!#E@$!s2'!w`$f4O4!#3r+Kp!%/{/Hp!%=v&Fp!%zs/Cp+01BO[i2F2SF!sf$!s+%A!s2%i2G2RB!s2$Gi2H4_H1!uo%Hi2I2S!#p>$I!0/%$n201100001012!s/$0!#@f$Ai2J4_H15!s4$J!sTEK4_H1!t&%K!sTEL2S!w?%L!sREM4_H1!#Lm$M!sTEN4_H1!#Bb$N!sTEO4_H1!tX%O!sTEP4_H1!s4%P!sTEQ3_H9!s3$Q!sSER3_H!#38$R!sSES3_H!{+%S!sSET3_H!xn%T!sSEU3_H!xa%U!sSEV3_H!x`%V!sSEW3_H!x3%W!sSEX3_H!x2%X!sS'1!sS<Y3_H!x1%Y!t$EZ3_H!s3%Z!sSE[2_H!s2$[!sR?2!sR$\5CELL!uX%\i2]3MI!s3%]i2^3WM!s3%^i2_3MU!s3%_i2`3RP!u_%`i2a4RAF!s4%ai2b3SP!uM%bi2c4FR!|@&ci2d3LV!s3%di2e3V!s@&ei2f3FR!s3%fi2g3WM!s3%gi2h3MU!s3%hi2i2HW!s2$ii2j2HS!s2$ji2k3Σ!sK%ki2l2j!0:f$li2m2m!u&%mi2n2m!ts%ni2o2m!sV%oi2p1!sn%pi2q4rest!s4$qi2r2d!so%ri2s4file!s4$si2t1r!s1$ti2u2Σ!s2$u!s+$Ci2v1s!s1$vi2w3vsh!s3$wi2x1f!s1$xi2y3s!#7g%yi2z4rsa!01Z$zi2{2t!tC%{i2|3us!s3%|i2}2lo!s2$}i2~3Σ!x\%~i303m!xi%30i314s0!u8%31i321c!s1$2i332f!te$33i341i!s1$4o").
Qed.

(** The world at the join after the case: from the world at the case, [vla_world_pre]'s facts at the callee's entry
    ([m3], [Σ1]), the callee's post ([m4], [Σ2]; its footprint the [sz] bytes at the VLA's data [A]) and the unpoison's
    ([m5], [Σ3]).  The call and the unpoison keep the harness's cells (above the VLA's sp, the fake frame, errno),
    the input (a client chunk) and the stack above the VLA; the unpoison gives the runtime's stack shadow back. *)
Lemma vla_world_postG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_preG's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f rsav ->
  (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 1%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr asegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 RAF4 FRS2 CR2 SP2 VS2 LV2
    GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts vS ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF4, RAF5, RP5.
  destruct RAF4 as (AR4 & MI4 & ST4).
  destruct RAF5 as (AR5 & MI5 & WM5 & ST5).
  assert (ZA : zlen (pin ++ rest) = zlen pin + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pin) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (INFc : In (f, 1%nat) (cl_frames (cl_push c (f, 1%nat)))) by (rewrite P2; left; reflexivity).
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INF2 : In (f, 1%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; exact INF).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 96)) [(A, A + sz)]).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  assert (OX : forall x, sp1 - 96 <= x \/ x < A -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [lia | exact I]. }
  (* the harness's cells across the callee (hcells_afterA) and across the unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f rsav).
  { apply (hcells_afterA m3 m4 usp sp1 f rsav HC3); [| | | | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 1%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_1; lia | apply OX; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 1%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_1; lia | apply OX; unfold shad, SHB in Hx; Z.div_mod_to_equations; lia].
    - intros x Hx. exact (L_ckeep _ s s' m3 m4 (wz V) _ D_defs.ERRNO_A 4 x FRM4 (ERRC _ s _) Hx
                            (OX (bv_unsigned x) ltac:(unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia))). }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f rsav).
  { destruct HC4 as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _)
              (ex_intro _ ve _))))))))))).
    all: first [ apply (rw_cells_agree_nw asegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw asegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw asegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; lia
               | right; right; right; left; exists f, 1%nat; split; [exact INF2 | rewrite fs_size_1; lia]
               | right; right; right; right; exists f, 1%nat; split; [exact INF2 | rewrite fs_size_1, FS1; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia ]. }
  assert (OX2 : forall x, x < A \/ A + sz <= x -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [lia | exact I]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk asegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB asegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; lia)) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; lia).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX2; lia]. }
    pose proof (rw_cells_agree_nw asegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw asegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr asegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw asegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; lia)) as RB5.
    pose proof (stk_of_rw_cells asegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells asegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells asegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge asegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge asegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); lia | lia]. }
  (* env: law_A_keep across the unpoison, at the pushed client and the VLA's sp; then the pop to sp1 - 96 *)
  assert (KEEP5 : forall a : word,
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             outside (fp_of addr (owned r')) (bv_unsigned a) -> m5 a = m4 a).
  { intros a H0 _ _. rewrite EVu in H0. exact (AG5 a H0). }
  destruct (LAWK Σ2 Σ2 _ s' m4 (owned r') (wz V) tp lo s' m4 m5 (owned r') (wz V) EN4 AR4 (Z.le_refl _) EN4 AR4 KEEP5
              WM5 MI5 ltac:(rewrite EVu; exact ST5)) as [ENV5 FRU5].
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof EN4 as (ENV4 & TP4 & OWN4 & ICL4 & IFR4 & LEN4).
  assert (ENV5' : env (cl_push c (f, 1%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { apply (L_pop _ s' m5 (owned r') (wz (sp1 - 96)) (wz V) tp lo s m (owned r) ENV5 ENV); rewrite ?EUS, ?EVu;
      [lia | exact ST55]. }
  assert (EN5 : envA Σ3 (cl_push c (f, 1%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { refine (conj ENV5' (conj TP4 (conj _ (conj _ (conj _ _))))).
    - rewrite LV3. exact OWN4.
    - rewrite LV3. exact ICL4.
    - rewrite FRS3. exact IFR4.
    - rewrite LV3. exact LEN4. }
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) [(A, A + sz)] ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 1%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; lia) (fun x H => H)) E0).
    intros iv x Hin Hx _. destruct Hin as [<- | []]. cbn [fst snd] in Hx. split; [unfold USTACK_TOP; lia |].
    rewrite EUU. intros Hc.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); lia. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 1%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m5 (wz usp) ERRNO_IV FR
                (L_trans c s s s' m m3 m5 (wz usp) ERRNO_IV FR3e (L_trans c s s' s' m3 m4 m5 (wz usp) ERRNO_IV FRG FRU)))
    as FR'.
  (* the handle after: its blocks are live chunks of Σ2, which the unpoison keeps *)
  assert (GZF5 : gzf s' m5 file r').
  { destruct r' as [g|]; [| exact GZF4].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s' s' m4 m5 file g GZF4
             (proj1 (API4 g eq_refl))).
    intros x Hx. split; [| apply WM5].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ2)) by (rewrite Forall_forall in OWN4; exact (OWN4 (p, n) Hpn)).
    apply AG5. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  (* the input left: the client's own chunk *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) (dp + zlen pin) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pin + zlen rest)); [exact CL | lia | lia | lia]).
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pin
                                            /\ dp + zlen pin + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pin <= bv_unsigned x < dp + zlen pin + zlen rest -> m5 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    assert (INL2 : In (p, n) (rt_live RT Σ2)) by (apply ICL4; rewrite P1; exact IN).
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [lia | apply OX2; lia]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | lia] | lia | lia]. }
  pose proof (L_cfr _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) FRM4h CLs) as CL'.
  assert (DA' : bytes_at asegs m5 (dp + zlen pin) (gz_bytes rest)
                /\ (0 < zlen rest -> acc asegs m5 (dp + zlen pin) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ3)) by (rewrite LV3; apply ICL4; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ3 m m5 (dp + zlen pin) rest p n DATA KP AR5 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree asegs m m5 (dp + zlen pin) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  (* the runtime's stack shadow back whole *)
  assert (AP : apois_R A vS = sp1 - 128) by (subst A; unfold apois_R; Z.div_mod_to_equations; lia).
  assert (VSH5 : rt_vsh RT Σ3 = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { destruct (vsh_head vsh (zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0) LVS) as (b & v & Ebv & NZ).
    rewrite <- VSH in Ebv.
    rewrite VS3, (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1, VS2, VS1, CE, Ebv.
    rewrite (aunpois_restore A vS (sp1 - 96) V b v); [rewrite <- Ebv; exact VSH | | lia | rewrite AP; lia | | lia
      | exact NZ].
    - subst A. Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  refine (conj E0 (conj A0 (conj FR' (conj EN5 (conj GZF5 (conj MOK4 (conj API4 (conj HC5
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR5 (conj MI5 (conj _ (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj VSH5 (conj LVS (conj C0 SZ4))))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - exact (stk_merge asegs m5 _ V _ ST5 ST55 ltac:(lia)).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

Lemma vla_world_postGE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_preG's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f rsav ->
  (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 1%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
  (exists ve, rw_cells asegs m4 D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr asegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 HE4 RAF4 FRS2 CR2 SP2 VS2 LV2
    GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts vS ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF4, RAF5, RP5.
  destruct RAF4 as (AR4 & MI4 & ST4).
  destruct RAF5 as (AR5 & MI5 & WM5 & ST5).
  assert (ZA : zlen (pin ++ rest) = zlen pin + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pin) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (INFc : In (f, 1%nat) (cl_frames (cl_push c (f, 1%nat)))) by (rewrite P2; left; reflexivity).
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INF2 : In (f, 1%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; exact INF).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* the harness's fake frame lies above the image (af_frames_align), so above errno's cell *)
  pose proof (af_frames_align RT AF Σ m f 1%nat AR INF) as (_ & FSEG). unfold SEGTOP_A in FSEG.
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 96)) ((A, A + sz) :: ERRNO_IV)).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  assert (OX : forall x, sp1 - 96 <= x \/ x < A -> x < D_defs.ERRNO_A \/ D_defs.ERRNO_A + 4 <= x ->
                outside ((A, A + sz) :: ERRNO_IV) x).
  { intros x Hx He. cbn [outside]. split; [lia | apply errno_out; exact He]. }
  (* the harness's cells across the callee (hcells_afterA) and across the unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f rsav).
  { apply (hcells_afterEA m3 m4 usp sp1 f rsav HC3); [| | | exact HE4 | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX; [lia | right; lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 1%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_1; lia | apply OX; [lia | right; lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 1%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_1; lia
        | apply OX; unfold shad, SHB in Hx; [Z.div_mod_to_equations; lia
                                            | right; unfold D_defs.ERRNO_A, D_defs.TP_A in *; Z.div_mod_to_equations; lia]]. }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f rsav).
  { destruct HC4 as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _)
              (ex_intro _ ve _))))))))))).
    all: first [ apply (rw_cells_agree_nw asegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw asegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw asegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw asegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw asegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; lia
               | right; right; right; left; exists f, 1%nat; split; [exact INF2 | rewrite fs_size_1; lia]
               | right; right; right; right; exists f, 1%nat; split; [exact INF2 | rewrite fs_size_1, FS1; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia ]. }
  assert (OX2 : forall x, x < A \/ A + sz <= x -> x < D_defs.ERRNO_A \/ D_defs.ERRNO_A + 4 <= x ->
                 outside ((A, A + sz) :: ERRNO_IV) x).
  { intros x Hx He. cbn [outside]. split; [lia | apply errno_out; exact He]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk asegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB asegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; lia)) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; lia).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX2; [lia | right; lia]]. }
    pose proof (rw_cells_agree_nw asegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw asegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr asegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw asegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; lia)) as RB5.
    pose proof (stk_of_rw_cells asegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells asegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells asegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge asegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge asegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); lia | lia]. }
  (* env: law_A_keep across the unpoison, at the pushed client and the VLA's sp; then the pop to sp1 - 96 *)
  assert (KEEP5 : forall a : word,
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             outside (fp_of addr (owned r')) (bv_unsigned a) -> m5 a = m4 a).
  { intros a H0 _ _. rewrite EVu in H0. exact (AG5 a H0). }
  destruct (LAWK Σ2 Σ2 _ s' m4 (owned r') (wz V) tp lo s' m4 m5 (owned r') (wz V) EN4 AR4 (Z.le_refl _) EN4 AR4 KEEP5
              WM5 MI5 ltac:(rewrite EVu; exact ST5)) as [ENV5 FRU5].
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof EN4 as (ENV4 & TP4 & OWN4 & ICL4 & IFR4 & LEN4).
  assert (ENV5' : env (cl_push c (f, 1%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { apply (L_pop _ s' m5 (owned r') (wz (sp1 - 96)) (wz V) tp lo s m (owned r) ENV5 ENV); rewrite ?EUS, ?EVu;
      [lia | exact ST55]. }
  assert (EN5 : envA Σ3 (cl_push c (f, 1%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { refine (conj ENV5' (conj TP4 (conj _ (conj _ (conj _ _))))).
    - rewrite LV3. exact OWN4.
    - rewrite LV3. exact ICL4.
    - rewrite FRS3. exact IFR4.
    - rewrite LV3. exact LEN4. }
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) ((A, A + sz) :: ERRNO_IV) ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 1%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; lia) (fun x H => H)) E0).
    intros iv x Hin Hx HoX. destruct Hin as [<- | Hin2].
    - cbn [fst snd] in Hx. split; [unfold USTACK_TOP; lia |].
      rewrite EUU. intros Hc.
      destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); lia.
    - exfalso. unfold ERRNO_IV in Hin2, HoX. destruct Hin2 as [<- | []]. cbn [outside fst snd] in HoX, Hx.
      destruct HoX as [HoX _]. exact (HoX Hx). }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 1%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m5 (wz usp) ERRNO_IV FR
                (L_trans c s s s' m m3 m5 (wz usp) ERRNO_IV FR3e (L_trans c s s' s' m3 m4 m5 (wz usp) ERRNO_IV FRG FRU)))
    as FR'.
  (* the handle after: its blocks are live chunks of Σ2, which the unpoison keeps *)
  assert (GZF5 : gzf s' m5 file r').
  { destruct r' as [g|]; [| exact GZF4].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s' s' m4 m5 file g GZF4
             (proj1 (API4 g eq_refl))).
    intros x Hx. split; [| apply WM5].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ2)) by (rewrite Forall_forall in OWN4; exact (OWN4 (p, n) Hpn)).
    apply AG5. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  (* the input left: the client's own chunk *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) (dp + zlen pin) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pin + zlen rest)); [exact CL | lia | lia | lia]).
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pin
                                            /\ dp + zlen pin + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pin <= bv_unsigned x < dp + zlen pin + zlen rest -> m5 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    assert (INL2 : In (p, n) (rt_live RT Σ2)) by (apply ICL4; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR INL) as (_ & _ & LR).
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [lia | (apply OX2; [lia | unfold SEGTOP_A in LR; unfold D_defs.ERRNO_A, D_defs.TP_A; lia])]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | lia] | lia | lia]. }
  pose proof (L_cfr _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) FRM4h CLs) as CL'.
  assert (DA' : bytes_at asegs m5 (dp + zlen pin) (gz_bytes rest)
                /\ (0 < zlen rest -> acc asegs m5 (dp + zlen pin) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ3)) by (rewrite LV3; apply ICL4; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ3 m m5 (dp + zlen pin) rest p n DATA KP AR5 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree asegs m m5 (dp + zlen pin) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  (* the runtime's stack shadow back whole *)
  assert (AP : apois_R A vS = sp1 - 128) by (subst A; unfold apois_R; Z.div_mod_to_equations; lia).
  assert (VSH5 : rt_vsh RT Σ3 = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { destruct (vsh_head vsh (zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0) LVS) as (b & v & Ebv & NZ).
    rewrite <- VSH in Ebv.
    rewrite VS3, (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1, VS2, VS1, CE, Ebv.
    rewrite (aunpois_restore A vS (sp1 - 96) V b v); [rewrite <- Ebv; exact VSH | | lia | rewrite AP; lia | | lia
      | exact NZ].
    - subst A. Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  refine (conj E0 (conj A0 (conj FR' (conj EN5 (conj GZF5 (conj MOK4 (conj API4 (conj HC5
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR5 (conj MI5 (conj _ (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj VSH5 (conj LVS (conj C0 SZ4))))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - exact (stk_merge asegs m5 _ V _ ST5 ST55 ltac:(lia)).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** [vla_world_postGE] for one probe at sp1 - 4192 (zlib 1.4 cases 3 and 8: gzread and gzgets,
    whose footprint is the cell's bytes and musl's errno, and whose post gives errno's cell back). *)
Lemma vla_world_postE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f rsav ->
  (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  envA Σ2 (cl_push c (f, 1%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
  (exists ve, rw_cells asegs m4 D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr asegs m4 (sp1 - 128 - vla_R vS) sz ->
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postGE i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) HW).
Qed.

(** [vla_world_postG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_post : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_pre's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f rsav ->
  (exists jv, rw_cells asegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 1%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 1%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr asegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) HW).
Qed.

End VlaW.
