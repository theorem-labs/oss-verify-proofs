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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit
  ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA GzReadContractsA I_alloca GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessWalkS HarnessVlaK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessKitEA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessVlaW () := KReplay.lz_vm "#$=hI47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!td+7Numbers7BinNums1N02!sD=8positive!sKI3!ut<6option00C!uv^1A8RT_iface3rtsI!uK=Z!w/d6GzDefs4gzst!u+a4GzAH<HarnessDefsP7hworldA!vL25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!x;>Z!wnI1!uF_3Lib5Frame5munchK!{XA2!{x=prod!zZ/!sF81!v%<3sub!tKB!u_kwmono!src6ImageA5asegs!ssc3Mem7mem_inv!u[i3stk!{Nd;!{N&VlaK5vla_R!tk`GzA<!#5H,A5env_AC!#5G?7Z_to_bv!#3pjART!u:p8ERRNO_IVK!#9@?2!sEA!{@`!#9?2owned!swn3gzf!sun7mode_ok!syn6api!sxb!#7~6cellsP!~:g8bytes_at!ukb5GzRel8gz_!sw$!#73+5Lists7ListDef6Forall!#>h?Z!#72=2l!twc!#<_&zlen!}qa6Shadow3acc!#92<add!sC=pow!#=272or!#Ch3!s@&eq!#=K=6modulo!z+d8!z+&A=FUZZ_STACK_GZ!#5@i:U!sw%TOP!sxj6rt_sp!#Czj9!tm%WIN!swkrt_fram!{}/!xB%Peano2le00C!#FP;length!sF23Nat!yr$!tpmcredit!yRm@HARNESS_FRAME_CRC4!zu&!~q%4List:fold_rightC!#3993map!u]j7rt_live!#75p9live_us!#:y`!v[1:!}/$F!}+o!wM$S_MAX!tusCR_GZ!#4C<of_na!yon<!tC$LIVE!v<m8!su$MAX!#6t9x00!z}72In!un=shiftrC!sw73not!{:kaclient!#6Imvsh!#4=;3ap!}Db;R_glue_defs4zru!v`=3div!~Xnceil!~Xq7vsh_okP!s|cW5GzSzA5sz_ok!#K<@;bv_unsig!#Gpa3GzA8I_alloca7apois!#MZ`!w3/call!u@$ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!uS`!#F[%2wa!#LL;!#[p&2!t7g3mrd!t8D1!#7pjaf_sp0_wi!|I=7div_mo!#ER=mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Fz:1!#[+;:comparison!#GH=7!sL%e!#7s'9micr!tY$;ZifyClasses7rew_iff!sMB5mkre!ve44Znat5Nat2Z6inj_l!t<C6mkapp2!v9,!sm$8PeanoNa!#Cr+!t6=7inj_!sIA9is_nonneg!v;<>pow!xe$!sN%!#;Q74True!w#>:pow!sf+!ul4:ZM!uw,!s_$!{m$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#Qd?!t_L2!u\N!sRO1!tOK5!sOK7!sO66VarMap1t!ug8!sD,1!sD@2I!sD?!xv75Tauto8GFormula08I!u;C7!sQ'0C!su;5eKind!#gY<uni!t\?4kind!u`8!t|35!sJF4K!uHL1!zi>5PExpr!x|F3Op2!x38!sp2!#aQ<!v>%!t8J!uyG7!sqI!uuF5!sIE3!y,<8B!t_&!sH6!}4-CZ!sT$Checker_sou!yb?bool!#n=>!sF$1!t@A=!t@0!sR6!|R&4f!{=5!#7_$5False!#siu!#G~$!t`59SatDivModCZ_mod!#8d%!#9{&!sWBdiv!sW1K!#>7F2K!#:R<!#qZc9LiaTuning9zify_done!{AF!|wF4!smF6!u5c6MState<!#J\&_lit!tiE7!tEc!#rS$9stk_sp!tA$!#Rn6and01!#S178eq_ind_r!#Gd`6ZA_kit<ART_of_munch!sxiw!#T-$_cons!#F68or!#Irk=!t;&static!#Nnjin!#^Uc!#b'-in_ffram!swk@!sw+_shadow!x#h;!x#'n!#Um`!#\4-RT!#jK$!|Cc4Step8rw_cellsI!}9cCells4cell00K!ssn1!sso5!#3ph?stk_of_!v['C!tqh:!sr$_siz!#O3B;!#PI%_rev!#5#8!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#QZD!#`Aa!#7l1merg!~8`!#\i/9!#\i$vsh!}:krt_after!#5sjrt_pres!#ff<to_natC:!t=]!$-Q2W4VlaW>vla_world_preG".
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
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#;91p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4g0000S10g000OS11g000oS12O1p,2Clp,2Stg002BS13g002eS14g003CS15Q!s%1g003hS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004MS1>Q13Q14Q18!s\%?O1S1@pB1!td$Ag004oS1Bp,2RTO1g006:S1CQ1CQ1=Q11Q1=O1Q!s7&1Q!se%D!u'$Q1AQ!s_+Q1>g006Xp,3ptrp,2DSp,2ISO3!se0C!s4,Ag007e!sp$!s[3!v7&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!uO$p,5cr_ofp,4hpotfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3O[g009;S1Eg009VS1Fg00:2S1GQ16O1f3O2Q1Ff3Q1G!xE%:PS1HQ!x_4!s%$H!s%4!xo&IO1S1JO1S1K!s7%LO1!s/%M!s/%!s$'S1NO2O2g00;5g00<AS1Og00<aS1P!wU%O2S1Qg00=AS1R!s9%f3g00=aS1Sf>!tv%!te4!tV&TO1S1UO1S1V!t>'WO2O4g00>>S1XQ1QO1S1YO3f:f2O3g00>^g00?jS1Zf;f3!s9$A7S1[Q1Zf4!tx$BCS1\Q1Zf5fEQ1SfAQ!s{%Q1FfFf7!v_%8Q1SQ1SfC!to:5!tr+]O1S1^O1S1_O1S1`!tw'a!t;$CMS1bf9O1O2O2Q!w|$D`S1c!z\1!zR/!yh$!yW92RTfIfLfKfJQ1XQ1P!sg%!w+$O1S1dg00F3S1eQ1<fGO2S1ffFfHO@!tG%FYS1g!sl'JO3Q1E!zz'!s{$AfJf@Q1fg00GdS1hO7Q1EQ!tz^?!{Z,fLQ!xm&0fCg00I:S1ig00IYS1jO1O4S1kO2S1lfAf@g00J8S1m!}t5!}:5f>O6Q!uh$Q1SfD!x:$S1nO2S1o!us/KIS1pQ1Z!~u:!~pj!}s$=f>OB!tD%LXS1q!t<3f>O4!sE%MkS1r!sE=O=S1sf@fG!~x$EO5!s=%PSS1tQ1Zf@f<g00Q`S1uf;O1!s]'RnS1v!#5c&EQ1Fg00SOS1wf0O2S1xg00SmS1yf0!{C-;O1S1zO1S1{O1S1|O2O2i201xpB0120S1}f;!yI$Q1yQ1wg00TIS1~Q1Cf;O2S20O2S21g00UTS22Q1ZfAf=Q!sG%<O2O4!#8g$!z2$!#5~%Q1lfAQ1of<Q20!uS$!t&%f<O2S23!u2+V]S24!sK%2fH!|U$Q1yQ20g00W:S25!u='!}H%26!s6$KO1S27O2S28!}0'WWS29g00X1S2:Q1CfDQ1SfGQ!ud$3Q!s:1G!~R48O1S2;!#5S,2<O2O3!t_%!sc$g00XKS2=fD!sf$:O1S2>O2Q1w!vY%!sK$Q2=!t-&9O1S2?!sF-1FQ24fHg00XkS2@O2fG!ue&!s?$GQ2?O2g00ZCS2A!v#+1wfCO2S2B!t10!#4h$;O1S2C!t14!sC%zO1S2DO2S2EQ1Sg00[US2F!#3$%O2S2Gg00\cS2HO2S2I!u_&9!sj$E!#5o6!s%8!#9S'!#9h7!s%%L!#9K-!vz%J!s93!s$5S2KO2Q1F!tYL!tb5!s%J!se2{O1S2!u&+S2MO1!s$aS2NfC!#8q%Q!#7K&?f@!wz&[!~L$!sD&\!~Y%HQ1n!~P$!xa$1Q!#<_%!}>$OO1S2Pg00^4S2Q!st&O2Q1OQ2OQ1kQ!s;'!xT$RO3!z]0F!sW,2G!s@$g00_ES2Sg00__S2TQ12fM!zH$`?S2UQ1iQ1jO1fN!u9+FQ24!yj%`VS2V!t<-WQ!s5'?O2O2!#A6&>O1O2Q24g00agS2Xg00cBS2Y!#4v%24!#3{$caS2ZQ12Q1C!#Ax&fMO4O5!tH'2SQ2TQ1Qg00d=S2[!t9-Q2U!sB%Q!s='IO2O2S2\g00eLS2]fN!#=?'!u9$I!#3u&2S!sc&2OQ2R!up$fdS2^!s0$h9S2_!s['g00iKS2`Q2W!v%-g00j`S2aQ2\O1g00k@S2b!sc$lWS2c!t3&1g00mgS2d!uk'!s/'!wH$nAS2eQ1Q!#<7&Cf1f0O4S2f!#<r+fOO1!~F'f1!xb%!~O$?!#71%>O2S2gO2S2hQ24!sh$2S2iO2!#8>$11npB0121O2i221p!s3$2O2!#7c'!te$9!t/&Df0O2Q1yf0Q24fDQ2D!sn%!um/nXS2j!#5f%!#C_'2kO2!}kW!~sES2lO1S2mO2S2n!tm/Q2nQ2!xu$!#F/%o8S2og00oQS2p!y$+KO2S2q!|-+!s5$rQ1SfFQ1WO2f1O4O1!v+%pB1120!|F'Dg010`S2!#A1&O2g011nS2tQ1?fBQ!s-$g012KS2ug013ZS2v!|0$147S2w!|0-xfD!v=&8O1S2yO2O1Q!t#'IO2O3!}g&g015FS2zfBO1!wY&GQ2x!tI$6\S2{!#?A6!uy'!s$k!#3?,=!#G[%E!xx$Q1bf;O1O2S2|Q!#;M/1Fg017iS2}Q1<!#CC'!s`%1a!s`-O2S2~O2Q1SQ!sj&!ys018SS30Q2|f;O2!sE$S31Q!vj'@!sT+yQ31Q25Q!#>X%!#7|']O1S32O1S33O1S34O1S35O2S36O!#7//@f9O3g019dS37!s9+Q2~fI!#4#$!s$%f7!#GS^KfNfMfLQ1d!v0%fIO2fHfJO@!tY/LfM!#I/0OfNfDfMfC!s\&JO2Q!#I1eB!#I1,O!#I1+F!#89&O4S38O2S39fDfCQ!#HzIA!#Hz-G!#Hz$3:O2S3;fIfK!ua&!#Hu~!#Hu%DfCf@fAOB!t?$!#Hp4A!#<H$!#Hk5!s@'sfCfJfGfFfH!#F9%tQ1ZfCf?Q1uf>!#H\%Q!#HW%}f>!#Gc,Q2gO2S3<Q!#GO$Df@!#7D%?O2S3=!#GR739fDQ3;f?Q2g!#GR-?!{x,hfK!{W+2gQ!#Fv%Q29!#FX%GQ1SfJ!#Fl0!s:&!#FH3!#E{$!#F;8JQ!#F35KQ2@O2!z=%!s:'!sO&!#F%0F!t42FQ!#Ev5FQ2DO2S3>!~Y$!#?w%LO2S3?Q2HO2S3@!uS+1FQ3>Q!#D9&2NfFO!#B#1BfC!#B#-C!sD&\!ww%KQ3:!#B#'2P!#8J'BO!#Ag&38!s;+!tR$A!#Ag8BO2Q3?!s@&!#?m$2fP!#?^$!#AX&QO!#AX1!#AD'!t$$B!s5+BO!#AS,A!#AS%Q2XQ!#AI0Q!#AD3P!#AD6!#:~'!s}$!#A?4LO2O2S3CQ2]fQ!#A:/3@!yl'!#A:-3AO2Q2^O2Q!#A0+Q2`Q3B!uT/2aQ3CO1Q2bO2Q!#@t&3<Q!#@o6Q!#@j$!#@[/R!#@[/B!xO&4fB!|=&A!uC%!#@L%!#@G&!#@B@G!#@B/G!y~&D!w]12jfGQ2kO2Q2mO2S3E!#?0/3E!#?0,Q2oQ!#>~,NO2S3F!yE+!s5$!|r$I!#>~B!#=x'BO2!#>l$fE!s-%Q2uQ2v!yB$w!yB-HfGO2Q!#>]1L!#>],Q2zfE!#>X'JQ3HO2Q!#>S5A!#>Sx!}4'MfN!#:Q0PfOfEfNfD!#:Q%!yv$!#:QdC!#:Q,P!#:Q+G!#:Q-IO2S3JfEfD!#:QJB!#:Q-H!#:Q%KO2S3LfJfL!#:Q~!#:Q0EfDfAfB!#:Q;B!#:Q;!s@'sfDfKfHfGfI!#:Q-Df@Q1uf?!#:Q3?!#:Q-3=O2S3M!#:Q%EfA!}:&@!#Zz93JfEQ3Lf@Q3=!#:N-@!|v-!sC%2fL!s:&yQ3=!#:U4HQ1SfK!#:U0!s:&!#:U7H!#:U9K!#:U6L!#:U$K!td/K!#:U6GO2S3NQ!#;f1!#:X13D!#:N-MO2S3O!#:N%P!uL+!sN%!#:N,G!|@3CfD!#:N-D!sD&\!wt%LQ3K!#:N6!tZ$!#:N$I!s;+!tR$Q!#:N8CO2Q3O!#:N1Q!#:N0RO!#:N:!t$$R!s5+CO!#:N,B!#:NMQ!#:N?!#Xc$!#:N3MO2O2S3SQ2]fR!#:N0P!ye'!#:N/Q!#:N9R!uT/2aQ3S!#:N3M!#:NKS!#:N/C!xO&4fC!|:&BO2S3TO2S3U!#:TQH!#:T/H!#Sp4Q2jfH!#:Q-V!#:Q0V!#:Q<OO2S3W!yH+!s5$X!#DY%!#:QIC!#:Q'F!#:Q:!yE$YfH!#:Q4M!#:Q1F!#:Q'KQ3Y!#:Q8B!#:QrQ1!#Q|3I!#Q|'?O1O2S3Z!#Q|2Q!#Qw4I!#Qw'?!#Qw%3[O2Q1SQ!se&!wz/30Q3Z!#_N$>O2S3\!vL+!#?v+yQ3\Q!#QG2Df=O3Q!#QB&Df=Q3[fM!#QB/0!sS+OfPO3S3]!#<q-SfRfHfQfG!#<q%NO!#<qgF!#<q,S!#<q+J!#<q-^O2S3_fHfG!#<qJE!#<q-K!#<q%`O2S3afMfO!#<q~!#<q0HfGfDfE!#<q;E!#<q;!s@'sfGfNfKfJfL!#<q-GfCQ1ufB!#<q3B!#<q/TO2S3b!#<q%HfD!#3]%CO2S3c!#<t8_fHQ3afCQ3T!t?%!#m<$1FQ3UfO!yz,T!#<f4KQ1SfN!#<f0!s:&!#<f7K!#<f9N!#<f6O!#<f$N!{u-!sO'!#<f0J!t42J!#P=6J!#I=%d!#<m-PO2S3e!#<m%f!uS+1FQ3d!#<m-JO!#<m1FfG!#<m-!#q9&\!wp%OQ3`!#<m6FO!#<m'^!s;+!tR$g!#<m8FO2Q3e!#<m1T!#<m0UO!#<m:!t$$h!s5+FO!#<m,E!#<mMT!#<m?!#SQ$!#<m3P!#50$iQ2]fU!#<m0f!yl'!#<m/g!#<m9h!uT/2aQ3i!#<m3b!#<mKV!#<m/F!xO&4fF!|6&E!uC%!#<gOK!#<g/K!y~&jO!#<j2K!#<j-k!#<j0k!#<j<RO2S3l!yE+!s5$mQ1SfM!#<jKF!#<j'I!#<j:!yB$nfK!#<j4P!#<j1I!#<j'NQ3n!#<j8E!#<ju!#:7'TfSfIfRfH!#:7%!yc$!#:7dG!#:7,T!#:7+K!#:7-oO2S3pfIfH!#:7JF!#:7-L!#:7%qO2S3rfNfP!#:7~!#:70IfHfEfF!#:7;F!#:7;!s@'sfHfOfLfKfM!#:7-HfDQ1ufC!#:73C!#:7/cO2S3s!#:7%IfE!}#&D!#P&:pfIQ3rfDQ3c!#P&-D!|c-!sC%!#^~$!sG%3c!#:B4LQ1SfO!#:B0!s:&!#:B7L!#:B9O!#:B6P!#:B$O!td/O!#:B6KO2S3tQ!#;S1!#P&2j!#:;-QO2S3u!#:;%v!uL+!sN%!#:;,KO!#:;1GfH!#:;-!$/5&\!wt%PQ3q!#:;6GO!#:;'o!s;+!tR$w!#:;8GO2Q3u!#:;1U!#:;0VO!#:;:!t$$x!s5+GO!#:;,F!#:;MU!#:;?!#S>$!#:;3QO2O2S3yQ2]fV!#:;0v!ye'!#:;/w!#:;9x!uT/2aQ3y!#:;3s!#:;KW!#:;/G!xO&4fG!|:&FO2S3zO2S3{!#:AQL!#:A/L!#P&8L!#:>-|!#:>0|!#:><SO2S3}!yH+!s5$~!#DF%!#:>IG!#:>'J!#:>:QO2S40fL!#:>4Q!#:>1J!#:>'OQ40!#:>8F!#:>pQ1!#P$3M!#P$'CO1O2S41!#P$EM!#P$'C!#P$%4!t+$SQ!se&!wx/30Q4!#V@$2>O2S43!vJ+H!sO+yQ43!#P$3HfA!#P$,HfAQ42fQ!#P$0!#<['VfUfKfTfJ!#<[%QO!#<[gJ!#<[,W!#<[+N!#<[,44O2S45fLfK!#<[JI!#<[-O!#<[$46O2S47fQfS!#<[~!#<[0LfKfHfI!#<[;I!#<[;!s@'sfKfRfOfNfP!#<[-KfGQ1ufF!#<[3F!#<[/zO2S48!#<[%LfH!#3G%GO2S49!#<^745fLQ47fGQ3z!t?%!#cP$1FQ3{fS!yf+3z!#<P4OQ1SfR!#<P0!s:&!#<P7O!#<P9R!#<P6S!#<P$!#_k-!sO'!#<P0N!t42N!#Ol6N!#Hl$4:!#<W-TO2S4;!#<W$4<!uS+1FQ4:!#<W-!$9q+!|X&JfK!#<W-!#gH&\!wp%SQ46!#<W6JO!#<W&44!s;+!tR$=!#<W8JO2Q4;!#<W1X!#<W0YO!#<W:!t$$>!s5+JO!#<W,I!#<WMX!#<W?!#S$$!#<W3T!#4t$?Q2]fY!#<W/4<!yl'!#<W-4=!#<W84>!uT/2aQ4?!#<W248!#<WKZ!#<W/J!xO&4fJ!|6&I!uC%!#<QOO!#<Q/O!y~&@O!#<T2O!#<T,4A!#<T/4A!#<T<VO2S4B!yE+!s5$CQ1SfQ!#<TKJ!#<T'M!#<T:!yB$DfO!#<T4T!#<T1M!#<T'RQ4D!#<T8I!#<Tt!$5S^!#9i,X!#9i+O!#9i-EO2S4F!$5z$!#9iHJ!#9i-P!#9i%GO2S4HfRfT!#9i~!#9i0MfLfIfJ!#9i;J!#9i;!s@'sfLfSfPfOfQ!#9i-LfHQ1ufG!#9i3G!#9i-49O2S4I!#9i%MfI!|Y&H!#OF94FfMQ4HfHQ49!#OF-H!|=-!sC%!#^/$!sG%49!#9t4PQ1SfS!#9t0!s:&!#9t7P!#9t9S!#9t6T!#9t$S!td/S!#9t6OO2S4JQ!#;,1!#9w14@!#9m-UO2S4K!#9m%!#t?&!#9m$@!#9m-OO!#9m1KfL!#9m-!#{a&\!wt%TQ4G!#9m/r!#9d&E!#3E'!tI$M!#9d8KO2Q4K!#9d1Y!#9d0ZO!#9d:!t$$N!s5+KO!#9d,J!#9dMY!#9d8q!#9[6UO2O2S4OQ2]fZ!#9[0L!yS'!#9[/M!#9[9!#h9-Q2aQ4O!#9[3I!#9[K[!#9[/!x='4fK!|$&JO2S4PO2S4Q!#9aQP!#9a/P!#O48P!#9^-R!#9^0R!#9^<WO2S4S!y?+!s5$T!#Cf%!s3$U!#9aFK!#9a'N!#9a:!y?$V!$:Z$!#9a0U!#9a1N!#9a'SQ4V!#9a8J!#9anQ1!#O53Q!#O5'G!#O5$W!#O5EQ!#O5'G!#O5&XO!#O5$W!#O57W!#Rh$>O2S4Y!$6J$!#3g$4Y!#O+3LfE!#O+,LfEQ4XfU!#x-2!#;u\M!#;u,Z!#;u+Q!#;u+O2fOfN!#;oJL!#;o'4UO2fTfV!#;b~!#;b0PfOfLfM!#;b;M!#;b;!s@'sfOfVfSfRfT!#;b-OfKQ1ufJ!#;b3J!#;b/!~D$Z!#;b%PfL!~`&KO2S4[!#;e6!wB-[!wB,R!#@9-\O2fP!#?a+S!}U&]O2fKQ4!#PC%!#bP$1FQ4QfW!yd,P!#<44!zo$V!#<40!s:&!#<47S!#<49V!#<46W!#<4$V!{V-!sO'!#<40R!t42R!#O&6R!#H&%^!#<;-XO2S4_!#<;%`!uS+1FQ4^!#<;-!$3s+!|V&NfO!#<;-!#fH&\!xM%WQ4]!#<;-3G!#<;&\!#5z'!tI$a!#<;8NO2Q4_!#<;1\!#<;0]O!#<;:!t$$b!s5+NO!#<;,M!#<;M\!#<;73F!#<;6X!#4W$cQ2]f]!#<;0`!yZ'!#<;/a!#<;9b!uK/2aQ4c!#<;3Z!#<;K^!#<;/N!x=&4fN!|Y&MO!#NpTS!#<5/S!yl&dO!#<82S!#<8-e!#<80e!#<8<ZO2S4f!y<+!s5$gQ1SfU!#NpKN!#<5'Q!#<5:!y9$hfS!#<54X!#<51Q!#<5'VQ4h!#<58M!#<5r!#8+~!#8+&QfPfMfN!#8+;N!#8+;!s@'sfPfWfTfSfU!#8+-PfLQ1ufK!#8+3K!#8+/[O2S4i!#8+%QfM!zQ&L!#Lh8!#8%,\!#8%+S!#8%-jO2fQ!#8%+T!#8%%kO2fLQ4[!#ME-L!zj-!sC%!#[`$!sG%4[!#874TQ1SfW!#870!s:&!#877T!#879W!#876X!#87$!$nU-!sO'!#870SO2S4lQ!#9H1!#ME2!$0z/YO2S4m!#80%n!uL+!sN%!#80,S!z:'3]!sn$[!x9$!tK&\!xF%XQ4k!#7}/X!#7}&j!}g+!t>$o!#7}8OO2Q4m!#7}1]!#7}0^O!#7}:!t$$p!s5+OO!#7},N!#7}M]!#7}8W!#7}6YO2O2S4qQ2]f^!#7}0n!yH'!#7}/o!#7}9p!uK/2aQ4q!#7}3i!#7}K_!#7}/O!x2&4fO!|R&NO2S4rO2S4s!#8'QT!#8'/T!#M:8T!#8$-t!#8$0t!#8$<!~O$u!y?+!s5$v!#Av%!#8$IO!#8$'R!#8$:!y<$w!$7T$!#8$0Y!#8$1R!#8$'WQ4w!#8$8N!#8$lQ1!#M53U!#M5'K!#M5$x!#M5EU!#M5'K!#M5&yO!#M5$x!#M57x!#Pf$>O2S4z!$3B$!#3W$4z!#M53PfI!#M5,PfIQ4yfY!#M52!#:<~!#:<%SfRfOfP!#:<;Q!#:<;!s@'sfSfZfWfVfX!#:<-SfOQ1ufN!#:<3N!#:</!|L${!#:<%TfP!|h&OO2S4|!#:?A_!#:?+V!#:?-}O2fT!#:?+W!#:?%~O2fOQ4r!tt%!#^L$1FQ4sf[!wq,r!#:14WQ1SfZ!#:10!s:&!#:17W!#:19Z!#:16[!#:1$Z!yc-!sO'!#:10V!t42V!#KB6V!#DT$50!#:8-\O2S51!#:8$5!|/'9Q1FQ50!#:8-!$/3+!zc&RfS!t'&[!x@$!sD&\!xM%[Q4~!#:C/m!#:C&!$&L+!tI$3!#:C8RO2Q51!#:C1`!#:C0aO!#:C:!t$$4!s5+RO!#:C,Q!#:CM`!#:C8l!#:C6\!~d$55Q2]fa!#:C/52!yZ'!#:C-53!#:C854!uK/2aQ55!#:C3{!#:CKb!#:C/R!x=&4fR!|Y&!$p~$!#:=PW!#:=/W!yl&6O!#:@2W!#:@,57!#:@/57!#:@<^O2S5!$sX+!s5$9Q1SfY!#:@KR!#:@'U!#:@:!y9$:fW!#:@4\!#:@1U!#:@'ZQ5:!#:@8Q!#:@p!#6i5R!#6i;!s@'sfTf[fXfWfY!#6i-TfPQ1ufO!#6i3O!#6i/|O2S5;!#6i%UfQ!y6&P!#J#C`!#6f+W!#6f,5<O2fU!#6f+X!#6f$5=O2fPQ4|!#J#-P!yO-!sC%!#Vf$!sG%4|!#6t4XQ1Sf[!#6t0!s:&!#6t7X!#6t9[!#6t6\!#6t$[!td/[!#6t6!uG$>Q!#8,1!#6w156!#6m-]O2S5!$}:%5!$}:/56!#6m-WO!#6m1SfT!#6m-!#s]&\!xQ%\Q5=!#6m/~!#6m%5<!|W+!tI$!$}19SO2Q5!$}12a!#6m0bO!#6m:!t$$!$}1+SO!#6m,R!#6mMa!#6m8}!#6m6]O2O2S5CQ2]fb!#6m0@!yS'!#6m/!$}$95!$}$25!$}$35;!#6mKc!#6m/S!x=&4fS!|]&RO2S5DO2S5E!#6sQX!#6s/X!#J28X!#6p-F!#6p0F!#6p<_O2S5G!y?+!s5$H!#@f%!#6pIS!#6p'V!#6p:!y<$I!$1r$!#6p0]!#6p1V!#6p'[Q5I!#6p8R!#6pjQ1!#J03Y!#J0'OO1O2S5J!#J0EY!#J0'O!#J0%5!~,$SQ!se&!wr/30Q5J!#M_$>O2S5L!$,^$!#3`$5L!#J03TfM!#J0,TfMQ5Kf]!#J02!#9+4T!#9+;U!#9+'Wf^f[fZf\!#9+-WfSQ1u!}t$!#9+0R!#9+-!{1%!${;&XfT!{M&SO2S5N!#9/Ac!#9/+Z!#9/-OO2fX!#9/+[!#9/%PO2fSQ5D!#Ho%l!vk&5Ef_!vX,D!#8y4[Q1Sf^!#8y0!s:&!#8y7[!#8y9^!#8y6_!#8y$^!xJ-!sO'!#8y0Z!t42Z!#Ho6Z!#B%%Q!#9$-`O2S5R!#9$%!$9+&!#9$$Q!#9$-!$$e+!yJ&VfW!#9$-!#]n&\!xM%_Q5P!#9$-4C!#9$&O!~g+!tI$T!#9$8VO2Q5R!#9$1d!#9$0eO!#9$:!t$$U!s5+VO!#9$,U!#9$Md!#9$74B!#9$6`!}K%VQ2]fe!#9$0S!yZ'!#9$/T!#9$9U!uK/2aQ5V!#9$3!${ZLf!#9$/V!x=&4fV!|Y&!$iX$!#8zP[!#8z/[!yl&WO!#8}2[!#8}-!#9W/Q5X!#8}<bO2S5Y!y<+!s5$ZQ1Sf]!#8}KV!#8}'Y!#8}:!y9$[f[!#8}4`!#8}1Y!#8}'^Q5[!#8}8U!#8}n!#6M5V!#6M'Xf_f\f[f]!#6M-XfTQ1ufS!#6M3S!#6M/NO2S5\!#6M%YfU!xr&T!#HSCd!#6J+[!#6J-]O2fY!#6J+\!#6J%^O2fTQ5N!#HS-T!y3-!sC%!#Sw$!sG%5N!#6X4\Q1Sf_!#6X0!s:&!#6X7\!#6X9_!#6X6`!#6X$!}0-4!sO'!#6X0[O2S5_Q!#7i1!#HS2W!#6Q-aO2S5`!#6Q%a!uL+!sN%!#6Q,[O!#6Q1WfX!#6Q-!#nk&\!xQ%`Q5^!#6Q/T!#6Q&]!|;+!tI$b!#6Q8WO2Q5`!#6Q1e!#6Q0fO!#6Q:!t$$c!s5+!~L$!#6Q&V!#6QMe!#6Q8S!#6Q6aO2O2S5dQ2]ff!#6Q0a!yS'!#6Q/b!#6Q9c!uK/2aQ5d!#6Q3\!#6QKg!#6Q/W!x=&4fW!|]&VO2S5eO2S5f!#6WQ\!#6W/\!#HS8\!#6T-g!#6T0g!#6T<cO2S5h!y?+!s5$i!#@J%!#6TIW!#6T'Z!#6T:!y<$j!$'L$!#6T0a!#6T1Z!#6T'_Q5j!#6T8V!#6ThQ1!#HQ3]!#HQ'S!#HQ$k!#HQE]!#HQ'S!#HQ&lO!#HQ$k!#HQ7k!#K~$>O2S5m!$#?$!#3^$5m!#HQ3XfQ!#HQ,XfQQ5lfa!#HQ2!#8h4X!#8h'[fbf_f^f`!#8h-[fWQ1u!}X$!#8h0V!#8h/!zm$n!#8h%\fX!{1&WO2S5o!#8kAg!#8k+^!#8k-pO2f\!#8k+_!#8k%qO2fWQ5e!tt%!#X-$1FQ5ffc!v>,e!#8]4_Q1Sfb!#8]0!s:&!#8]7_!#8]9b!#8]6c!#8]$!$0f-!sO'!#8]0^!t42^!#H76^!#AI%r!#8d-dO2S5s!#8d%t!uS+1FQ5r!#8d-!#{b+!y0&Zf[!#8d-!#[~&\!xM%cQ5!$sy/4g!#8d&p!~K+!tI$u!#8d8ZO2Q5s!#8d1h!#8d0iO!#8d:!t$$v!s5+ZO!#8d,Y!#8dMh!#8d8f!#8d6d!}1%wQ2]fi!#8d0t!yZ'!#8d/u!#8d9v!uK/2aQ5w!#8d3n!#8dKj!#8d/Z!x=&4fZ!|Y&!$a{$!#8^P_!#8^/_!yl&xO!#8a2_!#8a-y!#8a0y!#8a<fO2S5z!y<+!s5${Q1Sfa!#8aKZ!#8a']!#8a:!y9$|f_!#8a4d!#8a1]!#8a'bQ5|!#8a8Y!#8al1sf\fcf`f_fa!#61-\fXQ1ufW!#613W!#61/oO2S5}!#61%]fY!xV&X!#GsCh!#6-+_!#6--~O2f]!#6-+`!#6-$60O2fXQ5o!#Gs-X!xo-!sC%!#R{$!sG%5o!#6<4`Q1Sfc!#6<0!s:&!#6<7`!#6<9c!#6<6d!#6<$!#BD-!sO'!#6<0_O2S61Q!#7M1!#Gs2x!#65-eO2S62!#65$6!tt'!#65$x!#65-_O!#651[f\!#65-!#l_&\!xQ%dQ60!#65/v!#65&~!{w+!tI$4!#658[O2Q62!#651i!#650!%9]1!#65,!t$$5!s5+[O!#65,Z!#65Mi!#658u!#656eO2O2S66Q2]fj!#65/63!yS'!#65-64!#65865!uK/2aQ66!#653}!#65Kk!#65/[!x=&4f[!|]&ZO2S67O2S68!#6;Q`!#6;/`!#Gs8`!#68,69!#68/69!#68<gO2S6:!y?+!s5$;!#@-%!#68I[!#68'^!#68:!y<$<!$#}$!#680e!#681^!#68'cQ6<!#688Z!#68fQ1!#Gq3a!#Gq'WO1O2S6=!#GqEa!#Gq'W!#Gq%6!sZ$SQ!se&!wn/30Q6=!#KD$>O2S6?!#{n$!#3\$6?!#Gq3\fU!#Gq,\fUQ6>fe!#Gq2sf^fefbfafc!#8L-_f[Q1u!}<$!#8L0Z!#8L-!zQ%@!#8L%`f\!zm&[O2S6A!#8OAk!#8O+b!#8O,6BO2f`!#8O+c!#8O%CO2f[Q67!#GW%_!v7&68fg!u|,7!#8A4cQ1Sff!#8A0!s:&!#8A7c!#8A9f!#8A6g!#8A$f!wn-!sO'!#8A0b!t42b!#GW6b!#@i$6!%eV/hO2S6E!#8H%!%ym&9!uq$!%eV/!#y/+!xn&^f_!#8H-!#4l&\!xM%gQ6C!#8H-59!#8H%6!$xQ+!tI$G!#8H8^O2Q6E!#8H1l!#8H0mO!#8H:!t$$H!s5+^O!#8H,]!#8HMl!#8H758!#8H6h!|o%IQ2]fm!#8H0F!yZ'!#8H/G!#8H9!$sG-Q2aQ6I!#8H26@!#8HKn!#8H/^!x=&4f^!|Y&!$ZY$!#8BPc!#8B/c!yl&JO!#8E2c!#8E-!%P2/Q6K!#8E<jO2S6L!y<+!s5$MQ1Sfe!#8EK^!#8E'a!#8E:!y9$Nfc!#8E4h!#8E1a!#8E'fQ6N!#8E8]!#8Ej!#5u$`f\Q1uf[!#5u3[!#5u/AO2S6O!#5u%af]!xB&\!#GCCl!#5r+c!#5r-PO2fa!#5r+d!#5r%QO2f\Q6A!#GC-\!x[-!sC%!#R/$!sG%6A!#6$4dQ1Sfg!#6$0!s:&!#6$7d!#6$9g!#6$6h!#6$$g!td/g!#6$6cO2S6RQ!#791!#6'16J!#5y-iO2S6S!#5y%!$w4&!#5y$J!#5y-cO!#5y1_f`!#5y-!#kO&\!xQ%hQ6Q!#5y/H!#5y&!%6$+!tI$U!#5y8_O2Q6S!#5y1m!#5y0nO!#5y:!t$$V!s5+_O!#5y,^!#5yMm!#5y8G!#5y6iO2O2S6WQ2]fn!#5y0T!yS'!#5y/U!#5y9!$kN-Q2aQ6W!#5y3O!#5yKo!#5y/_!x=&4f_!|]&^O2S6XO2S6Y!#6#Qd!#6#/d!#GC8d!#5|-Z!#5|0Z!#5|<kO2S6[!y?+!s5$\!#?r%!#5|I_!#5|'b!#5|:!y<$]!#~Q$!#5|0i!#5|1b!#5|'gQ6]!#5|8^!#5|dQ1!#GA3e!#GA'[!#GA$^!#GAEe!#GA'[!#GA&!xh$SQ!se&!wl/30Q6^!#Jj$>O2S6`!#z@$!#3Z$6`!#GA3`fY!#GA,`fYQ6_fi!#GA2tQ1Zfbf^Q1uf]!#883^!#88/!z=$a!#88%df`!zY&_O2S6b!#8;Ao!#8;+f!#8;-cO2fd!#8;+g!#8;%dO2f_Q6!$TX%!#VF$1FQ6Yfk!uj,X!#8,4gQ1Sfj!#8,0!s:&!#8,7g!#8,9j!#8,6k!#8,$j!w\-!sO'!#8,0f!t42f!#G/6f!#@A%e!#84-lO2S6f!#84%!#C6&!#84$e!#84-!#wc+!x\&bfc!#84-!#Z>&\!s3$fkQ6d!#84/Z!#84&c!}s+!tI$h!#848bO2Q6f!#841p!#840qO!#84:!t$$i!s5+bO!#84,a!#84Mp!#848Y!#846l!|]%jQ2]fq!#840g!yZ'!#84/h!#849i!uK/2aQ6j!#843a!#84Kr!#84/b!x=&4fb!|Y&!$VF$!#8-P!#xf/fg!yl&kO!#812g!#81-l!#810l!#81<nO2S6m!y<+!s5$nQ1Sfi!#81Kb!#81'e!#81:!y9$ofg!#814l!#811e!#81'jQ6o!#818a!#81h!#5]'_!#5]/bO2S6p!#5]%efa!x&&`!#FoCp!#5Z+g!#5Z-qO2fe!#5Z+h!#5Z%rO2f`Q6b!#Fo-`!xC-!sC%!#QG$!sG%6b!#5h4hQ1Sfk!#5h0!s:&!#5h7h!#5h9k!#5h6l!#5h$k!td/k!#5h6gO2S6sQ!#6y1!#Fo2k!#5a-!zf$t!#5a%u!uL+!sN%!#5a,gO!#5a1cfd!#5a-!#jK&\!#:T$lQ6r!#5a/i!#5a&!&aB+!tI$v!#5a8cO2Q6t!#5a1q!#5a0rO!#5a:!t$$w!s5+cO!#5a,b!#5aMq!#5a8h!#5a6mO2O2S6xQ2]fr!#5a0u!yS'!#5a/v!#5a9w!uK/2aQ6x!#5a3p!#5aKs!#5a/c!x=&4fc!|]&!|t$yO2S6z!#5gQh!#5g/h!#Fo8h!#5d-{!#5d0{!#5d<oO2S6|!y?+!s5$}!#?Z%!#5dIc!#5d'f!#5d:!tc$~!#}1$!#5d0m!#5d1f!#5d'kQ6~!#5d8b!#5dbQ1!#Fm3i!#Fm'_O1O2S70!#FmEi!#Fm'_!#Fm%71O2Q1SQ!se&!wj/30Q70!#J<$>O2S72!#xv$!#3X$72!#Fm3df]!#Fm,df]Q71fm!#Fm2!#7x&a!#7x/yO2S73!#7x%hfd!zA&cO2S74!#7{As!#7{+j!#7{,75O2fh!#7{+k!#7{$76O2fcQ6y!#FW%R!ug&6zfo!uT+6y!#7m4kQ1Sfn!#7m0!s:&!#7m7k!#7m9n!#7m6o!#7m$n!wF-!sO'!#7m0j!t42j!#FW6j!#?i$77!#7t-pO2S78!#7t$79!uS+1FQ77!#7t-!#vG+!xF&ffg!#7t-!#YR&\!s3$foQ7!%f[/5{!#7t%75!}[+!tI$:!#7t8fO2Q78!#7t1t!#7t0uO!#7t:!t$$;!s5+fO!#7t,e!#7tMt!#7t8z!#7t6p!|G%<Q2]fu!#7t/79!yZ'!#7t-7:!#7t87;!uK/2aQ7<!#7t273!#7tKv!#7t/f!x=&4ff!|Y&eO2S7=O!#FZR!&6]/fk!yo&!#3012jfk!#7t,7?!#7t/7?!#7t<rO2S7@!y?+!s5$AQ1Sfm!#7tKf!#7t'i!#7t:!y<$Bfk!#7t4p!#7t1i!#7t'nQ7B!#7t8e!#7tf!#5N$74O2S7C!#5N%ife!ws&d!#FHCt!#5K+k!#5K-DO2fi!#5K+l!#5K%EO2fdQ74!#FH-d!x1-!sC%!#P`$!sG%74!#5Y4lQ1Sfo!#5Y0!s:&!#5Y7l!#5Y9o!#5Y6p!#5Y$o!td/o!#5Y6kO2S7FQ!#6j1!#5\17!&o4/qO2S7G!#5R%!',=&!#5R$!&o4/!#Nr+!#5R%gfh!#5R-!#iP&\!#:E$pQ7E!#5R-6;!#5R&D!{9+!tI$I!#5R8gO2Q7G!#5R1u!#5R0vO!#5R:!t$$J!s5+gO!#5R,f!#5RMu!#5R76:!#5R6qO2O2S7KQ2]fv!#5R0H!yS'!#5R/I!#5R9!&tj-Q2aQ7K!#5R3C!#5RKw!#5R/g!x=&4fg!|]&fO2S7LO2S7M!#5UQ!#TT/fl!#FH8l!#5R-N!#5R0N!#5R<sO2S7!$e7+!s5$P!#?K%!#5RIg!#5R'j!#5R:!y<$Q!#{z$!#5R0q!#5R1j!#5R'oQ7Q!#5R8f!#5R`Q1!#FF3m!#FF'c!#FF$R!#FFEm!#FF'c!#FF&SO!#FF$R!#FF7R!#Ik$>O2S7T!#we$!#3V$7T!#FF3hfa!#FF,hfaQ7Sfq!#FF2!#7f$=O2!#7c%kfgQ7L!#7\Aw!#7\+n!#7\-UO2fl!#7\+o!#7\%VO2!s|%!#F%$s!uJ&7Mfs!u7,L!#7N4oQ1Sfr!#7N0!s:&!#7N7o!#7N9r!#7N6s!#7N$r!w%-!sO'!#7N0nO2S7W!sw0n!#F+6n!#?;%X!#7X-tO2S7Y!#7X%!$p?&!#7X$X!#7X-!#u0+!x+&jfk!#7X-!#Xg&\!wj%sQ7V!#7X/M!#7X&U!}?+!tI$[!#7X8jO2Q7Y!#7X1x!#7X0yO!#7X:!t$$\!s5+jO!#7X,i!#7XMx!#7X8L!#7X6t!|,%]Q2]fy!#7X0Z!y]'!#7X/[!#7X9!#~$-Q2aQ7]!#7X2!{z&!tU$!#7`Iz!#7`/j!xE&4fj!#7`%iO2S7!t[$!#7]Oo!#7]/o!yw&_O!#7`2o!#7`-!$?j/Q7`!#7`<vO2S7a!yG+!s5$bQ1Sfq!#7`Kj!#7`'m!#7`:!yD$cfo!#7`4t!#7`1m!#7`'rQ7c!#7`8i!#7`c!#5#6x!#5#+o!#5#-dO2fm!#5#+p!#5#%e!#TA$!xI$gO2S7f!#Eg-!&]7-fhQ7fO!#Op$!sG%7f!#5?4pQ1Sfs!#5?0!s:&!#5?7p!#5?9s!#5?6t!#5?$s!td/s!#5?6o!t42o!#Ed4_!#52-uO2S7g!#52%!$$~&!#52$_!#52-oO!#521kfl!#52-!#hE&\!s3$ftQ7e!#52/\!#52&d!zi+!tI$i!#528kO2Q7g!#521y!#520zO!#52:!t$$j!s5+kO!#52,j!#52My!#528[!#526uO2O2S7kQ2]fz!#520h!yP'!#52/i!#529!#yG-Q2aQ7k!#529f!#52M{!#52/k!xE&4fk!{g&jO2S7lO2S7m!#55Qp!#55/p!#El8p!#52-!'Mu07n!#52<wO2S7!&W^+!s5$p!#?6%!}z$q!#55Fk!#55'n!#55:!yG$r!#zb$!#550u!#551n!#55'sQ7r!#558j!#55^Q1!#Em3q!#Em'g!#Em$s!#EmEq!#Em'g!#Em&!zD$SQ!se&!wi/30Q7s!#I8$>O2S7u!#vK$!z&%7u!#Em3lfe!#Em,lfeQ7tfu!#Em0!#7I6z!#7I+q!#7I+O2fo!u2&7qO2fjQ7^!#72$!#Sa$1FQ7mfw!t_,l!#6|4sQ1Sfv!#6|0!s:&!#6|7s!#6|9v!#6|6w!#6|$!$fu-!sO'!#6|0r!t42r!#E:6r!#>A%v!#7--xO2S7w!#7-%x!uS+1FQ7v!#7--!#sS+!wQ&nfo!#7--!w}'\!s3$fw!#:3%!'tW%!#75'n!#75%!wU+r!wU,!|~+!tb$y!#7G8nO2Q7w!#7G1|!#7G0}O!#7G:!t$$z!s5+nO!#7G,m!#7GM|!#7G8m!#7G6x!{k%{Q2]f}!#7G0x!ys'!#7G/y!#7G9z!uK/2aQ7{!#7G9l!#7GM~!#7G/n!x^&4fn!#7G%!$P#$!#7APs!#7A/s!z5&|O!#7D2s!#7D-}!#7D0}!#7D<zO2S7!$c{+zO2S80Q1Sfu!#EPKn!#7A'q!#7A:xO2S81fs!#7A4x!#7A1q!#7A'vQ81!#7A8m!#7Ab!~F%l!v`-fl!wi&kO2S82O!#NB$!sQ%82!#4X4tQ1Sfw!#4X0!s:&!#4X7t!#4X9w!#4X6x!#4X$!#}2-!sO'!#4X0s!t42s!#DV4|!#4N-yO2S83!#4N$84!uI+!sN%!#4N,sO!#4N1ofp!#4N-!#fS&\!s3$fxQ1Sft!#4N4}!#4N2s!#4N5!tb$5!#4N8oO2Q83!#4N1}!#4N0~O!#4N:!t$$6!s5+oO!#4N,n!#4NM}!#4N8|!#4N6yO2O2S87Q2]!~l$!tj,84!yi'!#4N-85!#4N886!uK/2aQ87!#4N882!#4NLp+01@!#4Q/o!xa&4fo!{f&nO2S88O2S89!#4WQ!%x4/ft!#Dr8t!#4T,8:!#4T/8:!#4T<{O2S8;!yJ+!s5$<!#>k%!#4TIo!#4T'r!#4T:!yG$=!#xz$!#4T0y!#4T1r!#4T'wQ8=!#4T8n!#4T\Q1!#Dm3u!#Dm'kO1O2S8>!#DmEu!#Dm'k!#Dm%8?O2Q1SQ!se&!wd/30Q8>!#H6$>O2S8@!#t^$!z$%8@!#Dm3pfi!#Dm,pfiQ8?fy!#c\1!#`=$1FQ89f{!st,8!#6P4wQ1Sfz!#6P0!s:&!#6P7w!#6P9z!#6P6{!#6P$!#>3-!sO'!#6P0v!t42v!#D&6v!#<s$8A!#6Z-|O2S8B!#6Z%C!uS+1FQ8A!#6Z-!#q5+!vf&rfs!#6Z-!#Ut&\!s3$f{!#9_%!#6Z17A!#6Z2v!#6Z5!tb$D!#6Z8rO2Q8B!#6Z0p+01A!#6]/p+01BO!#6`:!t-$E!s5+rO!#6`,q!#6`L!tE%!#6c67@!#6c6|!{1%FQ2]!tn%!#6f/C!z#'!#6f/D!#6f9E!uQ/2aQ8F!#6f98!#6fPC!#6f/r!xm&4fr!#6f%!#uN$8G!#6cQw!#6c/w!zG&HO!#6f2w!#6f-I!#6f0I!#6f<~O2S8J!yV+!s5$KQ1Sfy!#6fKr!#6f'u!#6f:!yM$Lfw!#6f4|!#6f1u!#6f'zQ8L!#6f8q!#6f`!w]%p!w]&oO2S8MO!#Lt$!xk%8M!#4[4xQ1Sf{!#4[0!s:&!#4[7x!#4[9{!#4[6|!#4[${!tn/{!#4[6w!t42w!#4[38H!#4Q-}O2S8N!#4Q%!'C/&!#4Q$H!#4Q-wO!#4Q1sft!#4Q-!#dq&\!s3$f|Q1Sfx!#4Q4P!#4Q2w!#4Q5!tb$P!#4Q8sO2Q8N!#4Q4B!#4Q3CO!#4Q:!t-$Q!s5+sO!#4Q,r!#4QPB!#4Q8O!#4Q6}O!~=$R!#4Q%C!#4Q0O!yu'!#4Q/P!#4Q9Q!uQ/2aQ8R!#4Q9M!#4QPD!#4Q/s!xm&4fs!{r&rO2S8SO!#QgRx!#4Q/x!#D68x!#4N-!&>P/Q8T!#4N;!#F?$2S8!#vZ'!s8+V!#>}%!#4TIs!#4T'v!#4T:!yP$W!#w2$!#4T0}!#4T1v!#4T'{Q8W!#4T8r!#4TZQ1!#D:3y!#D:'o!#D:$X!#D:Ey!#D:'o!#D:&YO!#D:$X!#D:7X!#GY$>O2S8Z!#rd$!z%%8Z!#D:3tfm!#D:,tfmQ8Yf}!$$p2FQ8Gf~!sn,S!#6W4{Q1Sf~!#6W0!s:&!#6W7{!#6W9~!#6W5!yB$!#6Z$~!uc-!sR'!#6Z0z!t72z!#D76z!#<n%[!#6d,!#Az%S8\!#6g%]!uY+1FQ8[!#6g-!#oc+!vf&vfw!#6g-!#UX&\!s3$!u6%!#9o$!#6j2b!#6j2z!#6j4!th+^!#6m8vO2Q8\!#6m4E!#6m3FO!#6m9!t1+_!#6p'vO!#6p,u!#6pPE!#6p8a!#6p5!tH&O2S8`!#6s%F!#6s0]!#32%Q!#6v2^!#6v9!s4-!#6v$`!#6v9S!#6vPG!#6v/v!x|&4fv!#6v%uO2S8a!#6vS!$WX/f{!zY&!&/>12jf{!#6y-!%/Y/Q8c!#6y?CO2S8d!ye/!s8$eQ1Sf}!#6yKv!#6y'y!#6y9!y\+ff{!#6|3!xW'!#7#-y!#7#'~Q8f!#7#8u!#7#^1y!wb&sO2S8!+5t5|Q1S!}V&!#4i-!s=,!#4l7|!#4l8!sX&!#4o7AQ2@O2!{1-!#51-!#4u4{!t@2{!#DQ4b!#4k1BO2S8h!#4k%i!u^+!sQ%!#4k,{O!#4k1wfx!#4k-!#do&\!s3$!u2%1Sf|!#4k4p!#4k2{!#4k8!th$j!#4k8wO2Q8h!#4k4F!#4k3!'|_+!#4k5!t1$k!#4k'wO!#4k,v!#4kPF!#4k8o!#4k9BO2O2S8l!#4k%G!#4k0i!{]&Q!#4k2j!#4k9k!uZ/2aQ8l!#4k9g!#4kPH!#4k/w!x|&4fw!|/&vO2S8m!#4kS!'QK/f|!#Dc8|!#4h-!$#g08n!#4h?DO2S8o!yb/!s8$p!#?T%!#4hIw!#4h'z!#4h=!yY$q!#vE$!#4h3B!#4h1z!#4h&!}x%8q!#4k8v!#4kXQ1!#Dj3}!#Dj's!#Dj$r!#DjE}!#Dj's!#Dj&sO!#Dj$r!#Dj7r!#H/$>O2S8t!#q~$!z0%8t!#Dj3xfq!#Dj,xfqQ8s!vI%!$F_38a!#6x3!vV%!#6d$C!#6{/!s@1!#6~6!sH%!#7%;C!#7%9D!#7%'C!un-!sX-!#7%0~!tC1f~!#Dx6~!#=E%u!#731EO2S8v!#73%!#UF&!#73$u!#73-!#ol+!vt&zf{!#73-!#VK&\!s3$!u<%!#:P'!#76180!#762~!#768!tk$x!#768zO2Q8v!#764I!#763!%H-1!#760!t1$y!#76'zO!#76,y!#76PI!#768~!#769E!{N%z!#76%J!#760w!va$!sr,!#76'x!#769y!uZ/2aQ8z!#769m!#76PK!#76/z!y#&4fz!#76%!$Ir$!#73O!y+$!#6\-!y=%!z_%{!wt12j!sC&!#7?+!'b>08|!#7??GO2S8}!yk/!s8$~!z[&B!#7BKz!#7B'}!#7B=EO2S90p!#At%!#7E4E!#7E1}!#7E-CQ90!#7E8y!#7E]!#4v,A!ul&D!#4v3!s@,!#4v:A!#4v<D!#4v9E!#4v'DO!#4v0D!#4v5p!#MT,!#6>0!#E#2{!#4r1FO2S9!&e[%9!um,!sQ%!#4r+!t/&O!#4u/{f|!#4u-!#el&\!s3$!u;%!v8%A!#4u4<!#4u1!t}%!#4x7!tq$3!#4x8{O2Q91!#4x4J!#4x3!'qe+!#4x5!t1$!&f4+!|V$!#4x&z!#4xPJ!#4x78;!#4x9FO2O2S95!#4x%K!#4x/9!#U9'!#4x193!#4x89!&f@295!#4x8!#4-$!#gr$!#5#ML!#5#/{!y4&4f{!sw&zO2S96!#5&VA!#5&2A!#E=7!s@&!#5#'9!&f[097!#5#?!{K$8!yr/!s8$9!#@1+!#5#I{!#5#'~!#5#=!yl$:p!#J;%!#5#4F!#5#1~!#5#-DQ9!&fp9z!#5#VQ1!#ED2p+01B!#EG'wO1O2S9;!#EGD!s^%!#EJ&w!#EJ%9<O2Q1SQ!sh&!w|/30Q9;!#Hn$>O2S9=!#s4$!zJ%9=!#EJ3|fu!#EJ,|fuQ9<!vM%!#EJ0!#7D-C!tg&F!#7D3!s@,!#7D:D!#7D<G!#7D9H!#7D'!,'L-!sX-!#7D3C!tF5C!#EB5!s>&DO2S9>!#7Q1IO2S9!&f?%9!&f?/9>!#7Q1!,#W3~p+01!,#Z-p!#WK,\!s6'!uQ%!#;-'!#7Z2K!#7Z5C!#7Z8!tz$!&fp9~O2Q9?!#7Z4M!#7Z3!,#[3!#7Z-!t1$!&fy+~O!#7Z,}!#7ZP!,#M7Q8J!#7Z9!,#B$9C!#7Z%!,#@09!vd%!sr,!#7Z'A!#7Z9!&g,29C!#7Z8!#6W$!#7SL!+~o0~!y6&4f~!#7S%!$Is$!#7PSD!#7P2!+~\$S9DO!#7S5D!#7S-!+eC09E!#7S?KO2S9F!yk/!s8$G!~H,!#7SI~!#7S&p!#5H$!#7V;!yh$Hp!#BR%!#7V4I!#7V0!su$!#7Y-GQ9!+e^9}!#7Ybp!#DA$!#4V:H!#4V9I!#4V'!%r>-!sX-!#4V3D!tF5D!#4V39D!#4I1JO2S9I!#4I%!+IN&!#4I$D!#4I1!y<,g!se+!|A$A!#4L1!th'!#4L&A!uG%!xl%E!#4L4V!#4L5D!#4L8!t}$K!#4L7p!#5n%9I!#4O4N!#4O3!'gJ+!#4O5!t4$L!s8/@O!#4R,~!#4RPN!#4R8U!#4R9JO2O2S9M!#4R%O!#4R0Jp!#UD%!#4R2K!#4R9!'Fo-Q2aQ9M!#E->!#Q>$!#4YMP!#4Y-!wI'!zj+!+|2&~O2S9N!#4bVE!#4b2E!#E4;E!#4_-!'yT/Q9O!#4_?LO2S9P!y~/!s8$Q!zq&G!#4_J!uv'!#4b'C!#4b=!y{$Rp!#xX&!#4b3J!#4b4C!#4b-HQ9R!#4b8~!#4bTQ1!#E;6F!#E;'{!#E;$S!#E;HF!#E;'{!#E;&TO!#E;$S!#E;7S!#Hf$>O2S9U!#sr$!zW%9U!#E;2p+01Afy!#E>+!s7&Q9!vT&!#EA1!#DB0!#7,:K!#7,9L!#7,'K!u&-!sX-!#7,3G!vk1!tF&!#D]7!+{/%9V!#7:1MO2S9W!#7:%!'K1&!#7:$V!#7:1!+ne2p+0!#Gc$D!#7:1!#W2&!#7:&D!uT%!wv%H!#7:4e!#7:5G!#7:8!t}$Y!#7:;CO2Q9W!#7:4Q!#7:3!+o>;!t4+Z!s8/!+oD-p!$EG&!#7=L!+oJ88d!#7=9!+oD$9[!#7=%!+oG09X!vm$!sr,!#7='Y!#7=9!'B=-Q2aQ9[!#Di9N!#76PS!#762CO!#76,!+o[%p!#uo&!#76TH!#762!+o^$S9\O!#795!+od-9]!#790]!#79?OO2S9^!y}/!s8$_!zp&J!#79NC!#79-F!#79=!yz$`p!#BS%!#794M!#794F!#79-KQ9`!#797!w7%!#7<_p!#4<$!#4T7M!#4T'!#>+-!sX-!#4T3H!t'5H!#D[4\!#4G1NO2S9a!#4G%bO!#4G-\!#4G1!$Lj+!#4G+Dp+01E!#4G1!$OP&!#4G&E!uG%!xU%I!#4G4p!#4G5H!#4G8!t}$c!#4G;DO2Q9a!#4G4R!#4G3!'^`'!#4G6!t4$d!s8/DO!#4G0C!#4GPR!#4G8!$$p:NO2O2S9e!#4G%S!#4G0bp!#TN%!#4G2c!#4G9!%OT-Q2aQ9e!#D^=p!#h''!#4QMT!#4Q2DO!#4Q,D!t$,CO2S9f!#4TVI!#4T2I!#Dd;I!#4Q-!&q009g!#4Q?PO2S9h!z//!s8$i!zz&K!#4QND!#4Q-G!#4Q=!z+$!u/%!#4Q7N!#4Q4G!#4Q-LQ9j!#4Q;C!#4QRQ1!#De6J!#De&p!y5$1O2S9k!#DhHJ!#Dh&!sa+O2S9!&qG%9!&qG79kp!#HE&>O2S9m!#sV$!zg%9m!#Dn6Ef}!#Dn0Ef}Q9l!v^%!#Dn<N!#6}9P!#6}'!+bu-!s6$!#6}9K!vY1!s9$!#DS9!+oE%9n!#721QO2S9o!#72%!%SX&!#72$n!#721!+c62p+01Gp+01H!#721!+c?-!s6$!uT%!wa%L!#724~!#725K!#728!t}$q!#72;GO2Q9o!#724U!#723!+cg;!t4+r!s8/!+cm-p!#=F$!#72N!+cs88}!#729!+cm$9s!#72%!+cp09p!vm$!sr,!#72'q!#729!%MR-Q2aQ9s!#DS9f!#7$PW!#7$2!+d%'!s3$!#7$+!+ya%!#6}RL!#6}2!+d/$S9tO!#7$5!+d5-9u!#7$0u!#7$?SO2S9v!y}/!s8$w!zp&N!#7$NG!#7$-J!#7$=!yz$xp!#BK%!#7$4Q!#7$4J!#7$-OQ9x!#7$;F!#7$V!x$+Q!#47'P!s@2P!#479!#Ky&!#E;0!#D62t!#4&1RO2S9y!#4&%!$TA&!#4&$t!#4&1LO!#4&4Hp+01I!#4&1!#]j%!#4&'I!uG%!x8%M!#4&399!#4&5L!#4&8!t}${!#4&;HO2Q9y!#4&4V!#4&3!'@\1!#4&0!t4$|!s8/HO!#4&0G!#4&PV!#4&798!#4&9RO2O2S9}!#4&%W!#4&0!zF$QO!#4&4{!#4&9|O!#4&1}!#D6A!#gE$!#44MX!#442HO!#44,H!t$,GO2S9~!#47VM!#472M!#D6;M!#44,:0!#44/:0!#44?TO2S:1!z//!s8$2!zz&O!#44NH!#44-K!#44=RO2S:3p!#v{&!#443R!#444K!#44-PQ:3!#44;G!#44PQ1!#D46N!#D4-DO1O2S:4!#D4HN!#D4-D!#D4%:5O2Q1SQ!sk&!x0/30Q:!#J[$O!#D4%:6!#r0$!ze%:6!#D46Ip+01B!#D70!s:%Q:5!vb%!$dX3!y\%S!#6f'!+jD-!s@&!#6f7O!vD1!s9$!#Cw9!+cP%:7!#6s1UO2S:!&&v%:!&&v/:7!#6s1!+Wg2p+01Kp+01L!#6s1!+Wp-!s6$p+01T!wL&P!#6s4G!#6s5O!#6s8!t}$:!#6s;KO2Q:8!#6s4Y!#6s3!+XI;!t4+;!s8/!+XO-p!$DP&!#6sL!+XU89F!#6s9!+XX$:<!#6s%!+X[0:9!vm$!sr,!#6s&:!&'p9:!&'p2:<!#Cw9~!#6iP[!#6i2!yE'!#K%%!#6i'!+ml%!#6fRP!#6f2!+Xr$S:=O!#6i5!+Xx-:>!#6i0>!#6i?WO2S:?!y}/!s8$!$P^&R!#6iNK!#6i-N!#6i=!yz$Ap!#B4%!#6i4U!#6i4N!#6i-SQ:A!#6i;J!#6iT!w~+T!#3s9!#K%&!#3s,P!#3s3:=!#3f1VO2S:!%5@%:!$4c&!#3f$=!#3f1PO!#3f4Lp+01M!#3f1!#\g%!#3f'M!vN$!wt&Q!#3f4Q!#3f5P!#3f8!t}$D!#3f;LO2Q:!%5^5Z!#3f3[O!#3f=!t4$E!s8/LO!#3f0K!#3fPZ!#3f8P!#3f9VO2O2S:!%5j&[!#3f0!}i$UO!#3f4!%5m9:!%5m2:F!#C[A!#fE$!#3pM\!#3p2LO!#3p,L!t$,KO2S:G!#3sVQ!#3s2Q!#C[;Q!#3p-!#ny/Q:H!#3p?XO2S:I!z//!s8$J!zz&S!#3pNL!#3p-O!#3p=!z+$Kp!#us&!#3p3V!#3p4O!#3p-TQ:K!#3p;K!#3pNQ1!#CY6R!#CY-H!#CY$L!#CYHR!#CY-H!#CY&!~~$SQ!sk&!x-/30Q:Lp!#G8&>O2S:N!#pl$!zc%:N!#CY6Mp+01F!#CY0!s:%Q:!s-$V!#CY:V!#6J9S!v&1!s9$!#C?9!+Ww%:O!#6W1YO2S:P!#6W%!#NA&!#6W$O!#6W1!#n#+!uJ,Op+01P!#6W1!+Mu-!s6$p+01X!w2&T!#6W4_!#6W5S!#6W8!t}$R!#6W;OO2Q:P!#6W4]!#6W3!+NN;!t4+!s80!+NT-p!$B;&!#6WL!+NZ89^!#6W9!+N]$:T!#6W%!+N`0:Q!vm$!sr,!#6W'R!#6W9!+zN-Q2aQ:T!#6W8!#5H$!#6ML_!#6M2!+Nq'!s3$!#6M+!$GW$!#6JST!#6J2!+Nw$S:!,];1!#6M$!+N}-:!,nK0:V!#6M?[O2S:W!y}/!s8$!zp'V!#6MNO!#6M-R!#6M=!yz$Yp!#HR%!#6M4Y!#6M4R!#6M-WQ:Y!#6M;N!#6MR!#3Y'!#J/&!#3Y,T!#B}4U!#3L1ZO2S:Z!#3L%!+By&!#3L$U!#3L1TO!#3L4Pp+01Q!#3L1!%?i&!#3L&!{]$Y!wZ&U!#3L4i!#3L5T!#3L8!t}$\!#3L;PO2Q:Z!#3L4^!#3L3!&0[1!#3L0!t4$]!s8/PO!#3L0O!#3LP^!#3L8h!#3L9ZO2O2S:^!#3L%_!#3L0[p!#R/%!#3L2\!#3L9]O!#3L1^!#B}A!#e4$!#3VM`!#3V2PO!#3V,P!t$,OO2S:_!#3YVU!#3Y2U!#B};U!#3V-!&5m0:`!#3V?\O2S:a!z//!s8$b!zz&W!#3VNP!#3V-S!#3V=!z+$cp!#tE&!#3V3Z!#3V4S!#3V-XQ:c!#3V;O!#3VLQ1!#B{6V!#B{-L!#B{$d!#B{HV!#B{-L!#B{&eO!#B{$d!#B{7dp!#FX&>O2S:f!#o<$!za%:f!#B{6Qp+01J!#B{0!s:%Q:!z[$Z!#B{2!#60&!+V$1p!xP$!#Bc8!+O@%:g!#6=1]O2S:!%5U%:!%5U/:g!#6=1!#lT+!u2,!#B6$!#6=1!+FN-!s6$p+01\!vr&X!#6=4w!#6=5W!#6=8!t}$j!#6=;SO2Q:!%5m5a!#6=3!+G#;!t4+k!s8/!+G,-p!$@5&!#6=L!+G389v!#6=9!+G6$:!%5s&!+G90:i!vm$O!#6=4!%5s9:!%5s2:!%5s9!#5-$!#63Lc!#632!+GJ'!s3$!#63+!$EW$!#60SX!#602!+GP$S:!'P@1!#63$!+GV-:!%6,0:!%6,@_O2S:!%6,/!s8$p!zp&Z!#63NS!#63-V!#63=!yz$qp!#Gv%!#634]!#634V!#63-[Q:q!#63;R!#63X!ve&!#BQ2m!#3:1^O2S:r!#3:%!%}'&!#3:$m!#3:1XO!#3:4!s'$U!#3:1!+<v&!#3:&U!uz$!wH&Y!#3:3:2!#3:5X!#3:8!t}$t!#3:;TO2Q:r!#3:4b!#3:3!'J7+!#3:5!t4$u!s8/TO!#3:0S!#3:Pb!#3:7:1!#3:9^O2O2S:v!#3:%c!#3:0sp!#QA%!#3:2t!#3:9uO!#3:1v!#BQA!#d&$!#3DMd!#3D2TO!#3D,T!t$,SO2S:w!#3GVY!#3G2Y!#BQ;Y!#3D-!%`b/Q:x!#3D?`O2S:y!z//!s8$z!zz&[!#3DNT!#3D-W!#3D=!z+${p!#rw&!#3D3^!#3D4W!#3D-\Q:{!#3D;S!#3DJQ1!#BO6Z!#BO-P!#BO$|!#BOHZ!#BO-P!#BO&}O!#BO$|!#BO7|p!#F&&>O2S:~!#ml$!z_%:~!#BO6Up+01N!#BO0!s:%Q:}!v\%!$@;<Z!#B?9!+Hh%;0!#6'1aO2S;!%2m%;!vR'9Q1FQ;0!#6'1!+@12p+01Wp+01X!#6'1!+@:-!s6$p+01`!vb&\!#6'4@!#6'5[!#6'8!t}$3!#6';WO2Q;!%2|5e!#6'3!+@k;!t4+4!s8/WO!#6'0V!#6'P!+@w8:?!#6'9!+@z$;!%3&&!+@}0;!uH$!+A$5;!%3&9;!%3&2;!%3&9!#4t$!#5yLg!#5y2!+A6'!s3$!#5y+!$CC$!#5vS\!#5v2!+A<$S;!+r^3!sC&!#5y';!%3+0;!%3+@cO2S;!%3+/!s8$!%3+&^!#5yNW!#5y-Z!#5y=!yz$:p!#GR%!#5y4a!#5y4Z!#5y-_Q;:!#5y;V!#5yN1FQ;6!~u2bO2S;!,qa%;!,qa/;6!~u2!$a8+!~u,!~P$Y!~u2Y!~u2Y!u]$!w'&]!~u5J!~u6\!~u9!t}$=!~u<XO2Q;;!~u5f!~u4!'EB+!~u6!t4$>!s8/XO!~u1W!~uQf!~u9I!~u:bO!~u$?!~u&g!~u1<p!#PX%!~u3!,rI9;>!~u3?!#AzA!#c#$!#3#Mh!#3#2X!#3#-X!t$,WO2S;@!#3&V]!#3&2]!#Az;]!#3#-!,rp0;A!#3#?dO2S;B!z//!s8$!%9`&_!#3#NX!#3#-[!#3#=!z+$Dp!#qZ&!#3#3b!#3#4[!#3#-`Q;D!#3#;W!#3#HQ1!#Ax6^!#Ax-TO1O2S;E!#AxH^!#Ax-T!#Ax%;FO2Q1SQ!sk&!x$/30Q;Ep!#EQ&>O2S;G!#lM$!z]%;G!#Ax6Yp+01R!#Ax0!s:%Q;!v:$b!#yF:!uQ'!#5c/!x[$HQ2!$iS'!#5`$!sX%!+Bh$!#5j1!+9w2p+01[p+01\!#5j1!+:$-!s6$!t>$!vK&`!#5j4X!#5j5_!#5j8eO2S;I!#5j;[O2!s5/!sT$J!#5y4i!#5y3!+:h;!sm+K!s8/!+:n-p!$;r&!#5yL!+:t8:W!#5y9!+:w$;L!#5y%j!#5y/1SQ;J!x5$!w+$O!#6%4!'3U9;KO!#6%1L!#6%8!#4r$!#5wLk!#5w2!+;;'!s3$!#5w+!$AD$!#5tS`!#5t2!+;A$S;MO!#5w5!+;G-;!'3o0;N!#5w?gO2S;O!z</!s8$!$az&b!#5wN[!#5w-^!#5w=!z&$Qp!#G3%!#5w4e!#5w4^!#5w-cQ;Q!#5w;Z!#5wM!#AN$M!~b2`O!~b5!~=$]!~b2]!~b2!zx$e!vY&a!~b5b!~b6`!~b9fO2S;!$+C<\!~b1!sT$S!~b5j!~b4!'hK1!~b1!sm$T!s8/\O!~b1[!~bQj!~b9!&,O:fO!~b$U!~b&k!~b4S!~b+e!~b6!$+Z9;T!~b3U!#AeA!#b;$!~lNl!~l3\!~l/\!t$,[O2S;V!~oWa!~o3a!#Ae;a!~l/!,A~/Q;W!~l@hO2S;X!zF/!s8$!$$0&c!~lO\!~l/_!~l>!z4$!|N$a!~l8f!~l5_!~l/dQ;Z!~l<[!~lGQ1!#Ac6b!#Ac-X!#Ac$[!#AcHb!#Ac-X!#Ac&!y'$SQ!sk&!w~/30Q;[p!#E:&>O2S;]!#kM$!z[%;]!#Ac6!$nq%!#Ac/!s:%Q;\!vX%!#\]1!#A4,b!#A46!+Bc2!w2$p+01`!#5P1!+3q-!s6$p+01h!ut&d!#5P4!%+36c!#5P8iO2S;^!#5P;_!#5P0!sT$_!#5P4m!#5P3!+4Y;!sm+`!s8/!+4_-p!$9g&!#5PL!+4e8:!%+B:!~l$S;a!#5P%n!#5P3_!#5P'!+4v5;^!#5P9!'tB-Q2aQ;a!#A49V!#5FPo!#5F2_O!#5F,_!#5F+!$?9$!#5CSd!#5C2d!#5C;!+55-;b!#5C0b!#5C?kO2S;c!z9/!s8$!#I:&f!#5CN_!#5C-b!#5C=!z#$!#ne%!#5C6i!#5C4b!#5C-gQ;e!#5C;^!#5CJ!~=-!}p$a!~=2a!~=2a!ti$!v7&e!~=5z!~=6d!~=9jO2S;f!~=<`!~=1!sT$g!~=5n!~=4!';Z+!~=6!sm$h!s8/`O!~=1_!~=Qn!~=9y!~=:jO!~=$i!~=&o!~=4g!~=+i!~=6f!~=:!-w_2;i!#@gA!#a$$!~GM20!~G3`!~G/`!t$,_O2S;j!~JWe!~J3e!~J<e!~J/!-x-0;k!~J@lO2S;l!zF/!s8$m!{9&g!~JO`!~J/c!~J>!z4$np!#o+&!~J4j!~J5c!~J/hQ;n!~J<_!~JEQ1!#@e6f!#@e-\!#@e$o!#@eHf!#@e-\!#@e&pO!#@e$o!#@e7op!#D:&>O2S;q!#is$!zY%;q!#@e6ap+01Z!#@e0!s:%Q;p!vV%!#[J1!sb,!th$c!#4|1!+,=-!s6$p+01l!uJ&h!#4|3;!%$86g!#4|8!zH$r!#4|;c!#4|0!sT$s!#4|321!#4|222O!#4|=!sm$t!s8/!+-'-!u}$!#4|O21!#4|7;!%$G:!+-4$;u!#4|$22!#4|3s!#4|'!+-B5;r!#4|9tO!#4|1u!#@;9j!#4rP3!#4r2!st$!#4r&c!#4r+!#F|$!#4oSh!#4o2h!#4o;!+-Y-;v!#4o0v!#4o?oO2S;w!z9/oO!%$?&j!#4lNc!#4l-f!#4l=!tr$xp!#EH%!#4l4m!#4l4f!#4l-kQ;!%5M<b!#4lH!}y+e!}y2e!tP$!uv&i!}y5C!}y6h!}y9nO2S;!'B71;H!}m/!sH$z!}m52!}m43O!}m>!sm${!s8/dO!}m1c!}mQ2!}m9B!}m:nO!}m$|!}m&3!}m4z!}m+m!}m6!'B`9;{!}m3|!#?kA!#_E$!}wN4!}w3d!}w/d!t$,cO2S;}!}zWi!}z3i!}z<i!}z/~!}z1~!}z?20O2S<0!z:-20!}z+k!}zOd!}z/g!}z>nO2S<!vQ$i!}z8n!}z5g!}z/lQ<1!}z<c!}zCQ1!#?f6j!#?f-`O1O2S<2!#?fHj!#?f-`!#?f%<3!vc$Q!sk&!ww/30Q<!$0B'2>O2S<4!#ga$!zT%<4!#?f6ep+01^!#?f0!s:%Q<3!vT%!#?f1!#4T&!+4p-p+01h!xR$!u3&l!#4T4P!#4T5k!#4T72!vE$5!#?O;gO!#?O-!sT%6!#4`45!#4`3!$0_1!#4`/!sm%7!#4`-!+#2-p!$4O&!#4`L5!#4`8O!#4`82!xO&8!#4`%6!#4`2<6!#4`&!|X%!#4`0<!'Br9<7O!#4`0<8!#?O9}!#4VP7!#4V2!+#W'!s3$!#4V+!$9y$!#4SSl!#4S2l!#4S;!+#`-<!,/80<9!#4S?3O2S<:!z9/!|n%!{_$!#4SNg!#4S-j!#4S<!y|%;p!#D\%!#4S3!xt$!#4S1j!#4S-oQ<;!#4S;f!#4SF!}g+i!t>$!ud&m!}g5Y!}g6l!}g9!zx$<!}g<h!}g1!sT$=!}g56!}g47O!}g>!sm$!$4V/hO!}g1g!}gQ6!}g9X!}g:!vp$S<!$4V%!{w$!}g1=!}g+1!}g6<!}g:!$4^2<!$4^B!-Va$!}qN8!}q3h!}q/h!t$,gO2S<!$4^Wm!}t3m!}t<m!}t/!$4^0<!$4^?24O2S<!$4^-24!}t+!++k%<C!}wJh!}w/k!}w>!xb$Dp!#k<&!}w42!}w5k!}w-20Q<!$4^<g!}wAQ1!#?J6n!#?J-d!#?J$!$4VIn!#?J-d!#?J&!$4V%<!$4V7<Ep!#Bs&>O2S<G!#ez$!zU%<!$4V7ip+01b!#?J0!s:%Q<!v2$2!#?J2!#4Q&kp+023Q<!,4l/;d!#4G5o!#4G85O2S<H!#4G;k!#4G0!sT$!&;g429!#4G3:O!#4G=!sm$J!#4G-!'xV-p!$1g&!#4GL9!#4G8c!#4G9!sQ$S<K!#4G%:!#4G3I!#4G'4O!#4G4H!#4G9!+?S2<K!#4G8<!$2|P2;!#4=2kO!#4=,k!#4=+!$79$!#4:R20!#4:120!#4::20!#4:-!%ff/Q<L!#4:?7O2S<M!z9/7O!#4:%22!#?0Nk!#47-n!#47=!y|$Np!#D=%!#4745!#474n!#47-3Q<N!#47;j!#47G2PQ;m!}C520!}C96O2S<O!}C<l!}C1!sT$!%7142:!}C4;O!}C>!sm$Q!}C/lO!}C1k!}CQ:!}C9l!}C:6O!}C$!'G{%2;!}C4P!}C+5!}C6O!}C:!'H-2<R!#>dAhO!#>dQ<!}M3l!}M/l!t$,kO2S<S!}PW1!}P31!}P<1!}P/!'HJ0<!'HJ?28O2S<!'HJ-!s8%V!}S&3!}SOl!}S/o!}S>!z4$Wp!#ie&!}S46!}S5o!}S/4Q<W!}S<k!}S?Q1!#>b522!#>b-h!#>b$X!#>bG22!#>b-h!#>b&!'HU%<!'HU7<X!z0&!#>b%Z!#dL$!zS%<Z!#>b6mp+01f!#>b0!s:%Q<Y!vP%!$1U1!#4,$y!#4,52!#4,,<V!#3v;o!#3v09O2S<[!#3v4=!#3v3!ug2!#3v0!sm$\!#3v-!'qz-p!$-n&!#3vL=!#3v8w!#3v99!wf%]!#3v%>!#3v3[!#3v'8O!#3v3!|4-!so$!#4&7!+FB2<!+FB9<!'E:P2?!#3x2!'rH'!|}%!#3x'!$4L$!#3uS4!#3u24!#3u;4!#3u-^!#3u0^!#3u?;O2S<_!vg/;O!#>G&6!#3rNo!#3r,22!#3r=!z0$`p!#CT%!#3r49!#3r322!#3r-7Q<!&Bv<n!#3rI!|V,0!|e1:O2S<!&?-42>!|e4?O!|e>!sm$b!s8/0O!|e1o!|eQ>!|e8<0!|e::O!|e$c!|e&?!|e4a!|e+9!|e@!#JX$!|e7b!|e3c!#=iAl!sq%!|oM@!|o2!#b#$F!#G='!t$+oO2S<d!|rW5!|r35!|r<5!|r/!///0<e!|r@<O2S<f!vt/<!|r+7!|rN!zj%!|r'3!|r>!z=$gp!#g|&!|r4:!|r53!|r/8Q<g!|r<o!|r=Q!#=d76!#=d-l!#=d$h!#=dH6!#=d-l!#=d&i!v]$Q!sk&!wq/30Q<h!z'&!#=d%j!#ba$!zN%<j!#=d521p+01j!#=d/!s:&Q<i!vN%!#=d31CQ<=!#3@-<O2!#3=4A!#3=3!'x8;p!#=S$S<!%>B-!#zT$!#3=+!$'W$!#3=L!'xA8<:!#3=9=!v~%!%>B%2B!#3=2!ue-=O2!#3I'<O!#3I>!%s}$!#3I6kO!#3I1!%>b9!~:%!#3?LC!#3?23O!#3?,3!#3?'!$1A%!#3<S8!#3<28!#3<;8!#3<-!#bE/Q<m!#3<??O2!vd/?O!#39&:!#39N3!#39-6!#39=!z9$np!#BF%!#394=!#3946!#39-;Q<!$:o;22!#39A!|@-!'t#32!'t#;p!#=-$S<o!s8/!t8$!|@-3!|@Q!'t08<!$'?9!#4-$S<p!|@&C!|@>>!|@-=!|@@!#5'$!|@7o!|@3p!#<c@!#?]$!|JOD!|J34!|J/4!t$,3O2S<q!|MW9!|M39!|M<9!|M/r!|M1r!|M@@!|M1@!|M+;!|MO4!|M/7!|M>!zF$sp!#eT&!|M4>!|M57!|M/<Q<s!|M<3!|M;Q!#<^7:!#<^,20!#<^$t!#<^H:!#<^,!sa%O2S<u!v[$Q!sk&!wl/30Q<!|t$0O!#<^&v!#`7$!zI%<v!#<^65!#Hy$!#<^/!s:%Q<u!vL%!#<^1!#3#,D!#3#3EO!#3#=AO2S<w!s8/7O!#3#06!#3#P!'p?8<M!#3#9!'p?$<x!#3#%F!#3#=A!#3#,!'pS5!{4-!0pf%!#3#5!,Ic2<x!#<A9q!~uQG!~u3!1M]$!}w&7!~u,!$-3$!~rT<!~r3<!~r<<!~r/!-AB0<y!~r@C!~r1CO!~r'>!~rO7!~r/:!~r>!z9$!~I$<!~r8A!~r5:!~r/?Q<z!~r<6!~r?!{o7BO2S<!$@1-28O!{o17!{oQ!'kC8<!'/19!#Fw$S<!$@1&G!{o>B!{o-A!{o@!&uO%!{o6!$@I2<!$@IA!#>v$!{yOH!{y38!{y/8!t$,7O2S<!$@IV2=!{|3=!{|<=!{|/!$@I0<!$@I@D!{|1D!{|+?!{|O8!{|/;!{|>BO2S=0p!#Ja&!{|4B!{|5;!{|/@Q=0!{|<7!{|9Q!#;n7>!#;n-4O1O2S=1!#;nH>!#;n-4!#;n%=!t8$SQ=!0>m7=!#B+'2>O2S=3!#]^$!zG%=3!#;n69p+022!#;n0!s:%Q=!#GS%!$#p1!~V6DO2Q<b!~G09!~GQH!~G9_!~G:!'fT$=4!~G&J!~G>E!~G-DO!~G?!0[a%!~G5!u`-!#>F12aQ=4!#;D9!$><QK!~I3;O!~I-;!~I,!#^m%!~FS!'g122@!~F<!'g--=!#]U/Q=5!~F@G!~F1GO!~F'B!~FO;!~F/>!~F>EO2S=6p!#HY&!~F4E!~F5>!~F/CQ=6!~F<:!~F>!z_+f!z_:!'`;$=7!z_&K!z_>F!z_-E!z_@!&j|%!z_@!+7:12aQ=7!#:4A8!s}%!ziML!zi3<!zi/<!t$,;O2S=8!zlW!'`s22!'`s;2!'`s-=!$F&0=!$F&@HO2S=!$F&/H!zo+C!zoO<!zo/?!zo>FO2S=;p!#HW&!zo4F!zo5?!zo/DQ=!$F&;2;!zo7Q!#:57B!#:5-8!#:5$<!#:5HB!#:5-8!#:5&=!vW$Q!sk&!wk/30Q=<p!#=T&>O2S=>!#Zf$!zH%=>!#:56=p+026!#:50!s:%Q=!s-$!'`q3SQ<p!}A,=:O2!}2&M!}2>I!}2-!'Z#5!y0-!0D`%!}2@IO!}23!~v4!sI$!}F9=!+\IP2O!}<3?O!}<-?!}<,!#[1%!}9S!'Z\22D!}9<!'ZY-=!,_K0=?!}9@KO!#9#/KO!}6'F!}6O?!}6/!'ZV=2IO2S=@p!#Eh&!}64!'ZV42!'ZV-2GQ=@!}6<>!}6;!z54J!z5-I!z5@!&_F%!z5@!-K`2!z56!sI$!#8UA<O!#8UQ!'T922!'T9-2@!t$,?O2S=A!zBW!'T<22!'T<;2!'T<-=B!zB1B!zB@L!zB1L!zB+!'T6N2!'T6-2!'T6=2JO2S=!v6$!'T672!'T642!'T6-2HQ=C!zB<?!zB5Q!#8P7F!#8P-<!#8P$D!#8PHF!#8P-<!#8P&E!vU$Q!sk&O!#8P1Dp!#;m&>O2S=F!#Vu$!zC%=F!#8P6Ap+02:!#8P0!s:%Q=E!vF%!#K_3!|t1L!|t-!%T6%!|t:!0,s%!|t@!%RW2!|t6!sI$!#8'9A!|jQ!'Mm22!'Mm-2!'Mm+2!'MmX2!'Mm22H!|g<!'Mj-=!1RX/Q=G!|g@O!|g1OO!|g'!'MdN2!'Md-2!'Md=2MO2S=Hp!#=a%!|g5!'Md42!'Md-2KQ=H!|g<B!|g:!yg9!&Sd%!yg@!'ta1!yg7!sI$!#7]A!'G5R2!'G52!~f%!yq'!'G5+2CO2S=I!ytW!'G522!'G5;2!'G5-=J!yt1J!yt@P!yt1PO2S=K!yw&!'G2N!#>I$!yw'!'G2=2NO2S=Lp!#Df&!yw4!'G242!'G2-2LQ=L!yw<!'G23Q!#7^7!'Fj-2!'Fj$=M!#7^H!'Fj-2!'Fj&=N!}L$Q!sk&O!#7^1Mp!#:y&>O2S=O!#S7$!zD%=O!#7^6Ep+02>!#7^0!s:%Q=N!vD%!#q/4!|Q'=K!|ED!1d'1!|E7!sI$!#7-9I!|;Q!'@H22!'@H-2!'@H+2!'@HX2!'@H22L!|8<!'@E-=!&|//Q=P!|8@S!|81!,nP$!wQ$!|5O!'@?-2!'@?=2QO2S=Qp!#<p&!|54!'@?42!'@?-2OQ=!%e5;2F!|57!y;4R!y;ER!y;=!xC+!wP$!yEO!'9Y22!'9Y-2!'9Y+2GO2S=R!yHW!'9Y22!'9Y;2!'9Y-=!0G3/Q=S!yH@T!yH1T!yH+!'9SN2!'9S-2!'9S=2RO2S=!s0$!'9S72!'9S42!'9S-2PQ=T!yH<!'9S1Q!#6U7!'93-2!'93$=U!#6UH!'93-2!'93&=V!vQ$Q!sk&O!#6U1Up!#9n&>O2S=W!#Pe$!z?%=W!#6U6Ip+02!'930!s:&Q=V!vB%!#kn4!{z0TO!{zDUO!{z<!zk%!{pM!'2`2!%`w'!zr$!'2`+2!'2`X2!'2`22P!{m<!'2]-=!/a80=X!{m@W!{m1W!{m+!'2WN!#X2$!{m'!'2W=2UO2S=Yp!#@j&!{m4!'2W42!'2W-2SQ=!&n>;2J!{m5!xw=V!xw=!x#+!''qR2!''q22!''q-2!''q+2KO2S=Z!y+W!''q22!''q;2!''q-=!/gs/Q=[!y+@XO2S=\!y//X!y/+!''nN2!''n-2!''n=2VO2S=]!u+$!y/8!''n42!''n-2TQ=]!y/<!''n/Q!#5t7!''N-2!''N$=^!#5tH!''N-2!''N&=_!vO$Q=!-nJ7=^p!#93&>O2S=`!#NV$!z@%=`!#5t6Mp+02!''N0!s:&Q=_!v@%!#zd6!{a+=\!#5N;Z!{KQ!&|o22!&|o-2!&|o+!#Jk$a!{KW!&|r22T!{K<!&|o-=!%hl0=!%hl?2[O!#5Q/[!{H+!&|iN2!&|i-2!&|i=2YO2S=cp!#?a&!{H4!&|i42!&|i-2WQ=c!{H<N!{H3!#4x1!&ulR2!&ul22!&ul-2!&ul+2!'M/$!xPT!&ui22!&ui;2!&ui-=!%nv/Q=d!xP@\!xP1\!xP+!&ucN2!&uc-2!&uc=2ZO2S=!v\$!&uc7!sF%f!xS3!&uf-2XQ=!%n;;2!&uf,Q!#4s7!&uF-2!&uF$=g!#4sH!&uF-2!&uF&=h!vP$Q!sk&O!#4s1gp!#80&>O2S=i!#LC$!#4s%i!#4s6Qp+02!&uF0!s:&Q=h!vA%!#4s1!#4P$a!z{Qb!z{3R!z{/R!z{,!0FuU!wl$!z{3X!z{<!&nY-=j!z{1j!z{@_!z{1_!z{+!&nSN2!&nS-2!&nS=2]O2S=kp!#>%%!z{5!&nS42!&nS-2[Q=k!zx<R!zx1!vm2!&f&22!&f&;2!&f&-=!-w-0=l!vm@`!vm1`!vm+!&e|N2!&e|-2!&e|=2^O2S=m!u%$!vm8!&e|42!&e|-2\Q=m!vm<!&e|'Q!~e8!&e\-2!&e\$=n!~eI!&e\-2!&e\&=!%d7$Q!sk&O!~e2np!#5{&!~e$p!#Hq$!~e&p!~e7Up+02!&e\0!s:&Q=o!v<%!~e2!yG1[!yG3[!yG<!0/B-=q!yG1q!yG@b!yG1b!yG+]!yGO!&]J-2!&]J=2aO2S=rp!#:T&!yG4!&]J42!&]J-2_Q=r!yG<V!yG3!tr0!&S=-2!&S==2bO2S=s!uz$!tr8!&S=42!&S=-2`Q=!$YU<!&S=%!{99!&Ru-2!&Ru$=!$YCI!&Ru-2!&Ru&=!$YC%=!$YC7=tp!~J'!{9$v!#BY$!{9&!$YC7Yp+02!&Ru0!s:&Q=u!v:%!$n{4DQ=f!w@,]!w@>d!#x2$_!w=8d!w=5!&H[-2c!sp/!0<{$!wI9Z!wI-!sm$!&=\-2d!sm/fO2S=w!sp<[O4!x9;!&=K-2!&=K$=x!x9I!&=K-2!&=K&=!0k7%=!0k77=xp!{H'!x9$z!#:E$!x9&z!x97]p!|@$!x90!s:%Q=y!ur%!x92!vJ$a!vJ/g!vJ/i!w9>^!vG'!s^%h!s^/jO2S=!&wR;2_!%Kf'!w$2!&#f-2!&#f$=!&w+H2!&#f-2!&#f&=!&w+%=!&w+7=|p!#4c&!w$$~!#47$!w$&!&w+62ap!z'$!w$0!s:%Q=}!up%!#R&2!s<$!v;/l!vs>bO4fi!%O7'2ep+02!%ty%2!%ty-1F!';T$2!-wc+!sK%!%x>$!2cR%2CO2S>0O2!#EJ%!t[%!-Q^,!sZ%!%mv$!|N+o!w_$@g01;3S>1!tY&hg01<0S>2f1O1O3g01=7S>3!36U$>4O3O1Q2dQ1?!~g$!sg&=YS>5!sg&iQ>2f2!sb&>aQ1?f0O2S>6O3i231bpB01!$zM%B1000i241apB112!}G<k!yE/a!yE$>7!yEIk!yE/!0id%S>8!yE%!sk&!yE2>7!sR%!yE&>9Q=!-@9+>9!yE7fp!{T$!yE0!s:%Q>8!wR$!$/N5wp+030!xF2!%bO$Q!x;332!vc%:!x>/!%ea$S>;!xA3Q!x<+kQ!x7'Q!x&8Q!w}+l!w}+Q>6O3!wl3!wg/1FQ>;!tq53!z-3o!z-8!tk,l!tkLm!tkG!yR9o!yR/e!yR%!$GLIo!yR/!0NG%S>!$GL%>!$GL7><!sR%!yR'>Q=!-%a+>!$GL7jp+02c!yR1!s:%Q>=!vv$!$5z6!yR$!yB:6!wO232!wOBo!wOK30!wOGg01?C!uB%,2A!ta$7p+03!{p$WO5!u8$!2xBR5Q2l!2xBBO1S>?!$94,37O2S>@O2g01@US>A!#H[%iQ!$kc$>O2!v+'CQ2>!y#$S>BO1S>C!s<'!sW$j!sW$S>D!2st$A6S>EQ2>Q2vQ>!$;r'2=!s3,O3!v/%g01ASS>F!s@'!#V,%!y3%G!~X'wQ2=!t8&k!t8&!2Wb$S>I!sZ%>I!t#&!s}+B:S>JQ!sN&Q1y!u6&2S>K!z,&2>!s},l!s}&!'k:$S>MO2!}}$M!sZ$!s}/aS>NQ!sN&Q>B!u}'v!so&m!so&!1r|$S>P!vS$!se+CGS>QQ!sD&!se-!tV'n!se&!-q>%>R!sb'!vi$!s<%S>S!sZ0o!sZ&!1;&&CQ>AQ!wF$f!~+$!#xq%!wy+!sA%!}b$VQ24Q!wq,V!wq/V!wq2Q>F!s;'Q!wa2!sx%3O2S>!1%L$S>X!w^&X!w^0Q>JQ!sI&Q!wN2!sj%4O2S>Y!sj&!08%%>Z!wK0Q>NQ!sI&!wF0!sg%5O2S>!&\0,!sZ'QQ!s<'!w;/!sZ%6O2S>!0R2%>\!w80!0RH&!sT-!w2$]!w2/!#I_/3FO2p+03AO2S>^Q2y!|R0y!|R&_O1S>`!s<&!sf1G!sf%BO2S>a!wf'y!t\$a!#JY$!wf%!s3'!wf0!s;%!|T'yO2S>b!wq0!t:1!$Dg$3CO2S>c!sV&d!x$&d!t-&!x$-c!t++!u?%2S>e!x3'y!t+5I!t+%DO2S>f!t+&!%~,%>g!xB5!sI%Q>_!xB,!sv1J!sv%EO2S>h!sv&i!xT3h!sl3!td3K!sl%FO2S>j!sl&kQ>j!xf0!s?'l!si8L!si%GO2S>m!sP&n!x{%!s>$!'>d$!xd,C!xd&oO1S>p!s<%!wE$!xM'CQ2v!s7&!2`V%=!s5/!xQ-!s=,!xS'!x'$q!xS/!wB$!s?&rO2S>s!x?$!-Z:$O2S>t!xB+!sQ,!x3$C!xD&u!xD'C!su&!2P[$S>!,qx%>v!x,3!sK,Q>!un+!uJ$!+Yz,!wm+!s>-!sT,!t7$!+M?$S>w!w-%!wZ,!sC/x!sV,M!s9&y!wE,!2&6&!t#+?!wE&zO1S>{!wE,S!wE'?!t-&!$36&!t&&!$3E'!wE1!1pq&!wE%?O2S>|!wE3!%b:$S>}!|[&!-VT&!w?0T!so+!tq%2S>~!w?'?!so&U!so%?0!w?%?0!w?7!sK%Q>z!w?0!'t'$S?1!wB5V!sW3!t:$!&nv$!s0$!w?2!s@%S?2!sS,!$,k$S?3!w?,V!#9_0!s_&!#9W+!s7&>!w%-W!#9[4!s=,!#9]1!tD&>O2S?4!vV%?!+F5&S?5!vy0X!#9Z6p+03!#9R%?6!vn&6!vn7!#9T4p+0!2bu%S?7!vn5Z!#9Q3p+03!#9g$!s0$!vn2!s@%S?8!sS,!#9`$S?9Q1Cf5g01CmS?:g01DGS?;g01DmS?<!#AS&!v;$eS?=O1S?!0U/$x!#dE%!v-&?f=Q?:Q?;Q!s\&!{@%>|eS?@O1S?A!vz+f8!vl$f8!sK&S?BfE!sc1!#4D$>qeO1S?C!s`,@!s`%@!#3a&?DfM!s`1!#:O$>beS?!2|Q'Q!1{i$S?FQ1yfH!sK&fUQ?=!sI/PO2S?GQ1y!1{4%O2f]!sI$S?H!sL,XO2S?IQ1y!12:%O2S?Jg01ENS?K!$Qr93!01_$?LQ2^O2S?M!$HY%!$&O&?LO1S?NQ2aQ2^O1O2S?O!s3$!/T]$?Pg01F5S?QQ1!#iQ$SQ2a!3<\$FZS?RQ?MQ?Og01G<S?S!sK$!s%%!#uL$Cg01GbS?T!sz$!s%%4g01HBS?UQ?LQ?NQ?!y_$?NO2Q2^!tW'!s<&!te-VOBQ2_!tj'!sF-!tx&WO<p+01HO4Q?PQ!v/&!$5`13_!v+%X!$x463i!sC%Y!$n$$3n!s~%!0S}&aQ?XO1S?[!vX'YO1S?\!tQ$!sV+1S?]O2S?!w2$_Q!vU4Q?RQ?XQ?[!ul'[O2Q?ZQ?^Q!v\7Q!vW1Q?UQ?YQ?\!sd'\O2!tK,Q?]!s>']O2OB!v-%QO4Q?_!v--!}]$nO2S?`Q!%@d/3oO2S?a!ue,`O1S?bQ24Q1!3g1$Q2a!sN%!v7$cO2S?d!uZ:`Q?b!t\'bO2Q?aQ?c!uZK!tb&!tE+!sn%!s4&O2S?e!tU$!t],!x|+!tm+!uu'ZO4Q?dg01HeS?fp+040O1!#6g&a!s6&O2Q?f!v;+40O2S?g!sM-Q?g!sK/!yK0!&]U$?h!sU0h!sU<!0\W$?i!sU0i!sU+_!s>/!{@'j!sA$^!sA0!{{&k!sA$]p+046O1!sH0!s;,!tY+!~x042!tY%l!tY0lO1O2g01IJS?mQ26!#N0$?n!#>C&6O2S?o!sW'7!#>\+8!#9P&S?p!s/'q!sN'!s\$rg01J2S?sg01JNS?t!t,%f1O3pB0000i252HapB0125S?uQ?rQ?s!si'8O2S?v!t$%pB1!sI$wf1!#7%0!&#2$?xQ?oeS?yO1S?zQ?p!z&,!s%&Og01K2S?{g01K^S?|g01LJS?}!#4`$M3S?~!s1&\S@0!s1%N=S@1!zA'@2g01N[S@3!sw$i!s%4j!~l$@4O1S@5O1S@6O1S@7O1S@8O2S@9O3S@:Q!sf&jO2S@;O3Q?|Q!tT$Q!t#/@8O1S@<O1S@=O2S@>!sD&@<O2S@?O3g01ODS@@!sb4j!t{%AQ@;O3S@Bg01P0S@!#H:$2Q1OQ?{Q?|Q@;Q!sd'g01P\S@D!s1%QES@!$%;$>O2S@F!so&G!t80@7O2S@H!s:16O2S@I!s4'5O2S@JO3S@!,MU$!tQ%!tO8Q!t+,9!s/&!wT$Q@2Q@IO3S@L!s|'4O2S@M!#sW%!sy'XQ?{O1!#sl&1!s4$g01QnS@N!s\$!s+3g01RLS@OQ1CO1f5g01RjS@PQ1Cf3O2S@QO4f5!sW'!sL'Q!sG%!uN$RO4O4f2!sC'O4f1!sU5!tD/!sk2!u=$S!t4%!si'O4O4g01SHS@T!s9$g01SfS@Ug01TJS@V!s;'U5S@Wg01UTS@XQ@Xg01V4S@Yg01VTS@ZQ!sQ&Q@WQ!sG$Q!sB$W8S@[!sB;\S@\!v7%XGS@]Q1!#ME%@^g01XjS@_g01YQS@`!sA$5!{|+a!u'$Z4S@bO7Q!t/9Q!t&$Q@ag01ZTS@cQ!t0%!yx%dO4Q@bO7O7Q>3Q@XO1Q@U!sm9U!u5:[;S@e!sY9!t_@dg01[_S@fQ@^!tT'6S@g!tW,!se>g01\FS@h!sp%Q!v8&!{k$iO3S@jQ@fg01\iS@k!sJ$!sP2!#cb$IO1S@!%n4$3Q@aO3!tV'8!v+DZ!uhV^Q@_!tO'!3Wf$T!#9#$S@m!tH&!shBmQ@cQ!w{dQ!w'JQ!vZ&!u$%VO2S@n!yT'7O2S@oO3Q@f!sM'jQ@m!va~!va$!|'%!#@%&!vn$n!vYIn!sS$!sf%NO2!va6Z!tumd!t;$j!thIj!th-!4$97!4'92@pO2S@q!u9,!~XBQ!|r07O8!s$'g01]L!sa,YO2S@rg01]nS@sf0f2Q?:g01^`S@tg01_@S@uO2S@vQ2:Q!s9%`f0f2O2Q@uO3dg01`L!u>$wf1O3S@wO4S@xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!$Aq$:i2;4__x!#og$;i2<4__x4!s4$<i2=4__x5!s4$=Q1!#?l1!#O>&!|~$yQ1yf!%O,'>Bg01`kS@z!#B&%@!#Zl%Q!#i@%\f3!#VJ,!sq+5!#Q\$5!sn'!s]+24f!#CR$!sd$Yf7!sd5!41e%!#V-$f6Q!,pT,!#u-$>Q>!'VV%>[Q@p!sD$!t+$f6!#\f$@|!#r],!s+;129!s+$:!s+$;!s+$<!s+$=f0fbfhp+03hfafif@fgf?fn!#G^$:i2>7__arith!w]$>i2?7__sat98!s7$?i2@!s7&7!s7$@!s='A5cstr6!s5$Ai2B!s5$5!s5$Bi2C!s5$4!s5$Ci2D!s5$3!s5$Di2E!s5$2!s5$Ei2F!s5$1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I4LEN!sB%Ii2J3LV!s3%Ji2K2B!s2%Ki2L2H!s2%Li2M2H!tf%Mi2N3H1!s?%Ni2O3H1!s@%Oi2P3H2!s@%Pi2Q3H2!s@%Qi2R2!uN&Ri2S2q!uK%Si2T3H2!vD%Ti2U3H2!v@%Ui2V3H2!v8%V!sk'W3H2!s`%Wi2X2!v9&Xi2Y2q!v6%Yi2Z3H2!s3%Zi2[3H2!vA%[i2\3H2!v?%\!tr']3H19!s3$]i2^2!v|&^i2_2q!s^%_i2`3H1!tr%`i2a3H1!tr%ai2b3H1!tr%b!s+$Oi2c3H1!tf%ci2d2!wg&di2e2q!tK%ei2f3H1!t9%fi2g3H1!sL%gi2h3H1!sM%!yc%Ni2i2H!tq%ii2j2!xQ&ji2k2q!w2%ki2l2H!tp%li2m2H!to%mi2n2H!tn%n!s+$Mi2o2H!tm%oi2p2!y8&pi2q1q!s1$qi2r2H!tk%ri2s2H!tj%si2t2H!tK%!#4,$Li2u1H!s1$u!}D0!$#u$!#PK$1F!s5,!}R0Q2=!s@-2!#s4&O2S@}eQ@}g01aH!#QU'9p+02op+034p+032fDf@Q!#\K<9O2S@~O2SA0!#\N$A1!#\N1A0O1SA2!#Qj,A3!#R:,A4!#V>8A1QA3!#V,JA0QA2!#UY%A2!#\51!#[}2WO<fXO4QA4!#[j:0O2O2SA5!#[j7!&:E$A6!#Ym%!3I=$A!%nY&aQA5O1SA8!ut'6O1SA9!#T>'!sV$1SA:O2SA;O2SA<!uv:5QA8!uI'8O2QA7QA;!v/L6QA9!sd'9O2SA=!tN,QA:!sA':!#Xv$faO4QA<!#[j2?O2SA>!#[j1@O2SA?!ue,>O1SA@!#[j4!%-J$AAO2SAB!uZ:>QA@!tY'@O2QA?QAA!#[j[e!tE$!tM,!#[Z/!%/F$BO<fjO4QABQ?fp+03A!#[R03AO!#[R13!u7$C!#Xq-ACO!#Z{:!#ej$AD!sU0D!sU<5!sU%E!sU0EO!#[R-!#[B,!#[2,3G!#[25!s;%SAF!#[583!#i,$AG!t<0GO1SAHO2g01b^SAIp+03!%GE$!sK%!s6$!s3'!#on$AJ!s4'=p+03D!#rN/!#?8%!so%!-SL&!so'@!so,>O2SAK!so0B!#@B%!so/g01cOSALQ!$#F&!sW%>^!sp,yO2SAM!s4'v!#}Q&!t_2?nQ?qQ?uQ?wQAI!#5g$3:!#5g'!sc$!s;+O2Q!tj-!s>&<!sS&!u`8!-$x&!u`'D!tn,CO2SAN!u`0!3tM$!so2>A!#|z&Q!$%e'>mQ!$%L/m!#m{'n!$%D1mQ2y!#^I$g01d!}[$!1{2&!vP%nO!#wE$n!si&g01dfSAPg01eBSAQ!#~61M!#r+$HO2SAR!td&Ap!#}$'SASQ!#}u-IQ!#}u1I!#pW'r!tx,SAT!#uL%IQ2CQ!tp$>tQAPQAQp!#|D,A!w9&B!wf'!$1G'!s>%CO1!#vk-!s</!$1K'!s:1SAU!vO1!sE/Q!vI1AU!vI%A!%'r'!to$!sY&D!tb+!v,$O!to1p+03PQ!#xW1P!te,!s5,SAV!#xZ3P!t[6V!t[&V!t[0p+03Q!tV/!#{^&!#~2,!$4`'?Q?1!tL+!#{q%AW!tL4VQ2?!tL3W!tL&!'kn&!tL,!s8%f0Q?sQ?rfCf0f!$gt&4SAXQ?rQ?v!$=[$SAYfDQ?xO1Q?pp-0!s%+Q!#M#2!s%5OQ?{!#aO,?Q@B!#`x%SAZ!sE&AZ!#a&-!#a$&Q!#`{9!#_c'6!#_c%9O2SA[O4f;!#`N,2!sS24!si1!s_$;O2SA\!s]0!s2-SA]O4!#a@-!s`-7O2SA^f3!sA6:O2SA_!s{=`!s7%!sX-8O2SAa!#aq-SAbO4O4Q!#ao%!#X=Pg01fVSAc!sB7f=O6!#U1A!#Z8$!tb$dQ!#`i+!z2$e!#[lc!#`dUAe!#Vk06SAf!#\ZI!uB%TO2SAg!#\D,h!s}'!#`G'!#^y$7O1SAhO1SAi!#A3$jO3QAd!#\od!wS:>O6SAk!u:HIO2SAl!#`9~!#`95i!vR3!#cs+HQ15Q!vJ%!12[$3SAnQAlO3SAo!#`>c!#^^\!#`H&SAp!w<;?O6SAqO7!sF;@O6SAr!v|F!#b4D>?!#b/%!vS$32O2SAs!tp+t!t0`Ag!t$$a!#aG&!sr^g01g:SAu!s}$s!#an<!$NB1!#az%SAv!s,%w!#b-,AxO1SAy!y/%z!#hs,]O2SA{!uz+|!w+a^!{x$!t$$Ah!#eX'SA}!s}a!{Y$A{!v$,AwO1SA~O2SB0O3Q@_QAg!t;'B1!x6ad!#55/SB2!sual!su23!suBg01g]SB4!vEV!~~$!yM&g!vK'|O2SB5O3SB6O!#hzG!sl72<O2SB7O3SB8!#5E'SB9!#4gL!|%-SB:!#hn+!s$3Q@rQ!#hg%@vQ@wO!#[:$!#[R$!#[d$8!#g\$!#gT$!#gL$!#gD$!#g<$i2v4__x6!s4$vi2w4__x7!s4$wi2x4__x!sh%xi2y4__x!sp%yi2z5__x10!s5$zi2{!s5$!#hr${i2|4__p!s4%|i2}4__p!#B}$}i2~4__p!#i$$~i304__p4pB0130!#B}QEf;!#h=%!$;z%zQ!#i$'B;!#gC%5!#E_'f!w^$<!#hK1f>Q1yf6!#F_&!#i%&f4!#Go'f=O2SB=f8!#i'1!#^G%f<O2fAO2!4<}&>!t7$Q1Ff9!4pJ%Q1Sf>QAyO2SB>f9!#FT$1wf>O2SB?!sl$4f;QA~O2!sa$!tO%!$G4%B@QB@Q!/7;'<Q1Sf?!/780!s:&!-`w+Ff=f>!#j'E!s+S!#j[=!s+$!#HA$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB1130f0!#ac13O!#ac-!v`$!s=+@p!#R<'?6O2SBA!#R</\!#Ct$BBO2!#Lo%!s8%!s3&!$D`%!t4-!$_K+^!#Q+$XQBBQ?6!sa$p+03]!#QP-!sJ&Yf5f6f8f9fUfVfap+01Bp+022p+02:p+02>p+02!s:$FOL!}@$>i318__sat100pB2131i32!#mH%9!s7$2i332zh!s2$!#g_%!s+$g!s+$!#gQ%!s+$i!s+$l!s+$m!s+$!#fy%!s+$o!s+$!#lw$s!s+$!#fJ%!s+$u!s+$!#n\%p!tF$p!t]&4!to'1!s8$4i35!s8'!sJ%5i36!s8'!tp$3!#o=%!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#gq$I!s+$J!s+$K!#PT%4!#V~0p+035!#W$-!s7&y!#R+,!s5'!#P[1!s=%Q!$YI0p+036!#ZP$B!$SN%BC!#ZL/!$KZ%!sK%Q!$Y%0p+037!sd&!#YV%BD!$KZ6!sK%!$Xl-p+038!#\/%!$KW28!sT3!t7$9!s<$!s0$!$KW1!s@%!sP,:!s6+!$]v3!,kk$3;O2!vv1!sM2A!sM%<O2SBE!#[7/BE!w3,!s3,!#Wn-!s;&Q!$]R?B!t/%=O2SBF!v`&G!wF&G!wF3Q!sI&Q!$]G?C!sy%>O2SB!$K\$SBI!w[&I!w[3Q!sI&!$]G=DO!#hA'BJ!wp6Q!s<'!$]D<E!si%@O2SBK!sS%BK!x'-Q!s<'!sc%!#b0'C!#\_+8!#\_99!#\_79!#\_5!s:,!#\\4!sB'!$g:2!#bV'!#[_$BL!wa&!,W<&!wa,!sP1!$g>2!sD%;!sn+!$k`%BM!wV4!sP1!$gB/!sA%<!#8L-!wK,!sC2!$gF-!sA%=!s^+!s5'!wG/!sJ3!s_->!s;-ASQ!#a_/O2Q!$`D-!$_@$yQ>v!#du/!#3A%!#az&!$_~3!$_'$SB!32j%BN!#3A6!$_P2>x!#374L!sJ3yp+03M!#3,1!$_T$!#3,+!3b<$SBOQ!$[K'S!#`B4TQ!$_N1!'Ap&Q>}!#6b3!$^S%!$_9-!$^;$yQ?0!#k\/!v:&!#a[&!$^y,!#`p$FQAW!v,7!$^;2?!#6>5W!sJ33p+03X!v,2!$^B$!v,,Y!#>c%P!v,,!$ov%BQ!#d|/X!#d|2!'@^'?4!#h$,BR!v3&X!|q/BA!v'$6!|W3p!$]P,!$^63!$]S%B!,<T%BS!v87!$]]2?8!v85!$pT2?9p+03\!v82!$pF-p!#@{$!s6&?>Q??Q?AQ?BQ?CQ!$[w$=O1SBTQ1EQ!$[Y'!#s|$BUfUQ?EO1SBV!sE$!$[U&y!sE%Wf]Q!$\F&!$[K'!#9S$!#}v<!$Wx$BX!#}s$BY!#}s1BXO1SBZQ!#}s+B[Q!#}s+B\!#xG8BYQB[!#x6JBXQBZ!#wr%BZ!#}sDp+01IO4QB\!#}v:!2R3$B]!#}v7!+@j$B!,SY%!$WQ%B!ul'aQB]O1SB`!uw'^O1SBa!#w&+oO1O1SBbO2SBcO2SB!$X-9B]QB`!uL'`O2QB_QB!$X-KB^QBa!sd'aO2SBe!tN,QB!$Y/&Bb!$Wn+RO4QBd!#}y2oO2SBf!#}y040O2SBg!uh,fO1SBhQ!#}y2!$XG$SBiO2SBj!u]:fQBh!t\'hO2QBgQBi!#}y_40!tM,!#}y-!t]%!ue'[O4QBj!#}|$41!#}|041!#}|24!u?$k!#{`-Bk!#}M;!+-8$B!$XF/Bl!sU<!+ly$Bm!sU0m!#}|E47!#}|5!s;%!$Z093!t9%n!t90nO1SBoO2!#{J/!$W}8C!$SV+!#q#%:!s/'I!s/'J!$SY3MO3SBp!s7-AO3SBq!$SG$O3SBr!sw-?!s/'L!sw3@M!s`&s!s^'t!#rX,D!s+$!$VH$?O2SBu!sT&v!sB&Bu!$VY$Bw!$Ty'O2SBx!uI&Bx!#s'P!#po,6O2SByf6!#qI,4!s2-6!s21Q!#rR-!sf$!tV$zf6!#t4:R!sk1!#qqG!s=9!#o@J!#o5>:O2!#nui!#eRC_Q@i!#_K'{!#_{D!#sT'yO2SB|!#o/c!#sTUB|!#sT1!w7J{!w73B|Q@mO3Q@i!w/N!#f[D!#e_V!tk%!#eFI!sS&!#e,-}!#e,L!vY/8SB~O8SC0!#dx,xpB!#dlP!#dd$Q!#4w4!#b\'3!#b\+6O2f4!#ay0!$MM'!$/~%_!#cF'!se&!#bc'yf7O2!$MK/@|!#aK+5Q1Sf6!#aK0!s:&!#aK'!s<+!#DW'!#F;%C1!s5/!s++!#`zCf0fMfifLp+046p+043fhfR!$L`%2Xp+02`O;!ve$>p!#\Z'!#\f-!#[|`!s+$!#]h$!#^4$!#^X$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!sJ-W!s+$X!s+$Y!s+$Z!s+$[!s+$\!sz-]!s+$^!s+$_!s+$`!s+$a!s+$!$IW%!s+$c!s+$d!s+$e!s+$!#`\@j!s+$k!s+$!#`h@!$U>$!$HX$!#`t;O!y4&!%T9-!+LV'34!%G1$3g01hA!%Ia'35!%Ia-!0Ml$C!#Hq>!$E#$C3!#Hq$C4!#Hq1C3O1SC5Q!#Hq+C6Q!#Hq+C7!#C?8C4QC6!#C-JC3QC5!#Bj%C5!$GfEYO4QC7!#Hn:!%LL$C8!#Hn7;!sC%9!#Fn%!$DU$C:!#F+'C8O1SC;!ut'9O1SC<!#At'!sV$1SC=O2SC>O2SC?!uv:8QC;!uI';O2QC:QC>!v/L9QC<!sd'<O2!tK,QC=!s>'=!$E#%bO4QC?!#Hh2@O2SC@!$Gc1AO2SCA!ub,@O1SCB!#Hh3!$E]$SCCO2SCD!uW:@QCB!tY'BO2QCAQCC!$Gc`A!tM,!$Gc/A!#Hh&fkO4QCD!$Gc%B!$Gc1B!#He23BO2SC!$F]/CEO1SCF!#H99!%0b$CGO1SCH!s[-!3w&$CI!s[8!$xB$CJ!t50J!#HnE3H!$Gl6H!#Hn<!51I$SCK!t90!-B`$!$D6$!/r{&F!$D6%!x0$LQ!$GY1E!#Z{/!#:+%!sg%!/f/&!sg'A!$Eb0!t2&!$E]5L!%FP+!sR$>aO2Q!$G>/f!#gP/!s^&!$}z%CO2Q?oQAN!#vV$Q>0!sN'SCM!sQ'rQ?sQ!$}L%C!$}L+pB0125!$}C/>0O2SCN!#;P,5!$HP8!#b&&SCO!sa&!#bW+!$HS6?!#eu'!#<o0P!v]&!%D~$SCQ!v`,GO2QANQ>s!sX1R!#l]4N!#hO$IO2SCS!#h|%!#l`8O!sP%JO2SC!#a%'yQ2vQCT!#?q&2=!s3'SC!$ES1!s>$QAOQ>beSCV!$BP-C!$ES%CU!sn'!$ES%!tN0PO2SCWp!%Hq$SC!#[O$SCYeQCY!#_t%!#d8&!$Hs,L!tx'CQ>xO2Q>w!#bq3L!$Hf$Q>qeSCZ!$J_/w!tg%>!%;%'!$D9'!%E/%C[eQC[!#kS+EO!#kS8FO!#kS6FO!#kS4!s:'SC\!#kV6!sE%!t}$GeSC]!vf0\O2SC^!vi$\!t#'!$I>-G!t&+_eQC_!%G7+!u$/p!%Fy-!#cG&!/D1'!}E%!s5%SC`!vk4SQ2>Q!te2`!xM&`!tb0p!#g4$!sn$aeQCa!t]&X!#h04YQ!#h01Y!#h0&BP!tP4Y!$II$Q>|eSCb!tW/BP!tW%B!&[q&!tW,!26D$SCceQCc!$IW$AXQ!$I:$yO1SCdQ?pf3!$Io%H!$Io-Q?rQ!~U$124fI!sU$QCMQ!#IT4!s%6!#W_0!#W3+!%0-9@=O1SCeO1SCfO1SCgO1SChO1SCiO1SCjO2SCkO3SCl!%,l/ChO2SCm!s:1eO2SCn!tH4JO3SCo!s=&Bq!#WE$Cp!#Xf&!#X'+Bw!sv01iQCjO1SCqO2SCr!uH9CiO2SCsO3SCt!t\1gO2SCu!s\:fO2SCvO3SC!tB'!u/+@>!s/'HQ@I!tt'!t|,!$[F$Cx!w1:0!s+$1Q19!#<[$yQCsO3!#Z]/BuQ@H!s:+!s^%CyQ@MO3QB!tc$zO3SC{!v:/!%1B'Ck!s/'!wD+J!#[I$C|!tq0!$O[2!v&+@HQ@B!sO+!sM&C!#[^/!#[bAByf<!$OKKA\!sS/SC}!s5/!$OA6!sr07QA[O4!$OI1A_!tN0!t,0~!s7%!sN%a!%2O2PQ!5tb$SD0!si;!#\h~!#\hGHQ!$Lg%D1!#\pS!s=:!$K1^!$N=$l!tT~!tT3a!tT,An!$LY,U!v4%2!#_ye!$LI\!$@]'D3!u=E_Q!%'SKD2!$D`0D4!#`_D!$L&D!$IPD!$HshgQAe!$H`$!$K}I!s%MAxO1!s$SSD5O2SD!#`Y&SD!viD!$J]D!#bSE!$I[BQ!$Ga-!#gS[!$Hs%u!}h'!w7%aO2SD8!%:L%SD9!#cLGD9Q@cg01iUSD:!sv$!#h#$6O2SD;Q1<!|y,7!$I1?!#c7Y!s+$w!s+$!6,c$y!s+$z!s+${i375__x12pB0137Q1!#A6E!#cv'4Q24QB<f6!$%T,D<!$G<+2!#Ef'!#8^$=!sP1>!$Gf1D=f;!sF/?Q1!$G_,4O2SD@Q1Ff4!%1G0;!$Fy$D!#WS%>?f;O2SDBQ1FQ1Sf<QAyO2f7O2SDCQ23!su$4f!10:$Q!{'%D!s;+A~O2SDE!si%F!t0&!%{j%DGQDG!#e^+;!$Hx$!#e^/!s:&!#e^&SD!%]i+!#_]$f<!y]$f=O2SD!%{,%DIQ>0!#P72!s+b!$HKe37f!$+g&!371&!s3$!38#%!#L}'U!#MS&!#L{'!s8,!$GV+!&@x$3^!#KQ%!sx%SDJ!s6&!s{%!s@$p+03c!sp,!sD$f9f<f?f[f\p!/:t%28p+02<p+02!'FT$p+02!s?$LO!#gf$>pB2135!s+$4p!$GL'3!$F+$!$Ex$3!we2p+03X!#dD,3N!#;V$K!wp&K!wp&!#f`F!$H>qp!u>,!uJ%6i38!$H+&!s>%8i39!s8'!sJ%!%2C$!#k@_!|v'!&2L/C!%SZ$C2O3Q>AQ2!}v$!v`+!+9I$SDL!#S@+!&&:%!{L$!&=|$!&,d,!&,N,!sn07!&44$!sk%>P!sc'm!sc&SDM!#TL/DM!#TE,!s3+!#T;-!s;&!$@d2!tE28!tE0S!tE'n!tE+N!#R^$DO!y+&!$vX$!$A4-!sI&!$A,2!t72!+&x$SDP!vF-T!vF0o!tB+!$vA$SD!&^1%DR!$A`3!sI&!&-=1!t?0:!uP/!&-\&30!wQ,!tF&30!tF+!/t6,!t9'QQ!s<'!&-i0!t90;!t981!t951!t9+!&-i%DT!$9m,QD!&/#+!t35!'ze$SDU!t63!sy'V!t902!z40!$Gt$!sV%3!sV&!%tQ&!&4w/34!sD&!$=w/QD!$=u'2=!s3'SDY!z02!$={/!z0-p!$Q0$!s~$!$=]%D[!yf&!,c,&!yf-!$=[&!&4U53!%c?%D!%ss%D]!y9&]!y95\!w~3!vO'7!sj&!&u,$SD_!x`3^!x`7!|<&!s`$!#[m$SDaQD`!x/0`!x/1!{_&!wM2!&+V'!%+~'h!w3'yQ>i!w'%!&+5%!w$1!&+J'!$Pe,>k!vh%>k!#go/Q>J!%-7+!$PA,!%,H$FQ>n!vP4!%-F%!$Ou/!%,<&!v@1!%,R'!$O\,!#er&CS!v0/!s<'1CQCU!uv'EQ2>f8O2SDb!zB2!sA%9O2SDc!z?1c!z?/!s3'!z<0c!z<8!sx%:O2SD!-c8$SDe!z9&e!z95d!z98!sj%;O2SDf!sj&!$<v%D!&1|4!sI&!z60D!34V,!y~-=!y~5B!s:&B=!vd/!s<'!sJ%!t]%>!yk0p!%,P$!#h&2R!vc'!$Ye&R!#gM&!#?q$!s5'!#c#1R!$OE4!#e+'CO2SDh!va&h!sf&SDi!vd+!sN,!$OU5!-u%$SD!1|Z%Dj!$I<6T!$O11!u1%U!$Ny%!$IF2U!sT3!t7$!4>5$!s0$!vh-!s@,!sP,!-gZ&!ve'\!#f\4]Q!#f\1!/y\&!$J;+!&066!s=%Q!&0'4!+^H$SD!}q&D!,\E&SDl!ve0!3v~%!&/{4!3ge$SDm!ve&m!ve7!3h2%!&/{1!-pP$SDn!vh5`!sW3!t:$a!s<$!s0$!vh2!s@%Q1CQDJ!v^,`!~21!sO&!#ks0a!|U&o!va+!s8'p!vd4a!~67p!#G~$!sY$q!vd&q!~-3!sK,!$P^5!#35$SD!1H<%Dr!va7c!~&4p+03d!~+6!s>-!&/k1!#3m$!s0$!v^2e!~4-p+03!#3c&sQ!$Pu6QBTQBUQBVQBWQ?HQ?Jfe!$Q/$D!4m5&!2f_&y!3Mj%O2SDu!$-c+Bn!$-L$Dv!$-L-BoQ!$-D+D!#|a$!$-D$Dx!$$s8DvQDw!$M'KnQBo!$K2&!x^$!$P7DSO4QDx!u/&B^!$-0644!uU%y!$HN%!#j=$D!0j2%B!tL$2aQDyO1SD{!$#-'!sN$1SD|O2SD}O2SD~!$M99^QBaQBeQDzQD}!ucKDyQD{!uc&D{O2!tC,QD|!s>'|!$L~+\O4QD~!$,{149O2SE0!$Oe1:O2SE1!w|&aQE0O1SE2Q!$Oe3:!v#$E3O2SE!%T49E0QE!%S_&E2O2QE1QE3!$Oe`:!tM,!$Oe/:O!$Oe,eO4QE4!$Oe%;!$Oe1;!$,~24;O2SE5!$'\-E5O!$O6948!x~$E6!sU06!sU;3o!sU%7!sU07!$,uE4AO!$Oe5!s;$!$Oe9!+]b$E8!t908!sU%!$ObF!s%2!#s,0!#sw4!#tJ+?O3SE9!#q]+!s/&!$PB&CoQ!$Ou,E!/YL$!t#+!#v<'!sv+CmO3SE;!#r^3!sv-@MO3SE<O3SE=!#rU%!%~C$!t~,s!s]'9Q@KO3SE>!#wZ8!$Ph$F!#t:$E!$QV&!#w^'!#y7'!uW,9!uq-HO3SE@!uO%A!#vk1!s$%!$SZ3!#vJ&Cu!#v^5>!s:6!v}$B!s=49!#w15IO3SE!sK/!&$k%!vB9!w&+E@QE!,IT$!v?5!v1,!v$'!vy/!sf+!#yi0!ux-SED!uy&!s/+!wk,v!sp'JQ@BO3SEE!y18!#y&'!y:,uO3SEF!se'!$VL,Bp!wT%G!uj9!#|]'!sz+!{@+!#|0+!$WL':Q@L!uJ'SEH!vAC!tm,rO3SE!zo+k!t#7!st$SEJO!yL9!#ztK@Rf;QA]!#zo53!s62;QA[!#zZE;QA^!%JE-!s=,a!sb$!s?'A`!#{y'By!%K,-!#z%_!#vmV!&%C4!%DF$SEK!#xSi!#{gh!,8l%!$YV~!$YV0!%K%'J!v,%L!#pmGEL!&&t~!&&t@33O2SEMQ!&&i1!xO'D2O3SENQEL!&-Z~!&-Z4!&/{$SEO!v_IO!v_~!v_=!#zr$!#ve-a!#up&DO2SEPO3SEQQENO3QEMO3!w'3jQEO!$\}p!#yPD!%D$Va!$]GM!sS&!$]G,ER!vsJjQ@fQEQ!v-+!#y8~!#y80Q!#B|C!#x^0Df!$]o/!#yC0>EQ2?f;O2!#xx-!#O/+:!#O/$:!#O/%!&'y/!#b2&4QDdf<!sd7;!sd%;!sd6Q!#g|&f!#n2%D=O2!6iM$!&+v&\f=!s{-!u&%:!#xg$ESQES!#xg+9Q1Sf:!%IV$ET!#xj'!s=&2<O2SEU!$_M+QDc!s@&D!t/,!s+V!#xAaf0fGfNfifpfjp+043fMfFp+04@p+04=fqfLfSf@fof?fvp+02bp!''6&jO!#sV$!$`H~!$`H?i3:3H3!%@v$:i3;2!&-~$3;i3<2q!#ua$<i3=3H!#xR%=i3>3H!#vY%>i3?3H!#v`%?!sk'@3H2!%A_$!uA%!$aO~!$aO~!$aOa!zb&!#pn,!|:&DL!$a/%!#9d%V!#w~3O2QDLO3e!si&30Q!sK,DLO3SEWeQEWg01j8!'0H&p+03;!#xP-!$b@,!#A]%X!sB,WO2SEYp+02e!$bU=<!#IQ$Z!#[/$E[!$bU1EZO1SE!&]3$!#[7$E]Q!#[7+E^!#V/9[QE]!#UvJEZQE!&\x&E\!#[7Df[O4QE^!$bU:!$|'$E_!$bU7!#Sa%!1fC%!$]A$SE!&]B+E_O1SEb!ut'`O1SEc!#Td'!sV$1SEdO2SEeO2SEf!uv:_QE!%'D&EbO2QEaQEe!v/L`QEc!sd'c!#[[&3BO1QEd!s>'d!$_q%dO4QEf!v'&CE!$bH1CO2SE!#n:%CF!#[C33C!uw%hO2SEi!$b@9EQCF!$b@&FO2QEgQEh!$b@`C!tM,!$b@/!t]$!uM$mO4QEi!$b@%D!$b@1!&&%/2!s8%2SEj!#Y#/j!#Zi;!+zw$E!%+V/E!%+V<!#[o%!%+V/ElO1SEm!$b:DJ!#[C5!s;%!$b:9!+`q$E!%+&/E!,Q@$!$]r$!$al$!sC%!s6$O2!$b72!+Av&!#;K-!$bx+>O2QCL!$b,2E!#j'/!sZ'L!#ys'!sR%>f!$b,->l!sV2!#]5-COQCPQCQQCRf3!$V1$Eo!%xH$Q!#AG;!%x61!#\z,@;!#Sb'!#SZ+!%x3K4QAaO4f8!$O\=8!#Rl&^!sM/SEp!#Sn6R!sJ1q!#TQ'By!s@/!%v}\!$IY^!$K7'!&YC$Er!#LZHr!$If2!%o@9:O6SEsO7SE!$I5D!%n[`!&R9$!#Lw1D8O3QErO3SEu!uO'!t3`i!%rQ0Ev!su`A!wJ/5Q32!wJ%w!tyg!%oi%!%0;'Ex!wGD!$M4f@iQB0O3SEy!wU$d!uA4Z!w<[!x0,!zYAu!xv,!#Ri'!#@o$z!$IX=!#O>o|!#4f?!$Gr,2O2Q1Ff2!$Go%!&~i$FQ>?!&Rp&9!#Md%3!$F+$!'\,%Ff3!#O%$Ff7!s/&!#Lh$AyO2!&T>%!#OM'FQ24f7!%hv$!-Vw&!7Zw+9!t#%:O2SE!1RA%E{!s?&!'HD%!#MY~!#MY'|!%gu4AO!%VO-+03@QCW!$FI-P!$pa%p+03N!s[,p+03Kp+03OfGfHp!'I6'fSfsp!-XK'O!#Mc$>i3A!%fL$!&Qa$3Ai3B!s7&!#L^$Bi3C!s7&!#L{$Ci3D!s7&!y;$3D!s_'E!s=&!#L]$Ei3F!s7%!#Mh%Fi3G!s7&!#M:$!#Nj$!$DD`!6@t$\!#In0EXO4!s;-QEXQEY!'^H'!s>'lp+03<!$BN-!#JC,!'#p$E|!so/lQE|!sR,!-8i-!w~&SQDP!sf&!%Lt$E}!x1,!{]'!'Qc539!tI/!27}&E!7A&%!sk&O!'Qc0E}p!$Bw&>O2SF0!$uD-!'e>'1yQF0!'Qo53!'J-$!'Qo/!s:&QE~p+03=!'Qo2!u|'np+0!778$!$CS&!$Kn,!%Jp$!vR-o!$Bi-!sO-!#C\$!s?+!vk$g01kHSF1!vp1U!sX&!#8l$F2!vp,SF!vs@<!t>/!sd&4O2SF5O2SF6Q1SQ!st&O2SF7!v|0F!$C/&SF8!w#&9!w#/7O2SF:O2SF;!w,'!'\J$SF<!w02!}4$0O3SF=!w3/!s=%QF5p+03@O5SF!t4$?O2SF@O2SFAO2Q>AQ!$Dj%SFB!$<y+D!':X/QD!':V,!s3,!#[I&SFCQ>F!s>'SFD!$1e/DYO!$1X$Y!#FS/SFEQ>J!$D}'FF!$1\/!$DP$FQD[!$1O/SFGQ>N!$DS&SFH!$<W0!4w?,!sV'IQ>Q!s?'SFJ!$<]/!$Cq&D^!sV,KQD_!uw$aQ!%mT'!x[%!#fn$Q>UO!$O32!sI+!+v<$Q>VO2SFL!v`0FL!v`-!s3+!$5C,!s;'!%hW3!t''!7L[%>WO2SF!$OE$SFN!vz%FN!vz0Q>JQ!sI&!%h^3!su'!+m3%>YO2SF!'T]%F!+5:%FP!$@g3F!'Tb3v!sr,!1>s$Q>[O2SFQ!wK3Q>QQF!$Nq3!tY-!+hf$Q>\O2SF!$~+%F!'UQ/!s<'!s_2!6|h%>]O!$H1/!%'i&FS!$H4+C!$LA'!%+A$!%&}%FT!wX%!s6&!{:/UQ>F!sN,V!%r+@Q!#;p$LO2SFW!sY&!'UZ%FX!$Hi/SFY!we$!sL'Z!%r2@R!t#%MO2SF[!sY&!/7`%F\!|&2]!wo$!sL'^!%r8=S!s|%NO2SF_!$IZ2SF`!wy$!s?%SFa!%r>=T!so%OO2SFb!sV&cQFb!sr,d!x-$!sB'e!sl8U!sl%PO2SF!'S0%FgQ!$JN-?!#9|'h!$JN2@O2SFi!|{1i!|{/i!|{2SFj!|~$!s>%SFk!$JT8AO2SF!3[L$SFm!x:&m!|v0SFn!x:$!sL'o!$JZ8BO2SF!3=U$SFq!x'&q!x'2r!x'$!sL's!|w0!sm%CO2SFt!|l3SFu!wt$!s?%SFv!|r0!s`%DO2SF!2i|%F!s`-x!vK$!&ZX%Fy!sZ0E!w8+zQ!%l}-!tT${!$K-/!|i+C!%l}+!$K--X!$K-1SF|!%m/+!sv$}!$K45Y!sB&~!wA&!2/s$!vO+G!%mJ,CO2SG1!$K75!/no$SG!#IK$QG2!w;1G3!%mP+!sN$4!$K=2[!$K=2SG5!%m`+!sZ$6!$KC2\!$KC'!%mm'SG7!%mp+!s\$!'Li,]!s9&9!w-,!$g[%G:!$KO/!$Rs'!$KO&c!$KO0c!$KO1SG;!w-&!s@%SG<!$KU5!+Dp$SG=!w-%G=!#]F/SG>!w-&!sN'?!$KX5!,yo$SG!&aC%G@!w-2A!w-&!sN'B!$K^2!4Zp$SGC!w10D!w1&!sD'E!$Kd2g!$Kd'g!s\,F!sz&!sC%SGG!sV,h!s9&H!w1,!$HE%GI!$Kz/gQ!$Kz1!+D/'!tG+!#3Z0GJ!w1&!s@%SGK!$Kz5!,xw$SG!&#3%G!&#30SGM!w1&!sN'N!$L$5!#4d%G!+Q&%GO!w12P!w1&!sN'Q!$L-2j!#3H3GR!w-&!sA%SGS!$L42!1;'$!s0$!s\,T!sw&!sC%SGU!sV,!#5g%GVQ!$L:HQDtQ!$Kr-!$A|3!-6^$GW!#p$$GX!#p$1GWO1SGYQ!#p$+G!%uW$!#p$$G[!#jl8GXQGZ!#j[JGWQGY!#j?%GYO!$L9GYO4SG\QG[!#p-94!&tE$G!%uM74!%VD$G!%uM%4!&tE$G!%uM+G]O1SG!%uM&G^O1SGa!#iO'!sV$1SGbO2SGcO2SG!%uM9G]QG!%uM&G`O2QG_QG!%uMKG^QG!%uM&Ga!#p-&4?O1QG!#q+&G!%uJ,bO4SGeQG!%uM24!}O$!%uM2@O2SG!%uM+GfO1SG!%uM5!%Vq$GiO2SG!%uM9GfQG!%uM&GhO2QGgQG!%uMa@!tM,!$Lf/!&tH'p!-Dg$SGkQG!%uP&!&tN14!%Uo$Gl!$Ll/AO2SGmO1SGn!sS+QG!#yO$Go!$Lr7!#Pu$GpO1SGq!s[-p!s[%r!s[8!&t]$GsO1SGt!s[-!2Ii$Gu!$L~B!&tN$Gv!sa,!s>-O2SGw!$M+7!$an$GxO1SGy!tE-x!s[%z!$M2Q!$IC1!%t~,EEO!$LG8!$MH5>O3Q!$Ex4EH!$E3>!$M$-!$Dd;!tm'E:!$Mx?nO3SG{!u2'>Q!$M\;!$Ho&E9QE>O!$J@B!$Gy&EFQ!$L|;!%w+HRf9!s70Aaf9!#q{,!s2-!s4%Q!$FRA9QBy!#r[-!s{%[!s{A!#sQ1!sx3A^!$Fi~!$Fi,!%q'$!&c`N!#m+9!$FC^!$Gq$!$F6-SG!&^~D!#m98!%x<I!$Av~!$Av/!#sq-A{QEPO3!$A\$!$K$;KO2SG}O!%wgt!$Ah+B~!$?S|Q!#59=!$?A1c!$?AC9!$?A:!~N$yf!$4h'!$>['!#nn$!-Dh$QDcO!$?I&4!$>L3!&;^$SG~QG~!$>L+7Q1Sf8!%850!s:&!%85'H0!s?,!#EW'!s+J!$>5U!$>%%jfq!$=z&!s'$Cfi!$=z&p+02h!#kr'0O!$;I$!%w@~!%w@C3:!s+$;!s+$<!s+$=!s+$!%7N$?!sJ-!$=G~!$=G~!$=GhF3eQF1QF7QFAg01kcSH1Q1CQF4!{5$Ff0!{:%!#ad%!,zS$SH!#kw&!-<@%!{l$i3H1zpB013H!$<N=!$3r$H!%w}%H!%w}2H3O1SH!%w}-H!%w}-H!%w}9H4QH!%w}KH3QH!%w}&H!%w}F`O4SH8QH!%x$&El!$<:7!-%M$H!%wi&!%qS$H!#z~%Em!uX'9O1SH;QAFO2SH<O2SH=!$;{9lQEm!$:}&mO2QH:QH<!u\L9QH!%x8&H;!#Js&3GO1QA!$:]&AF!$9T%iO4SH>QH=!%wU2GO2SH?!$<31HO2SH!,\t&aQH?O1SHA!#Jp33!,%9$HBO2SHC!x#:?QHA!tt'AO2QH@QHB!$<;`H!tM,!$<;/H!#Jp&frO4SHDQHC!$<>%I!$<>1I!u/%E!$<A/IO2SHFO1SHG!#H<+!s7%!v/$!%w+8!$:]$HJO1SHK!s^-!$]N$HLQ?f!$B5$H!$9;&EcO2SHN!$<7BOO1O1SHO!#JT1!s>%O2SHP!$<=7K!t^%QO1SHR!t^-Q!s[%S!$;]%!,Oz$SHT!sI%p!%r4%HU!$<I2L!$<I5SHV!sm&!+GJ%HW!sm,H!%w`4J!#Zb/!sj'XQAL!%4m&SHY!sX&CS!$<_-FT!s\3Z!%vO8!';9&SH[!sa&!s>+!%vO7D!%vO8H\!uO&!+8V%H]!uO,LO2SH^Q!'?z'BO!sc3_QEo!#NE,!#JO$!#JK1Bzf1!#H}+!#HN+!#Cl>D9!$8e2!%VK'EPO3SH`Q@aO3Q@!#Fc+!#BTF!tv'F!#@e%0!$0U$!#~Q$!s:+!#8_$af!#8W+!#?N-f0!vo&F!#3A$PO!'T<$!#<v$A!s+$B!s+$Cp!$,},!s+$E!s+$Fp!$,\iQF6f6O6QF1QF;QF@Q!#;0$DU!u[&24!+4j%SHb!#ph-!-;b$!#:v$!sY%!$$H'WO2SHc!sf+QH!uy%f0!sW,8QH7Q!#6Y$!#3x2HEQHGQHIQHKQHLQHMQ!~T<HOQHPQHRQHSQHTQHVQHWQHXQHYQ!{X2H[QH\QH]Q!z+0!z%3PQ1C!wx$!yvH!#JH$H`!yW$SHd!$9s,iQ!$9h,!ykA!vE-!%3X%!yj%W!yJ,f0!y:%!'ZD$!y:~!y:=:f7O6QF8f5!yA&<QF?!yA1yQHbQ36!xR~!&,U%35!&,U$!#3V$3!$;:'!tK&!#3[$e!s/%!&,]/35!&,]?36O2SHf!#J4,5!#5,+?O2SHgQH^!#882N!#887h!#9#+!|I$iQHU!#8-2L!#6I7jQAL!#~['Hk!#8-&X!&0n1!#|{%!sd3l!#868!#7^&SHm!#86/D!#86&C^!sn1n!u6&!&hV%Ho!#7w+N!&/H$!u@/P!#v?/!sj'pQ>AQ!#|d&Hq!&/D:V!#lm$QO2SHrQ!$&%-Hr!uZ&Q2=!s3'SHs!#p&,HtQ>F!sA%QCVO3SHu!#p$+Hs!y0%Hs!sm&SHv!&/F7W!tP%RO!&vw$SHweSHxQHw!&'m+!u{$y!#z:/!&'p'!#oe&!%E3$O2QDh!tq/z!&'f+CQCZO3SH{QDi!&'Q/!t,$|eSH}QH|!&/:+L!w}+~!&/=2M!&/=7M!&/=5!s:'SI0!te-I1!&/@+!sH%QC]O3SI!+lD'wQI!&m5%I!+F;'I3!&/</N!t%+4eSI5QI4!vP&!+IC%I6!#uQ/Z!u$,?7O2QBS!t_/7!vF&Z!tZ,8!tZ,!&j~$yQB!&/v&SI9!va,!+I,%I:eSI;QI:!tU&!%Ee%I<!#{3/`!#Wq'QDn!#vv'!%EV%I!$n`,SI>!tb&`Q2?QCbO3SI?!v>-!#zw%I!#zw&SI@!tb,!%E\$SIAeSIBQIA!&/B,Q!&/;0K!&/;2HfpB1124fL!&/;$He!'5yB!&'&6CyQ@?!%2~5IO3QCz!#f[0!+4r+>Q!&&?$!&&=9@I!'Rr+!'RfW!&$8&A^!&]\0!$Yk/8!#f`D!$Y~'a!$YZ/IC!+5118Q@S!&$x~!&$x&{!%+7>!000$SIDO3SIE!&#M~!&#M4!'M-=`O2O3SIFQAg!&#S{ApQEs!$[l<;O6!$Z7b^Q@c!$Vm6!$Wo[A{!%}}'!%|J'!#fGM!tGW!#kI%^!t<K!'G#b{QB5!#Ew,!s^O7!$YA,!zAIHdQ@cQ!%|h$D;Q14Q34O1!z0-!$Z-~!s+$}!#6>A!#i]'!%{u'?f8O2SIG!#hr/!#jI1b!&aU2!#8h$!+nI$f:!%%4%!$Z-$!-g4'!'F<%QD5O2Q!#i^$H0Q1yQ24!#iH%D!#PA%!#FN,!s+P!$YxU!s+$}!$Y~4\!$Y~-Q1F!s=-@pO!%z+&i!uH%!$6-'!sW$!sO'p!$6[$=!sO-Ds!s3$!sT$f9f<fbp+02!-9q$p+02Kp+02Op+02SO!#Kx$!#Lb$!$YR$!$ZJ$!%y>7!vc&!#>9%!vf0!%x|~!%x|Kp!u6,!%xde!#NM-=QF>g01lA!#FS$!,$L330Q1OQ!8|$,p+031QHcO4Q1Y!$_J%p+01E!#O;%!$_R,AO2SIH!s]$F!#X'%!+tM%!s@$I!#OV$fdQ>@ftO6p+02mp+02lg01mS!t7'Q1Y!#a7-7O2SIJ!#_i-!s8$K!tW$!t:$EQ!,2S/3=!$bt'g01n!$K`$!u[$B!#Yr$yf1Q!-sS%ILQ29g01o?f1O1!s2$20T!tM/9!#ZP%!sA$1cQ@~f1O2g0234!s2&!s$%!#ky+AG!#kb$I!+bq/AHQ!#kZ+INQ!#kZ+IO!#fY8IMQIN!#fHJAGQAH!#hd&H!#kZEbO4QIO!u+&A6!#kW7!&\E$IP!#dH%!#fT$IQ!uJ%A9Q!#kW$IPO1SIR!#dp+IO1O1SISO2SITO2SIU!uW9!++<$A=QIQQIT!u`KIPQIR!u`&IR!#k^'IO1QIS!s>'S!&aN,IU!u\&HF!#kN1JO2SI!6ZE%HHQ!#kF3!#h2$IWO2SIX!#kF9!s`$!#kF%HO2QIVQIW!#kF`J!tM,!#kF/J!#kF'tO4QIX!#Xu%K!#kC1!&a-$!#k@-KO2SIY!$~?-IYO!%$+:H!xc%Z!sU0!0tC$CHQ!&cr%!#jv=Q!%$/6Q!%$/=!2lp$I[!t?0!0ix$HgQHhQHiQHjQHkQ!#W[1HmQHnQHoQHpQHqQHtQHuQHvQ!#T@$HyQHzQ!#SH$!#S4$H~QI1QI2QI3Q!#Q:$I6QI7QI8QI9Q!#Ou$I<QI>QI?QI@Q!#NK8!'\rK!s%%!&PB1!%X0&Cn!%#g-SI\!%Wh3!%[n'm!$8O%SI]!$6y5!&U1+qO1SI^O2SI_!$6+&I!$6~'SI`!#O\5I_!#O\'!%[N'!%[+/!$8\,!u9'!$7;'!#Op'!&TW2!9DL&O2SIa!&Xw/I^O1SI!1Wv$!#P}0!'0P%6O2SIc!sZ&IbO2SId!%\|1Ia!%]8-!sd%Ic!&UW%!sH+!&Vf1!$8y,!w/,!vn%I`!#R;5!so+!tM-!vu+@?!t_4!&V|+@IQCoO3SIe!tL6!tJ&I\!%Y|N!#R'/6QA_O4f=!#Qn,2!sO8=!s6'PQ1Cf=O2!sZ/!'30$!#Rt$[!s?1!&V=C!s6%D0!%Z60f3!t`-=Q!'~#I!#SPa!'{CC^!zE%!&UL~!&UL5!#U84@dQID!%[wS!%%<V!+Yr$a!#NnHaQ@c!$:;,z!#Nn7!#U1f!tUAdQ@_QD!'u<&Q!'zc$r!&T\f!%0IbgQ@_Q!%09K!%/dfD!#W=`!%/x%!'wk'If!#UwC!%Ybf!uM-!$Bv9:!zIG!#Y:'!&R{<O!%Xm~{pB0137i3I5__x13!s5$I!#UtM!s%2!$@b6=!$@b1!&Rt0B=!$A#4f;!9h8$yf3Q1Sf4!,Q`/!#VG'=O2f@!'su$QDBQ1Ff5f>O2!'ss$!s/%QB>f7O2Q!'s_'<!#V_,1FQDEf=O!&So&@!$AV$IgQIg!$AV+?Q1Sf!4'|1!s:&!3Uc-1Ff!$oV$1yf?!t-$!#WFW!#Wjx!&RZ5!s+$I!#X0@Y!#X08YO!#X0%GC!$iH+!#W~+Y!#K0$X!#sL-!0?{03h!#S%$b!#XI%!6C_%Dr!s3$!sw$fVp+03gf6f9fUf_f`p+03Pfkp!2J>%!&Rx8p+02PO!#W?$!#Xe$!&Rk5!t-%R!wq%R!wq&!#XQ~!#XQO!#XEaILeO3i3J2H!~J$3J!}{$0g024LQIJQ!#VC%O3O8O<Q!$BW/!%4p+3!'58$f0!,h=+!-kE-38O2!#X5-!}H'4!s6$g025]SIhO2SI!0XK%!sE&f!'d8$!2AP$!z%'!s;'1wO3!#F-&p!$/`-!#YT%!tl4!$DP-!%1F,3!#HS$j!u1%II!tL&IiQI!50A/Ij!t[6!s<+!t\6F1!tP,0!vc$QF4O4SIk!vB,IH!v6+@O2SIl!v90@Q1GQAvO1SImO2QF4O2SIn!ta,F4!#ul%o!&`E$Ip!tg,!sB&!#4P%qO2SIrO2SIsO2f1QF1QIlQIsfd!s1$nQIr!$2e~!$2eD>A!%#o'It!$$k+Fb!#8d&yQFeO2QFc!#yH-uQ>F!%#[$!$$?$Iv!vy'w!sP$Q1yQF!+Uj&SIw!#|^%!$%}&IxeSIyQIx!#{$%!$&X$SIz!$$%/QQ!$$%1Q!$$%&!#4;$!s5%SI{!th/!${@&Q!$$6'I}!tj,I{!tj%I!4<'$O2SI~!#{2+!$%X%J0eSJ1QJ0!$$Q+J!#~a&J!'0h3K!$$Q7K!$$Q5!s:'SJ!'M#,SJ4!$$Q+K!$$Q,J5!u,,J!#<R$QJ3!#~u&J6!$$Q/!$&A'J7eSJ8QJ7QBQQ!'lN/!s|&9Q?5!uh,!$$p%J:eSJ;QJ!$#X&!&GA$SJ!$#X0^Q!${e1!/~q&QDk!uG/=!tD&^!$#U'J>QDl!tD,!$$_%J?eSJ@QJ?!#Wm6Q!#@I;!#}`1!#UH'JQ!',=$!#W[$JA!sP&JA!#}wCEqf2Q@S!#PlA6QIC!#}w13Q!%X?$!#PZ~!#PZ1IE!$bm1JB!#IqC!%Vxe!#J]f!#Iff!%zeK!%T:&!%R]$ImO2!#{Q$!%SK'!#I/~!%R^@!#HH0IGf5!#v~9!+:s%3!%R{&9!s6$Q>?!%S,&1Sf9!%RQ$!#3#%1w!sK'24f5!%RQ$8O2!%yK/8Q!%yA,8Q!%y7%!sY%8!vH$QE{!#wY~!#wY-!#FI4W!#4y'!%-&$!#3r%!%/D%JD!#@m-fO2SJEp+03`QG=!sM%!sl+p+03ap+03ef6f]f^p+01Jp!+:G&!+:B$p+02N!%Rg&p!#E]5!#>P&a!v7%!#@X']!#@X-!72X$JF!#Es~!#Es~!#Es4F1QIpQIq!#@&~!#@&DItQIuQIvQIwQ!#>m$IzQI|QI}QI~Q!#=9$J2QJ4QJ5QJ6Q!#;?-!#;/$!#:s$J<QJ=Q!#9{$!#9gU!s%/!$9X9CmO3QC{!${O-!&@M'!$z`+!#j5'IQ!'qf&!#i37!$yZ+!&AB3!#kj+!&Bg'!&I`&E@Q!#fV-!#f\8!&I`4!&D='G{!#l:%O!${56!&FF+!tG4!&Ef+9!&D#,!tL-!+gPYC}!'<Z0!#=;F!#g%,9!#g%;!'>0/C~!$zlH!#<VD!s=;!$:AUIF!'<3~!'<3?!&>s+1O3Q!'<-}D3QAkO7Q!':Z~!':ZP!'8G~!'8GZ!#@sDD9!$=>4O!#b|~!#b|=!#A3D!s%/D<QD>Q!'5t'D@f?O2QD!#a\%!'5:$DDQDFQ!'4_$DH!#T-%DI!#aS+!#@6U!#@Nl!#`=92|!-7N%!#@`'@pO2QJDQDo!#P2+!#@x&QJCQ!#@T+QDpp+03dp+03e!#@\1f6f9f<!#@[4>!#@`0!s?$NO!#=i$!#@e;QJF!vd,!#@G~!#@G~!#@G3BQFCQFDQFEQFFQFGQFHQFIQFJQ!%aq?1a!%aq'?O!&se+!sI,D!sI&VO2SJG!#Rh-QJ!&+p&Q2=!s3,!#IH'>F!s;'!%OC1!t',!:-l%>WO2SJ!3$2$SJ!'<B%J!57J&!su'JQ!sI&!%ON1!su,!/OC%>YO2SJ!$qc%J!/+&%JKQ!%aq2!sI&!%OY-!sr,G!sr&[O2SJ!3mb,!se'QQ!s<'!%Oa,!se,H!se&\O2SJM!sO%J!+I,-Q!s<'!s_2!9^~%!%aq$!sF&FSQFUQFVQFYQFZQF]QF^QF`QFaQFdQ!%]R$!%]-$FhQFjQFkQFnQFoQFrQFsQFuQFvQFxQ!%Y@$!%Y-$F{QF|QF}QG0QG1QG3QG4QG5QG6QG7Q!%U]$!%UP$G:QG;QG<QG>QG?QGAQGBQGDQGEQGFQ!%Q|$!%Qo$GIQGJQGKQGMQGNQGPQGQQGRQGSQGTQ!%NF$!%N9Ef]Q?@O!+Dj0!#Yf%tQDuQ!%L#$!%Hz$!%F>2GlQGnQGoQGqQGrQGtQ!%DY;GvQGwQGyQ!%C\M!#Dz&!+9\$!+9&:1GQ!-rC%JNQ@AO3!sD&JN!$2~-!#]f$O!#ZM&O!#D\JS!#Cs'!#CT%^f7!#Ck,7!#D,/7!$YAD7!+8c$2!sj1!#E47!s6,By!%@\J!%>5~@cQ!,'nd!#\|K!%>50!&3$$!%>55AeQ!%>&=!+40f!#?x$Q!za8!+4967!+49=!|g%!s\'!$z_%4!#43-4QIG!+49/!+3HZ!#?+$f0!%;?&!%;=/!%;;/30O<!v,$!%;6~!%;6~!%;6~!%;6~!%;6XIqe!~l+1EQ!#sv$!#sa3Ih!#sY%!s>&Io!#u1$Iq!#5b$O2e!$PR%!%#{'>!s~+O4i3K2_HpB013Ki3L3STV!s3$L!:NB$n200100001012!s/$0!,Wl$4i3M3AR!#BU$Mi3N2E!wV$3Ni3O2C!${r$Oi3P2R!$|>$PQ!-YG633!$VQ$1bp!,Wm&SJ!90|11!&&m93!&-b-!7_W%SJQ!#_>$J!,BP'!#ve'30QJP!sR%!%oR%JR!+7}-!1|}+yQJR!-YS6np+02g!-YS0!s:%QJQp+037!&-b-ei3Q2W!&3q$Qi3R3_H0!vz$R!w5%!w$+1!w$5012ui3S3LO!sY%S!sS?2!sS$T3SZ!sS%Ti3U2C!s2%U!x6?!t4%V3LVS!sS$V!sSEW3VS!yE%W!sS'1!sS<X3NFA!sS$X!sS+!uc<Y3INC!sS$Y!v8EZ2B!,$|$Z!sRE[2B!$4M$[!sRE\2B!#~6$\!sRE]3LOW!sS$]!sSE^2L!|g%^!sRE_2C!y9%_!sRE`3LEN!sS$`!sSEa3SP!y,%a!sSEb3FR!y,%b!sSEc3STK!sS$c!sSEd2M!$]v$d!sREe2A!v&%e!sREf2F!y'%f!z+Eg2F!y'%g!s~Eh2F!y'%h!sREi2F1!sR$i!sREj2S5!sR$j!sREk2S!uR%k!sREl2S!uR%l!sREm2S!uR%m!sREn2S!uR%n!sR=i3o4HW16!sN$oi3p4D!z_'p!t0Eq3DLO!sS$q!sSEr4DPO!z`%r!sTEs2CL!sR$s!sREt3AC!#49$t!sSEu4DRNG!sT$u!sTEv4DAT!#5j$v!sTEw2H!tV%w!sREx3AP!|e%x!sSEy3MO!}f%y!sSEz3GZF!sS$z!sSE{2!x]&{!sR'!};=|2F!~;%|!s~E}2A!s2$3}!sRE~2E!sR%~!zg>402PVpB0140i412LP!s2$1i424ST9!{#$42i433MI!{\$43i442WM!s2$4i452MU!s2$5i462H!zG$46i472HW!s2$7i482m!sb%8i491!t0%9i4:1!sT%:i4;4rest!s4$;i4<2dp!s2$<i4=4file!s4$=i4>1r!s1$>i4?2Σ!s2$?i4@1m!s1$@i4A1s!s1$Ai4B3vsh!s3$Bi4C1f!s1$Ci4D3s!,>M$4Di4E4rsav!s4$Ei4F2t!tH%Fi4G3us!s3%Gi4H2lo!s2$Hi4I3Σ!vw$4Ii4J3m!w8%4Ji4K4s0!u=&Ki4L1c!s1$Li4M2f!te%Mi4N1i!s1$No").
Qed.

(** The probe store's page as one writable stack range (cases 3 and 8: one probe at sp1 - 4192). *)
Lemma probe1_stk : forall (m1 : mem) lo sp1 (jp : list byte), lo <= sp1 - 4192 ->
  stk asegs m1 lo (sp1 - 4192) -> rw_cells asegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] -> stk asegs m1 lo (sp1 - 96).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#%wcp%1p'2g002BS10g002eS11g003CS12Q!s%1g003hS13O1O1O1S14!s,%5O1S16O1S17O1g004MQ10Q11Q!sG'8O1pB1000g006:S19Q19g000OS1:Q18!s[$9VS1;f2g00=aS1<f1g00:2S1=!tR5:PS1>Q1>Q15!tX%!s$,S1?O2S1@O2g00BCS1Ag00?jS1Bf4f3Q1<f2Q!sI%CO4g026mQ1Bf5Q1<f3!s?$g00<AS1Dg028;S1Eg029Hg00F3Q17g00SOS1FO2O1S1GQ1DQ!sH$:US1Hg00I:S1IQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00IY!$\'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1Jf2O2g00>>S1KQ1EO1O3O3O4g02;bQ1Bf6Q1<f4!%`q%L!%`/$Q!%`8&Q1HQ1Jf3O2Q!sd-S1Mf0O5Q1A!sg&Lg00V]S1N!s1%j`S1Og02=8Q1M!tW$2!t?$>Ig00X1S1PQ19Q1<f5Q!%c33Q1>Q!%d]&!u<,QO2S1RQ1N!s\&!t{$SQ1O!$-o<J!v&5TO1S1UO2S1VO3S1WQ!tW&!t#%S!t[72Q16!sm3XO2S1YO3g01F5!sg$9!sp%O1Q19f0i201xpB0120!s>-Q19g02?4!s9%f1f0O3O1i211y!sR$1!sX'RQ1Rg01CmS1Z!tm%O2Q1VQ1Yg01G<!t?'!s%/N!tF$!sg'!s19N!sS'Z!tX&R!tc+@5Q1N!t`$2O4O2i221m!s]$2i231n!s1$3!v?$S!se%Q1SO2Q1UQ1Xg02@Yg0000S1[!ta-O!s%$!tY9[!sl'Of0O1O2!s>'TQ1X!sA'XO2O<OBO!uf%Kg01K2S1\O1Q1:Q1\O1g01RjS1]!vk$O2g01SHS1^!w5$g01W8S1_g01TJS1`!s;'U5S1ag01UTS1bQ1bg01V4S1cg01W\S1d!v,$1g:S1e!s1%YQS1f!tP$3O2S1gg01XGS1h!s9$!zS$i!xv$[_g01\i!s=$e!s+$gQ!sL&!zi$jO3!s6'XO2!}6%1Z4S1kO7g01]LQ!ts&Q1cO2S1lg01]nf0f2Q1Zg01^`S1mg01_@S1nO2!yZ$!s6$`f0f2O2Q1nO3dg01`L!t3$Ff1O3O4S1oi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!zK%7!sr$!}c'0!uh$!}:&0!uO$!uD&pB1127f0f6O1i287__arith!sx$8O4Q1Wg01kc!sn$!sd$6!v5&pQ1UO2!s>$AQ1Bf!t6$7!sC&qf0O4i291z!t[$9f1!sa&!w>$rf0O6!s]&8Q1pQ1rO4g02A>!so$f8Q1q!st&QO2f4f0!zX'KQ!y]2Qn!s>$!y`$2O2f!yq$L!wU$O4Q!yi,Sf!wl,aQ!yW$Q1cQ1_!s=9d!xv%g01XjS1s!y/'!ye%2!#5;$2S1tQ1jO3S1uO4Q1kO7S1vg01=7Q1b!tD$VT!t,9v!tGBuQ!tB,tQ1iO3!t/&O7O8Q1lQ1o!y&%!xv%!xm%!xe%i2:4__x!}N%:!vV';f0Q!%s,%9;Q1;f1Q1CO2Q1;Q1C!%s-%QO2O2O2!%ti$!y,%!s+$:f0f8f9f6O3!y+&8i2;2SF!s4$;i2<1H!s1$<!s7'=3FR!zD%=i2>3ST!s3%>i2?2LP!s2$?i2@2jp!s2$@i2A3sp!sK%Ai2B2lo!s2$Bi2C2m!s>%Co").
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
  ltac2:(KReplay.run1z (kr_t_HarnessVlaW ()) [] "#3K6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002BS13g002eS14g003CS15Q!s%1g003hS16O1O1O1S17O1S18O1S19O1S1:O1S1;O1S1<g004MS1=Q13Q14Q17!sW%>O1S1?pB1!ta$@g004oS1Ap,2RTO1g006:S1BQ1BQ1<Q11Q1<O1Q!s7&1Q!se%C!u$$Q1@Q!s_+Q1=g006Xp,3ptrp,2DSp,2ISO3!se0B!s4&@!s%'CQ!tJ/9;S1Dg009VS1Eg00:2S1FQ16O1f5O2Q1Ef5Q1F!v''!uc$GO1S1HO1S1IO2O2g007eS1J!tp$!t[3!w4&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!ud$p,5cr_ofp,4hpotfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7O[g00;5S1Kg00<AS1Lg00<aS1M!w&%O2S1Ng00=AS1O!s9%g00=aS1PfA!vX-!yc,:PS1QQ1QQ19!yi%!s$,S1RO2Q!s`9!sX$!zC$S1S!sY/TO2O4g00>>S1UQ1NO1S1VO3f=f6O3g00>^S1Wg00?jS1Xf>f7O3g026mS1YQ1Xf8Q1PfCQ!tH%Lg028;S1Zg029HS1[g00F3S1\Q1;g00SOS1]O2O1S1^Q1LQ!sN$:US1_g00I:S1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@g00IYS1a!$\-$bO1S1cO1S1dO1S1e!$]'2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$qS1f!%ew$UQ1ZO1O3O3O4g00X1S1gQ1Cg010`S1!%d&$f5O2g011nS1iQ1>g02BNQ1PQ1PfDQ1FQ!%fQ$jO2g00CMS1kf:O1O2f:g0147S1l!sl%?O2O3Q!sz'!s4$O3Q1gQ11Q1NO1g00d=S1m!sF%6O2Q!s2'@!s`%!sP%!%dh$0O2S1nO1S1og00^4S1p!sR%7O2Q!s2'A!s^+Bg00[US1q!s?%8O2Q!s2'BO2O3g02Ca!s6%9g017iS1rQ1;Q1\!s+$!ub$H!%e+95!%e/%!v~1sO2Q1kf>O1O2O2O2fLf=f<O6g02E1!uP+D!t|-!s2$!tD4IQ!sq'?!sq+>f=O5Q1KQ1LQ1NQ!%g`,V]S1tfJQ1jO2Q!s0%F!t|17!tq,uO1S1vO2O4Q1VO3!s}$3Q1WQ1Xf?f>O3g00A7S1w!s7$O2Q!%fq$@Q1tfM!t1&LQ1ZQ1[!u%0M!u%+C!u%&1!z#-4f=Q!%l]~!%l]wXfWfVfUfTfSfRfQfPfOfNfMfLfK!%ly-O[Q1Dg00D`S1x!uY1!uO/!te$!tT92RTfT!t;%!vR$M!sg%Q1B!%jW$y!w0%fRO2S1zfQfSO@!tB%FYS1{!sg'UO3Q1D!ur'!sv$LfUfKQ1zg00GdS1|O7Q1DQ!tu^J!vR,fW!zC'0fNQ1`Q1aO1O4S1}O2S1~fLfKg00J8S20!xb5!x$5fIO6!yh+fOQ1TO2S21O2S22!ui/KIS23Q1X!yc:!y^j!xS$HfIOB!tD%LXS24!t<3fIO4!sE%MkS25!sE=O=S26fKfR!yX$PO5!s=%PSS27Q1XfKfGg00Q`S28fFO1!s]'RnS29!%w>&DQ1EQ1]f0O2S2:g00SmS2;f0Q!%vQ$i201xpB0120S2<fF!xz$Q2;Q1]g00TIS2=Q1BfFO2S2>O2S2?g00UTS2@Q1XfLfHQ!sG%GO2O4!%yo$!yc$!|O&Q1~fLQ22fGQ2>!u6$!t&%fGO2!tj't!sC%2fS!s:%2;Q2>g00W:!#4?&6O1O1!s3$Q!s%-!#6G'S2AO1S2BO2S2C!sj$g00WWS2D!#7v$fOQ1PfR!uh%3!s:2!t0%u!sn%EO2O3!th&!#8X%XKS2FfO!sO$9O1S2!u0$]!vF%!sK$Q2F!so&8O1S2H!sF/!uU$Sg00XkS2IO2fR!un/RQ2HO2g00ZCS2J!ut+1]fNO2S2K!t10N!t1$:O1S2L!t14NQ1jO2S2MQ1P!#:L'!{p$Ng00\cS2OO2S2P!t2&!s]$2M!#:C6!s%8!w:+5!wI1!s%42A!vg%Q!#;'32R!s93!s$5S2!xq$E!tfL!to5!s%J!se2H!tP,TO1S2UO1!s$aS2VfNO2!x[&!#6i%JfK!wz&w!}t$!zi'BCS2W!~-%SQ2!}}%!xf$o!#>-'J!#<-%nQ1}!s;+!xN$X!#AP$!y?'!xj'JO2Q2N!s@$g00_ES2Yg00__S2ZQ12fX!z5$`?S2[!#7%&fY!t~+EQ1tQ1Pg00`VS2\!t<-]Q!s5'JO2O2!#;9&IO1O2Q1tg00agS2^g00cBS2_!#43&t!#3U$caS2`Q12Q1B!#;{&fXO4O5!tH'2YQ2ZQ1N!#A&'!t4$Q2[!s=2!tZ$aO2S2bg00eLS2cfY!#>~$!u7&2P!#3U'Y!sf'nQ2!un%fdS2d!s0$h9S2e!s['g00iKS2fQ2]!v#-g00j`S2gQ2bO1g00k@S2h!sc$lWS2i!t3&?g00mgS2j!ui&!s/+!wF$nAS2k!#B]-f1f0O4S2l!#;{+fZO1!~1'f1!x`%!~:$J!#6a%IO2S2mO2S2nQ1t!sh$2S2o!#Cn$i211npB0121O2i221p!s3$2O2!#7;'!te$D!t/&Of0O2Q!#8W$tfOQ1j!sn%!um/nXS2p!#5Q%!&+@'2qO2!}VW!~^IrO2S2s!tj/Q2sQ2H!tk%!w<$o8S2tg00oQS2u!y$+VO2S2v!|%+!s5$wQ1PfQQ1TO2f1O4O1!v%%pB1120!|A'C!#K+'!w8$iQ1>fM!s-%g012KS2xg013ZS2yQ1PQ!#Kg&!z@$zfO!v'&7O1S2{!#F<$h!sH+O3!}S&g015FS2|fMO1!wG&RQ2zO2g016\S2}!#>B6!uj'!s$k!tG$!#CI\A!#CI,X!#CI+O!#CI+O2fMfCQ!#C>IJ!#C>,Q1PfP!#J$'FO1O2S2~O2fRfTO@!#Et-XfMfMfLfC!#FZ%!~C$V!#Ev$!#Cf~!#Cf&MfCfIfJOB!t?$6fCfSfPfOfQ!#@k%j!yh$C!#Lm%D!uR&Q!uR+G!uR$30!#L|&_g02F@S31Q1t!sF&Q2LO2O!~=$!#Ly-i232jv!~4$!#@1&!#9N%AfC!#C=%WQ1XfCfTQ2~!#9<+B!zs+AO2Q2~!#3k%<Q!|M-LO!#Pj+LO2Q30!#Pm$f0O2S32O4Q2t!~y'PfR!&7&%!sH$!uF$3!}g$Q33!sE&TO2S3!{$%1!sa-tfS!#@7$35!sd&2O2S36!sd&6!sH&v!zq&1!u6$?fGf3O1fPf3O1O3!}{+!s+/!~/$!ut$LfCO3!{c5f0!{b_VfYfXfWQ!#Mi'TO2fSfU!zZ$!wN+WfX!#Ma0ZfYfOfXfN!s\&UO2Q!#MceM!}@-Z!}@,Q!#Mc,37O2S38fOfN!}FKL!}F+34O2S39fTfV!uW%!|g~!|g+OfNfKfL!|g&!#MJ4L!{7%!#ME5!s@'6fNfUfRfQfS!}C&7Q1XfNfJQ28fI!#M6%Q!#M1$2<fI!#LZ,Q2mO2S3:Q!#LF$OfK!#<c%JO2S3;!#LI738fOQ39fJQ2m!#LI-J!#<4'2nfV!#>^%;Q2mQ!#Kd%Q!#K_'RQ1PfU!#K_0!s:&!#KR3!#K,$!#KE8UQ!#K=5VQ2IO2!z3%!s:'!sO&!#K30Q!t42QQ!#K$5Q!}o&<!#K$-WO2S3=Q2OO2S3>!uS,EQ3<Q!#IC&2VfQO!#G11MfN!#G1-N!sa&!}x$NfVQ34!#G+6MO!#G+&37!s;+!tR$?!#G+8MO2Q3=!xV&!#E2$2f[!#E$$!#Fu&\O!#Fu1!#Fa'!t$$@!s5+MO!#Fp,L!#Fp%Q2^Q!#Ff0Q!#Fa3[!#Fa?!s}$!#Fa4WO2O2S3AQ2cf\!#FY/3>!yl+!#FY,3?O2Q2dO2Q!#FO+Q2fQ3@!uT/2gQ3AO1Q2hO2Q!#F;&3:Q!#F66Q!#F1$!#Ez/]!#Ez/!wV$!y4$M!|=&L!uC%!#Ek%!#Ef&!#Ea@R!#Ea/R!y~&B!w]12pfRQ2qO2Q2rO2S3C!#DR/3C!#DR,Q2t!#:y-YO2S3D!yE+!s5$EQ1PfT!#DHK!u^$iQ1>fP!s-%Q2xQ!#D>0!yB$FfRO2Q!#D61W!#D6,Q2|fP!#D1'UQ3FO2Q!#D+5L!#D+y!}4&XfY!#:G0[fZfPfYfO!#:G%!yv$!#:GdN!#:G,[!#:G+R!#:G-GO2S3HfPfO!#:GJM!#a#-S!#?R%IO2S3JfUfW!#:Q~!#:Q0PfOfLfM!#:Q;M!#:Q;!s@'6fOfVfSfRfT!#:Q-OfKQ28fJ!#:Q3J!#:Q-3;O2S3K!#:Q%PfL!}:&K!#_q93HfPQ3JfKQ3;!#:N-K!|v-!sC%2fW!#3g%;Q3;!#:U4SQ1PfV!#:U0!s:&!#:U7S!#:U9V!#:U6W!#:U$V!td/V!#:U6RO2S3L!sw0R!#:X33B!#:N-XO2S3M!#:N%N!uL,!sN$!#:N,R!|@3NfO!#:N-O!sa&W!wt%WQ3I!#:N6!t0$!#:N$G!s;+!tR$O!#:N8NO2Q3M!#:N1\!#:N0]O!#:N:!t$$!s5,NO!#:N,M!#:NM\!#:N?!#]m$!#:N3!tK$QO2S3RQ2cf]!#:Q0N!yh+!#:Q-O!#:Q9P!uW/2gQ3R!#:Q3K!#:QK^!#:Q/!wY$!yj$N!|=&MO2S3SO2S3T!#:WQS!#9z+35O!#:M2S!#:M-U!#:M0U!#:M<ZO2S3V!yD+!s5$W!#DU%!#:MI!uZ$iQ1>fQ!#:M:!wt$XfS!#:M4X!#:M1Q!#:M'VQ3X!#:M8M!#:Mr!t@$!#9n\E!#9n,\!#9n+S!#WQ/QfG!#9hJN!#WQ1T!#T}'J!#T}$YO2fVfX!#WQ0\fQfQfPfG!#<C%!{h$!#WQ~!#WQ1QfGfMfN!#WQ'GfWfTfSfU!#WQ7H!uR&U!uR+K!uR%Z!#WQ'Q!#WL'K!#WL;!#WF6EfG!ye&WQ1XfGfXQ3Y!#WF6EO2Q3!#@%$!#WF1!~p$p!s2,3ZQ!#W<3V!#W<$!#W20V!#>^%[!yo$!#W20W!#EA%\Q!#W$0W!#W$4Kf3O1fT!#W$GPfG!#W$:!v/&Zf[O3S3]!yD/^f]fSf\fR!yD&YO!#BagQ!{q-^!{q,U!#Ba-^O2S3_fSfR!{wKP!#V&+[O2S3`fXfZ!#BW~!#BW0SfRfOfP!#BW;P!#BW;!s@'6fRfYfVfUfW!#BW-RfNQ28fM!#BW3M!#BW/SO2S3a!#BW%SfO!#9@%NO2S3b!#BZ8_fSQ3`fNQ3!#WC&!#x+$EQ3TfZ!#;b%;Q3S!#BL4VQ1PfY!#BL0!s:&!#BL7V!#BL9Y!#BL6Z!#BL$Y!#:[,!sO'!#BL0U!t42U!#U{6U!|`&c!#BS-!y8$d!#BS%e!uS,EQ3c!#BS-UO!#BS1QfR!#BS-!#|%%!#3K$RfZQ3[!#BS6QO!#BS'^!s;+!tR$f!#BS8QO2Q3d!#BS1_!#BS0`O!#BS:!t$$g!s5+QO!#BS,P!#BSM_!#BS?!#Y7$!#BS3[O2O2S3hQ2cf`!#BP0e!yl+!#BP-f!#BP9g!uT/2gQ3h!#BP3a!#BPKa!#BP/!wV$!y4$Q!|6&P!uC%!#BJOV!#U{/V!y~&iO!#BT2V!#BT-j!#BT0j!#BT<]O2S3k!yE+!s5$lQ1PfX!#BTK!u^$iQ1>fT!#BT:!yB$mfV!#BT4[!#BT1T!#BT'YQ3m!#BT8P!#BTu!#:,'_f^fTf]fS!#:,%!yc$!#:,dR!#:,,_!#:,+V!#:,-nO2S3ofTfS!#:,JQ!#Uh-W!#>0%pO2S3qfYf[!#:7~!#:70TfSfPfQ!#:7;Q!#:7;!s@'6fSfZfWfVfX!#:7-SfOQ28fN!#:73N!#:7/bO2S3r!#:7%TfP!}#&O!#Uh:ofTQ3qfOQ3b!#Uh-O!|c-!sC%!#dd$!sG%3b!#:B4WQ1PfZ!#:B0!s:&!#:B7W!#:B9Z!#:B6[!#:B$Z!td/Z!#:B6VO2S3s!sw0V!#Uh4i!#:;-\O2S3t!#:;%u!uL,!sN$!#:;,VO!#:;1RfS!#:;-!$,C&W!wt%[Q3p!#:;6!'-9$Q1nQ3n!s;+!tR$v!#:;8RO2Q3t!#:;1`!#:;0aO!#:;:!t$$w!s5+RO!#:;,Q!#:;M`!#:;?!#X|$!#:;3!tK$xO2S3yQ2cfa!#:>0u!yh+!#:>-v!#:>9w!uW/2gQ3y!#:>3r!#:>Kb!#:>/!wY$!yj$R!|=&QO2S3zO2S3{!#:DQW!#Uh,!#mn12pfW!#::-|!#::0|!#::<^O2S3!$7\+!s5$~!#DB%!#::I!uZ$iQ1>fU!#:::\O2S40fW!#::4\!#::1U!#::'ZQ40!#::8Q!#::p!t>$!#9l\I!#9l,`!#9l+W!#Uf/UfK!#9fJR!#Uf1X!#S:'NO1O2S41O2fZf\!#Uf0`fUfUfTfK!#<A%!{f$!#Uf~!#Uf1UfKfQfR!#Uf'Kf[fXfWfY!#Uf7L!uR&Y!uR+O!uR%2!#Uf5O!#UfOI!$@V&!$@D&\Q41!#Uf6IO2Q4!}b'<Q2uQ2aQ2XQ42!#UT4Z!#UT6Z!#>J$4!#T=$!#UT0[!#Dr$44!#UT1[!#UT4Of3O1fX!#UTGTfK!#UT8!xv+af`fVf_fU!xv&\O!#B9gU!{K-b!{K,Y!#B9,45O2S46fWfV!{QKT!{Q+43O2S47f\f^!#B/~!#B/0WfVfSfT!#B/;T!#B/;!s@'6fVf]fZfYf[!#B/-VfRQ28fQ!#B/3Q!#B//zO2S48!#B/%WfS!#8p%RO2S49!#B2746fWQ47fRQ3z!t?%!#nb%EQ3{f^!#;:%;Q3z!#A|4ZQ1Pf]!#A|0!s:&!#A|7Z!#A|9]!#A|6^!#A|$!$Eq-!sO'!#A|0Y!t42Y!#U@6Y!|L&:!#B'-_O2S4;!#B'$4<!uS,EQ4:!#B'-!$JH+!~p&UfV!#B'-!$$m&!|_$Vf^Q43!#B'6UO!#B'&45!s;+!tR$=!#B'8UO2Q4;!#B'1c!#B'0dO!#B':!t$$>!s5+UO!#B',T!#B'Mc!#B'?!#XT$!#B'3_O2O2S4?Q2cfd!#B$/4<!yl+!#B$,4=!#B$84>!uT/2gQ4?!#B$248!#B$Ke!#B$/!wV$!y4$U!|6&T!uC%!#AzOZ!#U@/Z!y~&@O!#B+2Z!#B+,4A!#B+/4A!#B+<aO2S4B!yE+!s5$CQ1Pf\!#B+K!u^$iQ1>fX!#B+:!yB$DfZ!#B+4_!#B+1X!#B+']Q4D!#B+8T!#B+~!#B+SV!#9_,c!#9_+Z!#9_-EO2S4FfXfW!#9_JU!#Tr-[!#=N%GO2S4Hf]f_!#9i~!#9i0XfWfTfU!#9i;U!#9i;!s@'6fWf^f[fZf\!#9i-WfSQ28fR!#9i3R!#9i-49O2S4I!#9i%XfT!|Y&S!#Tr94FfXQ4HfSQ49!#Tr-S!|=-!sC%!#c[$!sG%49!#9t4[Q1Pf^!#9t0!s:&!#9t7[!#9t9^!#9t6_!#9t$^!td/^!#9t6ZO2S4J!sw0Z!#9w34@!#9m-`O2S4K!#9m%L!uL,!sN$!#9m,ZO!#9m1VfW!#9m-!$$1&W!wt%_Q4G!#9m-2w!#9d&E!#3E'!tI$M!#9d8VO2Q4K!#9d1d!#9d0eO!#9d:!t$$N!s5+VO!#9d,U!#9dMd!#9d72v!#9[6!tB$!vd$PQ2cfe!#9^0L!yV+!#9^-M!#9^9N!uN/2gQ4P!#9^3I!#9^Kf!#9^/VO!#9^&V!|'&UO2S4QO2S4R!#9dQ[!#9/+44O!#9Z2[!#9Z-S!#9Z0S!#9Z<bO2S4T!y;+!s5$U!#Cb%TO2S4V!#9]F!u]$iQ1>fY!#9]:!ww$W!$Eh$!#9]0`!#9]1Y!#9]'^Q4W!#9]8U!#9]n!t<$!$QZhd!#9[+[!#Ta/Y!$>3LV!#Ta1\!#R5'R!#R5$XO2f^f`!#Ta0dfYfYfX!$@f'!{g$!#Ta~!#Ta1YfOfUfV!#Ta'Of_f\f[f]!#Ta7P!uR&]!uR+S!uR%Y!#Ta5S!#TaOM!$:^&!$:Q&`Q4X!#Ta6MO2Q4!$Wm$!#Ta%3QQ3OQ4Y!#Ta4^!#Ta6^!|1&Z!y]$!#Ta0_!#D;%[!#Ta1_!#Ta4Sf3O1f\!#TaGXfO!$[9tX!{#-e!{#,\!{#0ZfY!{#KW!#T7+VO2f_fa!#AI~!#AI0[fZfWfX!#AI;X!#AI;!s@'6fZfaf^f]f_!#AI-ZfVQ28fU!#AI3U!#AI/QO2S4\!#AI%[fW!#8D%VO2S4]!#AL6!wB-f!wB,]!#Ex-^O2f!%2i&4ZO2fVQ4!$e[%!#mY%EQ4Rfb!#;9%;Q4Q!#Ai4^Q1Pfa!#Ai0!s:&!#Ai7^!#Ai9a!#Ai6b!#Ai$a!#:2,!sO'!#Ai0]!t42]!#T_6]!|J&_!#Ap-cO2S4`!#Ap%a!uS,EQ4_!#Ap-!$Db+!~n&YfZ!#Ap-!$#Q&!|]$ZfbQ4Z!#Ap-3E!#Ap&!$&p+!tI$b!#Ap8YO2Q4`!#Ap1g!#Ap0hO!#Ap:!t$$c!s5+YO!#Ap,X!#ApMg!#Ap73D!#Ap6cO2O2S4dQ2cfh!#Am0a!yZ+!#Am-b!#Am9c!uK/2gQ4d!#Am3\!#AmKi!#Am/YO!#Am&Y!|O&XO!#TMT^!#TM/^!yl&!#FF12pf^!#Aq-f!#Aq0f!#Aq<eO2S4g!y<+!s5$hQ1Pf`!#TMK!u^$iQ1>f\!#An:!y9$if^!#An4c!#An1\!#An'aQ4i!#An8X!#Anr!#7z~!#7z&\f[fXfY!#7z;Y!#7z;!s@'6f[fbf_f^f`!#7z-[fWQ28fV!#7z3V!#7z/]O2S4j!#7z%\fX!zQ&W!#RE8!#7w,g!#7w+^!#7w-kO2f\!#VA+_!#?-%lO2fWQ4]!#Rz-W!zj-!sC%!#a=$!sG%4]!#874_Q1Pfb!#870!s:&!#877_!#879b!#876c!#87$b!td/b!#876^O2S4m!sw0^!#Rz4e!#80-dO2S4n!#80%o!uL,!sN$!#80,^!z:'3]!sn$w!x9$!sV&W!xF%cQ4l!#7}/W!#7}&!$5P+!t>$p!#7}8ZO2Q4n!#7}1h!#7}0!$781!#7},!t$$q!s5+ZO!#7},Y!#7}Mh!#7}8V!#7}6!tB$rO2S4sQ2cfi!#8$0o!yK+!#8$-p!#8$9q!uN/2gQ4s!#8$3j!#8$Kj!#8$/ZO!#8$&Z!|U&YO2S4tO2S4u!#8-Q_!#Ro,[O!#7|2_!#7|-v!#7|0v!#7|<fO2S4w!y;+!s5$x!#Ar%!#7|I!uZ$iQ1>f]!#7|:!wt$y!$BY$!#7|0d!#7|1]!#7|'bQ4y!#7|8Y!#7|l!t:$!$NBhh!#5T+_!#Ji/]!$;5LZ!#Rj1`!#P>'V!#P>$zO2fbfd!#Rj0hf]f]f\!$=h'!{b$!#Rj~!#Rj1]fSfYfZ!#Rj'Sfcf`f_fa!#Rj7T!uR&a!uR+W!uR%{!#Rj5W!#RjOQ!$7`&!$7S&dQ4z!#Rj6QO2Q4z!}^&!#Rj$xQ3vQ4{!#Rj4b!#Rj6b!#:b%|!y]$!#Rj0c!#BX%}!#Rj1c!#Rj4Wf3O1f`!#RjG\fS!#Rj9!xR~!xR+^f]fZf[!#?{;\!#?{;!s@'6f^fefbfafc!#?{-^fZQ28fY!#?{3Y!#?{/tO2S4~!#?{%_f[!#6L%ZO2S50!#?~Aj!}P,a!#?~,51O2f_!#Pw&|O2fZQ4t!tj%!#i^%EQ4uff!#9A%;Q4t!#?f4bQ1Pfe!#?f0!s:&!#?f7b!#?f9e!#?f6f!#?f$!#:M+1t!sO'!#?f0a!t42a!#Pw6a!zW%52!#?m-gO2S53!#?m$54!uS,EQ52!#?m-!$?q+!|{&]f^!t'&w!x6$!sa&!zj$^ffQ4|!#?x/l!#?x%51!#9c'!tI$5!#?x8]O2Q53!#?x1k!#?x0lO!#?x:!t$$6!s5+]O!#?x,\!#?xMk!#?x8k!#?x6gO2O2S57Q2cfl!#?u/54!yZ+!#?u,55!#?u856!uK/2gQ57!#?u3~!#?uKm!#?u/]O!#?u&]!|O&!$@Z$!#?oPb!#Pw/b!yl&8O!#?y2b!#?y,59!#?y/59!#?y<iO2S5:!y<+!s5$;Q1Pfd!#?yK!u^$iQ1>f`!#?y:!y9$<fb!#?y4g!#?y1`!#?y'eQ5<!#?y8\!#?yp!#6_5]!#6_;!s@'6f_fffcfbfd!#6_-_f[Q28fZ!#6_3Z!#6_-50O2S5=!#6_%`f\!y6&[!#O\Ck!#6\+b!#6\->O2f`!#O\+c!#;x$5?O2f[Q50!#O\-[!yO-!sC%!#\C$!sG%50!#6t4cQ1Pff!#6t0!s:&!#6t7c!#6t9f!#6t6g!#6t$f!td/f!#6t6bO2S5@!sw0b!#6w358!#6m-hO2S5A!#6m%B!uL,!sN$!#6m,bO!#6m1^f_!#6m-!#x?&W!xQ%gQ5?!#6m/~!#6m&>!|W+!tI$C!#6m8^O2Q5A!#6m1l!#6m0mO!#6m:!t$$D!s5+^O!#6m,]!#6mMl!#6m8}!#6m6!tB$EO2S5FQ2cfm!#6p0B!yV+!#6p-C!#6p9D!uN/2gQ5F!#6p25=!#6pKn!#6p/^O!#6p&^!|`&]O2S5GO2S5H!#6vQc!#Og,}O!#6l2c!#6l-I!#6l0I!#6l<jO2S5J!y;+!s5$K!#@b%!#6lI!uZ$iQ1>fa!#6l:!wt$L!$=$$!#6l0h!#6l1a!#6l'fQ5L!#6l8]!#6lj!t8$!$Hghl!#5]+c!#Oe/a!$6$L^!#Oe1d!#M9'ZO1O2S5MO2fffh!#Oe0lfafaf`fW!#Oe%!{`$!#Oe~!#Oe1afWf]f^!#Oe'Wfgfdfcfe!#Oe7X!uR&e!uR+[!uR%N!#Oe5[!#OeOU!$2S&!$2F&hQ5M!#Oe6UO2Q5!$xG%!#Oe$4OQ4MQ5N!#Oe4f!#Oe6f!#:k%O!y]$!#Oe0g!#AF%P!#Oe1g!#Oe4[f3O1fd!#OeG`fW!#Oe:!#>k4_!#>k;`!#>k'bfifffefg!#>k-bf^Q28f]!#>k3]!#>k/GO2S5Q!#>k%cf_!#51%^O2S5R!#>nAn!|7,e!#>n-SO2fc!{e&5OO2f^Q5G!#NL%!#e0$EQ5Hfj!#7~%;Q5G!#>V4fQ1Pfi!#>V0!s:&!#>V7f!#>V9i!#>V6j!#>V$i!#6w,!sO'!#>V0e!t42e!#NL6e!y>&T!#>]-kO2S5U!#>]%V!uS,EQ5T!#>]-!#r4+!{b&afb!#>]-!#u/&!yQ$bfjQ5O!#>]-4C!#>]&S!#8H'!tI$W!#>]8aO2Q5U!#>]1o!#>]0pO!#>]:!t$$X!s5+aO!#>],`!#>]Mo!#>]74B!#>]6kO2O2S5YQ2cfp!#>Z0V!yZ+!#>Z-W!#>Z9X!uK/2gQ5Y!#>Z3Q!#>ZKq!#>Z/aO!#>Z&a!|O&!%#s$!#>TP!#wh/ff!yl&ZO!#>^2f!#>^-[!#>^0[!#>^<mO2S5\!y<+!s5$]Q1Pfh!#>^K!u^$iQ1>fd!#>^:!y9$^ff!#>^4k!#>^1d!#>^'iQ5^!#>^8`!#>^n!#6C5a!#6C'cfjfgfffh!#6C-cf_Q28f^!#6C3^!#6C/RO2S5_!#6C%df`!xr&_!#N0Co!#6@+f!#6@-`O2fd!#N0+g!#:C%aO2f_Q5R!#N0-_!y3-!sC%!#YT$!#6X%R!#6X4gQ1Pfj!#6X0!s:&!#6X7g!#6X9j!#6X6k!#6X$j!td/j!#6X6fO2S5b!sw0f!#N04Z!#6Q-lO2S5c!#6Q%d!uL,!sN$!#6Q,fO!#6Q1bfc!#6Q-!#sX&W!xQ%kQ5a!#6Q/U!#6Q&`!|;+!tI$e!#6Q8bO2Q5c!#6Q1p!#6Q0qO!#6Q:!t$$f!s5+bO!#6Q,a!#6QMp!#6Q8T!#6Q6!tB$gO2S5hQ2cfq!#6T0d!yV+!#6T-e!#6T9!#Sb-Q2gQ5!%3\35_!#6TKr!#6T/bO!#6T&b!|`&aO2S5iO2S5j!#6ZQg!#5}+5PO!#6P2g!#6P-k!#6P0k!#6P<nO2S5l!y;+!s5$m!#@F%!#6PI!uZ$iQ1>fe!#6P:!wt$n!$6Z$!#6P0l!#6P1e!#6P'jQ5n!#6P8a!#6Ph!t6$!#N-\Y!#5[,p!#5[+g!#N-/ef[!#N-Jb!#N-1h!#KZ'^!#KZ$oO2fjfl!#N-0pfefefd!$?J&!{^%!#N-~!#N-1ef[fafb!#N-'[fkfhfgfi!#N-7\!uR&i!uR+_!uR%p!#N-5_!#N-OYf[!y[&!$,]%lQ5o!#N-6YO2Q5o!}Z&!#N-$rQ4pQ5p!#N-4j!#N-6j!#:i%q!y]$!#N-0k!#A$%r!#N-1k!#N-4_f3O1fh!#N-Gdf[!#N-:!#>O4c!#>O'ffmfjfifk!#>O-ffbQ28fa!#>O3a!#>O/iO2S5s!#>O%gfc!#4m%bO2S5t!#>RAr!{u,i!#>R-uO2fg!#Ml&qO2fbQ5!y?&!#c@%EQ5jfn!#7b%;Q5i!#>:4jQ1Pfm!#>:0!s:&!#>:7j!#>:9m!#>:6n!#>:$m!#6[,!sO'!#>:0i!t42i!#Ml6i!x|&v!#>A-oO2S5w!#>A%x!uS,EQ5v!#>A-!$4Q+!{H&eff!#>A-!#q|&!y7$ffnQ5q!#>A/h!#>A&u!#8+'!tI$y!#>A8eO2Q5w!#>A1s!#>A0tO!#>A:!t$$z!s5+eO!#>A,d!#>AMs!#>A8g!#>A6oO2O2S5{Q2cft!#>>0x!yZ+!#>>-y!#>>9z!uK/2gQ5{!#>>3s!#>>Ku!#>>/!t7$!xz$e!|O&!$xG$!#>8P!%J?/fj!yl&|O!#>B2j!#>B-}!#>B0}!#>B<qO2S5~!y<+qO2S60Q1Pfl!#>BK!u^$iQ1>fh!#>B:oO2S61fj!#>B4o!#>B1h!#>B'mQ61!#>B8d!#>Bl26fgfnfkfjfl!#6#-gfcQ28fb!#6#3b!#6#/tO2S62!#6#%hfd!xV&c!#MPCs!#5|+j!#5|,63O2fh!#MP+k!#9e$64O2fcQ5t!#MP-!$O,-!sC%!#XX$!#6<%!$+P5kQ1Pfn!#6<0!s:&!#6<7k!#6<9n!#6<6o!#6<$n!td/n!#6<6jO2S65!sw0j!#MP4|!#65-pO2S66!#65$67!uL,!sN$!#65,jO!#651ffg!#65-!#qA&W!xQ%oQ6!&1:/4x!#65%63!{w+!tI$8!#658fO2Q66!#651t!#650uO!#65:!t$$9!s5+fO!#65,e!#65Mt!#658w!#656!tB$:O2S6;Q2cfu!#68/67!yV+!#68,68!#68869!uN/2gQ6;!#68262!#68Kv!#68/fO!#68&f!|`&eO2S6<O2S6=!#6>Q!#L},5rO!#642k!#64,6>!#64/6>!#64<!sU$?!y;+!s5$@!#@&%!#64I!uZ$iQ1>fi!#64:!wt$A!$33$!#640p!#641i!#64'nQ6A!#648e!#64f!t4$!#MN\]!#5Y,t!#5Y+k!#MN/if_!#MNJf!#MN1l!#Jz'bO1O2S6BO2fnfp!#MN0tfififh!$;y&!{\%!#MN~!#MN1if_feff!#MN'_foflfkfm!#MN7`!uR&m!uR+c!uR%C!#MN5c!#MNO]!$'Q&!$'D&pQ6B!#MN6]O2Q6B!}X&<Q2uQ5EQ5CQ6C!#MN4n!#MN6n!#:g%D!y]$!#MN0o!#@b$6E!#MN1o!#MN4cf3O1fl!#MNGhf_!#MN:6fifpfmflfn!#>3-jffQ28fe!#>33e!#>3-!#45$F!#>3%kfg!#4Q%fO2S6G!#>6Av!{[,m!#>6-HO2fk!{1&6DO2ffQ6<!#M4%!#bD$EQ6=fr!#7F%;Q6<!#=v4nQ1Pfq!#=v0!s:&!#=v7n!#=v9q!#=v6r!#=v$!$Va-!sO'!#=v0m!t42m!#M46m!xb&I!#=}-sO2S6J!#=}%K!uS,EQ6I!#=}-!$1v+!{-&ifj!#=}-!#pd&!xu$jfrQ6D!#=}-5;!#=}&H!#7h'!tI$L!#=}8iO2Q6J!#=}1w!#=}0xO!#=}:!t$$M!s5+iO!#=},h!#=}Mw!#=}75:!#=}6sO2O2S6NQ2cfx!#=z0K!yZ+!#=z-L!#=z9M!uK/2gQ6N!#=z3F!#=zKy!#=z/!sf$!xz$i!|O&!$p}$!#=tPn!#M4/n!yl&OO!#=~2n!#=~-P!#=~0P!#=~<uO2S6Q!y<+!s5$RQ1Pfp!#=~K!u^$iQ1>fl!#=~:!y9$Sfn!#=~4s!#=~1l!#=~'qQ6S!#=~8h!#=~j!#5k$kfgQ28ff!#5k3f!#5k/GO2S6T!#5k%lfh!xB&g!#LxCw!#5h+n!#5h-UO2fl!#Lx+o!#97%VO2fgQ6G!#Lx-!%xh-!sC%!#Wd$!#6$%!$&|5oQ1Pfr!#6$0!s:&!#6$7o!#6$9r!#6$6s!#6$$r!td/r!#6$6nO2S6W!sw0n!#6'36O!#5y-tO2S6X!#5y%Y!uL,!sN$!#5y,nO!#5y1jfk!#5y-!#p1&W!xQ%sQ6V!#5y/K!#5y&U!{c+!tI$Z!#5y8jO2Q6X!#5y1x!#5y0yO!#5y:!t$$[!s5+jO!#5y,i!#5yMx!#5y8J!#5y6!tB$\O2S6]Q2cfy!#5|0Y!yV+!#5|-Z!#5|9!$Il-Q2gQ6]!#5|3T!#5|Kz!#5|/jO!#5|&j!|`&iO2S6^O2S6_!#6&Qo!#5M+6EO!#5x2o!#5x-`!#5x0`!#5x<vO2S6a!y;+!s5$b!#?n%!#5xI!uZ$iQ1>fm!#5x:!wt$c!$1_$!#5x0t!#5x1m!#5x'rQ6c!#5x8i!#5xd!t2$!#Lv\a!#5W,x!#5W+o!#Lv/mfc!#LvJj!#Lv1p!#JJ'f!#JJ$dO2frft!#Lv0xfmfmfl!$:K&!{Z%!#Lv~!#Lv1mfcfifj!#Lv'cfsfpfofq!#Lv7d!uR&q!uR+g!uR%e!#Lv5g!#LvOa!$&?&!$&2&tQ6d!#Lv6aO2Q6!&6F%!#Lv%gQ5eQ6e!#Lv4r!#Lv6r!#:e%f!y]$!#Lv0s!#@L%g!#Lv1s!#Lv4gf3O1fp!#LvGlfc!#Lv:7Q1XfmfiQ28fh!#=w3i!#=w/^O2S6h!#=w%ofk!#4=%!u$$i!#=zAz!{I,q!#=z-jO2fo!#Ld&fO2fjQ6^!xk%!#aX%EQ6_fv!#72%;Q6^!#=b4rQ1Pfu!#=b0!s:&!#=b7r!#=b9u!#=b6v!#=b$u!#6',!sO'!#=b0q!t42q!#Ld6q!xP&k!#=i-wO2S6l!#=i%m!uS,EQ6k!#=i-!$0R+!zt&mfn!#=i-!#o\&!xc$nfvQ6f!#=i/]!#=i&j!#7T'!tI$n!#=i8mO2Q6l!#=i1{!#=i0!#nD1!#=i,!t$$o!s5+mO!#=i,l!#=iM{!#=i8\!#=i6wO2O2S6pQ2cf|!#=f0m!yZ+!#=f-n!#=f9o!uK/2gQ6p!#=f3h!#=fK}!#=f/!xN$!xz$m!|O&!$lj$!#=`Pr!#Ld/r!yl&!$6c12pfr!#=j-!s[0Q6r!#=j<yO2S6s!y<+!s5$tQ1Pft!#=jK!u^$iQ1>fp!#=j:!y9$ufr!#=j4w!#=j1p!#=j'uQ6u!#=j8l!#=jh!#5S'j!#5S/iO2S6v!#5S%pfl!x&&k!#LLC{!#5P+r!#5P-wO2fp!#LL+s!#8e%xO2fkQ6i!#LL-k!xC-!sC%!#V|$!#5h%!$%\5sQ1Pfv!#5h0!s:&!#5h7s!#5h9v!#5h6w!#5h$v!td/v!#5h6!z3$y!sw0r!#LL4q!#5a-xO2S6z!#5a%{!uL,!sN$!#5a,!#l6+!#5a%nfo!#5a-!#o,&W!#:J$wQ6x!#5a/m!#5a&!%2N+!tI$|!#5a8nO2Q6z!#5a1|!#5a0!$cM1!#5a,!t$$}!s5+nO!#5a,m!#5aM|!#5a8l!#5a6!tB$~O2S70Q2cf}!#5d0{!yV+!#5d-|!#5d9}!uN/2gQ70!#5d3v!#5dK~!#5d/nO!#5d&n!|`&mO2S71O2S7!#5jR!'AH,6gO!#5`2s!#5`,73!#5`/73!#5`<zO2S74!y;+!s5$5!#?V%!#5`I!uZ$iQ1>fq!#5`:xO2S76!$0?$!#5`0x!#5`1q!#5`'vQ76!#5`8m!#5`b!t0$!#LJ\e!#5U,|!#5U+s!#LJ/qfg!#LJJn!#LJ1t!#Iv'jO!y@$7O2fvfx!#LJ0|fqfqfp!$9%&!{X%!#LJ~!#LJ1qfgfmfn!#LJ'gfwftfsfu!#LJ7h!uR&u!uR+k!uR%8!#LJ5k!#LJOe!$%9&!$%+&xQ77!#LJ6eO2Q77!}T&<Q2uQ6:Q68Q78!#LJ4v!#LJ6v!#:c$79!y]$!#LJ0w!#@2$7:!#LJ1w!#LJ4kf3O1ft!#LJGpfg!#LJ:!#=_&l!#=_-!#3a$;!#=_%sfo!#3}%nO2S7<!#=bA~!{3,u!#=b,7=O2fs!za&79O2fnQ71!#L4%!#`l$EQ72f!$8x%2;Q71!#=J4vQ1Pfy!#=J0!s:&!#=J7v!#=J9y!#=J6z!#=J$y!#5k,!sO'!#=J0u!t42u!#L46u!x:&>!#=Q-{O2S7?!#=Q$7@!uS,EQ7>!#=Q-!$/6+!z^&qfr!#=Q-!#n\&!xM$rfzQ79!#=Q-6!'J4$nQ7=!#7<'!tI$A!#=Q8qO2Q7?!#=Q0p+01@!#=T/p+01AO!#=W:!t-$B!s5+qO!#=W,p!#=WL!tE%!#=Z7~!#=Z6{O2O2S7CQ2c!tn%!#=Z-7@!yf+!#=Z,7A!#=Z87B!uQ/2gQ7C!#=Z27;!#=ZJp+01B!#=]/qO!#=]&q!|^&pO2S7DO!#=ZR!%Nl/fv!y~&!#c24v!#=d-F!#=d0F!#=d<}O2S7!',|+!s5$HQ1Pfx!#=dK!ua$iQ1>ft!#=d:!yE$Ifv!#=d4{!#=d1t!#=d'yQ7I!#=d8p!#=df!#5S%<O2S7J!#5S%tfp!ws&o!#L4B!zx$!#5S+v!#5S-KO2ft!#L7+w!#8R%LO2foQ7<!#L7-!#S]-!sC%!#VO$!#5k%!$$_5wQ1Pfz!#5k0!s:&!#5k7w!#5k9z!#5k6{!#5k$!$I7-!sO'!#5k0vO2S7M!sw0v!#5n37E!#5d-|O2S7N!#5d%O!uL,!sN$!#5d,vO!#5d1rfs!#5d-!#nD&W!#:M${Q7L!#5d/@!#5d&K!{<+!tI$P!#5d8rO2Q7N!#5d4A!#5d3!'E11!#5d,!t-$Q!s5+rO!#5d,q!#5dPA!#5d76?!#5d6!tE$RO2S7S!#5g%B!#5g0O!yb+!#5g-P!#5g9Q!uT/2gQ7S!#5g3J!#5gNC!#5g/rO!#5g&r!|r&qO2S7!|$$U!#5jQw!#55+7:O!#5`2w!#5`-!&sG/Q7V!#5`<~O2S7W!yJ+!s5$X!#?h%!#5`I!uZ$iQ1>fu!#5`:!wz$Y!$/Q$!#5`0|!#5`1u!#5`'zQ7Y!#5`8q!#5``!t-$!#LD\i!#5e0A!#5e+w!#LG/ufk!#LGJr!#LG1x!#Is'n!#Is$ZO2fzf|!#LG/!tK$fufuft!$8?&!{_%!#LJ~!#LJ1ufkfqfr!#LJ'kf{fxfwfy!#LJ7l!uU&y!uU+o!uU%[!#LJ5o!#LJOi!$$c&!$$V&|Q7Z!#LJ6iO2Q7!%~M&!#LJ$\Q6ZQ7[!#LJ4z!#LJ6z!#:v%\!yc$!#LJ0{!#@6%]!#LJ1{!#LJ4of3O1fx!#LJGtfk!#LJ:!#=e$DO!$V8&vfrQ7T!#=[DC!zt,y!#=[-^O2fw!#L0&\O2!su%!#L0$!#`P$EQ7Uf~!#6_%;Q7T!#=C4zQ1Pf}!#=C0!s:&!#=C7z!#=C9}!#=C6~!#=C$!#\z-!sO'!#=C0yO2S7_!sw0y!#L36y!w{&`!#=M,!#J7%S7a!#=P%b!uY,EQ7`!#=P-!$-L+!zJ&ufv!#=P-!#n-&!x9$vf~Q7\!#=P/R!#=P&!&,E'!tL+c!#=S8uO2Q7a!#=S4D!#=S3!#GW1!#=S+!t1+d!#=V'uO!#=V,t!#=VPD!#=V8Q!#=V5!tH&O2S7e!#=V%E!#=V0b!yu+!#=V-c!#=V9d!uW/2gQ7e!#=V2!|3&TO2!#=^NF!#=^/uO!#=^&u!#=^%tO2S7fO!#LGRz!#LG/z!z:&!#c,4z!#=e-h!#=e0h!#=e;!#C7%S7i!yb/!s8$jQ1Pf|!#=kK!ug$iQ1>fx!#=k9!yY+kfzO!#=n2!xT'!#=q-x!#=q'}Q7kO!#=q7t!#=qc!#5G9D!#5G+z!#5G-lO2fx!#K|+{!#8+%mO2fs!xX&!wI$n!#L--s!ws-fsQ7nO!#VI'!#5l%n!#5l4{Q1Pf~!#5l0!s:&!#5l7{!#5l9~!#5l5!tL$!#5o$~!tj/~!#5o6z!t72z!#L14g!#5b1AO2S7o!#5b%p!uO,!sQ$!#5b,zO!#5b1vfw!#5b-!#n+&W!s3$!u+%7m!#5e/b!#5e&l!{%/!tO$q!#5e8vO2Q7o!#5e4E!#5e3FO!#5e=!t1$r!#5e'vO!#5e,u!#5ePE!#5e8a!#5e9!tH$sO2S7t!#5h%F!#5h0p!yt/!#5k-q!#5k9!$D`-Q2gQ7t!#5k9n!#5kPG!#5k/vO!#5k&v!|9&uO2S7!s'$v!#5nQ{!#LK,!'`C12pf{!#5d-w!#5d0w!#5d?CO2S7x!ya/!s8$y!#@1%!~K$z!#5gF!uc$iQ1>fy!#5g=!x9${!$/D$!#5g3A!#5g1y!#5g'~Q7{!#5g8u!#5g^!t+$!#LX\m!#6A0E!#6A+{!#LX/yfo!#LXJv!#LX1|!#J%'r!#J%$|O2f~!vK%!#L[2Efyfyfx!$86&!{z+!#L^~!#L^1yfofufv!#L^'o!tS$f|f{f}!#La7p!u^&}!u^+s!u^%}!#La5s!#LaOm!$$x&!$$k%!vS$Q7|!#Ld6mO2Q7|!}q&!#Ld$~Q6|Q7}!#Ld4~!#Ld6~!|9&~!yo$!#Ld/!uy$!#@V$80!#Lg0!sA&!#Lj2sf3O1f|!#LjGxfo!#Lj8!#=~9F!zc,|!zc0z!#LD&zO2fuQ7f!wv%!#`]%EQ7v!~{&Q!#=Y%u!#=Y4~Q1Pp+01B!#=\0!s=,!#=_7~!#=_8!sX&!#=b7CQ2I!#?:$!#kv-!sX-!#=h0}!t@2}!#LV6}!wj&1!#=r1DO2S82!#=r$83!uh,EQ81!#=r-!$-V+!z?&yfz!#=r-!#nD&!w}$z!u<%7~!#=r/t!#=r%!wi+}!wi,!#7I-!ta$4!#>+8yO2Q82!#>+4H!#>+3IO!#>+=!t1$5!#>+'yO!#>+,x!#>+PH!#>+8s!#>+9DO2O2S86!#>%%I!#>%/83!zD/!#>%,84!#>%885!uZ/2gQ86!#>%9u!#>%PJ!#>%/yO!#>%&y!#>%%!$hv$!#={P~!#Lk/~!zO&7O!#>,2~!#>,,88!#>,/88!#>,?FO2S89!yb/!s8$:!}X&A!#LnK!ug$iQ1>f|!#>,=!y\$;f~!#>,7D!#>,1|!#>,&p!}~$8;!#>08x!#>0b!~r%!'I{-fw!w{&vO2S8<O!#V+'!sT%8!#q#4p!#7`$!vS$C!#5D/!s@1!#5G6!sH%!#5J;C!#5J9D!#5J'C!u1-!sX-!#5J0~!tC1f~!#5J387!#5@1EO2S8!+</%8!+<//87!#5@-~O!#5@1zf{!#5@-!#mu&W!s3$!u2%!v/%@!yv$!#5J-75!#5J2~!#5J8!tk$!+<H9zO2Q8=!#5J4I!#5J3JO!#5J=!t1$!+<Q+zO!#5J,y!#5JPI!#5J774!#5J9!tH$AO2S8B!#5M%J!#5M0>p!zP-!#5M-!+<W98!+<W28B!#5M88<!#5MPK!#5M/zO!#5M&z!|P&yO2S8CO2S8D!#5SP!y5$!#4y+80!wp12!#OJ$!#5O-E!#5O0E!#5O?GO2S8F!yg/!s8$G!#@@+!#5OI!ui$iQ1>f}!#5O=!x?$Hp!#HQ%!#5R4E!#5R1}!#5R-CQ8H!#5R8y!#5R\!t,$!#LZ\q!#Du0I!}f+!w]%!#Dx-}fs!#L]Jz!#L]0p!#9y$!#J$%vO1O2S8!#5K&!vU%!#Lc2If}f}f|!$8e&p!|5'!#Lc~!#Lc1}fsfyfz!#Lc's!tS$!uB$!v;$!yv$!#Ll7t!um,B!um+w!um%J!#Lo5w!#LoOq!$%X&!$%K%!v_$Q8I!#Lo6qO2Q8!+Q:%!#Lo$7RQ7PQ8J!#Lo3!z`%!#Lr4!s>&TO2S8K!z2$!#Lu3D!#@`%L!#Lu4D!#Lu4wf3!$9#%!#LxG|fs!#rd9!#oL%EQ8!w\$G!#5V'8C!#=o7C!uD&F!#=o3!s@,!#=o:C!#=o<F!#=o9G!#=o'F!#5H,!sX-!#=o/p!#Lc,!#M@0L!t'7B!w9&M!#>&1HO2S8!$0F%8!$0F/8M!#>&,p!$-`/!yo&}f~!#>,-!#nL&!wL$~!uH%8K!#={/H!#={1!th&!#=~6!tg$!$0d9}O2Q8!$0d5L!#=~3MO!#=~=!t1$!$0g+}O!#=~,|!#=~PL!#=~8G!#=~9HO2O2S8R!#={%M!#={0Op!z\-!#={-!$0j98!$0j28R!#={9C!#={PN!#={/}O!#={&}!#={%|!u=%S!#=xT!+S0/!s7$!z^&TO!#>,5C!#>,-!+@D08U!#>,?JO2S8V!yn/!s8$W!}v&E!#>,K!us$iQ1>p!#::$!#>0;!yk$Xp!#Hm%!#>04H!#>00!su$!#>3-FQ8!+@_9|!#>3a!x%${!x%&zO2S8YO!#Ui'!#5_%Y!#5_7!#I,&G!#5_3!s@,!#5_:D!#5_<G!#5_9H!#5_'G!u1-!sX-!#5_3C!tF5C!#LV4T!#5R1IO2S8Z!#5R%[!um,!sQ$!#5R0CO!#5R1~p+01@!#5U,p!#n9,W!s6'!uD%!vA%D!#Lb4X!#5e5C!#5e8!tz$\!#5e8~O2Q8Z!#5e4M!#5e3NO!#5e=!t1$!,&&+~O!#5e,}!#5ePM!#5e8W!#5e9!tH$^O2S8_!#5h%N!#5h0[p!ze-!#5h-\!#5h9!'bo-Q2gQ8_!#5h9Y!#5hPO!#5h/~O!#5h&~!|e&}O2S8`O2!#5hTD!#Lb,LO!#5[5D!#5[-a!#5[0a!#5[?KO2S8b!yd/!s8$c!#@m+!#5[I!uf$!#5[&B!#5[=!x?$dp!#HS%!#5[4I!#5[4B!#5[-GQ8d!#5[8}!#5[Z!t'$!#Lf\u!#Lf0M!}j0D!#Lf-!uC$fw!#LiJ~!#Li4E!#Iz'z!#Iz$e!#5d%!vY%!#Li2M!t@$!s'+A!$9O&p!|B'!#Lr~!#Lr0!ur&f}f~!#Lu'w!tV$!uN$p!#M#&F!#Lu7x!uy,F!uy+{!uy%f!#Lu5{!#LuOu!$&A&!$&4,IQ8e!#Lu6uO2Q8!%VB%!#Lu%sQ7qQ8f!#Lu7G!#Lu9G!#Lu%g!zA$!#Lu3H!#A&%h!#Lu4H!#Lu4{!#Lu&E!#LuF!xx&!#Lx91EQ8Sp!#AD$!v1$;Q8`!#>97!#Xg&J!#>93!s@,!#>9:G!#>9<J!#>99K!#>9'J!#5X,!sX-!#>93F!tF5F!#Lr9F!w6&i!#>F1LO2S8j!#>F%k!uz,EQ8i!#>F1!$/@+{!se+!#Ox$!#>I1!vi'!wR'C!uT%8g!#>?/j!#>?5F!#>?8!ts$l!#>?7p!#Oq%8j!#>B4P!#>B3!+{=+!#>B5!t4$m!s8/BO!#>E+p!#F'$O!#>HMP!#>H8i!#>H9LO2O2S8n!#>E%Q!#>E0k!vc$!sr,!#>E'l!#>E9!&+H-Q2gQ8n!#>E9`!#>EPR!#>E-!wE'!y~+B!#>K$!vL%2S8o!#>NVG!#M82G!z|&!&RK1!#>[$G!#>[-q!#>[0q!#>[?NO2S8r!z$/!s8$s!~<&I!#>[J!u|+!#>^&E!#>^=!y}$!uL%!#>^7L!#>^4E!#>^-JQ8t!#>^7!w:%!#>a]2;!#CP%~O2S8u!#5j7!#IH&K!#5j3!s@,!#5j:H!#5j<K!#5j9L!#5j'!+uk-!sX-!#5j3G!tF5G!#L}4p!#5]1MO2S8v!#5]%w!um,!sQ$!#5]0GO!#5]4Cp+01D!#5]1!#ni&!#5]&D!uG%!vD%H!#M$4y!#5g5G!#5g8!t}$x!#5g;CO2Q8v!#5g4Q!#5g3!+vV+!#5g5!t4$y!s8/CO!#5g0B!#5gPQ!#5g8x!#5g9!tN$zO2S8{!#5j%R!#5j0wp!#^7%!#5j2x!#5j9!$z2-Q2gQ8{!#5j9!$%?QS!#5j2!|H$!zi'C!#5j+BO2S8|!#5jVH!#M:,!'ZI1!#5]$H!#5]-!&5i08}!#5]?!{[$~!yv/OO2S90!#A5+!#5]L!uo$!#5]&F!#5]=MO2S9!vJ$H!#5]7M!#5]4F!#5]-KQ91!#5];B!#5]X!t+$!#M>\y!#M>0Q!~$0H!#M>2Ff{!#M>I!vv%!#MA3!,r{+~O1O2S92!#6$%!v]%!#MA2Q!tC$!s'+Ef{!#MA+!|R$!#MA~!#MA4F!$%L$!#Do%!#MG&!s:$L!uT$p!#MQ&J!#MG7|!v#,J!v#'p+01@!v&%3!#MJ4!sD&!#MMMy!$'Z&!$'M,MQ92!#MM6yO2Q9!$9&%!#MM$8AQ8?Q93!#MM7K!#MM9K!#MM$9!z~%!#MM3L!#A?$95!#MM4L!#MM3!ug$!#MP&I!#MPJEf{!$g0<8o!#>T7K!u4&N!#>T3!s@,!#>T:K!#>T<N!#>T9O!#>T'!+%K-!sX-!#>T3J!tF5J!#M@9!,|-$S96!#>a1PO2S97!#>a$98!uz,EQ96!#>a1!$00+!#>a+!#?p$!#>a1!#oO&!wB'G!uT%9!&=?/8:!#>W5J!#>W8!ts$9!#>W;FO2Q97!#>W4T!#>W3!+rZ+!#>W5!t4$:!s8/FO!#>W0E!#>WPT!#>W789!#>W9PO2O2S9;!#>T%U!#>T/98!vc$!sr,!#>T&99!#>T89:!u`/2gQ9;!#>T9|!#>TPV!#>T2FO!#>T,F!#>T+!$ja$!#>QSK!#M=2K!zy&<O!#>^5K!#>^,9=!#>^/9=!#>^?RO2S9>!y}/!s8$?!~9&M!#>^N!uy$!#>^&I!#>^=!yz$@p!#Ip%!#>^4P!#>^4I!#>^-NQ9@!#>^;E!#>^\!#5M-!#IC&O!#5M3!s@,!#5M:L!#5M<O!#5M9P!#5M'!+l~-!sX-!#5M3K!tF5K!#5M39<!#5@1QO2S9!'@{%9!'@{/9<!#5@1KO!#5@4Gp+01H!#5@1!#o#&!#5@&H!uG%!vD%L!#L{38G!#5J5K!#5J8!t}$C!#5J;GO2Q9A!#5J4U!#5J3!+mi+!#5J5!t4$D!s8/GO!#5J0F!#5JPU!#5J8F!#5J9!tN$EO2S9F!#5M%V!#5M0!z6$PO!#5M4C!#5M9!'Au29F!#5M8!#4U'!#xW$!#5WMW!#5W2!{X$!zs'G!t$,FO2S9G!#5ZVL!#4w+95O!#5M5L!#5M-H!#5M0H!#5M?SO2S9I!z$/!s8$J!#@z+!#5ML!uo$!#5M&J!#5M=!xU$Kp!#Hb%!#5M4Q!#5M4J!#5M-OQ9K!#5M;F!#5MV!t&$!#M'\}!#M'0U!~00L!#M'2Jp!$Ex$!#M-KG!#M-4M!#J,-C!#J,$L!#66%!va%!#M12U!tI+!s'$I!tS%!#M4'!|c$!#M4~!#M44!u~%p!#Df+!#M7%!s=+!u`%p!#MD&N!#M:6p!$0}$P!zo,!v6,D!v6%M!#M=8D!#M=O}p!$+>+!$+-0QQ9L!#MC6}O2Q9L!~z&!#MC$^Q8\Q9M!#MC7O!#MC9!-=s%9N!zh$!#MC3P!#AE%O!#MC4P!#MC7D!#MC&M!#MCJ!yA%!#MF:!#>i,N!u%&Q!#>i3!s@,!#>i:O!#>i<R!#>i9S!#>i'R!#5i,!sX-!#>i3N!tF5N!#M89!-9R%9P!#>v1!wR$Q!#>v%!tF&!#>v%P!#>v1!-5a2p!{Z'K!#>v1!#oX&!w7'K!uT%9N!#>l/W!#>l5N!#>l8!ts$S!#>l;JO2Q9Q!#>l4X!#>l3!-5t3!#>Z-!t4$T!s8/!-5u-p!#F'$O!#>lM!-5l88V!#>l9TO2O2S9U!#>i%!-5a09R!vc$!sr,!#>i'S!#>i9T!u`/2gQ9U!#>i8!#=Z$!#>_LZ!#>_2!zT$!y~'J!#>_+!$k-$!#>\SO!#M82!-5-$S9!#Cq1!#>i$O!#>i-W!#>i0W!#>i?VO2S9X!y}/!s8$Y!~S,!#>iL!uy$!#>i&M!#>i=!yz$Zp!#J,%!#>i4T!#>i4M!#>i-RQ9Z!#>i;I!#>i[!#3G,P!#4g<S!#4g9T!#4g'SO!#4g0S!#4g9O!tF5O!#LR4V!#4Z1UO2S9[!#4Z%\O!#4Z-V!#4Z1!&Sf+!#4Z+!#C$%!#4Z0!#nH&!#4Z&L!uG%!xr%P!#LR4c!#4d5O!#4d8!t}$]!#4d;KO2Q9[!#4d4Y!#4d3!'K#1!#4d0!t4$^!s8/KO!#4d0J!#4dPY!#4d8b!#4d9!tN$_O2S9`!#4g%Z!#4g0\p!#]C%!#4g2]!#4g9!+iU-Q2gQ9`!#LRA!#x+$!#4qM[!#4q2KO!#4q,K!t$,JO2S9a!#4tV!&Z`,9!&[33!sG$!#4g-!'x5/Q9b!#4g?WO2!y}/!s5$!zm$R!#4aN!ui$!#4a&N!#4a=!xO$!xG$P!#4a7U!#4a4N!#4a-SQ9c!#4a;J!#4aT!t$$!#LJ[p+01B!#LM0Y!~'0P!#LM2Np!$Ec$!#LMKK!#LM4Q!#I=-!->|$9d!#61%!vb%!#LM2Y!tI+!s'$M!tS%!#LM'!|^$!#LM~!#LM4!u~%p!#C{+!#LM,!s=$!vz$Qp!#LW&R!#LM:E!v6,R!v6/H!v6%e!#LM8H!#LMNp!#tT&!$'f%!$'V0UQ9!&MR6p!$20%9!&MU/8zQ8xQ9e!#LS7S!#LS9!-%G%9!&M[5!vH$!#@`%g!#LS4T!#LS7H!#LS&Q!#LSJ!yG%!$AE:!#KT0!#>-:V!#>-9W!#>-'!,~^-!sX-!#>-3!#L?&!tF1!#Ko7!-3A%9h!#>;1XO2S9i!#>;%!&pN&!#9X$h!#>;1!,~w2p!z|'O!#>;1!-#$-p!#Vi&WQ9!&K]/8s!#>15R!#>18!ts$k!#>1;NO2Q9i!#>14\!#>13!-#F;!t4+l!s8/!-#L-p!#Db$O!#>1M!-#R88r!#>19XO2O2S9m!#>-%!-#L09jp!#:3&!#>-1k!#>-9lO!#>-1m!#Ko9a!#=|P^!#=|2!-#]'!s3$!#=|+!-=S%!#=yRS!#Ko2!-M,%9nO!#>-5!-#p-9o!#>-0o!#>-?ZO!#>-/!s5$Pp!#_~$!#>-L!-#v'p!#:-$!#>-;!yt$!u%%!#>-7X!#>-4Q!#>--VQ9p!#>-;M!#>-Y!#3?,W!#4D9X!#4D'!+]0-!sX-!#4D3S!t'5S!#KL4n!#471YO2S9q!#47%!&2k&!sQ'!#470SO!#474Op+01P!#471!#lq&!#47&!xM$X!xU&T!#KL390!#4A5S!#4A8!t}$s!#4A;OO2Q9q!#4A4]!#4A3!+]s'!#4A6!t4$t!s8/OO!#4A0N!#4AP]!#4A8~!#4A9YO2O2S9u!#4A%^!#4A0rp!#[T%!#4A2s!#4A9tO!#4A1u!#KIA!#vR$!#4KM_!#4K2OO!#4K,O!t$,NO2S9v!#4NVT!#KI,!%g/3!sG$!#4A-!%XL09!%XL@[O!#4A/!s5$!zj$V!#4AN!ui$!#4A&R!#4A=!yt$xp!#Fv%!#4A4Y!#4A4R!#4A-WQ9x!#4A;N!#4AR!s~$!#KG_F!#KG0]!}~0T!#KG2Rp!$Cp$!#KGKO!#KG4U!#H7-!-2r$9y!#6+%!v`%!#KG2]!tI+!s'$Q!tS%!#KG'!|\$!#KG~!#KG4!u~%p!#CS+!#KG,!s=$Xp!#rv&!w+$V!#KG:I!v6,V!v6/L!v6%z!#KG8L!#KGRFp!$&2+!$%z0YQ9y!#KG9FO2Q9y!~y&<Q2uQ9EQ9CQ9z!#KG7W!#KG9!,v~%9{!zq$!#KG3X!#@8%|!#KG4X!#KG7L!#KG&U!#KGJ!yG%!#KGEY!#=f9[!#=f'!,sz-!s6$!#=f9!#KT&!#L10!#K+7!-$J%9}!#=s1\O2S9~!#=s$:0O!#=s-}!#=s1!,t;2p!za'S!#=s1!#k{&!v8'S!uT%9{!#=i/?!#=i5V!#=i8\O2S:1!#=i;RO2Q9~!#=i4`!#=i3!,tb;!t4+2!s8/!,th-p!#C}$O!#=iM!,tn89>!#=i9\O2O2S:3!#=i%a!#=i/:!v>$!,tk5:1!#=i8:!#;F0gQ:3!#K+9v!#=_Pb!#=_2RO!#=_,R!#=_+!-2\%!#=\RW!#K+2!-A#%:4O!#=i5!,u4-:5!#=i/:5!#=i?^O!#=i/!s5$Pp!#^]$!#=iL!us$!#=i&U!#=i=!yt$6p!#H|%!#=i4\!#=i4U!#=i-ZQ:6!#=i;Q!#=iW!wz'\!#4#'[!s@2[!#4#9!#K7&!#Kl0!#4#1:4!#3r1]O2S:!$J{%:!$J{/:4!#3r1WO!#3r4!u`$T!#3r1!#k-&!#3r&!vj%Q!#Jo'!#Jg2J!#3|5W!#3|8!t}$!$K,<SO2Q:!$K,5a!#3|3bO!#3|=!t4$!$K,/SO!#3|0R!#3|Pa!#3|8I!#3|9]O2O2S:!$K,&b!#3|08p!#ZL%!#3|2!$K,9:!$K,2:;!#JgA!#mB$!#4-Mc!#4-2!yO&!#W9&!t$+RO2S:<!#41VX!#Jg,!'qM3!sG$!#3|-!$K,0:!$K,@_O!#3|/!s5$!zj$Z!#3|N!ui$!#3|&V!#3|=!yt$!sL$X!#3|7]!#3|4V!#3|-[Q:>!#3|;R!#3|P!s|$!#Je_J!#Je0a!}|0X!#Je2Vp!$AP$!#JeKS!#Je4Y!#GU-!-#q$:?!#6&%!v^%!#Je2a!tI+!s'$U!tS%!#Je'!|Z$!#Je~!#Je4!u~%p!#C4+!#Je,!s=$\p!#q6&Xp+01Z!#Je:M!v6,Z!v6/P!v6%@!#Je8P!#JeRJp!$$E+!$$50]Q:?!#Je9JO2Q:?!#Je/_Q9]Q:@!#Je7[!#Je9!,lq%:A!zq$!#Je3\Q1jO2!#Jb4\!#Jb7P!#Jb&Y!#JbJ!yD%!%1J<!t<%^!#=F'!%@T-!s@&!#=F7!#Jo&!#=F,Z!#JG9!,uQ%:B!#=S1`O2S:C!#=S%!$xD&!#8s$B!#=S1!,ih2p!zC'W!#=S1!,iq-p!#TH&_Q:A!#=I/Y!#=I5Z!#=I8!ts$E!#=I;VO2Q:C!#=I4d!#=I3!,j@;!t4+F!s8/!,jF-p!#C@$O!#=IM!,jL89X!#=I9`O2O2S:G!#=I%!,jO0:Dp!#9N&!#=I1E!#=I9!%\;-Q2gQ:G!#=I8:!%lpQf!#=?2!,j`'!s3$!#=?+!-#c%!#=<R[!#JG2!-5r$O!#=F5!,jp-:!$R~0:!$R~@bO!#=F/!s5$Pp!#]Z$!#=FL!,js'p!#9J$!#=F;!yq$Ip!#HY%!#=F4`!#=F4Y!#=F-^Q:I!#=F;!,k0Qg01@U!#O=+BO2!#|$$2t!#3O&GQ1]O3S:J!#5L%B!#Bc+BO2S:KQ1tg01A6S:LQ2GQ2yQ:!$op$O2Q2F!s3,!#5r&g01AS!s='!#DX&GO2S:!&2|&1]Q2F!t5&T!t5&N!sJ&O!sZ%:!$Ji$!yP'g01B:Q!sK&Q2;!u,&!{?'2G!sw,U!sw&!$=i$S:!-[K%:Q!sW$!sw/aQ!sK&Q:J!v+'y!{@,!sl$!$#O,!s_+CGQ!s>'!s_,!tM'W!s_&!/#_%:S!s_'!vW$!/#u&!sW-X!w\-1Bf5g01CmS:Tg01DGg01Dm!v_'O2Q:M!+Mc%2:!{c%!s>&!}|&BQ1Lg01K2S:Ug01K^S:Vg01LJS:WQ1Bg01N[S:X!sO$eO2S:YQ!s?'M3S:Z!s1&\!sR&=!/S@$2S:[Q!s\&cO2S:\O3!s6'!#7g%2S:!$>2$:VQ:]g01ODS:^!t'%Q:]!sT'aO2S:_O3g01P0S:`!zb%Q1LQ:U!sa$_Q!s\'g01P!tV&QE!zg%O2Q:_O3!s|'!u2&!t&'dO2Q:\!|g&!t%%Q1UQ:UO!#\c%1!s2$g01QnS:a!s`$!s+,g01RjS:bQ1Bf3O2S:cf3g01RLS:dQ1BO1O4f2Q!s2,1!s2,g01SHS:e!s5$g01SfS:fg01TJS:g!s;'U5S:hg01UTS:iQ:ig01V4S:jg01VTS:kQ!sQ&Q:hQ!sG$Q!sB$W8S:l!sB;\S:m!u1%XGS:n!u|$]O2S:og01XjS:pg01YQS:q!sA$7O2S:r!t~$Z4S:sO7Q!t&9Q!s}$Q:rg01ZTQ!t$%!|[%tO4Q:sO7O7g01=7S:uQ:iO1Q:f!so9f!u2:[;!sV9!t^@tg01[_S:vQ:o!tV'6Q!tQ+!sb>g01\iS:w!sm$!v+%5!{B+x!uX'BO2O3Q:vQ!sO$g01\F!tF%!sZ'6O2S:yO3S:zQ:rO3!tS'8Q!u~Ck!ueV!x?%F!tv+{Q:pQ:x!tC&!scBx!sS$!si%IO2S:|!s^&S:}O7!t~,!tgWt!t&$z!tWIz!sS$!tL'O7O8O8O8g01]L!s],jO2S:~g01]nf0f2Q:Tg01^`S;0g01_@S;1O2Q1gQ!s6%`f0f2O2Q;1O3dg01`L!{a%f1O3O4S;2i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#@I$8i294__x3!s4$9Q!#6f+!#:g%!tW$2;f2!#7H'Jg01`k!#A#&g!sS$tf3!#84$1tQ:LQ2Gf2O2f4!#;z+!sv'!2m'%3O2Q1Ef3!$_i$!#Cn'G!sc&3O2S;!sJ%Q;!sK'!#K_97!s+$8!s+$9f0f!#RU$f3f1f8!#?6$6i2:7__arith!v/$:i2;2H0!s2$;i2<2r!s2%<i2=1q!s1$=i2>2H3!s2$>i2?2H2!s2$?i2@2H1!s2$@!sg'A1H!s1$A!u>,!#Pd$!#^S%E!s5,!uB&S;4eQ;4g02;b!#Ju%R!#C9+RO2S;5!#Q_&^!#Qh+1fp!#}7&!#QW'3S;6p+01IO5!#Kj+RQ;5Q1tQ;5Q2gg02=8Q;!/w:$2O4g02>I!x$'!tB$!-#?%;7!#Je$!s9&!tU$8Q2!+aT$!s%8f!/gM3;9O1S;:O2S;;O3S;<!t7&!t&%;8Q1FQ2TO1S;=O2S;>O3g01F5!z4'!|?&1Bf0!zP$0!s9-Q1Bg02?4!s9%f1f0O3O1i2B1y!sR$B!sX&;7Q;7Q:T!tE%O2Q;;Q;>g01G<!{F-!s%+t!t<0!s19t!sS&!s{$g02?R!t^+@5Q2oO4O2i2C1m!sW$C!#J<$Q;8Q;8!tW'8O2Q;:Q;=g02@YQ10!tQ,2g!w'$!tI90!sg&2gf0O!#K8&0Q;9Q;=!t&'=O2O<OBO!uV%!#>R$!#>N&Q!#>2$1O2S;?Q!#=\%!#9CBg:S;@!ug$y!#6c&T!#93/Q!sE3!yC$AO3S;!#8$&!td$!#99&Q:~Q;!|Q%4!#4R$!#4I$!#4A$Q!xi'Q1Pf0!t:$!zH%f0!#XQ$!sr%!~N%f0p!$0x$!~&%O4Q;<g01kcQ!x<&!z~$_!ta&CQ;:!#Eg%!#Wf'!sI&`!sI&Df0O4i2D1z!t\$Df1!sj,!{}$Ef0O6!#l+,Q;CQ;E!|W$F`p+01jp+01ip+01hp+01gp+0!}a%ep+01dp+01!#i-$p!#_b&!s]$_p+01^p!$']&\p!#`?&Zp!#^&/Wp+01VQ;!$LU$p!#mW&!#pc$!xa7!xW/!#=Gm!#=7$y!#<W&;F!sVBy!#;a1!#=+B!swJ!#>v'5!/~n6!s%$!0$s4!#4K$GO2!#=?,!zSF!#:T/0!#:T$0!#:T0!sD'!#89$f1Q;G!#:M/!zq+!x5$QO!t?%:p!$>t&!$U`$f!~n-!#JM%^!#Iv0bO2!s7'Z!s+$[Q:]O3Q:_!#J0'S;H!sc&;H!#J:6!#J/-!#IV&f2Q:c!#Ig0!ySD!wk@wQ!~w0!/z,3!0'H0S;!$w'$:p!#E[&SO2S;J!#3>'!#EO?g01g]!trVxQ:v!#4q%;JQ:|!#4V,!s^O!#G}$E!#5>,!u$/!{1E!#6C%xQ;A!#H;,!zWC!s+$8!s+$!#C7-EQ1tf0Q;IO2!#C;$!#b:%f2Q1P!#BI&3!s:1!${-+E!sM+R!#BK5!#BE3p!#5-&ap+01ef6fBO!ts%:p-!{1+!#:$2!z6%b!tO$O2!z1P!#PO:fV!s?7f4O6Q!#J#0!wT?;B!wT,!#:w2s!z]%x!#L|/!weEi2E4__p!#HB$E!v2-Df!#3,%!#3K&EQ1Pf1!#;-$1P!s3&s!x3%!#3M0!wI-E!#k1$!#E@'W!#E@$!s2'!w`$f4O4!#3r+Kp!%/{/Hp!%=v&Fp!%zs/Cp+01BO[i2F2SF!sf$!s+%A!s2%i2G2RB!s2$Gi2H4_H1!uo%Hi2I2S!#p>$I!0/%$n201100001012!s/$0!#@f$Ai2J4_H15!s4$J!sTEK4_H1!t&%K!sTEL2S!w?%L!sREM4_H1!#Lm$M!sTEN4_H1!#Bb$N!sTEO4_H1!tX%O!sTEP4_H1!s4%P!sTEQ3_H9!s3$Q!sSER3_H!#38$R!sSES3_H!{+%S!sSET3_H!xn%T!sSEU3_H!xa%U!sSEV3_H!x`%V!sSEW3_H!x3%W!sSEX3_H!x2%X!sS'1!sS<Y3_H!x1%Y!t$EZ3_H!s3%Z!sSE[2_H!s2$[!sR?2!sR$\5CELL!uX%\i2]3MI!s3%]i2^3WM!s3%^i2_3MU!s3%_i2`3RP!u_%`i2a4RAF!s4%ai2b3SP!uM%bi2c4FR!|@&ci2d3LV!s3%di2e3V!s@&ei2f3FR!s3%fi2g3WM!s3%gi2h3MU!s3%hi2i2HW!s2$ii2j2HS!s2$ji2k3Σ!sK%ki2l2j!0:f$li2m2m!u&%mi2n2m!ts%ni2o2m!sV%oi2p1!sn%pi2q4rest!s4$qi2r2d!so%ri2s4file!s4$si2t1r!s1$ti2u2Σ!s2$u!s+$Ci2v1s!s1$vi2w3vsh!s3$wi2x1f!s1$xi2y3s!#7g%yi2z4rsa!01Z$zi2{2t!tC%{i2|3us!s3%|i2}2lo!s2$}i2~3Σ!x\%~i303m!xi%30i314s0!u8%31i321c!s1$2i332f!te$33i341i!s1$4o").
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
