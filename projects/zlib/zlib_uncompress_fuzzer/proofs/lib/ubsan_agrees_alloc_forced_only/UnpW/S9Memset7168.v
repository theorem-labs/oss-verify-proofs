(* (uncompress 1.4): musl memset(d, 0, 7168) at 0x20560, for inflateInit_'s memset of the
   inflate_state (state + 8, 7176 - 8 bytes). Same style and code facts as S8Memset's memset304_run (whose opening
   steps this reuses with n = 7168), with the 32-byte loop (0x20638 .. 0x20650, 223 passes) as an induction instead
   of unrolled. The final memory is wbytes mem d (zeros 7168) (ZStores.zstores_cover, as memset304_run). *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* a worker 2026-11-07 (uncompress 1.4): musl memset(d, 0, 7168) at 0x20560, for inflateInit_'s memset of the
   inflate_state (state + 8, 7176 - 8 bytes). Same style and code facts as S9Memset's memset304_run (whose opening
   steps this reuses with n = 7168), with the 32-byte loop (0x20638 .. 0x20650, 223 passes) as an induction instead
   of unrolled. The final memory is wbytes mem d (zeros 7168) (ZStores.zstores_cover, as memset304_run). *)

Require OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.GcF06.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import StartupTac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW Require Import S9_code_20000_20a74 S9Memset.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9Memset7168 () := KReplay.lz_vm "#$;$I89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00I47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sq+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!uq>6option!sH45Peano2le00K!vU@2!sEA1!s~3Logic2eq00C!x_t8PropExec4getrK!v5D!wJ>1Z!uP4!u1%4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!sm=sub!sC=mul!sC<6of_nat!vB@1!sd<2lt!tE=pow!zP<4bool!}D=?!s<2>!}T$!sE+8store_ok!sfK3Run<run_segmentsC:!zUs5WorldVSrcO_!sk$!sp9_repro1M?loaded!t_,!#5o{rc_inp!t-|5rc_s!t,~rc_mbK!y^A1!#3l}9u64_range!#5;73and00!|/>e!#3g72ex!#64;x00!#;muCatSim6msteps!#7>~c4mkst!t-~3fx!u5v7CatExec6wbyte!}Fv7ZStores5zerosC!xj13Nat3sub!tEu5Hoare:regs!sJ%C4!zj&5Lists4List2InC9!tHs4UnpW8S9Memset;m!s,$_clob!y3~6regupd!#9OY@word_to_le_!xu$K!~R<1I!t1Y=machine_state00K!~I~!~I$!#@p82eq!#AP-!#D_92!{mvWalkTac=step_sd_at_pc!z<zCS9_code_20000_20a747W_20574!tA~!tA4F!tA%!#:eA2!ta~!ta4D!u|&!y378eq_ind_r!}_~6v_addi!#F{@9bv_!#Fy$I!#Ew>0C3!sl%7tactics<f_equal_help!#5G'9micromega;ZifyClasses7rew_iff!sMB5mkre!#Gn34Znat5Nat2Z6inj_le!sH>9is_nonneg!#>n;>pow_po!sN'I!#Kc<!#?Z<:pow!sf&!z/=list01I!uj5:ZM!uu,!t#$!xf$!#Pl=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI22!sIE4!sIE!tZF5!uPD3Op2!#9j=!v_%1!wF<8B!v8&!sH6!zs-CZ!sT$Checker_sound!sXA=!sX0C!z'<4find!#;WuStepTac6u_Z2bv!}iB!x>7!}i;2!wYD5Psatz06!sOK5!sOK7!sOK!uFO1!~IF8!zEI3!sqF5!sJF3!t=I5!|NE7!ypxoreOk<!#X}&_sub!#;,A;!#;T%_rev!#>Z8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#=3Dapp!#>b=N00!#?P@5bv_eq!#E]~!#E]88!#E]~!#E]88!#E=~!#E=88!{CvL10WalkCl10_!{G+wchain!#=;<prod!#ic=!sF%1!xu~!xu:c!xu~!xu:c!xu~!xu:!#OM~!#OM880!vw~!vw9!tA~!tA6D!tA&!#93ueqExec<step_addi_at!x-~!x-:!#TU~!#TU8!tA~!tA6!x-%4!#q6?3!#r9=ax!sC+5!sB$8PeanoNa!#b1+!#QG<;inj_sub_!sm/!t238max_spec!#h}8or!#Lc7!#CJ:3!#DGJ!#K\>3Pol!#D<G6!#@Q76!#X,$!{3~!{3:!#>'~!#>'88!#>'~!#>'888!#ak|Agetr_!#fa$s_miss!t:}?step_bltu_tk!#c%~!#c%:8!#>S~!#>S88!#>S~!#>S88c!#bC}5c_ltu!#6=<lt!$%m<6ltb_lt!yw}@!{30hit!#kUC!#{-~4btgt!#nK~teps!u8w!#u7$>!#u7+_updK!#:J:!#|c85Fals!$4t4!s],2!u-{?!u--refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require L10Walk.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StepTac.chain_step ::= OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_chain_step.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.ok_sub Hok ::=
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_peel; OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_peel; eapply OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.unorm; Stdlib.micromega.Lia.lia.

Abbreviation SEGS := SrcO_zlib_zlib_uncompress_fuzzer_repro.M.loaded_segments.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* the branch conditions with symbolic counts *)
Ltac brc := gres; pin; unfold c_ltu, bv_ltu; unorm; first [apply Z.ltb_lt; lia | apply Z.ltb_ge; lia].
(* (the run file S9Memset7168R defines gfin for its closed register values) *)
(* *)

Lemma zstores_app : forall ws1 ws2 m d, zstores m d (ws1 ++ ws2) = zstores (zstores m d ws1) d ws2.
Proof. induction ws1 as [|[o n] ws1 IH]; intros ws2 m d; cbn [app zstores]; [reflexivity | apply IH]. Qed.

Lemma wb_join : forall m (X : Z) (bs1 bs2 : list byte), (0 <= X)%Z -> (X < 2^64)%Z ->
  wbytes (wbytes m (Z_to_bv 64 X) bs1) (Z_to_bv 64 (X + Z.of_nat (length bs1))) bs2 = wbytes m (Z_to_bv 64 X) (bs1 ++ bs2).
Proof. intros m X bs1 bs2 H1 H2. rewrite RefMemcpyLib.wbytes_app. unfold at_. rewrite u_Z2bv by lia. reflexivity. Qed.

Lemma wb4 : forall m (X : Z), (0 <= X)%Z -> (X + 32 < 2^64)%Z ->
  wbytes (wbytes (wbytes (wbytes m (Z_to_bv 64 X) (zeros 8)) (Z_to_bv 64 (X + 8)) (zeros 8))
                 (Z_to_bv 64 (X + 16)) (zeros 8)) (Z_to_bv 64 (X + 24)) (zeros 8)
  = wbytes m (Z_to_bv 64 X) (zeros 32).
Proof.
  intros m X H1 H2.
  replace (X + 8)%Z with (X + Z.of_nat (length (zeros 8)))%Z by (rewrite length_zeros; lia).
  rewrite wb_join by lia.
  replace (X + 16)%Z with (X + Z.of_nat (length (zeros 8 ++ zeros 8)))%Z by (rewrite length_app, !length_zeros; lia).
  rewrite wb_join by lia.
  replace (X + 24)%Z with (X + Z.of_nat (length ((zeros 8 ++ zeros 8) ++ zeros 8)))%Z by (rewrite !length_app, !length_zeros; lia).
  rewrite wb_join by lia.
  reflexivity.
Qed.

Lemma wb4_more : forall m (X : Z) (j : nat), (0 <= X)%Z -> (X + 32 + 32 * Z.of_nat j < 2^64)%Z ->
  wbytes (wbytes (wbytes (wbytes (wbytes m (Z_to_bv 64 X) (zeros 8)) (Z_to_bv 64 (X + 8)) (zeros 8))
                 (Z_to_bv 64 (X + 16)) (zeros 8)) (Z_to_bv 64 (X + 24)) (zeros 8))
         (Z_to_bv 64 (X + 32)) (zeros (32 * j)%nat)
  = wbytes m (Z_to_bv 64 X) (zeros (32 * S j)%nat).
Proof.
  intros m X j H1 H2.
  rewrite wb4 by lia.
  replace (X + 32)%Z with (X + Z.of_nat (length (zeros 32)))%Z by (rewrite length_zeros; lia).
  rewrite wb_join by lia.
  unfold zeros. rewrite <- repeat_app. replace (32 + 32 * j)%nat with (32 * S j)%nat by lia. reflexivity.
Qed.

(* one pass of the 32-byte loop that branches back (k >= 2 passes left) *)
Lemma memset7168_iter {RCa1 : RunCtx}  : forall (k : nat) regs (mem rom : word -> option byte) (d : word),
  (2 <= k)%nat -> (k <= 223)%nat ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 8) ->
  (bv_unsigned d + 7168 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) 32 = true ->
  exists regs1 mem1,
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x2068c : word) mem rom) (mkst regs1 (0x2068c : word) mem1 rom)
    /\ mem1 = wbytes (wbytes (wbytes (wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 8)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 16)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 24)) (zeros 8)
    /\ getr regs1 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat (k - 1)))
    /\ getr regs1 12 = Z_to_bv 64 0 /\ getr regs1 13 = Z_to_bv 64 31
    /\ getr regs1 14 = Z_to_bv 64 (32 * Z.of_nat (k - 1) + 8)
    /\ regs_agree (fun r => In r memset_clob) regs regs1.
Proof.
  ltac2:(KReplay.run1z (kr_t_S9Memset7168 ()) [] "#&PIp%1p%2p%3p%4p%5p%6p%7p'2g0000g001RS10g0021g002]S11g003;S12g003`S13g004ES14O1O1S15O1S16g004jS17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g005MS1@Q!sv&9!sd%AO1pB1000S1BQ1B!sO&oS1Cg006IS1DQ1Dg006hS1E!sY%Ff4O2Q1Cf5Q!sD$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9FO1S1GO1S1HO1!s$%S1I!s1'!s$KS1J!sKE!s$~!s$~!s$~!s$nS1KO2g007GS1L!#4I$7aS1Mf5g009AS1NQ16g009dS1OQ12Q15!s]%Pg00:BS1Qg00:^S1RQ16Q1PO2dO3S1S!s{$;AS1TQ1=g00;gS1Ug00<DS1VQ1=f2!sH$<nS1WQ1O!#6r,2!s%7!s>%!#75%XO1S1Y!u8,Z!uG1[g00=KS1\!s~$;O1S1]g00=hS1^f6O1O2!s$&3Q!ui$Q1Mf6Q!u_$!tX'!t0$_O1S1`Q1QQ!uS&`!uS&aO2Q!uN'>HS1bO2S1c!su/7!su-YO1S1d!sm-d!sm&e!sm'Q!vx&!s%+!u^&fO1S1gO1S1hO1S1iO2S1j!t5/8!u+1!sV$kO1S1l!t=-l!t=&m!t=,UQ1\Q1]Q1^f9O1O2!sg$9O1S1n!v7%g00>fS1o!sQ$!wu$6!sL&3!s%=kO!yv8p!xW$?B!se'!uS&q!s6$<O1S1rO2S1sO2Q1Lg00?_S1tg00@?g00A?S1ug00B8S1vg00DIS1wf<O1g00EiS1x!s2&GHS1yf<O1O4f9!u]-!u2$7O2Q1WQ1[!um,;!xu,Q1JO4g00HgS1z!uq$IGf8!s|$JlS1{g00KGS1|Q1b!sv&8O2S1}O2Q1oQ1}Q1sO!{3%KcS1~Q1?Q1?g00L=Q!#>-%{g00LWS20Q1uQ1vQ1wf@O1Q1x!s,%yf@O1O4S21g00N9S22g00OYS23f>!xO$=!w@-!{u+!s5+!s;+<!w<-24O1S25!wP026Q1QO3S27f=f<O5Q22Q23f1Q27f0f<O5O3Q1{!yt$Bf0g00Q8S28Q!s%'f=!vv3;O2S29!vy3?!vy'S2:O2S2;g00RYQ1IO1S2<O3!sl,2:Q1nO2S2=O2S2>Q!sD5OQ1:O1S2?O2S2@O2S2A!sL93Q1_!u[%BO2S2CO2S2D!sQ$!uK,!|A$1!|A'P!v'&E!{}/!uD4g00T9S2Ff?Q1DQ1EO1O2S2GO1S2HO2S2IO2S2JO2S2KO2S2L!t<;`!t<&MO2Q!#31$!sL7d!sL&NO2Q!~H%!sL7l!sL&O!u00I!vj$O2S2P!{'$TPS2QQ17Q16O1S2Rg00V3S2SQ2R!xK$VJO3i201rpB0120S2Tf>f1O3!#5t'2O2i214mem1!sI$1O2i225regs!s7%2g00X6S2UQ2Uf<Q2O!#3e4Q2Ff=!vX,!v\%V!tx+WO3S2XQ2E!yp39O2S2Y!wR&2V!yf'ZO3S2[Q1~!|h+Q!|c/?!|c%!s,$y!zF$4S2\!{M&=Q27f<f;O5S2]!s:%Q!u1%=!u1<>!xc/^O1S2_O2S2`!zu&aO2S2bO3!u76!{`$c!u7'`!u7'dO3S2e!}#%;!}#2Q!|z/<!xH-c!|p3>!t_%f!sz%gO2S2h!{}3g!tr&iO2S2j!sD5!|a%kO2S2l!sD6!|T$mO2S2n!|T6Q2eQ!|G$2d!s?6!{J7!s?$!{=7!s?$OO2Q!vg%QQ2Tf=Q2e!zG1!z?%!v@0;!u#-Y!v@3=!#42+oO2S2pg00YXQ1IQ1cO2S2q!uf0o!zO+rQ!sA42?!sA%s!sA6B!sA%t!sA$S2ug00Z`S2v!zT0>!zT%!s,$y!x&$4!zQ&<Q27f;f:!#71&Q2[Q27Q2uf:O5S2w!y5-Q2u!ut22p!w}%2r!s-&s!s-&t!s-$S2xO3S2y!w21[!w}$S2zQ!|Z%{!sE4MO2S2|!x-$S2}!sE4NO2S2~!x4$S30!sE4OO2S31Q!~7$32!x=&<Q2[O3S33O2S34O2S35O2S36O2S37O2Q2wg00[;g00\BS38Q2\Q!}X'f=!#;G3!#;>&25O1S39O1S3:!#;%'3;!#A/&=Q3;!#A/$3<!|_%2h!wm%3=f;O5f0g00]dS3>Q1@Q1>O1S3?g00^>S3!s6%O2S3Ag00^`S3B!wd$\!#3K'g00`HQ1SQ1a!to$1Q1_O1S3CQ1b!tP&!s2$!tP$Q2hQ1cQ3<g00b;Q3>Q1tg00cnO2S3Dg00dNg00fAS3EQ1>!sT$>!vu%g00f_S3F!t{$hAS3G!s}$NQ!t7'!|4%Q2;O3i231b!|6$3Q3Eg00hiS3HQ2gQ3H!wk'!zz&f0!ti$!s_+41z!s_$4g00iGS3I!sY$!sV&O1S3JQ3J!#3\&bO2!s{$>!sK%!#X$$Q3JO2S3Kg00idS3LQ1Cf>Q1KO2Q1|!#4a%!x2$ZO1S3MO2S3Ng00jKS3OQ10!sq$CQ1^Q1|g00k0S3Pf>!s^'!t9&!#5N&3QQ1KQ3M!s>&!st%RO<f8O4S3SQ3NQ!tO$Q1Ff?!tO&q!#@#'S3TQ!tB4Q3PQ1FQ1q!t:'qO2S3Uf?!s]&!tQ,!sj&VO<f:O4S3WQ3Tg00kRS3X!#CT$!#DV$^f@!sP%Yg00l7!tP$rO2S3ZQ1o!sH$q!ti&b!s?$!s<'sO2!vp%!#[x%3[!sK'!ta$\g00l_S3]g00m;!s|%f1O3pB0000i252Ha!x9$5S3^Q3\Q3]!sf'!t$/!sF$_!v\$Hg00m_S3`g00n?S3aO1g00nkS3bQ!s3&oKS3c!sP%oiS3dQ3Hf2O2S3ef1g010GS3fQ3HO1O4S3gg010eS3h!s8$g011CS3ig011gS3j!s;'2RS3kg0131S3lQ3lg013QS3mg0141S3n!t<$14\S3o!tt$o!s7%5?S3p!wP$4O2S3qg015bS3r!sD%6ES3s!sD$[O2S3tg016hS3u!sh$!s?%]O2S3vQ!sk&!#KS%2S3wO3S3xO3O3S3y!sS'bO2S3zO3g017KS3{Q3yO4g0182S3|O7g018RQ!uJ&Q3mO2S3}g0194f0f2!~E%Q1zO2!}4$tg019ff0f2O2Q1zO3dg01:R!t7%f1O3O4S3~i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#Bm$9i2:4__x!#;s$:!xL%Q1L!s+$U!~U&!#;m+f1O2S40O2O2S41!~6%4!ya$1129!s+$:f0Q1^fDO1!#@d%@O2S4!sW$3i2;7__arith!tZ$;i2<7__sat15!s7$<i2=!s7&6!s7$=i2>4cstr!s4$>i2?3Hk0!s3$?!s+%O8!t6%Q2hO2S44g01;1S45Q2gQ!~7&WQ3TQ!|y&3YQ3ZQ3[Q3^Q3_p-0!{7'1<RS46Q3ag01=2S47g01=^S48!sD%>G!s-%?0!y&'g01?YS49!s6$FO2S4:O3Q!sV$Q!s<&!#D6&!s6'EO2S4;O3!y5$@BS4<O2Q3`!|B$O3S4=Q!|O&Q3gQ!{t,@nS4>!yK,kQ!{e$Q3mQ3i!s=9n!uL$wg01ARS4?!z[&3MO2S4@O4Q3|O7S4AQ3@Q3lO1Q!t,9g01B9S4B!tIVzQ4?Q3q!t9&g01B]S4C!sX7f4O6S4DO7S4E!t^+!t'Gy!t'&O8O8Q3}Q3~!{g%!{[%!{R%!{J%!{B%i2@4__p!{^%@S4F!xk+Q1|f1!v<&GQ1{!#5T$f1O2f3O2S4H!#5e&Uf!#Uj/!sD%I!{t%J!#7'0!{x/!s+$@S4Kf0Q1oQ42Q!#W_$!|4%42f5f7O5S4L!{{%!{p%!{e%!{]%!{V/!{;E!uK&!yd8Q!y_X!#51$qO2S4M!wB$w!yZ+N!yZB!t$B!#7P$q!t1'p!#\6$1CAS4Og01Ch!u@$MQ1=O3S4P!tE+Q!yAJyQ4OQ!s^+!yAKS4R!y0+Q1q!#5L$SQ1oQ1Uf1!tu$!x1$S4T!x?$J!#<r3!xm/S4U!#5j+42f4f9O4S4V!x\GO3S4WO6!#Bj%3FQ2h!#B+%hO3eQ1Mf=!#Hl$4Xf7O6Q!#D<$1c!#D<'f0Q1cO3!#Cj$S4YQ3>!sH%O2S4Z!sg&MO2f6O6S4[g01DKS4\Q2\!#F|%hQ1JQ1IQ3EQ!#DH+|!#8h%^Q1JO1S4]O2S4^!u|&!#DC$1F2S4_!sQ%Q2gQ!sJ%`!{a&!s<'1!s<$a!s<%3O!w<,3Hf0i2A1x!sv$A!s9%!#7%$F]S4b!}j$f0O2O1i2B1y!sM$B!sS%S4cQ4`Q4ag01G;S4d!s}&!s%/1U!t1$!t+&!s19!sJ$!s%$>!tH%GaS4e!tV+HDS4f!y$$!tV$4O2i2C1m!sc$Ci2D1n!s1$DS4gQ2g!#F~+2gO2S4hQ4]Q1]g01HhS4i!#E3%!tk&^Q1^!tc;0!#E/+0O1!w7&AS4j!wo$]!sD'!vw$kO<OBS4lQ1sQ1s!sA'!zx$mO<!#3Qx!~qE!}tL!~|%yQ3vO3S4nQ4?!~&U!u9'SQ4T!z6&4J!v=&o!}n@Q!}YJ4Q44Q4WO6S4pf2!|72f0f0!{{'!w6L!#>Q%!w;7!#5EC!#;`,!v=N1|Q41Q4!ye$!ux/3!uxG!uv'!#3&;IO1S4qO2S4rQ4^!v,+!~}0!sE$sQ4`!~}%2iQ4a!~r6!{l'|Q4cQ4s!sN$!~>^!}Q+4hQ4qQ1nQ!}AN4jQ1IQ1n!|f'nO2S4tO<S4uOB!#40$Q4l!|vN!xf\!|7+s!tW,!|B$w!|B$n!y#X1UQ41!ss&x!s4'!|F$y!y=X!|7,O:g01IMS4zQ17f0O1Q17f1O1!#[a&7f2O1f1f0O3!#KR&Vf3!#Lt$Vf3f1O2O3S4{!#VF%!sI+2f1!sI%2f0!#wQ'7f3O1!sA$3!#R~%4|Q4!t7'4O1!t$$!sB&g01Ikf2!tJ%f0n20010!s#$12!s-%0i2E2b!{%%Ei2F2b!#E$$F!s+$DS4}Q!uM44|!vG$E!s+$F!s+$DS4~f0Q1=Q3FQ27Q1OQ18O1S50O2S5!#k}$=Q3;!#k}$52!#W_&;!#P%$!uf$Q1=Q5!uh%!s1$2O2O3dO4i2G1H!w:$GODQ!#^[%!#^X%52Q!#]b$!#^j;2Q!#^Z,53!#^Z+53!#^Z$54Q28Q3=Q2j!#^[$55!#^[$Q3AQ!#^4,!t9&g01JO!#^5+3CQ1n!#^,,n!#^,%jQ1cQ54g01LBQ3Dg01N5Q!#]s3Q3Ff0Q!#]i/n!#]i,>!#@x&!#490!#]_3n!sU14!#AL%2jO2!#4{'!#BQ/nO2Q2jO3eQ!#BG%4[g01OhS56Q2\Q1IQ46g01QVS57!s]$bQ1AO1S58O2S59g01R6S5:Q1>Q58!#b4%4Q3`Q59O1O3S5;f<Q2jQ!#BX-!#=g$IQ!#9L7!#RS&>!#i`'4!sJ'i!}v&2:!#9q+S5<!#9t~!#9t,4w!#9t[x!#9tX!v$&jO2S5=Q45!ux$!#UPK!#@kQ!#S:BQ!#Q|P!vL+!#@]J!s+$@!u4-GQ!#QV,Q4J!#7W$5>!#QEBQ!#P}~!#P}B!#DRl4w!#OHW!u''!#DD$oQ5>!#D9g3S5?O6!#AF2!}G'4rQ!#x:&Q2;O2S5@Q4]!}w,S5A!#Ay4Q2=Q4qO2!#Ao8i!#Ao$5B!#Ao'!s<%!xs%C!#AzE5BQ5C!#Azci!u\$!#LM$iO2!#B&&!#A>~!#A>;4wQ4vO3!#A0ax!#8C$!#@zcQ5=Q5?O6O:O6Q4}Q!#>5,52Q!#>,$D!#<s%53!#>,%E!vj&53!#>,2D!#>,+E!#>,%!t@$!#>$5EQ!#=/$!#ul>2Q39O1S5F!#>0+G!#>0,G!#>0%HQ28Q55Q2l!#>0%I!#>08!tA%g01RV!#>0/2?!#>0+2?!#>0%lQ1cQ5Hg01TI!#>0$V<!#>0F!ss$!#>0&A!#>0H!#}#$!sU,!#>0'l!#>092?O2Q2l!#>0/Q!#>',Q59Q!#=f+j!#=f$5;O3S5Jf<Q2l!#=a/l!#=aFA!#=a4kQ!#=N~!#=N/!#Jb1!vO$3S5K!#=dZ!#JN$2?O2S5L!#=o_lO2S5MQ45Q2k!#=o~!#=oo!vW+!#=ol!vj%N!#=o~!#=o~!#=oQ5K!#=ohN!#=ojO!#=o4kQ!#=H8@!#=H=k!#=H%P!#=H/k!#=H%Q!#=HFPQ5Q!#=Hck!|\$!#=H$k!#=H~!#=HE5K!#=He5L!#=HkMQ5O!#=H8E!#=H%R!#=H&G!#=H%S!#=H&G!#=H2R!#=H+S!#=HASQ!#<G$!#TJ=!#=@-T!#=@,T!#=@%UQ28Q5IQ2n!#=@%V!#=@8!t9%g01Wo!#=@0B!#=@,B!#=@%nQ1cQ5Ug01Yb!#=@$[U!#=@GB!#=@,D!#=@IB!sU1!#=@'n!#=@:BO2Q2n!#=@Il!#=@%JO3f<Q2n!#==/n!#==FD!#==4m!#==~!#==@B!#==$W!#==aBO2S5X!#==_nO2S5YQ45Q2m!#==~!#==pW!#==t!vj$Z!#==~!#==~!#==RW!#==hZ!#==j[!#==4m!#==9C!#===m!#==%\!#==/m!#==%]!#==F\Q5]!#==cm!|\$!#==$m!#==~!#==FW!#==fX!#==kYQ5[!#==8S!#==%^!#==&T!#==%_!#==&T!#==2^!#==+_!#==A_Q!#<D$!$U#'f=Q1m!$P[$3F!sF$!tL$`Q!#<l,g01]HS5a!#<q+!sm%g01^oQ1m!s%$!#iH$!$cx4!$_R$h!#>5$bO!$_G-5c!#=G+5c!#=G%bg01`!#=A%bUQ3D!#=D%!$PW+f!{0&dO2S5e!#=Z=!t-$!#=Z&P!#=Z15!{D$!#=Z2g01dHS5f!$i~$5g!sb14Q!$Ib'!$IZ'5dQ5gO2S5hQ2aQ3K!}?$!wd$!s8$!#re'5hQ!$X|&g01dfS5iQ1bQ1W!$Ie-4!$T6$S5jO2S5!#H$&lO3!}f-L!{P&!|~-!s9+Q3HQ4b!s7%!#rg$O!#rA$!$,5&5mQ5hQ5h!yb'hO2Q2aQ5l!~Ld`Q5k!sk:\!skF\!sV'!tf$!$-%&Q4fQ1\!$,|+!sT$C!s+$DS5nQ1]Q1]Q4kQ2_Q5j!#{GQ2^!sZ$dQ10!s%&!s`'g01eCS5o!sh&!sk$Q3HQ!wy'!t_%S5p!t`3qg01ecS5r!$NL,Q!$AC&!xP'!#|b&!x^'S5sOBO<OBQ1nQ1nQ4tOB!#5o:g01fJS5t!yQ,A!yQ/S5uO2g01flS5vQ1{!$M=%5u!#39'!u9%5uO2S5wQ5uO3O2!$>6%5u!$6^$!sO&wQ1b!|K&!zi/B!t>1xO2S5y!v>$!#AX/!#?M,!$E0%gFS5zQ4;Q47!$DY&;!$DL&GO2S5{O3Q4<!{f%|!s]%Q!sX4g01h2!wi%h[!tv$f!tZ&Q5{O3S5}!sl-~!$E8+O3!#?JLg01i<S60!#?D8!$DB84D!#9}AwQ3{Q3r!s2$!$>3'!vf+61O3S62!#?q&7Q!$EQV62Q4?Q3z!#:~&!$EL95O6S63!t4$!$@O^!$AF%!$Fg&S64!$51O!s+%!$P{$vQ3qO3Q4vO3S65!v;&5gO2O3!vT$!sR%x!sG$!#FsWi2H4__p!}d%H!z]0!|6$f!{\&f1Q1Wf0!w_/6!|0-66!|0$f!{|%4SQ!$P<,!$G>%2O2!#7\$67!u8$Q1UQ4!$n&$S68!$'2&!#H$:!s+$Hf!$+F%f3!}9$S69!$X=&!}8$F!}806:O2f3!s>&f4f6O6!#?s,=i2I!$Pd%!v;%Ii2J3z!$Q&%Ji2K3H!s3&K!#@@6!$Pq'5eO2Q45Q5d!#C8H!}u:Q!$P8$!}V$!$Oe,6;!}T,d!wN$O2S6<!#J&B!z1LzQ4?Q65!zi+=!ySCQ!#C{%qf0O2!#M:,!$&_$S6!#zB-129!$Fc'f4O2!wE-!#M2a!v5-!v'E!uxAqQ4?Q!$R_'!vUI65!#M7/S6?!vUIf0Q3MO2Q1oQ6!#z;1!vJ05!vJIO3!#Y,-5e!|f%2b!$I|+OO2f4O6O@!#Gs-!$j#8!$j&$4!#EX%6@!#Ec'6A!#H6$6BQ5`!#=9%6A!#H916B!#H9+`!#H9/!#Dx&!tC$!sr$!#]u%6A!#FW$5`O3g01i`S6CQ1>Q6BQ1>!$o_/A!$o_$!s,$yfA!$o_+Q2Uf?!$vs;@!$x~16D!$2C%O3!$u{1!#Gk,!u:$f<O2S6E!$rk2@O!$rk&6FO2!$q}16F!$3I'!s>3!#tW&!s>4B!s>+S6Gf=O5!$9k$!#H[$8Q21!u],>Q2OQ2PO3S6HQ6B!u50=Q2;!t+%2>!s-&A!s-&D!t+&I!%'-+Q2UQ6HQ1SQ2L!#LK$6B!#LK$6JQ!sO%f1Q3AQ!#LF%1Q!t@%6If<g01j<Q1S!s%$!#LG$]!$7^,]!#Kq%Lg01ko!#Kq$mb!#Kq,Mf>!$QQ$6K!#Ke=!sz$!#B@%!vN,!wU'6D!wK'L!$Qz'6M!#cA&;Q!s2%3HQ!#Q[$!$874]!t#$!sd+!#L&62:!$@d$6NQ2K!#L&/!s8$!#L&'6N!sT$!%'s0!#DC-?!#L-16OO2S6PO2S6QO2S6R!#L0I5mQ6NQ6N!}6'NO2Q2KQ6R!#Kec9Q29!#W3&9O2Q2JQ6!#nH:W!s|FW!sV'!#Kv35p!#Kp2!vR$[!#Im&[O2Q2IQ6P!#MD_!#Lk/HQ6O!#LkRG!sZ$!#Lk5Q!#Lf-5qQ5r!$r6,V!#L;3!#L'&!s$$<!$sQ$f?!$tz-!s_$MO2S6S!$sQ7!t,1!$tY$RO<f9O4S6TQ6S!$tN+@O!$tN,!$s8$6U!$tN?Uf@!sR&!wF'!#57&<f;O4S6VQ6UQ3X!#6u$!$t;&A!t%%WQ!#N$$5xO2Q!#Mg/x!#M>+yQ5x!#M\-x!#M\/y!#M\8C!|?1!w@$!#MV9!#B'+~!s/'|!#LF8c!sU$ef!#A{&3O2O4!#AzC!#LUO63!#?NA!$s0$2!#Et'X!#Le,wQ!#LU$Y!#LUaY!#LUG6O6!#LRF!#gv,!#L]@n!#KQ,q!uI't!#L1+6XO3!s$$!#KgPi2L4__x!#7K$L!s+$@!s+$H!xt3!#Kp$!#7:%f2Q1Wf!#J#/Z!#Kp-Z!$w6$6[f4!#9W$|Q1qf2O2S6\!zZ&4o!$lE4!sS$O2!#KnAL!#Kt1!#Kg1G!{C1!#Kd$G!$ul'CO2f4f6O7!#D',!#C}$I!s+$J!s+$!#KU:5@Q45Q2:Q!~y%!}v06W!#Gh/4FQ!$n7&!tH%AO2S6]!$nA'EO1Q6]f5f8O5!tZ-!#I'<!tAFRQ!$ii&!t+&4f:!#DR%!#FeO2;Q1]O2Q2LO3eQ6Kf8O6Q1MQ6HQ2EO2g01oUS6^f>Q46Q57Q2RQ1>O2S6_Q5:!s4%!#B%%4Q3`Q6_O1S6`!%<&$3AO!#GTC2Q!#GB-a!#GB%bQ6J!#=2&a!#GB2b!#GB'6J!#GB=a!#GB,a!#B$$6JO3Q!#G=%b!#G=2B!#G=$!s,$yfBO1O4S6c!%?8/@!#GC;A!%?8,6dO1S6eO2S6!#gi%6gO2S6h!%?87=O2S6i!#Bk&f!#Bk&jO3S6k!#H#1?!#CF,i!#Gu2A!#Gu+l!#GE4l!#Gu9l!#Gu9l!#Gu0mf>O5f3!#Gu'6GQ1BQ38Q!v@+6kQ6bf0f>!#G?'6k!wQ&26!wQ,26!$&d$6n!sR%f3Q3Ag021A!sY$c!sn,g022kQ1e!#ld%11!%Sy$6o!#N&0!%M@&!#lb0O1S6p!tD&6oQ6p!xo&ng024^Q3Dg026Q!#Gn+@!%;I$6q!#Gn&tg028DS6rf0Q1M!xn&A!xn<B!xn/sO1S6tO2S6u!xn&vO2S6w!xn8>O!#5p&6u!#5k&Q2O!#6K$z!#mc-1>Q6!$+y'tQ6rQ1MfA!u/$!#V<$!sT31j!sT/f0Q6w!sM43HQ1!$MS$!uk&9eS6x!$'Q'6w!tW1!$'V&6!$,p'tQ6xQ1i!tP14!#9A%!$bK%tQ6x!#iB$!sI$Q1o!$a~$S6y!#8H$Q1o!#ib%6z!sX,!$bJ%z!#8t&S6{Q6y!sF,3!%1''!sF%g02:B!sn%!$b68!tj$!#GS&!tp%6{pB1!s;$112Df0Q1iQ6vQ4_Q1o!s2%O!%7k$i!xa,5yO2S6|!xJ&}!#{+/o!#Gf/!#=\$HQ4bQ6z!#p116~!s{$!$O:&1iO2Q6vQ6}!#KJb6uQ6|!#Ikk6tQ5y!#IkQ6s!sZ$!#IkHBQ!#l\%!#G^'B!|U$70!#Iz;!#o#1LQ1CfB!#J%-B!#J%&71!#J%8!tC+70!#J%-<O4Q71!#I~+CO!#I~,C!te%2!#I~AC!#HF&!uF+C!#I~%>O4Q72Q3X!%6y$!#I{&DO1O2Q!#pz-E!#eP/73!#J417!$Qi+!#Ib$73O2S74Q73!#By,73!#J?-74!#J?26:!#J-6!wm&!#e,;!s/%:Q5}O3!#e8675!#JF2!%?&$f1Q3eO4S76!#JGp!#efCO!#Gi%6X!#J4$77!#bz'!#cOA3{Q!sS+S78!#JdY77!#Jd/S79Q4DO7O7S7:!#o~e6X!t#+;!#hsI!#rq$iO2S7<Q4O!#h~+!$7GZ!zZ/6Z!z1'f0Q6ZO3S7=!zQ%6[f!#@,$7>Q6\!#6]&7!$7kB!#Im%^fJO1f3f4f6!#Gk/!#IGJ3!#DQ&!#:u$h!#m|$6g!$4>&bQ6gO!#kH,!#88%wO2S7?!#88$7@!$4>B1bQ1b!~V'bO2Q6gQ7@!#7vcfQ7?!#7vleQ5w!#7vRd!sZ$!#7vHA!#Ec%!#5V+!#X4$7A!#7vFS7!#7y+A!#7y-A!#7y'C!#7y8!tF+7A!#7y-;O4S7DQ7C!#7|+B!#7|-!#9c%E!#7|A!#9#,O<f=O4S7FQ7EQ3X!#YZ$!#7s&!#8s%G!#7v/D!#7v0HO2S7I!#7y0H!#7y2!sK$JQ7H!#7y-H!#7y/J!#7y'S7KQ7!#BS$!#7t6!#7;,!#6~D!#4ED!#3p,6=!#3;Z!~d&!}1%!~dMI!~d_!#C]%6g!#TI%oQ7@!%:v2!#CG26~!}|&7B!%7I%4mO<Q!yi%!xr07GQ7IQ!wP:!#<IK!#u2$HO2Q4:!#<Q7!x9N!$,1S!#;+>79Q!$'TH!y5-!#:vV6X!#y986?O8!z'RB!$&d;!#:3,!#AJ$!zJ$f3!#yG+8!$GT6!$&'@!#]51I!#eR1!z|/f7!#],W3O6!#:`%1j!#:`$1i!$EH4!#BP$!$EMIzQ4?Q7<!w4+!v{9!#57&iO2f!%U2$;!$#'0!tR_!#?m$!#~>'!tR=!#NE$s!tR,i2M6__sat!s6%Mi2N!s6%1!s6$N!#^&'!#S5$j!#>7$1zO3eQ6q!#^&'kQ2OO2g02:bS7Lf@Q46Q!#]w/EQ6jO4!s=4OQ6hO4Q6`O3O3S7M!s8%Q3DQ3>Q3?g02<MS7N!#Th$O2O2O6!t@,NO2Q6^f@Q7MQ2N!#^k%!#^i,g02<oQ6bQ3GQ6oQ1N!#Wo$!#wr'S7OQ27!#sr&6O!#^d07OO!#^d&27!$H;0@g02>O!#ZX/27Q!#[%$O2O7i2O4MEM!%4M$OQ6Jf0!$1b%GO7Q5`!s5/!s$'i2P6L10FIN!s@$PQ2vQ2yQ3!tn$1BQ2xO2!s:${Q3!%Lq&2Z!#WE&>f0Q2d!#W=+!$\|$ZO2Q2zQ7Lf<!wW62Z!wW82W!wW-P!sO%!wW+Q!wR%2Z!wR+2vQ2}Q35!#[P+<!%p:$7QQ4Y!s<'cQ4YQ4ZQ7Qf5O6Q2|Q6^f<Q7PQ2M!x#'2vQ30Q34!sp0NO2S7R!u]/1j!#|T'7S!#ZF+7S!ul&!~6$7Rf!sy$~!t6,N!t6/2Q3!#[&&2W!vc0b!vc3WO2Q31!vc%7P!v@%!v-4W!v-'g02@1S7TQ2RQ!&#9%Q46!s4$E!s/'M!s/'N!s/'O!s/&1!&3{'gO1!#fH$7U!sB0!$yN%S7VQ3`Q2R!#s`$!s$'S7W!u5&0S7Xf<Q!&#&$2Zg02AXS7YQ1L!tZ&2EO3Q5v!s7'M!s73N!s73O!s727U!s73V!s7$g02B2S7!y8%!s$$Q3>!tC%!#`$$S!tP&7WO3eQ7TQ7Xf<!&%]$2Wg02BOS7[!tw-O!tw3OO3S7\!tz1!s:$]!t}1!s:$^!u$1O!u$3OO3Q!t{%S7_O2S7`O2S7aO2Q7[Q7\Q7a!s/$]Q7`Q7YQ7^Q7_!uG'OO2!w@'!uM'O!uM%g02Bi!uO$O2!#>0$3eO4!s$1i2Q3Hd!%fs$Qi2R3Hok!x&$Ri2S3Hnw!s3$Si2T3H14!s3$Ti2U3H1!xQ%Ui2V3H1!$$O$Vi2W3H1!#^_$Wi2X3Hk!s@%Xi2Y3Hk!s@%Yi2Z1d!s1$Zi2[3ro!%Ty$[i2\3me!s3%\i2]4regs!s4$]i2^1!tg%^i2_4RCa!sr%_o").
Qed.

(* the last pass: falls through to the ret *)
Lemma memset7168_last {RCa1 : RunCtx}  : forall regs (mem rom : word -> option byte) (d ret : word),
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + 7128) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 -> getr regs 14 = Z_to_bv 64 40 ->
  (bv_unsigned d + 7168 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + 7128)) 32 = true ->
  exists regs' mem',
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x2068c : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + 7128)) (zeros 32)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof.
  intros regs mem rom d ret Hra Hret H11 H12 H13 H14 Hnw Hok.
  pose proof (u64_range d) as Hdr.
  eexists. eexists. split; [|split].
  - stw F_20574 D_20574 (Z_to_bv 64 (bv_unsigned d + 7128)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_20578 D_20578 (Z_to_bv 64 (bv_unsigned d + 7128 + 8)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_2057c D_2057c (Z_to_bv 64 (bv_unsigned d + 7128 + 16)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_20580 D_20580 (Z_to_bv 64 (bv_unsigned d + 7128 + 24)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    sv F_20584 D_20584 (Z_to_bv 64 8).
    sv F_20588 D_20588 (Z_to_bv 64 (bv_unsigned d + 7160)).
    stepb_ft F_2058c D_2058c ltac:(brc).
    stepret F_20590 D_20590 ret ltac:(pin; reflexivity).
    OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_mst_refl.
  - apply wb4; lia.
  - unfold memset_clob. solve_regs_agree.
Qed.

Lemma memset7168_loop {RCa1 : RunCtx}  : forall (k : nat) regs (mem rom : word -> option byte) (d ret : word),
  (1 <= k)%nat -> (k <= 223)%nat ->
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 8) ->
  (bv_unsigned d + 7168 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (32 * k)%nat = true ->
  exists regs' mem',
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x2068c : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros (32 * k)%nat)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof.
  induction k as [|k IH]; intros regs mem rom d ret Hk1 Hk2 Hra Hret H11 H12 H13 H14 Hnw Hok; [lia|].
  pose proof (u64_range d) as Hdr.
  destruct (Nat.eq_dec k 0) as [Ek|Hk0].
  - subst k.
    destruct (memset7168_last regs mem rom d ret Hra Hret) as (r' & m' & RUN & EQ & AG).
    { rewrite H11; f_equal; lia. }
    { exact H12. } { exact H13. } { rewrite H14; f_equal; lia. } { exact Hnw. }
    { ok_sub Hok. }
    exists r', m'. split; [exact RUN|]. split; [|exact AG].
    rewrite EQ. replace (bv_unsigned d + (7160 - 32 * Z.of_nat 1))%Z with (bv_unsigned d + 7128)%Z by lia.
    reflexivity.
  - destruct (memset7168_iter (S k) regs mem rom d ltac:(lia) Hk2 H11 H12 H13 H14 Hnw)
      as (r1 & m1 & RUN1 & EQ1 & G11 & G12 & G13 & G14 & AG1).
    { ok_sub Hok. }
    replace (S k - 1)%nat with k in * by lia.
    carry AG1 Hra (1:reg) Hra1.
    destruct (IH r1 m1 rom d ret ltac:(lia) ltac:(lia) Hra1 Hret G11 G12 G13 G14 Hnw) as (r2 & m2 & RUN2 & EQ2 & AG2).
    { subst m1. ok_sub Hok. }
    exists r2, m2. split; [eapply msteps_trans; eassumption|]. split; [| eapply regs_agree_trans; eassumption].
    rewrite EQ2, EQ1.
    replace (bv_unsigned d + (7160 - 32 * Z.of_nat k))%Z with (bv_unsigned d + (7160 - 32 * Z.of_nat (S k)) + 32)%Z by lia.
    apply wb4_more; lia.
Qed.
