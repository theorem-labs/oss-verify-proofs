(* musl memset(d, 0, 7168) at 0x20518, for inflateInit_'s memset of the
   inflate_state (state + 8, 7176 - 8 bytes). Same style and code facts as S8Memset's memset304_run (whose opening
   steps this reuses with n = 7168), with the 32-byte loop (0x205f0 .. 0x20608, 223 passes) as an induction instead
   of unrolled. The final memory is wbytes mem d (zeros 7168) (ZStores.zstores_cover, as memset304_run). *)

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.GcF06.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_zlib_uncompress3_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import StartupTac S8_code_20000_20a98 S8Memset.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8Memset7168 () := KReplay.lz_vm "#$:EI89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00I47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sq+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!uq>6option!sH45Peano2le00K!vU@2!sEA1!s~3Logic2eq00C!x`u8PropExec4getrK!v6D!wK>1Z!uQ4!u2%4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!sm=sub!sC=mul!sC<6of_nat!vB@1!sd<2lt!tE=pow!zQ<4bool!}E=?!s<2>!}U$!sE+8store_ok!sfK3Run<run_segmentsC:!zVt5WorldVSrc_!sk$!sp:_repro1M?loaded!t`,!#5r|rc_inp!t/}5rc_s!t-~5rc_mbK!ybA1!#3q~9u64_range!#5A73and00!|4>e!#3l72ex!#6:;x00!#;tvCatSim6msteps!#7E~ec4mkst!t/~c3fx!u7w7CatExec6wbyte!}Nw7ZStores5zerosC!xo13Nat3sub!tFv5Hoare:regs!sJ%C4!zp&5Lists4List2In!w{wS8Memset;m!s,$_clob!y3~c6regupd!#9WY@word_to_le_!xt$K!~U<1I!t1Y=machine_state00K!~L~!~L%!#@y82eq!#AY-!#Di92!{mwWalkTac=step_sd_at_pc!t7vCS8_code_20000_20a987W_20598!t=~!t=0F!t=%!#:cA2!t]~!t]0D!ut&!y$78eq_ind_r!}V~c6v_addi!#Fz@9bv_!#Fx$I!#Ev>0C3!sl%7tactics<f_equal_help!#5;'9micromega;ZifyClasses7rew_iff!sMB5mkre!#Gm34Znat5Nat2Z6inj_le!sH>9is_nonneg!#>h;>pow_po!sN'I!#Kb<!#?T<:pow!sf&!z+=list01I!uj5:ZM!uu,!t#$!xg$!#Pl=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI22!sIE4!sIE!tZF5!uPD3Op2!#9`=!v_%1!wF<8B!v8&!sH6!zs-CZ!sT$Checker_sound!sXA=!sX0C!z'<4find!#;MvStepTac6u_Z2bv!}jB!x?7!}j;2!wZD5Psatz06!sOK5!sOK7!sOK!uFO1!~JF8!zFI3!sqF5!sJF3!t=I5!|OE7!yqyoreOk<!#X~&_sub!#;/A;!#;V%_rev!#>]8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#=5Dapp!#>d=N00!#?R@5bv_eq!#ET~!#ET4c!#ET~!#ET4c!#E4~!#E44!t=w7L10WalkCl10_!{<+wchain!#=2<prod!#iZ=!sF%1!xj~!xj5a0!xj~!xj5!t=~!t=2D!t=~!t=6!vk%4!vk~!vk64!vk~!vk6!t=w7SeqExec<step_addi_at!w{~!w{6!#T&~!#T&4!t=~!t=2!w{%8!#pa?3!#qd=ax!sC+5!sB$8PeanoNa!#aR+!#Ps<;inj_sub_!sm/!t238max_spec!#hK8or!#L77!#Bu:3!#CrJ!#K0>3Pol!#CgG6!#?{76!#WZ$!{#~!{#6!#=U~!#=U4a!#=U~!#=U4!t=x!#a%&Agetr_!#ey$s_miss!t;~?step_bltu_tk!#b@~!#b@6b!#=~~!#=~4b!#=~~!#=~4b!#sH~c5c_ltu!#6$<lt!$%'<6ltb_lt!ym~@!{&0hit!#jcC!#zA~c4btgt!#m[~!#m[$!u:w!#tF$>!#tF+_updK!#:9:!#{x85Fals!$474!s],2!u/|?!u/-refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require L10Walk.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StepTac.chain_step ::= OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_chain_step.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.ok_sub Hok ::=
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_peel; OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_peel; eapply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.unorm; Stdlib.micromega.Lia.lia.

Abbreviation SEGS := Src_zlib_zlib_uncompress3_fuzzer_repro.M.loaded_segments.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* the branch conditions with symbolic counts *)
Ltac brc := gres; pin; unfold c_ltu, bv_ltu; unorm; first [apply Z.ltb_lt; lia | apply Z.ltb_ge; lia].
(* (the run file S8Memset7168R defines gfin for its closed register values) *)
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
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x206c8 : word) mem rom) (mkst regs1 (0x206c8 : word) mem1 rom)
    /\ mem1 = wbytes (wbytes (wbytes (wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 8)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 16)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 24)) (zeros 8)
    /\ getr regs1 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat (k - 1)))
    /\ getr regs1 12 = Z_to_bv 64 0 /\ getr regs1 13 = Z_to_bv 64 31
    /\ getr regs1 14 = Z_to_bv 64 (32 * Z.of_nat (k - 1) + 8)
    /\ regs_agree (fun r => In r memset_clob) regs regs1.
Proof.
  ltac2:(KReplay.run1z (kr_t_S8Memset7168 ()) [] "#&PIp%1p%2p%3p%4p%5p%6p%7p'2g0000g001SS10g0022g002^S11g003<S12g003aS13g004FS14O1O1S15O1S16g004kS17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g005NS1@Q!sv&9!sd%AO1pB1000S1BQ1B!sO%60S1Cg006JS1DQ1Dg006iS1E!sY%Ff4O2Q1Cf5Q!sD$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9FO1S1GO1S1HO1!s$%S1I!s1'!s$KS1J!sKE!s$~!s$~!s$~!s$nS1KO2g007HS1L!#4I$7bS1Mf5g009CS1NQ16g009fS1OQ12Q15!s]%Pg00:DS1Qg00:`S1RQ16Q1PO2dO3S1S!s{$;CS1TQ1=g00;iS1Ug00<FS1VQ1=f2!sH$=0S1WQ1O!#6r,2!s%7!s>%!#75%XO1S1Y!u8,Z!uG1[g00=MS1\!s~$;O1S1]g00=jS1^f6O1O2!s$&3Q!ui$Q1Mf6Q!u_$!tX'!t0$_O1S1`Q1QQ!uS&`!uS&aO2Q!uN'>JS1bO2S1c!su/7!su-YO1S1d!sm-d!sm&e!sm'Q!vx&!s%+!u^&fO1S1gO1S1hO1S1iO2S1j!t5/8!u+1!sV$kO1S1l!t=-l!t=&m!t=,UQ1\Q1]Q1^f9O1O2!sg$9O1S1n!v7%g00>hS1o!sQ$!wu$6!sL&3!s%=kO!yv8p!xW$?D!se'!uS&q!s6$<O1S1rO2S1sO2Q1Lg00?aS1tg00@Ag00AAS1ug00B:S1vg00DLS1wf<O1g00EmS1x!s2&GMS1yf<O1O4f9!u]-!u2$7O2Q1WQ1[!um,;!xu,Q1JO4g00HmS1z!uq$IMf8!s|$K3S1{g00KNS1|Q1b!sv&8O2S1}O2Q1oQ1}Q1sO!{3%KjS1~Q1?Q1?g00LDQ!#>-%{g00L^S20Q1uQ1vQ1wf@O1Q1x!s,%yf@O1O4S21g00NAS22g00ObS23f>!xO$=!|/4!|8/!s/+<!w<-24O1S2!}a%26!s=,7Q1QO3S28f=f<O5Q22Q23f1Q28f0f<O5O3Q1{!yw$Bf0g00QBS29Q!s%'f=!vy3;O2S2:!v|3?!v|'S2!sG$<g00RdQ1IO1S2=O3!sl,2;Q1nO2S2>O2S2?Q!sD5OQ1:O1S2@O2S2AO2S2B!sL93Q1_!u[%CO2S2DO2S2E!sQ$!uK,!|D$1!|D'P!v'&F!|$/!uD4g00TES2Gf?Q1DQ1EO1O2S2HO1S2IO2S2JO2S2KO2S2LO2S2M!t<;`!t<&NO2Q!#34$!sL7d!sL&OO2Q!~K%!sL7l!sL&P!u00J!vj$O2S2Q!{-$T\S2RQ17Q16O1S2Sg00V@S2TQ2S!xK$VWO3i201rpB0120S2Uf>f1O3!#5w'2O2i214mem1!sI$1O2i225regs!s7%2g00X?S2VQ2Vf<Q2P!#3h4Q2Gf=!vX,!v\%W!tx+XO3S2YQ2F!yp39O2S2Z!wR&2W!yf'[O3S2\Q1~!|k+Q!|f/?!|f%!s,$y!zF$4S2]!{M&=Q28f<f;O5S2^!s:%Q!u1%=!u1<>!xc/_O1S2`O2S2a!zu&bO2S2cO3!u76:O2S2d!u7'a!u7'eO3S2f!}#%;!}#2Q!|z/<!xH-d!|p3>!t_%g!sz%hO2S2i!{}3h!tr&jO2S2k!sD5!|a%lO2S2m!sD6!|T$!sg$o!|T6Q2fQ!|G$2e!s?6!{J7!s?$!{=7!s?$PO2Q!vg%RQ2Uf=Q2f!zG1!z?%!v@0;!u#-Z!v@3=!#42+pO2S2qg00YbQ1IQ1cO2S2r!uf0p!zO+sQ!sA42@!sA%t!sA6C!sA%u!sA$S2vg00ZjS2w!zT0>!zT%!s,$y!x&$4!zQ&<Q28f;f:!#71&Q2\Q28Q2vf:O5S2x!y5-Q2v!ut22q!w}%2s!s-&t!s-&u!s-$S2yO3S2z!w21\!w}$S2{Q!|Z%|!sE4NO2S2}!x-$S2~!sE4OO2S30!x4$S31!sE4PO2S32Q!~7$3!x='<Q2\O3S34O2S35O2S36O2S37O2S38O2Q2xg00[Eg00\LS39Q2]Q!}X'f=!#;J32Q!#:q,3:!#@z&=Q3:!#@z$3;!|O%2i!w]%3!~S$f0g00]oS3=Q1@Q1>O1S3>g00^IS3?!s6$O2S3@g00^kS3A!wT$]!#3;'g00`TQ1SQ1a!t_$1Q1_O1S3BQ1b!tP&!s2$!tP$Q2iQ1cQ3;g00bCQ3=Q1tg00d2O2S3Cg00dRg00fAS3DQ1>!sT$>!ve%g00f_S3E!t{$hBS3F!s}$NQ!t7'!{|%Q2<O3i231b!{~$3Q3Dg00hjS3GQ2hQ3G!w['!zj&f0!ti$!s_+41z!s_$4g00iHS3H!sY$!sV&O1S3IQ3I!#3L&bO2!s{$=!sK%!#Ws$Q3IO2S3Jg00ieS3KQ1Cf>Q1KO2Q1|!#4Q%!wz$ZO1S3LO2S3Mg00jLS3NQ10!sq$CQ1^Q1|g00k1S3Of>!s^'!t9&!#5>&3PQ1KQ3L!s>&!st%QO<f8O4S3RQ3MQ!tO$Q1Ff?!tO&q!#?o'S3SQ!tB4Q3OQ1FQ1q!t:'qO2S3Tf?!s]&!tQ,!sj&UO<f:O4S3VQ3Sg00kSS3W!#CG$!#DI$^f@!sP%Xg00l8!tP$rO2S3YQ1o!sH$q!ti&b!s?$!s<'sO2!vp%!#[k%3Z!sK'!ta$[g00l`S3\g00m<!s|%f1O3pB0000i252Ha!x9$5S3]Q3[Q3\!sf'!t$/!sF$^!v\$Gg00m`S3_g00n@S3`O1g00nlS3aQ!s3&oLS3b!sP%ojS3cQ3Gf!zz$df1g010HS3eQ3GO1O4S3fg010fS3g!s8$g011DS3hg011hS3i!s;'2SS3jg0132S3kQ3kg013RS3lg0142S3m!t<$14]S3n!tt$n!s7%5@S3o!wP$4O2S3pg015cS3q!sD%6FS3r!sD$[O2S3sg016iS3t!sh$!s?%]O2S3uQ!sk&!#KF%2S3vO3S3wO3O3S3x!sS'bO2S3yO3g017LS3zQ3xO4g0183S3{O7g018SQ!uJ&Q3lO2S3|g0195f0f2!~E%Q1zO2!}4$tg019gf0f2O2Q1zO3dg01:S!t7%f1O3O4S3}i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#B]$9i2:4__x!#;c$:!xL%Q1L!s+$U!~U&!#;]+f!uo$~O2O2S4!~o%Q40O3!y5$9!s+$:f0Q1^fDO1!#@T%@O2S41O2S42i2;7__arith!tZ$;i2<7__sat15!s7$<i2=!s7&6!s7$=i2>4cstr!s4$>i2?3Hk0!s3$?!s+%O8!t6%Q2iO2S43g01;2S44Q2hQ!~7&VQ3SQ!|y&3XQ3YQ3ZQ3]Q3^p-0!{7'1<TS45Q3`g01=4S46g01=`S47!sD%>I!s-%?2!y&'g01?[S48!s6$FO2S49O3Q!sV$Q!s<&!#C~&!s6'EO2S4:O3!y5$@DS4;O2Q3_!|B$O3S4<Q!|O&Q3fQ!{t,A0S4=!yK,jQ!{e$Q3lQ3h!s=9m!uL$vg01ATS4>!z[&3LO2S4?O4Q3{O7S4@Q3?Q3kO1Q!t,9g01B;S4A!tIVyQ4>Q3p!t9&g01B_S4B!sX7f4O6S4CO7S4D!t^+!t'Gx!t'&O8O8Q3|Q3}!{g%!{[%!{R%!{J%!{B%i2@4__p!{^%@S4E!xk+Q1|f1!v<&FQ1{!#5T$f1O2f3O2S4G!#5e&Uf!#U]/!sD%H!{t%I!#7'0!{x/!s+$@S4Jf0Q1oQ41Q!#WR$!|4%41f5f7O5S4K!{{%!{p%!{e%!{]%!{V/!{;E!uK&!yd8Q!y_X!#51$qO2S4L!wB$v!yZ+M!yZB!t$B!#7P$p!t1'p!#\%$1CCS4Ng01Cj!u@$LQ1=O3S4O!tE+P!yAJxQ4NQ!s^+!yAKS4Q!y0+Q1qf1O2S4RQ1oQ1Uf1!tu$!x1$S4S!x?$I!#<r3!xm/S4T!#5j+41f4f9O4S4U!x\GO3S4VO6!#Bj%3EQ2i!#B+%iO3eQ1Mf=!#H\$4Wf7O6Q!#D<$1c!#D<'f0Q1cO3!#Cj$S4XQ3=!sH%O2S4Y!sg&NO2f6O6S4Zg01DMS4[Q2]!#F|%iQ1JQ1IQ3DQ!#DH+|!#8h%^Q1JO1S4\O2S4]!u|&!#DC$1F5S4^!sQ%Q2hQ!sJ%_!{a&!s<'1]O2S4`!s<%3N!w<,3Gf0i2A1x!sv$A!s9%!#7%$F`S4a!}j$f0O2O1i2B1y!sM$B!sS%S4bQ4_Q4`g01G>S4c!s}&!s%/1U!t1$!t+&!s19!sJ$!s%$=!tH%GdS4d!tV+HGS4e!y$$!tV$4O2i2C1m!sc$Ci2D1n!s1$DS4fQ2h!#F~+2hO2S4gQ4\Q1]g01HkS4h!#E3%!tk&^Q1^!tc;0!#E/+0O1!w7&AS4!wo%]!sD'!vw$jO<OBS4kQ1sQ1s!sA'!zx$lO<!#3Qx!~qE!}tL!~|%xQ3uO3S4mQ4>!~&U!u9'RQ4S!z6&4I!v=&n!}n@Q!}YJ4Q43Q4VO6S4of2!|72f0f0!{{'!w6L!#>Q%!w;7!#5EC!#;`,!v=N1|Q40Q4!ty$!ux/2!uxG!uv'!#3&;IO1S4pO2S4qQ4]!v,+!~}0!sE$rQ4_!~}%2jQ4`!~r6!{l'|Q4bQ4r!sN$!~>^!}Q+4gQ4pQ1nQ!}AN4iQ1IQ1n!|f'nO2S4sO<S4tOB!#40$Q4k!|vN!xf\!|7+r!tW,!|B$v!|B$m!y#X1UQ40!ss&w!s4'!|F$x!y=X!|7,O:g01IPS4yQ17f0O1Q17f1O!#[Q'7f2O1f1f0O3!#KR&Vf3!#Lt$Vf3f1O2O3S4z!#VF%!sI+2f1!sI%2f0!#wD'7f3O1!sA$3!#R~%4{Q4z!sB&4O1!t$$!sB&g01Inf2!tJ%f0n20010!s#$12!s-%0i2E2b!{%%Ei2F2b!#E$$F!s+$DS4|Q!uM44{!vG$E!s+$F!s+$DS4}f0Q1=Q3EQ28Q1OQ18O1S4~O2S50!#]H%3:!#km$5!#VL&3:!#P%$!uf$Q1=Q50!uh$!s1$!v5$dO4i2G1H!w:$GODQ!#^K%!#^H%51Q!#]b$!#^Z;!#^`'5O1S52O1S53!#^j'54!#^j+54!#^j$55Q29Q3<Q2k!#^k$56!#^k$Q3@Q!#^D,!tI&g01JR!#^E+3BQ1n!#^=,n!#^=%kQ1cQ55g01LAQ3Cg01N0Q!#^'3Q3Ef0Q!#]y/n!#]y,?!#A0&!#4I0!#]o3n!sU14!#A\%2kO2!#53'!#Ba/nO2Q2kO3eQ!#BW%4Zg01O_S57Q2]Q1IQ45g01QNS58!s]$aQ1AO1S59O2S5:g01QnS5;Q1>Q59!#bD%4Q3_Q5:O1O3S5<f!vn$!#Bh-k!#Bh%!#9\7!#Rc&?!#i`'4!sJ'j!~-&2;!#:%+S5=!#:+~!#:+,4v!#:+[w!#:+X!v$&kO2S5>Q44!ux$!#U`K!#@{Q!#SJBQ!#R4P!vL+!#@mJ!s+$@!u4-FQ!#Qf,Q4I!#7g$5?!#QUBQ!#Q5~!#Q5B!#Dbl4v!#OXW!u''!#DT$oQ5?!#DIg3S5@O6!#AV2!}G'4qQ!#x:&Q2<O2S5AQ4\!}w,S5B!#B14Q2>Q4pO2!#B#8j!#B#$5C!#B#'!s<%!xs%D!#B2E5CQ5D!#B2cj!u\$!#L]$jO2!#B:&!#AN~!#AN;4vQ4uO3!#A@aw!#8C$!#A2cQ5>Q5@O6O:O6Q4|Q!#>E,51Q!#>=$E!#='%54!#>=%F!vj&54!#>=2E!#>=+F!#>=%!t@$!#>85FQ!#=/$!#ul=!#>$-G!#>$,G!#>$%HQ29Q56Q2m!#>$%I!#>$8!t9%g01RN!#>$/2@!#>$+2@!#>$%mQ1cQ5Hg01T=!#>$$Ul!#>$F!ss$!#>$&B!#>$H!#|w$!sU,!#>$'m!#>$92@O2Q2m!#>$/Q!#={,Q5:Q!#=^+k!#=^$5<O3S5Jf<Q2m!#=Y/m!#=YFB!#=Y4lQ!#=F~!#=F/!#Jj1!vO$3S5K!#=\Z!#JV$2@O2S5L!#=g_mO2S5MQ44Q2l!#=g~!#=go!vW+!#=gl!vj%N!#=g~!#=g~!#=gQ5K!#=ghN!#=gjO!#=g4lQ!#=@8A!#=@=l!#=@%P!#=@/l!#=@%Q!#=@FPQ5Q!#=@cl!|\$!#=@$l!#=@~!#=@E5K!#=@e5L!#=@kMQ5O!#=@8F!#=@%R!#=@&G!#=@%S!#=@&G!#=@2R!#=@+S!#=@ASQ!#<G$!#TR>2Q!#TJ$T!#=H+U!#=H,U!#=H%VQ29Q5IQ2o!#=H%W!#=H8!tA%g01W[!#=H0C!#=H,C!#=H%oQ1cQ5Vg01YJ!#=H$[9!#=HGC!#=H,E!#=HIC!sU1!#=H'o!#=H:CO2Q2o!#=HIm!#=H%JO3f<Q2o!#=E/o!#=EFE!#=E4n!#=E~!#=E@C!#=E$X!#=EaCO2S5Y!#=E_oO2S5ZQ44Q2n!#=E~!#=EpX!#=Et!vj$[!#=E~!#=E~!#=ERX!#=Eh[!#=Ej\!#=E4n!#=E9D!#=E=n!#=E%]!#=E/n!#=E%^!#=EF]Q5^!#=Ecn!|\$!#=E$n!#=E~!#=EFX!#=EfY!#=EkZQ5\!#=E8S!#=E%_!#=E&U!#=E%`!#=E&U!#=E2_!#=E+`!#=EA`Q!#<D$!$U#'f=Q1m!$P[$3EQ5`!tL&aQ!#<l,g01\hS5b!#<q+!sm%g01^PQ1m!s%$!#iH$!$c{4!$_U$h!#>5$c!#>@&!s5%d!#=G+5!$fg$Q2cg01`?!#=A$anQ3C!#=D%!$PW+g!{0&eO2S5f!#=Z=!t-$!#=Z&Q!#=Z15eQ!#=Z5g01c]S5g!$j%$5h!sb14Q!$Ir'!$Ij'5eQ5hO2S5iQ2bQ3J!}?$!wd$!s8$!#ru'5iQ!$X|&g01d;S5jQ1bQ1W!$Iu-4!$T6$S5kO2S5!#H0&mO3!}f-L!{P&!|~-!s9+Q3GQ4a!s7%!#rw$O!#rQ$!$,E&5nQ5iQ5i!yb'iO2Q2bQ5m!~LdaQ5l!sk:\!skF\!sV'!tf$!$-9&Q4eQ1\!$-4+!sT$C!s+$DS5oQ1]Q1]Q4jQ2`Q5k!#{WQ2_!sZ$cQ10!s%&!s`'g01dXS5p!sh&1!#42&!wy'!t_%S5q!t`3rg01e8S5s!$N\,P!$AS&!xP'!#|r&!x^'S5tOBO<O!#ro$nQ4sOB!#5o:g01e_S5u!yQ,A!yQ/S5vO2g01fAS5wQ1{!$MM%5v!#39'!u9%5vO2S5xQ5vO3O2!$>F%5v!$6n$!sO&xQ1b!|K&!zi/B!t>1yO2S5z!v>$!#AX/!#?M,!$E@%f[S5{Q4:Q46!$Di&:!$D\&GO2S5|O3Q4;!{f%}!s]%Q!sX4g01g!wi&h!t0$5g!tZ&Q5|O3S5~!sl,60!$EH+O3!#?JLg01hQS61!#?D8!$DR84C!#9}AvQ3zQ3q!s2$!$>C'!vf+62O3S63!#?q&7Q!$EaV63Q4>Q3y!#:~&!$E\95O6S64!t4$!$@_^!$AV%!$Fw&S65!$5AO!s+%!$Q3$uQ3pO3Q4uO3S66!v;&5hO2O3!vT$!sR%w!sG$!#FsWi2H4__p!}d%H!z]0!|6$f!{\&f1Q1Wf0!w_/7!|0-67!|0$f!{|%4RQ!$PL,!$GN%2O2!#7\$68!u8$Q1UQ4H!s9&9!$'B&!#H$:!s+$Hf!$+V%f3!}9$S6:!$XM&!}8$F!}806;O2f3!s>&f4f6O6!#?s,=i2I!$Pt%!v;%Ii2J3z!$Q:%Ji2K3H!s3&K!#@@6!$Q%'5fO2Q44Q5e!#C8H!}u:Q!$PH$!}V$!$Ou,6!#Ix,c!wN$O2S6=!#J&B!z1LyQ4>Q66!zi+>!ySCQ!#C{%qf0O!$\v'UQ3~!x8&!#zB-129!$Fs'f4O!#Q0H!vcH!v5-!v'E!uxApQ4>Q!$Ro'!vUI66!#M7/S6@!vUIf0Q3LO2Q1oQ6!#z;1!vJ05!vJIO3!#Y,-5f!|f%2c!$J4+PO2f4O6O@!#Gs-!#s95!#\o+6A!#G|$6BQ5a!#=#%6A!#H#16B!#H#+a!#H#/!#Df&!t1$!sr$!#]c%6A!#FE$5aO3g01i5S6CQ1>Q6BQ1>!$oM/A!$oM$!s,$yfA!$oM+Q2Vf?!$va;@!$xl16D!$21%O3!$ui1!#GY,!u:$f<O2S6E!$rY2@O!$rY&6FO2!$qk16F!$37'!s>3!#tM&!s>4C!s>+S6Gf=O5!$9i$!#HI$9Q21!u],>Q2PQ2!wN$HQ6B!u50=Q2<!t+%2?!s-&B!s-&E!t+&I!%&t+Q2VQ6HQ1SQ2M!#L9$6B!#L9$6JQ!sO%f1Q3@Q!#L4%1Q!t@%6If<g01iQQ1S!s%$!#L5$]!$7L,]!#K_%Mg01k@!#K_$lo!#K_,Mf>!$QO$6K!#KS=!sz$!#B-%!vN,!wU'6D!wK'L!$Qx'6M!#c/&<Q!s2%3GQ2;Q!#K}5!tt$O2Q!sd+!#Kp62;!$@b$6NQ2L!#Kp/!s8$!#Kp'6N!sT$!%'a0!#D1-?!#Kt16OO2S6PO2S6QO2S6R!#KvI5nQ6NQ6N!}6'NO2Q2LQ6R!#KSc:Q2:!#Vy&:O2Q2KQ6!#n>:W!s|FW!sV'!#Kd35q!#K^2!vR$[!#I[&[O2Q2JQ6P!#M2_!#LY/IQ6O!#LYRH!sZ$!#LY5Q!#LT-5rQ5s!$r4,U!#L%3!#Kq&!s$$<!$sO$f?!$tx-!s_$LO2S6!$sO8!t,1!$tW$QO<f9O4S6TQ6S!$tL+@O!$tL,!$s6$6U!$tL?Tf@!sR&!wF'!#57&<f;O4S6VQ6UQ3W!#6u$!$t9&A!t%%WQ!#Mn$5yO2Q!#MU/y!#M++zQ5y!#MJ-y!#MJ/z!#MJ8C!|?1!w@$!#MD9!#Aq'60!#Az&}!#L48b!sU$df!#Ai&3O2O4!#AhC!#LCO64!#?<A!$s-$2!#Eb'X!#LS,vQ!#LC$Y!#LCaY!#LCG6O6!#L@F!#gd,!#LK@m!#K?,p!uI's!#Kw+6XO3!s$$!#KUPi2L4__x!#7K$L!s+$@!s+$H!xt3!#K^$!#7:%f2Q1Wf!#Im/Z!#K^-Z!$w4$6[f4!#9W$|Q1qf2O2S6\!zZ&4n!$lC4!sS$O2!#K\AL!#Kb1!#KU1G!{C1!#KR$G!$uj'CO2f4f6O7!#Cq,!#Ck$I!s+$J!s+$!#KC:5AQ44Q2;Q!~y%!}v06W!#GV/4EQ!$n5&!tH%AO2S6]!$n?'EO1Q6]f5f8O5!tZ-!#Hq<!tAFQQ!$ig&!t+&4f:!#DR%!#FSO2<Q1]O2Q2MO3eQ6Kf8O6Q1MQ6HQ2FO2g01n^S6^f>Q45Q58Q2SQ1>O2S6_Q5;!s4%!#B%%4Q3_Q6_O1S6`!%;p$3@O!#GBC!$Rj-4!#ez-O1S6a!#GQ%bQ6J!#=A&a!#GQ2b!#GQ'6J!#GQ=a!#GQ,a!#B7$6JO3Q!#GL%b!#GL2B!#GL$!s,$yfBO1O4S6c!%?5/@!#GR;A!%?5,6dO1S6eO2S6f!#O&%gO2S6h!%?57=O2S6i!#Bz&f!#Bz&jO3S6k!#H61?!#CU,i!#H+2A!#H++l!#GT4l!#H+9l!#H+9l!#H+0mf>O5f3!#H+'6GQ1BQ39Q!v@+6kQ6bf0f>!#GN'6k!wQ&27!wQ,27!$&a$6n!sR%f3Q3@g020K!sY$c!sn,g0226Q1e!#la%11!%Sy$6o!yc1!%M@&!#l_0O1S6p!tD&6oQ6p!xo&ng023eQ3Cg025T!#G}+@!%;F$6q!#G}&tg027CS6rf0Q1M!xn&A!xn<B!xn/sO1S6tO2S6u!xn&vO2S6w!xn8>O!#6#&6u!#5z&Q2P!#6Z$z!#m`-1>Q6h!tn+Q6rQ1MfA!u/$!#V9$!sT31j!sT/f0Q6w!sM43GQ1iQ!#I^%tg028eS6x!$'N'6w!tW1!$'S&6g!sZ+Q6xQ1i!tP14!#9P%!$bX%tQ6x!#i?$!sI$Q1o!$b3$S6y!#8W$Q1o!#i_%6z!sX,!$bW%z!#9'&S6{Q6y!sF,3!%18'!sF%g029B!sn%!$bC8!tj$!#Gb&!tp%6!$a{$C!s+$Df0Q1iQ6vQ4^Q1o!s2%O!%7x$!#pb+Q5zO2S6|!xJ&}!#{%/o!#Gu/o!s=&4aQ6z!#p-16~!s{$!#p-&1iO2Q6vQ6}!#KYb6uQ6|!#Izk6tQ5z!#IzQ6s!sZ$!#IzHBQ!#lY%!#Gm'B!|U$70!#J1;!#n|1KQ1CfB!#J8-B!#J8&71!#J88!tC+70!#J8-<O4Q71!#J5+CO!#J5,C!te%2!#J5AC!#HU&!uF+C!#J5%>O4Q72Q3W!%7-$!#J2&DO1O2Q!#pw-E!#eM/73!#JC1!s7$!#pr-73O2S74Q73!#C0,73!#JN-74!#JN26;!#J=6!wm&!#e&;!s/%9Q5~O3!#e5675!#JU2!%?7$f1Q3dO4S76!#JVp!#ecCN!#Gx%6X!#JC$77!#bw'!#cLA3zQ!sS+S78!#JsY77!#Js/S79Q4CO7O7S7:!#o{e6!$6Y&S7;!#hpI!#rn$iO2S7<Q4N!#h{+!$7DZ!zZ/6Z!z1'f0Q6ZO3S7=!zQ%6[f!#@,$7>Q6\!#6]&8!$7hB!#I|%^fJO1f3f4f6!#Gz/!#IVJ3!#DQ&!#:u$h!#my$6g!$4;&bQ6gO!#kE,!#88%xO2S7?!#88$7@!$4;B1!s%$!~V&bO2Q6gQ7@!#7vcfQ7?!#7vleQ5x!#7vRd!sZ$!#7vHA!#Ec%!#5V+!#XC$7A!#7vFS7!#7y+A!#7y-A!#7y'C!#7y8!tF+7A!#7y-;O4S7DQ7C!#7|+B!#7|-!#9c%E!#7|A!#9#,O<f=O4S7FQ7EQ3W!#Yi$!#7s&!#8s%G!#7v/D!#7v0HO2S7I!#7y0H!#7y2!sK$JQ7H!#7y-H!#7y/J!#7y'S7KQ7!#BS$!#7t6!#7;,!#6~D!#4ED!#3p,6>!#3;Z!~d&!}1%!~dMI!~d_!#C]%6g!#TX%oQ7@!%;'2!#CG26~!}|&7B!%7V%4lO<Q!yi%!xr07GQ7IQ!wP:!#<IK!$,|$HO2Q49!#<Q7!x9N!$,-S!#;+>79Q!$'QH!y5-!#:vV6X!#y686@O8!z'RB!$&a;!#:3,!#AJ$!zJ$f3!#yD+9!$GQ6!$&$@!#]D1I!#ea1!z|/f7!#]<W3O6!#:`%1j!#:`$1i!$EE4!#BP$!$EJIyQ4>Q7<!w4+!v{9!#57&iO2f!%U?$;!$#$0!tR_!#?m$!#~;'!tR=!#NE$s!tR,i2M6__sat!s6%Mi2N!s6%1!s6$N!#^9'!#S5$j!#>7$1zO3eQ6q!#^9'kQ2PO2g029bS7Lf@Q45Q!#^-/FQ6jO4!s=4PQ6hO4Q6`O3O3S7M!s8%Q3CQ3=Q3>g02;NS7N!#Th$O2O2O6!t@,OO2Q6^f@Q7MQ2O!#^z%!#^x,g02<0Q6bQ3FQ6oQ1N!#Wo$!#x%'S7OQ28!#t%&7O!#^d07OO!#^d&28!$H80@g02=Q!#ZX/28Q!#[%$O2O7i2O4MEM!%4Z$OQ6Jf0!$1_%GO7Q5a!s5/!s$'i2P6L10FIN!s@$PQ2wQ2zQ3!tn$1BQ2yO2!s:$|Q37!#yb&[!#WE&>f0Q2e!#W=+!$\y$[O2Q2{Q7Lf<!wW62[!wW82X!wW-P!sO%!wW+Q!wR%2[!wR+2wQ2~Q3!%Na'Mf<!%p7$7QQ4X!s<'cQ4XQ4YQ7Qf5O6Q2}Q6^f<Q7PQ2N!x#'2wQ31Q35!sp0OO2S7R!u]/1j!#|c'7S!#ZF+7S!ul&!~6$7Rf4O6Q30!t6,O!t6/3Q34!vc'X!vc0c!vc3XO2Q32!vc%7P!v@%!v-4X!v-'g02?4S7TQ2SQ!&#6%Q45!s4$F!s/'N!s/'O!s/'P!s/&1!&3{'gO1!#fH$7U!sB0!$yS%S7VQ3_Q2S!#so$!s$'S7W!u5&0S7Xf<Q!&##$2[g02@\S7YQ1L!tZ&2FO3Q5w!s7'N!s73O!s73P!s727U!s73V!s7$g02A6S7Z!#_q%2O2Q3=!tC%!#`$$!v:%FQ7WO3eQ7TQ7Xf<!&%Z$2Xg02ASS7[!tw-P!tw3PO3S7\!tz1!s:$]!t}1!s:$^!u$1P!u$3PO3Q!t{%S7_O2S7`O2S7aO2Q7[Q7\Q7a!s/$]Q7`Q7YQ7^Q7_!uG'PO2!w@'!uM'P!uM%g02Am!uO$O2!#>0$4eO4!s$1i2Q3Hd!%g$$Qi2R3Hok!x&$Ri2S3Hnw!s3$Si2T3H14!s3$Ti2U3H1!xQ%Ui2V3H1!$$^$Vi2W3H1!#^_$Wi2X3Hk!s@%Xi2Y3Hk!s@%Yi2Z1d!s1$Zi2[3ro!%U-$[i2\3me!s3%\i2]4regs!s4$]i2^1!tg%^i2_4RCa!sr%_o").
Qed.

(* the last pass: falls through to the ret *)
Lemma memset7168_last {RCa1 : RunCtx}  : forall regs (mem rom : word -> option byte) (d ret : word),
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + 7128) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 -> getr regs 14 = Z_to_bv 64 40 ->
  (bv_unsigned d + 7168 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + 7128)) 32 = true ->
  exists regs' mem',
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x206c8 : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + 7128)) (zeros 32)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof.
  intros regs mem rom d ret Hra Hret H11 H12 H13 H14 Hnw Hok.
  pose proof (u64_range d) as Hdr.
  eexists. eexists. split; [|split].
  - stw F_20598 D_20598 (Z_to_bv 64 (bv_unsigned d + 7128)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_2059c D_2059c (Z_to_bv 64 (bv_unsigned d + 7128 + 8)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_205a0 D_205a0 (Z_to_bv 64 (bv_unsigned d + 7128 + 16)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_205a4 D_205a4 (Z_to_bv 64 (bv_unsigned d + 7128 + 24)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    sv F_205a8 D_205a8 (Z_to_bv 64 8).
    sv F_205ac D_205ac (Z_to_bv 64 (bv_unsigned d + 7160)).
    stepb_ft F_205b0 D_205b0 ltac:(brc).
    stepret F_205b4 D_205b4 ret ltac:(pin; reflexivity).
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_mst_refl.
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
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x206c8 : word) mem rom) (mkst regs' ret mem' rom)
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
