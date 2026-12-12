(* musl memset(d, 0, 7176) at 0x218b0 (UBSan inflateInit_ zeroes the whole state). Below, the plain text:
   musl memset(d, 0, 7168) at 0x20518, for inflateInit_'s memset of the
   inflate_state (state + 8, 7176 - 8 bytes). Same style and code facts as S9Memset's memset304_run (whose opening
   steps this reuses with n = 7168), with the 32-byte loop (0x205f0 .. 0x20608, 223 passes) as an induction instead
   of unrolled. The final memory is wbytes mem d (zeros 7168) (ZStores.zstores_cover, as memset304_run). *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* musl memset(d, 0, 7176) at 0x217f4 (UBSan inflateInit_ zeroes the whole state). Below, the plain text:
   musl memset(d, 0, 7168) at 0x20518, for inflateInit_'s memset of the
   inflate_state (state + 8, 7176 - 8 bytes). Same style and code facts as S9Memset's memset304_run (whose opening
   steps this reuses with n = 7168), with the 32-byte loop (0x205f0 .. 0x20608, 223 passes) as an induction instead
   of unrolled. The final memory is wbytes mem d (zeros 7168) (ZStores.zstores_cover, as memset304_run). *)

Require OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.GcF06.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_zlib_uncompress_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import StartupTac U9_code_21000_21d44 U9Memset.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U9Memset7176 () := KReplay.lz_vm "#$9dI89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00I47Corelib4Init9Datatypes3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!sq+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!uq>6option!sH45Peano2le00K!vU@2!sEA1!s~3Logic2eq00C!x_t8PropExec4getrK!v5D!wJ>1Z!uP4!u1%4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!sm=sub!sC=mul!sC<6of_nat!vB@1!sd<2lt!tE=pow!zP<4bool!}D=?!s<2>!}T$!sE+8store_ok!sfK3Run<run_segmentsC:!zUs5WorldPTgt_!sj9_!sf$1M?loaded!tY,!#5i{rc_inp!t-|5rc_s!t,~rc_mbK!yXA1!#3f}9u64_range!#5573and00!|%>e!#3a72ex!#6-;x00!#;guCatSim6msteps!#78~c4mkst!t-~3fx!u5v7CatExec6wbyte!}Fv7ZStores5zerosC!xj13Nat3sub!tEu5Hoare:regs!sJ%C4!zj&5Lists4List2In!wwvU9Memset;m!s,$_clob!y-~6regupd!#9DY@word_to_le_!xp$K!~M<1I!t1Y=machine_state00K!~D~!~D$!#@e82eq!#AE-!#DT92!{hvWalkTac=step_sd_at_pc!t6uCU9_code_21000_21d447W_21844!t<~!t</F!t<%!#:VA2!t\~!t\/D!ur&!x|78eq_ind_r!}P~6v_addi!#Fa@9bv_!#F_$I!#E]>0C3!sl%7tactics<f_equal_help!#53'9micromega;ZifyClasses7rew_iff!sMB5mkre!#GT34Znat5Nat2Z6inj_le!sH>9is_nonneg!#>Z;>pow_po!sN'I!#KI<!#?F<:pow!sf&!z&=list01I!uj5:ZM!uu,!t#$!xf$!#PR=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI22!sIE4!sIE!tZF5!uPD3Op2!#9[=!v_%1!wF<8B!v8&!sH6!zs-CZ!sT$Checker_sound!sXA=!sX0C!z'<4find!#;HuStepTac6u_Z2bv!}iB!x>7!}i;2!wYD5Psatz06!sOK5!sOK7!sOK!uFO1!~IF8!zEI3!sqF5!sJF3!t=I5!|NE7!ypxoreOk<!#Xc&_sub!#;,A;!#;T%_rev!#>Z8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#=3Dapp!#>b=N00!#?P@5bv_eq!#EN~!#EN38!#EN~!#EN38!#E-~!#E-3!t<v7L10WalkCl10_!{8+wchain!#=+<prod!#i:=!sF%1!xf~!xf5c!xf~!xf5c!xf~!xf5!#Nx~!#Nx350!vh~!vh4!t<~!t<1D!t<{7SeqExec<step_addi_at!ww~!ww5!#Sq~!#Sq3!t<~!t<1!ww%4!#p8?3!#q;=ax!sC+5!sB$8PeanoNa!#a9+!#Pc<;inj_sub_!sm/!t238max_spec!#h,8or!#L#7!#Bf:3!#CcJ!#Jx>3Pol!#CXG6!#?m76!#WI$!z|~!z|5!#=G~!#=G35!#=G~!#=G3!t<w!#`i&Agetr_!#e_$s_miss!t:}?step_bltu_tk!#b#~!#b#55!#=o~!#=o35!#=o~!#=o3!t<w!#aA'5c_ltu!#5w<lt!$$Q<6ltb_lt!yh}@!z|0hit!#jDC!#yp~4btgt!#m:~teps!u8w!#sy$>!#sy+_updK!#:+:!#{M85Fals!$3X4!s],2!u-{?!u--refl".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require L10Walk.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StepTac.chain_step ::= OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_chain_step.
Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.ok_sub Hok ::=
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_peel; OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_peel; eapply OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac.unorm; Stdlib.micromega.Lia.lia.

Abbreviation SEGS := Tgt_zlib_uncompress_fuzzer_ubsan.M.loaded_segments.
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
Lemma memset7176_iter {RCa1 : RunCtx}  : forall (k : nat) regs (mem rom : word -> option byte) (d : word),
  (2 <= k)%nat -> (k <= 223)%nat ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 16) ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) 32 = true ->
  exists regs1 mem1,
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x21920 : word) mem rom) (mkst regs1 (0x21920 : word) mem1 rom)
    /\ mem1 = wbytes (wbytes (wbytes (wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 8)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 16)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 24)) (zeros 8)
    /\ getr regs1 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat (k - 1)))
    /\ getr regs1 12 = Z_to_bv 64 0 /\ getr regs1 13 = Z_to_bv 64 31
    /\ getr regs1 14 = Z_to_bv 64 (32 * Z.of_nat (k - 1) + 16)
    /\ regs_agree (fun r => In r memset_clob) regs regs1.
Proof.
  ltac2:(KReplay.run1z (kr_t_U9Memset7176 ()) [] "#&PTp%1p%2p%3p%4p%5p%6p%7p'2g0000g001RS10g0021g002]S11g003;S12g003`S13g004ES14O1O1S15O1S16g004jS17Q11Q13!s%4!sR&8O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O2S1?Q1>g005MS1@Q!sv&9!sd%AO1pB1000S1BQ1B!sO&oS1Cg006IS1DQ1Dg006hS1E!sY%Ff4O2Q1Cf5Q!sD$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9FO1S1GO1S1HO1!s$%S1I!s1'!s$KS1J!sKE!s$~!s$~!s$~!s$nS1KO2g007GS1L!#4I$7aS1Mf5g009AS1NQ16g009dS1OQ12Q15!s]%Pg00:BS1Qg00:^S1RQ16Q1PO2dO3S1S!s{$;AS1TQ1=g00;gS1Ug00<DS1VQ1=f2!sH$<nS1WQ1O!#6r,2!s%7!s>%!#75%XO1S1Y!u8,Z!uG1[g00=KS1\!s~$;O1S1]g00=hS1^f6O1O2!s$&3Q!ui$Q1Mf6Q!u_$!tX'!t0$_O1S1`Q1QQ!uS&`!uS&aO2Q!uN'>HS1bO2S1c!su/7!su-YO1S1d!sm-d!sm&e!sm'Q!vx&!s%+!u^&fO1S1gO1S1hO1S1iO2S1j!t5/8!u+1!sV$kO1S1l!t=-l!t=&m!t=,UQ1\Q1]Q1^f9O1O2!sg$:O1S1n!v7%g00>fS1o!sQ$!wu$6!sL&!wm/!#;s1kO!yv8p!xW$?B!se'!uS&q!s6$<O1S1rO2S1sO2Q1Lg00?_S1tg00@?g00A?S1ug00B8S1vg00DCS1wf<O1g00EcS1x!s2&GBS1yf<O1O4f9!u]-!u2$7O2Q1WQ1[!um,;!xu,Q1JO4g00HaS1z!uq$IAf8!s|$JfS1{g00KAS1|Q1b!sv&8O2S1}O2Q1oQ1}Q1sO!{3%K]S1~Q1?Q1?g00L7Q!#>-%{g00LQS20Q1uQ1vQ1wf@O1Q1x!s,%yf@O1O4S21g00N3S22g00OSS23f>!xO$=!w@1!wF2!s//2!x5$!wH224O1S25O1S26!s;,7Q1QO3S28f=f<O5Q22Q23f1Q28f0f<O5O3Q1{!z%$Bf0g00Q2S29Q!s%'f=!w'3;O2S2:!w-3?!w-'S2!sG$<g00RSQ1IO1S2=O3!sl,2;!u\$9O1S2>O2S2?O2S2@Q!sL5nO2S2AO2S2BQ!sj83Q1_!u[%CO2S2DO2S2E!sQ$!uK,!|N$1!|N'P!v'&F!|2/!uD4g00T3S2Gf?Q1DQ1EO1O2S2HO1S2IO2S2JO2S2KO2S2LO2S2M!t<;`!t<&NO2Q!#3>$!sL7d!sL&OO2Q!~U%!sL7l!sL&P!u00J!vD$O2S2Q!{8$TJS2RQ17Q16O1S2Sg00UmS2TQ2S!xK$VDO3i201rpB0120S2Uf>f1O3!#6%'2O2i214mem1!sI$1O2i225regs!s7%2g00WkS2VQ2Vf<Q2P!#3r4Q2Gf=!vX,!v\%W!tx+XO3S2YQ2F!yp39O2S2Z!wR&2W!yf'[O3S2\Q1~!|u+Q!|p/?!|p%!s,$y!zF$4S2]!{M&=Q28f<f;O5S2^!s:%Q!u1%=!u1<>!xc/_O1S2`O2S2a!zO&bO2S2cO3!u76:O2S2d!u7'a!u7'eO3S2f!}#%;!}#2Q!|z/<!xH-d!|p3>!t_%g!sz%hO2S2i!{}3hQ!|a%jO2S2k!sD5!u8%lO2S2m!sb6!|T$!sI$o!|T6Q2fQ!|G$2e!s?6!{J7!s?$!{=7!s?$PO2Q!vg%RQ2Uf=Q2f!zG1!z?%!v@0;!u#-Z!v@3=!#42+pO2S2qg00YMQ1IQ1cO2S2r!uf0p!vJ$O2S2sQ!sA4!zj't!sA52C!sA%u!sA$S2vg00ZUS2w!zT0>!zT%!s,$y!x&$4!zQ&<Q28f;f:!#71&Q2\Q28Q2vf:O5S2x!y5-Q2v!ut22q!w}%2s!s-&t!s-&u!s-$S2yO3S2z!w21\!w}$S2{Q!|Z%|!sE4NO2S2}!x-$S2~!sE4OO2S30!x4$S31!sE4PO2S32Q!~7$3!x='<Q2\O3S34O2S35O2S36O2S37O2S38O2Q2xg00[0g00\7S39Q2]Q!}X'f=!#;T32Q!#:q,3:!#A+&=Q3:!#A+$3;!|O%2i!w]%3!~S$f0g00]YS3=Q1@Q1>O1S3>g00^3S3?!s6$O2S3@g00^US3A!wT$]!#3;'g00`=Q1SQ1a!t_$1Q1_O1S3BQ1b!tP&!s2$!tP$Q2iQ1cQ3;g00akQ3=Q1tg00cYO2S3Cg00d9g00egS3DQ1>!sT$>!ve%g00fES3E!t{$ggS3F!s}$NQ!t7'!{|%Q2<O3i231b!{~$3Q3Dg00hOS3GQ2hQ3G!w['!zj&f0!ti$!s_+41z!s_$4g00hmS3H!sY$!sV&O1S3IQ3I!#3-&bO2!s{$=!sK%!#W}$Q3IO2S3Jg00iJS3KQ1Cf>Q1KO2Q1|!#4Q%!wz$ZO1S3LO2S3Mg00j1S3NQ10!sq$CQ1^Q1|g00jVS3Of>!s^'!t9&!#5>&3PQ1KQ3L!s>&!st%QO<f8O4S3RQ3MQ!tO$Q1Ff?!tO&q!#?o'S3SQ!tB4Q3OQ1FQ1q!t:'qO2S3Tf?!s]&!tQ,!sj&UO<f:O4S3VQ3Sg00k8S3W!#CQ$!#DS$^f@!sP%Xg00k]!tP$rO2S3YQ1o!sH$q!ti&b!s?$!s<'sO2!vp%!#[u%3Z!sK'!ta$[g00lES3\g00la!s|%f1O3pB0000i252Ha!x9$5S3]Q3[Q3\!sf'!t$/!sF$^!v\$Gg00mES3_g00meS3`O1g00nQS3aQ!s3&o1S3b!sP%oOS3cQ3Gf2O2S3df!sE$mS3eQ3GO1O4S3fg010KS3g!s8$g010iS3hg011MS3i!s;'28S3jg012WS3kQ3kg0137S3lg013WS3m!t<$14BS3n!tt$n!s7&eS3o!wP$4O2S3pg015HS3q!sD%5kS3r!sD$[O2S3sg016NS3t!sh$!s?%]O2S3uQ!sk&!#KP%2S3vO3S3wO3O3S3x!sS'bO2S3yO3g0171S3zQ3xO4g017XS3{O7g0188Q!uJ&Q3lO2S3|g018Zf0f2!~E%Q1zO2!}4$tg019Lf0f2O2Q1zO3dg01:8!t7%f1O3O4S3}i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#B]$9i2:4__x!#;c$:!xL%Q1L!s+$U!~U&!#;]+f!uo$~O2O2S4!~o%Q40O3!y5$9!s+$:f0Q1^fDO1!#@T%@O2S41O2S42i2;7__arith!tZ$;i2<7__sat15!s7$<i2=!s7&6!s7$=i2>4cstr!s4$>i2?3Hk0!s3$?!s+%O8!t6%Q2iO2S43g01:WS44Q2hQ!~7&VQ3SQ!|y&3XQ3YQ3ZQ3]Q3^p-0!{7'1<8S45Q3`g01<XS46g01=DS47!sD%=!yu&>V!y&'g01??S4!wT%FO2S49O3Q!sV$Q!s<&!#C~&!s6'EO2S4:O3!y5$?hS4;O2Q3_!|B$O3S4<Q!|O&Q3fQ!{t,@TS4=!yK,jQ!{e$Q3lQ3h!s=9m!uL$vg01A8S4>!z[&3LO2S4?O4Q3{O7S4@Q3?Q3kO1Q!t,9g01A_S4A!tIVyQ4>Q3p!t9&g01BCS4B!sX7f4O6S4CO7S4D!t^+!t'Gx!t'&O8O8Q3|Q3}!{g%!{[%!{R%!{J%!{B%i2@4__p!{^%@S4E!xk+Q1|f1!v<&FQ1{!#5T$f1O2f3O2S4G!#5e&Uf!#Ug/!sD%H!{t%I!#7'0!{x/!s+$@S4Jf0Q1oQ41Q!#W\$!|4%41f5f7O5S4K!{{%!{p%!{e%!{]%!{V/!{;E!uK&!yd8Q!y_X!#51$qO2S4L!wB$v!yZ+M!yZB!t$B!#7P$p!t1'p!#\3$1BgS4Ng01CN!u@$LQ1=O3S4O!tE+P!yAJxQ4NQ!s^+!yAKS4Q!y0+Q1qf1O2S4RQ1oQ1Uf1!tu$!x1$S4S!x?$I!#<r3!xm/S4T!#5j+41f4f9O4S4U!x\GO3S4VO6!#Bj%3EQ2i!#B+%iO3eQ1Mf=!#H\$4Wf7O6Q!#D<$1c!#D<'f0Q1cO3!#Cj$S4XQ3=!sH%O2S4Y!sg&NO2f6O6S4Zg01D1S4[Q2]!#F|%iQ1JQ1IQ3DQ!#DH+|!#8h%^Q1JO1S4\O2S4]!u|&!#DC$1EXS4^!sQ%Q2hQ!sJ%_!{a&!s<'1]O2S4`!s<%3N!w<,3Gf0i2A1x!sv$A!s9%!#7%$FCS4a!}j$f0O2O1i2B1y!sM$B!sS%S4bQ4_Q4`g01FaS4c!s}&!s%/1U!t1$!t+&!s19!sJ$!s%$=!tH%GGS4d!tV+GjS4e!y$$!tV$4O2i2C1m!sc$Ci2D1n!s1$DS4fQ2h!#F~+2hO2S4gQ4\Q1]g01HNS4h!#E3%!tk&^Q1^!tc;0!#E/+0O1!w7&AS4!wo%]!sD'!vw$jO<OBS4kQ1sQ1s!sA'!zx$lO<!#3Qx!~qE!}tL!~|%xQ3uO3S4mQ4>!~&U!u9'RQ4S!z6&4I!v=&n!}n@Q!}YJ4Q43Q4VO6S4of2!|72f0f0!{{'!w6L!#>Q%!w;7!#5EC!#;`,!v=N1|Q40Q4!ty$!ux/2!uxG!uv'!#3&;IO1S4pO2S4qQ4]!v,+!~}0!sE$rQ4_!~}%2jQ4`!~r6!{l'|Q4bQ4r!sN$!~>^!}Q+4gQ4pQ2>Q!}AN4iQ1IQ2>!~6'>O2O<S4sOB!#4,$Q4k!|sN!xc\!|4+r!tT'S4tO3S4u!|?$m!x|X1UQ40!ss&v!s4&!|C%w!y:X!|4,O:g01I3S4xQ17f0O1Q17f1O!#[N'7f2O1f1f0O3!#KO&Vf3!#Lq$Vf3f1O2O3S4y!#VC%!sI+2f1!sI%2f0!#wK'7f3O1!sA$3!#R{%4zQ4y!sB&4O1!t$$!sB&g01IQf2!tJ%f0n20010!s#$12!s-%0i2E2b!z~%Ei2F2b!#D}$F!s+$DS4{Q!uM44z!vG$E!s+$F!s+$DS4|f0Q1=Q3EQ28Q1OQ18O1S4}O2S4~!#]E%3:!#kj$5!#8@&3:!#O~$!uf$Q1=Q4~!uh$Q1=Q5!uj$dO4i2G1H!w:$GODQ!#^H%!#^E%50Q!#]_$!#^W;!#^Z$5O1S5!#rg+52!#^_+52!#^_$53Q29Q3<Q2k!#^`$54!#^`$Q3@Q!#^9,!tA&g01J5!#^:+3BQ2>!#^2+2>!#^2%kQ1cQ53g01KcQ3Cg01MQQ!#]x3Q3Ef0Q!#]n-!ss$!#]n&@!#@}&!#4>0!#]d2!#f,$!sU,4!#AQ%2kO2!#5$'!#BV-2>O2Q2kO3eQ!#BL%4Zg01O?S55Q2]Q1IQ45g01PmS56!s]$aQ1AO1S57O2S58g01QMS59Q1>Q57!#b9%4Q3_Q58O1O3S5:f!vn$!#B]-k!#B]%!#9Q7!#RX&@!#iU'4!sJ'j!}~&2;!#9v+S5;!#9y~!#9y,4u!#9y[v!#9yX!v$&kO2S5<Q44!ux$!#UUK!#@pQ!#S?BQ!#R%P!vL+!#@bJ!s+$@!u4-FQ!#Q[,Q4I!#7_$5=!#QJBQ!#Q&~!#Q&B!#DWl4u!#OMW!u''!#DI$oQ5=!#D>g3S5>O6!#AK2!}G'4qQ!#x/&Q2<O2S5?Q4\!}w,S5@!#A~4Q2?Q4pO2!#At8j!#At$5A!#At'!s<%!xs%B!#B#E5AQ5B!#B#cj!u\$!#AB$jO2!#B/&!#AF~!#AF;4uQ4tO3!#A8av!#8C$!#A&cQ5<Q5>O6O:O6Q4{Q!#>=,50Q4}O2S5C!#<{%52!#>5%D!vj&52!#>515C!#>5+D!#>5%!t@$!#>05DQ!#=/$!#ua=!#>$-E!#>$,E!#>$%FQ29Q54Q2m!#>$%G!#>$8!t9%g01Qm!#>$/1n!#u4,n!#>$%mQ1cQ5Fg01S[!#>$$UI!#>$F!ss$!#>$&B!#>$H!#|l$!sU,!#>$'m!#>$91nO2Q2m!#>$/Q!#={,Q58Q!#=^+k!#=^$5:O3S5Hf<Q2m!#=Y/m!#=YFB!#=Y4lQ!#=F~!#=F/!#Jb11nO2S5IO3S5J!#=_Z!#JQ%!sp$K!#=j_mO2S5LQ44Q2l!#=j~!#=jo!vW+!#=jl!vj%M!#=j~!#=j~!#=jQ5J!#=jhM!#=jjN!#=j4lQ!#=C8A!#=C=l!#=C%O!#=C/l!#=C%P!#=CFOQ5P!#=Ccl!|\$!#=C$l!#=C~!#=CE5J!#=Ce5K!#=CkLQ5N!#=C8D!#=C%Q!#=C&E!#=C%R!#=C&E!#=C2Q!#=C+R!#=CARQ!#<J$!#TM>!#TP$4O1S5SO1S5T!#=S+U!#=S,U!#=S%VQ29Q5GQ2o!#=S%W!#=S8!tI%g01W7!#TU0C!#TU,C!#=S%oQ1cQ5Vg01Xe!#=S$ZS!#TUGC!#=S,E!#TUIC!sU1!#=S'o!#TU:CO2Q2o!#=SIm!#=S%HO3f<Q2o!#=P/o!#=PFE!#=P4n!#=P~!#=P?!vL$3S5X!#=M`2CO2S5Y!#=M_oO2S5ZQ44Q2n!#=M~!#=MpX!#T9t!vj$[!#=M~!#=M~!#=MRX!#=Mh[!#=Mj\!#=M4n!#=M9D!#=M=n!#=M%]!#=M/n!#=M%^!#=MF]Q5^!#=Mcn!|\$!#=M$n!#=M~!#=MFX!#=MfY!#=MkZQ5\!#=M8R!#=M%_!#=M&U!#=M%`!#=M&U!#=M2_!#=M+`!#=MA`Q!#<D$!$U#'f=Q1m!$P[$3EQ5`!tL&aQ!#<l,g01\AS5b!#<q+!sm%g01]hQ1m!s%$!#RQ$!$_k72Q1h!#>5$cO!$_\-5d!#=G+5!$fq$Q2cg01_V!#=A$aDQ3C!#=D%!$PW+g!#J}%eO2S5f!#=Z=!t-$!#=Z&Q!#=Z15eQ!#=Z5g01c2S5g!$j3$5h!sb14Q!$Ir'!$Ij'5eQ5hO2S5iQ2bQ3J!}?$!wd$!s8$!#rx'5iQ!$X|&g01cPS5jQ1bQ1W!$Iu-4!$T6$S5kO2S5l!u_&mO3!}f-L!{P&!|~-!s9+Q3GQ4a!s7%!#rz$O!#rT$!$,E&5nQ5iQ5i!yb'iO2Q2bQ5m!~LdaQ5l!sk:\!skF\!sV'!tf$!$-9&Q4eQ1\!$-4+!sT$C!s+$DS5oQ1]Q1]Q4jQ2`Q5k!#{WQ2_!sZ$cQ10!s%&!s`'g01cmS5p!sh&1!#42&!wy'!t_%S5q!t`3rg01dMS5s!$N\,P!$AS&!xP'!$-Z&!x^'S5tOBO<O!#[x$!#61&!xi%uOB!#5z:g01e4S5v!y\,A!y\/S5wO2g01eVS5xQ1{!$MX%5w!#3D'!uD%5wO2S5yQ5wO3O2!$>Q%5w!$6y$!sO&yQ1b!|V&!zt/B!t>1zO2S5{!vI$!#Ac/!#?X,!$EK%f0S5|Q4:Q46!$Dt&:!$Dg&GO2S5}O3Q4;!{q%~!s]%Q!sX4g01f\!wt%gE!tv$g!tZ&Q5}O3S60!sl,61!$ES+O3!#?ULg01gfS62!#?O8!$D]84C!#:0AvQ3zQ3q!s2$!$>N'!vf+63O3S64!#?|&7Q!$ElV64Q4>Q3y!#;1&!$Eg95O6S65!t4$!$@j^!$Aa%!$G&&S66!$5LO!s+%!$Q>$uQ3pO3Q5IO3S67!v;&5hO2O3!vT$!sR%w!sG$!#F~Wi2H4__p!}o%H!z]0!|6$f!{\&f1Q1Wf0!w_/8!|0-68!|0$f!{|%4RQ!$PW,!$GY%2O2!}|%69!u8$Q1UQ4H!s9&:!$'P&!#H3:!s+$Hf!$+d%f3!}9$S6;!$XX&!}8$F!}806<O2f3!s>&f4f6O6!#?~,=i2I!$Q#%!v;%Ii2J3z!$QE%Ji2K3H!s3&K!#@K6!$Q4'5fO2Q44Q5e!#CCH!}u:Q!$PS$!}V$!$P$,6=!}T,c!wN$O2S6>!#J5B!z1LyQ4>Q67!zi+?!ySCQ!#D-%qf0O!$]%'UQ3~!x8&@!#Ir,129!$F~'f4O!#Q;H!vcH!v5-!v'E!uxApQ4>Q!$Rz'!vUI67!#MB/S6A!vUIf0Q3LO2Q1oQ6@!$_K2!vJ-5!vJIO3!#Y8-5f!|f%2c!$J?+PO2f4O6O@!#G~-!#sO5!#\z+6B!#H/$6CQ5a!#<k%6B!#H216!#tv,a!#H2/!#Dq&!t1$!sr$!#]n%6B!#FP$5aO3g01hJS6DQ1>Q6CQ1>!$oX/A!$oX$!s,$yfA!$oX+Q2Vf?!$vl;@!$xw16E!#sE%O3!$ut1!#Gd,!u:$f<O2S6F!$rd2@O!$rd&6GO2!$qv16G!$3M'!s>3!#tc&!sV4C!s>+S6Hf=O5!$9w$!#HT$9Q21!u],>Q2PQ2!wN$IQ6C!u50=Q2<!t+%2@!s-&B!s-&E!t+&J!%'#+Q2VQ6IQ1SQ2M!#LD$6C!#LD$6KQ!sO%f1Q3@Q!#L?%1Q!t@%6Jf<g01hfQ1S!s%$!#L@$]!#x`,]!#Kj%Mg01jT!#Kj$lB!#Kj,Mf>!$QZ$6L!#K^=!sz$!#B-%!vN,!wU'6E!wK'M!$R''6N!#c:&<Q!s2%3GQ2;Q!#L05!tt$O2Q!sd+!#K{62;!$@p$6OQ2L!#K{/!s8$!#K{'6O!sT$!%'l0!#D1-?!#L#16PO2S6QO2S6RO2S6S!#L%I5nQ6OQ6O!}6'OO2Q2LQ6S!#K^c:Q2:!#W+&:O2Q2KQ6R!s|:W!s|FW!sV'!#Ko35q!#Ki2!vR$[!#IG&[O2Q2JQ6Q!#M=_!#Ld/IQ6P!#LdRH!sZ$!#Ld5Q!#L_-5rQ5s!$r?,U!#L43!#K|&!s$$<!$sZ$f?!$u'-!s_$LO2S6T!$sZ7!t,1!$tb$QO<f9O4S6UQ6T!$tW+@O!$tW,!$sA$6V!$tW?Tf@!sR&!wF'!#57&<f;O4S6WQ6VQ3W!#6u$!$tD&A!t%%XQ!#Mn$5zO2Q!#MU/z!#M++{Q5z!#MJ-z!#MJ/{!#MJ8C!|?1!w@$!#MD9!#Aq'61!#Az&~!#L48b!sU$df!#Ai&3O2O4!#AhC!#LCO65!#?<A!$s9$2!#Eb'Y!#LS,vQ!#LC$Z!#LCaZ!#LCG6O6!#L@F!#go,!#LK@m!#K?,p!uI's!#Kw+6YO3!s$$!#KUPi2L4__x!#7K$L!s+$@!s+$H!xt3!#K^$!#7:%f2Q1Wf!#Im/[!#K^-[!$w?$6\f4!#9W$|Q1qf2O2S6]!zZ&4n!$lN4!sS$O2!#K\AL!#Kb1!#KU1G!{C1!#KR$G!$uu'CO2f4f6O7!#Cq,!#Ck$I!s+$J!s+$!#KC:5?Q44Q2;Q!~y%!}v06!#GV04EQ!$n@&!tH%AO2S6^!$nJ'EO1Q6^f5f8O5!tZ-!#Hq<!tAFQQ!$ir&!t+&4f:!#DR%!#FSO2<Q1]O2Q2MO3eQ6Lf8O6Q1MQ6IQ2FO2g01n0S6_f>Q45Q56Q2SQ1>O2S6`Q59!s4%!#B%%4Q3_Q6`O1S6a!%;{$3@O!#GBC!#GE$S!#e},6!%/p$S6cQ6K!#=7&b!#GG2c!#GG'6K!#GG=b!#GG,!%1u%6KO3Q!#GB%c!#GB2B!#GB$!s,$yfBO1O4S6d!%?6/@!#GH;A!%?6,6eO1S6fO2S6!#gg%6hO2S6i!%?67=O2S6j!#Bp&g!#Bp&kO3S6l!#H+1?!#CK,j!#Gz2A!#Gz+m!#GJ4m!#Gz9m!#Gz9m!#Gz0nf>O5f3!#Gz'6HQ1BQ39Q!v@+6lQ6cf0f>!#GD'6l!wQ&27!wQ,27!$&b$6o!sR%f3!#le$o\!sY$d!sn,g021FQ1e!#lb%11!%T+$6p!yY3!y_&!#l`/O1S6q!tD&6pQ6q!xo&og0234Q3Cg024b!#Gs+@!%;G$6r!#Gs&tg026PS6sf0Q1M!xn&A!xn<B!xn/tO1S6uO2S6v!xn&wO2S6x!xn8>O!#5u&6v!#5p&Q2P!#6P$z!#ma-1>Q6!$+w'tQ6sQ1MfA!u/$!#V/$!sT31j!sT/f0Q6x!sM43GQ1iQ!#IT%tg0281S6y!$'O'6x!tW1!$'T&6!$,n'tQ6yQ1i!tP14!#9F%!$b\%tQ6y!#i@$!sI$Q1o!$b7$S6z!#8M$Q1o!#i`%6!sX-!$b[%z!#8y&S6|Q6z!sF,3!%19'!sF%g028N!sn%!$bG8!tj$!#GX&!tp%6|pB1!s;$112Df0Q1iQ6wQ4^Q1o!s2%O!%7y$!#pc+Q5{O2S6}!xJ&~!#{&/o!#Gk/o!s=&4aQ6{!#p/17!t:$1!#p/&1iO2Q6wQ6~!#KOb6vQ6}!#Ipk6uQ5{!#IpQ6t!sZ$!#IpHBQ!#lO%!#Gc'B!|U$71!#J#;!#n}%!#nr&KQ1CfB!#J--B!#J-&72!#J-8!tC+71!#J--<O4Q72!#J'+CO!#J',C!te%3!#J'AC!#HK&!uF+C!#J'%>O4Q73Q3W!%7/$!#J$&DO1O2Q!#pm-E!#eC/74!#J91!s7$!#ph-74O2S75Q74!#B~,74!#JD-75!#JD26<!#J36!wm&!#dx;!s/%9Q60O3!#e'676!#JK2!%?8$f1Q3dO4S77!#JLp!#eYCN!#Gn%6Y!#J9$78!#bm'!#cBA3zQ!sS+S79!#JiY78!#Ji/S7:Q4CO7O7S7;!#oqe6Y!t#+<!#hfI!#rd$iO2S7=Q4N!#hq+!$7EZ!zZ/6[!z1'f0Q6[O3S7>!zQ%6\f!#@,$7?Q6]!#6]&9!$7iB!#Ir%^fJO1f3f4f6!#Gp/!#ILJ3!#DQ&!#:u$i!#mo$6h!$4<&bQ6hO!#k;,!#88%yO2S7@!#88$7A!$4<B1!s%$!~V&bO2Q6hQ7A!#7vcgQ7@!#7vlfQ5y!#7vRe!sZ$!#7vHA!#Ec%!#5V+!#X9$7B!#7vFS7C!#7y'A!#7y-A!#7y'D!#7y8!tF+7B!#7y-;O4S7EQ7D!#7|+B!#7|-!#9c%F!#7|A!#9#,O<f=O4S7GQ7FQ3W!#Y_$!#7s&!#8s%H!#7v/D!#7v0IO2S7J!#7y0I!#7y2!sK$KQ7I!#7y-I!#7y/K!#7y'S7LQ75!wY$!#7t6!#7;,!#6~D!#4ED!#3p,6?!#3;Z!~d&!}1%!~dMI!~d_!#C]%6h!#TN%oQ7A!%;+2!#CG270!}|&7C!%7W%4lO<Q!yi%!xr07HQ7JQ!wP:!#<IK!$,r$HO2Q49!#<Q7!x9N!$+|S!#;+>7:Q!$'GH!y5-!#:vV6Y!#y+86AO8!z'RB!$&W;!#:3,!#AJ$!zJ$f3!#y:+:!$GR6!$%v@!#]:1I!#eW1!z|/f7!#]2W3O6!#:`%1j!#:`$1i!$EF4!#BP$!$EKIyQ4>Q7=!w4+!v{9!#57&iO2f!%U@$;!#~v0!tR_!#?m$!#~1'!tR=!#NE$s!tR,i2M6__sat!s6%Mi2N!s6%1!s6$N!#^/'!#S5$j!#>7$1zO3eQ6r!#^/'lQ2PO2g028nS7Mf@Q45Q!#]|/FQ6kO4!s=4PQ6iO4Q6aO3O3S7N!s8%Q3CQ3=Q3>g02:YS7O!#Th$O2O2O6!t@,OO2Q6_f@Q7NQ2O!#^p%!#^n,g02;;Q6cQ3FQ6pQ1N!#Wo$!#ww'S7PQ28!#sw&7O!#^d07PO!#^d&28!$H90@g02<[!#ZX/28Q!#[%$O2O7i2O4MEM!%4^$OQ6Kf0!$1U%GO7Q5a!s5/!s$'i2P6L10FIN!s@$PQ2wQ2zQ3!tn$1BQ2yO2!s:$|Q37!#yX&[!#WE&>f0Q2e!#W=+!$\z$[O2Q2{Q7Mf<!wW62[!wW82X!wW-Q!sO%!wW+Q!wR%2[!wR+2wQ2~Q3!%Nb'Mf<!%p8$7RQ4X!s<'cQ4XQ4YQ7Rf5O6Q2}Q6_f<Q7QQ2N!x#'2wQ31Q35!sp0OO2S7S!u]/1j!#|Y'7T!#ZF+7T!ul&!~6$7Sf4O6Q30!t6,O!t6/3Q34!vc'X!vc0c!vc3XO2Q32!vc%7Q!v@%!v-4X!v-'g02>=S7UQ2SQ!&#7%Q45!s4$F!s/'N!s/'O!s/'P!s/&1!&4-'gO1!#fH$7V!sB1!$y_$S7WQ3_Q2S!#se$!s$'S7X!u5&0S7Yf<Q!&#$$2[g02?dS7ZQ1L!tZ&2FO3Q5x!s7'N!s73O!s73P!s727V!s73W!s7$g02@>S7!y8%!s$$Q3=!tC%!#`$$T!tP&7XO3eQ7UQ7Yf<!&%[$2Xg02@[S7\!tw-P!tw3PO3S7]!tz1!s:$^!t}1!s:$_!u$1P!u$3PO3Q!t{%S7`O2S7aO2S7bO2Q7\Q7]Q7b!s/$^Q7aQ7ZQ7_Q7`!uG'PO2!w@'!uM'P!uM%g02A5!uO$O2!#>0$4eO4!s$1i2Q3Hd!%g%$Qi2R3Hok!x&$Ri2S3Hnw!s3$Si2T3H14!s3$Ti2U3H1!xQ%Ui2V3H1!$$T$Vi2W3H1!#^_$Wi2X3Hk!s@%Xi2Y3Hk!s@%Yi2Z1d!s1$Zi2[3ro!%U/$[i2\3me!s3%\i2]4regs!s4$]i2^1!tg%^i2_4RCa!sr%_o").
Qed.

(* the last pass: falls through to the ret *)
Lemma memset7176_last {RCa1 : RunCtx}  : forall regs (mem rom : word -> option byte) (d ret : word),
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + 7128) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 -> getr regs 14 = Z_to_bv 64 48 ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + 7128)) 32 = true ->
  exists regs' mem',
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x21920 : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + 7128)) (zeros 32)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof.
  intros regs mem rom d ret Hra Hret H11 H12 H13 H14 Hnw Hok.
  pose proof (u64_range d) as Hdr.
  eexists. eexists. split; [|split].
  - stw F_21844 D_21844 (Z_to_bv 64 (bv_unsigned d + 7128)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21848 D_21848 (Z_to_bv 64 (bv_unsigned d + 7128 + 8)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_2184c D_2184c (Z_to_bv 64 (bv_unsigned d + 7128 + 16)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21850 D_21850 (Z_to_bv 64 (bv_unsigned d + 7128 + 24)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    sv F_21854 D_21854 (Z_to_bv 64 16).
    sv F_21858 D_21858 (Z_to_bv 64 (bv_unsigned d + 7160)).
    stepb_ft F_2185c D_2185c ltac:(brc).
    stepret F_21860 D_21860 ret ltac:(pin; reflexivity).
    OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.L10Walk.l10_mst_refl.
  - apply wb4; lia.
  - unfold memset_clob. solve_regs_agree.
Qed.

Lemma memset7176_loop {RCa1 : RunCtx}  : forall (k : nat) regs (mem rom : word -> option byte) (d ret : word),
  (1 <= k)%nat -> (k <= 223)%nat ->
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 16) ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok (run_segments SEGS rc_inp rc_sp rc_mb) mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (32 * k)%nat = true ->
  exists regs' mem',
    msteps (run_segments SEGS rc_inp rc_sp rc_mb) (mkst regs (0x21920 : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros (32 * k)%nat)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof.
  induction k as [|k IH]; intros regs mem rom d ret Hk1 Hk2 Hra Hret H11 H12 H13 H14 Hnw Hok; [lia|].
  pose proof (u64_range d) as Hdr.
  destruct (Nat.eq_dec k 0) as [Ek|Hk0].
  - subst k.
    destruct (memset7176_last regs mem rom d ret Hra Hret) as (r' & m' & RUN & EQ & AG).
    { rewrite H11; f_equal; lia. }
    { exact H12. } { exact H13. } { rewrite H14; f_equal; lia. } { exact Hnw. }
    { ok_sub Hok. }
    exists r', m'. split; [exact RUN|]. split; [|exact AG].
    rewrite EQ. replace (bv_unsigned d + (7160 - 32 * Z.of_nat 1))%Z with (bv_unsigned d + 7128)%Z by lia.
    reflexivity.
  - destruct (memset7176_iter (S k) regs mem rom d ltac:(lia) Hk2 H11 H12 H13 H14 Hnw)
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
