(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]



















 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg F_memcpy Startup_B.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_allocinj () := KReplay.lz_vm "##ojI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DU5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3add!t3e:PAEF_BLOCK!x_>Z!x:/!vt24list02I!vTZ5Cells4cell00K!skf2C!{B@7Z_to_bv!uFB!y\35Logic3and00!wY<2le!vc@1!s`>t!xW=powK!t\72eq!tv:2eq00C!s@78eq_ind_r!{L[8PropExec7v_auipc!u-<6shiftl!wUA9bv_signedK!#4AC1!sqAD!xH&_obligation_!sYB;bv_un!tN%!~U`F!sl'_!tS'add_r!tLA6!sM%!#5WH4sext!vjEconcat!xKeb!xK&!so[!v3$ast;sf_evt_stepI!u_:?!s<2>!uo$!sE+=machine_state!#7F\6MState2MS!sh[5Frame3mkR!tRb6ret_pcK!#:HB2!x7eseg_romK!y{@5Instr5instr02K!zOItree!sSQ1!ugD1C!y:Y:fetch_word!#>=;4bool!#@f-!sF82!tPZ8is_ecall!tN=prod00I!wPM!tz>!sr$1!#3AADecodeC:d!s-$_any!~-d8sf_congTK!vEY>!~''result01!#6u_<!#3a&_gen!{IN6!sRHmsize03!yGB1!#7fH9bvmap_se!#7C[3Mem4sx3!~se6v_addiI!x1i!{8B3Sem4core!sO=!#8OBaccess_report!#I5-!#CA70!}xZ=ov_read_bytes!xd<3nat!#G5=!sE$1K!u`h1K!vxJ!#@uA:bv_extract!#O<?!#6|K6BvBase@le!vK%_to!#6z@!v4$!w_\memory_!v;%!skZ@range_meets_vvar!#4oi3!snj!~4\!#Lj$6c!wO$!#3b^3le4!sf_@sext!y~'_!ss^4Step@!#SO&!}J%!#FR\!v>%7cell!sld5csize!vC_2wa!#MG<of_n!tq]!vU$D!#KO6!#9#c9b_addsextC3!#3o$7tactics<f_equal_help!#44@8bv_swrap!#QO76eq_sym!ty[7SysStep=!t0$32_smallI4!w1&9micromega:ZM!s1';!wF%!t4$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#F`=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#]A=!v>$!t8J5!t8E7!sIE6!x:<8B!v<&!sH6!zc-CZ!sT$Checker_sound!sXA=!sX0!sR6!zw&4find!#\d<opp!#RDa<!#4:'lit!~S<in!#Yq\Exec3evt!#Y^End!sKEnotC!#BPC2w1!v6b;!#UT$_fol!#\d`@!#82&lit_self!x<<7add_0!#a+\!#W^&w1_lit!#N$M4!xJ`8evt_done!#i_d@paef_count_entry".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(* ================================================================= *)
(** **               (       ): auipc a1; li a2,1; addi a1 (= PAEF_BLOCK); sb a2,0(a1); sw a0,4(a1); sw zero,8(a1); ret *)
(* ================================================================= *)

Definition allocinj_arm_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(PAEF_BLOCK, PAEF_BLOCK + 12)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' PAEF_BLOCK [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m' (PAEF_BLOCK + 4) [C4 a0; C4 z64].

Lemma allocinj_alloc_arm_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (ob : byte) (pad : list byte) (obits on : word),
  rw_cells psegs m PAEF_BLOCK [C1 ob; CB 3 pad; C4 obits; C4 on] ->
  mem_inv psegs m ->
  evt psegs (allocinj_arm_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_arm_entry) fc None m (seg_rom psegs)).
Proof.
  intros until on. intros AC MI.
  unfold paef_arm_entry, PAEF_BLOCK in *.
  pose proof (munch_refl [(AddrU.d_allocinj_armed, AddrU.d_allocinj_armed + 12)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep.
  match goal with H : rw_cells _ _ AddrU.d_allocinj_armed [C1 _; CB 3 _; C4 _; C4 _] |- _ =>
    pose proof (proj1 (rw_cells_app psegs _ AddrU.d_allocinj_armed [C1 (Z_to_bv 8 1)] [CB 3 pad; C4 a0; C4 z64]) H) as [HA HB];
    pose proof (proj1 (rw_cells_app psegs _ _ [CB 3 pad] [C4 a0; C4 z64]) HB) as [_ HC]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HC;
    match type of HC with rw_cells _ _ ?A _ => replace A with (AddrU.d_allocinj_armed + 4)%Z in HC by reflexivity end
  end.
  unfold allocinj_arm_post, PAEF_BLOCK. finish2. all: try eassumption.
Qed.

(* ================================================================= *)
(** **                 (       ): auipc a0; lw a0,(PAEF_BLOCK+8); ret *)
(* ================================================================= *)

Lemma allocinj_alloc_count_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits : word) (n : Z),
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] ->
  (0 <= n < 2^31)%Z ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_count_entry) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_allocinj ()) [] "#$;~p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%|g002;Q!tq$2gS1:!th$!t`&;O1S1<Q19O2S1=Q10Q11Q!tj%>O1S1?!sf%3LS1@!sD'!u7&AO1pB1!u|$B!sL&nS1Cg004LS1Dg005RS1Ef2g006ZS1Fg0077g008DS1GQ!v'%HO2g008bS1Ig009BS1Jg00:GS1Kf1O1Q1IQ1JQ1Kg00;LS1LQ18f0O2S1MO1g00<2S1NQ1JO1O3O3O4g00<RS1Og00<mS1Pg00=IS1Qf1O2S1Rg00=gS1Sf1g00>CS1TQ1G!v,/U!s6$:!s%-!s?$!sC%VO!sl$WO2S1X!u-$>`S1YQ1CQ1F!so'!s%>!sw%2!t'-4!t',Z!s1'!s9,[O1S1\!s6'Q1HO2S1]!tG$?:S1^!tG$G!t+-!sR+S1_Q1]O3g00?TS1`!sP$]!s+$DQ1Ef6f0!vx+f5!w,-Q!w$%4O2O1Q!vx0i201zpB0120f2Q1_f0O6!st&5Q1_!su,4!su53O2S1a!sx3Q1`!yM%@2!sN%!va1:!s%:!vg/!z|$b!uh%c!v_3O1S1d!s1,eO2S1fg00A;g00A[S1g!{4$2Q!sh'hg00BCS1iQ1h!xv-!{U&jO1S1kg00BfS1l!sI$kO2O3S1mO2!wN1!yJ&S1n!yH%oO2S1p!}C$^Q19f0!ufR!y24!s$,S1qO2S1rO3i211b!wg$1S1s!v{%!t6'FQ1oQ1eO2O2Q1sQ1Y!sB$rO2!sG/g00CYS1t!s7$fO2O2O2S1ug00DCQ1eQ1oO2O6!u9%Q1uQ1rO3e!s5'p!s5%g00EWS1v!sj%g00F<S1wQ1>Q18g00Fg!s1$h!w?$nO1S1xQ1m!tS$xQ1QO2O5O3O3S1yg00GOQ1fQ1m!tD/yQ1rQ19e!{A$HXS1zQ1Eg00IeS1{!sK${f0g00JlS1|g00KnS1}fYfXfWfVfUfTfSfRfQ!zV&6O2S1~fOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;OOf:g00M0S20fYO1f9g00N6S21Q19O1S22f8g00NXS23Q1EO1O7O3i223ms'!w`$2S24Q1}!t]3fP!tRMf:OOf9Q1ff8Q22f7Q!t9&Q1i!vz$G!|94!yx/!s++j!yY-25!yl426Q1lQ1>Q26!{J$27g00Oa!t3$<!t3$bO1S28!sL$!s7$!sk$2O3!ww$S29Q1HQ!wI$PMS2:Q19Q!s+@g00Q:!vd&;g00QgS2<Q19f:O2Q2;O4Q!s5%JO2S2=!s8/RO2S2>!sr';!s<&B!s]&S2?!sP+VO2S2@!tJ1!sV'F!t51NO2!sH3>!sH&O4S2A!sO+XO2S2B!uL7!s^'H!tX+C!s8&P!t'5@!sK+DO4S2E!s=&TO2S2F!s~9D!sY+G!s8&LO2S2H!sN3<!sN+IO4S2J!u8%KQ22!wX=!sb'I!sb+L!s8&Q!u25A!sK+MO4S2N!s=&UO2S2O!s~9E!sY+P!s8&MO2S2Q!sN3=!sN+RO4S2SO4S2T!sB&WO2S2U!u4?G!sd+V!s8%Q1rO2S2W!sO3?!sO+X!xG+SO2S2Y!t#9C!sV+Z!s8&KO2S2[!sN3;!sN+\O4S2]O4!wC%^f9!#8P3:Q!#:K+O2S2_!~>2O7Q1YQ1@Q1?O1S2`!t1$?Q27O2S2aO2Q1^Q2`g00RIS2bQ1EQ1fO2Q2aO3dQ1Yg00SKS2cg00SkS2dO2S2e!sZ$cg00TKS2fQ27O1Q2d!sW%Q1@g00UKS2gg00UkS2hQ1CO2S2iO1S2jQ2<Q2ig00VWS2kQ!sD$Q!~U$O4O2S2l!ta&jg00W7S2m!t,&lO3dg00WhS2nQ!#Eu&Y2S2oQ1{Q1|!zS=!s+%\Q2[!}`&YQ2ZO4Q!xs,!xU&fOO2Q2XO4S2p!x>+YO2S2qQ2TO4S2r!{dC!#3h$S2sQ2>Q!#3I$@Q2AO4S2tQ!~N3!~6'0O2S2uQ2DO4Q2FQ!|y%O4f:Q2_f9Q22f8!x<,O2i231tpB0123!#:w$f0O5g00Z:Q1EQ24Q!y>$!xw4!#873!#E?7!#8I-:!s>:!sV/6!#8K-v!s3/wO!#8k3x!s95y!#8~&y!#8~$zg00[Dg00\0g00\\S2{!#93%!#9'/x!#9'$S2|!sD7w!#9I&iQ1x!s8$vO1S2}!sI$xQ2}!sb%~O5S30!#9g']<S31!si$9Q2!s7$lS3!#@x%f5O2S33O1S34Q2^O5!}@6!s%>:Q!#E=6!s$+2S35!}m4S36Q1YQ!}h,zO2S37!}h'Q!}c%2_O2Q37O3dQ!}N'Q2fQ2z!}I/!}+'Q!}#+!um$!}#$38!}#'Q2m!s^%38!s^$!#H4%^mS39Q1rQ1g!v[$~O2S3:O2!};$^g00`5S3;Q1{O1Q3;Q!~U$a=S3<Q1BO2S3=Q!sD,g00afS3>Q3=O1S3?Q3;!s1&@!#3>$bmS3AQ1AO1S3B!sD$?O1S3Cg00cMS3DQ1Ef8f0g00dRS3EQ!s%'g00e!yl,3FO4S3GQ2oQ3?g00ePS3HQ3=Q2kQ!tf$g00fWS3IQ!x_-Q!#EF,g@S3J!s1&iS3KQ1>g00hGS3Lf0O1O4O3!#3vBIQ2H!#3v%FQ2GO4!~]$E!#3^'ZO2S3MQ2tO4S3N!#3^B!#4i5pO4S3OQ2q!sS1LQ2WQ2MO4Q2OQ2S!#3Q$O5S3Pf;Q!#H/$2_!zz'HO2O3f:Q22O5f9O4Q1IQ2g!xf%iGS3QO2S3RQ2kQ19Q3Qf1Q3FO4Q1Ng00ifS3SO1O3S3TO3O2Q2cQ!wo$jkS3UQ1Ef0Q3FO3g00l3S3V!x9&Wg00m;S3X!s6&Yn010!s#$20000S3Zi241xi252bsn10112400021112501!xB$=Q!yY$Q3=f0f1i261ai27<access_valuei28?!s6%ed_range!ss&6000120127128O2S3[Q3X!zC&\Q3V!s1&]i291ri2:6report!sc%900031112:0000Q2g!ye%!{H'f0Q!#:,'3<Q1=f1f4i2;1ci2<6c_regsi2=7c_f!s1%>4c_pci2?6c_fcsri2@!sM$svn0112;00015012<12=12>12?12@!t%+3!sKC9f1f2!sKC?f1f1!sKC@Q19O1f1f0!sP>f0!#:E0A6resulti2B2m'n200112A!wF$112;12BS3^Q3X!~|&V!s-$!w/2A!w/%!vt+!}f-32Q1~O1S3_!{b'!#=5-!#<]7W!#<S3S3`O5f:Q35!#<X5S3aO3!#Ry$!#Rv3qQ3:!#Rv$9Q1^!#5:,Q!#5H/Q3?Q3@Q1@Q3BQ3CQ!#4D&Q!#4?0Q3IQ!}X$35!}E-S3bQ!|k&3Z!{r63[Q3\Q3]!z[8!vyJ!uY2@Q3BO1S3cQ2<Q3Bg00nCQ1KQ!#;B$dO1O2Q3c!uhN!{z%!ug+3bQ1IQ!#3Z,!#Wy9[!#;e0e!#4#&Q!#3z$!#3w+Q3UQ1EQ!sH%3Q3WQ!#3Y2!vW~i2C1o!v\$C!y7&34!y#2!zy7f0Q!z5?!wZ0Y!sp236!z4%!#:K%Q3J!s+$KQ1>Q3Lg00oH!ws$!#:D$g010!s6&6Q!#<,$7!vJ&4g011U!s8%!#_n-6!#_n'3d!#__-S3fQ3FQ3d!s+$ef1!#Jv&JO1Q2<!sW%O2S3g!#?7$!sA&g012cQ!sb$O2Q3gO3e!uK$Q!s7%1^!s1%g013iQ!yw$!sG%19g014m!|z$_g015lQ3FO1O2O1S3h!t1&9!uB$hO3eO<O6!}T-!#\{$rO2!}\&g016L!}k+6!#;O%1r!vf$xQ18Q2~O3!vN$7^S3i!sA$x!s;%6g018iQ1C!~_+O1S3jQ3jf5g019FS3k!wS$!tC$33O2S3lO2Q!#f`%9!#ic$Q3jO2!y;$Cf5!s?$^Q1Cf6Q!sc$f0O2!xb&0g019mQ1C!s@&5O2!t6$:I!s^&Ng01;WS3mO1Q3AQ3m!w'$<CQ1Cf!|;$ng01<aS3oQ1C!sB$=?S3pg01=cS3q!s;'>NS3rg01>mS3sQ3sg01?MS3tg01?mS3uQ!sQ&Q3rQ!sG$Q!sB$@QS3v!sB:A5S3wQ1Cg01A`S3x!t}$Q!wD$BCS3yg01Bj!s;$!vC$z!zB$CMS3{O7S3|Q!t#9Q!sz$Q3zg01CmS3}g01DTS3~!s<$!t3%UO2S4!#m|$VO1O3S41O4Q!s~$42O7S43Q21Q3sO1Q!uP9!tJ@g01E7Q1CQ41O2Q3yQ3z!t+&Q42O7O8g01EZ!sf,tO2S44g01F<f0f!xx$2cQ2{!#H8%cg01Fnf0f2O2Q2{O3dg01GZ!vL%f1O3O4S45i2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x1!yZ$G!sr$OQ1PQ1Qf0O2Q1Sf0Q1WO2O2S46!sB%g01H9Q1WO1f1O2Q1XO2!zj%pB112Gf0f6f4O2S47i2H7__arith!t<$HO2O4Q3lg01HV!zU'Q!zP/Q3nQ!z?&Q3p!vy8!wZF!y%DQ3}Q!xw%40Q18O3!w^&O7O8Q44Q45!v]%!vQ%!vH%!v@,!v#&RQ1Sf1Q1TQ!#q~%7O1!#i=$!v,/Q47!ur+6O8!#4-&3Q34!#iF+33Q19e!s9$g01IbQ19Q1~!#4{$J>S48Q1EQ!#h@+!#W^ERQ2Q!#Is%OQ2PO4Q2qQ2N!#Jf'[O2Q3OO4!#J`B!#KS93M!sP1s!s}%!#RT%8O!za$!#Wn,O4O4S49f<Q20f[O1f;Q22f:!#:],!#4t$2S4:!uT,!#LO-!#Kz8u!#Kz3!#AC+f9!t,4!#Bn&39fY!#QO%!#UC%Q!#U;%1QO2O3S4;O2S4<O2S4=Q!#pW&g01K?S4>Q18f0g01KdS4?Q18g01LIS4@O2S4AO3Q20fZO1!#D18G!#qe$2S4B!s~+Q!sy$Q39fZQ4<O2Q!s|$!#8&$!ss7C!#9&$fYO2S4C!#8c&!sm'1M!sf%Q4BO2S4D!sj30!t_%fY!tN2f0Q!sS5!u4'!#n?$!sX+f0!sM4Y!sM,O2!sx&Y!sx$g01Ln!s>$!#<Y&4CO2g01N9!s<'FQ4!#8A'OGQ4C!s=%!uL/!#=:&4C!vB$O2!t|+Y!#>;%!sT-4=!sD34@g01Oh!#=Z&fY!#=Y+4;O3S4EO3S4FQ3ifYQ1x!s;$!tQ24FQ!xM'!v&%eO3Q1zQ1EQ4:!zpL!|5-7!|5%!{#2S4G!{&7!#q#92!s217O1O1S4H!#[r2S4I!#^p%4I!{G%Jg01Pn!#pp&Q!#^E+!sc$!#^E&<!zp'!sF,!z~%O3!vV&K!#^G$Q!u+$!y'%!}44S4L!#]&/4JO2S4M!#]&135O2Q4M!#]&24J!#]&@!tP$O4O2S4N!#]&-!s^$4N!su$!#fy%!#G|+49f<f0!#4442!#dO%!z3&!yA$ZQ4EO3Q!~9-!#dh$1QZ!xj&!uU%1{Q4LO2O4OBi2I3sf!#9/$IQ3_f0O6i2J1H!s8$JQ!#7w=!#QCC!yW%~O2!#fx7!#xw%!#J;2!#6\%!t6-!#qH-TQ!#o@2!#o$&34!#iR%Q2YQ!#mh&f9Q!#bW5O3eOBOB!uj%i2K2NC!s2$K!uj>1}!#z64Q1a!#z7Hf9f8OOf7Q20fVO1f6Q22f5!uk91}!#{EZf9f8f7OOf!#4k%g01R`O!t7$2f4!uu0i2L2Hn!tC$L!s+$Ki2M1!s7%Mi2N4bits!s4$Ni2O1m!s1$Oi2P2fc!s2$Pi2Q1!#?O$Qi2R2t6!s2$Ri2S2t5!s2$Si2T2t4!s2$Ti2U2t!u\%Ui2V3s1!#CN$Vi2W3s10!s3$Wi2X2s9!s2$Xi2Y2s8!s2$Yi2Z2s7!s2$Zi2[2s!t<%[i2\2s!t<%\i2]2s!t<%]i2^2s!t<%^i2_2s!|;%_i2`2a!sn%`i2a2a!sn%ai2b2a!sn%bi2c2a!sn%ci2d2a!sn%di2e2a!sn%ei2f2a!u7%fi2g2a!u6%gi2h2s!s>%hi2i2s!s>%ii2j2t!sb%ji2k2t!sJ%ki2l2t!sJ%li2m2tp!s2$mi2n2g!s2%ni2o2s!s2%oi2p2ra!s2$po").
Qed.

(* ================================================================= *)
(** **                  (       , 22 insns; frame 16; calls memcpy        ) *)
(* ================================================================= *)
(*                                                                                                                                          
                  ; a0 = PAEF_EXT ; mv a1,a2 ; mv a2,s0 ; jal memcpy ; 2a324: sd s0,(PAEF_BLOCK+16) ; ld ra ; ld s0 ; addi sp,16 ; ret *)

Definition ALLOCINJ_EXTEND_DEPTH : Z := 16.

Definition allocinj_extend_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (n' : Z) (ext' : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - ALLOCINJ_EXTEND_DEPTH, bv_unsigned sp); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 n')]
    /\ rw_cells psegs m' PAEF_EXT [CB 4096 ext'].

(** the NULL call of dsl.h target_run (config_len <= 2):                 (NULL, 0) installs the empty extension *)
Lemma allocinj_alloc_extend_null_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext : list byte),
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ALLOCINJ_EXTEND_DEPTH)%Z -> (AddrU.img_hi <= lo)%Z ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegs m ->
  a0 = z64 -> a1 = z64 ->
  evt psegs (allocinj_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo 0 ext m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
Proof.
  intros until ext. intros ST LO LOLO EL EXT MI -> ->.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, ALLOCINJ_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_allocinj_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrU.d_allocinj_ext, AddrU.d_allocinj_ext + 4096); (AddrU.d_allocinj_armed + 16, AddrU.d_allocinj_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lstep. lstep. lstep. lstep. if_true.
  carve_frame 16%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?x 0)] => replace (Z.land x 0) with 0%Z by (rewrite Z.land_0_r; reflexivity) end.
  lstep. if_true.
  lstep. lstep.
  lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold allocinj_extend_post, PAEF_BLOCK, PAEF_EXT, ALLOCINJ_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.

(** the general call (dsl.h target_run, config_len > 2): p = config + 2 <> NULL, n = config_len - 2 >= 1; n' = min n 4096 bytes are copied *)
Lemma allocinj_alloc_extend_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (el : word) (ext src : list byte) (P n : Z),
  let n' := Z.min n 4096 in
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ALLOCINJ_EXTEND_DEPTH)%Z -> (AddrU.img_hi <= lo)%Z ->
  rw_cells psegs m (PAEF_BLOCK + 16) [C8 el] ->
  rw_cells psegs m PAEF_EXT [CB 4096 ext] ->
  bytes_at psegs m P src -> length src = Z.to_nat n' ->
  (P + n' <= PAEF_EXT \/ PAEF_EXT + 4096 <= P)%Z ->
  (P + n' <= bv_unsigned sp - ALLOCINJ_EXTEND_DEPTH \/ bv_unsigned sp <= P)%Z ->
  mem_inv psegs m ->
  a0 = Z_to_bv 64 P -> a1 = Z_to_bv 64 n -> (0 < P)%Z -> (P + n < 2^64)%Z -> (1 <= n)%Z ->
  evt psegs (allocinj_extend_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo n' (src ++ skipn (Z.to_nat n') ext) m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 paef_extend_entry) fc None m (seg_rom psegs)).
Proof.
  intros until n. cbv zeta. intros ST LO LOLO EL EXT SRC LEN SEP SEPS MI -> -> P0 PN N1.
  unfold paef_extend_entry, PAEF_BLOCK, PAEF_EXT, ALLOCINJ_EXTEND_DEPTH in *.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrU.d_allocinj_ext_len%Z in EL by reflexivity end.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (rw_cells_bound _ _ _ _ EXT) as BX. cbn [cells_size csize Nat.add] in BX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (AddrU.d_allocinj_ext, AddrU.d_allocinj_ext + 4096); (AddrU.d_allocinj_armed + 16, AddrU.d_allocinj_armed + 24)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LX : length ext = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  lstep. lstep. lstep.
  replace (P <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  lstep.
  if_cases K; zify_cond K.
  - (* n < 4096: n' = n; split the destination chunk: the first n bytes are memcpy's, the rest stays *)
    replace (Z.min n 4096) with n in * by lia.
    apply (rw_cells_recast psegs _ _ _ [CB (Z.to_nat n) (firstn (Z.to_nat n) ext); CB (4096 - Z.to_nat n) (skipn (Z.to_nat n) ext)]) in EXT;
      [| cbn; rewrite firstn_length_le, length_skipn by lia; repeat split; lia
       | cbn; rewrite !app_nil_r, firstn_skipn; reflexivity
       | cbn; lia ].
    apply (proj1 (rw_cells_app psegs _ _ [_] [_])) in EXT. destruct EXT as [EXA EXB]. cbn [cells_size csize Nat.add] in EXB.
    replace (AddrU.d_allocinj_ext + Z.of_nat (Z.to_nat n + 0))%Z with (AddrU.d_allocinj_ext + n)%Z in EXB by lia.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?x n)] => replace (Z.land x n) with n by (change x with (Z.ones 64); rewrite Z.land_comm, Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity) end.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    call (rmemcpy_specZ AddrU.d_allocinj_ext P n); [exact SRC | exact LEN | exact EXA | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
    (*             = n; epilogue *)
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
    (* re-join the extension chunk *)
    match goal with HA : rw_cells _ ?mm AddrU.d_allocinj_ext [CB _ src], HB : rw_cells _ _ (AddrU.d_allocinj_ext + n)%Z [CB _ _] |- _ =>
      replace (AddrU.d_allocinj_ext + n)%Z with (AddrU.d_allocinj_ext + Z.of_nat (cells_size [CB (Z.to_nat n) src]))%Z in HB by (cbn; lia);
      pose proof (proj2 (rw_cells_app psegs _ _ [_] [_]) (conj HA HB)) as EXT'; cbn [app] in EXT';
      apply (rw_cells_recast psegs _ _ _ [CB 4096 (src ++ skipn (Z.to_nat n) ext)]) in EXT';
        [| cbn; rewrite app_length, length_skipn; lia | cbn; rewrite !app_nil_r; reflexivity | cbn; lia ]
    end.
    unfold allocinj_extend_post, PAEF_BLOCK, PAEF_EXT, ALLOCINJ_EXTEND_DEPTH. finish2. all: try eassumption.
  - (* n >= 4096: n' = 4096, the whole extension array is memcpy's destination *)
    replace (Z.min n 4096) with 4096%Z in * by lia. change (Z.to_nat 4096) with 4096%nat in *.
    lstep.
    carve_frame 16%nat ST. lstep. lstep. lstep. lstep. lstep.
    lstep. if_cases K0; zify_cond K0; [exfalso; rewrite ?unsigned_lit in K0 by lia; lia|].
    lstep. lstep. lstep. lstep. lstep.
    call (rmemcpy_specZ AddrU.d_allocinj_ext P 4096); [exact SRC | exact LEN | exact EXT | lia | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
    lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
    match goal with HA : rw_cells _ ?mm AddrU.d_allocinj_ext [CB _ src] |- _ =>
      apply (rw_cells_recast psegs _ _ _ [CB 4096 (src ++ skipn 4096 ext)]) in HA;
        [| cbn; rewrite app_length, length_skipn; lia | cbn; rewrite skipn_all2 by lia; rewrite !app_nil_r; reflexivity | cbn; lia ]
    end.
    unfold allocinj_extend_post, PAEF_BLOCK, PAEF_EXT, ALLOCINJ_EXTEND_DEPTH. finish2. all: try eassumption.
Qed.
