(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW GzWriteCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGz_errorB () := KReplay.lz_vm "#%ZrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>t!v882eq!v7>6modulo!sF<7div_modC4!sG&9micromega9SatDivModCZ_mod_nonneg!s,&!vS@!u<=>pow_pos!sl&!uH84True!uJ>:pow!tT4!v021!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list01I!vV5:ZM!s1';!s|%Proof!{?4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4f!xF5!|]%5Fals!}F?3add!sC=mul!sC=div!#4$Bdiv!#4$0!st<=mod_pos_bound!x`I5!~?B2K!v|@!~?03!tAD5Psatz06!sOK4!{@>3Pol!zo/!#7,5!t_L2!u|<3nat!sEC1!vBN2!taK5!sOK7!tLN!tx7!#6C+3!sD@2!#4cE8!#48D2!sIE3!sIE!zu=6option!t}H5!t7E6!sIE7!zB>N!x_F!}>$3!#=`8or02!#3#'5Lists4List2In!sW<1C99OSSVerify6!xg$s4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface9ALLOC_RASI!s}d2Gz6GzDefs4gzst!#>P=!x4'0I45stdpp9bitvector;definitions2bv!#?=>prod00!v,p3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state!tfg!vn,6g_self!v%,!yB%7ListDef6Forall!#Jz92or00C!#59;fst!sC=snd!u>h5GzRel5fp_ofC!xb@;bv_unsigned!sPA7Z_to_bv!toe3GzB<GzContractsB4TP_A!x/o;Z_MEM_ERRORC:!s~c4GzBS:PGz_errorB5GzErr7ge_at14!#M]9x00C!{@:5!{0$7Prelude5bvmap!vtfLib6MState2MS!svi5Frame3mkR!wdh;!xc-3gzw!#Pv<shiftr!tCe6Common8PropExec7seg_rom!w5jImageA5bsegs!syi2FP4frm0!zt{3geIK!#81@1!}@o=GZ_STATE_SIZE!#<:prt_credi!#Wp3Peano2le!#7-=6length!t_p7rt_live!xxi4Step8rw_cellsI!~-iCells4cell00K!syt5!syu1!{o{5ge_hd!#>tox_ha!xlg!sy,3g_x!svo5g_err!z^jExec3evt!#<O~post!xp~_g2C!#=U68eq_ind_r!wCh9GzEnvLaws8env_laws!s~r;law_mem_inv!t%r7law_stk!s}r=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xush!x/wpo!w&s?law_frame_local!t,r>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|T%!#Q'?D!#QU,_in_rang!sYB:bv_modulu!#Hai!#Ls%stk!#8z73notC!#WjX5wview!tti3Mem2wa!ssm3mrd!#aNC!#JJh!#O~-5keeps!#>2z4ge_K!vBm7!#<bk!#^S-ART!#c+64incl!#`,;3nat!#`+q9rt!#3n$s!{_23Nat3add!t<p6rt_sp!u8f!#\M39live_keep!}w86!#Cs$!#g$7!#~{$1!s^89False_ind!sE87f_equ!#;_f!vC-;af_acc!#Pum3Mem5wr_at!twfA6Shadow3acc!unp=af!uj$!#8O%!#xP;sub!{iqSTACK_WIN!s}p8SEGTO!#c{g3GzB4KitB=acc_zero_byte!#{N5;ZifyClasses7rew_iff!#_h<of_nat!smB5mkre!#}#34Znat5Nat2Z6inj_leK!#8tsgz_fn06!tI>9i!$25&!#tjE!#u{E4!|~m8bytes!}%h!sy'@!sy'_ov_read!x$B;!xo&_rev!#@LY=!t8&!z-$!#8q,!#p;1firstn!sE;5skipn!$5O<add_0_r!#7C73and!$8'=7div_pos!sG<Bdiv_lt_upper!$'m$!sR<?!#h`$_!sz%w2!}on:keep_intro!s|n4kee!#mli!#G#$:munch!#NLi!s},5!s}$!twpwmono!twuw!#O2k!#_t%7set_msg!szt!#`rg!sz,8set!#ca$!#Hdy@ge_!t2'_sam!#@ie!#rW26v_srliK!$%7C1!#QGA!#{L%_obligation_1!y}i7ZBridgeBinr64!#RU+lit!t/q6zr!s{$!#z=?3Sem5alu64K!sN@5Instr5aluop07!#{9H4zext!xRu8alu!xT$!vMi8StepFast;sf_evt_step!v'Hinstr09K!v'Itree02!sSO1!#=HY:fetch_wo!#U0=!$CM$2!t0Z8is_ecallI!vFM!$%^BDecodeC:d!s-$_any!xNr8sf_congTK!ukY>!$3Q&result!#Xcf!{A35v_!#Svg3!#yO&F!#3e'!#5#&ad!#oVg!t0+D!t07!#3RM!vdv7alu!tTL!z[%:!#:%waddi!#9^@9bv_!$6T&!~wHsext!#dGDextract!$AZ?!#3dK6BvBase@le!#Iy$_to_wor!zej3Mem3sxb!#Ha;9add_assoc!t?mAsext!vD'!#SO%!vr?6b!}Oj!y;39b_adds!#;ng!#5C/<sf_load_goal!{oN6!sRHmsize01!u&r?sf_install!u2$!#9S@3Sem4core00K!sOJ1!|sI9bvmap_se!w[s7sf_ref!wVO5!sRG;branch_cond02!$4{;4negb!uyI6bv_eqb!#<py1!#EjD2w0!{xv!vF&pc!#Elyaddi!xKN8!#B]Zstore_ok!sfZ<write_to_mem!#8UQ=Z_to_!#8Z&!#J{Elow32!#8zmle4!#@Mn!$<$&_!vr'_at!$:>t!uwf!$Nn'7pad0_14!syh!$8@&x_pos!sxo6g_mod!$;,o4g_f!$<ypg_path!syrsize!syrwant!syo8g_direc!s{p7g_level!szo:g_strateg!#Oti!}K%7cell!#k_k!sz%5c!xgi!#4I'>!#4@$!#HB$4'!t$i!#;U'=sf!#5I%!#DPQ7!#DPM3!u'r@!#DP,!u3$!w5n7zhandl!syo5z!y%m!y{%:!#:J%!z$r!#;K'!#p+$!t$h3Tac5dfact!txnD!$0X%!zy&c!#?k$!t-mA!#>M3!x+o6!t~t!x$,!$EBi!t{,8cell_up!#\}n4ztgt!$Ma8!#zC$fl!#zoA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!$%-Dapp!sKB9and_morph!u1Ceq_iff!|ljMem:!$]3$_!#G8k3Tac?!|h&tx!#zJ$K!t$l4ibnd!$5{98eq!$H1%!$6y:sym!#4Fmib!~9l3Tac9!vS+!$,[E6!tFm4zs!#~<j3Tac@!#3T'!$JV$!wT95proj1!sA=2!t_m:zsep!#>$n!#}z$6inside!wNoins!sum=!$&b$!#TT$h!vmoins!vmu;!$&h$!#9x$!#~zy9geI!t0%!#^OS!$2Y<3eq!#hF<6eqb_eq!vGf!$0z&6gzw_wz!vA{8geA!sE$!t/{:ge_R_noms!%:m<7eqb_neq!$|=~atS!#hIe!t-3:ge_gzw_inj!t'j8GzWalkAS>a!$rQ%!}2o3Mem3zxb!stmAz!#o|2!#OQM!#?ii!#l{/load8!#WPk3!#R]2addr_zto!%-'g!t'/6!t'$2!#S[M!#S/r:sf!#B-$MR!t$r7sf_btg!#O;jExec8evt_done!%;d8ex!%;dq8entry_st".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Local Ltac zs0 := zstep; zfix.

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** A C int compared through its 64-bit pattern (GzP.GzLibP's). *)
(* (rdnow, below in the section, re-reads a shadow byte after head stores.) *)
Lemma ge_mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGz_errorB ()) [] "##W8p%1p%2p'2g0000S10Q10g000NS11g000iS12g001Eg001bg002?S13g002]S14g003BS15O1O1S16Q!s@$3gS17Q!s%,!sD$!sH%8O1S19O2S1:O1S1;f1O2g004LS1<f1Q1:O2O2S1=Q1=g004hS1>!t^%5BS1?f3Q13Q14!s%~!s%~!s%+!vL&@!v5'!s$~!s$>S1AO2Q1?f2Q1AO2O3g005bS1Bf4Q1Ag006CS1C!s3$O2Q!xs$74S1Df4!s5$Q1D!s@$S1E!s4'?f6!s9&FO2S1GpB1000!s+%g007RQ16Q!xl%HQ1<!sZ$6O2S1I!sh'9O2!s?':O2!s`%S1J!s/'K!sN'!s\$Lg008:S1Mg008V!t&%f1O3pB0000i202HapB0120S1NQ1LQ1M!sf'!t'+pB1!sF$OQ1C!u4+P!sM%f!t4$QQ!uW/8!vJ%2!uQ/S1Rf2g009:S1Sg009Tg00::!tw'O2Q1IeS1TO1Q1Jg00:[S1Ug00;;S1VO1g00;gS1WQ!s3&<GS1XQ10!s3%eS1Y!s3'=Cg00=gS1Z!s8'>RS1[g00?1S1\Q1\g00?QS1]g00@1S1^Q!sQ&Q1[Q!sG$Q!sB%US1_!|f%A@S1`Q10!uq&ag00AcS1bQ!s<&DO2S1cO4g00BJS1dO7O6g00Bj!t%,]O2S1eg00CLf0f2Q!u{$D>S1fg00D^S1gO2Q1>Q!s6$E>f0f!v2$gO3dg00Ej!t6%f1O3O4S1hi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!t$$0Q1AQ1D!{&$FI!w]%f0i247__arith!sR$4i256__sat2!s6$5S1ii26!s9%0!s9$6i27!s6%1!s6$7!sO%i28!s<%3!s6$8O!tE&f4g00FfS1jg00GCS1k!|I%G`S1l!|I&!|s%!s2'O3S1mQ!|s&Q1Cf5!|n'Q1Df5O2!z,07!z,6g00H=S1n!zm&Q!z`0l!z`&S1o!s\1Q1HQ1KQ1NQ!{R%8!tE/8O2S1p!tH0:!sm&q!sm3i!vF%!v</!v2%i29!vB%4!s6$9O3Q1mg00HnS1r!t{$Q1PQ1RQ1n!uN&!tL&7O2S1s!u;09!un6!u839!sj/9!vW2;!sg8n!uM&!s[&:O2S1t!tG0<!s^6f3Q!}s&Q1U!}\$Q!}d&Q!}_&Q!}Z&Q!}$9Q!|{$Q1cg00IUS1uQ1aO4Q1dO7Q1eQ1!z\%!z/%2!{<'<!#6_&f!zX%!vt%8S1v!wG;!w=%i2:!wM%!s<%:O3Q11Q1G!sx$F!uU&S1wQ!w[+C!wU+!wK/?!wK:n!yQ+!yG/l!vx&!wyA!wD'!w:/?!w:8Q1n!x2&!wr&;!xO0lf=!s[8!v:B!v0,wQ1o!wZ$!s+%q!s+-!u%,f1!xg,0!s%2g00J<S1xQ1Vg00J\S1yg00KHS1z!sD%L1S1{!s1&Z!s-%M;!#>:$2S1|g00MYS1}!s@%NBS1~Q!s%4g00NaS20O1O1S2!s'$2O1S23O1S24O1S25O1S26O2S27O3S28Q!tM$Q!s~$Q25O2S29!s:14O2S2:!s4'0O2S2;O3O3O3g00O@S2<Q!u9'Ol!s-%PU!#6`$O2Q2;O3S2=!sy01~Q26!uM$2>!s?&!tW,{!s+$|Q29O3S2?!sF'!tO+1O2!tL%!tP&Q>S2@!#63$xQ1VQ1y!sY'7!s/'?!t&4:O3Q!u<'Q!u7'Q!tu,!sO+>O3!su4!v>23O2!s1'2!tj/Q!te'!~a%!s9$!#=K+QjS2A!s[$A!vR%RHS2BQ10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!#3O&O4O4Q!#>/+RfS2C!#3X8!#3o=g00SJS2D!uK$!#EE%2S2EQ1bg00SmS2F!sL%TPS2G!sL$aQ!sU,!#I#'2O3!s='@O2S2HO3!#4d%g00U3S2IQ1\O1Q!tqV!s~'!z_$JQ1bQ!tb$Q!t]37!#GV+!t]/7!uK+K!tb+Q!t]`K!tR$H!srIg00UUS2L!w`WV9!s-&\!u@$!#BC$6O2g00W?Q18O1O3S2MO2S2Ng00W]S2OQ2E!#8}'!u<@EQ1uQ2M!sS&!v2E!u9VQ2NQ2OQ2J!t`IJ!t`;!s]Db!ul,O8!s$'!#;u:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?i2@4__x6!s4$@!w`$!s%2>Q10f1Q1jQ1kQ1A!}s%O2O3S2PQ2P!#DC&f5!#<d%2Q1;!#MF$<f4!#R<&2QQ2Q!sQ&5f6O3!#:b-!s+812;!s+$<!s+$=!s+$>!s+$?!s+$@f0f6f7f4f5f?f@f:f;f<f=f>O;!v>$4!#;W,!#;c%i2A2rk!s2$Ai2B2r!#<%$Bi2C2q!s>%Ci2D2q!s>%Di2E2B!s>%Ei2F2B!s>%Fi2G2D!s>%Gi2H2D!s>%Hi2I1E!vg$Ii2J2Hk!s2$Ji2K2Hv!s2$Ki2L1!s=%Li2M1!s<%Mo").
Qed.

(** gz_error's two runtime-call sites are allocation sites (free's return 0x88700, malloc's 0x88788). *)
Lemma ge_site_f : In 0x88ddc ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGz_errorB ()) [] "##]tp%1p%2g00XDS10g004hS11g0000S12g002?S13g002]S14Q14g003gS15Q!s4$!s%'5Q!s8Cg003BO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$15!s2:!tO/7O1S1<O1S1=O1S1>O1S1?!t/%@!t/3!s$%S1AO3g00X^S1BQ12Q1Ag00J<S1C!s4$3!uX75Q1;O1S1D!sr3EQ!s]35!s%-!sU4F!sU:4!uO-!s8%:!sa1!si,G!si7!wW85Q19!s\'H!sq7IQ!uj<!s%+!s_8J!tR:!tL24!s54!sz%!y4$KO1S1L!sv%M!t#'N!s,%O!tC7P!vZ=!s2+!s_8Q!vP@!sn8!zp&R!su5!s{'S!uyC!s5+NO1S1T!s^'U!so3V!tl@!sU4WQ!zfB!s+%T!s^1!sd'X!sd7!sj/5!s84MO1S1Y!se%Z!s|7O1S1[!v+=!v{2ZO1S1\O1S1]!so7^!|^@!s5%!s_8_!ve=!uG/!tH$`!sg7a!v9:!u3/!s_8b!s_@!y+2!sD/L!sl/c!s,%d!t07e!xb:!s+/!s_8f!x]=!tZ2!tM&gO1S1h!so5i!z4C!sZ6j!u+=!s2+g!s]3O1S1k!~G=!s/25!sG1<O1S1l!sk%m!t$5!t0,n!tiC!v<2!ss@o!~h@!|e8!s++K!so/p!t2=q!x7@!t82!sn-S1r!sq3s!zm=5Q!sU5t!vI@!u`2RO1S1u!si1!sq,v!#4'?!wH5?O1S1w!st9O1S1x!{}@!yA/!ta-S1y!sl1z!v-=!sP2{!zV=!tJ5!u-$S1|!si/!sq,}!vtC!s%%!sd:~!sd'A!z9:!sv5!#AC9!~~C!xW5>!so9!suI!sr+!su%Y!s`,S20!s,%!svA!v8'2!tED!u0-20O1S22O!sZG!t+%!sRC!wp5!s525Q1=!sd'S23O1S24!sz1!t$@!x4124O1S25!sdF!tQ25Q!s\N4!s%15Q23!sX'S26!siB!w4/6O1S27!sUF5Q!sME5!s/1!tp114Q!#8=$!s$%S28O1S29!sz/!t$:!w&59O1S2:!s_D!x\1!sWI!u-428!s]3O1O1g00:[Q12O1O3!s$AS2;O3S2<O3S2=O3S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3O3Q10Q11!v,$EQ1AO3Q!#N/&Q2[!sE0F!sE3Z!sE0G!sE3Y!sE0I!sE3X!sE0J!sE3W!sE0P!sE3V!sE0Q!sE3U!sE0S!sE3T!sE0V!sE3S!sE0W!sE3R!sE0X!sE3Q!sE0[!sE3P!sE0^!sE3O!sE0_!sE3N!sE0a!sE3M!sE0b!sE3L!sE0e!sE3K!sE0f!sE3J!sE0i!sE3I!sE0j!sE3H!sE0k!sE3G!sE0n!sE3F!sE0o!sE3E!sE0q!sE3D!sE0s!sE3C!sE0t!sE3B!sE0v!sE3A!sE0x!sE3@!sE0z!sE3?!sE0{!sE3>!sE0}!sE3=!sE0~!sE3<O3g00Y5!sG'A!sG3;!sG$9:!s6%O2!#5'B!s$G!t,+g00YOO3eo").
Qed.

Lemma ge_site_m : In 0x88e44 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma ge_gzw_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  bv_unsigned (gzw v) = k mod 18446744073709551616 -> v = k.
Proof. intros v k Hv Hk E. rewrite gzw_wz, unsigned_lit_wrap in E. apply ge_mod64_inj; [exact Hv| exact Hk| exact E]. Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_m : cpc_of CMalloc = 0x58a70.
Hypothesis Hcpc_s : cpc_of CStrlen = 0x47384.
Hypothesis Hcpc_p : cpc_of CSnprintf = 0x473c8.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_f : 80 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_m : 80 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_s : 80 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_p : cstack_of CSnprintf <= stack_of FGz_error.
Hypothesis Hstk_rt : 80 + RT_STACK <= stack_of FGz_error.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr_e : mcost 1 <= cr_of FGz_error.
Hypothesis Hlv_e : (1 <= lv_of FGz_error)%nat.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hmalloc : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hstrlen : strlen_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hsnp : snprintf3_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** gz_error's own rodata literals are addressable ("%s%s%s", ": "; ART's ACC_LITS rows, by [af_acc_lits]). *)
Hypothesis LITS : ro_litA RT 0x21240 7 /\ ro_litA RT 0x21260 3.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).

(** The zero shadow byte of [a] in the state block, at the current memory after head stores since [m0]
    (PGzseekB's). *)
Local Ltac rdnow KART Hin a :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    lazymatch goal with MU : munch [(?L, ?H)] ?m0 mc, WM : wmono bsegs ?m0 mc |- _ =>
      let HA := fresh "HA" in let Hac := fresh "Hac" in
      pose proof (art_live_store RT AF _ m0 mc _ GZ_STATE_SIZE L H KART Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia)
                    MU WM) as HA;
      pose proof (af_acc_live RT AF _ mc _ _ HA Hin) as (_ & Hac);
      unfold GZ_STATE_SIZE in Hac; rd Hac mc a; clear HA Hac
    end
  end.

(** ** The model, cut where the machine code meets its callees (GzP.GzLibP's) *)

(** The old message: freed (unless the old error was Z_MEM_ERROR) and forgotten. *)
Definition ge_head (g : G) : M St G :=
  match g_msg g with
  | Some (p, _) =>
      gbind gops (if negb (g_err g =? Z_MEM_ERROR) then gfree gops (Some p) else gret gops tt)
        (fun _ => gret gops (set_msg None g))
  | None => gret gops g
  end.

(** The rest, once x.have is settled. *)
Definition ge_k2 (err : Z) (msg : option (list Z)) (g2 : G) : M St G :=
  let g3 := set_err err g2 in
  match msg with
  | None => gret gops g3
  | Some m =>
      if err =? Z_MEM_ERROR then gret gops g3
      else
        let path := snd (g_path g3) in
        gbind gops (gmalloc gops (zlen path + zlen m + 3)) (fun p =>
        match p with
        | None => gret gops (set_err Z_MEM_ERROR g3)
        | Some q => gret gops (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)
        end)
  end.

Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof using. reflexivity. Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** ** Inside gz_error's frame *)

(** The kept regions: the z_stream and the caller's [Orest]. *)
Definition ge_K (A : Z) (Orest : list (ptr * Z)) : list (Z * Z) :=
  (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest.

Local Notation FRC junk s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 junk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The head with x.have [hv], the error [e] and the message pointer [w]. *)
Definition ge_hd (g : G) (hv e w : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) :
    list cell :=
  gz_head hv nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
          (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e w (pad0_14 g pad0) pad1.

(** gz_error's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world
    (at the entry: [c], [s], [m], [Σ0]) framed below gz_error's frame, the kept regions unchanged, the runtime's
    invariant, and the live set's bookkeeping since the entry ([O0]). *)
Definition geI (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT)
    (O0 O : list (ptr * Z)) (Σ : rts RT) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -80)) tp lo /\ frame c s st m m1 sp [] /\ keeps bsegs (ge_K A Orest) m m1
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof using Hlv_e lv_of.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof using Hlv_e lv_of.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_sp80 : forall (sp : word), 80 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80.
Proof using Hlv_e lv_of.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** At the frame push. *)
Lemma geI_init : forall A Orest sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] Hin Hinc MU WM Hmi HART Hst Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -80)) tp lo Henv ltac:(rewrite ge_sp80 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact Hfr1|].
  split.
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all, ge_K. rewrite Forall_forall in Hss.
    apply Forall_cons.
    - pose proof (Hss _ Hin) as H. cbn [fst snd disjoint_from] in H |- *.
      unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
    - apply Forall_forall. intros [x y] Hxy.
      assert (Hxy' : In (x, y) (fp_of addr O)).
      { unfold fp_of in *. apply in_map_iff in Hxy. destruct Hxy as (pn & E & Hpn). apply in_map_iff. exists pn.
        split; [exact E| apply Hinc; exact Hpn]. }
      pose proof (Hss _ Hxy') as H. cbn [fst snd disjoint_from] in H |- *. split; [lia| exact I]. }
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity| apply live_keep_refl].
Qed.

(** After stores into the state block's 128-byte head. *)
Lemma geI_write : forall A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> In (A, 248) (rt_live RT Σ) ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  munch [(A, A + 136)] m1 m2 -> wmono bsegs m1 m2 -> mem_inv bsegs m2 -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m2.
Proof using Hlv_e lv_of AF Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ st m1 m2 (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp
         & Hlk) Hin HinL HE3 HsA MU WM Hmi Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr O) m1 m2).
  { eapply munch_weaken; [| exact MU]. intros x [_ Hx]. pose proof (outside_mem _ _ _ x Hin Hx) as H.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply disj_all_keeps; [exact MU| exact WM| exact (disj_K_head A Orest HE3)]|].
  split; [exact Hmi|].
  split; [exact (art_live_store RT AF Σ m1 m2 A 248 A (A + 136) HART HinL ltac:(lia) ltac:(lia) MU WM)|].
  split.
  { eapply (stk_transport_disjoint bsegs); [exact Hst| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I]. }
  split; [exact Hl|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [exact Efr|]. split; [exact Esp| exact Hlk].
Qed.

(** After a callee's return at gz_error's frame. *)
Lemma geI_call : forall A Orest sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 Kc,
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -80)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] -> keeps bsegs Kc m1 m2 ->
  (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Kc
         (He & Hf & Hk & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' Hk' Hs HART' Hmi' Hst' Efr' Esp' Hlk' Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ [] [] Hf' ltac:(rewrite ge_sp80 by lia; lia)
                                               (fun x H => H)))|].
  split; [eapply keeps_trans; [exact Hk|]; eapply keeps_sub; [exact Hk'| exact Hs]|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk').
Qed.

(** At free's entry (0x5878c, called from 0x886fc): the old message [p] in a0; the state block in s3, err in s6. *)
Definition ge_atF (g : G) (p : ptr) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ : rts RT) (O0 : list (ptr * Z)) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (a3 a4 : word),
    ms = entry_st (wz 0x88ddc) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz (addr p)) (gzw err)
           (wz (addr p)) a3 a4 a5 a6 a7 (wz (A + 128)) (wz A) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880))
           (gzw err) s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x58a6c m1
    /\ geI A Orest sp tp lo c s m Σ O0 O0 Σ s m1
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0
                            pad1).

(** At 0x88714 (the old message gone: there was none, or it is freed and its pointer cleared), at runtime state
    [Σ] since the entry's [Σ0], what the gz layer owns being the state block and [Orest]. *)
Definition ge_at14 (g : G) (err : Z) (w2 : word) (A : Z) (Orest : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 : list (ptr * Z)) (Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte)
                   (ra' t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 w2 (wz (A + 120)) (wz A) (gzw err) a2 a3 a4 a5 a6 a7
               (wz (A + 128)) s3 (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) s6 s7o s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x88df0) fc None m1 (seg_rom bsegs)
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From the entry with no old message: to 0x88714. *)
Lemma geA_w0n : forall (g : G) (err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo ->
  rw_cells bsegs m A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc ->
  evt bsegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
               skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x88d4c m).
Proof using Hlv_e lv_of AF Hlaws Halign client Hstk_rt.
  intros g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Henv Hhead Hlo HART Hcall Hfc.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  assert (Hal : A mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Henv0) as Fal; cbn [fp_of map] in Fal;
    inversion Fal as [|? ? Hh _]; rewrite EA; exact Hh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) 0 nxt inp outp start skip how eof past rst
                                         pad0 pad1)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror H) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (none) *)
  (* B twin: B 0x88db4 beqz on the state (A <> 0); 0x88db8; 0x88dbc..0x88dc0 the UBSan alignment arm *)
  zstep. br KN. zstep. zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. first [if_lit | br K2].
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact HI|]. split; [lia|]. split; [lia|].
  split; [exact FR| exact Hhead1].
Qed.

(** From the entry with an old message [p] (its error not Z_MEM_ERROR): to free's entry. *)
Lemma geA_w0s : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 -> - 2 ^ 31 <= g_err g < 2 ^ 31 -> g_err g <> Z_MEM_ERROR ->
  env_A Σ c s m ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) sp tp lo ->
  rw_cells bsegs m A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  0 < addr p < 2 ^ 63 -> lo <= bv_unsigned sp - stack_of FGz_error -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (ge_atF g p err w2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) nxt inp outp
               start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7 t3 t4
               t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) (gzw err) w2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x88d4c m).
Proof using Hlv_e lv_of AF Hlaws Halign client Hstk_rt.
  intros g p n err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 w2 EA HA0 HA1 Herr0 Hge Henv Hhead Hp0' Hlo HART
         Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  assert (Hal : A mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Henv0) as Fal; cbn [fp_of map] in Fal;
    inversion Fal as [|? ? Hh _]; rewrite EA; exact Hh).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite EA; inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 80%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 80 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hhead1 : rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact Khead| exact MU| exact WM|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from ge_hd gz_head]. split; [lia| exact I]. }
  pose proof (geI_init A Orest sp tp lo c s m Σ _ m1 Kenv ltac:(left; rewrite EA; reflexivity)
                (fun x H => or_intror (or_intror H)) MU WM Hmi1 HART1 Hst ltac:(lia)) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (A + 128). hb (A + 128). rd Hacc m1 (A + 120). hb (A + 120).
  unfold ge_hd, gz_head in Hhead1.
  (* s0 := msg; the shadow base; the message field's check passes; the message field (the old message) *)
  (* B twin: B 0x88db4 beqz on the state (A <> 0); 0x88db8; 0x88dbc..0x88dc0 the UBSan alignment arm *)
  zstep. br KN. zstep. zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  do 8 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. br K2.
  (* err's check passes; err (not Z_MEM_ERROR) *)
  zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia. zstep. zstep. brf K4.
  { exfalso. apply Hge. apply (ge_mod64_inj (g_err g) Z_MEM_ERROR Herr0); [unfold Z_MEM_ERROR; lia| exact K4]. }
  (* s3 := the state block; a0 := the old message; s6 := err; jal free *)
  zstep. zstep. zstep. zstep.
  apply evt_done. unfold ge_atF. do 4 eexists. split; [reflexivity|].
  split; [exact HI|]. split; [exact FR| exact Hhead1].
Qed.

(** From free's return (0x88700): err and the state block back in a1 / a0; the message field's check passes; the
    field cleared; to 0x88714. *)
Lemma geA_wafree : forall (g : G) (p : ptr) (n err : Z) (A : Z) (Orest : list (ptr * Z)) (w2 : word)
    (sp gp tp : word) (lo : Z) (c : Cl) (s s' : St) (m m1 : mem) (Σ0 Σ1 : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ0 s m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ1 = rt_frames RT Σ0 -> rt_credit RT Σ0 - 0 <= rt_credit RT Σ1 -> rt_sp0 RT Σ1 = rt_sp0 RT Σ0 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + 0)%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ1) ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest)
    ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ1) frame (wz 0x88ddc) (wz (bv_unsigned sp + -80)) gp tp w2 (wz (A + 120)) (wz (A + 128)) (wz A)
    (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (gzw err) s7o s8 s9 s10 s11 c s m1 lo []
    (fp_of addr ([(g_self g, GZ_STATE_SIZE)] ++ Orest)) (fun _ => [(g_self g, GZ_STATE_SIZE)] ++ Orest)
    (fun _ _ _ _ => True) tt s' ms ->
  rt_after_f RT Σ1 (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 ((g_self g, GZ_STATE_SIZE) :: (p, n) :: Orest) Σ1 s' nxt inp
               outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g p n err A Orest w2 sp gp tp lo c s s' m m1 Σ0 Σ1 nxt inp outp start skip how eof past rst pad0 pad1 junk
         rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo HI FR Hhead Efr Ecr Esp Hlen Hlk
         Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp80 in Hstk2.
  change (ART RT Σ1 m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88ddc)) with (wz 0x88ddc) by (apply bv_eq; vm_compute; reflexivity).
  cbn [app] in Henv2, Hkp2.
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  pose proof (geI_call A Orest sp tp lo c s m Σ0 _ _ _ Σ0 Σ1 s s' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  (* the frame and the head across free *)
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
      [exact Hfr2| rewrite Esp80; lia| exact I]. }
  assert (Hhead2 : rw_cells bsegs m2 A (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past
                                         rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 A _ Hhead).
    replace (Z.of_nat (cells_size (ge_hd g (x_have (g_x g)) (g_err g) (addr p) nxt inp outp start skip how eof past rst
                                     pad0 pad1))) with 136
      by (cbn [cells_size csize ge_hd gz_head Nat.add]; reflexivity).
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  clear FR Hhead Hfr2 Hkp2 Henv2.
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ1)) by (rewrite EA; inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ1 m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl bsegs m2) as WMh.
  (* a1 := err; a0 := the state block; the message field's check passes; msg := NULL *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zs0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m3 end.
  lazymatch goal with Hm : mem_inv bsegs m3, MU : munch _ m2 m3, WM : wmono bsegs m2 m3 |- _ =>
    rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3
  end.
  unfold keep in KI2.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ1 s' m2 m3 KI2 ltac:(left; rewrite EA; reflexivity) Hin HE3 HsA
                MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport bsegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. unfold ge_at14. do 20 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [lia|]. split; [lia|].
  split; [exact FR3|]. unfold ge_hd. exact Hhead2.
Qed.

(** ** gz_error's post *)

(** The result relation (the statement's, with the state block at [A]). *)
Definition ge_R (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : G -> St -> mem -> word -> Prop :=
  fun g' _ m' _ =>
    err_result g err g' /\ msg_ok g' /\ (msg = None -> g_msg g' = None)
    /\ rw_cells bsegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr bsegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

Definition ge_post (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (r : G) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

Lemma ge_er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof using. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma ge_set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof using. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The result relation for a handle left with no message. *)
Lemma ge_R_nomsg : forall (g : G) err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0,
  (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  rw_cells bsegs m' A (ge_hd g hv e' 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof using.
  intros g err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0 Hh He Hc.
  split; [exact (ge_er_k g err hv e' None Hh He)|].
  split; [intros _; reflexivity|]. split; [intros _; reflexivity|].
  split; [exact Hc|].
  intros p bs E. discriminate E.
Qed.

(** The epilogue at 0x8881c: the saved registers back, the frame popped, the return. *)
Lemma geA_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 junk : list byte)
    (rao sp gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st m1 a0 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp ->
  evt bsegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo g' st)
    (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x88ed8) fc None m1 (seg_rom bsegs)).
Proof using Hlv_e lv_of Hlaws client.
  intros g g' err msg A Orest O0 Σ0 Σ nxt inp outp start skip how eof past rst pad0 pad1 junk rao sp gp tp s0o s1o s2o
         s3o s4o s5o s6o s7o s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7
         t3 t4 t5 t6 F fc Henv0 Htp (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _)
         FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 11 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [exact Hk1| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** The handle after the head's two stores: x.have cleared for a fatal error, the error stored. *)
Definition ge_g2 (err : Z) (g : G) : G :=
  set_err err (set_msg None g).

(** From 0x88714 with no new message to write (msg = NULL, or Z_MEM_ERROR): x.have cleared for a fatal error, the
    error stored (each behind its shadow check), the epilogue. *)
Lemma geA_t14x : forall (g : G) (err : Z) (msg : option (list Z)) (w2 : word) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> tp = wz TP_A ->
  (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
  ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o
    s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt bsegs (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ rao sp gp tp s0o s1o s2o s3o
               s4o s5o s6o s7o s8 s9 s10 s11 c s m lo (ge_g2 err g) st) ms.
Proof using Hlv_e lv_of AF Hlaws client.
  ltac2:(KReplay.run1z (kr_t_PGz_errorB ()) [] "#7uzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g00Zfp,3ptrp,2DSp,2ISO3S10g0000S11g00\9S12g00;gS13Q11O1O1S14g00\[S15g00W?S16g002]S17Q!s%1g003BS18!s\%9O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?Q11Q13g00]>S1@!tg%Q11O2S1AO1S1BQ1BQ1?!s%'1p,2Clp,2St!s'$!s;$2Q15Q16Q!t5%CO1S1DO1S1EpB1!uJ$Fg00]^S1Gp,2RTO1Q!s0-!s%>3Q!sn%HQ1H!tR-!s%?g00^oS1Ig000NS1Jg000iS1Kg001Eg001bS1Lg002?S1M!vM$!vE&NQ1Mg003gS1OQ!s%,!sD&PO1S1QO1S1RO1S1SO2S1TO1fXO2g004LS1UfXQ1TO2!s7%hS1VQ11fVp,4addrg00`6S1W!xg3fZO4O1O3Q1Ug0074S1XfWO2!s5%FfS1YfXQ!tw&!s%%R!t_%Z!s,%[O2Q1LQ!u4$!t~$!tm$\O1S1]O2S1^!t]$aIS1_Q1@!vv%O2S1`Q1`g00ajS1aQ1KQ1YfZQ1[O2S1bg00bDS1c!sT%f0O3O2Q!v`$baS1d!s=,fZO2O2i202ivpB0120g00c>S1e!u]'!ur$fXO3O3Q!t7&bfT!su'dOS1fQ1>fWO2!sr%!tY&U!ui17!uP$!wq,g!s,%h!s,%iO1S1jO2Q!sr%XO2O2p,3envfUfTfRfZfYfWfVO7Q1VQ1?fXg00e9S1kQ1>g00e_O2!tm&J!sH$4f`g00U3S1lQ!}4-mO3!sg&_Q!sb$Q1XO2S1n!v>%!x]$ag00g7S1oO3!w?$hOfcfbf`f_f^f\f[!tZ$XfW!th$]fSfVfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:OYg00ioS1pQ1F!s%$pQ!|0&p!{m'!s/~!s/Pg00jI!~x$gO1S1qQ1?O2S1rQ1r!sM$!#3<$<O1S1sO1S1tQ1t!wM'IfOg00k5S1ug00lES1vfA!w@'Y!x\&q!w,$M;S1wQ!xx%xO2S1yO2fpfo!vW&u!s\+ft!yp1Q!xI%z!s,%{!zA%kQ1>ft!t#$mUS1|fwO1!wC'f9f8!st6=O1S1}O1S1~O2S20O2f7!sM'!{02!s%DO!s%@\O!zM$O1S2!s/&!s5'2!s5/!s$7S23O2S24!u6+g00njS25Q20!#3E&!|p%26O2Q23O2O2f6fTfS!zd&5f4f3f2OOf1!uT:!t|27!s/-!sG+:!t_,7!s,%8!tu19O1S2!sL+O2S2;f0Q1lQ1?O1S2<fCg00oJS2=g010dS2>O1O7O3Q1Jg0127S2?f0O1!s5%3ES2@ftfsfqfofnfmflfjfifrg00J<S2AQ1Ag014aS2B!#;D'Q!#7P5xO4g015AS2CO4fsO3fhfkfCO>!zo$Kg016[S2Dp,2RTfiO2Q!s2'h!ym%Jg0182S2Eg018LS2FQ1`g018lS2G!sO/!s?$Q!s:'iO2!se,:AS2HQ2>fCQ1yQ2Ag01;US2Ig01<hS2Jg00NBS2KQ!s%7g00NaS2L!w&%MO1S2NO1S2O!w?,PfBO2S2QQ2AQ!s|$>;S2RfTO1!s8%Q2RfU!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\O1g00:[S2SQ2IO1O3!s$64Q!uy&ftg01?NS2Tfxg01@lS2Ug01B?S2V!x'7O1g01COS2!xI8Q1Xfgfffefdfcfbfa!#7[%]O?O4!wJ%!s$%i212fcpB0121O2i221F!s3$!sA$32t6!s4$3O2i242t5!s4$4O2i252t4!s4$5O2i262t3!s4$6O2i272s!s^%7O2i282s!sB%8O2i292a7!s4$9O2i2:2a!sP%:O2i2;2a!t0%;O2i2<2a!t0%<O2i2=2a!sl%=O2i2>2a2!s4$>O2i2?2t!s4%?O2i2@2t1!s4$@O2i2A2t0!s4$AO2i2B3ra'!s5$BO2i2C4junk!s6$CO2i2D2m!sa%Dg01DaS2XQ2>g01F0S2Y!vk&af`!#3J,!#;0-UfIf^f]f\!#;8;!#=R$[g01GPS2ZfdfeO2fXOWf<O3f0!#;E~!#;EeQ!#;0+!#:x0QQ1uQ!#:n6sO2Q1xO2S2[O2frfq!v$&w!#9k+vQ!#:G/vO2Q1|fy!#:B:vQ!#:2$\O2f7Q!#8L,Q25Q2\Q!#8:0VfU!wr&!#8:-2;f0Q2<fCQ2=Q!#6l,Q!#6g'Q2@fvfufsfqfpfofnflfkftQ2AQ1AQ!#6XAzO4Q2CO4fuO3fjfm!#6S+!#6B'kO2S2]!s5+j!#5j%Q2E!#6-1j!#6B5kO2O2S2^!sY&!#6@%2[!#4$&Q!#5#}!s3,]!s3/^O1Q!#5<HvQ2TfzQ2UQ!#5,5zO4O1Q2!vq91Xfifh!#5+4!#5$2!}v$1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=O!#4,'!s-$?!s-&@!s-&A!s-&B!s-&CO2!|F$!~8~!~8xR!~8;t!~8+_O2fsfr!~8&x!}a,w!~81w!~8%z!~8;w!~8&`!~88`!~82W!~:+!~87D!~8@wfvftfr!~:&mflfu!~8I{!~8'vO3fkfnfD!~84lO2Q2]!~+,^!}s2lO!#A7&!{y&DQ2_!}p6!}c~!}c$!s3'_!}pJDfwQ2Tf{!}p:{!}p;{!}p%j!}r7!}p~!}pnQ2XQ2>Q2Y!u9&efdfX!z>-!#>F+YfM!#4C%!#RX:^f]f[f_Q2ZfhfiO2f\OWf@!#>9$!~v~!~vuT!~v;v!~v+aO2fuft!~v&z!~G,y!~v1y!~v%|!~v;y!~v&b!~v8b!~v2Y!wb+!~v7F!~v@yfx!~x$s!~z$ofnfw!~vI}!~v'xO3fmfpfF!~v4nO2S2c!s5+mO!#>0:!s@%!s:1nO2O2S2d!#3>-FQ2a!#3>5!~|v!s3'`!s3/a!#3>IFfyQ2Tf}!#3>9}!#3>:}!#3>$lfk!#3B4!#3>~!#3>f!}m~!}mK!~#LU!~#;w!~#+eO2fvfu!~#&{!}P,z!~#1z!~#%}!~#;z!~#&f!~#8f!~#2!#b9&V!~#8G!~#@zfyfwfu!~%&pfofx!~#I~!~#'yO3fnfqfG!~#4oO2Q2c!}s,d!}b2oO!#=w1GQ2e!|F'JQ2PfCO2!}Y~!}Y2!s3'b!}fJGfzQ2Tf~!}f:~!}f;~!}f%m!}h7!}f~!}ff!#=v+!u3%ifh!#iR/!#=~+]fQ!uI&!#iX:bfaf_fcQ2ZflfmO2f`OWfD!#=v$!~l~!~llW!~l;y!~l+gO2fxfw!~l&}!~=,|!~l1|!~l$p+01@!~o;|!~o&h!~o8h!~o2!wZ,!~o7I!~o@|f{!~q$v!~s$rfqfz!~oHp+01A!~r'{O3fpfsfI!~r4qO2S2i!s5+pO!#=s:!s@%!s:1qO2O2S2j!#3:-IQ2g!#3:/E!#3:-!~xv!s3'c!s3/d!#3:IIf|Q2T!vJ$!#3=8!ve&!#3@7!w%'1X!#iF'!#3G/!#3C~!#3C^!}{~!}{K!~+CX!~+&B!~+3z!~++kO2fyfx!~+&~!}R,}!~+1}!~++A!~+;}!~+&l!~+8l!~+2]!~-+!~+7J!~+@}f|fzfx!~-&sfrf{!~+LB!~+'|O3fqftfJ!~+4rO2Q2i!}x,j!}g2rO!#=x1JQ2k!}d0F!}d/!}W~!}W$!s3'e!}dJJf}!}d&B!}d=B!}d>B!}d%p!}f7!}d~!}d^!#=y+!#[9+!#ov%!#>%1afU!uC&!#lQ8IfffefcfgQ2ZfpfqO2fdOWfH!#=y~!#=yP!~j:Z!~j&D!~j3|!~j+mO2f{fz!~j%!#7t$!sR'p+01@!~p0!#=o$!~s'C!~s:!s^&!~v$n!~v8n!~v2!w[,!~v7L!~v?!t;$f~!~{$y!~}$uftf}!~yLD!~y'~O3fsfvfL!~y4tO2S2o!s5+sO!#>#:!s@%!s:1tO2O2S2p!#3A-LQ2m!#3A/H!#3A-!#3#u!s3'f!s3/g!#3AIL!x>%!#3D$D!#3D<D!#3D=D!#3D$!#eT&!#3H/!#3D~!#3DV!~,~!~,b[!~,&E!~,3}!~,+qO2f|f{fA!~,'B!}M0A!~,4A!~,+D!~,>A!~,&r!~,8r!~,2!#6d+!~,7M!~,CA!~2%}f{!~2&vfuf~!~0LE!~0&!sl$O3ftfwfM!~34uO2Q2o!~#,p!}n2uO!#>-1MQ2q!}k0I!}k/!}^~!}^$!s3'h!}kJM!w|%!}k%E!}k=E!}k>E!}k%s!}m7!}k~!}kV!#>%+!#[E$qfp!$/%2!#>1%efY!u=&!#l<8MfjfifgfkQ2ZftfuO2fhOWfL!#>%~!#>%G!~q:]!~q&G!~q2p!#=@&!~t$sO2f~f}fC!~t'D!~<0C!~t4C!~t+F!~t>C!~t&t!~t8t!~t2!wS,!~t7O!~tCCp+01B!~y'|!~{$xfw!{N&!~zJG!~z-BO3fvfyfO!~z4wO2S2u!s5+vO!#>/:!s@%!s:1wO2O2S2v!#3B-OQ2s!#3B/K!#3B-!#3$u!s3'i!s3/j!#3BIO!xJ%!#3B$G!#3B<G!#3B=G!#3B$!#ed&!#3F/!#3B~!#3BN!~'~!~'Y^!~'&H!~'6A!~'+wO2!{l%~fDf@!~-%E!}N0D!~-4D!~-+G!~->D!~-&x!~-8x!~-2!#6]+!~-7P!~-CDp!~3'Af~!~0&yfx!}P$!~-LH!~--CO3fwfzfP!~-4xO2Q2u!}z,v!}i2xO!#>&1PQ2w!}f0L!}f/!}Y~!}Y$!s3'k!}fJP!x&%!}f%H!}f=H!}f>H!}f%v!}h7!}f~!}fN!#=z+!#OM+h!$F,7if]!u7&!#l@8Q!uM$kfoQ2ZfxfyO2flOWfP!#=z~!#=z>!~l:`!~l&J!~l6C!~l+y!~l%B!|W%FfB!~o%G!~70F!~o4F!~o+I!~o>F!~o&z!~o8z!~o2!wN,!~o7R!~oCFp+01Ep!~t+p!#5;%}f{fzp!{I%!~uJJ!~u-EO3fyf|fR!~u4zO2S2{!s5+yO!#=}:!s@%!s:1zO2O2S2|!#3=-RQ2y!#3=/N!#3=-!~{v!s3'l!s3/m!#3=IR!xP%!#3=$J!#3=<J!#3==J!#3=$!#el&!#3A/!#3=~!#3=F!}~~!}~Pa!}~&K!}~6D!}~+}!}~%!#Fd$fGfCf?p+01H!}F0G!}~4G!}~+J!}~>G!}~&~!}~8~!}~2!#6P+!}~7S!}~CGp!~''Dp!#4H'p!#`5'{p!#QH$!~%JK!~%-FO3fzf}fS!~%4{O2Q2{!}u,|!}d2!vT$!}a/SQ2}!}a0O!}a/!}T~!}T$!s3'n!}aJ!#Gy$!}a&K!}a=K!}a>K!}a%y!}c7!}a~!}aF!#=p+!#D4'!$7i8fmfa!u1&!#l78U!$<r%sQ2Zf|f}O2fpOWfT!#=p~!#=p5!~g:c!~g&M!~g6F!~g'30!~g%E!|O$fIfEf!|K$J!~/0I!~g4I!~g+L!~g>I!~g%31!~g731!~g2!wC,!~g7U!~gCIp+01Hp!~l0!#Tt+Af~f}p!{>%!~jJM!~j-HO3f!$,?$fU!~m4}O2S3!$hK+|O!#=p:!s@%!s:1}O2O2S33!#35-UQ30!#35/Q!#35-!~sv!s3'o!s3/p!#35IU!xY%!#35$M!#35<M!#35=M!#35$!#eY&!#39/!#35~!#35>!}v~!}vGd!}v&N!}v6G!}v+4!}v%!#FL$fJfFf!{U$K!}>0J!}v4J!}v+MO1f>!}v:J!}v&5!}v85!}v2!#6=+!}v7V!}vCJp!}{'Gp!#4@'p!#_q1~p!#Q'$!}yJN!}y-IO3!~`%AfV!}y4~O2Q3!}m,33!}\2~O!#=h1VQ34!}Y0R!}Y/!}L~!}L$!s3'q!}YJV!x<%!}Y%N!}Y=N!}Y>N!}Y%|!}[7!}Y~!}Y>!#=`'p!#D#1}f|!$+i8fqfe!u4&!#kw8Y!$1e%wQ2Z!sw+BO2ftOWfX!#=o~!#=o+!~n:f!~n&P!~n6I!~n+6!~n%Hp+01GfLfHf!|R$M!~60L!~n4L!~n+OO1f@!~n:L!~n&7!~n87!~n2!w>,!~n7X!~nCLp+01Kp!~s0!#Tc+!#Ic1J!~qLP!~q-KO3p+01!#l_$fX!~t3!t+$O2S38!s8/@O!#=u9!sC,!s=4AO2O2S39!#3H-XQ36!#3H/T!#3H-!#3-u!s3'r!s3/s!#3HIXp!xn$!#3H$P!#3H<P!#3H=P!#3H$!#eU&!#3L/!#3H~!#3H6!}z~!}z>g!}z&Q!}z6J!}z+:!}z%!#FO$fMfIf!{Y$N!}B0M!}z4M!}z+PO1fAf=!}z8M!}z&;!}z8;!}z2!#6<+!}z7Y!}zCMp!~#'Jp!#4D'p!#_d4!#@B%!}zKQ!}z-L!}z%!~d$DfY!}z7BO2Q38!#=s+9!}W5BO!#=v1YQ3:!}T0U!}T/!}G~!}G$!s3't!}TJ!xH&!}T%Q!}T=Q!}T>Q!}T$p!#d5'!}Y2!}W~!}W6!#=q/!#8D7!#x96fjfufi!u4&!#kt8]!$__%{!#=w%!s}$FO2fxOWf\!#=w~!~r;i!~r&S!~r6L!~r+<!~r%Kp+01JfOfKf!|V$P!~:0O!~r4O!~r+RO1fCf?!~r8O!~r&=!~r8=!~r2!w3,!~r7[!~rCOp+01Np!~w0!#Tj+!#Ir1M!~rLS!~r-N!~r%Cp+01Ff[!~r7DO2S3>!s8/CO!#=n=!sC%!s=4DO2O2S3?!#3@-[Q3<!#3@/W!#3@-!~~v!s3'u!s3/v!#3@I[p!xn$!#3@$S!#3@<S!#3@=S!#3@'!#eT0!#3J/!#3F~!#3F-!}r~!}r5j!}r&T!}r6M!}r+@!}r%!#FO$fPfLf!{Q$Q!}:0P!}r4P!}r+SO1fDf@f<!}r6P!}r&A!}r8A!}r2!#6%+!}r7\!}rCPp!}w'Mp!#4<'p!#_c4!#@>%!}rKT!}r-O!}r%!~\$Gf\!}r7EO2Q3>!#=f+?!}O5EO!#=f1\Q3@!}L0X!}L/!}?~!}?$!s3'w!}LJ\!w3$!}L&T!}L=T!}L>T!}L+!#d4,p!}Q5!}O~!}O-!#=g/!yI8!#w}8fyfm!u:2!#kt9a!#}S$!uX$!#=s%!t1$JO2f|OWf`!#=sv!~v:l!~v&V!~v6O!~v+B!~v%Np+01MfRfNf!v7$S!~>0R!~v4R!~v+UO1!$&b$!~v6R!~v&C!~v8C!~v2!#A}+!~v7^!~vCRp+01Qp!~{0!#Tn+!#Ir1P!~vLV!~v-Q!~v%!yB$If^!~v7GO2S3D!s8/FO!#=j=!sC%!s=4GO2O2S3E!#3D-^Q3B!#3D/Z!#3D-!#3&u!s3'x!s3/y!#3DI^p!xn$!#3D$V!#3D<V!#3D=V!#3D'!#e_6!#3N2!#3J~2:!#=kq!}j:m!}j&W!}j6P!}j+F!}j%!#FC$fSfOf!{I$T!}20S!}j4S!}j+VO1!$&N$f;!}j4S!}j&G!}j8G!}j2!#5z+!}j7_!}jC!xU$!}o$Pp!#44'p!#__4!#@:%!}jKW!}j-R!}j%!~T$Jf_!}j7HO2Q3D!#=b+!}^6HO!#=b1_Q3F!}D0[!}D/!}7~!}7$!s3'z!}DJ_!w3$!}D&W!}D=W!}D>W!}D+!#Rj1!}I;!}G~12:!#=c/!yO2!#=r$!#m=8f}fqp!#[I0!#kn9e!uS1!$HQ$!#=l%!t:$N!}>%AOWfd!#=om!~z:o!~z&Y!~z6R!~z+H!tb%Qp+01PfUfQ!$]n$V!~B0U!~z4U!~z+XO1!$&a$f=!~z4U!~z&I!~z8I!~z2!#Az+!~z7a!~zCUp+01!zo$!#3#+!#Tf+!#Ir1S!~zLY!~z-T!~z%Ip+01Lfa!~z7JO2S3J!s8/IO!#=f=!sC%!s=4JO2O2S3K!#3H-aQ3H!#3H/]!#3H-!#3-u!s3'{!s3/|!#3HIap!xn$!#3H$Y!#3H<Y!#3H=Y!#3H'!#e[6!#3R;!#3Nz!}b~p!}b&Z!}b6S!}b+L!}b%!#F7$fVfRf!{A$W!}&0V!}b4V!}b+YO1!$&M$f>f:!}b2V!}b&M!}b8M!}b2!#L`+!}b7b!}bCVp!}g'!xW$!#4+$p!#_O4!#@6%!}bKZ!}b-U!}b%!~L$Mfb!}b7KO2Q3J!#=^+K!}?5KO!#=^1bQ3L!}<0^!}</!}/~!}/$!s3'}!}<Jb!w3$!}<&Z!}<=Z!}<>Z!}<+!#cx1!}AD!}?y!#=_/!#O'+!#D?1!#`_8fv!ts$fup!#[P0!#k_9ip+!$H;3H!#=h%!tC$R!$?0%OWfh!#=hd!~{:r!~{&\!~{6U!~{+!#?C%!xX$SfXfT!$]K$Y!~C0X!~{4X!~{+[O1!$&Z$f@f<!~{2X!~{&O!~{8O!~{2!#At+!~{7d!~{C!z&$Wp!#3$/!xV<V!~{L\!~{-W!~{%Lp+01Ofd!~{7MO2S3P!s8/LO!#=_=!sC%!s=4MO2O2S3Q!#3I-dQ3N!#3I/`!#3I-!#3/u!s3'~!s3-p+01@!#3LIdp!xq$!#3L$\!#3L<\!#3L=\!#3L'!#eW6!#3VA!#3Or!}Zus!}Z&]!}Z6V!}Z+!#35%!#F$$fYfUf!{9$Z!|z0Y!}Z4Y!}Z+\O1!$&:$!#H=$!s^3!}Z$S!}Z8S!}Z2!#LR+!}Z7e!}ZC!~t%p!#=a&!#3|$p!#_<4!#@/%!}ZK]!}Z-X!}Z%!~D$Pfe!}Z7NO2Q3P!#=W+Q!}75NO!#=W1eQ3R!}40a!}4/!}#~!}#'!s6-A!}7Jep!#Gk$!uH$]!}7=]!}7>]!}7+!#ck1!}<G!}7q!#=X/!#D9+!uT$!yV,!#`RF!u#$fyp!#OQ0!#k\9mp!#f[4L!#=d%!tO$V!$42%OWfl!#=d[!#3#9u!#3#%_!#3#5X!#3#'T!tP%W!t\$f[fW!$]-$\!~G0[!#3#3[!#3#'^O1!$&G$!#`<$!s^3~O2S3U!#3#7U!#3#1!#XW+!#3#6g!#3#B[p+01!vy$!#3++!xT,!#Il1Y!#3#K_!#3#,Z!#3#$!xg$Rfg!#3#6PO2S3V!s8/OO!#=[=!sC%!s=4PO2O2S3W!#3M-gQ3T!#3M/c!#3M-!#33{!s6-B!s62C!#3SIgp!xz$!#3S$_!#3S<_!#3S=_!#3S'!#eY6!#3]A!#3Sj!}Rlv!}R&`!}R6Y!}R+X!}R%!#Et$f\fXf!#75%!|r/\!}R4\!}R+_O1!$&#$!#H1$!s^3!}R$YO2f8!}R4Y!}R2!#L>+!}R7h!}RC\p!}W'!tJ$!#3t$p!#7,9Z!}RL`!}R-[!}R%!~<$Sfh!}R7QO2Q3V!#=S+W!}/5QO!#=S1hQ3X!}+0d!}+/!|w~!|w4!s6-D!}/Jhp!#Ge$!uQ$`!}/=`!}/>`!}/+!#ca1!}4G!}/i!#=T/Zp!#D;4Up!#V&Up+01J!$]B$!#Dv,!#kY9qp!#[q4P!#=`%!te%!}b%MOWfp!#=`R!#3'9x!#3'%b!#3'5[!#3''!tG&!tX%f^fZ!$\u$_!~K0^!#3'3^!#3''aO1!$&4$!#`5$!s^3~O2S3[O2f:!#3'3[!#3'1!#XG+!#3'6j!#3'B^p+01]p!#30/!#TH+!#Il1\!#3'Kb!#3',]!#3'$!xY$Ufj!#3'6SO2S3\!s8/RO!#=W=!sC%!s=4SO2O2S3]!#3Q-jQ3Z!#3Q/f!#3Q-!#37~!#37$!s6-E!s62F!#3WIjp!y'$!#3W$b!#3W<b!#3W=b!#3W'!#e[6!#3aA!#3Wb!}Jcy!}J&c!}J6\!}J+^!}J%!#Eh$f_f[f!{%$`!|j0_!}J4_!}J+bO1!$%l$!#G}$!s^3!}J$_O2f;!}J4_!}J07!#bm,!}J7k!}JC_p!}O'\p!#6{4!#^q+!#@#%!}JKc!}J-^!}J%!s>$Vfk!}J7TO2Q3\!#=O+]!}#5TO!#=O1kQ3^!||0g!||/!|o~!|o=!s6-G!}#Jkp!#GY$!uZ$c!}#=c!}#>c!}#+!tI$!}+Q!}#a!#=P/!#8-+!yb2!#ICPp!#=d&!u0$Bp!#D~4!#kP:!#kK$!#>'+!u{$T!#=\%!tg$!}o&QOWft!#=\I!#3/9{!#3/%e!#3/5^!#3/'`!t>%!v3%faf]!$\R$b!~O0a!#3/3a!#3/'dO1!$%y$!#`1$!s^3~O2S3aO2f=!#3/3a!#3//9p!vV3!#356m!#35Bap+01`p!#3:/!#TF+!#Ir1_!#35Ke!#35,`!#35$!xW$Xfm!#356VO2S3b!s8/UO!#=Y=!sC%!s=4VO2O2S3c!#3[-mQ3`!#3[/i!#3[,p!#3>~!#3>-!s6-H!s62I!#3^Imp!y7$!#3^$e!#3^<e!#3^=e!#3^'!#Bu+!#3hK!#3^Z!}EZ|!}E&f!}E6_!}E+d!}E%!#4W$fbf^f!zv$c!|e0b!}E4b!}E+eO1!$%\$!#Gt$!s^3!}E$eO2f>!}E4e!}E0:p!#b^56!}H6n!}HCbp!}M'_p!#6}/!#^m1!#@/%!}HKf!}H-a!}H%!~2$Yfn!}H7WO2Q3b!#=W+c!|}5WO!#=W1nQ3d!|z0j!|z2!|j~!|j=!s6-J!|zJnp!#GS$!u]$f!|z=f!|z>f!|z+!#cY1!}#G!|zY!#=R/!y],!#8++]p!#I:Xp!u,'Fp!#8m4!#kJF!#kE$!#O|1X!#=^%!ts$b!#uM%OWfx!#=^@!#369~!#36%h!#365a!#36'f!t5%!v1$_fdf`!$\A$e!~V0d!#363d!#36'gO1!$%o$!#`3$!s^3~O2S3gO2f@!#363g!#36/<p!vT<8!#3<5p!#3<Bdp+01cp!#3A/!#CE;b!#3<Kh!#3<,c!#3<$!{:$[fp!#3<6YO2S3h!s8/XO!#=^=!sC%!s=4YO2O2S3i!#3b-pQ3f!#3b/l!#3b1!#3B~!#3B'!s6-K!s62L!#3bIpp!y@$!#3b$h!#3b<h!#3b=h!#3b'!#en6!#3lA!#3bR!}=Pp+01@!}@&i!}@6b!}@+j!}@%!#4P$fefaf!zh$f!|`0e!}@4e!}@+hO1!$%U$!#Gq$!s^3!}@$kO2fA!}@4k!}@0=p!#4s:f9f5!}@4q!}@Cep!}E'bp!#3q'p!#^l4!#@7%!}@Ki!}@-d!}@%!ua$\fq!}@7ZO2Q3h!#=V+i!|u5ZO!#=V1qQ3j!|r0m!|r2!|b~!|b=!s6-M!|rJqp!#GJ$!u]$i!|r=i!|r>i!|r+!|wV!|rQ!#=N/fp!yZ5ap!#?,Xp!u&'Jp!zC5!#kDR!#k?$!#E[1\!#=Z%!u#$!#<K%YOWf|!#=Z7!#3:<B!#3:%k!#3:5d!#3:'l!t/%cp+01bfgfc!$\3$h!~Z0g!#3:3g!#3:'jO1!$%h$!#`8$!s^3~O2S3mO2fC!#3:3m!#3:/?p!vU;f;f7!#3:3s!#3:Bgp!xh'!xc2!#3D+!#=^+e!#3:Kk!#3:,f!#3:$!x-$^fs!#3:6\O2S3n!s8/[O!#=T=!sC%!s=4\O2O2S3o!#3`-sQ3l!#3`/o!#3`1!#3@~!#3@'!s6-N!s62O!#3`Isp!y@$!#3`$k!#3`<k!#3`=k!#3`'!#es6!#3jA!#3`J!}/KC!}/&l!}/6e!}/+p!}/%!#E;$fhfdf!zW$i!|O0h!}/4h!}/+kO1!$%E$!#G_$!s^3!}/$qO2fD!}/4q!}/0!|<$!#4c7f<f8f4!}/2t!}/Chp!}4'ep!#3`'p!#MP9f!}/Ll!}/-g!}/%!}q$_ft!}/7]O2Q3n!#=C+o!|d5]O!#=C1tQ3p!|a0p!|a2!|Q~!|Q=!s6-P!|aJtp!#G/$!u]$l!|a=l!|a>l!|a+!#QS1!|fG!|aI!#=;/jp+01ip!yW'!#=J+!~'Qp!#=O&!u#$Np!z@5!#k/YBp!#rh4`!#=A%!u,$!#HL%]O!tu$A!#=D-!#32<E!#32%n!#325g!#32'r!t%%!v2%fjff!$[h$k!~R0j!#323j!#32'mO1!$%L$!#_}$!s^3~O2S3sO2fF!#323s!#32/!u{$!vP8f>f:f6!#321v!#32B!xc,!#37+!#S}+!#Ic1h!#32Kn!#32,i!#32$!w{$afv!#326_O2S3t!s8/^O!#=;=!sC%!s=4_O2O2S3u!#3X-vQ3r!#3X/r!#3X1!#38~!#38'!s6-Q!s62R!#3XIvp!y@$!#3X$n!#3X<n!#3X=n!#3X'!#eW6!~EB!#3XB!|vBF!|v&o!|v6h!|v+v!|v%!#Di$fkfgf!zF$l!|>0k!|v4k!|v+nO1!$$x$!#G5$!s^3!|v$wO2fG!|v4w!|v0Cp!#4M:f?!#G5$!|v0w!|vCkp!|{'!#6[1!#]z1!#?i%!|vKo!|v-j!|v%!}`$bfw!|v7`O2Q3t!#=&+u!|S5`O!#=&1wQ3v!|P0s!|P2!|@~!|@=!s6-S!|PJwp!#F]$!u]$o!|P=o!|P>o!|P+!#bf1!|UG!|PA!#<z/np+01mp+01lp!#7L/!}oVp!t|'!vL$!#NT+!z=$!#jWYFp!#8q4d!#<z%!u,$n!#^H%!#<z$E!#<z$!~y:H!~y&q!~y6j!~y+x!sx%!#@/$fmfi!$Z|$n!~A0m!~y4m!~y'20O1!$$j$!#_F$!s^3!~y$yO2fI!~y4y!~y0Ep!vB;!%'R%5!~y0y!~yC!xU2!#I4+!wl,!w0,k!~yK21!~y-l!~y%ap+01dfy!~y7bO2S3z!s8/aO!#<q=!sC%!s=4bO2O2S3{!#3G-yQ3x!#3G/u!#3G1!#3#~!#3#'!s6-T!s62U!#3GIyp!y@$2T!v}$!#3G;21!#3G<!w\$!}b%!#dr6!~7B!#3G:!|e9I!|e&r!|e6k!|e+|!|e%!#3h$fnfjf!z5$o!|,0n!|e4n!|e+1O1!$$2$!#FZ$!s^3!|e$}O2fJ!|e4}!|e0Fp!#4-:!%&U%6OOf2!|e+z!|eC!#6A+kp!#LG/!#]-1!#?G%!|eK2!|e-m!|e%!}O$efz!|e7cO2Q3z!#<`+{!|B5cO!#<`1zQ3|!|?0v!|?2!|/~!|/=!s6-V!|?Jzp!#F&$!|?$2!|?=2!|?>2!|?+!#ar1!|DG!|?9!#<X-22!{&$p+020p!yL0!t=Vp!x{'Vp!#Cy/!z:$!#iaYJp!zq5h!#<X$!u,%2!}w%e!#<X$I!#<X$!~h1K!~h&t!~h6m!~h+~!so%lp+01kfpflfh!#5?$!~0-20!~h320!~h+3O1!$#d$!#^R$!s^3~O2S40O2fL!~h340!~h0Hp!v4;!%&B&OOf4!~h+|!~hB!xG%op!~m0!#X;;n!~hL4!~h-o!~h%!wd$gf|!~h7eO2S41!s8/dO!#<O=!sC%!s=4eO2O2S4!#36/|Q3~!#36/x!#361!~n~!~n,!s6-W!s62X!#36I!#C,$!#36%4!#36<4!#36=4!#36'!#c~6!~%B!#362!|T0L!|T&u!|T6n!|T'43!|T%!#C[$fqfmfi!}\$!{t01!|T41!|T+4O1!#~x$!#F#$!s^3!|T$4O2fM!|T44!|T0!u&$!#3g7!%%<&OOf5Q2;f1Q2<f}!|T61!|T/!#5z1!#3,$p!#\14!#>}%!|TK5!|T,20!|T%!}>$hf}!|T7fO2Q41!|E+4!|16fO!#<>1}Q43!|-0y!|-2!{v~!{v=!s6-Y!|-J}!xr%!|-%5!|-=5!|->5!|-+!#`u1!|3G!|-1!#<6/6!t'$!{#$p!#<E-!#b17!t:F!y]$!}L$op!#=-/!#RLE!xC%p!{a5!#Y|1l!#<6%!u,$!&@[%i!#<6$M!#<6$!~Z'N!~Z&w!~Z5!#;G$xO!#<v%!t|%fsfofk!v+$!}w03!~W43!~W+6O1!#~=$!#]U$!s^3!~W$5O2fO!~W4!&M30K!u~<!%$l&OOf7Q2;f3Q2<p+01@!~Z/g01HnS46Q!#J_'x!uk61!#5G'7!un$!#<S%ftfpfl!vr$!u604!un44!un+7O1!#v|$!#>w$!s^3!un$8O2fP!un48!un0Lp!xs;!$y0&OOf8Q2;f4!un&A!un,!ud$JQ2?f5!#5K-!{72!#?0+!#J|1j!wk%!#5KJ9!#5K,4!#5K$ip!#6S&B!#5N6jO2!s5/iO2S49!#>|<iO2O2S4:!s@5j!#5t1!t@$!xI02!xI&!#61/}!#611!#5Ig!s6-Z!s62[!s62\!s62]!#61Hp!#s>%25!#64%9!#64<9!#64=9!#64'!#Z=6!#54A!#64-S4;!#671:!t-$p+028p!#6F-!#Qh7!t=F!$oC$!zN$p!#7//!#aqY!w5$!{Z,!~;$0!#67%!u,$!&Dp%mOWS4<f1O3!+`d$i2E2mspB012E!|i&4!|i/4!tq+1p!|d5!#c}022!|iL8!|i-3!|i%!vb$!}]$A!|i+49!|]/!+NA&!|Z8!sC%4:!|C2AQ47!|10|!|12!#>dw!|AS!|1IA!wW$!|1&8!|1=8!|1>8!|1+!|+Qp!~+$!#??0!#70+4!&+;&4<!#:+%z!#:+53!#<q-!{Y&fvfrfnp+027!#9I/6!#:%36!#:%'9O1!#}s$!#]f$!s^3~O2S4=O2fR!#:%3!&@F0Np!|[;!%$-&OOf:Q2;f6!#:%%!+Ga/f0Q2?f7!|</!~z$7p!#:1&!~91!#Wa126!|<L<!|<-7!|<%!}0$!}D$E!#:#6mO2S4!&@Z/l!|K?!sC%!s=4m!#5b$?!|b2E!xD05!#:#5p!}|$2!|7u!s6-]!s62^!s62_!s62`!|wME!x:$!|w&<!|w=<!|w><!|w+!#Wp6!}3B!|w/!yt,!#9u14!yy5!#7F+27!ytL=!yt-8!yt%!z^$!zm$F!yt7nO2Q4!&<\+4!&<\5nO!#@O4F!yN06!yN:B!yN2!y>~!y>=!s6-a!yNMF!wl$!yN&=!yN==!yN>=!yN+!#Tj6!ySB!yN,!#@K/!w6$=p+02<p!#@Z-!#=[,!t6P!$h3$p!#5B&!#AC+!#edYVp!{000p!#;-$Z!u,+>!#9%$1O!+'p&~!#9U57!#9U/!tc%fzfvfrp+02!%OS/2:!#9U3:!#9U'=O1!#pp$!#9W$!s^3~O2S4@O2fV!#9U3@!#9U/R!ue<!$qi&OOf>Q2;f:!#9U%G!#9U2!~U$;p!wz'!#EQ0!#Bz1!vU%9!~UL?!~U-:!~U%op!wI&1H!~U621O2S4A!s8/0!#9K=!sC&!s=41!#9K$B!~{2I!x:09!~{:E!~{2!~Kx!s6-b!s62c!s62d!~{MIp!#9C$!u{$@!~{=@!~{>@!~{+!#HW6!}zB!~{-!xI42O2Q4A!#7x+B!w~52!#7x5J!w{0:!w{:F!w{2!wk~!wk=!s6-e!w{MJp!#7p$!ux$!+2E<2!+2E=2A!w{'!#W?7!x$B!w{'!#7v/B!s}$!y#$p!#8,/1!t4X!~Q%fp!#3r/9p!#aL\Zp!#8i/!#?@$!#7v%!u,$!&LU$25!#7v&p!$T}$!#7y3;!#7y/!tf%f~fzfvp+02!%?Q/2>!#7y3>!#7y'AO1fr!#7{+!s^3~O2S4CO2fZ!#7y3!&M+0V!uh<!%&f&OOfBQ2;f>!#7y%K!#7y1!},14O!#[v-!t3%!#6M:4!#6M85!#6M$D!}P2M!vf0=!}P:I!}P2!|xx!s6-f!s62g!s62h!}PMMp!#6E$!u{$!'}k<2!'}k=2D!}P+!#Nh6!|QB!}P+!#61%D!wb56!#615N!w_0>!w_:J!w_2!wO~!wO=!s6-i!w_MNp!#6%$!ux$!'w_<2!'w_=2E!w_+4!wdU!w_%!#6//F!s{$p+02Dp!#6>/5!t2X26p!#gt&?p!#7#-!#aDZ^p!#Cn4<!#6/%!u,$!&Pr$29!#6/-!'v05!'m'$!#6/'!tf,Cf~fzp+02C!#5R/B!#623B!#62'EO!#Z;%!#64$!s^3~O2S4EO2f^!#623E!#62/Z!uk<!$Xu&OOfFQ2;fB!#62%O!#G,2!#5d57!#5d88!}$6Q!v@0A!}$:M!}$2!|Px!s6-j!s62k!s62l!}$MQp!#5Y$!ux$!'j]<2!'j]=2H!}$+!#O90!|'H!}$&!w;/R!w;0B!w;:N!w;2!w'~!w'=!s6-m!w;MRp!#55$!w;$I!w;=I!w;>I!w;+8!w@UO?O!$|m/2J!sy$p+02Hp!#5J/9!t0X2:p!#\:&Cp!#63-!#V4Zbp!#6-/<p!#=W$Zp!u,'J!#4d$=!#5;-!'bR52C!#5;/!tf,Gp!#5@$p+02!${g/2!'mU32!'mU'2IO1!#U|$!#5@$!s^3~O2S4FO2fb!#5>3F!#5>/^!un<!$G[&OOfJQ2;fF!#5>%S!#5>2!yr'T!ue0D!|K:P!|K2!|'~!|',!s6-n!s62o!|KMUp!#4X$!|K$L!|K=L!|K>L!|K+!#K{0!{PHO?O4p,5Hlawsg01ILQ2>!,Wu%!t8&Cl!,Qo%!,PT$p,5framep,6clientO8!,Bl$Jd!sa83envO5S4G!sL%L?!sL@H!sL%MV!tR@O5S4I!sP%O3!ss:4S4J!sI%PK!uJKO7S4K!s[%Qh!s[CO6S4L!sS%S@!uK@M!sL%TW!sL<!tO+6S4N!sT%V6!,\D&Cl!sE+3S4O!sE%WT!sE9P!sE%Y3!sE9Q!sE%ZQ!sE9R!sE%\0!vMB!xi'6S4Sg01]N!uPD!sZ,7S4TO2S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_O2S4`!#89/Op+02Np+02Mp+02Kp!#8M&!#Cx'!#6]$!|$K?p!|,'Hp+02Gp!#96&!#M%Pp!#VT/Dp!#91&Ap!#;r$Zp!u,'O!#7b%!#89-!'Q<52H!#89/!tf+!$MP$Hp!$y0%2L!#7\/K!#8<3K!#8<'NO1p+01@f{fw!$7e$!sa3~O2S4aO2fg!#8?3!%be0c!ut<!$8'&OOfOQ2;fK!#8?%X!#8?14GQ4`Q1JQ4HQ4_!xP0Sp+02Rp+02Qp!x_0!#[B1!#KF0!xd=!wN$!xi$Lp!yH0!#CpPp!#Lu/!yC,Ep!#A<$!xP$!u,$S!wy%F!xP/!'5&52L!xP0!tf+!$:j$!xU+2!$Pv0!'?|32!'?|'2R!xP%Dp!xU/!sd3!xS$bO2fk!xS4!,0%0g!uw<!$=Z&OOfSQ2;fO!xS&\!xS3!xJ$1JQ4IQ4^!xS0Wp+02Vp+02Up!xb0!#Qf1!#B^0!xg=!wQ$!xl$Pp!yK0!#;cPp!#D5/!yF,Ip+02M!xS&!u,$W!w|%J!xS/X!xS6P!xS0!tf+!$&Q$!xX+2!$>T0!&{y32!&{y'2V!xS%H!xX3!sg3!xV$cO2fo!xV4c!xV0!{6$!uz8!$C4&OOfWQ2;fS!xV&`!xV3!xM$1JQ4JQ4]!xV0[p+0!vT%!xe2!#I%1!#6v+!xjA!wT$!xo$Tp!yN0!#8MY!un$!yI,Mp+02Q!xV&!s'$[!x#%N!xV/!&^n52T!xV0!tf+!#nq$!x[+2X!wm0W!xV4W!xV+Z!xV%L!x[6!sj3!xY$dO2fs!xY4d!xY0!{<$!u}8!%#q$f_OOf[Q2;fW!xY&d!xY3!xP$1JQ4KQ4\!xY0_p+02^p+02]p!xh0!#=D+!#7#1!xmA!wW$!xr$Xp!yQ0!#8VY!un$!yL,Qp+02U!xY&!u,$_!x&%R!xY/!&C@52X!xY0!tf+!#j2$!x^+2!&Mr/2!&Mr32!&Mr'2^!xY%P!x^9!sm3!x\$eO2fw!x\4!%n\0sp!v$;fo!x^%OOf_Q2;f[!x\&h!x\3!xS$1JQ4LQ4[!x\0cp+02bp+02ap!xk0!#=P+!#701!xpA!wZ$!xu$\p!yT0!#8_Y!un$!yO,Up+02Y!x\&!u,$c!x,%V!x\/d!x\6\!x\0!tf+!#`\$!xa+2!&2S/2!&2S32!&2S'2b!x\%T!xa<!sp3!x_$fO2f{!x_4!,;J0wp!v';!#Cv$fgOOfcQ2;f_!x_&l!x_3!xV$1JQ4MQ4Z!x_0gp+02fp+02ep!xn0!#=\+!#791!xsA!w]$!xx$`p!yW0!#8hY!un$!yR,!u&$]!x_&!u,$g!x0%Z!x_/!%mN52`!x_0!tf+!#W}$!xd+2d!wm0c!x_4c!x_+f!x_%X!xd<!sp3!x_$!t}%1!%mi34!%mi0{p!v-;!#I\&OOfgQ2;fc!xb%20!xb3!xY$1JQ4NQ4Y!xb0kp+02jp+02ip!xq0!#=h+!#7B1!xvA!w`$!x{$dp!yZ0!#8qY!un$!yU,]p+02a!xb&!u,$k!x3%^!xb/!%RS52d!xb0!tf+!#LC$!xg+2!%\b/2!%\b32!%\b'2j!xb%\!xg<!sp3!xb$h!xb%!%Rn34!,:y/!y,$p!v1;!#In&OOfkQ2;fg!xe&4!xe3!x\$1JQ4OQ4X!xe0op+02np+02mp!xt0!#=t+!#7K1!xyA!wc$!x~$hp!y]0!#8zY!un$!yX,ap+02e!xe&!u,$o!x6%b!xe-20!xe6h!xe0!tf+!#LU$!xj+2!%B</2!%B<32!%B<'2n!xe%`!xj<!sp3!xe$i!xB%H!xe4i!xe3!xQ$!v1;!#J$&OOfoQ2;fk!xh&8!xh3!x_$1JQ4PQ4W!xh/33p+032p+031p!xw0!#>$+!#7T1!x|A!wf$!y%$lp!y`0!#9'Y!uq$!y[,ep+02i!xh%!u,%!$tL$2f!xh/4!xh6l!xh0!tf,0!xm030!wv0o!xh4o!xh'32!xh%d!xm<!sp3!xh$!%T@%!$~o4j!xh3!xT$!v1;!#J:,OOfsQ2;fo!xk&<!xk3!xb$1JQ4QQ4V!xk07p+036p+035!xz0!#>4,!#7]1!y#A!wi$[!ve$p!yc0!#94Y!ut$!y^,ip+02m!xk&!u,$!$kp%j!xk/8!xk53!$o7/!tf-4p!xp/34!wy/3!$o@33!$o@'36!xk%h!xp<!sp3!xk$!#:;$1!$le4k!xk3L!v1?!#JL0OOfwQ2;fs!xn&@!xn3!xe$1JQ4RQ4U!xn0;p+03:p+039p!x}/!#>@,!#7f1!y&A!wl$_!vh$p!yf0!#9=YSp!ya0mp+031!xn&!u,$;!x?%n!xn/<!xn64!xn/!tf-8p!xs/3!'3p/37!xn47!xn+:!xn%l!xs<!sp3!xn$!%u/%T!xn4l!xn3P!v1?!#J^3OOf{Q2;fw!xq&D!xq3!xh$1JQ4SQ4T!xq0?p+03!uS$=p!y$/!#>L,!#7o1!y,A!wo$c!vk$p!yi0!#9FYWp!yd01p+035!xq&!u,$?!xB%2!xq/@!xq68!xq0!tf,!#;w$p!xv&3!&pZ/3;!xq4;!xq+>O!#^w+!xv8!sp3!xq$m!xN%X!xq4m!xq3T!v1?!#Jp3O!~w$@Q2;f{!xt&H!xt3SQ4Tg01^n!uB/JQ1KQ1X!vG,;O2S4nO2Q1UQ4ng01_aQ1>O1O!#~7&!xH-5p!yO'<p!#3Q-2RO8g01`JS4o!#{M$!sQ%9!t5,<O2O4!tM+!sd$!t],!sK'=O!-Nk-=O1S4pO2S4qO2Q11!sT%!u&$f0!u#$f0!sb,>O2S4r!x+%Jg01aZS4sQ1VQ1Eg01b3S4t!ti&8g01c0S4uf1O1O3Q1l!-SL$4vO3O1Q1pQ1D!s%$!sb&d=S4w!sb&9Q4uf2O1O3g01eKS4xQ1Df0O2S4yO3i2F1bpB012F!xE$!$sM%G1apB112GO!$<i/3Ep+03Dp+03Cp+03Ap+03@p!#6M3!{l%!#<Q1!}a6!w:$!}f$!~@-!y1$!#7|O!}a1!#8~2;!}C&!u,$E!|l%8!}C/F!{N,4r!}9-!t\,Bp!#Wg&!t&$!&Mt/3!,?k33!,?k'3D!}9%!}~$!|B$np!#tP&fp+!&Ye13!,?}%4z!|n%!$<z4z!}93Z!v#?!$ot$Rp!%0X&J!}9%FQ2;p+01!$=7%2N!$LC4!{U%<!{U5@O2Q!{B4>!{B6AO2S4!v5&JQ!{='Q!{8+;Q!{3+!{'8Q!z~+<!z~+Q4yO3!zj3!ze+!$yZ%{!tn5?!tn6BO2S4|!tn=<!tnL=!tnG!|S0Ip+03Hp+03Gp!|b0!#:/0!#4?$!|gE!#4~$mp+03Bp!}K/!#;^P!|g1!#<`2?!|S&!u,$I!|-%<!|S/!+~U,4|!|S-!t\,Fp!|X/3F!{a0E!|S4E!|S+H!|S%:p!|X;!sp3!|S$!+tp%!$874}!|S3^!v#?!$fr$!|X-!|S%J!|S&!$8L%2R!|S6!z&'C!|C7B!zS6!+-S,!zP5?!zPL@!zPGf|!$h_$!zG3Cp!y^4!xz-FQ!$h_I3L!$h_+3GO!{#$<p!#CU%2!+jA$!$0k%!t>'!y;$!'QYK3!+kD,3HO3S4!$m\53!+o-'5!+o-$!#:Z%O7!tM$!$24%!ug5!ts$V!ug&SQ1`O1S51!s\$g01emS52!-M&$gDS5!uR$!~2%!t2%!sd%O4!sT%haS54!w`%2!'1x$g01j3S55!$LV&!vy$2V!%I9$!#?u&!tM%CQ50!#?k%_Q1AQ1Ag00X^S56Q1`Q2B!v=$1!$5/%Q1c!vS+f0!y9%d!s814S57!$Mx,3>O2S58O3i2H2pn!y@$HQ4~!tY$g01kDS59Q1`p,7cl_liv!vK%O1!sj/=O2S5:!u4%59!-ha$g01k]S5;O2S5<p,9cl_!w2$s!sf&g01l<S5=!sk1>!%L4%!$P0&5:O2g01mSS5!$z3%!tW4O!$PE$AQ4!+eX,1VQ13Q5<O1S5@Q5>Q!t7->!-g@$!sK%1g01mjS5A!tV/Q!s5-!sT$g01o>S5!zP&!w3'58Q5:p+03GQ4~O!$[c%!s$3!#8F/Np+03Mp+03Lp+03Jp!yN'!#Ev+!#RN1!#8_@!{H$!z0$!}u$Fp!}z'!#B\I!#8_6!~^-!{p$!'w:%!u,%!'^u$3A!#8F-O!}+6!+n<&!sU%!tf+!#^i$Gp!#jD%3!%~$/3!+nB33!+nB'3M!#8P$!|g$;p!#|#&3p!$2+&k!sp3~O2S5C!#8,$!$8H35C!#8P2c!v1?!$X-$[p!$x?&S!#8P$O!#8P%!$8]%2W!#8P0!#53+D!vp'2X!#53KO!#53,JO3!w&6H!w&6!#5,3!#H}1!tS$!#?i$Q!#4}%Q52Q2>Q!#4s$!zU$K!sx%!sR%!#4&$!#4n'Y!|n%!#4i,@!s=%!#4i0!t1$!%+N/3!+hO&!#4{0Q!#4v$!#4B0AO2S5D!#:V%!+r%K3!+f6,3KO3S5E!#4A+!#3>1E!#4o0@O2S5F!sT+!#4_4EO1!#3I-!sV$G!#4Z2FO2Q!#4U8E!#4U,5E!#4U/5@Q5G!t&/!us$H!#4P,!#4<-@!#4K0!sR$IO3Q!#4I3DQ5!y$$JQ5E!#4I;!yA1!#3D+!yF+!~X%J!yA8!#4u$!yA%!sR%!yA2Z!yA4A!s=%!yA1!t1$G!yA0J!yAMBO2S5J!yAT!+aU,3LO3S5K!yA<FO1Q5D!y2>!sG$H!x{3D!x{<F!x{/K!x{4H!x{/B!#:J/Q5I!xl/!sC%!xi4JQ5!x/$KQ5K!xi9!#:2/R!v-$p+03Pp!#:A/!#AC0!#TM1!#:F<Bp!#:K&Kp!#;&/!#L;I!#U|7!#:}+!uQ$!'s\%!u,%!'gM$3E!#:2-!+^h5!++M$!#6-'!tf+!#l0$!#:7'3O!#9@/N!#:23N!#:2'Q!#:2$!{c$!#:77!sp3~O2S5!+#}%!$F#35L!#:22g!v1?!$\z$!#:7,!#:2$S!#:2%!$F<%2[!#:22!~N,Hp!#>v32\p+03L!~N8!y4$O!#9c+2]!~N2]!~N4D!s=%!~N1]!wD$!w`0M!~NMEO2S5M!~NT!+V=,3OO3S5N!~N<I!#8i0DO2S5O!~]>I!#8i0!sV$P!~l3O!~l<I!~l/N!~l4P!t&/!us$Q!#8i9D!#8i0!sR$R!~~7MQ5Op!zO$5N!~~:!xi2!~|%O!#E?'2^!xi2^!xi4!yd$^!xi2^p!#Cz$!xi-N!xiMFO2S5S!xiTU!xi-PO3S5T!xi<JO1Q5M!xZ>!sG$Q!xK3M!xK<J!xK/T!xK4Q!xK/F!#891R!x</F!#898SQ5Mp+03OQ5T!x97!#87/V!v+$p+03!sy$!#8F+!#DR5!#8KFFp!#8P&!ye%p!#9/&!#L#E!#8K:!#9&,Hp+03!'n/%!u,%!'n/$3I!#87-!+NI53O!#87/!tf+!#zJ$!#8<'3!%kr/3!+Y;33!+Y;'3U!#87$!#K~'!#8<3!sp3~O2S5U!#7l$!$Q`35U!#872kp!v1>!$q7$!#8<,!#87$W!#87%!$Qu%2_!#\m1!}v/Sp!#;m+Ip+02`!}v2a!}v4H!s=%!}v1a!vn$!w20Q!}vMIO2S5V!}vTX!}v-SO3S5W!}v<M!#7a0HO2S5X!~,>M!#7a0!sV$Y!~<3X!~<<M!~</W!~<4Y!t&/!us$Z!#7a9H!#7a0!sR$[!~N7VQ5X!x:$Q5W!~N8!xC/b!xC4!xj$b!xC2bp!#A'$!xC-R!xCMJO2S5\!xCT!+I],3TO3S5]!xC<NO1Q5V!x4>!sG$Z!w}3V!w}<N!w}/]!w}4Z!w}/J!#7;1[!wn/J!#7;8\Q5Vp+03SQ5]!wk5!#79/Z!v&$p+03!xE$!#7H+!#m71!#NY5!#7M7Jp!#7R&!~Q%p!#81&!#\NY2p!#8+/Lp+03!'g`%!u,%!'f?$3M!#79-[!#795S!#79/!tf+!$+m$!#7>'3!+H&/3!+H&33!+H&'3Y!#79$!#\>0!#7>-!sp3~O2S5!'S%$23!#793^!#792op!v1>!$m<$!#7>,!#79$[!#79%!$\U%2c!#792!}P'd!}P4Lp+02e!}P2!zl$!%0G/3U!}PMMO2S5_!}PT!+=N,3WO3S5`!}P<Q!#6m0LO2S5a!}_>Q!#6m0!sV$b!}n3a!}n<Q!}n/`!}n4b!t&/!us$c!#6m9L!#6m0!sR$d!~$7_Q5ap!yU$5`!~$6!x11Mp+02f!x12fp!#?O$!x1-V!x1MNO2S5e!x1T!+7},3XO3S5f!x1<RO1Q5_!wz>!sG$c!wk3_!wk<R!wk/f!wk4c!wk/N!#6[1d!w\/N!#6[8eQ5_p+03WQ5f!wY3!#6Y/^!v$$p+03\p!#6h/!#kE+!#WF1!#6m@Np!#6r&Wp!#7Q/!#XuY6p!#7L/Pp+03!'`]%!u,%!#4Z$3Q!#6Y-!+4}5!+06$!#6Y'!tf+!$6U$!#6^'3[!#5g/Z!#6Y3Z!#6Y']!#6Y$!#Xe0!#6^-!sp3~O2S5!$\w%!+5@35g!#6Y123p!v1>!#l<%!#6^+!#6Y$_!#6Y%!$fR%2g!#6Y2!}>,!u-$h!}>2i!v:$!vV0Y!}>MQO2S5h!}>T!+'h,3[O3S5i!}><U!#6I0PO2S5j!}M>U!#6I0!sV$k!}\3j!}\<U!}\/i!}\4k!t&/!us$l!#6I9P!#6I0!sR$m!}n7hQ5jp!yE$5i!}n4!wp/!sL$W!wp0Z!wpMRO2S5n!wpTa!wp-\O3S5o!wp<VO1Q5h!wa>!sG$l!wR3h!wR<V!wR/o!wR4l!wR/R!#601m!wC/R!#608nQ5hp!~_$5o!w@1!#6-/b!u~$p+03`p!#6=/!#gA+!#U=1!#6B@Rp!#6G&[p!#6~/!#VlY:p!#6y/!uh$!'Y,%!u,%!'Y,$3U!#6--!'{053[!#6-/!tf+!$;@$!#63'3!+,Z/3!+,Z33!+,Z'3a!#6-$!#V\0!#63-!sp3~O2S5!'9>$2!'{K35p!#6-27p!v1>!#{I-p+01g!#6-$c!#6-%!$oy%2k!$GN2!|}'l!uv$!v?0\!|}MUO2S5q!|}Td!|}-_O3S5r!|}<Y!#5o0TO2S5s!}4>Y!#5o0!sV$t!}C3s!}C<Y!}C/r!}C4t!t&/!us$u!#5o9T!#5o0!sR$v!}U7qQ5!u/$^Q5r!}U2!wDCVO2S5w!wDT!'t?,3`O3S5x!wD<ZO1Q5q!w5>!sG$u!v~3q!v~<Z!v~/x!v~4u!v~/V!#5C1v!vo/V!#5C8wQ5qp!}t$5x!vl/!#5A/f!u|$p+03dp!#5P/!#dK+!#SE1!#5U@Vp!#5Z&_p!#69/!#TtY!#4U$p!#4L&Xp+03!'Pl%!u,%!'Pl$3Y!#5A-g!#5A5_!#5A/!tf+!$@-$!#5F'3!'s%/3!'s%33!'s%'3e!#5A$W!#5F;!sp3~O2S5!-Bp$2?!#5A3y!#5A2;p!v1>!$1i3!#5A$g!#5A%!$xX&o!$A~2!|Q?XO2S5z!|QTg!|Q-bO3!|N<]O1Q5z!|N>]!#4]0!t]${!|]3z!|]<]!|]-!u2K!'i>,3cO3S5|!}=4{!tb/Y!}=2A!t|/!s5/Y!}I8!w3-YO2S5}Q5z!vU$Q5|!}X046!$?n-!u18iO4S5~O1!tV$!$@N/f0!uJ$!t</ZO2S60O3i2I1A!xN$I!xz660!xk+1VQ1Bf1!vgLkO4S61!vj+fO3S6!ux$!$B88!sj8!'I@%!u12\O2O3S6!&Mi%f1!ti%Q2SQ1AO1S64!tr65~!tX+dO3S65O!0$#$BQ!sU8!t]9j!y2-eO3S66O3g020[S67!sq&1BQ13Q1Ap-0f0g008:S68g00FIS69i2J1ln10112J0002!s%$!s#$i2K1e!w/$Kg0217S6:Q62f0O6Q69g021SS6;Q63f0O2i2L2H0pB212Li2M1H!s^$Mf0O!/ml$M!x3$B!w/;!$FA,1!$FA31O3O4S6<!w5/!0'q%!#3->aO2!y>'f1!vx+!vu$f3f2O!&[KK4!'0o,3l!#3A$!sr-4f3!srN!'#|,3mO3!wr$22S6=Q!06_%!wr&Q1Bf0f5f0i2N1p!wf212N12J!wa%!tT&5f4!tTN3!tT-nO3!xB$!|Z%!s9'Q!t`&A!t`-Af0f7f1!t[E6f5!t[N!&wE&S6>p+03oO3f1!t^&Af6Q6>!w7&Af7!stF!&ne&!#9?$!s]$8!s]F6!s]+Q46!u-I7!sY&!v:$!v[$9!vz%3S6?!zQ&!zt1iO2S6@!zwCkO2S6A!zz'S6Bf;!#4QP4;!#4Q+!so%112L!s+$M!$Ud&012N!u+&8!zV%3f0Q6?!ut$B!w]$!}fH!vFF:!xN+C!~:3Q!s9$!#6G/jO2S6D!vBClO2S6E!~>0!v?O<!v?-E!v?3012J!uoh!&gc&S6F!uo5F!uo$!x|-6!w<$5O3f1i2O2H!'/&$Oi2P2H!#6C$Pf:f0O6pB212O!s8$Lf9!s8+L!#6q-2!s00!sd&0f2!&a+$012P!sf%!sZ%!uj%i2Q1x!s1$Qf3f2f1f0O4n2002!~L%!~O$14112Q!s7+!~|$!y\$0Q66!wL<61!#;y5[!#7G$!zN+JQ65O1f0g009:S6GQ1BQ66O2!u<+!#Gr&>O6!t63+03e!t/%5}!#6R$O!t6%,2AFp!#He&3p+03fQ2C!vg$!%ll$23hS6!%o;%!sG,O4g0258S6I!s@5!#BV$!sZ+4p+03g!yc&I!s;6!#L6-lp+03kp+03jp+03h!sM$p!#Yh4Xp!#i+4!#LT6\p!#LY&!#M3+cp!#[?R!#LT1!#\A1b!#L6%!u,$!$~j$3_!#L6-m!#L65e!#L6/!tf+!$Sq$ep!$,p&!'kJ/3!'kJ33!'kJ'3k!#L6$]p!$yk&Up!%,X&Mp+02I!sp3~O2S6!%z-%E!#L626J!#L62Ap!v1>!%KI$9p!%Vj&1!#L6$m!#L6%i!#L6$35!#L61!y:+6!ub%!y:17p+03j!z''6G!zo1_p!#k/&kQ2Cf?f5!zo$Q1U!$q_%k!#Iv%K!ui&kQ2CO2S6Kg027bS6L!#I_-_O2g028?S6M!w#%aQ1KQ6K!0?|B}O1S6NO1S6O!0=1-O1O1S6PO!0I6$29VS6Q!tb&!#K`,!tx'l!tx2l!tx&RQ!ts1`O2Q!tn1RQ!t3&Q!t-%!/y:&!|a-41p+040p+03op+03mp!|u'`p!#U54!|>$!|zA!#VU+!}Y$ip!}^'!}67!#e;J!#Wf+!}T$g!|a%!u,$41!|2&!|a-32!|a6j!|a0!tf+!$JM$jp!#zY&!'S-/3!'S-33!'S-'40!|a%bp!$y6&Zp!%1P&Rp+02N!sp3!|a$!%m+%!'I\36S!|a3!{-$!v1;!$|M126!|a$22!|a&n!|a&:!#Uq2!yk'n!yk2o!yk&T!yk2c!yk4T!yk2!#l/-!st&40!st&U!st2d!st4U!st140!z_45p+044p+043!zn1!#7T+!#l81!zsA!#c|$p+03np!{W0!#9'J!zs7!{R,gp!#3S$Z!u,+5!z0%h!z_/6!z_6n!z_0!tf,2!zd042!ym/4!';h3!'8C$!z_$4!z_%f!zd<!sp3!z_$!$Db$2N!z_4V!z_3J!v1?!$zY12:!z_%6!z_%22!z_&>!$xR5!t]$2!yY$!yV2f!yV3!sR%3!sR&!y`0!tu$g02:lS6!xD$A!v2$Q1[!s\&!'0z$S6Xf9g02<ES6Y!&A_63hO2O2S6Z!s@&6@O2S6[O!#7c%<lS6\Q6ZO1S6]Q6\Q6[O1S6^O2S6_g02=LS6`Q5;Q11Q2EQ6\!s]%>1S6aQ6ZQ6]Q6GQ11Q6]O2Q6[Q6^!s7'!sj$bO<p+01aO4S6cQ6_Q!tt&KQ2LO1p,5lv_ofg02>SS6dO!xl$!#:6$8O1Q6\!sH'Q!sC$1S6eO2S6fQ!tc4Q6a!s|'!se,!tW$!s4&O2S6g!su0Q6e!tz'eO2O<p,5Hlv_eO4S6hQ6fg02?lS6!+>}&6AO2S6jO1S6k!ts$X!vN$!s7$lO2S6mQ6i!t~4n!sQ'!u/$oQ!su,EO2S6pO1S6q!su-!s7$rO2S6sg007RS6tQ1NQ1]O2S6u!#5X$Q1NO2S6v!s]&1]O2!s?'^!$~1&S6w!s/'x!sN'!s\$yQ68g008VS6z!t$%!#J5%000i2R2HapB012RS6{Q!sS$!sd'!x>$|!%#7,RS6}Q!tm%4pO2S6~Q!tb+4p!tb+4q!tb+70!s/'1!t&&!tR%4p!tR,!tL&72!tL04qO2S73!tL074!tL&1SO2S75!tL,!,`c$!v0%T!tL,6!s/'7!tL01S!tL58!ur1TO2S79!tL1:f1Q6Gg009Tg00::!w%'O2Q6veS7;O1S7<Q76f4Q!s3%=Q70f7!s3&>Q6w!{#$Sg00;;S7?O1Q13Q7?O1g00RHS7@!#^?$2S7Ag00<eS7BQ11!sE$@1S7Cg00=gS7D!s;'>RS7Eg00?1S7FQ7Fg00?QS7Gg00@US7HQ11g00SJS7I!|#$8O2S7Jg00W]S7Kg00SmS7LQ11Q!s<$A@S7M!sO${O2O3S7NO4g00BJS7OO7g00BjQ!tK&Q7GO2S7Pg00CLf0f2!v8%D>S7Qg00D^S7RO2S7SQ1VQ!s9$E>f0f2O2Q7RO3dg00Ej!t9$X!#a$%7Ti2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x!#S3$V!sr$Kf0Q1Yf!'Ws&!x#$Vf0p+04CO1i2W7__arith!sh$Wi2X7__sat17!s7$Xi2Y!s7&5!s7$Yi2Z!s7&3!s7$Zi2[!s7&2!s7$[!s='\!s=&4!s7$\!se']!s=&!#Tc$]!t5'^5cstr!#RH$^i2_!s5$!#e#$_i2`4cstr!s4$`i2a6Hlv_e!sD%ai2b5Hlen!s5%bg00HnS7UQ6!0mF$:O1S7VQ!#6y%hQ6fQ6kQ6mQ6nQ6oQ6qQ6sQ6uQ6xQ6{Q6}Q6~Q71Q72Q74Q75Q77Q78Q7:Q!{/$Q!{$$Q!zy%2SQ!zq2<GS7W!x}&!zg%Q7C!y8,EQ!zS$Q7GQ!zI$Q!ys&XO2S7Xg00IUS7Y!s<&7VO2S7ZO4Q7OO7Q7PQ7T!uY$S!s+$!s2%U!~B&7VO2f!ux%WS7!wJ%X!w9%!wV%!s+$[!s2-\!sD-!wL&S7!s;%^!s+$_!s+$`!s+$a!s+$!$F7%!~o$g005BS7]Q6!tK%S7^!#3w$7^!s6$O2!#;-%6[!#8<&DO2S7_!#=x%^Q6\Q7_O1S7`O2S7a!#:n8!#<=%bQ7_Q7`!#:J%7`O2!#<C$bO4S7bQ7a!xH'!x<%!xH%!+RS43!'1D$7cO1S7d!#9i+!s7%eO2S7f!xzGg006CS7g!#?n%!/j>$S7h!up$!s}&7h!s1,!v>$i!s4']!s]&!&\h$!vL&!#6W'000f2!#5w%jQ76f5!s3&kQ70f8!s3&lQ6wp-0!yT$1!zG6QjS7m!vJ$@Q11f2O2f1Q!zY&O4S7nQ!#6G+RfS7o!zc7g00UUS7p!{#9!{>@XQ7KQ!#6b%!0t^%2S7q!{3&g02@QS7r!sh7f4O6O7S7sQ1lQ7F!|PDLQ11g02A5S7t!s7$NQ7qO3!|i'MQ1PO1S7uO2S7vO3Q7YQ!#8/&!sJ'[O2S7wO3S7x!to&O8!|~;!#6Z$i2c4__x!#c%$ci2d4__p!#6v$d!w],!|:'!#:_$yf!z:$z!}h$YQ6LQ1Yf!#9P$S7{!#8W$uO2!s<&!tb$|!%?d/V!s+$c!s+$d!#Oq$!yb+!%D8$S7}!z'&~!zI%7~!sC$f@O!#7+$Wi2e!#6~%8!s7$e!~^-!~[%!#3&A!s\-!#3,;!s+$M!#6qw!{S5Q7A!#6j+o!ziYYQ7J!xh&S80!z7J!{I%N!s^+1!yKCS8!%FK$UQ1Xf0O2S83!~q'{!xW1S84!#=:%p!#gN$!sm$W!wH-!#7|M!s+$!#7y<8g02AXS85!#_|%A!#P<&X!#P<+Q2AQ!&$l%C!#:L$86Q2SQ1DO1O3S87O4g02BkS88!sl&B!sl&!z\%5!#5@$!sv+S89Q87Q2L!#Kv&f0g02DFS8:!#M1,!s-'O2S8;!vH$!#LC%!#L=+8<!#LuIg!s96O<S8=Q!#95:7dQ!#8[H!#>WDQ!#>RV!uZ,>Q7KQ8>!#>GB8<!#>?'8?!xi-!yAm4Q2EQ5?!w~-!$1@%DQ87O2O2S8@eO8Q1VQ12Q1HO1S8Ag02E1S8B!y/+4uQ1YQ89Q6\!sj&!xY-4Q4xQ1Hg02F6S8CQ1D!sA'g02FUS8D!s9$LQ87O3O!ya$EO3Q67!vR$Y!z406!z44F!z{$!sQ$VQ8AQ!td+DQ4uf0!tV08EO3i2f1z!}s$ff0Q8Fg02G3S8GQ8FO!#}9%!sl/CQ4u!sA$!sm2!$2F$g00G`S8H!tl&!%nE$S8I!%d8%26O2S8JO2!#90/!%RM+!%d]'zO1S8KO2S8L!#>w$012fS8Mg02GTS8N!#3Z%8HQ8I!#8\$8O!#By$8OQ8LO2g02GoS8P!sF%!#C,&jQ6p!#Bz%lQ6rO2S8Q!#Br9j!sI$!#V5$lO2Q6pQ6r!s7'!s`$R!#B}$dO4S8SQ8Q!|n'!#Bq5!0WH$8TO1S8U!#Bq+!s7%!u4$W!#CW=o!sd%XO1S8Y!sd-!s7$ZO2S8[!}zZ82Q!#7+&Fp!$]2%B!#7+zQ!vD/8UQ!uj+8YQ8[Q!#HfBS8\O4g02HPS8]!xE&8LQ8\!s~B!#V:$!yc%^!#V:+8K!#V:'8L!#V:'8_!s/'`!#V:/8K!#V:38a!#V:/8LO2S8b!#V:/8c!w^Yf:!#G$$8dQ8_!#>MvxQ7Yg00V\S8e!#75,NO2S8fQ16!13@$3!#>5'g!#>mIN!s~%TP!s4$ZQ!t+%!sy&z!&mF$S8h!#EWIQ!#?/%Yf0!#DZ$8i!#]5$8jQ1UQ7{g00GC!xv%O2S8k!#?G0!{>%Ip!#s{$!t#$Wi2g!#DI%9!s7$g!zw-!{OSe!sh-!#9F<5O4Q25Q8!-H5$S8lg02I<S8m!s9%!z{C!#=1~!#=19!#Cz$!y$$26O2!#TJC!{e$26!#TJ,8n!vE-!#=1l3O6!#9''Q8l!#8>%l!xl$O2Q!#j^$Ep+048Q1[!s-$f=!#8I&pQ7c!#8I%rQ7eO2S8o!#8I9pQ6rQ8RQ7cQ7!#ga&!sX%p!#8A$eO4S8qQ8o!w~'!wr%!#7g:!#s5$S8rO1S8s!#7g,!s7$tO2S8uQ8^Q8`Q8aQ!#3;ZQ!#34G!xh@J!xh$!#JD+v!}VFKf0!#I^$w!}+/J!$1F%!#9?$!|t~!|t%Q7U!xe%7VQ!w_;8sQ!w,n!#\m%!uPfS8x!s/$!#]#FQ7]!u^'O2S8y!{i&y!#\|07cQ8!1MM$Q7eQ!#?F$z!{R9!{I%8pQ8TQ8V!{R&8V!#\i&fO4S8{Q8z!vn'!vb$!{O=!'Tb$8|O1S8}!{O-|!#I[$~!wEUgp+04F!#\b,!s6$O2Q!#\Y,p+04H!#\Q5Q7j!x'$k!x'$lQ6wf;Q7;O1Q8_!#\F;Q!#[}+!#<J;!#ZUNQ!#ZP%J!#ZP%!#Z=&!#Y|J!#Yt$!#Yl2!#YX,f1!#YM+!#YCFp+04L!yW%90!vw%9!}j$LfC!#Y8+h!#;m$2!#7y$h!zo-!#Y>Xg!sn-!#YJB!}x~!}x-!#B5W!#Y/QJ!xSJS9!xD$83Q7y!#Xr/92!#6N%p!$op%B!#6S~!#6S0O8Q!#Y#'E!#Q'$!#4'$!#Y%+87O4Q!#X^'F!sK,9!#QH,93!#XV2Q8:Q8;Q8<Q8=Q!#3f:8}Q!#37V!x\:!#V+%!vS~!vS&4Q!#Uv'!#S=-F!#Ui%93!#Ui9!#U95p+04:!vg/4!#U1:H!#U18!#U+'94Q8GQ94!#U#6GQ4u!sA$!#U#7Q8Hp+04;Q8JO2Q8MQ!#T&,!s?%!#3P$5!#:%$95Q8LO2Q8P!sC'!#:2%8XQ8r!#7j$8ZQ8tO2S96!#:288XQ8Z!#:%&ZO2Q8rQ8t!s7't!#::&hO4S97Q96!#S~<42O2O2S98O1S99!#:-+9!#\c$9:!#:i=3!sa%;O1S9<!sa-;!sa%=!zXl91Q!~D'!$L+$!~D~!~D6Q!vb/99Q!v3+9<Q9=Q!#@'BS9>O4Q8]!x]+8LQ9>!s{C!#7i~!#7iC!#R'JJQ7YQ!#QcO8jQ1Uf1Q!#Q@8!xL$d!#7j~!#7j5!#Q5$!wd%26O2S9?Q8m!s6'!wn~!wn/!#Ov%!ud~!ud&!#P0/9?!#4B%?!#P0%g02IeS9@!&4M$4<!u|$p+049p+047p+046p!$Bj/2p!$Bj&:!$c0K@!$de+4;O3p!$I8&3p+03IO>S9Ap!'u5$g02K;S9BQ9AO1Q9@!%~W'!tU-3!ts+:p+048p+047O7S9Cp!%6e%9BQ9CO1g02L!$e1$!$X@/4!$A/&>Q1MQ27O1S9DO2O4Q51O3S9Ep!%oh$g02MbS9FQ!s8&!s=%3g02O!%Kd%3!#e+$PKS9G!s8'!s=%3!'Hg;4!'e+$11Q67Q10g02Q]S9H!sP3Q1lQ!1yD+!1pS%2O1S9Ip+04EO5S9JQ1!$f%$0g02S1S9K!t>7EQ!t+6!sl%FO5O5Q!s]:f0O5O3i2i1g!~,$iQ6GQ10!sU:DQ9JO5!v,$TES9L!t@4!v-<!'cS$9JO5g02UZ!s9%!$i?&!+A~%4D!s=%2!tL=!t@4f0!ta%5O3S9MeQ9Mg00X!&=V$1f1Q1XO3S9N!s6+!to<FO4O1S9OO3S9P!#<b%9O!$pW$aQ9NQ9P!$wz%?g02W!$~W/4!0Xm$S9QO2S9RQ1!#a-$7!1mB,9SO1S9Tg02X\S9UQ9TQ26g02Y?S9V!s4%O2O3S9WO2O2Q1?!u$$?f!&hi&!#o^'!0Nx$S9!#\h$S9YO2S9Z!#A%%F!#@J%9Q!#Ab%1!%6j&25f!+h+$O2Q!sU+f!u^$!sI,Q9Q!sJ&S9[O!1xy%Q9RO2S9\g02Z2Q9Qg02[SQ9QQ!$Gv84!#s2$9!-1L448!s@%^!#\|%\Q9]O1S9_!s1$^O1S9`O2S9!$2K99]Q9_!w_'_O2Q9^Q9!$2S&9!$2S&20O4Q9a!#AQ=:!tT%bO1!#@k,bO1O2!#AK=;!s[%c!s[0c!s[$!#=j~!#=jO!#NwD!$1b88!#iSF!#iH,>O3S9d!#>\&7O8!#>`K!$/T%!#:H+1Yf2!{6&e!#:R%eQ4q!#Wv2!#?3-Up!$S?&mO!$?K$!#?8~!#?8-2O2!#4^%!|@/\!|d+[O3eg02\hS9fg02]PS9gQ9Rg02^<Q9T!|Y$WO3S9hO3S9ig02^gQ9RQ!~Q$!t#'9iQ9[Q1?eO3g02`BS9j!$Xz+Hp+04Gp!#tc%!#6,$Cp!#=Y93p!#=^/!$a:+!$Xf'48!vj'4Ap+04@p+04?p!$kJ/!$`o+gp!%8x4!$Z=54=p!#?I&:p+04>!#8&%!u,$!&ID$4;OW!$Xw%I!$Xw44!'n?&O2S9k!tf1Ep!%5`&!t4$!,lG&9XO2S9l!$Xs+DO2S9m!$Xv%GO1p!%Sb&5p!&{;&mp!$k6'!#7q/!0]x%9nO2S9op!',A$!$Xy09!1$'/S9pp!&'L&!v3;!$kZ3!$X|$I!$X|%E!$X|%Q!$X|&Q9UQ1s!2#T&O!1~T,!2#%17!2#%9OQ!#9g$q!#9s$rO1S9s!$hr39t!s95uQ9VQ1sQ9u!#:-$vg02a]Q9g!tb$q!$j1&O!2-&$9wO1S9xO1S9y!s_$!sG$!s~$2O3!sY-OQ19O1S9zO1S9{!sQ-s!sQ'WO4S9|!sS$!sP$}Q1ug02bIS9~!|$$!s+?g02c6!2%/$:0Q4xQ1?!w-%2Q:0!$,N%!s8$mO2S:1!s;13=O2S:2!sv&!sf-3dO2S:3!sT$S:4!sY-4@O2S:5!tW0!tG/a!tG0!zG,O!t47`O2S:6!sV$O!t3/3IO2S:7!uj6!t9/e!t9&S:8!t<&9l!t58bO2S:9!sR&:!t6/EO2S:;!t08Q9p!vb335O2S:<!tY6U!tY+=!uA&2<!w~<!s_/i!s_+>!w%,!td$!sT63c!sT+@!wY/?O2S:A!u<924!sZ+B!so,9O2S:C!t^6Y!sT+D!wX,Q9k!vv+!vI9o!xd19m!wN8aO2S:E!t-&F!vw/AO2S:G!t':Z!wN41O2S:H!u56Q!u5+I!wN%O4p!$xS-!$u+'OQ!22_/:J!#4<7O7Q6GQ12Q1tO1S:K!t7$tQ9vO2S:LO2Q1VQ:Kg02ccS:MQ2>Q2;O2Q:LO3dQ6GQ7Qg02deS:NO2S:O!$X1&2eES:PQ9vO1Q:N!sR&12Q1@g02fES:QQ1!td$RO1S:SQ4xQ:RQ2BQ!s?$Q9|Q9}O4O2S:T!tR&Sg02g1S:U!s{&TO3dg02gbS:!#=L$?g02i:S:W!+r4%!zZ;!wH7p+02N!#3V3nO2S:X!w_2>O2S:Y!xi6eO2S:Z!wb&[!z{/!xi$\!tG<b!#3V6HO1O2Q:F!#3;0JO2S:]!u?Bf!y8+^!sy'!y1$7}O2O2Q!|g03FO2S:_!zU9!#;^-!$K3'~O2S:!1vX/!zz46O2S:a!th6V!th+b!zx%S:c!#3MJj!sb+d!vx,!u4$eQ:4O4Q!#7X'!~d/:O2S:f!su6!}$'S:g!tW%h!uk3!#@B'!+'F&O2O2S:i!tv>!sc&:`!v32!#@K+E!s@%:O4S:j!tu,BO2S:k!sz8f0O2S:l!t{&m!sZ,!t\$n!uQ6R!uQ+o!#3$-JQ!~a%!&kI%3!&kI-2i2j1tpB012jQ9fQ9gQ9lQ9hO3Q9Zf0O5!#R{'jBQ9Z!#6q$!#Q~3!y@%7!&mG$S:p!#lO$:qO2S:r!#Q|&S:s!ss%!s[,9!w3&!s}$S:!1A&$:uQ!sP8!#Bw%:vQ:s!#RA%:v!#3&$!s1$Q:vO3eQ:ug02kZQ23Q9Y!#HR$!xG0!#6r%!t:$g02m<S:wQ9Y!s8%6Q9fg02n\S:x!ue&3S:yg02oH!uu'!#IL':yQ:v!#IL$Q!#IG-Ip!#IL/Ep!#IL&!#^,$p!#ILQ49p!#IQ&Bp!#IL-!%5p2!#ILN4!zS$=p!#_u&!&te%!u,%!&te$4<OW!y{'!}c-:hQ!{q+:jQ!z{:!{w'pO2S:z!{z':nQ!zYJ!#GR<O!#GR67!#Gj9h!#G',:{!#G>3:|!s95}!#GQ%:}O2O3S:~g030bQ:x!#Fv%!#G9-!sf$!#G9+!sA0{!#GT3hO1S;0!sI&;0O2O3O4S;1Q9}!#:U+!w1V:r!v~>!#>[2!#>^$9O1S;!2Lc+2S;3!#3$9Q6GQ!#>[':~O2S;4!#>[&Q!#>V$:JO2Q;4O3dQ!#>F&Q:PQ:~!#>A-!#>%4!uo$O4O2S;5!#>%&Q:U!s^%;5!su$!#=w%Q!#=r[O!#=r3o!#:T3?O2S;6!sc53fO2S;7!#6Q$;8!#=o-BO2S;9!tD<c!#=o6!&Qy$::!#=o0KO2S;:!u<Bg!#9K5!#=/%!+7J$S;;!#9V$!t&0G!#FX1!#=v=!+7Y%;<!#=v?7O2S;=!to6W!sQ&!#=s%;>!#=sJk!t234GO2S;?Q:[O4S;@Q!#Au'!#=s-;O2S;A!su6[!#;H&;B!tW%C!uh3!#=s'C!#=s-;D!tv>!sc&;<!#=s;F!#B>'S;E!tu,CO2S;F!st'!#=X,3O2S;G!u66S!u6+H!}}/KQ!}V%G!}V&!+;I-2!#=S+:xQ:zQ24O3Q:r!#=S-31NS;IQ:rg032gS;J!#i@%9SO1S;KO1S;LQ9UQ;LQ1XQ9V!s/%O2O3S;MO2S;N!#>4+2!#T?$;O!$[7$Q;O!$&[+Sf0!$Zu1?g033OS;PQ1CQ1>g034:S;Q!s1&cS;RQ1Cg035AS;Sf0O1O4O3S;TO2S;UQ2<i2k2bs!%Y5$Q00021112k00!t'+6AQ86O1S;VO2S;W!#?S';X!#?%2:qQ;!%$7$;Xg037OS;YQ:pQ23Q1X!%X~%1Q:q!sR&!uv%!$-B+25Q;!0NS,S;Z!#kT%!v$8!'O\%f0O2S;[!v3-!uL$!uF6!u1+fQ46Q8A!uW$HQ87O2Q8A!t62f0!sn@i2l1o!ss$l!u{&;!#6G$!sk$:l!t;,FQ6GQ;OQ;W!#7$$!s1$!sE$eQ!wz'Q!wu$Q!wp$Q;SQ87!wl%g0382!wC$O6!xq-!|<'ZO2S;\!up,f?O6Q1YQ;Z!vy$!%T2'!0ul2!#:m$!wp&:w!w}+6g039NS;]!sJ%Q;P!zd$>Q;MO3S;^O3S;_g03:3S;`!sG$L!sA$!#C5$;Og03;O!ts&RQ;_!$gD+HQ;T!v+$kS;aO5S;b!ux&!v/&b!v2$O!#Cm2Jp!#Cr/Fp!#Cr&9p!#CrV4:p!#Cw&Cp!#Cr-!%>T,!#CrS4?p!#Cr&<p+04!+JW%!u,%!%OO$4=OWS;c!#4;%!#7`-;CQ!#5n';EQ!#4x'!#5t1;\!#5l&;GQ!#4f$S;d!#4iC!#Ch97!#CS9!s%'9x!#C93;e!s95f!#CL%;f!#4t$gg03<kg03=WQ7R!#Bs+!#5S$h!#C>+!ss$!sY$i!#C\29y!~p$;MO5S;j!#C</!#;74!#:Y1;WQ!#:1$Q;DQ!v<%S;k!v?%!#C%2OQ!#By+S;lO2S;m!#8L9S;n!#C#/;gO2S;o!#C#1;3O2Q;o!#C#2;g!#C#Aj!#C#'p!#C#-!s^$;pO3dg03>C!{x$!t_%!tl%!}Y%;\Q;^O3!|u+;a!#44%:WQ1@g03?bS;qQ1FO2S;rQ2BQ!s4$g03@KS;sg03A4!wZ$?Q;if0!#=65!s+5!#<9-P!#@L30O2S;t!s;2@O2S;u!sf53!vh$v!#<|%w!#@0-CO2S;x!tG<d!#D'6!&iY$:@!#D'0LO2S;y!u?Bh!#D'<!17~$S;zO2S;{O2Q!#\m/3HO2S;|!t#8!#D15!18;%;}!#D1?8O2S;~!tu6X!#D10<0!#D1Jl!#D13HO2S<1Q;8O4S<2Q!#H7'!#D1-<O2S<3!su6!#4<&S<4!w3,!#D-5D!#D--<5!ts>!#:p&}!#D-;G!#HK5DO2S<6!wCE;z!w6@4O2S<7!u^6T!w6-S<8!s/$5p+02L!}7'!&k6&9}O2S<9O3p!'[Q$<!sN$3TO!-rf&Q!#Mv%;nO2S<:f0g03AdS<;Q<:O1O;!#;=%;cQ!#4a&!#4?9!#7z<!#TgK!%^s+S<<!#7~2!s$3S<=!#86%<=O2O3S<>g03C;S<?g03C!#u4&!#8--!s{$!#TF,X!sA,6N!sA-6Q9qO1S<@!#7?/1OQ1;!tN/AQ9VQ<@Q<A!tN%BO4S<C!#8j%!vL'7Q!#F&$DYS<Dg03E7S<E!wi$VQ1nO3O1S<F!#8U3!v?:28O1S<G!v,9!|H$I!sq7!s%4<GO1S<J!s`'KO1S<LO1S<M!su,NO2S<On01!%o1&000S<P!#:'9!#:$/<>O2S<Q!#:$2mO2Q<Q!#:$2<>!#:$@!vp$O!{q$R!#:$-!s^$<!%G1$3EdS<SQ1!#V'3!#484!#3Z1;WQ!#32%<5Q!|X%S<T!|Y$f0!|B'!|@$!#dg0m1y!|M$m!xO%Q<DQ!xE'g03G<S<UO3O1!}E'mQ;PQ<@Q1>Q<BO3O3!s?,<9O3!w+-101Q<Pg03GaS<VQ<FQ;lQ<HQ<NQ9}!z+$B!$58%<HO2!s1'NO2O9O4!#Ih&IQ<UQ;JQ!#O@+!x}'!3%3$S<WO1S<!#OU&<!#OU$<YO2S<Z!#fc7wQ19O1O2S<[!#M}'<\!#M}21XQ<!33V$<\!#e}%<[!#e}'<[Q<[O3!/;92Q1nO2S<]!sa':w!sn+6!#R8%<U!#Ii+<YO3O3S<^g03I=!sA$L!s;%!#er&<^Q<[!#er5Kp!#I0/!$0E+:p!#I0V4;p!#I5&!$1-+Bp!%bF4!#I0N!$/A+!#ew$A!#I'%!u,$!'Dd$4>OWQ!zb&Q<O!zc8!$,EE!#H/6!#3,2W!#3f-_O!#3y3`!s95a!#7;&a!yj%bg03JX!#dq+!#76/`!#76;!t<$2O3Q<YO4S<c!#H@/!~4D!#<X$<[O2S<d!~?4p!+^=-!#8/,!#5T+O2S<e!~\:!#5@0bO2S<f!#5@1<OO2Q<f!#5@3b!#5@Ac!#5@'g!#5@/bO1Q<g!#dCV:IQ:H!#?<$:!#\b53hO2S<h!#Aj%i!#Bf-DO2S<j!sY'!$,_&!#FO$K!#FO$4!#FO0MO2S<!#hu1>!#A'1p+04H!#F7$<lO2S<mO2Q;8O4Q!$/<1!#F&=H!#F&$<n!#Ar6:CQ!$'h$O4S<o!#E]A!$2U%S<p!un,IO2S<qQ;wO4S<rQ!#Ib':BQ:l!v`52]!#EI's!#EI?E!#EI/t!t_9!sc/<n!#EI;H!s@%[O4Q!$1[:!vU/<l!vH8<Q!$1K$S<u!{|'MQ!{]%I!{]&U!#bJ5<^Q<[!#b?+Q;IQ;{Q!#a\1FO1S<vQ7QQ<vg03KDS<!'dg&Uf0Q2O!uK&Fg03LDS<x!s@&g03MHS<yQ2O!vY$sg03NES<z!z8-!$vX$<{!3D,$l!t;&|!#<2/!u}%FQ!t#&!$h@$!yS%6!#]-$!s%~!s%~!s%~!s%_P!#8N+}!#8a2!s$~!s$~!s$5S<~O1S=0O2O1S=1g03NmS=2!zW/S=3O3S=4O!&G0&FS=5!#AZ2;z!#cg&=5Q;!#Ty'!#hV-;z!sO&!#hV/<l!#hC%!|g'Q!|b+VQ;[!|c-!{]&!s<$!|Z-Q!|U+L!uI$2O2!|R$!|J@V!|J,IQ!ut%Q!ul+!3@b$=6O3S=7O2S=8!#i?-1HQ=3Q1H!u&;!#8c-!1]3$S=9O2S=:!uB7=:!3Rp%!t}4!tD+JQ46Q7QQ7RQ7Q!tD/f!uJ3=:Q!u+%;!sw@FQ6G!#3M-<mQ!xQ%<!#FS%FQ=4Q=<!wj&FQ=!s+$!tH%!t@$f0O2!tJ0W!vn,J!vn4!#?g$3!yV+lQ6GQ<vQ=8O2Q=;!#jV,!#6M+Q<m!vM$g03P;!s;'!#5A$2AQ2Ig03Q[S==!w5&!$^,;LO4S=>O!$w3%!,/^'OQ!%Mm%Og03RnS=?!sc8p+042O5S=@O!%UW%2IQ!&#W&p!$X~%1!s>2g03TAS=AQ!tF2!t{'g03USS=B!t}:!sX9VfS=C!sXE!tj+!&EA3!$eK$g03X7S=D!sp;3!u$;YJS=E!u$PZ]S=F!u$N!$]I%!s>79!t09\0S=G!t0F!x^0Q!%SC%OQ!xC$!xE,!t#'p+046!seDP!se3!t~/8!t~6p!&/i$!s>8!v`:]ES=H!w:P^YS=I!sXMp!${M%!ua0p!&0K%!uM57!si6!,6R8!t>'S=J!vd?<}!vd7!1ri/S=KO3!s$SS=LQ<~Q=!tB$<mp+020!$HC%2IO1Q4x!u9$JO2S=M!#5J%!sA%g03`0Q!se$O2Q=MO3eQ6GQ5;Q2OO2S=NQ1V!s4%g03aDS=OQ=JO1!sM&1?Q=1!#Uo+mQ=1O3eO<O6Q<{g03bV!#Cw/6Q1YQ<l!#y3A;{!#y3/!#<W&6!#Yb&{Q;^O3S=PQ;`!s4$!#xs-<vg03d0!#}Y'=P!v1$!#<+6J!#<+'5S=Q!#8+/T!#8++G!#8+3J!#8+&S=R!#yY%<vQ=QQ=RQ<v!#WT2Lp!#WY/!$>R+!$uY+!#WYO<p!#W^&!$?;+Cp!$a93!#WYO!$a\,!{^$B!#WT%!u,$!'e\$4?!$>H'!#NN4!#Mw1<dQ!#M\%<tQ!#K\$S=S!#K_?!#hD?!#W}7!#hM1O!#yL,S=TO1!s$AS=U!#X/%=UO2O3S=Vg03eMg03f9!#y'&!$]d,!sx$!$=a/9wO1S=W!sI&=W!#yN&4S=X!#X4%!uj'!{F&!#g<0<LO1S=Y!t_,ZO2S=[!v<'Q=!+f/,S=\!#WU/=VO2S=]!#WU2eO2Q=]!#WU2=V!#WU@!t}$O4O2S=^!#WU-!s^$=^!#eo$fe!#xq1U!}D&<m!#xq%OQ<{Q=4Q1FQ:WQ!#x\,Q;s!#Tk;!yI&oQ:n!#R+%k!#TJ43iO2S=_!#p8%Q!$\$+!$R@'!#FC'!#ST$!#Wt-NO2S=`!t=1!$PR%Q=:O2Q;wO4Q!$S]1!#W\=!1|4%=a!#T:7fQ!$P`$!$^_C!$VX%S=b!ty+4JO2S=cQ<iO4Q!#ZQ+!|]$!v242^!#sA,!t{3!#WS'F!#WS,!tV9!s`/=a!#WP;!0x\$!#[#$!$V-E=9!v<8aQ!$UQ&!#WM$N!yZ'eQ!#u1&JQ2<O5f0!#u-3=\O2S=df0Q<;Q=dO1O;g03hES=eQ13!#;+$=LO2!s3+!$y5%DO2S=fg03iXS=g!sD'!uJ$f0Q6\g03jif0!}9%hQ9DO5g03l@!#97%W!w_$f1p+022!sA$mZS=i!$u?'!w~&!s3$!#J'%!#W?U<~O!#4^CjO1S=k!+@l%O2O1f0!tT0K!tT/KQ!sQ-S=leQ=lg03nj!uM&Y!#:~+L!#:~%S=mQ==!|Z&O!tB%nfdQ6:g040J!s_'!sY$f3Q<~!#AHBP!#AH&oQ=OQ=!+p%$24!#?}5o!y:$!#?\$=OQ=oO1O2O:O7!'U^$!#=&%YQ=mg041gS=p!su$!3xr$43:!tj&Zp+04Mf4!tjFQ!tj'q!uj,P!uj%rp+025!tt6!vj$Q=NQ6:O;!,T?$!th&Z!vl,M!#>l'pQ=rO1!%5D$Mg044TS=s!tk&rO3O4Q!zx/sf5!u,'!t[$Q!xe$3!{6-=fQ!z~1Of0Q!zp&!wk%5i!u=$Q9DQ1{O3S=teQ=!%DT&!#P>;UO4O1S=u!#CL%1f@Q=uO3S=veQ=vQ8:!$}h'p+04R!uV$S=w!z+&!s>,!#UN$xO2Q6`Q!%TA$1KQ11f!%m4$Q!s4%Q11g0479Q1Kf1f!vI$!#v~$!sK%S=y!sz$X!u+&1XO2S=zQ=wQ=xg047WS={!t+'!s%/Y!t80!s19Y!sS&!t%$g048=!t_+8`Q1Y!t_&4O2i2n1!t`%ni2o1!+C2$oS=!wa$R!uf%!sl$!s1$O2S=}Q=0Q1{g049DS=~!%-d%!t>&\Q6\!tc:5;!u`&6\f0O!/4Z&QS>0Q<~Q1{!u~'{O2O<S>1OBO<Q6Y!~X0RO2S>!~[-R!~[$S>3!&Ir$>!&k@%!sI19D!~~,>5g049iS>6Q>2Q>4!sQ2!t}-9DO1S>7O2S>8!sd$g04:RS>9!s_$2Q6Gp-0Q>2!yc$!s1%Q>2O3eO3!y,>=yQ>3Q>8Q!xJ_!wc0=}Q=kQ>7Q!wQN>0Q=jQ9DQ=fO<S>:OBQ4qQ4q!wI&!vj%;!#`i%!s@$O3eS><O<O6f6O4Q>5!%5P:!1L4$>=!s@5H!s@%>O!%5P&>=O1S>?!s1$>O1S>@O2S>A!%5P8>=Q>?!tn&>?O2Q>>Q>@!s7'@!%5P&@O4Q>A!%5P=!17<$>B!%4s->BO1S>C!%5S?K!s^%D!s^0DO!%5Sn!%|~,ep+04=!%JL~!%JL4i2p3HB!%a%$pO4i2q7heq_hv!s9%q!#5[/Q!#8K$2Q46!#S9$!wy$!+'L$!sG$S!#6<$>E!~M+!&U:%012o!#7OBVO4O1S>F!#7O'AQ>FO3S>GeQ>G!#7O&YQ!t+$Q2OO1S>HO2S>I!+X_%!tW01{O2S>J!$8g$>K!sI%!}YAIQ>K!}YbQ>EQ>J!~Ff!v0$S!#7'+SO2S>L!#7'$Q>1OBQ>HQ9}!~^R2OQ9}!#Dh&!v7$MO<!~f+>;!#6z%!xa$>E!#;I'>JO2S>N!v]A!#:u$=zQ>E!wK,!sK-{O1S>OO2!v;m!v-%>O!v-$O<f1O4Q>N!#942TO2S>PQ!#8>'T!#94%Q!#5H%R!#94%!sI0!#94/SQ>6Q>PQ>R!sL2!#8w$T!yr%>9!sJ$P!#8r&P!#8r+PQ>P!#8rFQQ>T!v=fT!tl%!yR+TO2!#8|%!#8C,!#7~%8O4Q>S!#7~:I!uw%UQ>B!#7g+UO1S>VQ>CO2S>W!#7_9UQ>!%sb&>VO2Q>BQ>C!s7'C!#7_&BO4Q>W!#7_=L!tO%X!#7#/XO!%F1@!11q$>Y!s[0YO!%F1~!%F1S!%sKEN!&&p%9}O2O3Q7KQ!%ER+!%ENIKQ1YQ7{!si$!&eD,!%E+-gp+04>!#9k~!#9k4!s+$pi2r4dHa!#9_$r!%t6%!#9g$YQ=wQ>H!u'&e!xQ$D!#c#+UO1O1O2g04;8!s906!sd,6\!s\'p!#K<+!sL%1O2!#:9'S>ZeQ>!%hJ&>EO2Q=i!#A:%>EQ>J!'6`$l!+f5$>[Q12!s1$g04<M!~g&U!#;<%\!tC9X!tC,S>]!sW$g04=gQ4x!~9${!#vx%!&F[$ZO1S>^O!$+`$1!tJ&1O1Q>[O5S>_f3f2Q8!%U,%Q>\!tR+!#;7$`!'N_-1YQ>\Q>]O2S>a!sO+>^O2O3S>bQ1JQ68!s+&68O2S>cO2S>dO2f1Q8NQ>bQ>dg04?8!st,!ya$1YQ>`!#98%e!tP,YQ1!z&%O2S>fQ6!#KF%!sc%f0!sA$!z_$j!tf$`f1O6g04?!uA%fQ>e!$#O%U!so&3O4O6Q8NQ68Q>cQ6:!s2&68Q6:Q6:!#Yc&g04@2S>g!uW&\Q>aQ>_O4eO7g04AB!u}%!sD&_!#QQ0!#o4+Pp!'Xw%!#nx&p+046!#tn,p+047!s628!s629!s62:!s62;!s62<!s62=!s62>O!-%q@!#[W21jO2!#SO,Q!#^m-!,eZ&!#S_$1jO5!#BrB\!#Br$h!#Br'GQ>hO3S>ieQ>i!#>k&!#BT&Y!{o&j!{o9!4Jy%S>k!{r%lO2S>m!}=&n!sp2!{}$>l!}]+o!#<&Am!sc/>OO2S>p!#A4/lO1S>q!#?fcQ>jQ>p!#=<e!ty&!#=<'YO2!#@],Q>lQ>!#NY&!u,$!~O&lQ>qO3e!#=^/!#N\$o!#CB+!u~%Z!wU&r!#Wr1!'~0&S>s!#CYJr!sa+!#CIiZ!st%!ut+Z!ut0O<!#@#$s!#CS2[O2S>tQ!#Bb'[!#CS%u!y<&!38h%!sI19DO2S>w!#CV'xQ>6Q>tQ>v!sO2!#CV$y!#CV+tQ>t!#CV&t!#CV+tQ>t!#CVFuQ>y!vJf[!tl%!vJ+!u{$z!#CY;?O4Q>x!#CY:!15i$>!/VE44Q!s@%|!#Cp+{O1S>}!s1$|O1S>~O2S?0!#Cx9{Q>!#Jy&>}O2Q>|Q>~!s7'~!#Cx&IO4Q?0!#Cx=!0y$$?1!#CC-?1O1S?2!#C{?T!s^%3!s^03!#DX$i!#4;5d!#=+&S?4!sZ04!#DWVfIQ68Q6yf2f0f!#]|&GQ6yQ79pB112Gf3!&9>$76fL!sR&7!sR4!'P@$GQ7lQ70fO!sN&<!sN36|!sz&=!sz%6wfR!sR&A!sR38b!sR&B!&:f&!zD,2AQ7?g00O@g00KHS?5!&Z-$MYS?6!sG$NO2Q!s<$Q!s7&MO2!s1'LO2O3O3g00Q>O2!#G6&O3!#G8+!&px$!s+%!&Jn$f2!s<1@Q11f3O2f3!&q<+!s2/O4!&qV-!&Qx`!#G|$!&q2&9z!xk%7!&R$&jO2S?8!#H7$!&7+'!%h2Ag04BVS?9!t\\qQ7w!tA%?7!&ML'!&H?E!&s8&!tp-!tT^!&rV1xO2O3S?:Q!v,+q!tjI!uJ+!#K~$DO2S?;!uU&:!%jUM!s+$ci2s4__x!$>`$sQ!#6:+K!%j\%jO2!&a?$a!s:,[O2f3O2!#kE$!#wB$!sE'!sH&xO2S?<!sd%!sP%Q1Yf3!#UI$?<O!%kH7!&AL,sf0p+051p+057!#B:'54!$+t$!$,$%!'+D$!#Me-ei2t2z!&@\$!',n$!#MG$]!s8-!#Me$\!s8-!#N7-t!s2-!#NCGi2u5cstr!#OB$u!s+$!#NRA!s+$ri2v4dHl!#NX$v!s+$qg04C:p+04XQ9D!#E+/!+Jg&Q1jO4S?=eQ?=g04D!'QF&fQ>jQ>kQ9}!s]0!1YS'?>!x;$Q>Mg04EdS??!#74%>!}I$@Q1JQ>nQ!#IT$Y!ss$mQ>_O4S?AO2S?Bf3O3Q??Q>nQ?Ag04F?Q?@Q!s>%O3!#zz$Bg04FZ!sh%9DQ?>Q1j!#K'$f0Q7SO8O>!#uI/fQ4uQ>jO1Q>kO3Q?>f2O4!#GTB^O4O1S?C!#GT'IQ?CO3S?DeQ?D!#GT2[!#B}$?E!#GT8^!#GT%?FO2O1S?GO2S?H!#cq4!-%o$Q?G!#GQ&?I!#?}@?H!sc/>OO2S?J!sM/?GO1S?K!#GQd?EQ?J!#A7l>z!#GG-?GQ?K!wX&!t{$!#GG$!s=$!#GG38O4Q?I!#GG2\!wH&L!#GG1!1J&&S?M!#GGI?L!sa+!#GGi\!st%!#C{'\!#GG2:O4Q?M!#GG2]O2S?!&BN$!t^$]!#GG$?O!y2&!1_Z%!sI1!#ct-?QQ>6Q?NQ?P!sL2>7O2S?R!#GD'?NQ?N!#GD%?N!#GD'!s=$!#GDE?OQ?R!vGf]!tl%!vG+]!#ct=AO4Q?!&'F;R!uw%SQ?1!#G&'?SO1S?TQ?!sA$U!#Fz8?SQ?!#eF%Q?TO2Q?1Q?!$tb&?2!#Fz&KO4Q?U!#Fz=U!tO%V!#Ef/V!#ctA!1&~$?W!s[0W!#Fw<f!#Fw+!#e,/?X!#dPn!&Vv%!#dS=!#@>:!&'19v!#?bGJQ?;O3S?YQ7KQ?Y!#A\+!'5k93O6!&hv<!z$$!#?s$!&Y>'aQ1JQ8w!{~%f0!#@s%ZQ?ZO2O2!#HI$!#>o'df0Q69p+051!#e7w!#=iM!s+$!#=a%!5,a&Kp!#T7'O!$%G,Z!uK&[Q?!0\{$69O2S?\eQ?\eg04G!/kb$!&>r0ZQ?[!&>`&?]!sm+3eg04IBQ!s9/S?^eQ?^g04JQ!sp6[Q>w!sp+_p!$Hd&hQ?EQ?F!sH&_f5fLg04KiQ!sJ$4[!$24$!#=f'7O:Q9F!sC%3h!#=k%hQ4uQ?EO1Q?F!#L%$4M>!#@4%i!s'$!sG$LO1S?`!|C0!$xb%S?afLO6Q!&@]'i!t$&iQ?`Q?aO3O3!s8&j!$5J+]!$5J-!sx'!$yI&3Q1Fg04NVp+04^p!#5#&[p!#[i&Xp+04Wp+04!sI$!#S'$p+04!1NyK4bO4S?b!'y&$?c!t2$O3S?dp!$,#&Up+03kf0fQg00Y5S?eQ1V!w_0!'zG5?cO3O1S?fQ1YQ?f!'y}/!sB$2O4!xH0^!v-&^Q1[O2O4S?g!'x$'?gQ!57<1!tu&!&VT&!tP'?bO1S?h!s|$!tqD!v9E!1Gh&S?i!uD%j!uD$j!uD1i!uD2f0Q8iO4!$cD%IQ6G!tX/Q?h!sk$h!u^&!#J8$!xJ$7O6O3fhp!$Qr'f2f1fAp+042OH!&K+%!xtR!x6/f0O>f5!#FH$f!#f{0!+NJ&!#ig2h!#ig1?!#hO1!1II14!1=114!13E14!13E14!1#%14!0uE14!0uE14!1IID!$V<-!ur$!{9$bp+04`p+04!~o$!v;$!sw$Qp+04Pp+04Op+04Np!&S_%!$Vx2Ip!vw'Hp!wG'\p!wL'!%/l+!$VU0!%n-1!%P[,!&7u+!x0,!x'$Z!$V<%!u,$!1;r$4W!$V<'!$M';>Q:7!%A/1YO2S?!$Ox,:5!$ML$?l!%$q-\O2S?m!$Mx3!$}f%?n!$P4/!&By$!$Mf34<!$Mf-:Z!$MD8:G!sz&o!$Lc1p+04`!#tQ$?!4N1$!t05>!%#H&?qO4Q:E!$M]D!s~+~O2S?r!%DR?QO2S?s!ty-!%+]$S?t!$QFH;!sU&u!u#,a!u=/:A!sG&v!wA/[!sI,!$Q^0:<!sU&w!$QW?]O!$QWN?rO!$QW:`O2S?x!w>8=!w>+y!vO/]O2S?z!wKE?p!w>7<kQ<p!#wE&S?{p+02eQ!$Z]$aQ2<f2!%G6P!$^&4!%GH7!s;$;!$d{$1O1S?!%tk,S?!$}JCS?~!$^4%?~O2O3S@0Q<?g04P8S@!tx%qQ!$]j'1MQ!sy$!$^5+!%7[-?|O1S@2!sD'!%GK-9r!t=&@3!%GA%@3!t=%4O4S@5!$^]%!vT'!%Ap%E!w:$!}['Q<[O3S@6!$^{8!v9,OQ!%F>&!u_0@7O2S@8!sd4OQ!$_Y,@9O2S@:!%FZ1@;!x35!%8=1@0O2S@!$y3%!$_f'=[O2Q@<!$_f2@0!$_f@!v-$O4O2S@=O!$_f,!s^$@=O3dQ!%FR7!~+<dQ:]!~|2ZO2S@>!}U-\!{y%@?!~+/]!%s24:Y!sO&@!|%'!#mt'2Q?y!~;$;!&?o9:k!}a4!#5%%!1WQ$S@A!|_$?vO4Q:9!}AE!sc+~O2S@B!#5f?RO2S@!&=X,!$b?%S@D!#5fH!$bM$S@!%r%+4bO2S@FQ?lO4Q!#9f'!#5N2a!s^&G!#5N?^!#5NO@B!#5N;aO2S@HO2Q?q!ut/^!%xDF@A!v`7=`Q=!$`4/f!%Lo$bQ2<f3!%8W3!%Lg&@!$qU&=[!%LR+@4O!%LR+=[!%LR6@;Q<VQ@6Q=ZQ@7Q@9!%LM%@!#bl&!~$%I!s4'9!%LP%@6Q7QQ6GQ7Qf!}D$J!}$&!#3N-d!#3N%f0O3!%+y%!sH2f!sH/!+,T-hp!$8K&fp!#Bf/!#E{+Up!#F$/!#Bk@Xp!#Bp&ap!#CO/!#C#1!&Tx1!#Bk@!#CJ+Zp+04^!#BW%!u,$!-Ub$4[!+,T$!{Q;!s+%<pQ<!}c&!#;Y':0Q<j!{3&K!#3+-`!yr+!#A=+!vj$g!~s%l!{`$=!$gM0!#?>&!~e0!1La$S@L!#Ah0;!&KQ$!#Bf4!~s>!1Lt%@M!~s@UO2S@NQ!#?{$!~bE!&'}%@O!us,eO2S@P!tz-x!sJ&Q!vA/_!#AM;C!sU&R!~}@a!~}QM!~}<!0LS$@?!#EGI@L!v]7?sQ!#Dt&!~p%i!~R%f1Q@8Q!#<-2!#=j$2<f6!#32,3i2w2K!#~=$w!+`4$!}?2e!#>1'SQ7RO3!~N&!%__2!s%~!s%K!5[/D!s$eS@TO2S@U!#lc%@T!%%Q%<[O2S@VO3S@WdS@XQ@W!&lG%@!$@`$!&MW$4PjS@!%YM'!v~$hO1!#yE$S@Z!w#$pB012ff1Q@T!+\v&7QQ!s\2!~1%!t[%[!w^%!#i9%!#6m&@!$de%S@\!sF&VQ11!+RP$S@]!'UR%@^!s>&1f0O3S@_!sd,2f1O2S@`!sd$S@a!'?O%@a!sX&3f2O3S@!'U]%g04QG!t@%f1n20!z9'1!+dl&!uM$!$f/&@!5jb%Q@^!z9$n!s+$oS@d!-2$&!u^&iO!tS$eQ@T!u/%f!w@'eQ@TO3S@gQ67Q!#5A'jO1Q1?!#W-%:!v~$!#U;%=!%<OClO4S@!wU$!#Up+!%2J0!%<J8lp+04RO5S@i!%6D9!y3$!/E2-!tY&=AQ!t?2!tt+!%<C8l!%5S7Q!%<>8l!%<>OQ!%<98l!%<9;Q!%<48!tq;F!tqN!#g@$S@kO1S@l!sD6YO2S@mO1S@n!t74G!t7F!%<69!x/$!%<68VO2S@o!shBP!sh3!u&/XO2O1S@p!t'6U!sA%q!sA6T!sA%r!u]4H!wCOI!sSMp!$:j%1S@!4QU-Op!$<X$!uO6W!sT%t!so+!'=5$!vF=<}!vF,!%;[VO!5`[$FfI!tS,jO2S@ug04QgS@v!s8%1O6!~h&9p+04g!v53!~h<kO4S@w!~hUk!vC%5S@x!xs-!{$4!~V$w!~VOk!~VOk!~Vgk!~VSk!~VO!sS1!}{+!|'4!~+:k!~+Ix!yC$!wM+q!sV@P!sV4!{7'!}3+!{w+!}<Bk!}<Ok!}<<R!uZ3p!$G,$!xG,!#4?,==Q@u!},E!uY'!},YQ46!'30<k!'1b6W!'4S<lO5O5O5S@yQ10!#OI/mp!#<D&!|_$ip!#O]&!#j4+!$5h$p!#n_4!#Ob6]p!#Og&fp!$t]&dp!#kcM!#Ob6bp!#PA&_p+04c!$bt$`!#O<F@DQ@!#K6$!#YT+:0Q<q!#KJ%zO4Q!#L:'!#X7&!#@o%l!#jE0:?!sZ&{O!%;d/n!#Kf:!#\p/!zW&!#Nh$i!#O[%|!#O[1!t0'}!t-/j!#WnF!s~+~O2S@~!#L16!#^:/f!#Pm%!#OiE=`!#PP04jO2SA0!vk-!%mQ%A1!sL/dO2SA!#Oi0@@!#OX?f!#OXP~!#OX;i!vu1:e!tn&3!#`74!#Oi8|!#SH?VO2Q!#]r$!#Os&nQ@8p+02jQ2<f;!#OZ-pB012ig04S9SA4!yl$Q@yp!|~'jp!#Y]4!#tC1!}5P!}0$1p!|~'!}5,cp!}5]Dp!#ZP4^!#Ih$bp!%MA&ip!%L{&!sP$!+pk/4!+pk$SA5O2SA6!wo,hO2SA7!|}&kO1Q<[p!+b?&Up!+^_&Mp!'/2/!sw&~O2SA8O2SA9p+03!+pu3A!0f7/SA:!sD1!0iE/SA;!us'!,Ld$!'/57f!wQ$:f9f8g04TZSA<p!#6</jfW!s2+!xC,!x4Z_f:QA7fUQ!$'/%1!t%+k!#Pp&!s3$Q1o!#V$&!sC%!,&,$!#NU0!t/$l!tm&!$^f&p!tfTO?O4eOHp!+vA%4<O|!#_U%!tg$lO2fVO6i2x5HheadpB212!'U@$w!s+$M!s21012w!#Rc&SQ:NO3Q!#T}9Q@Z!sF$!#T_9[!sc%!#TE2\!s=%4sQ@]O1!#T5%A=!s7$_O!t%+`!sM$SA>!#S}%A>!sH$b!sY'g04V=!#SvC!%<l&A!6Ed$1QA=pB1!s>$1!s>$@Q@f!t#$gO1!$$n/!~h,ip!~h0!yKU!~T$!xG$!~J$!$%p1!~YZCp!~Y0]p+04!/=x%!u,%!/&c$4^!$$nC!#6r'!&J]3PO2SA!#|M$Q:6Q!#;H/4cO2SAB!sj3<6!#8K/!#W:&O2Q@Q!#=80lO2SAC!tX:|!#8k%D!#=>5!/?D$SA!&yk$@{O4Q<h!#96D!sc+~O2SAF!#9C?XO2SA!&,e,;~!t^&H!#=3G;y!sU&I!vM,hO2QA3O4Q@!&db'!#eX0<!'6s%AJ!#<~?d!#<~OAF!#<~;g!v]%KO4Q:3!v]EAE!vP@TO2SAK!uD-!#hq%AL!#=%&SAMp+02lQ@:p+02hQ2<f9!&H&Y!s%5!s>4!$#r,AN!#cF,AOO1!s$ASAP!$#r%APO2O3SAQQ<?Q!$#m'7V!$#R+!st$!&8/8A!&H?,<@Q@2!$#X&2!s{%RO4SAS!$#X%!v:'!$#X,!yK$Q1nO3SATQ!#~p5!uo'<K!u41UO2SAV!#~z1AW!w;5!#~z1AQO2SAX!#~z1@:O2QAX!#~z2AQ!#~z@!uP$O4O2SAY!#~z-!s^$AY!#~zS?tQ?s!#48%EQA1O4Q!#FF'!#qy+!#@A&!{?&!z_/mO2SA!#ql0!#pM&QA6!}S'=!%[J9A:!#n2'kQ!#p2$!~dD!#tg%SA[!~d,iO2SA\!#6H$!#6;'!~g%?n!~V@e!~VJA9!~N1A7!#5{&!#tb:A;!#KS'!#t0+!#Gi$m!#|P$iQ2<f:!#|P;!zm-<U!#|D'@:!#|]+ARO3!s?/!#|]5AWQ<VQATQ@9Q@7QAU!#|]%ARQ!#|R'AU!#|R%ATQ7QQ!#|H0!v}$!|>$!#|C5!y-$!sC,!#Ss-op+04np!#S}&!#>6+!$CT+!#InO!$@S+!#Ja1!$@bT!#>;+!#>r+ap+04!/O:%!u,%!/O:$4b!#T$FALQAK!|U&!&\N54K!xy&SA]!#>&-g!z2+!#=$+!|z$n!|z%}!|z040!za2!#;N&!#=]/!/P<$SA!1qI$@zO4Q!#>M1!#=]=!/P/%A_!#:3?\O2Q!#<=$!}cD!#@u&!u:+lO2SA`!sG,=c!v7&a!sL/f!#|>:;u!sU$!~1@h!#=aP_!#=a;k!s@$A1!#A@IA^!vT7AGQA!&}--30Q!#|;,!#9G2!#:M$2<f=!#|;0y2K4pB112y!#|;0p+04j!#:l%b!#w6$=z!#ty%1XQ<]O3SAcdSAdQAc!#K1%<]!#K1,!vV-mO2SAef0O2SAf!#y%01X!#y%5!x=&!%_Z$Ag!tL%@cQ!#vk+!{1%2SAh!+yd%SA!%>J&!s9$O3SAj!#vf-51!#vf-A!}=$!#cu2!#j|:53O4SAk!#j|S53p+04YO5SAl!#pq9b!#in5Q=AQ!t<2!#k3@53!#k3M!sS2!#k3X!sk$!#k3N!tq<F!tqH@HO1SA!5[t'RQ?xO1SA!#vIH!su3!#kC9!wj$!#vI8]O2SA!#vID!sh2!xV/_O2O1SA!#vI6\!sA%!#vI,@jO1SA!#v?H!vw<I!sSH@kO1SA!#v53X!u;8^!tx%!#v5O!v2+!#v5_P!tS+51O2SAuQ@v!~3&!#v0'@!~r$!u~3!~2<2O4SAv!~2U2!v>%5SAw!xZ-!zZ/!}{,v!}{O2!}{O2!}{g2!}{S2!}{O!sS1!}b+A!#v0H!uX3!}k;w!y>$!wM+!#v0B!sV3!{2'!||+A!#v0H!v%<I!sSH@m!uP1p!$#{$!x=,A!#u~/A!#u~D!uO+!#u~t52!#u~6^!#u~;53!#u~%Ax!#u~154p!#;\%!|U$50p!#IE&!#_D+!#j@2p!#IJ>dp!#IO&!#w$1!$GAYLp!#wd/fp+04j!%Yt%!#u~GRQ?!$F<%!#QO'!#H|-!'+4&O4Q!#F%'!#P|&!#@6%3O!$aL8L!#I_'y!#I205!#Eb:!#T,&!#I@35!,;S$SAzO2!t:8!'ay&SA{!t8/1!#vAK5!1lr%A!#ra7:EQ?o!#I[G@N!#I[05!v:9O!vu,!s:+k!#I_1?u!#IQ6Ae!#IGN|!#IG:50!vh:!'r;&SA}O4QA!$JcEA!'&_7?z!#Vm%!#Ib&5!#v&$31Q2<fB!#v&4QA!|z%QAx!|}+1p!#SD4!#iR1!}4P!}/$8p!|}'!#qx,p!}4]Kp!#T74e!#I#$!}O$4p!'?M&lp!$zP%5!/u2/4!/u2$SA~O!,VQ,oO2SB0!|r&2!#uz'`p!,YT&Xp!,Xz&P!st3~O2SB!,`2%!/u63B!58}/!x91!$##/!ug'!,k$$@p!-C\&!x5$!#N~$f!wE$Af@f?QA<!#6&01f^!s2'!x2-!w{ZffAQB0f\!#ul-!t5%2!#ul,52Q1oO3SB2!#uo'52!#uo/!#M^&T!tz$!tp&!#uo%!tiV!#uo,!xp$C!#uo&!tj%3O2f]!&N%%!#uf$y!#uf,y!#uf,y!#P_%Ab!#tj$!#Q[:Af!#uf0!#QD/Ag!sc&?QA@QAiQ4sQAjO1Q6!4Vt/!|j,!#:n$!|j,!w^U!|V$!vW$!|L$!#u%1!|[ZJp!$\-4!2#=%5!xB'p+04e!#;$F!#4h';=!#7A03!'Y'&Q;vQA{O4QA0!sZ4:!#6;/!#TF&O2QAa!#7d03!#76?p!-~-%!#:}84!241$SB!}H%A!$pz/o!#:bK4!24@%B4!#]I?!$YW,0Q;!+%X+!+#?K3S!sz34oO2Q!#9#$!'HB,!#]C/F!t6+!u53!#Xm'k!#]COB4!#:z:4!&xD$!#b>/3k!veGB3!vX@[!vX0A!vX-!#;%$3QAVp!-Cb$<f!/~;/!7<P-!}-$Q!7<A+!v^$Q!7<9-!y|$!$'f%9p+04?!sc01!sc150!sc+!sK-2!sK21!sK$Q69!-3%%!sK$4!sK24!sK%!&p|%nQ1?!/`-&1!wm%!%Rr$XO3O1Q6!%\l$yi2z2w!#ku$z!sU,<]!sN&f0Q=z!&?P%yp+055f0f6O7i2{3E!s^&{i2|2_!-</$|!$&P$!$&N/!s/&!sF$Mf0O1QB2!&r0$p+053Q11!tv2Q1|!&2B%@TO3O1i2}3err!sg$}f9Q1of0O6!s[5Q1o!s\-f0Q@U!+y1%wi2~2E!$'s$~f0O!$+?-211000!s'$!%<z%!#85;n0112F01!#nQ$!--m'!sJ%FOB!$/[@!sd:w!sd'i303FR!tQ$30i313HI!s3%1i322m0!s2$2i333WMh!s3$3i343MU!s3%4i353zhI!s3$5i362FR!s2$6i373zhD!s3$7i383zhS!s3$8i394zhL!tW$39i3:3dSC!s3$:i3;9diet_hull!s9$;i3<3dHd!s3$<i3=3dH!s@%=i3>3dHa!s3$>i3?3zhT!s3$?i3@4zhS!u3%@i3A4zhL!s4%Ai3B2CH!s2$Bi3C4Hmi!tX%Ci3D2H!vm$3Di3E3zh!s3%E!u,'F3zhL!s3$!vW$G3sf!sB%G!wL%3!/o2&;c!'Dz3Q:NQ<IQ!'By2p!'gI93eOB!s{'!s-3i3H3Hhv!s3$Hi3I3Eg!wy%Ii3J3!&;2%3J!s+$3!s+$4i3K5Ken!sA&Ki3L2K!wz%Li3M3Hb!s?%Mi3N3RD!s3%N!s+%i3O2S!vN%Oi3P2Hb!s2$Pi3Q2R!xM%Q!s+-!-6p$|i3R3HpepB013R!}U21!}U3i3S3Hp!s3$3S!sS?2!sS$T4Hacc!sT$T!~^8!sZ6U3Hin!to$Ui3V3_H3!sf$Vi3W6Hlive1!s6$W!sp+1!ty;X3_!-9k$3X!sSEY5HART!t&%Y!sUC!sL$C!s{EZ3_!-;1$3Z!sSE[3_H!vx%[!tNG!vj,11!vj9!sr%!w>2!tM<\4Hlo!tN%\!sT?!wl%]3Rsp!wl$]i3^3Lcw!s`$^i3_5Lcsep!s5$_!yfE`6Labov!z>%`!sVEa5Lmono!sU$a!sUEb6Ltrans!sV$b!sVEc5Lrefl!sU$c!sUEd4Llo!{G%d!sTEe4Lpo!v8%e!sTEf5Lpush!sU$f!x-Eg4Lown!sT$g!sTEh5Lperm!sU$h!sUEi5Ls!xC'i!sUEj4Lstk!sT$j!sTEk3Lmi!sS$k!z7C!sY$x!sR$6!{e+!v`<l4Hle!v1%l!tUEm3Hcr!sS$m!sSEn2HI!sR$n!sREo3H!7G~$3o!sSCp+01O!&wg$012M!uY+!sU%!#Ad3!s+$1!s{2!sL$!'tg$!sL-2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sLCi3p3He!~f%pi3q3Ht!#4J$qi3r5H!#Au$013ri3s3Hl!#8|$si3t3HsA!s3$ti3u3HE!#?B$ui3v3HA!#=@$vi3w3HA!sg%wi3x2E!sY%xi3y4H!#K/%3!']4$Ei3z3s1!s`%zi3{3s1!s`%{i3|2s9!s2$|i3}2s8!s2$}i3~3s7!ta%~i403s6!s3$40i413s5!s3%1i423s4!s3%2i433s3!s3%3i443s2!s3%4i453s!+#v$45i463s0!s3%6i473ra!s3%7i484pad!tv$48i494pad!tw$49i4:3rst!s3$:i4;4pa!s4&;i4<3eof!s3$<i4=3how!s3$=i4>4ski!w<$4>i4?5star!s]%?i4@4ou!wY%4@i4A3in!s3%Ai4B3nx!sN%Bi4C2Σ!s2$Ci4D3Σ!ta%DpB012ni4E2!tX&Ei4F1s!s1$Fi4G1c!s1$Gi4H2!xL%4Hi4I2!tA&Ii4J2g!s2%Ji4K2s!s2%Ki4L2O!t2%Li4M5Ore!t/&!z7%I!s+$zi4N3msg!s?$N!s9$}!s+$io").
Qed.

(** At the first strlen's entry (0x470a4, called from 0x8876c): the path in a0; x.have [hv] and the error stored. *)
Definition ge_atS1 (g : G) (hv err M : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz 0x88e2c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) (wz (A + 120))
           (wz (addr (fst (g_path g)))) (gzw err) a2 a3 a4 a5 a6 a7 (wz (A + 128)) (wz (A + 32)) (wz 2147450880)
           (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880)) (wz ((A + 32) ≫ 3 + 2147450880))
           s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x47384 m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1
    /\ rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1).

(** From 0x88714 with a message to write (not Z_MEM_ERROR, msg at [M]): x.have cleared for a fatal error, the error
    stored, the path's field read behind its check; to the first strlen. *)
Lemma geA_t14s : forall (g : G) (err M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (sp gp tp : word) (lo : Z) (c : Cl) (s st : St) (m : mem) (Σ0 Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  - 2 ^ 31 <= err < 2 ^ 31 -> err <> Z_MEM_ERROR -> 0 < M < 2 ^ 64 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp ->
  ge_at14 g err (wz M) A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 rao s0o
    s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms ->
  evt bsegs (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  ltac2:(KReplay.run1z (kr_t_PGz_errorB ()) [] "#?K%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g00Zfp,3ptrp,2DSp,2ISO3S10g0000S11Q!s%$g00;gS12g00]>S13!sY%Q11O2S14O1S15Q15g00\[S16g00W?S17g002]S18Q!s%1g003BS19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@Q!s%&1p,2Clp,2St!s'$Q1@g00\9S1AQ16Q17Q!sk%BO1S1CO1S1DpB1!u:$Eg00]^S1Fp,2RTO1Q!s0-!s%>2Q!sn%GQ1GQ!tW,!s%?g00^oS1Hg000NS1Ig000iS1Jg00!tT$1bS1Kg002?S1L!v'$!u{&MQ1Lg003gS1NQ!s%,!sD&OO1S1PO1S1QO1S1RO2S1SO1S1TfWO2g004LS1UfWQ1SO2O2g01aZS1Vg004hS1WQ11fXg00g7S1XO3O1Q1IQ1Ug0074S1YfXO2Q1UfXQ1KQ!tX$Q!wG%ZO2S1[O2O2Q!sk&p,4addrg00`6S1\!yO3f[O4O1O3Q1UQ1YfY!s~$g00FfS1]fZQ!uj&!s%%Q!uR%^!s,%_O2!tM-N!sE$S1`O1S1aO2S1b!u^$aIS1cQ13!wi%O2S1dQ1dg00ajS1eQ1JQ1]f\Q1_O2S1fg00bDS1g!sT%f0O3O2Q!wS$baS1h!s=,f\O2O2i202ivpB0120g00c>S1i!uX'!um$fZO3O3Q!t7&ffV!su'dOS1jQ1?fYO2!sr%!tY&W!ui18!uP$!xd,kO1S1lO1S1m!s7%nO1S1oO2Q!su%Z!x<%0hOfaf`g00e9S1pQ1?f_O2f^f]f[fZfYfXfWfVfTfSf\fRfUfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9OYg00ioS1qQ1E!s%$qQ!{^&q!{C'!s/~!s/Pg00jI!~N$!v]$rQ1@O2S1sQ1s!sM$!~j%=O1S1tO1S1uQ1u!{W$WQ1HfNg00k5S1vg00lES1wfAQ!vq$Q1]!w<&p!w:$M;S1xQ!wX%yO2S1zO2fofn!vY%!sZ%ftO2!sd+fs!x[1P!xA%{!s,%|!y+%!s\$s!t/$mUS1}fuO1!wM,f8!st6!}A$~O1S20O2S21O2f7!sM'!ys2!s%DN!s%@`O1!s$%S22!s1'!s5%3!s5/!s$7S24O2S25!u6+g00njS26Q21!~0'!{[%27O2Q24O2O2f6fSfR!zl&5f4f3f2OOf1!uT:!t|28!s/-!sG+;O1S28!tb'!t@&:!tx1!sJ$<!s8+2S2=f0g00U3S2>Q1@O1S2?fCg00oJS2@g010dS2AO1O7O3Q1Ig0127S2Bf0O1!s5%3ES2Cfsfrfpfnfmflfkfifhfqg00J<S2DQ14g014aS2E!#<$'Q!#6>5vO4g015AS2FO4frO3fgfjfCO>!{#$Jg016[S2Gp,2RTfhO2Q!s2'g!yu%Ig0182S2Hg018LS2IQ1dg018lS2J!sO/!s?$Q!s:'hO2!se,:AS2KQ2AfCQ1zQ2Dg01;US2Lg01<hS2Mg00NBS2NQ!s%7g00NaS2O!w/%PO1S2QO1S2R!wD,SfBO2S2TQ2DQ!s|$>;S2UfSO1!s8%Q2UfT!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[O1g00:[S2VQ2LO1O3!s$64Q!uy&fsg01?NS2Wfvg01@lS2Xg01B?S2Y!x'7O1g01COS2Z!sD7Q1Yfffefdfcfbfaf`f_f^f]f\O?O!{w$!s$'i212fcpB0121O2i221F!s3$!sA$32t6!s4$3O2i242t5!s4$4O2i252t4!s4$5O2i262t3!s4$6O2i272s!s^%7O2i282s!sB%8O2i292a7!s4$9O2i2:2a!sP%:O2i2;2a!t0%;O2i2<2a!t0%<O2i2=2a!sl%=O2i2>2a2!s4$>O2i2?2t!s4%?O2i2@2t1!s4$@O2i2A2t0!s4$AO2i2B3ra'!s5$BO2i2C4junk!s6$CO2i2D2m!sa%Dg01DaS2[Q2AQ1HQ1q!#C1&IQ1e!#@2%0Q1YO3S2\!s6+2XQ!wt6e!#@9$!{]$!sQ$0g01GPS2]fdfeO2g02S1S2^!s_4dg02TES2_!s@40g02Q]S2`!s@3Q2>Q!#GZ+2Q11O1O2O1S2afeO5!s$$3g04V^S2bfef0!y95f[fZ!#=~%YfUfT!#68,!#=~D1OZ!ym%E2h!#@o$EO2i2F3ms!w>%Ff;O3f0!#>8~!#>8eQ!#={+!#=k0PQ1vQ!#=a6rO2Q1yO2S2cO2fqfp!#=T/vO2S2d!#<a+uQ!#==/uO2Q1}fw!#=8:uQ!#=$$eO2f7Q!#;B,Q26Q2eQ!#;00!wz,!#;0-2=f0Q2?fCQ2@Q!#9Z,Q!#9U'Q2CfuftfrfpfofnfmfkfjfsQ2DQ14Q!#9FAxO4Q2FO4ftO3fifl!#9A+!#90'jO2S2f!s5+i!#8X%Q2H!#8t1i!#905jO2O2S2g!sY&!#9-%2c!#6n&T!#7m}!s3,\!s3/]O1Q!#8&HuQ2Wfx!~}:xO4O1Q!#7n5x!#7n$hfg!#7r4!#7n2!|j$1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=O!#6s'!s-$?!s-&@!s-&A!s-&B!s-&CO2!|Q$!~C~!~CxQ!~C;s!~C+hO2frfq!~C0w!#Hq-v!~@'2dQ1}fx!~9;v!~9&i!~98i!~92V!~;+!~97D!~9@vfufsfq!~;&lfkft!~9Iy!~9'uO3fjfmfD!~94kO2Q2f!~,,g!}t2kO!#C~&!{z&DQ2h!}q6!}d~!}d$!s3'^!}qJDfvQ2Wfy!}q:yO4O1S2j!}t7y!}t%i!}v7!}t~!}tnQ!#A5:!#A$Ci!#A$3Q2]fhfiO2Q!#@v5hQ!#@q6Q!#@l6afi!#@T&Q2bfif0!#5v8!#@U%]!#WY'!#@WJ!#@O%!ux$E!s-&Ff?!#@B$!#4t~!#4tsS!#4t:u!#4t'kO2ftfs!#4t/!s?$l!#4O+x!#@90x!#@9$z!#4~:x!#4~%m!#4~7m!#4~1!wb,!#4~6F!#4~?xfwfufsfrfq!#Rk%v!#4~H{!#4~&wO3flfofF!#4~3mO2S2n!s5+lO!#@9:!s@%!s:1mO2O2S2o!#5F-FQ2k!#5F5!#5+u!s3'_!s3/`!#5FIFfxQ2Wf{!~6:{!#@9:{!#5C$kfj!#5G4!#5C~!#5Cf!}x~!}xK!~2LT!~2;v!~2+pO2fuft!~20z!#@$-y!#@$'lQ1}f{!~$;y!~$&q!~$8q!~$2!#6f+!~$7G!~$@yfxfvft!~&&ofnfw!~$I|!~$'xO3fmfpfG!~$4nO2Q2n!}t,o!}c2nO!#@$1GQ2p!|G'MQ2SfCO2!}Z~!}Z2!s3'a!}gJGfyQ2Wf|!}g:|!}g;|!}g%l!}i7!}g~!}gf!#?|\m!#?|7lfm!#?|8l!#?|Nm!#?|-mf0!vx9!#@&%a!#Y]'!#@+J!#?|8C!#?|$!#4g~!#4gjV!#4g:x!#4g'rO2fwfv!#4g/|O2S2s!#4B+{!#?s0{!#?s$}!#4q:{!#4q%t!#4q7t!#4q1!wW,!#4q6I!#4q?{fzfxfvfuft!#M{%y!#4qH~!#4q&zO3fofrfI!#4q3pO2S2u!s5+oO!#?s:!s@%!s:1pO2O2S2v!#59-IQ2r!#59/E!#59-!#4wu!s3'b!s3/c!#59IIf{Q2Wf~!~4:~!#59:~!#59$!#p4&!}C0!#59~!#59^!}w~!}wK!~$CW!~$&B!~$3y!~$+wO2fxfw!~$0}!#?i-|!#?i'sQ1}f~!}v;|!}v&x!}v8x!}v2!#6Q+!}v7J!}v@|f{fyfw!}x&rfqfz!}vHp+01@!}y'{O3fpfsfJ!}y4qO2Q2u!}m,v!}\2qO!#?l1JQ2w!}Y0F!}Y/!}L~!}L$!s3'd!}YJJf|Q2W!v&$!}\9!vE&!}_8!va'1Y!#hD%!}d2!}b~!}b^!#?m\q!#?m7p!y:%!#?m4p!#?mNq!#?m-qf0!#l8'!vr1!#?s$e!#rT3!#?uB!#?m8G!#?m~!#?mP!#4b9Y!#4b%D!#4b2{!#4b'yO2fzfy!#4b-!zW%2S2z!#4@+~!#?g0~O2Q1}p+01A!#4r:~!#4r%{!#4r7{!#4r1!wR,!#4r6L!#4r?~f}f{fyfxfw!#Me%|!#4rKB!#4r&}O3frfufL!#4r3sO2S2|!s5+rO!#?m:!s@%!s:1sO2O2S2}!#5:-LQ2y!#5:/H!#5:-!#4xu!s3'e!s3/f!#5:ILf~!#5:%B!#5:<B!#g7$~!#5=9B!#5=$q!}M7!#5=~!#5=V!~+~!~+bZ!~+&E!~+3|!~+'30O2f{fzfA!~+1A!#?k,!#:L$!#?n&z!}}&B!}}:!#:z%0O2S31!~$731!~$2!#6V+!~$7M!~$?!t;$f~f|fz!~,&uftf}!~'LC!~''~O3fsfvfM!~'4tO2Q2|!}w,}!}f2tO!#?w1MQ30!}c0I!}c/!}V~!}V$!s3'g!}cJM!wv&!}f$C!}f=C!#?z=C!}c%r!}e7!}c~!}cV!#?r\u!#?r7tfu!#?r8t!#?rNu!#?r-uf0!#`o'!vl1!#?x$i!$9c6!#?z?!#?r8K!#?r~!#?rG!#4c9\!#4c%G!#4c2~!#4c'2O2f}f|fC!#4c0CO2S33!#48/B!#?l/!#4f$!#?o&D!#4p=B!#4p%4!#4p74!#4p1!wP,!#4p6O!#4pBBp+01Af~f|f{fz!#Mt$!}M&!#4vIE!#4v%!so$O3fufxfO!#4y3vO2S35!s5+uO!#?~:!s@%!s:1vO2O2S36!#5A-OQ32!#5A/K!#5A-!#5#u!s3'h!s3/i!#5AIO!xG&W!vP$!#5A<E!#5A=E!#5A$!}W8!#5A~!#5AN!~0~!~0Y]!~0&H!~02!{J$!~3+7O2f~f}fDf@!~3/D!#?p1C!~0'33!}~&E!}~>C!}~&8!}~88!}~2!#6R+!}~7P!}~C!~',@f}!~'&xfw!}K$!~%LF!~%-BO3fvfyfP!~%4wO2Q35!}u+36!}d2wO!#?|1PQ37!}a0L!}a/!}T~!}T$!s3'j!}aJP!x&&!}a$F!}a=FO4O1S39!}d:F!}d%u!}f7!}d~!}dN!#?wGj!#?^3xfy!#?^8x!#?^Ny!#?^-yf0!#Rn%!vM3!#?d$m!$6_8!#?f=!#?^8O!#?^~!#?^>!#4K9_!#4K%J!#4K5B!#4K':O2!}}$!~;%FfB!#4Q-FO2S3;!#3~/E!#?^3E!#?^'G!#4^=E!#4^%<!#4^7<!#4^1!wN,!#4^6R!#4^BEp+01Dp!#4c+~f}!#Ma$!}5&!#4aIH!#4a,DO3fxf{fR!#4a3!vf$=!s5+xO!#?d:!s@%!s:1yO2O2S3>!#5%-RQ3:!#5%/N!#5%-!#4gu!s3'k!s3/l!#5%IR!xM&W!vP$!#5%<H!#?d=H!#4~$!}[7m!#4~~!#4~F!~-~!~-P`!~-&K!~-6C!~-+?!~-%!#HH%GfCf?!}a,G!#?Y1F!#?Y';!}y&H!}y>F!}y&@!}y8@!}y2!#6K+!}y7S!}yCFp!}~'!s5$!#4N%!#cf$zp+01D!}|LI!}|-EO3fyf|fS!}|4zO2Q3=!#?_+>!}_2zO!#?_1SQ3?!}\0O!}\/!}O~!}O$!s3'm!}\J!#>u$!}\&I!}\=I!}\>I!}\%!#<;7!}\~!}\F!#XM\}!#XM7|f}!#?m8|!#?mN}!#?m-}f0!#Re'!v`1!#5>$q!$$36!#?u?!#?m8S!#?m~!#?m5!#4\9b!#4\%M!#4\5E!#4\'A!#4\$D!~F$fIfE!$2<&!z,%2S3B!#41/H!#?d3H!#?d'J!#4i=H!#4i%C!#4i7C!#4i1!wC,!#4i6U!#4iBHp+01Gp!#4n/!#76$p!#MX&p!}C%!#4oIK!#4o,GO3f{f~fU!#4o3|O2S3D!s5+{O!#?m:!s@%!s:1!vt$S3E!#57-UQ3A!#57/Q!#57-!#4uu!s3'n!s3/o!#57IU!xV&W!vP$!#57<K!#57=K!#57$!}Y5qfp!#57~!#57>!}~~!}~Gc!}~&N!}~6F!}~+F!}~%!#HF$fJfF!$2:&p!}O$!#?\0I!#?\'B!}q&KO1f>!}q:I!}q&G!}q8G!}q2!#68+!}q7V!}qCIp!}v'Fp!#4F'p!#cP-!#LW$!}qLL!}q-HO3!~X%@fV!}t4}O2Q3D!#?e+E!}W2}O!#?e1VQ3F!}T0R!}T/!}G~!}G$!s3'p!}TJV!x9&!}T$L!}T=L!}T>L!}T%!#<16q!}T~!}T>!#?]G~!#?D2p!#8Y&B!#?J7!sE$!#?MM!sp%!#?P+!s6$f0p!#G\0!#?a0!vT%u!$#m8!#?a=!#?Y8W!#?Y~!#?Y+!#4P9e!#4P%P!#4P5H!#4P'H!#4P$Gp+01FfLfH!$2$&!yp%2S3I!#3}/K!#?P3K!#?P'MO1f@!#4]9K!#4]%J!#4]7J!#4]1!w8,!#4]6X!#4]BKp+01Jp!#4b/!#XJ+!#MO,p!}4%!#4cIN!#4c,JO3f~p!yi$X!#4c2p!$54%3K!#4u'~O!#?\:!s@%!s:0!sf&O2S3L!#51-XQ3H!#51/T!#51-!#4ou!s3'q!s3/r!#51IX!xe&W!vY$!#51<N!#fQ$M!#549N!#54$}!#JC6!#54~!#546!~#~!~#>f!~#&Q!~#6I!~#+N!~#%!#H3$fMfI!$1{&p!}P$!#?Q0L!#?Q'I!}r&NO1fAf=!}r8L!}r&O!}r8O!}r2!#6-+!}r7Y!}rCLp!}w'Ip!#4G'p!#cC4!}w$J!}rLO!}r-KO3p!~\'CfY!}u7AO2Q3K!#?]+L!}X5AO!#?`1YQ3N!}U0U!}U/!}H~!}H$!s3's!}UJY!w3$!}U&O!}U=O!#?`=O!}R%~!}T7!}R~!}R6!#?XF39!#?X6!ym$F!#?X;E!#?XQF!#?X1F!#?X$!#9t1!#RU-~!#y1-fvfy!#tm8!#?l=!#?d8[!#?d~!#4Z:h!#4Z%S!#4Z5K!#4Z'P!#4Z$Jp+01IfOfK!$1r&!yk%2S3Q!#4//N!#?[3N!#?['PO1fCf?!#4g7N!#4g%R!#4g7R!#4g1!w,,!#4g6[!#4gBNp+01Mp!#4l/!#XA+!#MN1L!#4gKQ!#4g,M!#4g$!yT$Ef[!#4g6CO2S3S!s8/BO!#?a9!sC,!s=4CO2O2S3T!#55-[Q3P!#55/W!#55-!#4su!s3't!s3/u!#55I[p!xn%W!vb$!#55<Q!#55=QO4Q1Yp!#JO=!#5;~!#5;-!}z~!}z5i!}z&T!}z6L!}z+U!}z%!#H9$fPfL!$1d&p!}K$!#?V0O!#?V'Q!}m&QO1fDf@f<!}m6O!}m&V!}m8V!}m2!#5v+!}m7\!}mCOp!}r'Lp!#4B'p!#c54!}r$M!}mLR!}m-N!}m%!#qv$f\!}m7DO2Q3S!#?V+T!}J5DO!#?V1\Q3U!}G0X!}G/!}:~!}:$!s3'v!}GJ\!w3$!}G&R!}G=R!#J,$W!}J:R!}J+!#<28!}O$!}M~!}M-!#pk[p+01J!#pn6p!z:'J!#?v;I!#?vQJ!#?v1J!#?v$!#:<6!#@2?!v|%}!#g$6!#@2?!#@&8_!#@&v!#4}9k!#4}%V!#4}5N!#4}'X!#4}$Mp+01LfRfN!$2>&p!z3$2S3Y!#4R/Q!#?y3Q!#?y'SO1!$2P$!#525Q!#52%Z!#527Z!#521!vz,!#526^!#52BQp+01Pp!#57/!#Xj+!#Mv1O!#52KT!#52,P!#52$!yR$Hf^!#526FO2S3[!s8/EO!#?y=!sC%!s=4FO2O2S3\!#5X-^Q3X!#5X/Z!#5X-!#5>u!s3'w!s3/x!#5XI^p!xn%W!vb$!~y=T!#?y=T!#5U'!#JkBy!#5[~2:!#?zq!}r:l!}r&W!}r6O!}r+]!}r%!#HO$fSfO!$2&&p!}C$!#?q0R!#?q'Y!}e&TO1!$2/$f;!}e4R!}e&^!}e8^!}e2!#5c+!}e7_!}eCRp!}j'Op!#4:'p!#cV4!}j$P!}eLU!}e-Q!}e%!~O$If_!}e7GO2Q3[!#?q+\!}B5GO!#?q1_Q3]!}?0[!}?/!}2~!}2$!s3'y!}?J_!w3$!}?&U!}?=U!}?>U!}?+!#U1F!}B~12:!#XKGM!#?S6!yy$N!#?S;M!#?SQN!#?S1N!#?S$!{/7!#?gE!vc'p+01B!#g#8!#?g=!#?_8c!#?_m!#4b9n!#4b%Y!#4b5Q!#4b'_!#4b$Pp+01OfUfQ!$20&p!ys$2S3`!#47/T!#?V3T!#?V'VO1!$2B$f=!#4o3T!#4o%a!#4o7a!#4o1!vo,!#4o6a!#4oB!~{$!#SA$p!#Mq/!xp,!xk,R!#4oKW!#4o,S!#4o$!yP$Kfa!#4o6IO2S3b!s8/HO!#?V=!sC%!s=4IO2O2S3c!#5=-aQ3_!#5=/]!#5=-!#4{u!s3'z!s3/{!#5=I!}I$T!#5=%W!#5=<W!#5==W!#5='!#JFI}f|!#5Cz!}j~o!}j&Z!}j6R!}j+d!}j%!#G|$fVfR!$1t&p!};$!#?N0U!#?N'`!}]&WO1!$1y$f>f:!}]2U!}]&!%y=73!%y=2!#5P+!}]7b!}]CUp!}b'Rp!#42'p!#cI4!}b$S!}]LX!}]-T!}]%!~G$Lfb!}]7JO2Q3b!#?N+c!}:5JO!#?N1bQ3d!}70^!}7/!}&~!}&$!s3'|!}7Jb!w3$!}7&X!}7=X!}7>X!}7+!#T\N}!}:y!#?OGW!#?O6!|B$R!#?O;Q!#?OQR!#?O1R!#?O$!#RN+!#9q6!#?c;!vi2!v}$!#\L=!#?c=!#?[8g!#?[d!#4f9q!#4f%\!#4f5T!#4f'f!#4f$!w0$RfXfT!$22&p!yw$2S3g!#4;/W!#?R3W!#?R'YO1!$2D$f@f<!#4s1W!#4s%h!#4s7h!#4s1!vd,!#4s6d!#4sB!|c$Vp!#4x/!xn2!xi,U!#4sKZ!#4s,V!#4s$!yN$Nfd!#4s6LO2S3i!s8/KO!#?R=!sC%!s=4LO2O2S3j!#5A-dQ3f!#5A/`!#5A-!#5#u!s3'}!s3/~!#5AIdp!xn%!w\$Z!#5A<Z!#f\$k!#5D9Z!#5D'!#JCJ!}^-!#5Jr!}eur!}e&]!}e6U!}e+l!}e%!#Gs$fYfU!$1p&p!}6$!#?M0X!#?M'g!}X&ZO1!$1u$!#J-$!sT2!}X%!%xQ73!%xQ2!#5@+!}X7e!}XCXp!}]'Up!#4,'p!#bu4!}]$V!}XL[!}X-W!}X%!~B$Ofe!}X7MO2Q3i!#?M+j!}55MO!#?M1eQ3l!}20a!}2/!|}~!|}$!s3&p!{:$!}5Iep!xK%!w4$[!}5=[!#?P=[!}2+!#TTO!}7%!}2q!#ph_V!#ph:!vp$V!#?j;U!#?jQV!#?j1V!#?j$!#H'+!{W7!#?~;!w02!wD$!#N+G!#?~?!#?v8k!#?v[!#5-9t!#5-%_!#5-5W!#5-'n!#5-$Vp+01Uf[fW!$2D&p!z<$2S3o!#4[/Z!#?m3Z!#?m'\O1!$2V$!#f6$!s^2!#5;$p!#5;7p!#5;1!vY,!#5;6g!#5;BZp+0!|D%!#5@+!xl2!xg,X!#5;K]!#5;,Y!#5;$!yL$Qfg!#5;6OO2S3q!s8/NO!#?m=!sC%!s=4OO2O2S3r!#5a-gQ3n!#5a/c!#5a-!#5Gx!s6-A!s62B!#5gIgp!xw%!w[$]!#33<]!#5g=]!#5g'!#cGU!#5gj!}Zlu!}Z&`!}Z6X!}Z+s!}Z%!#H'$f\fX!$1|&p!}'$!#?b0[!#?b'o!}M&]O1!$2%$!#J>$!sT2!}M%tO2f8!}M4!%x@2!#5&+!}M7h!}MC[p!}R'Xp!#3z'p!#c%4!}R$Y!}ML^!}M-Z!}M%!~7$Rfh!}M7PO2Q3q!#?b+r!}&5PO!#?b1hQ3s!}#0d!}#/!|r~!|r1!s6-C!}&Jhp!xT%!yS$^!}&=^!#Iz$u!},:^!},+!#TnJ!}2-!},i!#X6Gk!#?J6!u-$Z!#?J;Y!#?JQZ!#?J1Z!#?J$!t4$!#H,+!{D7!#Rn@!#R1$p!#M~X!#?^=!#?V8o!#?VR!#4q9w!#4q%b!#4q5Z!#4q'v!#4q$!vB%f^fZ!$1p&p!ys$2S3w!#4F/]!#?M3]!#?M'_O1!$2&$!%<p-!s^+!#4~$xO2f:!#4~3!%{H2!vN,!#4~6j!#4~B!t@$\p!#5'/!xj2!xe,[!#4~K`!#4~,\!#4~$!yJ$Tfj!#4~6RO2S3y!s8/QO!#?M=!sC%!s=4RO2O2S3z!#5L-jQ3v!#5L/f!#5L-!#52~!s61D!s62E!#5RIjp!y$%!wZ$`!#5R<`!#?V=`!#5O'!#cITF!#5Ob!}Rcx!}R&c!}R6[!}R+{!}R%!#G[$f_f[!$1P&p!|{$!#?E0^!#?E'w!}E&`O1!$1U$!%</-!sT+!}E%|O2f;!}E4|!}E07!#4o,!}E7k!}EC^p!}J'[p!#769!#71+\!}ELa!}E-]!}E%!~/$Ufk!}E7SO2Q3y!#?E+z!|z5SO!#?E1kQ3{!|w0g!|w/!|j~!|j:!s6-F!|zJkp!x]%!w2$a!|z=a!|z>a!|z+!#mJU!|za!#?CGu!#?C6!{N%!#?C;]!#?CQ^!#?C1^!#?C$!#9a+!#Gk+!#?WE!vf2!zv$!#CGUp!#?WH!#?O8s!#?OI!#4r9z!#4r%e!#4r5]!#4r'}!#4r$!v@%faf]!$1`&p!yn$2S3~!#4G/`!#?F3`!#?F'bO1!$1r$!%<R-!s^+20O2S40O2f=!#5#240!#5#/9!vF1!#5&6m!#5&B`p+01_p!#5//!xk2!xf,^!#5&Kc!#5&,_!#5&$!yK$Wfm!#5&6UO2S41!s8/TO!#?I=!sC%!s=4UO2O2S4!#5P/mQ3}!#5P/i!#5P,p!#56~!#56-!s6-G!s62H!#5VImp!y4%!}A$c!#5V<c!#5V=c!#5V'!#JL;!}s=!#5VZ!}MZ{!}M&f!}M6^!}M'43!}M%!#4l$fbf^!$1C&p!|v$!#?A0a!#?A'~!}@&cO1!$1H$!%;l-!sT+!}@%4O2f>!}@4!%wB0:p!#4e26!}C6n!}CCap!}H'^p!#759!#70+_!}CLd!}C-`!}C%!z9$Xfn!}C7VO2Q41!}4+4!|x6VO!#?G1nQ43!|u0j!|u2!|e~!|e=!s6-I!|uJnp!xi%!w-$d!|u=d!|u>d!|u+!#TH@!|z8!|uY!#pJ_b!#pJ:!zN$b!#?a;a!#?aQb!#?a1b!#?a$!{\,_p!#H4/!#?u@!xE$!w#,!{z$!#5$Pp!#?uY!#?m8w!#?m@!#5=9}!#5=%h!#5=5`!#5='5!#5=$!v>%fdf`!$1r&p!z,$2S46!#4j/c!#?d3c!#?d'eO1!$2+$!%<f-!s^+!#5J$7O2f@!#5J37!#5J/<!vD:8!#5P5p!#5PBcp+01!y'$!#5U+!xr2!xm,a!#5PKf!#5P,b!#5P$!yR$Zfp!#5P6XO2S48!s8/WO!#?m=!sC%!s=4XO2O2S49!#5v-pQ45!#5v/l!#5v1!#5V~!#5V'!s6-J!s62K!#5vIpp!y=%!ve$f!#3Z<fO4O1S4:!#5y9f!#5y'!#cMJ!}}-!#5yR!}HQ~!}H&i!}H6a!}H+;!}H%!#4e$fefa!$1U&p!|q$!#?_0d!}E'46!};&fO1!$1Z$!%;z-!sT+!};%<O2fA!};4!%wC0=p!#4^;9f5!}>4q!}>Cdp!}C'ap!#779!#72+b!}>Lg!}>-c!}>%!~$$[fq!}>7YO2Q48!#?h+9!|s5YO!#?h1qQ4;!|p0m!|p2!|`~!|`=!s6-L!|pJqp!xr%!|p$g!|p=g!#?h=g!|m+!#mAO!|r%!|mQ!#?`F4:!#?D6ep!{o$!#?D:e!#?DQf!#?D1f!#?D$!t4$!{=,!sA$!#?XE!#?S1!{[$!#4YUp!#?X`!#?P8{!#?P7!#4}8!su$!#5$%k!#5$5c!#5$'=!#5$$!v?%fgfc!$1O&p!yg$2S4!#op0f!#?J3f!#?J'hO1!$1a$!%<U-!s^+!#55$?O2fC!#553?!#55/?!vE<f;f7!#553s!#55Bfp!y$'!#5:+!xv2!xq,d!#55Ki!#55,e!#55$!yG$]fs!#556[O2S4@!s8/ZO!#?M=!sC%!s=4[O2O2S4A!#5[-sQ4=!#5[/o!#5[1!#5;~!#5;'!s6-M!s62N!#5[Isp!y@%!}3$i!#5[<i!#5[=i!#5['!#cOE!}~3!#5[J!}:KB!}:&l!}:6d!}:+B!}:%!#4X$fhfd!$1/&p!|c$!#?<0g!#?<'>!},&iO1!$14$!%;`-!sT+!},%CO2fD!},4!%vs0@p!#4Q:f<f8f4!},2t!},Cgp!}2'dp!#7&9!#6}+e!},Lj!},-f!},%!}o$^ft!},7\O2Q4@!#?<+A!|b5\O!#?<1tQ4B!|_0p!|_2!|O~!|O=!s6-O!|_Jtp!xr%!{g$j!|_=j!#I-$D!|b:j!|b+!#m8J!|g-!|bI!#?7GD!#?76i!tp%!#?7:i!#?7Qj!#?71j!#?7$!t4$hp!{=0!#?KE!#?F1^p!vbYp!#?Kb!#?:8p+01@!#?=-!#4x<D!#4x%n!#4x5f!#4x'E!#4x$!v7%fjff!$16&p!wj%S4F!#4M/i!#?43i!#?4'kO1!$1H$!%;h-!s^+!#5,$GO2fF!#5,3!%z/0Bp!v=;f>f:f6!#5,1v!#5,B!xx,!#52+!xn2!#?>+g!#5,Kl!#5,,h!#5,$!ua$`fv!#5,6^O2S4H!s8/]O!#?4=!sC%!s=4^O2O2S4I!#5S-vQ4E!#5S/r!#5S1!#53~!#53'!s6-P!s62Q!#5SIvp!y@%!|o$l!#5S<l!#?4=l!#5P'!#{lTR!#5PB!}%BE!}%&o!}%6g!}%+J!}%%!#4?$fkfg!$0e&p!|R$!#>{0j!#>{'F!|t&lO1!$0j$!%:j-!sT+!|t%KO2fG!|t4K!|t0!|%$!#487f?!#I+$!|t0w!|tCjp!|y'gp!#6i9!#6d+h!|tLm!|t-i!|t%!}^$afw!|t7_O2Q4H!#>{+I!|Q5_O!#>{1wQ4J!|N0s!|N2!|>~!|>=!s6-R!|NJwp!xr%!{G$m!|N=m!|N>m!|N+!#;P1!|SG!|NA!#oc_n!#oc:m!sD%!#?4:m!#?4Qn!#?41n!#?4$!t4$lp+01kp!{S0!#?H@!#?C1!$1@$p!$1>\!#?HZ!#?4<D!#?4$!#5$9G!#5$%q!#5$5i!#5$'L!#5$$!v%%fmfi!$0s&p!yg$2S4M!#4U/l!#?'3l!#?''nO1!$1,$!%;=-!s^+!#55$NO2fI!#553N!#55/E!v/<!%;P%5!#55/y!#55B!xj,!#5:+!x`2!#?5+j!#55Ko!#55,k!#55$!yE$cfy!#556aO2S4O!s8/`O!#?'=!sC%!s=4aO2O2S4P!#5[-yQ4L!#5[/u!#5[1!#5;~!#5;'!s6-S!s62T!#5[Iyp!y@%!|R$o!#3W<o!#5[=o!#5['!#{1O!}h%!#5[:!|p9H!|p&r!|p6j!|p+Q!|p%!#3x$fnfj!$0>&p!#5S%!|5/m!#>r'M!|c&oO1!$0C$!%:6-!sT+!|c%RO2fJ!|c4!%u]0Fp!#3q:!%:V%6OOf2!|c+z!|cC!#6T+jp!#6J9!#>|+k!|cK20!|c-l!|c%!}M$dfz!|c7bO2Q4O!#>r+P!|@5bO!#>r1zQ4Q!|=0v!|=2!|,~!|,=!s6-U!|=Jzp!xr%W!vW$!|=<20!|==!w6$!{r%!$+MTV!|=9!#>j^22!#Xk$S!#>m521!sG%!#>m921!#>mP22!#>m022f0!t4+0p+01op+01np!#?%H!#>|1!{l$!#opJ!#?%n!#>m<H!#>m$!#4r0J!#4r%t!#4r5l!#4r'T!#4r$!us%fpfl!$/s&!yY%2S4U!#4G/o!#>d3o!#>d&21O1!$0,$!%:O-!s^+!st%VO2fL!#5#3!%xo0H!uy=!%:b%OOf4!#5#'|!#5#B!x\,!#5++!xR<m!#5#K2!#5#,n!#5#$!y7%f|!#5#6dO2S4W!s8/cO!#>d=!sC%!s=4dO2O2S4X!#5M-|Q4T!#5M/x!#5M1!#5,~!#5,'!s6-V!s62W!#5MI|p!y@%W!v}$Q4S!#5192!#51'!}>V!#512!|C0K!|C&u!|C6m!|C+Y!|C%!#3=$fqfm!$-n&!{l%!#>7/20!#>7'U!|6&2O1!$-s$!%8x-!sT+!|6%ZO2fM!|64!%ss0Ip!#36:!%9@&OOf5Q2=f1Q2?f}!|661!|6-!#5q,mp!#5g9!#>A+n!|6L3!|6-o!|6%!|x$gf}!|67eO2Q4W!#>7+X!{k5eO!#>71}Q4Y!{h0y!{h2!{X~!{X=!s6-X!{hJ}!xr&!{h$3!#<;<3!#>7=3!|++!$';O!|1%!|+1!#>/_6!#>/$[!#>/65!sG%!#>/:5!#>/Q6!#>/16!#>/$!t4$4!v2$p+022p!#>CH!#8j1!{i$!#nhJ!#>Cn!#>/<L!#>/$!#4d&M!#4d%w!#4d5o!#4d%!#4a$!ue%fsfo!$-O&!yH%2S4\!#46/2!#=~2!#e@$!z^$4O1!$-a$!%8`-!s^+!#4n$]O2fO!#4n3]!#4n/Kp!#A0:!%8s&OOf7Q2=f3Q2!uC$@!#4q-g01HnS4^Q!#Nm'x!uv520!#7\'!%l-%!xe%ftfp!$#6&!uJ%!#7\03!#7\'\!ul&5O1!$#;$!%0r-!sT+!ul%`O2fP!ul4`!ul0Lp!x^<!%1:%OOf8Q2=f4!ul&A!ul,!ub$IQ2Bf5!#7`-!{J,1p!{@:!#7o'22!#7`K7!#7`+23!#7`$!{}$!|4$B!#7c6iO2!s5/hO2S4a!#@s<hO2O2S4b!s@5i!#811!t@$!xG01!xG&!#8F/}!#8F1!#7^g!s6-Y!s62Z!s62[!s62\!#8FHp!$9s%24!#8I%7!#6U<7!#8I=7!#8I'!#|MO!#4c$!#8I-S4c!#8La:!#8L$d!#8L69!sG%!#8L:9!#8LQ:!#8L1:!#8L$!t4$8!v5$p+026p!#8`H!#8[1!|U$!#h$J!#8`n!#8L8S4ef1O3!,4Q$i2G2ms!s?$G!~u&4!~u/!uZ,!uU$!#;2?21!~uL6!~u-2!~u%!#;o+A!~u+4a!~i/!+zH&!~f8!sC%4b!~O2AQ4!%wc0|!~=2!#C,w!~MS!~=IA!wW$!~=&6Q4[!}y:6!}y+!ywV!#CD1!#8x+4c!~'&4!&s&&z!#;r52!#>j-!{~&fvfr!$-,&!tn%!#;o05!#>g35!#>g'7O1!$-<$!%7z-!s^+!#;y$fO2fR!#;y3f!#;y/Np!#Ac:!%85&OOf:Q2=f6!#;y%!+pf/f0Q2Bf7!|$/!~p,!{+%p!~f>25!|$L:!|$-6!|$%!#3K+E!#;w6lO2S4g!s8/k!|7?!sC%!s=4l!#7Z$h!|N2E!xL04!#;w5p!}h$2!{{u!s6-\!s62]!s62^!s62_!|cME!x:$!|c&:Q4d!|c::!|c+!#7pU!|c/!yX,!#9O+5p!#9E9!#6n'26!yXL;!yX-7!yX%lp!zQ'F!yX7mO2Q4!+w0&HQ4h!y55mO!#B'4F!y205!y2:B!y22!xz~!xz=!s6-`!y2MF!wl$!y2&;!#@7<;!#B-=;!yN+!$#GO!yS%!yN,!#B#_>!#B#$i!#B#6=!sG%!#B#:=!#B#Q>!#B#1>!#B#$!t4$<!v-$p+02:p!#B;H!#6N02!#Q6,p+!$'=V!#B;Z!#B#8!#;M%~!#;M56!#;M/!uL%fzfv!#x]&p!#F<%!#:m-9!#;M39!#;M';O1!#xl$!%%Z-!s^+!#;M$jO2fV!#;M3j!#;M/Rp!#Dd:!%%z&OOf>Q2=f:!#;M%G!#;M2Cp!x/0!#4n+!#G:1!w},8!#4iK=!#4i,9!#4i$np!#QI&H!#4i5!up%k!#4{-o!#;C>o!#;C720!#;C$l!#571I!xB08!#579E!#571!#4_w!s6-a!s62b!s62c!#57LIp!#5/$Wp+02>Q4i!#4s9>!#4s'!}4V!#4s,!x,41O2Q4k!#9p+l!wb51!#9p5J!w_09!w_:F!w_2!wO~!wO=!s6-d!w_MJp+02<!w_&?!#8$<?!#9p=?!w{+!#zJO!x$%!w{'!#9n_!+At$4m!#9n6A!sG%!#9n:!'BRQ2!'BR12!'BR$!t4%@!v+$p+02>p!#:&H!#4~16p!#fyM!#:&n!#9n>p+01C!#9q5:!#9q/!uO%f~fzfv!#9O+>!#9q1=!#9q3=!#9q'?O1fr!#9s+!s^2!#7#$nO2fZ!#9q3n!#9q/Vp!#<V:!%<o&OOfBQ2=f>!#9q%K!#9q1!#3A03O!#a^-22!#8E=23!#8E8!tg$S4o!#3d1M!vn0<!#3d9I!#3d1!#34w!s6-e!s62f!s62g!#3dLM!xF$!#3d%BQ4m!#3H9B!#3H&!{cW!#3H'!#8%%o!wF55!#8%5N!wC0=!wC:J!wC2!w3~!w3=!s6-h!wCMNp+02!+FI%2!+FI<2!+FI=2C!w_+3!wdU!w_%!#8#_!+/7$4p!#8#6E!sG%!#8#:!':yQ2!':y12!':y$!t4%D!v&$p+02Bp!#8;H!#861:p!#fTM!#8;n!#8#BG!#8#5>!#8#/!uO+1Cf~!#_q&p!#<B%!#7J-A!#8&3A!#8&'CO1!#`'$!$f`-!s^+!#8&$qO2f^!#8&3!,+]0Zp!#:j:!$fs&OOfFQ2=fB!#8&%O!#Ju2!#7\56!#7\87!#3<5Q!vH0@!#3<9M!#3<1!~dx!s6-i!s62j!s62k!#3<LQ!wu$!#3<%FQ4p!~x:F!~x+!{=V!~x&!vw/R!vw0A!vw:N!vw2!vg~!vg=!s6-l!vwMRp+02D!vw&G!#5I<G!#75=G!w;+7!w@UO?O4!#73_J!#73$r!#736I!sG%!#73:!'26Q2!'2612!'26$!t4%Hp+02Gp+02Fp!#7GH!#7B1>p!#[`M!#7Gn!#73B!+1Z52B!#73/!uO+!$jH$C!#[Z&p!#;Q%!#6V-!+<b32!+<b'2GO1!#[l$!$Ty-!s^+!#76$sO2fb!#763s!#76/^p!#9y:!$UA&OOfJQ2=fF!#76%S!#762!|-'T!um0C!~_:P!~_2!~?~!~?,!s6-m!s62n!~_MU!w?$!~_&JQ4r!~C:J!~C+!zbVO?O4p,5Hlawsg01ILQ2A!-2o%!t8&Cl!-'q%p,3envp,5framep,6clientO8!,u{$Jd!sa83envO5S4t!sL%L?!sL@u!sL%MV!tR@O5S4v!sP%O3!ss:4S4w!sI%PK!uJKO7S4x!s[%Qh!s[CO6S4y!sS%S@!uK@z!sL%TW!sL<!tO+6S4{!sT%V6!-7>&Cl!sE+3S4|!sE%WT!sE9}!sE%Y3!sE9~!sE%ZQ!sE850!sE%\0!vMB!xi'6S51g01]N!uPD!sZ,7S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>!#:1_O!$qK92N!sD%!#:-:N!#:-QO!#:-1O!#:-$!t4$Mp+02Lp+02Kp+02Jp!#:GC!#:B1Cp!#[}R!#:Gi!#:-B!'vZ52G!#:-/!uO+!$W[$!%1n&!#9g&K!#:11J!#:13J!#:1'LO1p+01@f{fw!$C;-!sa+20O2S5?O2fg!#:425!%ID0cp!#=#:!$CN&OOfOQ2=fK!#:4%X!#:414tQ5>Q1IQ4uQ5=!za`S!za;R!sD%!za;R!zaRS!za2S!za%!t4$Qp+02Pp+02Op!zuI!zp2!{+$!#R_O!zuj!zaC!'Zd52K!za0!uO+!$EP$!zf%!z?,O!za2!'ec32!'ec'2P!za%D!zf0!sd2!zd%@O2fk!zd4!+L[0gp!}X;!$K6&OOfSQ2=fO!zd&\!zd3!z[$1IQ4vQ5<!zd`W!zd;V!sD%!zd;V!zdRW!zd2W!zd%!t4$Up+02Tp+02!{g%p!zxD!zs2!{/$!#J8O!zxj!zdCX!zd6O!zd0!uO+!$8E$!zi%!zB,!'I]12R!zd4R!zd+T!zd%H!zi3!sg2!zg%AO2fo!zg4A!zg0kp!}^;!$Ry&OOfWQ2=fS!zg&`!zg3!z^$1IQ4wQ5!'\H_2[!zg;Z!sD%!zg;Z!zgR[!zg2[!zg%!t4$Yp+02Xp+0!#IB$!z{F!zv2!{2$!#>lJ!z{o!zgC!''05!z:%!zg+!uO+!$'_$!zl%!zE,W!zg2V!zg4V!zg+X!zg%L!zl6!sj2!zj%BO2fs!zj4B!zj0op!}d;!%@7$f_OOf[Q2=fW!zj&d!zj3!za$1IQ4xQ5:!zj`_!zj;^!sD%!zj;^!zjR_!zj2_!zj%!t4$!t>$\p+02[p!z~I!zy2!#H6$p!#Fl\!z~[!zjC!&gQ52W!zj0!uO+!#xX$!zo%!zH,[!zj2!&r032!&r0'2\!zj%P!zo9!sm2!zm%CO2fw!zm4!%^?0sp!}j;fo!zo%OOf_Q2=f[!zm&h!zm3!zd$1IQ4yQ59!zm`c!zm;!yk$c!zm<b!zmRc!zm2c!zm%!s2$!sG$`p+02_p!{%I!z|2!{8$!#>~J!{%o!zmCd!zm6[!zm0!uO+!#oC$!zr%!zK,!&W#12^!zm4^!zm+`!zm%T!zr<!sp2!zp%DO2f{!zp4D!zp0wp!}p;!#Ns$fgOOfcQ2=f_!zp&l!zp3!zg$1IQ4zQ5!'&'_2g!zp;f!sD%!zp;f!zpRg!zp2g!zp%!t4$ep+02dp+02cp!{+I!{#2!{;$!#?/J!{+o!zpC!&895!zC%!zp+!uO+!#f}$!zu%!zN,c!zp2b!zp4b!zp+d!zp%X!zu<!sp2!zp%!%a4%!&8Q35E!zs0{p!}v;!#Vj&OOfgQ2=fc!zs%20!zs3!zj$1IQ4{Q57!zs`k!zs;j!sD%!zs;j!zsRk!zs2k!zs%!t4$ip+02hp+02gp!{/I!{&2!{>$!#?8J!{/o!zsC!%uN52c!zs0!uO+!#[_$!zx%!zQ,g!zs2!&#e32!&#e'2h!zs%\!zx<!sp2!zs%!+c}%!%us35F!zs/!{>$p!}|;!#V|&OOfkQ2=fg!zv&4!zv3!zm$1IQ4|Q56!zv`o!zv;n!sD%!zv;n!zvRo!zv2o!zv%!t4$mp+02lp+02kp!{2I!{,2!{A$!#?AJ!{2o!zvB20!zv6g!zv0!uO+!#[q$!z{%!zT,!%eO12j!zv4j!zv+l!zv%`!z{<!sp2!zv%G!zS%H!zv4G!zv3Dp!~#>!#W6&OOfoQ2=fk!zy&8!zy3!zp$1IQ4}Q5!&PG_33!zy:32!sD%!zy:32!zyQ33!zy133!zy$!t4%1p+03!{0$op!{5I!{02!{D$!#?JJ!{5o!zyC4!zy6k!zy0!uO,0!z~,!zW,o!zy2n!zy4n!zy'30!zy%d!z~<!sp2!zy%!+fF%!%Gt35H!zy3Hp!~&>!#WH,OOfsQ2=fo!z|&<!z|3!zs$1IQ4~Q5!$0F_37!z|;6!sD%!z|;6!z|R7!z|27!z|%!t4$5p+034!{:$!{8J!{32!{G$!#?SJ!{8o!z|C8!z|6!%8W/!uO-4p!{%+!zZ+33!z|13!%8]332!z|+4!z|%h!{%<!sp2!z|%I!zY%!%6+35I!z|3Lp!~,>!#WZ0OOfwQ2=fs!{#&@!{#3!zv$1IQ50Q53!{#`;!{#;:!sD%!{#;:!{#R;!{#2;!{#%!t4$9p+038p+037p!{;I!{62!{J$!#?\J!{;o!{#C<!{#5!zR%!{#'!uO,!#\O$!{+%!z],7!{#26!{#46!{#+8!{#%l!{+<!sp2!{#%!%~p%T!{#4J!{#3Pp!~0>!#Wl3OOf{Q2=fw!{&&D!{&2!zy%1IQ51Q5!$PX_3?!{&;>!sD%!{&;>!{&R?!{&2?!{&%!t4$=p+03<p+03;p!{>I!{91!{M$!#?eK!{>o!{&C@!{&67!{&0!uO+!#\a$!{/%!z`,;!{&2:!{&4:!{&+<O!#tv+!{/8!sp2!{&%K!z_%X!{&4K!{&3Tp!~3>!#W~3OO!{1$Q2=f{!{,&H!{,31Q52g01^n!uB/IQ1JQ1Y!vO,:O2S5LO2Q1UQ5Lg01_aQ1?O1O2!#pG$Cp!y_0!yZ$!yU7!#5h+<Q!$ugI3A!$ug+3=O!#6M+!wx$!-1I$!$8O%!t>'6p+02!+[xK3B!t/->O3S5!,Ci53!$d1&S5!+x>$!|1&O7!tM$!$9p%!|>92M!ug&VQ1dO1S5O!s\$g01emS5PQ2Ag01gDS5Qp+03!t<$>O!uY,MO4!sT%haS5R!$C8$2M!wm$g01j3S5S!$Un&!}<%MO3!sB%`JS5T!sW'!t}$Q5N!st$Q1cQ14Q14g00X^S5UQ1dQ2E!#4i$!$<p%Q1g!vX+f0!/K?$h!s814S5V!$W=,34O2S5WO3i2H2pn!}@$HQ5!t^+kDS5XQ1dp,7cl_liv!vP%O1!sj/3O2S5Y!%^Y$5X!/JL$g01k]S5ZO2S5[p,9cl_!w7$s!sf&g01l<S5\!sk1]!%_F%!$YM&5YO2g01mSS5^!s9%!tW4O!$Yb$4Q5!'oA,1WQ12Q5[O1S5_Q5]Q!t7-4O2!t4%1W!tv%mjS5`!tV/Q!s5-!sT$g01o>S5a!zI'!w3%5WQ5Yp+03=Q5MO6O2!s$7!#9]_E!#9]:D!sD%!#9]:D!#9]QE!#9]1E!#9]$!t4$Cp+03Bp+03Ap+03@p!{W+p!#9{9!|^29p!#JPW!#9{d!#9]BF!#3:5=!#9]/!uO+!#gU$!$UA$!#9;+!-7-13@!#9]3@!#9]'B!#9]$6p!%2//jp!$U/&b!sp2!#9]$b!#9:$!$cO35b!#9]2Zp!#<p=!'#M,Np+01J!#9]$FQ2=p+01!$cd%2N!#9`0!#7I+!xE+2!+^7K3D!#7I,@O3!w26>!w26!#7C3!#@j52Pp+03?Q!#7;%Q5PQ2AQ!#71$!zg%!sx%!sR%!#6;$!#7+'!&2D%!#7#,!wY$P!#4l%!#6z&!t1$<!t}0?!t}'!#74/Q!#7/$!#6S07O2S5cO!/C0$H!vQL!-,?,3AO3S5d!#6R+!#5O1;!#7$06O2S5e!sT+!#6p4;O1!#5Z-!sV$f!#6k2eO2Q!#6f8;!#6f-dO!#6f-5_Q5f!t&/!us$g!#6a,!#6M-6!#6\0!sR$hO3Q!#6Z3cQ5!tH$@Q5d!#6Z;!yA1!#G252Q!sj&!yA6!#5/$!yA%!sR%!yA2Q!yA47!s=%!yA1!ss$=!yA0@!yAM8O2S5i!yAT!-$W,3BO3S5j!yA<<O1Q5c!y2>!sG$g!x{3c!x{<<!x{/j!x{4g!x{/8!#<[/Q5h!xl/!sC%!xi4iQ5cp+03AQ5j!xi9!#<C_I!#<C:H!sD%!#<C:H!#<CQI!#<C1I!#<C$!t4$G!x2$p+03Ep!#<WH!{C2=p!#WlW!#<Wd!#<CB!,~$53A!#87/!uO+!#tz$!#<H$!#;y+E!#<C1D!#<C3D!#<C'F!#<C$:p!#<H:!sp2!#<C$k!#;x$!$h\35k!#<C2^p!#?L=!%1}$!#<H,!#<C$J!#<C%!$hq%2R!#<C2!#4_+!#Ax52!#LM$!#4_7!yF%!#;t+2T!#4_1T!#4_3!v8$T!#4_1!s@$@!wh0C!#4_L;O2S5l!#4_S!,uW,3EO3S5m!#4_;?!#:z0:O2S5n!#4n=?!#:z0!sV$o!#4}2n!#4};?!#4}-m!#4}3o!t&/!us$p!#:z9:!#:z0!sR$q!#576lQ5np!zO$5m!#579!xi2!#36$!xi%=p+02U!xi2U!xi4!yd$U!xi2Up+03A!xi0D!xiM<O2S5r!xiTJ!xi-FO3S5s!xi<@O1Q5l!xZ>!sG$p!xK3l!xK<@!xK/s!xK4p!xK/<!#:J1q!x</<!#:J8rQ5lp+03EQ5s!x97!#:H_M!#:H:L!sD%!#:H:L!#:HQM!#:H1M!#:H$!t4$K!x0$p+03Ip!#:\H!#:W1Ap!#c2W!#:\d!#:HB!,md53E!#:H/!uO+!$$L$!#:M$!#9~+I!#:H1!,xg33!,xg'3J!#:H$!$~k+!#:M2!sp2!#:H$t!#9}$f!#:H3t!#:H2bp!#=Q=!%4C$!#:M,!#:H$N!#:H%J!#:H%V!#bG2!#4/,!xk%!v5%!sS$W!#4/1X!#4/3!ub$X!#4/1X!vv$!w:0G!#4/L?O2S5u!#4/SM!#4/,IO3S5v!#4/;C!#9r0>O2S5w!#4>=C!#9r0!sV$x!#4M2w!#4M;C!#4M-v!#4M3x!t&/!us$y!#9r9>!#9r0!sR$z!#4_6uQ5w!x:$Q5v!#4_7!xC/Y!xC4!xj$Y!xC2Yp+03!%pA/3H!xCM@O2S5{!xCT!,gG,3JO3S5|!xC<DO1Q5u!x4>!sG$y!w}3u!w}<D!w}/|!w}4y!w}/@!#9L1z!wn/@!#9L8{Q5up+03IQ5|!wk5!#9J_Q!#9J:P!sD%!#9J:P!#9JQQ!#9J1Q!#9J$!t4$O!x-$p+03Mp!#9^H!#9Y1Ep!#bmM!#9^n!#9JBR!#9J5I!#9J/!uO+!$2u$!#9O$!#9$+!,gc13L!#9J3L!#9J'N!#9J$!#by,p!#9O0!sp2!#9J$!'wy%j!#9J3}!#9J2fp!#<S=!%6W$!#9O,!#9J$R!#9J%N!#9J%Z!#9J2!#3a&[!#3a3!u>$\!#3a1\!vR$!vn0K!#3aLCO2S5~!#3aS!,[M,3MO3S60!#3a;G!#8~0BO2S61!#3p=G!#8~0!sV$2!#4#161!#4#;G!#4#,60!#4#262!t&/CO2S63!#8~9B!#8~0!sR$4!#496~Q6!|#$LQ60!#495!x11Cp+02]!x12!z<$!%mj/3L!x1MDO2S65!x1T!,Ui,3NO3S66!x1<HO1Q5~!wz>HO1Q!vg'!#8l+~!wk<H!wk/6!wk43!wk/D!#8l064!w\/D!#8l765Q5~p+03MQ66!wY3!#8j_U!#8j:!t\$U!#8j;T!#8jQU!#8j1U!#8j$!t4$!x+%p+03Qp!#8~H!#8y1Ip!#_<M!#8~n!#8jB!,Rr5!#8=$!#8j'!uO+!$<c$!#8o$!#8H+Q!#8j1P!#8j3P!#8j'R!#8j$!#_H,p!#8o0!sp220O2S67!#8G$n!#8j267!#8j2jp!#;s=!&kp,!#8o$!#8j$V!#8j%R!#8j%^!#8j2!#3O+Ep+02_!#3O1`!vB$!v^0O!#3OLGO2S68!#3OS!,IG,3QO3S69!#3O;K!#8Z0FO2S6:!#3^=K!#8Z0!sV$;!#8Z2:!#3m;K!#3m-9!#3m3;!t&/!us$<!#8Z9F!#8Z0!sR$=!#4#68Q6!|0$PQ69!#4#3!wp/!#VT$!wp0P!wpMHO2S6>!wpTV!wp-RO3S6?!wp<LO1Q68!wa>!sG$<!wR38!wR<L!wR/?!wR4<!wR/H!#8A1=!wC/H!#8A8>Q68p+03QQ6?!w@1!#8?_Y!#8?:X!sD%!#8?:X!#8?QY!#8?1Y!#8?$!t4$W!x&$p+03Up!#8SH!#8N1Mp!#]3M!#8Sn!#8?B!,@o53Q!#8?/!uO+!$E{$!#8D$!#7u+U!#8?1!,K^33!,K^'3V!#8?$!#]?,p!#8D0!sp2!#8?$@!tV$22!#8?3@!#8?2np!#;H=!$-F-p+01^!#8?$Z!#8?%V!#8?%b!#8?2!#36&c!u~$!vG0R!#36LKO2S6A!#36SY!#36,UO3S6B!#36;O!#8$0JO2S6C!#3E=O!#8$0!sV$D!#3T2C!#3T;O!#3T-B!#3T3D!t&/!us$E!#8$9J!#8$0!sR$F!#3f6AQ6!|2$TQ6B!#3f1!wDCLO2S6G!wDT!,8J,3VO3S6H!wD<PO1Q6A!w5>!sG$E!v~3A!v~<P!v~/H!v~4E!v~/L!#7T1F!vo/L!#7T8GQ6Ap+03UQ6H!vl/!#7R_]!#7R:\!sD%!#7R:\!#7RQ]!#7R1]!#7R$!t4$[!x$$p+03Yp!#7fH!#7a1Qp!#[;M!#7fn!#7RB^!#7R5U!#7R/!uO+!$NK$!#7W$!#70+!,8z13X!#7R3X!#7R'Z!#7R$N!#7W;!sp2!#7R$!$`F$26!#7R3!$`F222p!#:[=!$>w3!#7R$^!#7R%Z!#7R%f!#7R1!~b@NO2S6J!~bT\!~b-XO3!~_<SO1Q6J!~_>S!#6n0!t]$K!~n3J!~n<S!~n-!u2K!,,K,3YO3S6L!#3N3K!tb/O!#g,1`!t|/!s5/O!#3Z7!w3-OO2Q6!|C$XQ6L!#3f-f{p!zg'Rp+02i!uDL!+}B,3ZO!$BK6!,%,&O2S6!}w$!~Q%fIO8!#=^+i!s:$!s[%Q6M!#=T'J!%mY$3V!v>&J!sI&!t55Y!t5+O2Q!+j'$!#5{$!ug$Wf0O2Q1Uf0!sg<Z!tv-N!wY-V!w?$Dg01b3S6O!u#&lg01c0S6Pf1O1O3Q2>!0y9$6Q!$R[$qQ1C!s%$!sb&d=S6!#cH&mQ6Pf2O1O3g01eKS6SQ1Cf!}a$TO3i2I1b!{v$I!#3~$!&mM$J1apB11!%z;$!#8\]!+KC:3a!sD%!#8\:!+KCQ3!+KC13!+KC$!t4%`p+03_p+03^p+03!#:'+!#8u;!#8p1!yY$!#[2O!#8ui!#8\BcQ6!tQ$!u5+!%3h,!+q;+3^!#8B1!+{d33!+{d'3_!#8B$Sp!%Sw/Gp!%k8'!sp2!#8B$!-=O$2!+qZ36U!#8B27p!#;P=23p!%Xt&kp+01g!#8B$c!#8B%!%AR%2k!#8B2!}n'X!}nD\!}n@Z!}nE]!sg-S6V!}n3Q!}i+oQ!}d+!}\8Q!}W'30!}W+Q6T!#:;%!}C-!}>+!uP%6V!u-5[!u-E^!#3v,W!#3v4!u-+!t\%!u-H1!u-G!#3D_f!#3D:e!sD%!#3D:!+?CQ3!+?C13!+?C$!t4%dp+03cp+03!sA$!#3XE!#3S1Zp!#V7R!#3Xi!#3DBgQ6!to$!u5+!%86,[!~z,!+e>13a!#3D3a!#3D'c!#3D$W!#3I;!sp2!#3D$!-;n$2?!#3D3X!#3D2;p!#63=!%UZ$!#3I,!#3D$g!#3D%!%E{&o!#3D5!|C:_!#34?^!}+Ea!sg-!}%=3!}%L4!}%H4^!$jI-!#B#7gO4S6YO!}F$!$k%0f0Q2FO4!#CP-YO2S6ZO3i2K1A!tB$K!#H656Z!#H#'1WQ15f1!#C]KiO4S6[!#C`'eO3S6\O3Q!$lk9!sj8jO4O1!u14[O2O3S6]!v>%f:!ti%Q2VQ14O1S6!+uJ66Y!tX+cO3S6_O3!s]&6!+uyK3h!#F$,dO3S6`O3g020[S6a!sq&15Q12Q14p-0f0g008:S6bg00FIS6ci2L1ln10112L0002!s%$!s#$i2M1e!w/$Mg0217S6dQ6\f0O6Q6cg021SS6eQ6]f0O2i2N2H0pB212Ni2O1H!s^$Of0O!0{?$O!x3$5!w/;!$pt,1!$pt31O3O4S6f!w5/^!#J\$!#NB>`O2!y>'f1!vx+!vu$f3f2O3!w%L!'pS,3k!#NU$!sr-4f3!srM4!'gb,3lO3!wr$22S6g!wl$5!wr+Q15f0f5f0i2P1p!wf212P12L!wa%!tT&5f4!tTN1!tT-mO3!xB$!|Z%!s9'Q!t`&4!t`-4f0f7f1!t[E6f5!t[N!'\l&S6hp+03nO3f1!t^&4f6Q6h!w7&4f7!stF!'TR&!#6q$!s]$8!s]F4!s]+Q4^!u-I5!sY&!v:$!v[$9!uE%3S6i!zQ&!zt1hO2S6j!zwCjO2S6k!zz'S6lf;!#4QP49!#4Q+!so%112N!s+$O!#7f&012P!u+&8!y$%3f0Q6i!ut$5!vg$!}fH!vFF8!xN+m!~:3Q!s9$!#6G/iO2S6n!vBCkO2S6o!~>0!v?O:!v?-o!v?3012L!uoh!'K;&S6p!uo5p!uo$!x|-6l!zF%3f1i2Q2H!#A}$Qi2R2H!#6C$Rf:f0O6pB212Q!s8$Nf9!s8+N!#6q-2!s00!sd&0f2!'BP$012R!sf%!sZ%!uj%i2S1x!s1$Sf3f2f1f0O4n2002!~L%!~O$14112S!s7+!~|$!y\$0Q6`!wL<6[!#;y5Z!#7G$!zN+LQ6_O1f0g009:S6qQ15Q6`O2!u<+!#GK&;O6!t63+03d!t/4XO2!#6^$OS6r!s<%,2AFp!#Ga&3p!#I9$FfCf0!&G?%23hS6s!#Af&!sG'O4g0258S6t!s@5!#BK$!sZ+4p+03f!yr&t!s;6!#Kn^l!#Kn:k!sD%!#Kn:k!#KnQl!#Kn1l!#Kn$!t4$jp+03ip+03hp+03g!uQ$p!#L4>!#L/1`p!#j]\!#L4_!#KnBm!#H#5!+YK&!#ij$!uO+!$C>$ep+02a!#Kf+!+YQ13g!#L03g!#L0'i!#L0$]p!%:#&Up!%J6&Mp+02I!sp2!#L0$u!#Ke$E!#L03u!#L02Ap!#O%=!%r|$9p!&&g&1!#L0$m!#L0%i!#L0$35!#L01!{K+6!ud$!{K27!uM$!|<'6G!}$1!xn$8p+03jQ2FfHf5!}$$!1Xw$!s=$O!#YJ']!sM'O2S6vg027bS6w!#g;-^O2g028?S6!/jx%eQ1JQ6v!1OwB~O1S6yO1S6z!1M%-O1O1S6{O!1Wt$29VS6|!tb&!#Mf,!tx'k!tx2k!tx&}Q!ts1_O2Q!tn1}Q!t3&Q!t-%!1->&!~r^41!~r:40!sD%!~r:40!~rQ41!~r141!~r$!t4$3op+03np+03mp+03lp!#33C!#3-1ep!#ds\!#33_!~rB32!~r6i!~r0!uO+!$=K$jp!%nT$!~P'm!~r2!+?C33!+?C'3n!~r%bp!%37&!#vX,p!$e8/!sp%!~r%~!~O%!+5s36~!~r3Fp!#6$=!$/G3!~r$22!~r&n!~r&:!#W|2!{|'m!{|2n!{|%70!{|2b!{|370!{|2!0v:,!st+o!st&1!st2c!st41!st2o!|pd5!|p;4!sD%!|p;4!|pR5!|p25!|p%!t4$3p+042!}-$!}+J!}#2!};$!#bGY!}+`!|pC6!|p6m!|p0!uO,2!|u,!|N+!,DR$!{~,40!|p340!|p'42!|p%f!|u<!sp2!|p$7!|M&N!|p372!|p3Jp!#3y=!$$e3!|p%6!|p%22!|p&>!#an5!t]$1!{j$!{g2e!{g3!sR%2!sR&!{q/4!|e$g02:lS73p!#ch%43Q1_!s\&!'s2$S74f9g02<ES75!&|A63gO2O2S7!06F&6jO2S77O!#<,%<lS78Q76O1S79Q78Q77O1S7:O2S7;g02=LS7<Q5ZQ11Q2HQ78!s]%>1S7=Q76Q79Q6!}\$79O2Q77Q7:!s7'!sj$>O<p+01aO4S7?Q7;Q!tt&NQ2OO1p,5lv_ofg02>SS7!$zO$1JQ1LQ19O1Q78!sH'Q!sC$1S7AO2S7BQ!tc4Q7=!s|'!se+!tW%!s4&O2S7C!su0Q7A!tz'AO2O<p,5Hlv_eO4S7DQ7Bg02?lS7!/`X&6kO2S7FO1S7G!ts$Y!vN$!s7$HO2S7IQ7E!t~4J!sQ'!u/$KQ!su,oO2S7LO1S7M!su-!s7$NO2S7Og007RS7PQ1MQ1aO2S7Q!#7i$Q1MO2S7R!s]&!,9Z$!s?%b!#fu&S7S!s/'T!sN'!s\$UQ6bg008VS7V!t$%!#Pw%000i2T2Ha!~T$TS7WQ!sS$!sd'bO2S7X!#g{,TS7YQ!tm&ZO2S7ZQ!tb,Z!tb,[!tb,[!s/'\!t&&!tR&Z!tR,!tL']!tL1[O2S7^!tL1_!tL'RO2S7`!tL-R!tL,S!tL,a!s/'b!tL1R!tL5c!tL1SO2S7d!tL1ef1Q6qg009Tg00::!w%'O2Q7ReS7fO1S7gQ7af4Q!s3%hQ7[f7!s3&iQ7S!{#$Vg00;;S7jO1Q12Q7jO1g00RHS7k!#e%$2S7lg00<eS7mQ11!sE$@1S7ng00=gS7o!s;'>RS7pg00?1S7qQ7qg00?QS7rg00@US7s!2%Q$SJS7t!|#$9O2S7ug00W]S7vg00SmS7w!{w$ug00A@S7x!sO$|O2O3S7yO4g00BJS7zO7g00BjQ!tK&Q7rO2S7{g00CLf0f2!v8%D>S7|g00D^S7}O2S7~Q1WQ!s9$E>f0f!vJ$}O3dg00Ej!t9$Y!#gj%80i2U4__ffpB212Ui2V8__varmap!s8$Vi2W5__wit!s5$Wi2X4__x!#Yu$X!sr$Jf0Q1]f!#9[&!x#$X!#=?$BO1i2Y7__arith!sh$Yi2Z7__sat17!s7$Zi2[!s7&5!s7$[i2\!s7&3!s7$\i2]!s7&2!s7$]!s='^!s=&4!s7$^!se'_!s=&!#[M$_!t5'`5cstr!#Y2$`i2a!s5$!#ki$ai2b4cstr!s4$bi2c6Hlv_e!sD%ci2d5Hlen!s5%dg00HnS81Q74Q1L!1sh$82Q!#6y%DQ7BQ7GQ7IQ7JQ7KQ7MQ7OQ7QQ7TQ7WQ7YQ7ZQ7\Q7]Q7_Q7`Q7bQ7cQ7eQ!{/$Q!{$$Q!zy%2VQ!zq2<GS83!x}&!zg%Q7n!y8,pQ!zS$Q7rQ!zI$Q!ys&YO2S84g00IUS85!s<&82O2S86O4Q7zO7Q7{Q8!uY%U!s+$V!s+$W!~B&82O2f!sE%YS8!x'&!w9%!wV%!s+$]!s2-^!sD-!wL&S88!s/$`!s+$a!s+$b!s+$c!s+$!%P^%!~o$g005BS89Q74!tx&:!#3w$8:!s6$O2!#;-%77!#8<&nO2S8;!#:}$7:Q78Q8!wc$<O2S8=!#:n8!#<=$7>Q8;Q8<!#:J%8<O2!#<C$bO4S8>Q8=!xH'!x<%!xH%E!#>H4!'qf$8?O1S8@!#9i+!s7%AO2S8B!xzGg006CS8C!#?n%?!#?n$8D!up$!s}&8D!s1,!tC$E!s4'9!s]&!'?J$!vL&!#6W'000f2!#5w$8FQ7af5!s3&GQ7[f8!s3&HQ7Sp-0!yT$1!zG6QjS8I!yx$kQ11f2O2f1Q!zY&O4S8JQ!#6G+RfS8K!zc7g00UUS8L!{#9!{>?84Q7vQ!#6b%!2/f%2S8M!{3&g02@QS8N!sh7f4O6S8OO7S8PQ2>Q7q!|SDwQ11g02A5S8Q!s7$yQ8MO3!|l'LQ1OO1S8RO2S8SO3Q85Q!#82&!sJ'_O2S8TO3S8U!tr&O8!}%;!#6]$i2e4__x!#J?$ei2f4__p!#6y$f!w`,!|='f!uv$Vf!xx$!}k%]Q6wQ1]f!#9S$S8Xf2O2Q8RO2!s<&!tb$Y!$$S/X!s+$e!s+$f!#R,$!ye+!%LX$S8Z!z-&[!zL%8[!sC$f@O!#7/$Yi2g!#7%%!~L%g!~a-!~s%!#3,A!s\-!#30;!s+$O!#6tw!{V5Q7l!#6m'!{09!zlD85Q7u!xh&S8\!z7I!{L&y!s^+]!yKCS8^!y+$UQ1Yf0O2S8_!~t'X!xW1S8`!#==%p!#m2$!sm$Y!wH-!#8#M!s+$!#7|<8g02AXS8a!#dI%A!#P?&!,qf,Q2DQ!'^x%B!#:O%bQ2VQ1CO1O3S8cO4g02BkS8d!sl&B!sl&!z\%4!#5C$!sv+S8eQ8cQ2O!#Ky&f0g02DFS8f!#M4,!s-'O2S8g!vH$!#LF%!#L@+8h!#LxH7C!s96O<S8iQ!#98:8@Q!#8^H!#>ZDQ!#>UV!uZ,jQ7vQ8j!#>JB8h!#>B+k!xi-!yAm4Q2HQ5^!w~-O!$SA$CQ8c!#<K$leO8Q1WQ1AQ1GO1S8mg02E1S8n!y/+6PQ1]Q8eQ78!sj&!xY-4Q6SQ1Gg02F6S8oQ1!x#+g02FUS8p!s9$OQ8cO3O3O2S8qO3Q6a!vR$]!z405!z44r!z{$!sQ$WQ8mQ!td+DQ6Pf0!tV08qO3i2h1z!}s$hf0Q8rg02G3S8sQ8rO!$'~%!sl/CQ6P!sA$!sm2!$93$g00G`S8t!tl&!&52$S8u!2G0%27O2S8vO2!#90/!$;T+!2GU'{O1S8wO2S8x!#]B'hS8yg02GTS8z!#3Z&tQ8u!#8\%{!#B|%{Q8xO2g02GoS8|!sF%!#C0&FQ7L!#B}%HQ7NO2S8}!#Bu9FQ7H!#V8&HO2Q7LQ7N!s7'!s`$~!#C$$dO4S90Q8}!|n'!#Bt5!1fi$91O1S92!#Bt+!s7%3O2S94!#CZ=n!sd%5O1S96!sd-!s7$7O2S98!}zZ8^Q!#7+&Ep!$;<$!|l%!|iwQ!vD/92Q!uj+96Q98Q!#HiBS99O4g02HPS9:!xE&8xQ99!s~B!#V=$!yc$9;!#V=+8w!#V='8x!#V='9<!s/'=!#V=/8w!#V=39>!#V=/8xO2S9?!#V=/9@!w^Yf:!#G'$9AQ9<!#>MvUQ85g00V\S9B!#75,MO2S9CQ17!2G`$3!#>5&9D!#E~Iy!s~%TP!t4$6Q!t+%!sy&{!sy$3S9E!#EWIQ!#?/%]f0!#DZ$9F!#]8$9G!~H$Xg00GC!xv%O2S9H!#?G0!{>%Hp!$T'$!t#$Yi2i!#DI%9!s7$i!zw-!{OSg!sh-!#9F<5O4Q26Q8!#~O$S9Ig02I<S9J!s9%!z{C!#=1~!#=18!#Cz%!y$$27O2!#TMC!{e$27!#TM,9K!vE-!#=1l3O6!#9''Q9I!}v%9I!xl$O2Q!#ja$Ep+047Q1_!s-$f=!#8I&LQ8?!#8I%NQ8AO2S9L!#8I9L!sI$~Q8?Q8!#gd&!sX%M!#8A$eO4S9NQ9L!w~'!wr%!#7g;o!#7g$OO1S9P!#7g,!s7$QO2S9RQ9;Q9=Q9>Q!#3;ZQ!#34F!}uAu!xh$!#JD'9S!#IbA9TQ!#_i%f0O2S9U!#IP%9!-z]$4I!$89%!#9E$!|z~!|z%Q81!xk%82Q!we;9PQ!w3n!#\v%!uPfS9W!s/$!#]0FQ89!u^'O2S9!2cs$Q9X!#],08?Q9!#py%8AQ!#?L$Y!{X9!{O%9MQ91Q93!{X&93!#\r&fO4S9ZQ9Y!vn'!vb$!{U<4!+;=$9[O1S9\!{U-!s7$]O2S9^!wHT8Cp+04E!#\n,!s6$O2Q!#\e,p+04G!#\]5Q8FQ7aQ8GQ7[Q8HQ7Sf;!#<P%_Q9<!#\U;Q!#\4+!#<V:!#ZaOQ!#Z\%u!#Z\$!#ZI&!#Z0K!#Z$$!#Yx2!#Yd,f1!#YY+!#YOFp+04K!y]&`!vz%9`!s;$fC!#YD+j!#;y$2!tf%j!zu-!#YJXi!sn-!#YVB!}~~!}~-!#BAW!#Y;Q!#6U+a!#Y;C9b!s_$_Q8V!#Y%/9!'6{$4Ip!$:,$!s[$!#6\~!#6\,O8Q!#Y6'E!#Q:$!#44$!#Y8+8cO4Q!#Xm'F!sK,!19a,S9d!#Xe2Q8fQ8gQ8hQ8iQ!#3o:9\Q!#3=U!#7_;k!ui-!#7_ae!s/$!#VP>!#V0'!#SO-F!#U{%9d!#U{9!#UK5p+049!vj/f!#UC:H!#UC8!#U>'9fQ8sQ9f!#U96GQ6P!sA$!#U97Q8tp+04:Q8vO2Q8yQ!#T<,!s?&2O2S9g!#:5%gQ8xO2Q8|!sC'!#:>%95Q9O!#7s$97Q!#A=$!#^$995Q97!#:5&7O2Q9OQ9Q!s7'!s`$i!#:I$hO4S9jQ9h!#T;<41!#:=$kO1S9l!#:=,kO1O2S9m!#:x=!$wd$9nO1S9o!sa-n!sa%p!z^l9bQ!~J'Lp!$<S$!yd$!#B$~!#B$-!vb/9lQ!v3+9oQ9pQ!#@:BS9qO4Q9:!x`+8xQ9q!s{C!#7r~!#7rB!#R@KuQ85Q!#QxO9GQ1Uf1Q!#QU8!xL$a!#7p~!#7p5!#QJ$!wd%!#QL$rQ9J!s6'!wn~!wn/!#P3%!#7%gs!s/$!#PHJr!#4H%r!#PH&!#5-&!#c<%;Q1L!2|^$9tO2S9u!#5A6Q9!#bW%9v!su&v!#5?&!sA%!#5=&OQ9[!#5=%QQ!#F}$w!#5=9O!sI$iQ9[Q9]!#55&]!#HU&iO4S9xQ9w!wa'!wU$!#4[<3!#4[$yO1S9z!#4[,y!#4[${!#At~!#Ats!#zl09tO2O3S9|!#B2'}!#B2D~!su$!#t=&1]f!sn%S:0!#tG1:!$Ri%Mp!$KW$!sm$!#6x~!#6x/!xP:9zQ9{!#6xD:2O4Q9:!zA&8xQ:2!syC!#6v~!#6vj9|!#6vXQ:0!#6w9M!#<E~!#<E9!#aC&9!#aC%:3Q9J!s4%!wkC!#58O:3!#4A$:3!#58%g02Ie!&tA$4<p+04;p+04!#VD$p+046p+045p!$QS&!$QN+:!$xDK?!$yy+4;O3p!$]G&3p+03JO>S:4p+02!t[%K;Q:4O1g02LK!t0$!$li/4=!#7/%=Q1LQ29O1S:5O2O4Q5OO3S:6p!%ZJ$g02MbS:7Q!s8&!s=%3g02O4!#FI%L!sL$PKS:8!s8'!s=%!,KH<4BO4O1Q11Q6aQ1!$U5=CO5S:9Q10!$VB&!$V37C!sg=DO5O5!s];f0O5O3i2k1g!{:$kQ6q!t4=BQ:9O5O!'A86!u_=!+Ua$:9O5g02UZ!s9%!$}A&!$Xb&B!s=%!$Xb:B!$Xb8!t\$5O3S::eQ::g00XD!$Z7%1!3$]$:;!s6+!to<DO4O1S:<O3S:=!#;V%:!&Jd%eQ:;Q:=!#=T%@g02WCS:!-PZ/4!1of$S:?O2S:@Q1jQ17!35n&!35`$:AO1S:Bg02X\S:CQ:BQ27g02Y?S:D!s4%O2O3S:EO2S:FO2Q1@!u-$@f!'Iy&!#|y'!1er$S:!'H-$S:HO2S:I!%6'&!#?K%:?!{M$WQ!'`c'26f!/&^$O2S:JQ!sX+h!ug$!sL,Q:?!sM+KO!3AG%Q:@O2S:Lg02Z2S:MQ:?g02[SS:NQ:?Q!$UE846!sl%O!s@5!t-&P!#jH%8Q:OO1S:Q!s1$PO1S:RO2S:S!#@O8:OQ:!#NU&:QO2Q:PQ:R!s7'R!#@W%20O4Q:S!#N`=9!tT%TO1!#@E+:TO1O2!#@}=:!s[%U!s[0U!s[$!#;%~!#;%N!#AAD!$?198]!#vwE!#vl,?O3S:V!#;s&7O8!#;wL!$<x%:W!#9E+1]f!'A\$S:!#h:%:XQ!-V#$!#e<-!#<L-Tp!$c%&jO!$Lu$!#<Q~!#<Q-2O2!#4p%!|I/L!|I&Q:KO3eg02\hS:Yg02]PS:ZQ:@g02^<S:[Q:B!|e$EO3S:\O3S:]g02^gS:^Q:@Q:E!t,-:]Q:KQ1@eO3g02`BS:_!$hc\H!$hc:G!sD%!#7#:G!$hcQH!$hc1H!ww%!t4$Fp!$+7%4Dp+04Cp!#8N&Ap+04@p+04?p+04>p+04=p!#?-&:p!#?3&<p+048p!#?=9!$ijT!%#}K!$hc:wp!&;b$!$h`24!&sH'2S:`p!uO/!&F{,=!$hA+DO2S:!$~Y%Q:GO2S:!-K@+4CO2S:c!$hb%EO1p!'&u/1p!&1s&!%#L$!#:B/!1wJ%:dO2S:!%#g%!$he1:d!#a%+O2S:fp!&>4&!$ld:!%#h3!$hh$I!$hh%E!$hh%Q!$hh&Q:CQ1t!3K]&N!3J],!3K218!3K29NQ!#<8$gO1S:hO1S:iO1S:j!$}'3:k!s95lQ:DQ1tQ:l!#<Z$mg02a]S:nQ:Z!th$r!$~E&N!3RA$:oO1S:pO1S:q!sb$!sG$!t%$2O3!sY-NQ1:O1S:rO1S:s!sQ-j!sQ'EO4S:!up%!sP$uQ1vg02bIS:v!~B$!s+?g02c6!3M6$:wQ6SQ!'g%$MO2Q:w!$==%!s8$mO2S:x!s;13=O2S:y!sv'!sf,3cO2S:z!sT$S:{!sY-4?O2S:|!tW1!tG-a!tG0!zM,O2!t46_O2S:}!t4&~O4!ti/IO2S;0!um7!t<-e!t<&S;1!t?&:b!t88aO2S;!sR'3!t6/EO2S;4!t08Q:f!ve335O2S;5!tY6U!tY+6O4!uA$2?!x%=!s_-i!s_+7!tE'!t|$8!u=6bO2S;9!sU&:!w]/>O2S;;!u=925!t1+<!sr,9O2S;=!t_6Y!sT+>!wY,Q:`!vw,!vJ8e!xh1:c!wO8`O2S;?!t-&@!vx/AO2S;A!t':I!wO41O2S;B!u56Q!u5+C!wO%O4p!%4k-!%1D'NQ!3Vo/;D!#4F7O!#ld$AQ1uO1S;E!t7$uQ:mO2S;FO2Q1WQ;Eg02ccS;GQ2AQ2=O2Q;FO3dQ6qQ7|g02deS;HO2S;IQ!$h#%2eES;JQ:mO1Q;H!sR&1AQ13g02fES;KQ1!td$LO1S;MQ6SQ;LQ2EQ!s?$Q:tQ:uO4O2S;N!tR&Mg02g1S;O!s{&NO3dg02gbS;PQ1@!#32$i:S;QQ1HQ1v!z[=!wH6p+!+K]$!wJ02nO2S;R!w_2!zH$S!xi6dO2S;T!wb&U!z{/@O2S;V!tG<b!#3Z6FO1O2Q;@!#3<0JO2S;W!u?B!~4'S;X!sy'!y1$8ZO2O2Q!|g03FO2S;Y!zU9!#;h-!$Z~&20O2S;!-#2/!zz46O2S;[!th6V!th+\!zx%S;]!#3NJj!sb+^!tm/!#6~$2O2S;_Q:{O4Q!#7d'!~l/:O2S;`!s}6Z!s}+a!t_%b!us3!#@_'!'+2+O2S;c!t~>!sc&;Z!v;,;8Q;3O4S;d!tc,BO2S;e!sh8f!w,$f!ti&g!sZ,!tJ$h!u?6R!u?+i!~v/JQ!~W%!''R%3!''R-2i2l1tpB012lQ:YQ:ZQ:bQ:\O3Q:If0O5!#UO'jBS;jQ:I!#6j$!#TO3!y9%8!y+%S;k!#|%$;lO2S;m!#TM&S;n!sv%!s[,:H!#Sj%25O2S;!$<s$;pQ!sP8!#Bz%;qQ;n!#Tg%;q!~{%!s1$Q;qO3eQ;pg02kZS;rQ24Q:H!#Jl$!x;0!#6n$!t=%g02m<S;sQ:H!s8%6Q:Yg02n\S;t!uh&3S;ug02oHS;v!u{'!#Ki';uQ;q!#Ki$Q!#Kd^!'7::4H!sD%!#Kd:!'7:Q4!'7:14I!$HS+!#KiU!#cq+:p!#Kx&9p!#Ki~!#Ki8!#Kd9!~g&!#3k,;bQ!}q+;dQ!}5:!}w'kO2S;w!}z+hQ!|kJ!#Id<N!#Id68!#I|9m!#I8';xO1S;y!#IP3;!%G{4;{!#Ic%;{O2O3S;|g030bS;}Q;t!#I0%!#IK-!si$!#IK+!sA0y!#If3mO1S;~!sI&;~!t0$<0O4S<1Q:u!#<f+!w:V;m!w/>!#@l2!#@o$;O1S<!3s>+2S<3!#5C9Q6qQ!#@l';|O2S<4!#@l&Q!#@g$;DO2Q<4O3dQ!#@W&Q;JQ;|!#@R-!#@:4!uo$O4O2S<5!#@:&Q;O!s^%<5!su$!#@0%Q!#@'[O!#@'3o!#<e3?O2S<6!sc53eO2S<7!#8l$<8!#@$-AO2S<9!tD<c!#@$6!&l/$;3!#@$0KO2S<:!u<Bg!sv2!#TS,!,&;$S<;!#;y$!#NR-3GO2S<<!yK9!#@24!,&M%<=!#@2?7O!#I552W!sN&!#@+%<>!#@+Jk!uP6p+04!13M$<?Q;UO4S<@Q!#D6'!#@+-;O2S<A!s}6[!#=k&<B!t_%C!um3!#@+'B!#@+-<D!t~>!sc&<=!#@+,_Q;:O4S<E!tc,CO2S<!#6A'!#?i,3O2S<G!t|6S!t|+H!}s/KQ!}L%G!}L&!,-0-2!#?d+;tQ;wQ25O3Q;m!#?d-31NS<IQ;mg032gS<J!#mz%:AO1S<KO1S<LQ:CQ<LQ1YQ:D!s/%!#4H$MO2S<N!#@B+A!#VJ$<O!$m1$Q<O!$<C+Sf0!$lo1@g033OS<PQ1BQ1?g034:S<Q!s1&cS<RQ1Bg035AS<Sf0O1O4S<TO3S<UO2S<VQ2?i2m2bs!%qw$S00021112m00!t-+6AQ8bO1S<WO2S<X!#Ad'<Y!#A:2;lQ<!0HY$<Yg037OS<ZQ;kQ24Q1Y!%qh%1Q;l!sR&!uy%!$@,+26Q<;!$@$,<[!#p6%!v'8!+&W%f!|Y$\!v6-!uL$!uF6!u1+hQ4^Q8m!uW$GQ8cO2S<]Q8m!t92f0!sq@i2n1o!sv$!#D:&<!#h?$!sk$;f!t>,IQ6qQ<OQ<X!#6|$!s1$!sE$eQ!x$'Q!w{$Q!wv$Q<SQ8c!wr%^O3g0382!wI$O6!xz-!|3'[O2S<_!uv,f?O6Q1]Q<[!w#$!%lz'O!#E:2;mO2!wv';s!x'+6g039NS<`!sJ%Q<P!zm$?Q<MO3S<aO3S<bg03:3S<c!sG$L!sA$!#EF$<Og03;OS<!$I8&RQ<b!$yJ+GQ<U!v2$mS<eO5S<!vE%e!v5'f!v8$O!#F%bJO4S<gO1S<h!#F/6I!sJ%!#F/:!,?aQ4!,?a14J!$Mw+!#F4U=p!#F4/>p!#j|/!#F4~!#F40!#F/8S<i!#6V%!#9q-<CQ!#7w'<EQ!#7;'!#7}1<_!#7u&<GQ!#7%$S<j!#7+C!#F&98!#Em9!s%':p!#EP3<!#hH4<!#hH&<!#hH$<mg03<kS<ng03=WS<oQ7}!#E5+!#7t$p!#EX+<!#h@%S<q!#Ev2:qO2O3Q<MO5S<r!#ES/!#=N4!#<h1<XQ!#<@$Q<DQ!vB%S<s!vE%!#E@2NQ!#E8+S<tO2S<u!#:m9S<v!#E>/<mO2S<w!#E>1<3O2Q<w!#E>2<m!#E>Ar!#E>'x!#E>-!s^$<xO3dg03>CS<yQ2!-I+'!to%!#3t$<_Q<aO3!#35'<e!#6R%;QQ13g03?bS<zQ1EO2S<{Q2EQ!s4$g03@KS<|g03A4S<}!w`$@Q<qf!#i57!s+5!#>`,P!#Bf30O2S<~!s;2@O2S=0!sf53fO2S=1!#?K$=2!#FH-BO2S=3!tG<d!#FH6!'-d$;:!#FH0LO2S=4!u?Bh!#FH<!2T<$S=5O2S=6O2Q!#aC/3HO2S=7!t#8!#FK5!2T[%=8!#FK?8O2S=9!tu6X!#FN0=:!#FNJl!#FN9GO2O2S=;Q<8O4S=<Q!#J\'!#FN-<O2S=!#kB6\!#DP&=!#kB-!#FK4C!#FK-=?!t{>!sc&=8!v5,<?!#J^1DO2S=@!w9E=5!w+@4O2S=!#Ht6T!w+-S=B!s/$5p+02L!}0'!&\}&:uO2S=CO3p!+4D$?!sN$3TO!/}f&S!#P1%<vO2S=Df0g03AdS=EQ=DO1O;!#=N%<iQ!#4]&!#4;9!#7|<!#W'K!%wW+S=F!#8$2!s$3S=G!#88%=GO2O3S=Hg03C;S=Ig03CgS=J!#7g%!#8,-!s~$!#V_,Y!sA,6!#Vz-7Q:gO1S=K!#7>/1NQ1<!tQ/LQ:DQ=KQ=L!tQ%MO4S=N!#8i%!vO'7|!#HG$DYS=Og03E7S=P!wl$!1UM'YO2S=QO3O1S=R!#8_3!vM:2:O1S=S!tX%T!v>5UO2S=V!st7!s%4=SO1S=W!s^%XO1S=YO1S=ZO1S=[!sx,\O2S=]n01!&2I&000S=^!#:;9!#:8/=HO2S=_!#:82uO2Q=_!#:82=H!#:8@!w%$O!|,$`!#:8-!s^$=`!#:8$EdS=aQ!#XR4!#4B4!#3\1<XQ!#34%=?Q!|l%S=b!|m$f0!|V'!|T$!#iQ0o1y!|a$o!x`%Q=OQ!xV'g03G<S=cO3O1!}Y'uQ<PQ=KQ1?Q=MO3O3!s?,=CO3!w+-101Q=^g03GaS=dQ=RQ<tQ=UQ=\Q:u!z=$M!$<?%=UO2!s1'\O2O9O4!#L;&IQ=cQ<JQ!#Qq+!y$'!4Q~$S=eO1S=f!#R-%=f!{8%gO2S=h!#kJ7x!$&>$=iO2S=j!#PV'=k!#PV21YQ=hO2O2Q=!$F1$@Q=j!#jg'=jQ=jO3!0FS2Q=QO2S=l!sa';s!sn+6!#Tl%=c!#L<+=gO3O3S=mg03I=S=n!sD$L!s>%!#jY&=mQ=j!#jYeK!#jY:J!sD%!#KP:J!#KPQK!#KP1K!#KP$!t4$!#KUT!$7I+<p!#Kd&!$7S1!#KU~!#KU'!#jY9!|q&Q=]!|r8!$4>E!#JT6!#5?2e!#5x-o!#634!#K'4=q!#9^&q!{y%rg03JXS=s!#iU+!#9Y/p!#9Y;!t?$2O3Q=gO4S=t!#Jb/!#4FC!#>~$=jO2S=u!#4Q3!v[%!#Jj4!#7f+O2S=v!#4n9!#7R0rO2S=!#Jd2=]O2Q=!#Jd3=r!#7RA!$&8'=!#Jd/!s^$=x!#h|V;CQ;B!#a~%!#AU53gO2S=y!#C~%z!#I'-CO2S={!sm'!$4R&!#Hk$I!$5k${!#Hk0MO2S=!$6]0!$2v'!#HS-G!#HS%}O2S=~O2Q<8O4Q!$6/2!#HF<G!#HF$>0!#D@6;=Q!$2Z$O4S>1!#GyA!$9K%S>2!t;/p!$D`$O2S>3Q=2O4S>4Q!#L-';<Q;f!vh52]!#Ge&>5!#Ge?D!#Ge->6!tg9!sc/>0!uT,=;!#Kx$!$8D:!#GX/}!v>85Q!$84$S>7!{r'MQ!{S%I!{S&U!#g'5=mQ=j!#fx+Q<IQ=6Q!#f=1EO1S>8Q7|Q>8g03KDS>9!#^K%Uf0Q2R!v6&Eg03LDS>:!s@&g03MHS>;Q2R!vG$tg03NES><!z--!$yn$>=O3O2Q2>!t;&>!#>:/!#f8$EQ!t#&!$~a$!yI%78Q2N!s%~!s%~!s%~!s%aS!#8G'>?!#8Z2!s$;S>@!sKE!s$~!s$VS>AO1S>BO2O1S>Cg03NmS>D!zZ/S>EO3S>FO!&dS&IS>G!#Cb2=5!#hB&>GQ<Zp!#W6%!#m7-=5!sO&!#m7/=}!#l|%!|j'Q!|e+VQ<\!|f-!{`&!s<$!|]-Q!|X+J!uI$2O2!|U$!|M@V!|M,HQ!ut%Q!ul+!sn$S>HO3S>IO2S>J!#mx-1GQ>EQ1G!u&;!#8\-!+#}$S>KO2S>L!uB7>L!4|Y%!t}4!tD+LQ4^Q7|Q7}Q7|!tD/f!uJ3>LQ!u+%M!sw@IQ6q!#3P-=~Q!xQ%!$@A%1EQ>FQ>N!wj&EQ>IQ1E!tH&!t@$f0O2!tJ0W!vn,I!vn4K!w^$3!yV+nQ6q!vS$JO2Q>M!#o1,!#6P+Q=~!vM$g03P;!s;'!#;g%DQ2Lg03Q[S>!#od&<h!%58$!,~b'RQ!%d+%Rg03RnS>P!#HW7p!&Kt$S>Q!#6y$!,}g%!#;r+:!s~/!s>&g03TAS>RQ<gO1!sF-!t\'g03USS>S!#o%9!sX9VfS>T!sXE!tj+!&bE3!4jH$g03X7S>U!sp;3!u$;YJS>V!u$PZ]S>W!u$N!$f<%!s>78!t09\0S>X!t0F!x^0Q!%iZ%RQ!xC$!xE,!t#'p!&HX$!seBS!se3!t~/7!t~6p+044!s>:3!uV9]ES>Y!w:P^YS>Z!sXMp!%9O%!ua0p!&Fe%!uM56!si6!-,r8!t>'S>[!vd?>?!vd6=!/|3/S>\O3!s$SS>]Q>AQ>[Q2RQ=~p+020!$Ng%2LO1Q6S!u9$[O2S>^!#5'%!sA%g03`0Q!se$O2Q>^O3eQ6qQ5ZQ2RO2S>_Q1W!s4%g03aDS>`Q>[O1!sM&1@Q>C!#WX+~Q>CO3eO<O6Q>=g03bV!#C[/6Q1]Q=}!#}GA=6!#}G/!#<8&6!#[N%=6Q<aO3S>aQ<c!s4$!#}/->8g03d0!$%s'>a!{`$!#;e6H!#;e'5S>b!#7e/T!#7e+F!#7e3H!#7e&S>c!#}j%>8Q>bQ>cQ>8!#Y:bL!#Y::K!sD%!#Y::K!#Y:QL!#Y:1!#`R$!t4%!#Y?T!|=$!#Y?+@p!$E%4!#Y?~!#Y?'!$Dm?!#P14!#OR1=uQ!#O7%>6Q!#MI$S>d!#ML?!#lM?!#Yc7!#lV1N!#}W,S>eO1!s$AS>f!#Ym%>!#bh$>gg03eMg03f9!#}0&!$f=,!sx$!$D$/:oO1S>h!sI&>h!#}S&4S>i!#Yo%!uj'!}O&!#k70=ZO1S>!$h}'S>kO2S>l!v<'Q>!4`r,S>m!#Y8/>gO2S>n!#Y82vO2Q>n!#Y82>g!#Y8@!t}$O4O2S>o!#Y8-!s^$>o!#id$fe!#|s1U!#3M&~!#|s%RQ>=Q>FQ1EQ;QQ!#|^,Q<|!#VN<!yI%iQ;h!#Sq%e!#U}43hO2S>p!#V$%q!#Yg-DO2S>r!sm'!$Z}'!#H='!#zK$!#Yg-NO2S>s!tM1!$Y7&>LO2Q=2O4Q!$\B2!#YO<!+Hf%>t!#V77`Q!$Y=$!$gEC!$_=%S>u!t8/p!$RH$O2Q=zO4Q!#\I+!|r$!vG42^!#w_,!u$3!#YC'!+L?+O!$f`?!s`%>t!uE,>3!#\e%!$^^E>K!v/8[Q!$^%&!#Y=$N!y]'vQ!#y=&JQ2?O5f0!#y:3>mO2S>vf0Q=EQ>vO1O;g03hES>wQ12!#=8$>]O2!s3+!%+4%5O2S>xg03iXS>y!sD'!x'$f0Q78g03jif0!}<%zQ:5O5g03l@!#;C%W!wL$f1p+022!sA$mZS>{!%$;'!wk&!s3$!#Kp%!#Y/U>AO!#4aC|O1S>}O!'B>$O2O1f0!tT0J!tT/JQ!sQ-S>~eQ>~g03nj!uM&Y!#=2+K!#=2%S?0Q>O!|M&M!tB$?1fmQ6dg040J!s_'!sY$f3Q>A!#CTBN!#CT%?2Q>`Q?1!&d%$4!#B14?!y:%!#Ah$>`Q?2O1O2O:O7!+>]$!#?6%YQ?0g041gS?3!su$O3O2g043:!tj&Zp+04Lf4!tjFO!tj'4!uj,N!uj%5p+025!tt6!{2$Q>_Q6dO;!-MO$!th&Z!vl,L!#@x&?3Q?5O1!%?@$Lg044TS?6!tk%?5O3O4Q!zx-?6f5!u,'!t[$OO!uW&!{C,xQ!z~1Nf0Q!zp&!wk%5i!s`$Q:5Q1|O3S?7eQ?!%\v&!#Ab;SO4O1S?8!#EX%1f@Q?8O3S?9eQ?9Q8f!%0d'p+04Q!uV$S?:!z+&!s>,1|O2S?;O2Q7<!#C7&JQ11f!&,W$S!s4%Q11g0479Q1Jf1f0O2!'B?%!$F\$SS?<!sz$Y!u+&1YO2S?=Q?:Q?;g047WS?>!t+'!s%/]!t80!s19]!sS&!t%$g048=!t_+8`Q1]!t_&4O2i2p1m!s]$pi2q1!,4u$qS??!ua$!uf%!sl$!s1$O2S?@Q>BQ1|g049DS?A!%9c%!s%%78Q78!tc:5Z!u`&78f0O!0=b&SS?BQ>AQ1|!u~'|O2O<S?COBO<Q75!~X0!tO$D!~[,Q!~[$S?E!&b@$?F!#G-$!sI1:5!~~,?Gg049iS?HQ?DQ?F!sQ2!t}-:5O1S?IO2S?J!sd$g04:RS?K!s_$DQ6qp-0Q?D!yc$!s1%Q?DO3eO3!y,>?<Q?EQ?JQ!xJ_!wc0?@Q>}Q?IQ!wQN?BQ>|Q:5Q>xO<S?LOBQ1[Q1[!wI'!vj$M!|3%!s@%O3eS?NO<O6f6O4Q?G!%@O:!$XG$?!%@O5!$99$?!%@O+?OO1S?Q!s1$PO1S?RO2S?!%@O9?OQ?!%@O&?QO2Q?PQ?!%@O&?!%@O'@O4Q?!%@O>!2N-$?!%@O/?TO1S?U!%@R?J!s^%V!s^0VO!%@Rn!&=I,dp!#^z$pB!%=6~!%=60i2r3HB!%?n$rO4i2s7heq_hv!s9%s!#5[/P!#8K$2Q4^!#UE$!wy$!/6d$!sG$R!#6<%W!~M+!&m`%012q!#7OBT!#7O$X!#7O'AQ?XO3S?YeQ?Y!#7O&]Q!t+$Q2RO1S?ZO2S?[!'Z1%!tW0!#7U$\!$<s$?]!sI%!}YA[Q?]!}YbQ?WQ?\!~FfR!u<%!#7''!|4$^!#7'$Q?COBQ?ZQ:u!~^R2RQ:u!#Dh&!v7$_O<!~f+?M!#6z%!xa$?W!#;I'?\O2S?`!v]A!#:u$?=Q?W!wK,!sK-|O1S?aO2!v;m!v-%?a!v-$O<f1O4Q?`!#942SO2S?!&C\$!td$S!#94%c!#5H%d!#94%!sI0!#94/eQ?HQ?bQ?d!sL2!#8w$f!yr%?K!sJ$b!#8r&b!#8r+bQ?b!#8rFcQ?f!v=f!#A,$!yR,SO2!#8|&!#8C+!#7~%8O4Q?e!#7~:!$%'$?gQ?T!#7g+gO1S?hQ?UO2S?i!#7_9gQ?h!#7N&hO2Q?TQ?U!s7'U!#7_&BO4Q?i!#7_=K!tO%j!#7#/jO!%Q0@!2Fp$?k!s[0kO!%Q0~!%Q0R!&3bE7y!%j{%:uO2O3Q7vQ!%PQ+!%PMIJQ1]Q8X!si$!&}j,!%P$-fp+04;!#9k~!#9k4!s+$ri2t4dHa!u;%t!&4M%!#9g$]Q?:Q?Z!u'&e!xQ$C!#e3+!$#M$2g04;8!s906!sd,78!s\&?3!#K<+!$$-&2!#:9'S?leQ?l!zX'WO2Q>{!#A:%?WQ?\O3O1Q2>!,W}$?mQ1A!s1$g04<M!~g&T!#;<%n!tC9V!tC,S?o!sW$g04=!$pr$!#Fy$!s1'LQ1^O1S?p!$-P%1!tJ&1O1Q?mO5S?qf3f2Q8z!tq'n!tR+!#;7$r!+1'-1]Q?nQ?oO2S?s!sO+?pO2O3S?tQ1IQ6b!s+&6bO2S?uO2S?v!&q2$zQ?tQ?vg04?8S?w!sw,!yd%]Q?r!#9;%x!tS,]Q1|!zp%2S?yQ6!5zy%!sc%f0!sA$!zb$l!ti$rf1O6g04?VS?z!uG$yQ?x!$%B%T!sr&3O4O6Q8zQ6bQ?uQ6d!s2&6bQ6dQ6d!#Yi&g04@2S?{!u]&nQ?sQ?qO4eO7g04AB!v'%!sD&q!#QW0!#qF+Sp!'J9%!#q2&p+045!#w$,p+046!s627!s628!s629!s62:!s62;!s62<!s62=O!-{/@!#[]21oO2!#SU,Q!#^a-!-VP&!#Se$1oO5!#BxB!2S_$?|!#Bx'GQ?|O3S?}eQ?}!#>q&!#BZ&X!{u&~!{u9Z!#[7%@0!{x$@1O2S@!}C&@3!sp2!|'$@!}c+@4!#<0@@2!sc/?aO2S@5!sM/@!tH$6!#?lcQ?~Q@5!#=BeX!ty%!#=B'XO2!#@c,Q@1Q@6!we&!u,$!~7%!s=$O3e!#=d/f6O4Q@4!#CH+!u~%Y!wU%@7O!#Wx0Y!#S{$2S@8!#C_I@7!sa+!#COiY!st%!ut+Y!ut0O<f8O4Q@8!#CY2ZO2S@9Q!#Bh'Z!#CY$@:!y<&;!#CY$!sI1:5O2S@<!#C\&@=Q?HQ@9Q@;!sO2?IO2S@>!#C\'@9Q@9!#C\%@9!#C\'!s=$!#C\E@:Q@>!vJfZ!tl%!vJ+!u{$?!#C_;?O4Q@=!#C_:!2H\$@@!s@5P!s@%A!#Cv'@@O1S@B!s1$AO1S@CO2S@D!#C~8@@Q@B!zn'BO2Q@AQ@C!s7'C!#C~&IO4Q@D!#C~=!21}$@E!#CI-@EO1S@F!#D%?S!s^%G!s^0!%42$!sU&!#4;0b!#=2&S@H!sZ0H!#D]VfIQ6bQ7Uf2f0f!#^&&JQ7UQ7dpB112Jf3Q7fO1Q7afL!sR&7!sR4^!sR%Q8HQ7[fO!sN&<!sN4!&Oi$Jf=!sz&SfR!sR&A!sR39?!sR&B!sR%9!zp+1Q2DQ7jg00O@g00KHS@I!&rW$MYS@J!sG$QO2Q!s<$Q!s7&PO2!s1'OO2O3O3g00Q>O2!#G<&O3!#G>'!'1L$!s+0!&cE$f3Q!'1h-3O2f3!'1h+O4f2!s4,!'2&-!&jI_!#H&%!'1^$mO2S@K!&jL&oO2S@L!#H8$!&OD'!%s2Ag04BVS@M!tW[8MQ8T!tA%@K!&ep'!&`cD!'3_'S@N!ts-!tW]!'2}2yO2O3S@OQ!v0'!t@+!uMJ!#L&%5O2S@P!uX&O!%uXM!s+$ei2u4__x!$@Q$uQ!#68+J!%u\%oO2!&yf$e!s:,_O2f3O2!#kI$!~n$Q!sH-!sK&yO2S@R!sg%!sS%Q1]f3!#UP$@RO!%vK7!&Yj,uf0p+05!s'$6!#B;'5!1y`$!%NE&!'Dq$!#Ml-gi2v2z!'ES$v!s+$!#MN$_!s8-!#Ml$^!s8-!#N>-v!s2-!#NJGi2w5cstr!#OI$w!s+$!#NYA!s+$ti2x4dHl!wi%x!s+$sg04C:p+04WQ:5!#E,/!2xa&Q1oO4S@SeQ@Sg04DI!#tl%fQ?~Q@0Q:u!s]0!2nY'@T!x>$Q?_g04EdS@U!#75%?~O2S@VQ1IQ@3Q!#IU$X!ss$2Q?qO4S@WO2S@Xf3O3Q@UQ@3Q@Wg04F?Q@VQ!s>%O3!#{%$Bg04FZ!sh%:5Q@TQ1o!#K+$f0Q7~O8O>!#uP/fQ6PQ?~O1Q@0O3Q@Tf2O4!#GUB\O4O1S@Y!#GU'IQ@YO3S@ZeQ@Z!#GU2Z!#B~%[!#GU8\!#GU&\!#GU$]O2S@^!#cx4!-pM$Q@]!#GR'_!#?~A^!sc/!#GR$`!sM/@]O1S@!#CodQ@[Q@`!#A8l@?!#GH/]Q@a!#?G&a!#GH+]Q@a!#GH38O4Q@_!#GH2[!wH&b!#GH1!2\q&S@c!#GHJb!sa+!#GHi[!st%!#C|'[!#GH2:O4Q@c!#GH2\O2S@d!y7%!s6$!#GH%e!y2&!5|b%!sI1!#c{-@gQ?HQ@dQ@f!sL2!#GE$h!#GE+dQ@d!#GE&d!#GE+dQ@d!#GEFeQ@h!vGf\!tl%!vG+\!#c{=AO4Q@g!#GB:Q!uw%iQ@E!#G'+iO1S@jQ@FO2S@k!#F{9iQ@j!zI'jO2Q@EQ@F!s7'F!#F{&KO4Q@k!#F{=T!tO%l!#Eg/l!#c{A!2:4$@m!s[0m!#Fx<d!#Fx+n!sZ0n!#dWn!&o<%!#dZ=!#@A9!&6799S!#@[GuQ@PO3S@oQ7vQ@o!#?]'Q!'N@93O6S@p!'%K<!z'$!#?y$!&q_'eQ1IQ9!#:C$]f0!#@y%qQ@qO2O2!#HM$!#>r'ff0Q6cp+050!#eAw!#=lM!s+$!#=d%!u<&1Jp!#T;'O!$5|,Y!uK&rQ@!5Hk$6cO2S@seQ@seg04GoQ!&Ic4YQ@r!&IQ&@t!sm+3eg04IBQ!s9/S@ueQ@ug04JQ!sp6ZQ@<!sp+vp!$HX&hQ@[Q@!~N$ZQ?qf5fLg04KiQ!sJ$4Z!$2>$!#=i'7O:Q:7!sC%3h!#=n%hQ6PQ@[O1Q@\!#L,$4M>!#@7%i!s'$!sG$bO1S@w!|F0]!#<~&xfLO6Q!&KN'i!t$&iQ@wQ@xO3O3!s8&j!$5T+\!$5T,!sx+^!}@&3Q1Eg04NV!t5$p!#5&&!#@<$p+04Wp+04!sD$Up!#rE&Rp+04!2_zK4`O4S@y!+@D$@z!t2$O3S@{p!$,1&Tp+03kf0fPg00Y!+>;$!+A^@@zO3O1S@|Q1]Q@|!+A</!sB$2O4!xE0!#?[&]Q1_O2O4S@}!+??'@}Q!6bq1!tr&!&nl&!tP'@yO1S@~!s|$!tqD!v6E!2Xk&SA0!uD$A1Q1]QA!+CZ0!sB$!uD/f0Q9FO4!$e8%KQ6q!tX/Q@~!v1$~!u^&!#J8$!uq$4O6O3fhp!$Q@'f2f1f!y^$oOH!&U/%!xqR!x3/f0O>f5!#FH$f!#f|0!/-s&!#ih2h!#ih1>!#hP1?!s62!2L?14!2BX14!2BX14!24$14!2&F14!2&F14!2ZOD!$XO^d!$XO:c!sD%!$XO:c!$XOQd!$XO1d!#vs$!t4$!s7$!sL$`p+04_p+04^p!xg0[p!xl'Yp!xl5!y$$!#^5$p!xv'!xn$Pp+04Op+04Np!&^Y%4Lp!$Yo\@p!$Yt0!$XO?!s+;;7Q;0!%GK1YO2SA!%jy,:|!$OO$A!&9L-4[O2SA!%$-3:!%,;%A5!$R7/aO1O!%ks54;O2SA6!$Og+<7!$OE8;A!s}&!%,?6_!#vd$A!%J^%!t34=O2SA!&9I%A:O4Q;2!$OsD!t%'20O2SA;!%Jt?QO2SA<!t|-!%0Y$SA=!$SOH4!sU&>Q!$SO1`O2O2SA?!sR-;!sR&!&9O-4ZO2SA!%1n&!$Sp1;5!sX&B!$Si?!+v9/!tu8!s`/A;!u}2!u&,_!wL:<O2SAC!tZ&D!v]/]O2SAE!wYEA!%SH7=|Q>2!#yc&SAFp+02eQ!$]+$aQ2?f2!%MfP!$`Q4!%Mx7!s;$<!$wv$1O1SAG!s1'O1SAH!s3,!s$9SAI!$`[%AIO2O3SAJQ=Ig04P8SAK!$`A%!$`9'1LQ!sy$!$`\+!%;e-AGO1SAL!sD'!%Mx-:i!t='M!%Mn%AM!t=%NO4SAO!$a+%!vT'!%H4%P!w:$!}o'Q=jO3SAP!$aJ8!v9,NQ!%L]$!u_3!|+$!%NA4NQ!$b$,ASO2SAT!%Lv1AU!x35!%<G1AJO2SAVO!$b50>lO2QAV!$b52AJ!$b5@!v-$O4O2SAWO!$b5,!s^$AWO3dQ!%Ln7!s+;;^Q;W!#321!}a$X!}U-V!{y&Y!~//\O2SAZ!{y3;S!}$0!#p:'2QAD!~;$=1!}q9;e!t3&[Q!#6=4!2h|$SA!7##$A@O4Q;9!}DE!sc'!#5w$]!#5w?RO2SA^!t^-h!#8A'!#5tDY!u2&_!#3p2a!u#%3O4Q!#:#'!#5S2[!t7+!#5P;]!#5PP]!uV,A?QA!&B$/^O2SA`!vZEA\!vM7>sQ>uO!$bH,!,$7$2bQ2?f3!%<[3!%Rs&AP!$bo%>l!%R^+ANO!%R^+>l!%R^6AUQ=dQAPQ>kQAQQAS!%RY%A!'do&!}p%!#`U&AS!%R\%APQ7|Q6qQ7|f!xj$b!|p&!#3>-b!#3>%f0O3!%0z%!sH2d!sH/!+JG^h!#Dd:g!sD%!#Dd:g!#DdQh!#Dd1h!#Dd$!t4$fp+04ep!$OU&!#DxE!#Ds1\p!#Jk9!#Dx~+04A!+JG<!}J<!s+$>2Q=!#DF$Q!#=R+wQ={!}d&c!#4}-_O2SAd!sL&!#CJ+!xv$e!#4o$!&3R1iO2SA!&8s0!#AU0!#4-%!2^'$SAf!#?\0<!#Cu$!#E$5!#4y<!2^>%Ag!#4y?UO2SAhQ!#B+$!#4kD!#H&$SAi!#4k2d!u#1=3!sO&j!vV/^O2SAk!sL&!#512=!sX&l!#54?`!#54PgO!#C^:!1Ug$AY!#GfIAf!ve7A<Q!#G;&!#59$i!#4s$f1QARQ!#>?2!#?{$2?f6!#5S,3i2y2K!+sD$yf1!#3`5c!#@B'mQ7}O!'Xy&!%hE2!s%~!s%K!74OD!s$eSAn!#q6'An!%07&jO2SAoO3SApdSAqQAp!&|%%Ao!vJ$!&Za$4PjSAr!sZ&!v{%fO1!#}s$SAs!v|$pB012hf1QAn!,$`&7|Q!s\2!~C&nO2SAt!w[%!#85+!sW&!$i?$SAu!sF&WQ11!+v:$SAv!'rO%Aw!s>&1f0O3SAx!sd,2f1O2SAy!sd$SAz!'\C%A!$G{%!,,T$SA{!s>%g04QG!t@%f1n20!z6'1!,0V&!uM$p!s+$qSA|!t}&Aw!z6$p!s+$qSA}!,8++!u^$gO!tS$~QAn!u/$B0!w@'~QAnO3SB1Q6e!#;5_!/X9:4j!sD%!#;5:!/X9Q4!/X914!/X9$!t4%ip+04hp!#;DM!#Y91_p!#;I4!#;D~!#;D'!&1&9B2!&H`M!&$z3PO2SB!#7g$Q;?!#5l1!tO$O2SB!#U<%B5!#80-bO2SB!%Z|1wQ=@!sR&!#;q0h!|T%j!#;q0lO2SB8!ty9=!&Ii%B9!#<&5!/Y|$SB:!#:%0>r!sZ&;O4Q>p!#89D!st'20O2SB<!#<,?XO2SB!&#=,=!#Z6%B>!#<>G=!vc'?!#:=2gO2SB@O2SB!%cF54EO2SB!#Z4%BC!wG/aO2SB!&6X&!#<Q1=!#<Q%BE!#<Q?c!#<QOB<!#<Q;!#@S$AcO4Q;T!w>EB:!w1@TO2SBF!uD-!#_&%BG!#<o&SBHp+02lQARp+02hQ2?f9!#<Y-p+04?g04X>!z=$Q1!}Z$@!$09BiO4O1SBI!#9n&fVQBIO3SBJeQBJ!#}x:!$$q$BK!s@5\!s@%!+23&8QBKO1SBM!s1$LO1SBNO2SBO!#~?8BKQB!%wt&BMO2QBLQB!#LR&BN!#~?&UO4QBO!#~?=!2GL$BP!#}--BP!#~?A_!s[%Q!s[0QO1SBR!#}f>!#}Z-!#}r-gQ7[Q7hQ7a!$c?/!+#1B!+LjUg00V9Q11!++L0QO1O3SBSO2!+#e+=iO2SBT!$?/GBTQ85QBS!#~:+!+$?;!$/^$T!t,$Q1UQ=i!7[m%f!sU%!$c\~!$c\2s!t],!3ip$UQ1X!t]&ef0O5O1!$##%y!s+$O!s21012y!#@7&mQ;HO3Q!#BQ9QAs!sF$!#B39t!sc%!#Aq2u!s=&VQAvO1!#Aa%BU!s7$xO!t%+y!sM$SB!'nl%QBV!sH${!sY'g04V=!#AJC!%-r&B!$bk$1QB!+#7$o!s+$SSBXQB0Q1VQB1O1!#rm%B2Q!#3q'T!#3q4!&4WQ!s%5!s>4!#eo,BY!#G2,BZO1!s$ASB[!#eo%B!,P+$B\Q=IQ!#ej'82!#eO+!st$!%z68!tD$!#eg+A!&4E&!#e}$SB]O4SB^!#eU%!v:'!#eU-B@Q=QO3SB_QA!&4-7!%Gx$YO1SB`O1SBa!u8,bO2SBc!#d{1Bd!#826!#d{/B\O2SBe!#d{1ATO2QBe!#d{2B\!#d{@!uT$O4O2SBf!#d{-!s^$Bf!#d{SA=QA<!#BB%!#mv6GO2SBg!#;%%h!#=y-cO2SB!&Mk&!#VD+}!#:I$1!#<a%!#<%-mO2SBj!tM1iQ!#Ax4!,8y$SB!1Ru$BCO4QAe!#=OD!sc'!#Ag$l!#S/72Q!#U/$!#AID!#wD%Bm!#?52hO2SBnO2QB5O4Q!#E<'!#@s$A!%yu@d!#@bPl!u0,BAQB;!#YoIBk!ur8!#YU+!#U{$m!#d6$iQ2?f:!#d6;!|F,c!#d$'AT!#dA+B]!#dA,AT!#dA6BdQ=dQB_QASQAQQBb!#dA%B]Q!#d6'Bb!#d6%B_Q7|Q!#d+1Bn!}m$!#c}7!w^'jO2SBo!sN,!#Ot^!/y7:4n!sD%!#Ot:!/y7Q4!/y714!/y7$!t4%mp+04lp+04kp!#P0H!#P'1cp!$&HH!#P0s!#d'ZBGQBF!#4:%T!{G2!t1$O2SB!%Tl%B!%Tl/fO2SB!%Tl&!#NT+}p+04!$D;$B5!#4:/40O2SB!%Tl0!#Ll0!#3U%!/z:$SBt!}i/!tb-HO2SBu!tb$O4Q!#P?2!#4U<!/zH%Bv!#K3?\O2SBwQ!#M@$!#4bC!#S3%SBx!#4b2kO2SBy!u78IO2SBz!u7'!s=+eO2SB!%U|9=!#eU%B|!#5C?g!#5CPv!uv2QBoO2QBh!#S5IB!%Y-7B=Q!#Rb&!,`p$0Q!#dH,!#=d2!#>n$2?f=!#dH0z2K4pB112z!#dH2!w#'iO2SB}!#?B%~!#_Q$?=!#3o$Q1YQ=lO3SC0dSC1QC0!#Ex%=l!#Ex,!#`h'!sy'lO2SC2O2SC3f0O2SC4!#aO01Y!#aO6!xT$1YO2SC5!#e}%aQ11QC3!t:/f0!sJ&6!sz/0!tE$Q:M!s-&!~E$l!#Pg%BQ!#NE4!$/o$C!$v+%BRQ78QC7O1SC8O2SC9!#PH9QQB!%E-&BRO2QC7QC8!s7&C8!#PH&YO4QC9!#PH=b!tL%:!#Ok-C:!#PHA!+be$C;!s[0;O1SC<!%4a~!%4aF!'^>:\!+&uF!%4]'SC=!$kP-!$P%9aQC=!+VCIIQ8_!+bA%!8++%IQ8V!+'^$1!'^G0!%5?&5>p!$Sl$!ss$!'^<~!'^<1SC>!{y-!z}%!{O%?!{s%A|QA}!#<S%!,/r%SC!&;H$1!s;'O3SCA!#gva5!01>:52!$ip%!#?$85!01>Q5!01>15!01>$!t4%1!$k;&4op!#?<H!#?71gp!$B^\!#?<_!#?$[>QB!#b<$!#9&,!#;3,NO2SC!#c7%C!#c7/jO2SC!#c7&!#>H+}!$W,$1O2QBq!#;h04O2SC!$;f0!#<g0!#>$%!02A$SCF!#?$9LO2SCG!#?$'s!#;1D!s~'20O2SCH!%j=7?Q!#=4$!#>sD!#BP$SCI!#>s2oO2SCJ!u&8MO2SCK!s_&L!v4/iO2SCM!sY&!#>v$B7!#>e?k!#>eOCH!#>e2!t~+nO2SCN!t~8KO2SCO!#C+NCF!#?57!#Bj+!#?5$4!#fc$30Q2?f!2=$,!#{e'!#3#;1O4O1SCP!#fL'^QCPO3SCQeSCRQCQ!#<f%C;!#:c4!#5B%S!#<f$C<Q78QCSO1SCTO2SCU!#<f8C;QC!,5;&C<O2QCSQCT!s7'T!#<f&]O4SCVQCU!#<i=f!tO%WO1SCX!#<7,WO1O2SCY!#<o=!,ME$CZO1SC[!sa-Z!sa%\!$d|m!$e#9!%&70!s6E7!#V0&!%&&_!%%|$PO2SC]g00AcQ84!%%nHQ!,5zY85QC]!t1'@p!t6/O!%#:Ifi2{4__p!#7#${!vr-\Q1IQ:Wf2O2f4!$~;9f!s+${f0Q6cQ1Up+05B!%M0$+05BfCp+04Y!$~65!#hF~B212s!#@#%z!s+$O!s2-!s8+012z!#?-%B~!#g-$!#I0:C4!#h&0!#Hf/C5!sc%!#HS4C6!s]/!#HI%!#@M,C?!s`%BWQBXQC@Q1VQCAO1g04Y[!|\%!,me%!#=3$<fA!#8d%!s:$!%Kr&n!$he$C^p+01MfyQ!#3b$!~?/CXQ!}h+C[Q!}9mQ9TQ!+iE%5A!+iE~!+iE4!s+$s!uc~!uc51!+mS\!$q2$!+cQ'!#HcEJQ@qQ9FO!,N2-!w&~!w&?1JQC^!#?z+FO2O2efCfBO?!/&T,4bfAO3Q!-#b14cfBp+04oQ2Ff0fz!,u]$6sQ2A!s?,O!,vV%!s8/!#G~$!sO%Cp+050!sO/!s8/!#I;^6!#I;:5!sD%!#I;:!2]?Q5!2]?15!2]?$!t4%4p+053p!#IJM!#a[1jp!$G0W!#IJd!#I;Z!#Bt'<A!#^M1[O2SC_!s;2kO2SC!'gg54QO2SCa!#]p3mO2SCb!#D07p!-d0%!#FV$c!#DE&}!wI$O1O2QCL!ss17O2SCd!#F5=p+03!'N<'Ce!#E@1!x@$!#J>%f!#J>9OO2SCg!u=43O2SCh!#FGD!t3'!#JK$i!#FT6:z!w:-!#J,&j!#J\G!uZ+!'TN&SCk!#Hf152!uO:PO2SCl!uO4lO2SCm!sV&!#bX1<!#tY$SCn!#Jq?n!#JqPi!#Jq:51O2SCoO2Q!#P;/3oO2SC!#brEC!$H<7:}!uG-!$k++!#Jq&7QBcp+033Q!82M2!-,L&fE!vu$!#5H-F!za$!s8%73fGp+054!,o2'54!+T\$Cqf0!#K^B7!#K^$r!#K^'dQCrO3SCseSCtQCs!$3/:!vd$SCu!s@5!8=n$CvO!$3/&CuO1SCw!s1$vO1SCxO2SCy!#K}9uQCw!#Kl&wO2QCvQCx!s7'!s`$z!#L$$cO4SC{QCy!#L$=!,ZB$C|O1SC}!#KE,!s7$~O2SD0!#L'=!,?2$D1O1SD2!sd,!s7%3O2SD4!#?6~!#?6J!%K~$!+[$'!#?6F!,fH&9t!#7Y$!#?<+G!#?<~!#?<;81QCqQ82Q!z2%!xE/C}Q!wk+D2QD4!+ZxC!sz%!,+40!t,%O2SD5O2Q1UQD5!,+2&!|0B8!|0$D!%aX'feQD6O3SD7eSD8QD7!#Th&v!yW5k!yW%9!#Th%x!yT$9O1SD:O2SD;!{i:!{X$CzQD9QD!,xN&D:!#T`&dO4SD<QD!,XZ&!v3%!{+=!,FR$D=O1SD>!{+-=O1O2SD?!{%<!,br&5?!#3V$D@!,br-D@!,,$0!sR&A!sR&A!,,36!{{G8H!{{$!,,D~!,,D:9|!,,DzQ:0!,,EP!vl&I!vl&B!z{&C!wH%DC!sC$fD!,,P&!s+$!,,E-!}c_!,,EF!+_K$O!}fI!#Pnj~Q!+h>%5Gp!$mJ$!tT$!#VK~!#VK4!,'b%fG!#>4&!2&g,!,'],fH!#Bp/5!x7$!sP,SDD!,'b3!#3T$!,'h-!~E;D>QD?Q!,&,D!u%%!,&34fH!,&0%DDQ!,&0K!u@&6!u@4E!,&86fJ!,&5ADEQ8sQDE!,&52fIQ6P!s>$!t]3!'-K'!#C7'7O2SDF!'CE/9t!'C0%!+o_%DGO2SDHO!+/T7p+058!|q&IO2SD!&yI'SDK!&~Q1!t>$QD!#h_$D!%:0$!sD3!#<=$SDL!#8{%@QDLQDL!'CL5DFO2!ss';s!t&-!'CK&DF!'CK+DGO3SDMO3SDNQ=n!sB$L!s<$!'CI'DNQDL!'CId5=!#Rb:<!sD%!#Rb:<!#RbQ=!#Rb1=!~6%!t4$;p+05:p+059!wg$!v<$p+056p!#S,9!#S$051p!$5gW!#S,d!%7dWA[Q!+GR%!#M++!y\$O!#M\5!'\7&SDPO4SDQ!s@+5!}A$R!#Kl7p!/5F%!s_%S!#L%&}!w-$!#>D$!$6?6!'YE&SD!&cR$!+I-2!sW'AX!sM&V!#M'1!x+$!#RN$D!4N%$!t35!tf,X!uw/:O2SD!+@]J58!#RN$D!+@]@jO2SD!+@],!%+E%SD\O4O4SD]!#R^CA`!sX&!+@I25!+e^$D_!uX6!#S2'D`!t\-53!v,+!#RT1>s!sU&a!#RT>55!#RTODZO!#RT:8O2SD!+QE74!+P;'D!$y@/6O2SDd!wcEDW!wV7=1QA_!#R_$SDe!#Rd$>!#Rd%:Q2?fK!$QIA!$QC7!%8I7NQ1>!$NP'Df!$Pu3Dg!s95!%7U$tQDh!#96$iQ!'L@-!tZ%:rO1SDjO1SDk!$P}+!st$!+6d0lO1SDl!sI-f!sI&DGO4SDm!'LX/!s+/DQQ!~':QDJ!vh'DTQ!}Q,!z}'!vq,!wQ&!$vp,!$QV+O2SDn!w85!$QB1DiO2SD!&qT&!$QB&BcO2QDo!$QB2Di!$QB@!ud$O4O2SDpO!$QB,!s^$Dp!'L`VCjQ!+[D&DqQC!+Gu54!+U|'DrO4SDs!}7,5O2SDt!sY&!+/~&!#5l%;!v@%uQD!$QK$:!&sQ7wQ!#b}%SDv!{e2!~r$!#5Q%w!#>q$`O4QA6!xB9!#5%4!2m&%Dx!|Q7!#d/-<:!tQ&y!|`%z!#4t;~!~X3!+rf$D{QDPO4!z-,!#4>$Cc!#4,?6!#4,Px!u3,D_QDXO4QC!#3HFw!#3H7yQ!#aI$O4SD|!{U%?Q!{6%;Q!8&t1!#<s$!+4H&DbQDMO3QDJ!'LN,:>QDJQ!+zR@59!#DV%!'N$$SD~O2SE0!'?%'!#xx$DI!#G,%1@Q:JQ!sF+!+z@3D!/S0$O2SE1O!+z@&DJO2SE2Q:MQDIQ:NQDI!#V[&|QD1!#VD%~QD3O2SE3!#V<9|QC~!#^n&~O2QD1QD!$,v&D!,\X&2fO4QE3!#^y=!+O'$E4!$A1-E4!$Af@5!,\~$E5!s[05O1!+yP~!+yP~!+yP-9}!#VH@!,67$!+yBV!+y83!z$$E!|q$UQE6!$Ao2!$Au1Jp!#F#&`O!+y8~!+y8IE!#P'$O2QE1O3e!+W7%DJQ:\O3SE7Q:^!s4$!+xn-E7QE1!#L,e>!#L,:=!sD%!#L,:!3%[Q5!3%[15!3%[$!t4%!#L2T!#x4052p!$Zs\!#L2_!#L,KDsQ!#<$'!#8>8}O2SE8!#8A'!#<7$SE9!#<:$!#:C&!#7c@!#D,HN!#D90N!sS1O!#C_'E:!#Cr3E;!s95<!#D,%E<O2O3SE=Q!+v[2N!'6A$E>O1SE?!#Cb+!st$!#D,+!#DH-!tJ$!sA$EO4SE@!#C};!v}&!#@Z5QE0!vl&O4QDtQ!vi=!#C}2!#D$$`O1SE!''r+2SEB!#;u6!#D,/E=O2SEC!#D,1DnO2QEC!#D,2E=!#D,@!ul$O4O2SED!#D,-!s^$ED!#D,VB7Q!+ko&EEQCEQ;g!#Mx-6O2SEF!ze?!#=p$:!#6n%GO!#M92}!~-$O1O2QDXO4SEHO4Q!+lp2!t#'Bw!tY&I!t281|O2SEJ!t2$DPO4QAC!tiA!#?a+!1<X%E!'4I7B8QB?O4O4SEL!#D%:;@!#D%2;!#=?$MQDr!yf%!sO&!$HQ$x!#D%?7!#D%OEK!tz,D{Q!#Rc/48O2SEN!u~EEJ!uq7>pQB9!#D6%EO!{f%@Q!{?%<Q!8=&1!#D6,:ZQE8!+j>$E0!#D6,;jQE0!+j9?E!,?X%EP!#d&$EQO2SER!#al'ES!'a?2D~!+ho%SETQ!sE8!uJ%SEUQE!&m0$@QEU!#aw'EUQEUO3eQETQ!+j%$D~!+j%6!~}$!t8%Q;s!tE+!#b,&!uN%3SEVQ;v!u\'!#<m+VQEU!#<me!1J&:5>!sD%!#<m:!1J&Q5!1J&15?!$\6+!#<rU!$6$053p!$XQM!#<rn!#atQ!#5I$!}&9PO2SE!+^C+QEFQ!#4j&!#3+&!|?A!#<j<N!#<j6!#9`,;xO1SEX!#<H4Y!s95Z!#<[&Z!#<[$[Q!+iS-!#<K/Y!#<K/!sA0X!sA&<0O4SE\!#<KA!vU8ER!vJJ!#<K2NQ!#<C0]!#4&6!#<C0[O2SE^!#<C1EBO2QE^!#<C3[!#<CA\!#<C'_!#<C/[O1QE_!#<CVA>Q!+h2&E`!#7P+5O2SEa!#<P17O2SE!$;c8!#;D/;!#<P%c!#<P8=!#<P$`O4SEdO4Q!+i@2!t#'AE!tf&!$;_6;!#<P%!$;_$DrO4QA!%ixJ5;!#<P%!%[}7BjQBm!#9[$h!#<P;3!#<P2<!#7|$i!u5-!%CB%Ej!y|%!s`&!#f|0!%0,%SEk!t@%l!#<u;8!#<u,SEm!vQ9!~t0!%[^+SEnQEM!#?n$!xQ+9O2SEo!vQEE!%[\8eQAiO4SEp!u/%q!|A%AQ!{z%=Q2?fN!#Z6;EW!+gX$ER!+#^0ER!+#^-!+ch3fNf!+fj3Q:[!+ac&TO3SErO2SEs!+c$8!uS0jQ1BQ8!$s-$E!zn$u!#=o+v!#=P2EQ!'c'&EvQ<ZQEP!+f?1EQ!sM&!+f?5Ec!#|/,E!&wg$!uU7OQ!+f2/!u=;!tw+!+f2&!+f#9!sfD!+ez%g04[:!+iE$Ex!wB,;f!sP,!+f+&Eu!#3~$<O!#6I&xO2!sM$e!wO-^O3g04\H!+ev/!4K5'EwO2SEy!u_,f4!'gR$Ew!'gRAER!'gR/!wZ'!'gR&ER!'gR$EzQ<c!s4$!+e[0Q<dQ2AfMQEz!tK'Q1GQEr!uY$mSE{O5SE|!uE&!sY%!s5$!+eSd5@O4SE}O1SE!7bp65!~A$@!#Ah;?!#AhQ@!#Ah1@!#Ah$!t4$!#AmT!$Po14p!$s@R!#Ami!#AhR`QEa!#502Ey!#>9,bQ!#9w&EhO4SF0Q2?Q!#4y@!%Fv<!#t;4!s8-E>!#AE3F1!s95!%F#$tQF2O2O3SF3Q<nQ<oQ;H!#Ve&!#sd,!sg$!sM$4!#A^2E?!#AY$MO5SF5!#AY/!u[%!v@&lQ!#9@1En!#5{&C!#5~-f0!w>+I!#3/$F6O2SF7!#9J$EoQ!#8V$!vX'!#An2!v$-=X!ua%8O1SF9!uq,:O2SF;!#926SF<!#B1/F3O2SF=!#B12]O2QF=!#B12F3!#B1@!v<$O4O2SF>!#B1-!s^$F>O3dQ!+ep/f!'aA&Ey!+em0E{QF6Q!#BW$!'g}1!+eS'F4!+eSCA_Q!+dX%Q!#|b+!#@X<<!#BI$F?!#=:5!#CA-8O2SF!#>m?F?O2SFA!#C76>!#C7$P!sy$!+f+1!$%R0!td+1|O2SF!'K&$Ej!$+|5!uI?20O2SFC!$'d?nO2SFDQ!$%l$O4SFE!#C09:!t7/p!$4D$!#Wo+wQA!%b}%FF!~p%!s]&!#C,1^!sK&G!t;%H!u43!#C,'9!#C,-FI!t`6!w>3C!#C,+FJQEi!#ZB%!$/4EFB!vA7D[QD\O4SFK!v9%!+c2$B!zu']!'i8&3>!'i8$O!'i83F<O2SFL!'i8$FLO1O;!#C%+F;Q<JQ=KQ!&9m1!#5G$Dj!~+%M!~5'N!%SK%FN!#4Y$OO2SFP!#Yi+3!s/$@O2SFQQ2E!s4%QEtQ!+[D1EtQ!+[?$f0!u@&F;!u@$SFR!%<V/1O4!sn,=Q!sn3=QQ!+aY$!#4R3!#7]-NQ!+aA4O2SFS!s\6!#4s+O2SF!&:n2FUO4SFV!#y//!x4-F:QFP!x&$!v-%!u{EQ!u{&!t83O4Q!t5-6qQFQQF!&;k%!s1$!sE$!$?@3F;O2!tQ';s!t^+6!w',!%NK'FOO3O3SFWQ<c!wD$K!s9%6!u/EF6!x+&QFWQ!ww0101O4SFX!to$Q!#BDbAO4SFYO1SFZ!#BD6@!sJ%2SF[!#BG9@!#BGQAO5SF\!#BJ/A!#BJ$!t:$!#BOT!$@915p!%6iW!#BOd!%vs9F]!#4?%!#6n-FHQ!#5@1FJQF7!#4w'!#48&!#46$!#={$>Q!8nA-Q!%b+J8!sG7!#BL1!s%':r!}s,SF^!s3/_O1!s$ASF`!#Bi&`!#4g$aQ=IQ!+ot'!#Bf/_O!%b1:!tD$2O3QFOO4SFb!#Bh0!vaC!#8@$=QO2SFc!vl4SFd!vo&U!vo5!#\t1FaO2SF!%a\2!~Z%!%a\3Fa!#AiAb!#Ai'!%a\/!s^$Ff!#\t%FQQFQ!$7@KnQ!+\Y%!$2F,!#>a<=!#A+%g!#A+A9O2SF!$om?F!&5S4}p+05!1Xi$Dr!w/%i!+$b+!s+&~!#A+5!3js$SFj!sy$FF!$8W5!uI?!#A+$!%_D7Cp!$6^%SFlO4SFm!$7Y9{!#@z2>!#@z1Z!#?N%nO4Q!#D='!$7g%e!t/%o!#@i;:!#@i/p!tO7!v{2k!#@i,q!sA'g!s+$@!+Nw%Ej!$;-IFj!$:y9DyO4SFr!#3i+CQ1h!t2,p+03?Q!8p61!#\|&FXQFVf0O5!#9l%F]Q!|d+T!#4UN!#4=7NQ!#A>&!#3[&s!#3n4t!#3n&!$W#$FuQ<ng04]d!,5x+!#3s/s!#O[&v!$#`2Dk!#O[,w!#3qV!yN%!+M29Q!+M,75?!+M,&SFx!#e`&!#8B3!#Al2!v;%8O1SF!,X''SFzO2SF{!#4{6SF|!#4~0uO2SF}!#4~2TO2QF}!#4~3u!#4~Aw!#4~'~!#4~/uO1QF~!#Oi4O!#AS&A!#\^$G0Q2SQ1G!,EE,?Q!,J8&!#\J$QFxQ!#P&Av!#P&'!~>/FoQ!|y2FqQFc!|F+!{_'!#I\$C!th'T!#I\'?!#I\$P!#I\4|O2SG1g04^PQ!9#n%5<f^Q>@QFxQG0f_Q6!+,222UQFx!z@$2g04_oQG0QF!#O]+78Q>!/g-$?wQ1@QG!#|>,F!,'$%G2O2SG3QFA!sK6!#Ek%AO!%\V$O2QG3Q<c!w1$!#`[$Q;s!sq'O6!'],&!zy&O1QG2!#Q:+]Q9t!sm&SG4Q!']-$G4QG2!']-$5<!sG&3O4O6O6g04aL!s>+>!&/Z&9tO2O4O5O:Q=EQG1O1O;Q!$`^/!#J+-!,`;+2SG!,[`%1@QG5QG5!#b5%1@!wm'{!#L1$G6QG5!#}#eB!#}#&SG7!#Fz2A!sG%!#b@:!4&^Q5!4&^'SG8!#Fw%!4&a$!t7%!#F|T!$;'16p!%Vg\!#F|_!#bC?!}PD!#6F\@!#6F'G9!#;^,!~>%SG:!#:z&!#5w$!#:p0!#:63!$:~:!#:E-!sP58!sY4NQ:h!#:Q2!s$;SG!$;f4G!$;f&G!$;f$G=g04bb!$;e,9O1!#:{+G!$;Z-7!tS$l!sn%>!#TW0!u+2!u8;NQ:!$ZQ3!s$7SG?Q:DQG>QG?!tv%@O2SGA!$#B5F!&#:&G5O2SGBQFl!#xs$G:O4SGC!#?g%!~v41!wD8!s5-!:[Q&!tr=DO2SGE!#@^6SGF!#;e/G=O2SGG!#;e2{O2QGG!#;e2G!$<xA!u}$O4O2SGH!#;e-!s^$GHO3dg04cN!#Ia8!vM,6O2!vJ0!#:M/{Q<PQG>Q1?QG@O3O3SGI!#C?8!t5,!w2'!sPBGFO2!$>iT9Q!+NH%Q!$9f+!#I3<>!#KV$G!$9m/SGK!#KY5:O2SGL!tA1!t#1GJO2SGM!#K\6!#<I$E!,Qo$GN!,#T,!s+$!$=N0!tj+1|O2SGOO2SGPO2QFn!$?|5!uR?20O2SGQ!uR1!$/h&QBs!$>?%SGS!$%e;U!#5o/!$8'$SGTO!$gl6!,%d'GUO4Q!#N}'!#Kl%IO!$?R>;!#Ki%SGVO2SGWO!$?XEGQO2SGX!w62!#7hUA!#7h+Y!#Og&!$C<FG!8Kb/SG!-,r&!$C2+O4SG[!|A%D!{V&@Q2?fQ!#LA5G6QG5f0O5!&6i>GNQGBQ!ww'G[O4SG\!t,$f0!t+>oQGIQGEg04dhQFzQG!#62$!#A_&GDO2O5O4O5Q6!tJ$!#SR'Q1@!'4r%Q!yj&DQ!+jD-FZO!+mh;!+t&75Ap!&ke$SG]O3O!+j>,C!83L-!t,&>RQF!$8`$1!tH3!+sn7!x9$!sS7T!sSE2UQGY!sa6V!t6OW!t6H!|\+!'w#$G^!u|-JO1SG_!t#4X!t#F!+rn9!w/$!w1,>OQC!s[CS!s[32UQCNO1SG`!sl,ByO1SGa!s7-oO1SGb!u24Y!v`OZ!sSHB}O1SGc!u;/p!&,3%!w+44m!w+%!7aQ&>O!%--$!uv=>?!uv,!+q^V!#PK%If`QGTg04Qg!|]&O6!|\&Pp!#\%$!us1E~!|\S@!ul%5SGe!wt-!yg/!|W+E}!|WO@!|WO@!|W49!|WK@!|WO!sS1!|4+!zS/!|=?@!|=Ie!x1$!vj+a!sV@S!sV4!y}'!{o+!ze+!{xB@!{xO!sS4Bn!uP1p!%qG$!wZ,C!sU0GT!{iE!uO'!{iYg04f?!#Rq\C!$Pr:B!sD%!#Rn:B!#RnQC!$601C!#Rk$!t4$!#RpT!$Q%17p!%`5R!#Rpi!%_L<!#>m%Q!#KW$!#>n2SGfg04gSSG!+8E'IQ!#W:$!#V,~!#V,~!#V,9!$M8EiQA!'6J$Q!$GU+!#D66D!1\i/SGh!#J]5;O2SGi!#E&>D@O2SGj!#J]6AO1!#En%O4QGB!sl0!$KX0!#Ir%!02<%GkO2SGlO2QGU!$N-5!#JZ<?!#JZ%!7a%/SGnO!$1D141O2SGoQ!$L4$!#Jd:<8!#Jd2!ua$p!#oH/k!#JZ%qO4Q!#M~'!$1D2!'9A$SGr!#Jk?!2u\'GsO2SGt!#JkGmO2SGu!#JkdB!#Jk+v!#Ns&!$QWFG!#sG/SG!-E\'!$QM'O!#k\%E!}r&AQ!9S[0SGx!~S/fnQ8zQ!;$B'n!$Kz,fnQFZO3SGy!#6]-!$&:PnQ!$%u&SGz!$%x'np!$%x~!$%x~!$%x+QGfOZSG{O2flQ8zQGzQG{fmQGgQ!;?_~!;?_N!63H8Q!%pSLA!#TY&|QEo!y~&z!z]?!~v%O!#X~%!,VE/SG~!#5G5K!}+3!|~2}O2SH0!#5D6QO1!#V^7!-BR&SH1!#5_6!sW+G!uG%SH2!#5p5!8aa$SH3O2SH4!t6/Cb!s]&5O4QCa!}hE!sw'20O2SH6!v10H7!uP'<9!-Gb%!%DdCEa!#4&4+05PO2SH8!v08n!w>6JO2SH!,c},=uQ<8!#6,?!8eK'H:O2SH;!#6,FH6O2SH<!#6,dR!#6,'H=!wT0m!wT&>O4QCK!wTEH3!wG1?!tj'A9QEe!#6>-U!#6>%QQ!84|0g04gmSH@QG5QH;!{&$!vo$!;KK$QH8QH4QH=!zd,!8rs&f7f6QH<QH0Q25QH7QH?QG~p!#4^5!76y&f1f0QGDf@OS!%hN$!5m]15Op+05N!wd$p!%1q%5Ip+05Hp!%]m%5Ep+05Dp+05!32cK5!28r,5!8g]$5!t=$Ff@!5&R55DO!4q0-5CO2SH!6\u&!%rJ45!8r5$HB!s@5!8h'3@QH!9dZ0?O2SHC!#Kt'p+04!#[V-p!&GW$!s601!s622!s623!s624!s62!+Uh15!+Uh157O!'ivB!uB&p!~e%Wp+05Rp!3bU%5Q!++7$!#JhV!6;L@!s-&!7]=B!:W;e!s-$C!s-&DfQQGg!#;@~!#;@~!#;@'!&O0%SHDQEN!#;@%u!#3_>!#85$N!#;@$H!3o~/SHF!#7$+H!#Ck?HEO2SHG!#;66P!#;60CD!to&H!#;+?B!%UU%H!%,]6!4A{$SHJO2SHKO2Q!#6E$l!#6ED!sf'!#:s$L!ud1!#oB';V!-tY%!#:sCCE!#:s7OO2SHNO2QH!';h-5IO2SH!%]f&!#:[$!,@o-!#:[5!9'|'HPO2SHQ!#:[GLO2SHR!#:[dQ!#:[+SO2QH1O4QCG!w'EH!#sv0H!%_$&QACQEI!#:J-T!#:J%PQ!8S#0Q!#:E%Qp!#8l'!#:E&NQHKQHS!ys,!#:E0RQHGQ25QHMQHTQHFp!#Gx5!#:E2a!#:E:Np+05Mp!#;q&!#:@1Fp!#:@&!sS$!9,kK5!2QD,5!9,k$!#6D$E!8T@,HA!#:9-BO2SHU!#:9<B!w/%VQHB!#9}-aQH!9,K&!#9s1n!#8[0!#:'~!#:'<!#9sEap!}e%W!vV$f~p+05P!#9p%!#Z@U!#9p~!#9pTp+04HQG!$Dg%!#9b~!#9boCkQCd!#9Q%g!#6kDM!#9Q%!%d4/SH!-IB+Q!#5i'!#4}8WO2SHY!#9Q6O!#9Q1M!#9&%Z!#9Q?C!&{T%H!'mX55M!#9Q%\O2SH]!#5L'g!#5LD!sf'!#9Q$!8oC/SH!-Wr':|Q!/;B$!#9QDh!#9Q7NO2SH`!#;:&!#9Q'HO2SH!#O<&!#\F%{!#9Q?J!#9Q'bO2SHc!#9QG^O2SHd!#9QdP!#9Q+eO2QHHO4QCO!w'EH!'n+/SH!/=I'A6QDv!#9Q-S!#9Q%OQ2?f`!#9Q4cp!#7x'!#9Q&`QH]QHe!ys,!#9Q0dQHYQ25QH_QHfQHXp!#ZF5!#9Q2`!#9Q:Mp!#Lk/!#9L1Ep!#9L&Bp+05K!#9QKP!#9Q,L!#9Q$Ap+05Df`!#9Q+U!#9Q-AO2SHg!#9Q<A!w/%hQHV!#9Q-`QH!#r_&!+7H&4!9?y-p+04!4t{1!#9k~!#9k<!#9[E`p!}o%W!v`$f!xl%!#9[%!#`{U!#9[~!#9[Lp+04@!#9S~!#9S7!#9JZDSQD!#9J&4!#6dD!&-V$SH!&NX/SHj!#9J,!#]x?HiO2SHk!#9J6N!#`,9!#o\&SHl!#9T?F!#LN&m!#9T5!2r[$SHnO2SHo!#5O'B!#5OD!sf'!#9T$!8Be/SHq!#L#';QD^!#9TGDO!#9T7MO2SHr!#;=&!#9T'GO2SH!&vc&!#L#%:!#9T?!9^Y'H!wo$u!#9TGpO2SHv!#9TdO!#9T+wO2QHZO4QB!&Q1EH!5Nh/SHx!tY'DYQDV!#9T-R!#9T%NQ!9,q0!#9T&up!#7{-4N!#9W$rQHoQHw!z$,!#9W0vQHkQ25QHqQHxQHjp!#lr5!#9W2_!#9W:Lp!#K}/!#9R1Dp!#ZY/!9`XK5!9`X,5!9`X$!#5y$C!9/5,H!5w'-5@O2SHy!#9W<!9k2$HzQH!5vr-f_QHt!#9W2V!#9W1!5/d1!#9g~!#9g<!#9WE_p!}r%W!v`$f|p!#Wj$Yp!%9rX!#9W~!#9WDp+04<!#9O~!#9O-!#9FZGr!#n-'BB!#6VDK!#9F%!;$D/SH|!#9F,!',9?H{O2SH}!#9F6M!#9F9!/8K&SH~!#9F?Bj!sM%I0!#9F5!9x^$SI1O2SI2!#5A&!#mfF!sf'20O2SI!#ms0I4!#G|'!#ms+!#9F8H!-Om25LO2SI5!#:y&!#98'FO2SI!'Te0!/;z-!#985!9{l'I7O2SI8!#98FI3O2SI9!#98dN!#98'I:O2QHl!#y8/!vu=I!:{t/SI;!tY'EoQG|!#98-Q!#98%MQ!9Jj0!#98%I!~S$!#7\'!'7I$If<QI5QI2QI:!yu,!#9;/I9QH}Q25QI4QI;QH|p!$#&5!#9;2^!#9;:!#s$$p!#:j&!#961!sI$!#Y|+!9}aK5!3=@,5J!#9;$!xa$B!9L1,H!8A`-5?O2SI<!#9;<?!w5%=QH!8AO/^QI7!#9;2U!#9;1!5B11!#9K~!#9K<!#9;E^p!}g%W!v`$f{p!#WT$Yp!%L&W4!#9;~!#9;<p+048!#93~!#]n^I!#l='!-,k'!#6:=J!#9&$I>!~P1?!#9&+I!$~=?I>O2SI@!#9&6L!#9&0B!+$T%IA!#8x@8!sM&B!#8x5!5:y$SICO2SID!#5%&!#l<F!sf'!#8x$!#s#0I!#s#&!#lI-!#8x9!'@y25KO2SIG!#:S&!#8x'EO2SIH!s\&!#8x%@!#8x?!3P>&SIIO2SIJ!#8xG!t5$K!#8xdM!#8x+LO2QH~!#vp/!vu=I!%I>/SI!#t''ENQHD!#8x-P!#8x%LQ2?f]!#8x4Jp!#7A-!'aT$Hp+04DQIGQIDQIL!yn,!#8{0KQI@Q25QIFQIMQI?p!$8z5!#8{2]!#8{:!$'L+!$'G1!#]_+!#YD+!2gzK5!3TZ,5I!#8{$>p+05Af]!#8{'I<!#8{-!|g$N!#8{<>!w8%OQI=!#8{-]QII!#8{2T!#8{1j!#8K1!#93~!#93;!#8{E!}j'W!v`$fzp!#V{$Yp+!&6]W!#8{~!#8{4Q=j!#8qx!#8h[e!#kT'!%;7+!~37D!%Q0/SIP!#8[,H!~r?DBO2SIQ!#8[6K!#8[1!+Pd%IR!#8[?C!&YZ%IS!#8[5!:Qb$SITO2SIU!#4d&!#kFF!sf'!#8[$!6~j/SI!%|X&!#kS-!#8[9[!#8[2JO2SIX!#:6&!#8['DO2SI!%UI&!#o=%~!#8[?F!#8['ZO2SI[!#8[GVO2SI\!#8[dL!#8[+]O2QIA!#uz/!vu=IT!vh1!-CP&QCdQCk!#8[-O!#8[%KQ!9|M0!#8[&[p!#6y-!'s+$Gp+04CQIXQIUQI]!yn,Q=j!#8\-\QIQQ25QIWQI^QIPp!$JS5!#8\2\!#8\:!$%c+!$%^1!#\d+!#XI+!:VyK5!:Vy,5H!#8\$=p+05@!9}p,IN!#8\-=O2SI_!#8\<=!w9%`QIO!#8\-\QIZ!#8\2S!#8\1!5f+1!#8l~!#8l<!#8\E\p!}k%W!v`$fyp!#V9$Yp+!&mBW!#8\~!#8\+p+040!#8Vo!#8MZFG!#jM'!%fd+!#5t<H!#J7%!9`m/SIb!#8Z,!%cK?IaO2SI!/n'65J!#\;9!#}$&SId!#8d?D!+lr$SI!&+i6!-s]%IfO2SIg!#4m'!+LdJ5!-Rj%I!9K1/SI!0:P&!#jc-!#8d9!+1m25IO2SIj!#:?&!#8d'CO2SI!+aB0!#o]$!#8d;!:qS'IlO2SIm!#8dGhO2SIn!#8ddK!#8d+oO2QIR!#u</!vu=I!&,8/SIp!vh+dQDS!#8d-N!#8d%JQ!:@z0!#8d&mp!#7%-!++e$Fp+04BQIjQIgQIo!yx,Q=jp+04!#8g,nQIcQ25QIiQIpQIbp!$\75!#8g2[!#8g:!$Na1!#8b1!xN$!#Wu+!:sUK5!:sU,5G!#8g$<p+05?!:BH,I_!#8g-<O2SIq!#8g<!&4%$IrQI`!#8g-[QIl!#8g2R!#8g1!5w}1!#8w~!#8w<!#8gE[p!}n%W!v`$fxp!#V$$Yp+!&~~V1!#8g~2<p+03l!#8_f!#8VZEk!$^{&!$mB,!#5f<G!#8V%!6#y/SIt!#8V,k!#4-?sO2SIu!#8V6I!#J21i!#7}%v!#8L?!$qe%SIw!#8L5!/>a%IxO2SIy!#4U'!#ijE!sf'!#8L$z!ud1{!u5'!#iw,!#8L8!#oG0p!$:2%I|!#:#&!#8L'BO2SI!'O5&!#8L$!#nc$!#8L;!/>?&SI~O2SJ0!#8LGzO2SJ1!#8Ld!/%V'SJ2O2QId!#tB/!vu=I!&tb/SJ3!vh+aQGr!#8L-M!#8L%IQ2?fZ!#8L3J0p!#6f-!+>-$Ep+04AQI|QIyQJ2!yn,!#8L%9p+045!#8O%J1QIuQ25QI{QJ3QItp!$m[5!#8O2Z!#8O:!$Lk1!$[G6!#WI+E!#8OK!4>S,5F!#8O$;p+05>fZ!#8O+!9Ht-5;O2SJ4!#8O<!&Z|$J5QI!9Hc/ZQI~!#8O2Q!#8O1!61^1!#8_~!#8_<!#8OEZ!wW$!#8O%Jfwp!#Ut$Yp!#8JSp+050!#8Oxp+03h!#8G]!#8>ZBx!$\5&!%J6,!#5X<F!#8>$J!$oQ0J7!#8>,}!~U?J6O2SJ8!#8>6H!#8>1!']W$SJ9!#8>6>q!#8,5!/q=%J:O2SJ;!#46'!#hwE!sf'20O2SJ!+o9/SJ=!#4C'!#i++!#8,9B!#8,2GO2SJ>!#9`&!#8,'AO2SJ!sh'!#8,%!%LL@!;I^'J@O2SJA!#8,FJ<O2SJB!#8,dI!#8,+CO2QIv!#sE/!vu=J!+np/SJD!tY'CE!%O4%!#8,&L!#8,%HQ!:q80!#8,&!%cH$p!#6D%!#li%p+04@QJ>QJ;QJC!y],!#8,%8p!/+a&0!#80$BQJ8Q25QJ=QJDQJ7p!$~`5!#802Y!#80:!$KJ1!$Y_6!#Vu+!;KyK5!4UH,5E!#80$:p+05=!:rd,J4!#80-!{T$E!#80<!'11$JFQJ5!#80-YQJ@!#802!6Bx14!6Bx1!#8@~!#8@<!#80EY!wW$!#80%Ifvp!#U@$!s=$!#8'Pp+04o!#80pp+03d!#8$T!#l6[c!$Z[&!&#h,!#5J<E!#7w%!5PN/SJH!#7w+J?!#3j?GO2SJI!#7w6G!#7w1!$Ik%JJ!#7w6=z!#7w5!0IX%JKO2SJL!#4$&B!$\WK!0IN%JM!uS1!0f5'!#hH,!#7w9S!#7w2FO2SJO!#9R&!#7w'@O2SJP!s\&!#ZL%v!#7w?!;e_'JQO2SJR!#7wGMO2SJS!#7wdH!#7w+TO2QJ9!#rT/!vu=J!&yN/SJ!'I+&QCh!&+s%!#7w&K!#7w%GQ!;4}0!#7w&Rp!#63-!#l,%p+04?QJOQJLQJT!y],!#7w%7p!1?a&op+03kf6QJSQJIQ25QJNQJUQJHp!%7W5!#7z2X!#7z:!$Im1!#7u1=p!#V0/!;gsK5!;gs,5D!#7z$9p+05<!;6W,JE!#7z-9O2SJV!#7z<!'Oj$JWQJF!#7z-XQJQ!#7z2O!#7z1!6_E1!#82~!#82<!#7zEX!wW$!#7z%Hfup!#Tn$Yp!#7uSp+04!;]<h9p+03`!#7rK!$[/[a!$Xp&!&RY,!#5<<D!#7i%!3R>/SJY!#7i,P!#3\?XO2SJZ!#7i6F!#kR9`!sS&SJ[!#7s7!%;}6!2Ng%J\O2SJ]!#3|&!#gJF!sf'!#7s$!$mL0J!$mL'!#gW,!#7s9e!#7s2EO2SJ`!#9N&!#7s'?O2SJ!$m>0!#lC$!#7s;!0rF&SJbO2SJ!$m>GJ^O2SJ!$m>eG!#7s+eO2QJJ!&Y`4!#7s8!$m>0J!$m>'DOQFG!#7s-J!#7s%FQ2?fW!#7s4cp!#6+-!#k<%p+04>QJ`QJ]QJe!yg,!#7s%6p!/NE%!/N6$jp+03fQJdQJZQ25QJ_QJfQJYp!%HJ5!#7v2W!#7v:!$HP1!#7q1<p!#UW/B!#7vKG!#7v,!&6$$!#4@$;fW!#7v+V!#7v-8O2SJ!$mW=8!wH%hQJW!#7v-WQJ!$mW3!6pM14!6pM1!#8-~!#8-<!#7vEW!wW$!#7v%Gftp!#T_$Yp!#7qSp+04!;xjap!%/~$!#7n@!#YI[m!$W7&!%Td,!#5-<C!#7e%!$kn0J!$kn,J!$kn?JiO2SJ!$kn7!18t1A!$mT$SJ!$kd7!%YY0!tk+!#7[$mO2SJn!#3d&B!$kSK!1A?%Jo!uS1!#x4'!#ff,!#7[9w!#7[2DO2SJq!#96&!#7['>O2SJ!/RF'<Q=u!#kR%!#7[;!<<V'JsO2SJ!%[&GJoO2SJ!%[&eF!#7[+vO2QJ[!%_CIJ!%_60J!%[&'!%_%,!#7[$I!#7[%EQ!;d-0!#7[&!}8$!#5i'!#jK%p+04=QJqQJnQJv!y],!#7[%5p!-4[%!/^f$ip+03eQJuQJkQ25QJpQJwQJ!sQ$!%Xz53Y!#7^0V!#7^:!$G31!$Th6!#U,+!<?-K5F!#7^,B!#7^$7p+05:!;el,J!$k^/7O2SJx!#7^<!'_>$JyQJ!$k^/VQJs!#7^2!7+~14!7+~1!#7n~!#7n<!#7^EV!wW$!#7^%Ffsp!#TF$Yp!#7YSp+04l!#7^Xp!$OI$!#7V7!#7M[?!$Ud&!&0x,!#4x<B!#7M%!#xJ0J{!#7M,!#d@?JzO2SJ|!#7M6!4uo$Gq!#7<6!&5U0!tZ+!#7<$}O2SJ~!#3E&!#ehF!sf'20O2SK!0:I/SK!#xW'!#eu,!#7<8!#kE0p!$3u%K2!#8o&!#7<'=O2SK!/in0!#ja$!#7<;!5OW&SK4O2SK5!#7<FK!uD$6!#7<dE!#7<'K7O2QJl!&;5IJ!%cT0K!#oG'!&;$'!#7<&H!#7<%DQ!<#70!#7<%K!|\$!#5G'!#iZ%p+04<QK2QJ~QK7!yL,!#7<%!#iZ$p!/nw&hp+03dQK6QJ|Q25QK1QK8QJ{p!%i38!3Cu$T!#7?-U!#7?:!$En1!$S+6!#TJ+!<ZJK5!5T1,5A!#7?$6p+059!<${,Jx!#7?-6O2SK9!#7?<!1j'$K:QJy!#7?-UQK4!#7?2L!#7?1!7I51!#7O~!#7O<!#7?EU!wW$!#7?%Efrp!#Sj$Yp!#7:Sp+04!<OcQp!#qj$!#77-!#X<[y!$T7&!&fJ,!|s7D!6iI/SK;!#6y+K!#RM?DAO2SK<!#6y6!52i$GU!#6y6!&j10!#69%!3-<$SK=O2SK>!#3&&!#djF!sf'!#6y$!'0C/SK!$iY'!#dw,!#6y8!#jG0p!$2J%KA!#8T&!#6y'<O2SK!uH'!&G$%k!#6y?!5aQ&SKCO2SKD!#6yG?O2SKE!#6ydD!#6y+F!#;T%!&oiGK!16s/SK!%^^'!&o_'!#6y&G!#6y%CQ2?fT!#6y4Dp!#5%-!#h\%p+04;QKAQK>QKF!yL,!#6y%!#h\,p!/~^&cQKEQK<Q25QK@QKGQK;p!%y%8!3Sk$Sp+03O!#6|+T!#6|:!$D'1!$QL6!#SP+?!#6|K!5gZ,5@!#6|$5p+058fT!#6|'K9!#6|-5O2SKH!#6|<5!wQ%IQK:!#6|-TQKC!#6|2K!#6|1!7YC1!#74~!#74<!#6|E!u^$A!#6|%Dfqp!#S3$Yp!#6wSp+04!<jGIp!#?#$g!#6k]\!$R>&!'84,!#4\<@!#Fs$K!%bK0K!&WC,K!#Ua?KJO2SKL!#6x6BO1!&-Z%!#Fs5:!#6x5!5rF$SKMO2SKN!#3%&!#coF!sf'!#6x$!&S80K!1#F'!#c|,!#6x9!%1>3AO2SKQ!#8S&!&6Z'!#gY%S!#6k?!5uJ&SKRO2SKS!#6kGOO2SKT!#6kdC!#6k+U!&7A&!'A\FK!#|80K!+G9&Q!'AE,!#6k$F!#6k%BQ!<Tb0!#6k&!tU$!#4p'!#gT%p+04:QKQQKNQKU!y?,!#6k%!#gT2p+03bQKTQKLQ25QKPQKVQKKp!&0i8!4S?,Np!3m+$!#6n$S!#6n:!$BJ1!$OS6!#R`+>!#6nKC!#6n,?!#6n$!s2$7!<VZ,K!9BC-54O2SKW!#6n<!wT&XQK!9B2/SQKR!#6n2!7iC14!7iC1!#6~~!#6~<!#6nE!vX$!7i@%5Cfpp!#Re$Yp+!&F\W!#6n@p!&Eu$g!#6]2Gx!z}&Gtp!y#/!#^v%p+049QGpQGlQG!#^{&A!z}+!#^v2p+03aQGuQGjQ25QGnQGwQGhp!&8c8!3kM$Qp!4}R/E!{$%R!{$;!#oX+!#oS1!#Nd+!#JI+=!{$L!67o,5>!{$%!#Ns$!<iZ,K!8rZ-53O2SKY!{$=!2QM$KZQKXO2SK[!{',RQG!#_23!7ue14!7ue1!{;~!{;>!{'FR!wZ$!{'&Bfop!#Jo$!{'$!&KGU!{'9p+03@!/`k&HQGf!zr'!tD$!xq+!0Fx,8QGTQGPQG!;[v%5@!zr+!#VT2p!$%7$XQGM!zr$RQGZQGKp!'^u8!3s<$Pp!2H0&Hp!4,v&@QGDfQOSSK!5KB%2B!s=$!z{/!$0C1!$<w6!#BH+!6@uK5!6@u,5!6@u$!&Cs%fQO>SK]!z~'Y!z~/!v~$SK^!z~;!sF$QKZO2SK_!z{,QQGV!z{3H!z{2!82$1!{3~!{3>!z{?SK`!uE'!w]$!z~&!&H8&!z~&!&GMUO?O4SKaO2SKbO2SKcO2SKdO2SKe!+{3%HQK\O2Q8z!y6-Kep+038Q8zQK]QKdfP!s1$^QKc!&mb%FZO2QGyeSKfQGyQ75QK[Q!,'g$KZO1SKg!s1$XO1SKhO2SK!/t-9KZQKg!sz&KgO2QKXQK!/t?&KhO2O<SKjp+02mO4SKkQK!/t4,K:O1SK!2ma,K!+cF$K!2ma,JyO1SKn!sJ,J!2_m$Ko!+KJn!+z3W@N!/Ov+N!+yKHSKp!t=&1J!/V9$Q@Q!+y44SKqf0!|j/EO!&=y/!5vo%C!+J?~!+J?4!s+$s!y`$_QKbQ!yQ%8fQK[QKiQKjQ!xN/KlQ!x6+KnQ!wvnKpQ!v>$!/I=%!#3k/FO2O2O1!sB8E!sB%fA!+Mn~!+Mn5!+w_'zQK`QKafOf0QKa!$CR'!s$IQG{!sX+i2|5Hhea!wY%|OBi2}3sfE!s5$}O!=|r&F]Q1v!'GX'!'[:$;HQFS!']43p!'C[5O3eOB!sx'!s-Ai2~3RD!,31$~!s+%i302SHpB2130i313HacpB0131i322_H!s2$2f1f0O2!-:v'1012!td&!sk$Oi332HA!sk$!wy%!,TdAn0112I01!']O$f!4Nv&!sJ%I!t|&!->N;!sd:y!sd'i343FR2!t]$4i353HI!s3%5i362m!u&$36i373WMh!s3$7i383MU!s3%8i393zhI!s3$9i3:2FR!s2$:i3;3zhD!s3$;i3<3zhS!s3$<i3=4zhL!tW$3=i3>3dSC!s3$>i3?9diet_hull!s9$?i3@3dH!y'$3@i3A3dH!s@%Ai3B3dH!z[$3Bi3C3zhT!s3$Ci3D4zhS!u3%Di3E4zhL!s4%Ei3F2C!x2%Fi3G4Hmi!tX%Gi3H2H!vm$3Hi3I3zh!s3%I!u,'J3zhL!s3$J!yC3!z[&<iQ!1Iu2Q;HQ=VQ!1Gc2p!1nd93eOB!zP<3K3Hhv!tP$Ki3L3Eg!wr%Li3M3!0;|%3M!s+$7!s+$8i3N2K!u7%Ni3O3Hb!uc%Oi3P3Hb!sX%Pi3Q3RD!s3%Q!s+-0i3R2H!~W$3Ri3S2R!x>%S!s+-0!{\%i3T3Hpe!s3$T!{i?0!{i$U3Hp!s`%U!|>EV4Hac!|x%V!|rKW3Hin!to$Wi3X3_H!t<%X!sf111!to;Y4Hlo!sZ%Y!t<+1!t<;Z3_!4Z1$3Zi3[6Hlive1!s6$[!sc?!t9%\3_!4Zb$3\!sSE]5HART!sU%]!sUC!sL$G!sLHX!sLH2!toE^5HenvI!sU$^!w-?!vX%_3Rsp!wn$_i3`3Lcw!s`$`i3a5Lcsep!s5$a!yhEb6Labov!z@%b!sVEc5Lmono!sU$c!sUEd6Ltrans!sV$d!sVEe5Lrefl!sU$e!sUEf4Llo!{I%f!sTEg4Lpo!v8%g!sTEh5Lpush!sU$h!x/Ei4Lown!sT$i!sTEj5Lperm!sU$j!sUEk5Ls!xC'k!sUEl4Lstk!sT$l!sTEm3Lmi!sS$m!sS?!#;c'|!sR$:!zc+!v`<n4Hle!v1%n!tUEo3Hcr!sS$o!sSEp2H!|:%p!sREq3H!>uM$3q!sSCp+01N!+:3$012O!uY+!~;>21!s{7!+<u$!sL-2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLHC!sLHD!sLCi3r3Hl!#8S$ri3s3HsA!s3$si3t3HE3!s3$ti3u3HA!#<c$ui3v3HA!sg$3vi3w2E!sY%wi3x2HM!s2$xi3y3Hn!#:'$yi3z4Her!~r%!3ut$Gi3{3s1!sy%{i3|3s1!sy%|i3}2s9!s2$}i3~2s8!s2$~i403s7!tz$40i413s6!s3%1i423s5!s3%2i433s4!s3%3i443s3!s3%4i453s!-_>$45i463s!2-u$46i473s0!s3%7i483ra!s3%8i494pad!tv$49i4:4pad!tw$4:i4;3rst!s3$;i4<4pa!s4&<i4=3eof!s3$=i4>3how!s3$>i4?4skip!s4$?i4@5star!s]%@i4A4out!sC%Ai4B3in!s3%Bi4C3nx!sN%Ci4D2Σ!s2$Di4E3Σ!ta%EpB012pi4F2!tX&Fi4G1s!s1$Gi4H1c!s1$Hi4I2!xe%4Ii4J2!tA&Ji4K2g!s2%Ki4L2s!s2%Li4M2O!t2%Mi4N5Ore!t/&!4u{$Ki4O1!xi$4Oi4P3!x[&4P!sD$ko").
Qed.

(** ** Across a callee that keeps what the gz layer owns *)

(** gz_error's world, its frame and its head at a callee's return, from the callee's post. *)
Lemma ge_ret : forall A Orest sp tp lo c s m Σ0 O0 O (Σ Σ' : rts RT) st st' m1 m2 junk
    (rao s0o s1o s2o s3o s4o s5o s6o s7o : word) (hd : list cell),
  geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1 -> In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A hd -> cells_size hd = 136%nat ->
  env_A Σ' c st' m2 O (wz (bv_unsigned sp + -80)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -80)) [] ->
  keeps bsegs (fp_of addr O) m1 m2 -> ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O ->
  lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 O Σ' st' m2
  /\ rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
  /\ rw_cells bsegs m2 A hd.
Proof using Hlv_e lv_of Hlaws client.
  intros A Orest sp tp lo c s m Σ0 O0 O Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o hd HI Hin Hinc FR Hhd
         Hsz He Hf Hk HART Hmi Hst Efr Esp Hlk Hlo.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  split; [exact (geI_call A Orest sp tp lo c s m Σ0 O0 O O Σ Σ' st st' m1 m2 _ HI He Hf Hk
                   (ge_K_sub A Orest O Hin Hinc) HART Hmi Hst Efr Esp Hlk Hlo)|].
  split.
  - apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hf| rewrite Es; lia| exact I].
  - apply (rw_cells_agree bsegs m1 m2 A hd Hhd). rewrite Hsz. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The path (in [Orest]) at a later memory, when the kept regions are unchanged (GzP.GzLibP's [path_carry]). *)
Lemma ge_path_carry : forall A Orest m m1 (pp : ptr) path, keeps bsegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> GzContracts.cstr bsegs m (addr pp) path -> GzContracts.cstr bsegs m1 (addr pp) path.
Proof using Hlv_e lv_of.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree bsegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory (GzP.GzLibP's [ro_cstr_carry]). *)
Lemma ge_ro_cstr_carry : forall m m' P bs, GzContracts.cstr bsegs m P bs -> ro_bytes bsegs P (gz_bytes (bs ++ [0])) ->
  mem_inv bsegs m' -> GzContracts.cstr bsegs m' P bs.
Proof using.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

(** At a callee's entry [pcc] from gz_error's frame (return address [rac]) on the message's path: msg in s0, s1 [s1v],
    a0 [a0v], s2 [s2v], s4 [s4v]; s3 the path's field, s5..s7 the shadow addresses of the msg / err / path fields;
    the message field [w]; what the gz layer owns [O]; the budget so far [Bud]. *)
Definition ge_atX (rac pcc : Z) (s1v a0v s2v s4v : word) (g : G) (hv err M w : Z) (A : Z)
    (Orest O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz M) s1v a0v a1 a2 a3 a4 a5 a6 a7 s2v
           (wz (A + 32)) s4v (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
           (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ frm0 fc
    /\ geI A Orest sp tp lo c s m Σ0 O0 O Σ st m1
    /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)
    /\ rw_cells bsegs m1 A (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1).

Lemma ge_hd_size : forall g hv err w nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (ge_hd g hv err w nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. reflexivity. Qed.

(** From the first strlen's return (0x88770): s4 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS1 : forall (g : G) (hv err M L1 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e2c) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz 2147450880) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_atX 0x88e38 0x47384 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0 pad1
         junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HI Hcr Hlen FR Hhead Efr Ecr Esp Hlen' Hlk
         Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e2c)) with (wz 0x88e2c) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* s4 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From the second strlen's return (0x8877c): a0 := strlen(path) + strlen(msg) + 3; jal malloc. *)
Lemma geA_aS2 : forall (g : G) (hv err M L1 L2 : Z) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z)
    (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - 0 <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 0)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest) ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e38) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (ge_atX 0x88e44 0x58a70 (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0
               ((g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past
               rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11
               (rt_credit RT Σ0 <= rt_credit RT Σ' /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0))%nat)) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA Hlo HL1 HL2 HI Hcr Hlen FR Hhead Efr Ecr Esp
         Hlen' Hlk Hpost Haft.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e38)) with (wz 0x88e38) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(left; rewrite EA; reflexivity) (fun x H => or_intror H) FR Hhead (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as (HI2 & FR2 & Hhead2).
  (* a0 := L1 + L2 + 3; jal malloc *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [split; lia|]. split; [exact FR2| exact Hhead2].
Qed.

(** From malloc's return (0x88788): the message field's check passes; msg := the new block [q]; the path's field's
    check passes; s1 := the path; jal strlen. *)
Lemma geA_aM : forall (g : G) (hv err M L1 n : Z) (r : option ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) ms,
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo + 80 <= bv_unsigned sp -> 0 < n ->
  geI A Orest sp tp lo c s m Σ0 O0 ((g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rt_credit RT Σ0 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - mcost n <= rt_credit RT Σ' -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + 1)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((g_self g, GZ_STATE_SIZE) :: Orest)
    (match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest | None => (g_self g, GZ_STATE_SIZE) :: Orest end) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e44) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (A + 120)) (wz (A + 128))
    (wz (A + 32)) (wz L1) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo [] (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
    (fun r => match r with Some p => (p, n) :: (g_self g, GZ_STATE_SIZE) :: Orest
                         | None => (g_self g, GZ_STATE_SIZE) :: Orest end)
    (fun r _ m' a0' =>
       exists p, r = Some p /\ a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ wr_at bsegs m' (addr p) n
       /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)))
    r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  evt bsegs (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
               /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs (ms_mem ms') (addr q) bs)
               /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q)
                         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))
               /\ ge_atX 0x88e6c 0x47384 (wz (addr (fst (g_path g)))) (wz (addr (fst (g_path g)))) (wz (A + 128))
                    (wz (addr q)) g hv err M (addr q) A Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp
                    lo c s m Σ0 Σ' st' nxt inp outp start skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o
                    s7o s8 s9 s10 s11
                    (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ'
                     /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + 1)%nat) ms') ms.
Proof using Hlv_e lv_of AF Hlaws client.
  intros g hv err M L1 n r A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo Hn0 HI Hcr Hlen FR Hhead
         Efr Ecr Esp Hlen' Hlk Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & Hbs & Hqsep).
  assert (Hqb : 0 <= addr q < 2 ^ 64) by lia.
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  replace (ret_pc (wz 0x88e44)) with (wz 0x88e44) by (apply bv_eq; vm_compute; reflexivity).
  pose proof (geI_call A Orest sp tp lo c s m Σ0 O0 _ _ Σ Σ' st st' m1 m2 _ HI Henv2 Hfr2 Hkp2
                (ge_K_sub A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) ltac:(left; rewrite EA; reflexivity)
                   (fun x H => or_intror H))
                HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo) as HI2.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove; [exact Hfr2| rewrite Es; lia| exact I]. }
  assert (Hhead2 : rw_cells bsegs m2 A (ge_hd g hv err 0 nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp2| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  pose proof Henv2 as [_ [_ [Hlive2 _]]].
  assert (Hin : In (A, GZ_STATE_SIZE) (rt_live RT Σ')).
  { rewrite EA. inversion Hlive2 as [|? ? _ Hl2]. inversion Hl2. assumption. }
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m2 (A + 128). hb (A + 128). hb (A + 32).
  unfold ge_hd, gz_head in Hhead2.
  pose proof (keep_intro _ HI2) as KI2. clear HI2.
  pose proof (keep_intro _ Hbs) as KBs. clear Hbs.
  pose proof (munch_refl [(A, A + 136)] m2) as MUh. pose proof (wmono_refl bsegs m2) as WMh.
  (* the message field's check passes; s4 := q; msg := q; q is not NULL *)
  zstep. zstep. first [if_lit | br K1].
  zstep. zs0.
  zstep. br K2.
  (* the path's field: its check passes; s1 := the path; a0 := s1; jal strlen *)
  rdnow HART2 Hin (A + 32).
  zstep. zstep. first [if_lit | br K3].
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with Hm : mem_inv bsegs mm, MU : munch [(_, _)] ?mA mm, WM : wmono bsegs ?mA mm |- _ =>
      rename MU into MUh3; rename WM into WMh3; rename Hm into Hmi3; rename mm into m3
    end
  end.
  unfold keep in KI2, KBs.
  pose proof (geI_write A Orest sp tp lo c s m Σ0 _ _ Σ' st' m2 m3 KI2 ltac:(right; left; rewrite EA; reflexivity) Hin
                HE3 HsA MUh3 WMh3 Hmi3 Hlo) as HI3.
  assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao)).
  { first [ exact FR2
          | eapply (rw_cells_transport bsegs _ m2 m3); [exact FR2| exact MUh3| exact WMh3|];
            cbn [cells_size csize Nat.add Z.of_nat disjoint_from]; split; [lia| exact I] ]. }
  apply evt_done. exists q. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
  split.
  { destruct KBs as (bsq & Hlq & Hbq). exists bsq. split; [exact Hlq|]. cbn [ms_mem].
    eapply bytes_at_transport; [exact Hbq| exact MUh3|].
    cbn [disjoint_from]. split; [| exact I].
    rewrite Forall_forall in Hqsep. pose proof (Hqsep (A, A + 248) ltac:(left; rewrite EA; reflexivity)) as H.
    cbn [fst snd] in H. lia. }
  split; [exact Hqsep|].
  unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI3|]. split; [split; lia|]. split; [exact FR3| unfold ge_hd; exact Hhead2].
Qed.

(** From the third strlen's return (0x887b0): s2 := strlen(path); a0 := msg; jal strlen. *)
Lemma geA_aS3 : forall (g : G) (hv err M L1 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e6c) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz (A + 128)) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L1 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt bsegs (ge_atX 0x88e78 0x47384 (wz (addr (fst (g_path g)))) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A
               Orest O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start
               skip how eof past rst pad0 pad1 rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst pad0
         pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo HI FR Hhead Efr Esp Hlk Hpost Haft
         HBud.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80).
  { pose proof HI as (HenvI & _). pose proof Hlaws as (Lmi & Lstk & _).
    pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). apply ge_sp80; lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  replace (ret_pc (wz 0x88e6c)) with (wz 0x88e6c) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  (* s2 := the path's length; a0 := msg; jal strlen *)
  zstep. zstep. zstep.
  apply evt_done. unfold ge_atX. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact HBud|]. split; [exact FR2| exact Hhead2].
Qed.

(** At snprintf's entry (0x470e8), tail-called at the caller's stack pointer with the caller's ra and s0..s7:
    snprintf(q, L, "%s%s%s", path, ": ", msg). *)
Definition ge_atP (g : G) (hv err M L : Z) (q : ptr) (n : Z) (A : Z) (Orest O0 : list (ptr * Z)) (ra sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st ra sp gp tp t0 t1 t2 s0o s1o (wz (addr q)) (wz L) (wz 0x21240) (wz (addr (fst (g_path g))))
           (wz 0x21260) (wz M) a6 a7 s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x473c8 m1
    /\ frm0 fc
    /\ env_A Σ c st m1 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) sp tp lo
    /\ frame c s st m m1 sp [] /\ keeps bsegs (ge_K A Orest) m m1
    /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp)
    /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    /\ Bud
    /\ rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1).

(** From the fourth strlen's return (0x887bc): snprintf's arguments, the saved registers back, the frame popped, the
    tail call. *)
Lemma geA_aS4 : forall (g : G) (hv err M L1 L2 n : Z) (q : ptr) (A : Z) (Orest O0 : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 junk : list byte) (rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 : word) (Bud : Prop) ms,
  A = addr (g_self g) -> lo + 80 <= bv_unsigned sp -> env c s m O0 sp tp lo -> 0 <= L1 < 2 ^ 32 -> 0 <= L2 < 2 ^ 32 ->
  geI A Orest sp tp lo c s m Σ0 O0 ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -80) (FRC junk s7o s6o s5o s4o s3o s2o s1o s0o rao) ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ') ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) ->
  gz_post bsegs (env_A Σ') frame (wz 0x88e78) (wz (bv_unsigned sp + -80)) gp tp (wz M) (wz (addr (fst (g_path g))))
    (wz L1) (wz (A + 32)) (wz (addr q)) (wz ((A + 128) ≫ 3 + 2147450880)) (wz ((A + 120) ≫ 3 + 2147450880))
    (wz ((A + 32) ≫ 3 + 2147450880)) s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest))
    (fun _ => (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (fun r _ _ a0' => a0' = wz r) L2 st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -80))) lo m1 (ms_mem ms) ->
  Bud ->
  evt bsegs (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 rao sp gp tp lo c s m Σ0 Σ' st' nxt inp outp start skip how
               eof past rst pad0 pad1 s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud) ms.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st st' m m1 Σ0 Σ Σ' nxt inp outp start skip how eof past rst
         pad0 pad1 junk rao s0o s1o s2o s3o s4o s5o s6o s7o s8 s9 s10 s11 Bud ms EA Hlo Henv0 HL1 HL2 HI FR Hhead Efr
         Esp Hlk Hpost Haft HBud.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & Hb0).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -80)) in Hstk2.
  subst b0.
  pose proof Henv2 as [_ [Htp_ge _]].
  replace (ret_pc (wz 0x88e78)) with (wz 0x88e78) by (apply bv_eq; vm_compute; reflexivity).
  destruct (ge_ret A Orest sp tp lo c s m Σ0 O0 _ Σ Σ' st st' m1 m2 junk rao s0o s1o s2o s3o s4o s5o s6o s7o _ HI
              ltac:(right; left; rewrite EA; reflexivity) (fun x H => or_intror (or_intror H)) FR Hhead
              (ge_hd_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Henv2 Hfr2 Hkp2 HART2 Hmi2 Hstk2 Efr Esp Hlk Hlo)
    as (HI2 & FR2 & Hhead2).
  destruct HI2 as (Henv3 & Hfr3 & Hk3 & Hmi3 & HART3 & Hstk3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 80) with 80 in Hsfr. replace (bv_unsigned sp + -80 + 80) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ HART3) as KART3. clear HART3.
  pose proof (keep_intro _ Hstk3) as Kstk3. clear Hstk3.
  pose proof (keep_intro _ Hhead2) as Khead. clear Hhead2.
  (* snprintf's arguments; the saved registers back; the frame popped; j snprintf *)
  do 20 zstep.
  unfold keep in Ksfr, Kenv3, Kenv0, KART3, Kstk3, Khead.
  apply evt_done. unfold ge_atP. do 12 eexists. split; [reflexivity|].
  split; [exact Hfc2|].
  split; [split; [eapply (Lpop c st' m2 _ sp _ tp lo s m _ Kenv3 Kenv0); [rewrite Es; lia| rewrite Es; exact Ksfr]
                 | split; [exact Htp_ge| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]]|].
  split; [exact Hfr3|]. split; [exact Hk3|]. split; [exact Hmi3|]. split; [exact KART3|].
  split; [apply (stk_merge bsegs m2 lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk3| exact Ksfr| lia]|].
  split; [exact Efr3|]. split; [exact Esp3|].
  split; [exact Hlk3|]. split; [exact HBud| exact Khead].
Qed.

(** snprintf's post (it returned to gz_error's caller) is gz_error's, for the new message "path: msg". *)
Lemma geA_fin : forall (g : G) (hv err : Z) (bs : list Z) (q : ptr) (n : Z) (A : Z) (Orest : list (ptr * Z))
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st st' : St) (m m1 : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (len : Z) ms',
  A = addr (g_self g) -> (hv = 0 \/ hv = x_have (g_x g)) -> err <> Z_MEM_ERROR ->
  n = zlen (snd (g_path g)) + zlen bs + 3 -> 0 < addr q -> addr q + n < 2 ^ 63 ->
  Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  frame c s st m m1 sp [] -> keeps bsegs (ge_K A Orest) m m1 ->
  rw_cells bsegs m1 A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c st m1 lo []
    (fp_of addr ([] ++ (g_self g, GZ_STATE_SIZE) :: Orest)) (fun _ => [] ++ (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
    (fun r _ m' a0' => a0' = wz r /\ u8arr bsegs m' (addr q) (gz_bytes (snd (g_path g) ++ [58; 32] ++ bs ++ [0])))
    len st' ms' ->
  rt_after_f RT Σ' (bv_unsigned sp) lo m1 (ms_mem ms') ->
  ge_post g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 c s m lo
    (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st' ms'.
Proof using Hlv_e lv_of Hlaws client.
  intros g hv err bs q n A Orest Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st st' m m1 lo nxt inp outp
         start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne En Hq0 Hq1 Hqsep Hfr1 Hk1 Hhead Hpost Haft.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F' & fc' & m' &
                     -> & Hfc' & [Henv' [Htp' [Hlive' [Hcl' [Hcf' Hbd']]]]] & Hfr' & Hkp' & Hy0 & Hu8).
  cbn [app] in Henv', Hlive', Hbd', Hkp'.
  assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
    by (rewrite En; unfold zlen; rewrite !length_app; cbn [length]; lia).
  assert (Hperm : Permutation ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
                    ((g_self g, GZ_STATE_SIZE) :: (q, n) :: Orest)) by apply perm_swap.
  split; [| exact Haft].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc'|].
  split.
  { cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app]. rewrite Ezl.
    split; [eapply Lperm; [exact Hperm| exact Henv']|].
    split; [exact Htp'|].
    split; [exact (Permutation_Forall Hperm Hlive')|].
    split; [exact Hcl'|]. split; [exact Hcf'|].
    rewrite <- (Permutation_length Hperm). exact Hbd'. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfr')|].
  split.
  { eapply keeps_trans; [exact Hk1|]. eapply keeps_sub; [exact Hkp'|].
    apply ge_K_sub; [left; rewrite EA; reflexivity| intros x Hx; right; exact Hx]. }
  assert (Hhead' : rw_cells bsegs m' A (ge_hd g hv err (addr q) nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m' A _ Hhead). rewrite ge_hd_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hkp'| left; rewrite EA; reflexivity| cbn; lia| cbn; unfold GZ_STATE_SIZE; lia]. }
  unfold ge_R.
  split; [exact (ge_er_k g err hv err (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) Hhv (or_introl eq_refl))|].
  split; [intros E; exfalso; exact (Hne E)|]. split; [intros E; discriminate E|].
  split.
  { unfold head_cells, gz_head, msg_addr. cbn [g_msg set_msg set_err set_have set_x g_x x_have x_pos g_mode g_fd g_path
      g_size g_want g_direct g_level g_strategy g_seek g_err]. exact Hhead'. }
  intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst p0 bs0.
  split; [rewrite <- !app_assoc; exact Hu8|].
  split; [exact Hq0|].
  assert (Ezl2 : zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1 = n) by exact Ezl.
  split; [lia|].
  cbn [fp_of map fst snd] in Hqsep. rewrite <- EA in Hqsep. unfold GZ_STATE_SIZE in *.
  first [ replace (addr q + zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1) with (addr q + n) by lia
        | replace (addr q + zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1) with (addr q + n) by lia ].
  exact Hqsep.
Qed.

(** ** The model after the old message *)

Lemma ge_k_ret_eq : forall err msg (g : G), (msg = None \/ err = Z_MEM_ERROR) ->
  ge_k err msg (set_msg None g) = gret gops (ge_g2 err g).
Proof using.
  intros err msg g H. unfold ge_k, ge_k2, ge_g2. destruct msg as [bs|].
  - destruct H as [H|H]; [discriminate H| subst err]. reflexivity.
  - reflexivity.
Qed.

Lemma ge_k_some_eq : forall err bs (g : G) hv, err <> Z_MEM_ERROR ->
  ge_g2 err g = set_err err (set_have hv (set_msg None g)) ->
  ge_k err (Some bs) (set_msg None g)
  = gbind gops (gmalloc gops (zlen (snd (g_path g)) + zlen bs + 3)) (fun p =>
      match p with
      | None => gret gops (set_err Z_MEM_ERROR (set_err err (set_have hv (set_msg None g))))
      | Some q => gret gops (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g))))
      end).
Proof using.
  intros err bs g hv Hne E. unfold ge_k, ge_k2. cbv zeta.
  replace (err =? Z_MEM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbv iota.
  change (set_err err (set_msg None g)) with (ge_g2 err g).
  rewrite E. reflexivity.
Qed.

Lemma ge_mcost : forall n, 0 < n <= 64512 -> mcost n = mcost 1.
Proof using Hlv_e lv_of. intros n Hn. unfold mcost. replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; lia). reflexivity. Qed.

(** gz_error's post, as [call_contract_A] states it, with the budget since the entry's [Σ0]. *)
Definition ge_Q (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Σ0 : rts RT) (O0 : list (ptr * Z))
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) :
    G -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
         s8 s9 s10 s11 c s m lo r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGz_error)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') O0 ((g_self r, GZ_STATE_SIZE) :: msg_allocs r ++ Orest).

Lemma ge_g2_owned : forall err (g : G) Orest,
  (g_self (ge_g2 err g), GZ_STATE_SIZE) :: msg_allocs (ge_g2 err g) ++ Orest = (g_self g, GZ_STATE_SIZE) :: Orest.
Proof using. intros err g Orest. unfold ge_g2. reflexivity. Qed.

Lemma ge_mcost1 : mcost 1 = 134217728.
Proof using. reflexivity. Qed.

(** The path (an owned live block) as strlen's and snprintf's interceptors check it, at any runtime state. *)
Lemma ge_path_facts : forall (Σ : rts RT) (m1 : mem) (g : G) (O Orest : list (ptr * Z)),
  ART RT Σ m1 -> Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O -> incl Orest O ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  str_slackA m1 (addr (fst (g_path g))) (snd (g_path g))
  /\ acc bsegs m1 (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1)
  /\ rng_class RT Σ (addr (fst (g_path g))) (zlen (snd (g_path g)) + 1).
Proof using Hlv_e lv_of AF.
  intros Σ m1 g O Orest HART Hlive Hinc Hpin.
  rewrite Forall_forall in Hlive. pose proof (Hlive _ (Hinc _ Hpin)) as Hl. cbn [fst snd] in Hl.
  destruct (af_live_slack RT AF Σ m1 _ _ HART Hl) as (slack & Hb & H8 & _).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART Hl) as (_ & Hacc).
  split; [exists slack; split; [replace (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1)
                                   with (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) by lia; exact Hb|];
          replace (- (addr (fst (g_path g)) + zlen (snd (g_path g)) + 1))
            with (- (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))) by lia; exact H8|].
  split; [exact Hacc|].
  left. exists (addr (fst (g_path g))), (zlen (snd (g_path g)) + 1). split; [exact Hl| lia].
Qed.

(** A literal message (in rodata, addressable) as the interceptors check it, at any runtime state. *)
Lemma ge_msg_facts : forall (Σ : rts RT) (m1 : mem) (M : Z) (bs : list Z) (sl : list byte),
  ART RT Σ m1 -> mem_inv bsegs m1 -> ro_litA RT M (zlen bs + 1) ->
  ro_bytes bsegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  str_slackA m1 M bs /\ acc bsegs m1 M (zlen bs + 1) /\ rng_class RT Σ M (zlen bs + 1).
Proof using Hlv_e lv_of.
  intros Σ m1 M bs sl HART Hmi (HM0 & HM1 & Hacc) Hro H8 Hb.
  assert (Hbl : 0 <= zlen bs) by (unfold zlen; lia).
  split; [exists sl; split; [apply ro_bytes_at; [exact Hmi| lia| lia| exact Hro]| exact H8]|].
  split; [exact (Hacc Σ m1 HART)|].
  right. right. right. split; lia.
Qed.

(** From 0x88714 (the old message gone) to gz_error's post. *)
Lemma ge_tailA : forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (A : Z) (Orest O0 : list (ptr * Z))
    (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (w2 : word),
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest -> (length Orest <= 9)%nat ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) -> A + 248 <= lo \/ bv_unsigned sp <= A ->
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGz_error <= FRAMES_MAX)%nat -> cr_of FGz_error <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_error) <= LIVE_MAX ->
  GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  match msg with
  | None => w2 = wz 0
  | Some bs => GzContracts.cstr bsegs m M bs /\ ro_bytes bsegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46
               /\ w2 = wz M /\ 0x10000 <= M /\ M + zlen bs + 1 <= SEGTOP_A
               /\ (err <> Z_MEM_ERROR -> ro_litA RT M (zlen bs + 1))
               /\ (err <> Z_MEM_ERROR ->
                    exists sl, ro_bytes bsegs (M + zlen bs + 1) sl
                               /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                               /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  rt_frames RT Σ = rt_frames RT Σ0 -> rt_credit RT Σ0 <= rt_credit RT Σ -> rt_sp0 RT Σ = rt_sp0 RT Σ0 ->
  rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 ((g_self g, GZ_STATE_SIZE) :: Orest) ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (ge_at14 g err w2 A Orest sp gp tp lo c s m Σ0 O0 Σ st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf ->
  implMA bsegs node nstep obsF (ge_k err msg (set_msg None g)) st
    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 c s m lo) cf.
Proof using LITS Hsnp Hstrlen Hmalloc Hlv_e Hcr_e Hnobs AF Hlaws client Hstk_rt Hstk_p Hstk_s Hstk_m Hcstk Hcpc_p Hcpc_s Hcpc_m cstack_of cpc_of gbind_mbind gret_mret.
  intros g err msg M A Orest O0 Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
         nxt inp outp start skip how eof past rst pad0 pad1 w2 Herr EA HA0 HA1 Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
         Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Bfr Bcr Bsp Bvs Blen Blk Hms Hfd HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CMalloc) as HcM. pose proof (Hcstk CSnprintf) as HcP.
  pose proof ge_mcost1 as Emc1.
  (* a way with no new message: the post at Σ *)
  assert (Hpure : (msg = None /\ w2 = wz 0) \/ err = Z_MEM_ERROR ->
                  implMA bsegs node nstep obsF (gret gops (ge_g2 err g)) st
                    (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf).
  { intros Hex. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _
             (ge_post g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ ra sp gp tp s0 s1 s2 s3 s4
                s5 s6 s7 s8 s9 s10 s11 c s m lo (ge_g2 err g) st) cf Hms HA).
    - intros ms H14. exact (geA_t14x g err msg w2 A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof
                              past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr EA HA0 HA1 HE3 HsA Hlo80
                              Henv0 Htp Hex H14).
    - intros c' H. destruct (asta_unpin RT Σ PMc mo0 _ c' H) as [HA' _].
      unfold ge_Q. exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [exact Bfr|]. split; [lia|]. split; [exact Bsp|]. split; [exact Bvs|]. split; [lia|].
      rewrite ge_g2_owned. exact Blk. }
  destruct msg as [bs|].
  2: { rewrite (ge_k_ret_eq err None g (or_introl eq_refl)). apply Hpure. left. split; [reflexivity| exact Hmsg]. }
  destruct (Z.eq_dec err Z_MEM_ERROR) as [Em|Hne].
  { rewrite (ge_k_ret_eq err (Some bs) g (or_intror Em)). apply Hpure. right. exact Em. }
  clear Hpure.
  destruct Hmsg as (Hcm & Hro & Hbl & Ew2 & HM0 & HM1 & Hlit & Hsl). specialize (Hlit Hne).
  destruct (Hsl Hne) as (sl & Hrosl & Hsl8 & Hslb). clear Hsl. subst w2.
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
  (* to the first strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
           (fun ms' => exists hv, (hv = 0 \/ hv = x_have (g_x g))
                         /\ ge_g2 err g = set_err err (set_have hv (set_msg None g))
                         /\ ge_atS1 g hv err M A Orest O0 sp gp tp lo c s m Σ0 Σ st nxt inp outp start skip how eof past
                              rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms') cf Hms HA).
  { intros ms H14. exact (geA_t14s g err M A Orest O0 sp gp tp lo c s st m Σ0 Σ nxt inp outp start skip how eof past rst
                            pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms Herr Hne ltac:(unfold SEGTOP_A in *; lia)
                            EA HA0 HA1 HE3 HsA Hlo80 H14). }
  intros ms1 c1 (hv & Hhv & Eg2 & m1 & junk & u0 & u1 & u2 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 & F1 & fc1 &
                 -> & Hfc1 & HI1 & Bcr1 & Blen1 & FR1 & Hhead1) HAs1.
  rewrite (ge_k_some_eq err bs g hv Hne Eg2).
  set (L1 := zlen (snd (g_path g))) in *. set (L2 := zlen bs) in *. set (PP := addr (fst (g_path g))) in *.
  set (O1 := (g_self g, GZ_STATE_SIZE) :: Orest) in *.
  assert (Hinc1 : incl Orest O1) by (intros x Hx; right; exact Hx).
  (* strlen(path): a pure callee *)
  pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
  destruct (ge_path_facts Σ m1 g O1 Orest HART1 Hlive1 Hinc1 Hpin) as (Hpsl1 & Hpacc1 & Hprng1).
  pose proof (Hstrlen O1 PP (snd (g_path g))) as HS. unfold call_contract_A in HS. rewrite Hcpc_s in HS.
  eapply (implMA_pure_seq nstep Hnobs L1 st).
  { eapply HS.
    15: exact HAs1.
    - split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    - split; [exact (ge_path_carry A Orest m m1 (fst (g_path g)) (snd (g_path g)) Hk1 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl1| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hpacc1| exact Hprng1].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc1.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact HART1.
    - split; [rewrite Esp80; exact Hst1|]. split; [rewrite Esp1; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ Bvs) as Ec. lia.
    - rewrite Efr1. lia.
    - lia.
    - lia. }
  intros c2 (Σ2 & HA2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  (* to the second strlen *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model c2) _
           (ge_atX 0x88e38 0x47384 (wz (A + 120)) (wz M) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1 sp gp tp lo
              c s m Σ0 Σ2 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 <= rt_credit RT Σ2 /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0))%nat))
           c2 mat_stable_true (asta_pin RT Σ2 _ _ c2 HA2)).
  { intros ms [Hpost Haft].
    exact (geA_aS1 g hv err M L1 A Orest O0 sp gp tp lo c s st st m m1 Σ0 Σ Σ2 nxt inp outp start skip how eof past rst
             pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 HI1 Bcr1 Blen1 FR1 Hhead1 Hfr2 Hcr2
             Hsp02 Hlv2 Hlk2 Hpost Haft). }
  intros ms2 c3 (m2 & junk2 & v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & Hfc3 &
                 HI2 & [Bcr2 Blen2] & FR2 & Hhead2) HAs2.
  (* strlen(msg): a pure callee *)
  pose proof HI2 as (Henv2 & Hfr2' & Hk2 & Hmi2 & HART2 & Hst2 & Hlive2 & Hcl2 & Hcf2 & Hbd2 & Efr2 & Esp2 & Hlk2').
  destruct (ge_msg_facts Σ2 m2 M bs sl HART2 Hmi2 Hlit Hrosl Hsl8 Hslb) as (Hmsl2 & Hmacc2 & Hmrng2).
  pose proof (Hstrlen O1 M bs) as HS2. unfold call_contract_A in HS2. rewrite Hcpc_s in HS2.
  eapply (implMA_pure_seq nstep Hnobs L2 st).
  { eapply HS2.
    15: exact HAs2.
    - split; [exact Henv2| split; [exact Htp| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]].
    - split; [exact (ge_ro_cstr_carry m m2 M bs Hcm Hro Hmi2)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl2| reflexivity].
    - constructor; [| constructor]. intros _. split; [exact Hmacc2| exact Hmrng2].
    - rewrite Esp80. lia.
    - exact Esp16.
    - exact Hfc3.
    - exact (pin_fdfs_only _ (cfg_model c2) fdfs_only_true).
    - exact (pin_mat_stable _ (cfg_model c2) mat_stable_true).
    - exact HART2.
    - split; [rewrite Esp80; exact Hst2|]. split; [rewrite Esp2; exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Bvs)) as Ec. lia.
    - rewrite Efr2. lia.
    - lia.
    - lia. }
  intros c4 (Σ3 & HA3 & Hfr3 & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  (* to malloc *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model c4) _
           (ge_atX 0x88e44 0x58a70 (wz (A + 120)) (wz (L1 + L2 + 3)) (wz (A + 128)) (wz L1) g hv err M 0 A Orest O0 O1
              sp gp tp lo c s m Σ0 Σ3 st nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11 (rt_credit RT Σ0 <= rt_credit RT Σ3 /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0))%nat))
           c4 mat_stable_true (asta_pin RT Σ3 _ _ c4 HA3)).
  { intros ms [Hpost Haft].
    exact (geA_aS2 g hv err M L1 L2 A Orest O0 sp gp tp lo c s st st m m2 Σ0 Σ2 Σ3 nxt inp outp start skip how eof past
             rst pad0 pad1 junk2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA Hlo80 ltac:(lia) ltac:(lia) HI2 Bcr2 Blen2
             FR2 Hhead2 Hfr3 Hcr3 Hsp03 Hlv3 Hlk3 Hpost Haft). }
  intros ms3 c5 (m3 & junk3 & w0 & w1 & w2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & w3 & w4 & w5 & w6 & F5 & fc5 & -> & Hfc5 &
                 HI3 & [Bcr3 Blen3] & FR3 & Hhead3) HAs3.
  (* malloc(L1 + L2 + 3): the runtime's, never NULL *)
  pose proof HI3 as (Henv3 & Hfr3' & Hk3 & Hmi3 & HART3 & Hst3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Hlk3').
  pose proof (af_sp0_range RT AF Σ3 m3 HART3) as Hsp0r.
  rewrite gbind_mbind.
  pose proof (Hmalloc O1 (L1 + L2 + 3) ltac:(lia) ltac:(unfold O1; cbn [length]; lia)) as HM.
  rewrite Hcpc_m in HM.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HAs3.
  - exact HM.
  - apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_m|].
    left. rewrite !unsigned_lit by (unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *; lia).
    unfold SEGTOP_A, STACK_WIN in *. lia.
  - split; [exact Henv3| split; [exact Htp| split; [exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]].
  - reflexivity.
  - constructor.
  - rewrite Esp80. lia.
  - exact Esp16.
  - exact Hfc5.
  - exact (pin_fdfs_only _ (cfg_model c4) fdfs_only_true).
  - exact (pin_mat_stable _ (cfg_model c4) mat_stable_true).
  - exact HART3.
  - split; [rewrite Esp80; exact Hst3|]. split; [rewrite Esp3; exact Hsp0|].
    split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
  - rewrite Esp80. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))) as Ec. lia.
  - rewrite Efr3. lia.
  - rewrite (ge_mcost (L1 + L2 + 3)) by lia. lia.
  - lia.
  - intros r st5 cf5 (Σ4 & HA4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
    set (n := L1 + L2 + 3) in *.
    rewrite (ge_mcost n) in Hcr4 by (unfold n; lia).
    (* malloc's return to the third strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf5) _
             (fun ms' => exists q : ptr, r = Some q /\ 0 < addr q /\ addr q + n < 2 ^ 63
                /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at bsegs (ms_mem ms') (addr q) bs)
                /\ Forall (fun iv => addr q + n <= fst iv \/ snd iv <= addr q) (fp_of addr O1)
                /\ ge_atX 0x88e6c 0x47384 (wz PP) (wz PP) (wz (A + 128)) (wz (addr q)) g hv err M (addr q) A Orest O0
                     ((q, n) :: O1) sp gp tp lo c s m Σ0 Σ4 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0
                     s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ4
                      /\ (length (rt_live RT Σ4) <= length (rt_live RT Σ0) + 1)%nat) ms')
             cf5 mat_stable_true (asta_pin RT Σ4 _ _ cf5 HA4)).
    { intros ms [Hpost Haft].
      pose proof (geA_aM g hv err M L1 n r A Orest O0 sp gp tp lo c s st st5 m m3 Σ0 Σ3 Σ4 nxt inp outp start skip how
                    eof past rst pad0 pad1 junk3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 HA1 HE3 HsA Hlo80
                    ltac:(unfold n; lia) HI3 Bcr3 Blen3 FR3 Hhead3 Hfr4 ltac:(rewrite (ge_mcost n) by (unfold n; lia); lia)
                    Hsp04 Hlv4 Hlk4 Hpost Haft) as W.
      eapply evt_mono; [exact W|]. intros ms' (q & Er & Hq0 & Hq1 & Hbq & Hqs & HX). exists q.
      split; [exact Er|]. split; [exact Hq0|]. split; [exact Hq1|]. split; [exact Hbq|]. split; [exact Hqs|].
      destruct HX as (mx & jx & a & b & cc & d & e & f & h & i & j & k & l & o & p & q' & Fx & fcx & Ex & Hfx & HIx &
                      [Bx1 Bx2] & FRx & Hhx).
      exists mx, jx, a, b, cc, d, e, f, h, i, j, k, l, o, p, q', Fx, fcx.
      split; [exact Ex|]. split; [exact Hfx|]. split; [exact HIx|]. split; [split; [lia| exact Bx2]|].
      split; [exact FRx| exact Hhx]. }
    intros ms4 c6 (q & -> & Hq0 & Hq1 & Hbq & Hqsep & m4 & junk4 & k0 & k1 & k2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & k3 &
                   k4 & k5 & k6 & F6 & fc6 & -> & Hfc6 & HI4 & [Bcr4 Blen4] & FR4 & Hhead4) HAs4.
    cbv beta iota.
    set (O4 := (q, n) :: O1) in *.
    assert (Hinc4 : incl Orest O4) by (intros x Hx; right; right; exact Hx).
    (* strlen(path) again *)
    pose proof HI4 as (Henv4 & Hfr4' & Hk4 & Hmi4 & HART4 & Hst4 & Hlive4 & Hcl4 & Hcf4 & Hbd4 & Efr4 & Esp4 & Hlk4').
    destruct (ge_path_facts Σ4 m4 g O4 Orest HART4 Hlive4 Hinc4 Hpin) as (Hpsl4 & Hpacc4 & Hprng4).
    pose proof (Hstrlen O4 PP (snd (g_path g))) as HS3. unfold call_contract_A in HS3. rewrite Hcpc_s in HS3.
    eapply (implMA_pure_seq nstep Hnobs L1 st5).
    { eapply HS3.
      15: exact HAs4.
      - split; [exact Henv4| split; [exact Htp| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
      - split; [exact (ge_path_carry A Orest m m4 (fst (g_path g)) (snd (g_path g)) Hk4 Hpin Hpath)|].
        split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; right; exact Hpin| split; [reflexivity| lia]]|].
        split; [exact Hpsl4| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hpacc4| exact Hprng4].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc6.
      - exact (pin_fdfs_only _ (cfg_model cf5) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model cf5) mat_stable_true).
      - exact HART4.
      - split; [rewrite Esp80; exact Hst4|]. split; [rewrite Esp4; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ4 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs)))) as Ec. lia.
      - rewrite Efr4. lia.
      - lia.
      - lia. }
    intros c7 (Σ5 & HA5 & Hfr5 & Hcr5 & Hsp05 & Hvs5 & Hlv5 & Hlk5).
    (* to the fourth strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ5 (fun _ => True) (cfg_model c7) _
             (ge_atX 0x88e78 0x47384 (wz PP) (wz M) (wz L1) (wz (addr q)) g hv err M (addr q) A Orest O0 O4 sp gp tp lo
                c s m Σ0 Σ5 st5 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                     /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat))
             c7 mat_stable_true (asta_pin RT Σ5 _ _ c7 HA5)).
    { intros ms [Hpost Haft].
      apply (geA_aS3 g hv err M L1 n q A Orest O0 sp gp tp lo c s st5 st5 m m4 Σ0 Σ4 Σ5 nxt inp outp start skip how eof
               past rst pad0 pad1 junk4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ5
                /\ (length (rt_live RT Σ5) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 HI4 FR4 Hhead4 Hfr5 Hsp05 Hlk5 Hpost Haft).
      split; lia. }
    intros ms5 c8 (m5 & junk5 & l0 & l1 & l2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & l3 & l4 & l5 & l6 & F8 & fc8 & -> & Hfc8 &
                   HI5 & [Bcr5 Blen5] & FR5 & Hhead5) HAs5.
    (* strlen(msg) again *)
    pose proof HI5 as (Henv5 & Hfr5' & Hk5 & Hmi5 & HART5 & Hst5 & Hlive5 & Hcl5 & Hcf5 & Hbd5 & Efr5 & Esp5 & Hlk5').
    destruct (ge_msg_facts Σ5 m5 M bs sl HART5 Hmi5 Hlit Hrosl Hsl8 Hslb) as (Hmsl5 & Hmacc5 & Hmrng5).
    pose proof (Hstrlen O4 M bs) as HS4. unfold call_contract_A in HS4. rewrite Hcpc_s in HS4.
    eapply (implMA_pure_seq nstep Hnobs L2 st5).
    { eapply HS4.
      15: exact HAs5.
      - split; [exact Henv5| split; [exact Htp| split; [exact Hlive5| split; [exact Hcl5| split; [exact Hcf5| exact Hbd5]]]]].
      - split; [exact (ge_ro_cstr_carry m m5 M bs Hcm Hro Hmi5)|].
        split; [right; left; exact Hro|]. split; [exact Hmsl5| reflexivity].
      - constructor; [| constructor]. intros _. split; [exact Hmacc5| exact Hmrng5].
      - rewrite Esp80. lia.
      - exact Esp16.
      - exact Hfc8.
      - exact (pin_fdfs_only _ (cfg_model c7) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model c7) mat_stable_true).
      - exact HART5.
      - split; [rewrite Esp80; exact Hst5|]. split; [rewrite Esp5; exact Hsp0|].
        split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
      - rewrite Esp80.
        pose proof (rt_ceil_vsh RT Σ0 Σ5 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))) as Ec.
        lia.
      - rewrite Efr5. lia.
      - lia.
      - lia. }
    intros c9 (Σ6 & HA6 & Hfr6 & Hcr6 & Hsp06 & Hvs6 & Hlv6 & Hlk6).
    (* the epilogue and snprintf's arguments *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ6 (fun _ => True) (cfg_model c9) _
             (ge_atP g hv err M (L1 + L2 + 3) q n A Orest O0 ra sp gp tp lo c s m Σ0 Σ6 st5 nxt inp outp start skip how
                eof past rst pad0 pad1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                 /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat))
             c9 mat_stable_true (asta_pin RT Σ6 _ _ c9 HA6)).
    { intros ms [Hpost Haft].
      apply (geA_aS4 g hv err M L1 L2 n q A Orest O0 sp gp tp lo c s st5 st5 m m5 Σ0 Σ5 Σ6 nxt inp outp start skip how eof
               past rst pad0 pad1 junk5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               (rt_credit RT Σ0 - mcost n <= rt_credit RT Σ6
                /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ0) + 1)%nat)
               ms EA Hlo80 Henv0 ltac:(lia) ltac:(lia) HI5 FR5 Hhead5 Hfr6 Hsp06 Hlk6 Hpost Haft).
      split; lia. }
    intros ms6 c10 (m6 & n0 & n1 & n2 & n6 & n7 & n3 & n4 & n5 & n8 & F10 & fc10 & -> & Hfc10 & Henv6 & Hfr6' & Hk6 &
                    Hmi6 & HART6 & Hst6 & Efr6 & Esp6 & Hlk6' & [Bcr6 Blen6] & Hhead6) HAs6.
    rewrite (ge_mcost n) in Bcr6 by (unfold n; lia).
    (* snprintf(q, n, "%s%s%s", path, ": ", msg), returning to gz_error's caller *)
    pose proof Henv6 as [Henv6e [_ [Hlive6 [Hcl6 [Hcf6 Hbd6]]]]].
    destruct (ge_path_facts Σ6 m6 g O4 Orest HART6 Hlive6 Hinc4 Hpin) as (Hpsl6 & Hpacc6 & Hprng6).
    destruct (ge_msg_facts Σ6 m6 M bs sl HART6 Hmi6 Hlit Hrosl Hsl8 Hslb) as (Hmsl6 & Hmacc6 & Hmrng6).
    destruct LITS as [(Hf0 & Hf1 & Hfacc) (Hc0 & Hc1 & Hcacc)].
    assert (Hqlive : In (addr q, n) (rt_live RT Σ6)) by (inversion Hlive6; assumption).
    pose proof (af_acc_live RT AF Σ6 m6 _ _ HART6 Hqlive) as (_ & Hqacc).
    assert (Hz2 : zlen [58; 32] = 2) by reflexivity.
    pose proof (Hsnp [] O1 q n 0x21240 PP 0x21260 M (snd (g_path g)) [58; 32] bs
                  ltac:(rewrite Hz2; unfold L1, L2 in *; lia) ltac:(rewrite Hz2; unfold n, L1, L2 in *; lia)
                  ltac:(unfold n, L1, L2 in *; lia)) as HP.
    unfold call_contract_A in HP. rewrite Hcpc_p in HP.
    rewrite gret_mret.
    change (implMA bsegs node nstep obsF
              (mbind (mret (zlen (snd (g_path g)) + zlen [58; 32] + zlen bs))
                 (fun _ : Z => mret (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs))
                                       (set_err err (set_have hv (set_msg None g)))))) st5
              (ge_Q g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ0 O0 ra sp gp tp s0 s1 s2
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) c10).
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HAs6.
    + exact HP.
    + exact Henv6.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact (ge_path_carry A Orest m m6 (fst (g_path g)) (snd (g_path g)) Hk6 Hpin Hpath)|].
      split; [left; exists (fst (g_path g)), (L1 + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact Hpsl6|]. split; [reflexivity|].
      split.
      { split.
        - apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
        - apply Forall_cons; [lia| apply Forall_cons; [lia| apply Forall_nil]]. }
      split; [right; left; apply ro_bytes_b_sound; vm_compute; reflexivity|].
      split.
      { exists (gz_bytes [0; 0; 0; 0; 0]). split; [| cbn; lia].
        apply ro_bytes_at; [exact Hmi6| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity]. }
      split; [reflexivity|].
      split; [exact (ge_ro_cstr_carry m m6 M bs Hcm Hro Hmi6)|].
      split; [right; left; exact Hro|]. split; [exact Hmsl6| reflexivity].
    + cbn [zlen fmt_sssA length Z.of_nat Pos.of_succ_nat].
      repeat apply Forall_cons; try apply Forall_nil; intros _.
      * split; [exact Hqacc| left; exists (addr q), n; split; [exact Hqlive| lia]].
      * split; [exact (Hfacc Σ6 m6 HART6)| right; right; right; change (zlen fmt_sssA + 1) with 7; split; lia].
      * split; [exact Hpacc6| exact Hprng6].
      * split; [exact (Hcacc Σ6 m6 HART6)| right; right; right; change (zlen [58; 32] + 1) with 3; split; lia].
      * split; [exact Hmacc6| exact Hmrng6].
    + lia.
    + exact Hsp.
    + exact Hfc10.
    + exact (pin_fdfs_only _ (cfg_model c9) fdfs_only_true).
    + exact (pin_mat_stable _ (cfg_model c9) mat_stable_true).
    + exact HART6.
    + split; [exact Hst6|]. split; [rewrite Esp6; exact Hsp0|]. split; [unfold RT_STACK; lia|].
      split; [lia| exact Hsp].
    + assert (Evs6 : rt_vsh RT Σ6 = rt_vsh RT Σ0)
        by exact (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))).
      pose proof (rt_ceil_vsh RT Σ0 Σ6 Evs6) as Ec. lia.
    + rewrite Efr6. lia.
    + lia.
    + lia.
    + intros len st7 cf7 (Σ7 & HA7 & Hfr7 & Hcr7 & Hsp07 & Hvs7 & Hlv7 & Hlk7).
      apply (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl)).
      unfold ge_Q. exists Σ7. split.
      { eapply asta_mono; [exact HA7|]. intros ms' [Hpost Haft].
        exact (geA_fin g hv err bs q n A Orest Σ7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st5 st7 m m6 lo
                 nxt inp outp start skip how eof past rst pad0 pad1 len ms' EA Hhv Hne eq_refl Hq0 Hq1 Hqsep Hfr6' Hk6
                 Hhead6 Hpost Haft). }
      split; [rewrite Hfr7; exact Efr6|]. split; [lia|]. split; [rewrite Hsp07; exact Esp6|].
      split; [exact (eq_trans Hvs7 (eq_trans Hvs6 (eq_trans Hvs5 (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 Bvs))))))|].
      split; [lia|].
      pose proof (live_keep_trans _ _ _ _ _ _ _ Hlk6' Hlk7) as Hlk'.
      cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg app].
      assert (Ezl : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
        by (unfold n, L1, L2; unfold zlen; rewrite !length_app; cbn [length]; lia).
      rewrite Ezl. eapply live_keep_perm_r; [apply perm_swap| exact Hlk'].
Qed.

(** ** gz_error's contract *)

Theorem gz_error_okA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof using LITS Hsnp Hstrlen Hmalloc Hfree Hlv_e Hcr_e Hnobs AF Hlaws Halign client Hstk_rt Hstk_p Hstk_s Hstk_m Hstk_f Hcstk Hcpc_p Hcpc_s Hcpc_m Hcpc_f Hpc cstack_of cpc_of gbind_mbind gret_mret.
  unfold gz_error_stmtA, call_contract_A.
  intros g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 Herr Herr0 HA0 HA1 Hplen Hpin Horl HE3
         HE4 HE5.
  cbv zeta.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  remember (addr (g_self g)) as A eqn:EA.
  unfold GZ_STATE_SIZE in HA1, HE3. unfold in_int in Herr, Herr0. unfold msg_ok in HE4.
  destruct Hpre as (Hhead & Hpath & Ea0 & Ea1 & Hmsg). subst a0 a1.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Esp80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply ge_sp80; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp80. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  pose proof (af_sp0_range RT AF Σ m HART) as Hsp0r.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hss. cbn [fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA.
  pose proof (Hcstk CFree) as HcF.
  (* the message argument lies below the frame (free's unwind) *)
  assert (Hw2 : bv_unsigned a2 < bv_unsigned sp + -80).
  { destruct msg as [bs|].
    - destruct Hmsg as (_ & _ & _ & -> & HM0 & HM1 & _).
      assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
      unfold SEGTOP_A, STACK_WIN in *. rewrite unsigned_lit by lia. lia.
    - subst a2. rewrite unsigned_lit by lia. lia. }
  unfold head_cells in Hhead.
  change (implMA bsegs node nstep obsF (gz_error gops g err msg) s
            (ge_Q g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 Σ
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
               m lo) cf).
  rewrite gz_error_split. apply implMA_gbind. unfold ge_head.
  destruct (g_msg g) as [[p bs0]|] eqn:Emsg.
  - (* an old message: freed (its error is not Z_MEM_ERROR) *)
    assert (Hge : g_err g <> Z_MEM_ERROR)
      by (intros E; first [discriminate (HE4 E) | rewrite (HE4 E) in Emsg; discriminate Emsg]).
    pose proof (HE5 p bs0 eq_refl) as Hp.
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hge).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    rewrite gbind_mbind.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_atF g p err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) nxt
                inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a5 a6 a7
                t3 t4 t5 t6 F fc) cf Hms HAp).
    { intros ms <-. exact (geA_w0s g p (zlen bs0 + 1) err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0
                             pad1 a2 EA HA0 ltac:(lia) Herr0 Hge Henv Hhead Hp Hlo HART Hcall). }
    intros ms1 c1 (m1 & junk & a3' & a4' & -> & HI1 & FR1 & Hhead1) HAs1.
    pose proof HI1 as (Henv1 & Hfr1 & Hk1 & Hmi1 & HART1 & Hst1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & Efr1 & Esp1 & Hlk1).
    pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] Orest p (zlen bs0 + 1)) as HF. rewrite Hcpc_f in HF.
    eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
    17: exact HAs1.
    + exact HF.
    + apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ge_site_f|].
      left. rewrite Esp80. exact Hw2.
    + split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    + reflexivity.
    + constructor.
    + rewrite Esp80. lia.
    + exact Esp16.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp80; exact Hst1|]. split; [exact Hsp0|].
      split; [rewrite Esp80; unfold RT_STACK; lia|]. split; [rewrite Esp80; lia| exact Esp16].
    + rewrite Esp80. lia.
    + lia.
    + pose proof ge_mcost1. lia.
    + lia.
    + intros [] st1 cf1 (Σ1 & HAf & Hfrf & Hcrf & Hsp0f & Hvsf & Hlvf & Hlkf).
      apply implMA_gret.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
               (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ1
                  st1 nxt inp outp start skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
               cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAf)).
      { intros ms [Hpost Haft].
        exact (geA_wafree g p (zlen bs0 + 1) err A Orest a2 sp gp tp lo c s st1 m m1 Σ Σ1 nxt inp outp start skip how eof
                 past rst pad0 pad1 junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms EA HA0 ltac:(lia) HE3 HsA Hlo80 HI1
                 FR1 Hhead1 Hfrf Hcrf Hsp0f Hlvf Hlkf Hpost Haft). }
      intros ms2 c2 H14 HA14.
      apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs0 + 1) :: Orest) Σ Σ1 st1
               (fun _ => True) (cfg_model cf1) c2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
               start skip how eof past rst pad0 pad1 a2 Herr EA HA0 ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp
               Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg Hfrf ltac:(lia) Hsp0f Hvsf ltac:(lia) Hlkf mat_stable_true
               fdfs_only_true).
      eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
  - (* no old message *)
    apply implMA_gret.
    replace (ge_k err msg g) with (ge_k err msg (set_msg None g))
      by (f_equal; destruct g as [self x]; cbn in Emsg; subst; reflexivity).
    unfold msg_allocs in Henv, Henv0, Hlive, Hbd |- *. rewrite Emsg in Henv, Henv0, Hlive, Hbd |- *.
    cbn [app] in Henv, Henv0, Hlive, Hbd |- *.
    unfold msg_addr in Hhead. rewrite Emsg in Hhead.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ge_at14 g err a2 A Orest sp gp tp lo c s m Σ ((g_self g, GZ_STATE_SIZE) :: Orest) Σ s nxt inp outp start
                skip how eof past rst pad0 pad1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf Hms HAp).
    { intros ms <-. exact (geA_w0n g err A Orest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 a2 EA HA0
                             ltac:(lia) Henv Hhead Hlo HART Hcall Hfc). }
    intros ms2 c2 H14 HA14.
    apply (ge_tailA g err msg M A Orest ((g_self g, GZ_STATE_SIZE) :: Orest) Σ Σ s PMc (cfg_model cf) c2 ra sp gp tp s0
             s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 a2 Herr EA HA0
             ltac:(lia) Hplen Hpin Horl HE3 HsA Henv0 Htp Hlo Hsp Hcall Hceil Hfk Hcr Hlvr Hpath Hmsg eq_refl ltac:(lia)
             eq_refl eq_refl ltac:(lia) (live_keep_refl _ _ _) Hms Hfd).
    eapply asta_mono; [exact HA14|]. intros x <-. exact H14.
Qed.

End GzErr.
