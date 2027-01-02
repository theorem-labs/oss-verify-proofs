(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB GzWriteCallsB GzDeflCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzclose_wB () := KReplay.lz_vm "#%yVK47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface9ALLOC_RASI45stdpp9bitvector;definitions2bv!wb@N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!v@;6option00!ufz3rts!t%o3GzB<GzContractsB5env_A!t1o2Gz;!t0-5ownedK!v_C2I!tQq6GzDefs4gzst!wdq!uV27at_file!wlpLib6ImageA5bsegs!#4L73and!uQ~ts3gzfC!|u@7Z_to_bv!zas?GzLib!zd,;errno_cellAC5!#5;%6ZArith6BinInt1Z2le!sB<3sub!uAA;bv_unsignedK!{u~gz_fn0G!yEs2FP4frm!#46{ART!t%z7call_ok!v0s4Exec3evtC:!t#m4GzBW;PGzclose_wB8GzCloseW7gw_post!#<;<prod!#;_p!#5>+>Z_STREAM_ERROR!wqz8entry_st!#:1~B4TP_A!#5H+!#@Z$7ListDef6Forall!#Bu-!w-80C!sF;3fst!sC=snd!{N{rt_live!#C'64incl!uH<3nat!#?H{9rt_frame!#9[3Peano2le!vj>6length!sF23Nat3add!{Qr9GzEnvLaws8env_laws!t0|;law_mem_inv!t3|7law_stk!t/|=!t/%ack_sep!wU}law_perm!u?~aw_own_write!u?~aw_push!xa~aw_po!wR}?law!~-%_local!t7|>!t7,refl!uG~!uG+trans!uG~!uG+mono!uG~!uG+above!uG~aw_client!~]~ws@!t6-!}Vt3Lib3Mem7!#73u3Lib5Frame3!#7+q!#<N,6rt_sp!#=T{STACK_WIN!#Li<!#<xq!#D>-RT_!tO$!t-z:U!uU%TOP!uU<6modulo!#_n?1!#Oa@D!#Oa,_in_rang!#PY<2lt!suA:bv_!tc$us!w[=powC!#U'7not!#]0:?!s<2>Riscv!#]O+wview!}3w2wa!#dN9x!#Enp!t?'3mr!#[yD!#bBz<af_sp0!xu&!|HzSEGTOP_A!#J+'9micromega;ZifyClasses7rew_iff!{e=of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8PeanoNa!#In+!t6=7inj_ad!#YX~!#YX%A!t1~!t1&D!t1~!t1&6!t1~9gz_callee05!wy>9is_nonneg!zC<>pow_po!sN'!#3274True00!sj<:pow!sf9!~X,:comparison!sp>7!sL%eI!{35:ZM!{>,!s\$!vq$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!#q7<3nat!sEC1!u2N1!#Y+<list!u~86VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI2!slF!{DE3Op203K!vaA!vAG!u#F4!x7<8B!sm&!sH6!{d-CZ!sT$Checker_sou!xl?bool!#y,-!sF81!t@A=!t@0!sR6!{\&4find!#D178eq_ind_r!#Npq5GzRel7gzf_re!#T_r!#:Z2o!#]lr!#i_%=GZ_STATE_SIZE!#ERr6MState2MS!#Pvymk!#kbo6Common8PropExec7seg_ro!#_oo3GzB4KitB:keep_intro!t-x4ke!#WLp!w>,:munch_refl!#P7?3!tMy5!tM$!uQzwmono!#_js!u3-w!#^Mr!t&,9stk_carv!#K@B;!#Lv%_rev!#638!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#MgDap!zkt4Step8rw_cellsI!w9sCells4cell00K!t'~5!#?&H1!v]s3TacA!v\'_split_CB!#x:<!x0v3Tac;mk_CB!tT%!#8;~6v_addi!#\{@9bv_!$-S%!$;7C!#^eB!$1c%_obligation_1!$;L@3Sem5alu64K!sN@5Instr5aluop01!$<HH4sext!v~~c8alu!w$%!y;r8StepFast;sf_evt_step!v?Hinstr08K!v?Itree02!sSO1!#bYY:fetch_wo!#`E=!#Gd$2!t0Z8is_ecallI!vFM0!y_BDecodeC:d!s-$_any!xX|8sf_congTK!uuY>machine_result01I!snY=!sn'state00!z4N7!sRHmsize04!xTZ<write_to_mem!#7BsMem3le8!xS|@sf_install_store!#6N@6bv_add!vIK6BvBase=Z_to_le_bytesI!#6}C4cor!xWD!sO,1!v<~f!v4%8_direc!$6C,!$7I1firstn!sE;5skipn!tu|=sf_addr_ztobv!#TO;!$#rs!#9t29b_add!#;&r!#E<'D!#uG'!#=l&!zI$!ud67f_equal!sC86eq_sym!#eb;9add_assoc!ww|6!ww$!zv}7sf!#Mtw!wM$7zhand!$Odt!t'$5zsiz!t%t!#I`$:!#H3%!t/v!u2$>!#I>'bou!$B2p!#Hv&5dfac!|lz!$-+%!#5G$_cbytes!#N1~!$_08!#q&$1!uYx!#N#,!uZ$!$N?t!uV%5c!{'}6!w_%!{#~lls!$5&x!u7%8cell_upd!u9x4ztg!$#@B9and_morph!#~zBeq_iff!#UqH5!#m1D7!~qtMem:!$KV$_!#DTu3Tac?!~m&tx!#du$K!t2v4ib!#tQ$!~n63and!#Ymx5ib!~`v3Tac9!vR+!#sYE6!$3m8or!$UF3!s@%5False!$42t!#cd$6inside!v4w4zins!t#w=!#jH$!#NF$h!t0w:zin!#9'%!w=y;!#j0$!$DyxTac;stk!v?+!#MmC2w!$CBz8af!$I~$!t-z7a!$Hc$!t,z=!$Jy&tatic!u:{in!$^s$!t,y9in_f!wJ~e@!t/+_shadow!|Ay7outside!$ia~!$ia+8gwI_ini!$jx~!$jx,3gwI!vUp!$h?28ERRNO_IV!t4~sB9live_ke!#gQO5!sRG;branch_cond!#kDJ6bv_eqb!zMs!#d_3!#U-|<sf_!uo&pc!$rB~!$rB0exi!#6Po!$0J18res!%#6$!$PI;opp!tO~3gzw!{ns4KitB6gzw_wz!#J8D6!x;~!x;-4gw_R!vgr!$4S%6g_self!t'}!#SXq!t',8g!#f[&!wJ~!wJ,6gw_atP!uBr!$;/$:head!#}\%!#d%:ind!#;y~!#;y1!y&s1A6Shadow3acc!}jx=acc_zero_byt!#4A<=mod_po!#`z&!~@59SatDivModCZ_mod!$OO%!$Pf&!#8qq3Mem8bytes_at!$Y0<shiftr!tKw@!tK'_ov_read!#vMY=!se&!#s2$!$RO<add_0_r!#9%<div!sd=div_po!t,=Bdiv_lt_upper!xQ%!#7kD5!t[=mul!sC<?!w[%_!tb%w2!sl=!#@Ku7ZBridgeBinr64!$g9+lit!t9{6zr!t,$!zc<eqb_eq!#4o79False_i!wU8!#YP27!xn=eqb_neq!uYo!$4Y5srli!$2cM7!$2cIz!$2c~!$2c&!u2L!#I'$9!t_~c5!#x8$!zNr4StepF!#yJ6!$Q=p!$Kw3!$6b%!v|N:!$q4Dextract!%N~?1!$'>Q@!$'9&_to_word!#9/v3sxb!s~wAsext!v5'!#=b$!t4r!#NU/load_goal!xEN6!$3eM!#Pc|?!$1y,lo!#=O<!#4409bvmap_set!#T]S2!$Eu;4neg!x{x4sx32!#zk~2!|%xle4!#C2w!|%0!t3v4Step@!#yD'read_a!#VAr!#P&&x_hav!#P&y3g_x!t$r!$bq%pad0_14!u,y5x_pos!w6zg_mod!w6z4g_fd!u-|path!t'|wan!{Hz7g_lev!$i5s!t+&:g_strategy!zKzg_er!$lGx8msg_add!#R0s!#8%$7cell_at!#==M!$d|s!$ke%A!#NX-_wrap!#M675proj!$qd+4Bool!s'$=negb_true_iff!#8>sExec8evt_done!%oH9x0!tg7>!tg$f!#O=$!thr!#Zq&>mod64_int_eq_l!t2x7sx32_wz!{Nr!#hu-6in_in!#c,~!#c,3R!uE~5keeps".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

(** gzclose_w's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gw_site_o : In 0x9b600 ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "##_9p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t-14!t=:!s/2!t:$<O1S1=!t$%>O1S1?!t#,S1@!s,%A!t=/S1BO3g003OS1CQ12Q1Bg003fS1D!s4$3!tI:;O1S1E!sp/O1S1FQ!s]35!s%-!sU4G!sU:4!vq-!s8%:!sa1!si,H!si7!sr2!s5+9!s\'I!sq7JQ!uj<!s%+!s_8K!tR:!tL24!s%->!sb'L!s,%M!s~7N!v==!s2+!s_8O!v3@!sn8!z[&P!su5!s{'Q!u\C!s5+LO1S1R!s^'S!so3T!tl@!sU4UQ!zIB!s+%R!s^1!sd'V!sd7!sj/!wk2!|?$S1W!st7O1S1X!u|=!vs2WO1S1YO1S1Z!so7[!|9@!s5%!s_8\!v]=!u?/!tH$]!sg7^!v1:!u3/!s_8_!s_@!x|2!sD/=!sl/`!s,%a!t07b!xZ:!s+/!s_8c!xU=!tZ2!tM&dO1S1e!so5f!z+C!sZ6g!u+=!s2+d!s]3O1S1h!~?=!s/25!sG15Q17O1S1iO1S1!#9c%k!t05!t8,l!tqC!vD2!ss@m!~h@!|e8!s++<!so/n!t2=o!x?@!t82!sn-S1p!sq3q!zu=5Q!sU5r!vI@!u`2PO1S1s!si1!sq,t!#4'?!wH>!xF$uO1S1vO1S1wO1S1x!t49O1S1y!|E@!ya/!ty-S1z!sl1{!vF=!sP2|!zv=!tJ5!u-$S1}!si/!sq,~!w4C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{@:!te4!si=3!#48B!ya5v!sr9!sx'4!sx'B!ud=!#CZ/!vqC@O1S25!t51!sZ:!s%$!sRD!wv5!s525Q1u!sd'S26O1S27!sz1!t$@!wK127O1S28!sdF!tQ25Q!s\N4!s%15Q26!sX'S29!siB!y@/9O1S2:!sUF5Q!sME5!s/1!tp114Q!#8[$!s$%S2;O1S2!#6p,!t$<!w&5<O1S2=!s_D!x\1!sWI!u-42!#Ls3O1O1g004FQ12O1O3!s$;S2>O3S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3O3Q10Q11!v6$FQ1BO3Q!#N9&Q2a!sE0G!sE3`!sE0H!sE3_!sE0J!sE3^!sE0K!sE3]!sE0N!sE3\!sE0O!sE3[!sE0Q!sE3Z!sE0T!sE3Y!sE0U!sE3X!sE0V!sE3W!sE0X!sE3V!sE0[!sE3U!sE0\!sE3T!sE0^!sE3S!sE0_!sE3R!sE0b!sE3Q!sE0c!sE3P!sE0f!sE3O!sE0g!sE3N!sE0h!sE3M!sE0l!sE3L!sE0m!sE3K!sE0o!sE3J!sE0q!sE3I!sE0r!sE3H!sE0t!sE3G!sE0y!sE3F!sE0{!sE3E!sE0|!sE3D!sE0~!sE3C!sE/20!sE3B!sE02!sE3A!sE03!sE3@!sE04!sE3?O3g004f!tk'B!sG3>!sG$5@!s6%O2!#69<!s$S!t3+g005ZO3eo").
Qed.

Lemma gw_site_i : In 0x9b61c ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "##_`p%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$1!t=;!s/2!t:$<O1S1=!t$%>O1S1?!t#,S1@!s,%A!t=/S1BO3g003OS1CQ12Q1Bg003fS1D!s4$3!tI:;O1S1E!sp/O1S1FQ!s]35!s%-!sU4G!sU:4!ul-!s8%:!sa1!si,H!si7!w_85Q19!s\'I!sq7JQ!uj<!s%+!s_8K!tR:!tL24!s%->!sb'L!s,%M!s~7N!v==!s2+!s_8O!v3@!sn8!z[&P!su5!s{'Q!u\C!s5+LO1S1R!s^'S!so3T!tl@!sU4UQ!zIB!s+%R!s^1!sd'V!sd7!sj/!wk2!|?$S1W!st7O1S1X!u|=!vs2WO1S1YO1S1Z!so7[!|9@!s5%!s_8\!v]=!u?/!tH$]!sg7^!v1:!u3/!s_8_!s_@!x|2!sD/=!sl/`!s,%a!t07b!xZ:!s+/!s_8c!xU=!tZ2!tM&dO1S1e!so5f!z+C!sZ6g!u+=!s2+d!s]3O1S1h!~?=!s/25!sG15Q17O1S1iO1S1!#9c%k!t05!t8,l!tqC!vD2!ss@m!~h@!|e8!s++<!so/n!t2=o!x?@!t82!sn-S1p!sq3q!zu=5Q!sU5r!vI@!u`2PO1S1s!si1!sq,t!#4'?!wH>!xF$uO1S1vO1S1wO1S1x!t49O1S1y!|E@!ya/!ty-S1z!sl1{!vF=!sP2|!zv=!tJ5!u-$S1}!si/!sq,~!w4C!s%%!sd920!tW:5!s2:w!s]%!sr6!s?%2!{@:!te4!si=3!#48B!ya5v!sr9!sx'4!sx=!#CQ025!sP'B!vtC@O1S26!t81!sZ:!s%$!sRD!wy5!s525Q1u!tx,7O1S28!sz1!t$@!wN128O1S29!sdF!tQ25Q!s\N4!s%15Q2!#IB%O1S2:!siB!yC/:O1S2;!sUF5Q!sME5!s/1!tp114Q!#8^$!s$%S2<O1S2!#<n,!t$<!w&5=O1S2>!s_D!x\1!sWI!u-42<!s]3O1O1g004FQ12O1O3!s$9S2?O3S2@O3S2AO3S2BO3S2CO3S2DO3S2EO3S2FO3S2GO3S2HO3S2IO3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3O3Q10Q11!v9$FQ1BO3Q!#N?&Q2c!sE0G!sE3b!sE0H!sE3a!sE0J!sE3`!sE0K!sE3_!sE0N!sE3^!sE0O!sE3]!sE0Q!sE3\!sE0T!sE3[!sE0U!sE3Z!sE0V!sE3Y!sE0X!sE3X!sE0[!sE3W!sE0\!sE3V!sE0^!sE3U!sE0_!sE3T!sE0b!sE3S!sE0c!sE3R!sE0f!sE3Q!sE0g!sE3P!sE0h!sE3O!sE0l!sE3N!sE0m!sE3M!sE0o!sE3L!sE0q!sE3K!sE0r!sE3J!sE0t!sE3I!sE0y!sE3H!sE0{!sE3G!sE0|!sE3F!sE0~!sE3E!sE/20!sE3D!sE02!sE3C!sE03!sE3B!sE04!sE3A!sE05!sE3@O3g004f!u2'B!sG3?!sG$5@!s6%O2!#6[:!s$W!t5+g005ZO3eo").
Qed.

Lemma gw_site_p : In 0x9b648 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_s : In 0x9b678 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_sp32 : forall (sp : word), 32 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv] (GzC2W/PGzCloseW's [cw_val]). *)
Definition gw_val (rv : Z) (rr : Z + Z) : Z := match rr with inr _ => Z_ERRNO | inl _ => rv end.

(** close's C result, and as a0 holds it. *)
Definition gw_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** close's result relation ([GzWriteCallsB.close_wr_cspecA]'s). *)
Definition gw_closeR {St : Type} (rr : Z + Z) (_ : St) (m' : mem) (a0' : word) : Prop :=
  match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end /\ errno_cellA m'.

Lemma gw_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** [((ret != -1) - 1) | s2] as the code computes it (sltiu, addw, or): s2 if close returned 0, else -1
    (GzC2W/PGzCloseW's [cw_or_val], in the form the ASan stepper leaves). *)
Lemma gw_or_val : forall rv rr,
  wz (Z.lor (bv_swrap 32 (Z.b2z (gw_rc rr mod 18446744073709551616 <? 18446744073709551615) + -1)
               mod 18446744073709551616)
            (bv_unsigned (gzw rv))) = gzw (gw_val rv rr).
Proof.
  intros rv [v|v]; cbn [gw_rc gw_val].
  - change (bv_swrap 32 (Z.b2z (0 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 0.
    rewrite Z.lor_0_l. apply Z_to_bv_bv_unsigned.
  - change (bv_swrap 32 (Z.b2z (-1 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 18446744073709551615.
    pose proof (bv_unsigned_in_range 64 (gzw rv)) as R. unfold bv_modulus in R. cbn in R.
    rewrite gw_lor_ones by lia. unfold gzw, Z_ERRNO. change ((-1) mod 2 ^ 64) with 18446744073709551615. reflexivity.
Qed.

Section GzCloseW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
Hypothesis Hpc : pc_of FGzclose_w = 0x9b4ac.
Hypothesis Hpc_z : pc_of FGz_zero = 0x99320.
Hypothesis Hpc_c : pc_of FGz_comp = 0x9a984.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_c : cpc_of CClose = 0xc7168.
Hypothesis Hcpc_d : cpc_of CDeflateEnd = 0x9bff0.
Hypothesis Hstk_z : 32 + stack_of FGz_zero <= stack_of FGzclose_w.
Hypothesis Hstk_c : 32 + stack_of FGz_comp <= stack_of FGzclose_w.
Hypothesis Hstk_e : 32 + stack_of FGz_error <= stack_of FGzclose_w.
Hypothesis Hstk_d : 32 + cstack_of CDeflateEnd <= stack_of FGzclose_w.
Hypothesis Hstk_f : 32 + cstack_of CFree <= stack_of FGzclose_w.
Hypothesis Hstk_cl : 32 + cstack_of CClose <= stack_of FGzclose_w.
Hypothesis Hstk_rt : 32 + RT_STACK <= stack_of FGzclose_w.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzclose_rB and PGzlookOkB take the same law). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The callees' budgets within gzclose_w's: each fake-frame depth at most gzclose_w's, the live chunks of gz_zero,
    gz_comp and gz_error added up, gz_error's credit and gz_init's part nonnegative. *)
Hypothesis Hfk_z : (fk_of FGz_zero <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_c : (fk_of FGz_comp <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_d : (cfk_of CDeflateEnd <= fk_of FGzclose_w)%nat.
Hypothesis Hlv : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The write side's credit (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hcomp : gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HDEND : dend_cspecA gops addr zrd dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of cfk_of.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis HCLOSE : close_wr_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of wr_ok.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9; PGzclose_rB takes the same two). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of client cfk_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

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

(** ** Inside gzclose_w's frame *)

(** gzclose_w's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world (at
    the entry: [c], [s], [m], [Σ0]) framed below gzclose_w's frame, the runtime's invariant, and the live set's
    bookkeeping since the entry ([O0]). *)
Definition gwI (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 O : list (ptr * Z)) (Σ : rts RT)
    (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gwI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x627000 <= lo ->
  gwI sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo Hec Hseg.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite gw_sp32 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply live_keep_refl|].
  apply (errno_munch m m1 _ Hec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I].
Qed.

(** After a callee's return at gzclose_w's frame; the callee's client writes [Xc] lie within errno's cell. *)
Lemma gwI_call : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc
         (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & _)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HXc HART' Hmi' Hst' Efr' Esp' Hlk' Hlo Hec'.
  laws.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ Xc ERRNO_IV Hf' ltac:(rewrite gw_sp32 by lia; lia)
                                               HXc))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk')| exact Hec'].
Qed.

(** What the gz layer owns, up to a permutation. *)
Lemma gwI_perm : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> Permutation O O' -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ st m1 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & Hec)
         HP.
  laws.
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|].
  split; [exact Hf|]. split; [exact Hmi1|]. split; [exact HART|]. split; [exact Hst|].
  split.
  { rewrite Forall_forall in Hl |- *. intros x Hx. apply Hl.
    eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx]. }
  split; [exact Hcl|]. split; [exact Hcf|].
  split; [rewrite <- (Permutation_length HP); exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|].
  split; [exact (live_keep_perm_r _ _ _ _ _ _ HP Hlk)| exact Hec].
Qed.

Lemma gwI_eqO : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  O = O' -> gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using. intros. subst. assumption. Qed.

Lemma gwI_envA : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (bv_unsigned sp + -32)) tp lo.
Proof using.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  exact (conj He (conj Htp (conj Hl (conj Hcl (conj Hcf Hbd))))).
Qed.

(** A callee's [call_ok] at gzclose_w's frame. *)
Lemma gwI_call_ok : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> lo + 32 + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  call_ok RT Σ m1 (wz (bv_unsigned sp + -32)) lo.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & Hst & _ & _ & _ & _ & _ & Esp & _) H0 H1 H2 H3.
  laws. pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  unfold RT_STACK in H1. unfold call_ok.
  rewrite gw_sp32 by lia.
  split; [exact Hst|]. split; [rewrite Esp; exact H0|]. split; [unfold RT_STACK; lia|]. split; [lia|].
  replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact H3.
Qed.

(** The state block: addressable, below the stack, a live chunk. *)
Lemma gwI_self : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1 (p : ptr),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> In (p, GZ_STATE_SIZE) O ->
  acc bsegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
  /\ In (addr p, GZ_STATE_SIZE) (rt_live RT Σ).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 p (_ & _ & _ & HART & _ & Hl & _) Hin.
  rewrite Forall_forall in Hl. pose proof (Hl _ Hin) as HinL. cbn [fst snd] in HinL.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART HinL) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART HinL) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe. split; [exact Hacc|]. split; [exact Hp0|]. split; [lia| exact HinL].
Qed.

(** gzclose_w's world, its frame across a callee, from the callee's post. *)
Lemma gw_ret : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (rao s0o s1o s2o : word)
    (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  split; [exact (gwI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
    [exact Hf| rewrite Es; lia| apply HXf; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia].
Qed.

(** At a callee's entry [pcc] from gzclose_w's frame (return address [rac]): the state block in s0, s1 [s1v], s2
    [s2v], the arguments [Pa] of a0..a2; what the gz layer owns [O]; the budget so far [Bud]; the head [hd] and
    what else the rest needs of memory [Pm]. *)
Definition gw_atX (rac pcc : Z) (Pa : word -> word -> word -> Prop) (s1v s2v : word) (A : Z)
    (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ Pa a0 a1 a2 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_w (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gw_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom bsegs)
    /\ Pa0 a0 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_w's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gw_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom bsegs)
    /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps bsegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_w's frame, as [gw_atR]. *)
Lemma gw_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post bsegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
    c st m1 lo Xc K O' R r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -32))) lo m1 (ms_mem ms) ->
  gw_atR rac s1v s2v A O0 (O' r) K sp gp tp lo c s m m1 Σ0 Σ' st' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 (R r st')
    ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros T rac s1v s2v A O0 O O' Xc K sp gp tp lo c s st st' m m1 Σ0 Σ Σ' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 R
         r ms Erac Hlo HI FR Efr Esp Hlk HXc HXf HE Hpost Haft.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
  destruct (gw_ret sp tp lo c s m Σ0 O0 O (O' r) Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR Henv2 Hfr2 HXc HXf HART2 Hmi2
              Hstk2 Efr Esp Hlk Hlo (HE m2 b0 Hfr2 HR)) as (HI2 & FR2).
  unfold gw_atR. exists m2, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2.
  rewrite Erac. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact FR2|]. split; [exact Hkp2| exact HR].
Qed.

(** A callee's return as a point inside gzclose_w, the head kept. *)
Lemma gw_RtoP : forall (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells bsegs m1 A hd ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  gw_atP rac (fun _ => True) s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    hd Pm ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros rac s1v s2v A O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P Bud hd Pm
         ms HK Hkb Hhd HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & _).
  unfold gw_atP. exists m2, (wz rac), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [reflexivity|]. split; [exact I|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact HB|].
  split; [exact FR|]. split; [|exact (HPm m2 Hk)].
  apply (rw_cells_agree bsegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** A point inside gzclose_w, what the gz layer owns restated, the budget and the memory facts weakened. *)
Lemma gw_atP_conv : forall pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (Bud Bud' : Prop) hd (Pm Pm' : mem -> Prop) ms,
  O = O' -> (Bud -> Bud') -> (forall m1, Pm m1 -> Pm' m1) ->
  gw_atP pc Pa0 s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  gw_atP pc Pa0 s1v s2v A O0 O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud' hd Pm' ms.
Proof using.
  intros pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Bud' hd Pm
         Pm' ms EO HB HP
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & H1 & H2 & H3 &
          H4 & H5 & H6 & H7).
  subst O'. exists m1, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (HB H4)|].
  split; [exact H5|]. split; [exact H6| exact (HP m1 H7)].
Qed.

(** The path (a NUL-terminated string in a kept region) at a later memory. *)
Lemma gw_path_keeps : forall (m1 m2 : mem) (K : list (Z * Z)) (P : Z) (path : list Z),
  GzContracts.cstr bsegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps bsegs K m1 m2 ->
  GzContracts.cstr bsegs m2 P path.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree bsegs m1 m2 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The head as gz_error leaves it for gzclose_w: x.have [h], the error [e], no message. *)
Definition gw_hde (g : G) (h e nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
    (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1.

Lemma gw_hde_size : forall g h e nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. intros. unfold gw_hde. apply gz_head_size. Qed.

Lemma gw_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof using.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma gw_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof using. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

(** ** gzclose_w's post *)

(** The statement's result relation at [file]. *)
Definition gw_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gw_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gzclose_w's post, as [call_contract_Ar] states it, for the entry handle [f] at cost [CT] since the entry's
    [Σ0] (the refund of a result with no handle is 0). *)
Definition gw_Q (f : option G) (file CT : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) : option G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (gw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CT + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned f) (owned (fst r)).

(** The epilogue at 0x8b15c: ra, s0..s2 back, the frame popped, the return. *)
Lemma gw_exit : forall (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gwI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gw_R file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x9b67c) fc None m1 (seg_rom bsegs)).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 32) with 32 in Hsfr. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 6 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL: Z_STREAM_ERROR, nothing touched. *)
Lemma gwA_wexit : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned None) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks None file s m a0 ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hlaws client cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "#1-/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g000dS10g007;S11g007^S12g001`S13Q!s%1g002jS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g008<Q!tt$2ES1<!tk$!tc&=O1S1>Q1;O2Q11Q12Q!tg%?O1S1@!sc&hS1A!sD'6!s^%BO1S1CpB1000S1Dp,2Clp,2StQ!v<$9Jp,2RTO1g00:eS1E!sB$p,3ptr!sR&4addrp,3envp,7cl_livep,9cl_frames!sh$f0f3f2f4g00<H!sf+DSp,2ISp,7dblocksp,7i!s0%g00=iS1Fg00>K!sW3O3S1GO1S1HO6S1IfTfRf1O@g00?hg00AKS1J!tx1!t8+!t}'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tm5Q1HfWf3f5fMOCg00BhS1Kg00CCS1LQ!tL~!tL$f4f6fXQ1HOBg000JS1MQ1;fNg00DbS1NQ1:fXO2O3g00EHS1Of7!x1$G4S1Pf5g00GPS1Qg00GmS1R!sU&p,8stack_ofg00HWS1SO1O2O2g00J:S1Tf:!sl$KRS1U!xD%6f:!t3$LmS1V!s9%7f;f[f8O5g00NLS1WQ1Jg00OeS1Xf8f]f\f[fZfVfUfLfKfJfIfHfGfFfEfDfCf;f:f<f9f^g00QSS1YQ1AQ!x[%ZQ10Q1Hg00R3S1[O4S1\f:OHg00SXS1]!t&+YfXfW!t0$TfSfRfQfPfOfNfM!t@8BfAf@f?f>f=g001BS1^!~X'<Q!|t&!s+/!s5/!s//!~v$_O1!s$,S1`!s/'a!s,%b!sE1cf<OSO3!}5%!s+;f0Q!yi~!yi+6f8fZ!yi$Q!yd%QQ!y_%[O2O3Q1Of:O1Q1Pf8Q1QQ!yK%[!yK0Q!yF'Q1Tf=O1Q!y<'9f=O3Q!y7':f>f^f;O5f:Q!#3W];f>f=f?Q1If_f]f<O@Q1K!s]%!x;$@Q1If`f^f=O7Q1K!uK&^!uK%g00U8O2S1dO3Q!}o$VZS1eg00W;S1f!t^%Q10O2S1gQ1gg003OS1hQ1f!zC$!s?$iQ1Y!s4%!u'&g00W[S1j!se+f0O3!|A$X8S1k!s=14S1lg00XUS1m!uH%=O2O3i202pnpB0120Q1I!tm'Z4S1nQ1i!v0,f?O1Q!sa'<O2S1o!sS$Q1n!tt%g00ZMS1pO2S1q!v^/f?!tb$ZlS1r!se+!}}$\MS1sg00\gS1tQ1iQ1o!~\$]GS1uQ!s9$!tO1O2!s<$gQ1IO2S1vO2!s$,Q!~Y$Q1Xf=fbfaf`f_!}T$!}D7@f?fAf>fcQ1\f?OHQ1]!sZ+^!~6[Q1cfAOSO3f0!y-&Af@fBQ1Ifbf`f?!y-/aQ!xy&Q1e!uF$gQ1h!ux$l!w'+@O2S1wO3!wc1Q!w^3B!w^-?O2S1x!sN,!wN1!sP$r!sP+O3Q1s!w+%Q1xO2Q!w:6B!w:%!w/2!u<'b!u<FAO2!u9DCO1Q1w!u,;C!u,-@!u,2w!u,9C!u,4!y4,Afffefdfc!xZ$!xJ7DfCfEfBfgQ1\fC!y4%!sZ'!y<\Q1cfE!y4%!v\&d!v\FDO2S1y!v_DF!xr-CO2S1z!vk;F!vk-C!vk2z!vk9F!vk6!u&?E!x`FGO1Q1y!ts;G!ts-D!ts2y!ts9G!ts2!x^,Efjfifhfg!x+$!wt7HfGfIfFfkQ1\fG!x^%!sZ'!xf\Q1cfI!x^'!vJ<GO2S1{!vMDJO1Q1{!vM;J!vM-G!vM2{!vM9J!vM4!tC5K!yk-HO2S1|!tO;K!tO-H!tO2|!tO9K!tO0!wt,Ifnfmflfk!wB$!w27LfKfMfJfoQ1\fK!wt%!sZ'!w|\Q1cfM!wt'!u~2M!u~-J!uT%!u{7N!u{-K!u{2m!s=,!v+8N!v+2!t-7O!t--L!t-9L!t-;O!t--!w2,Mfrfqfpfo!vX$!vH7PfOfQfNfsQ1\fO!w2%!sZ'!w:\Q1cfQ!w2-!u]1Q!u]-N!u]9O!u];R!u]-p,5Hlawsg00]^!#FM3!#D#35!tM$p,6clientO8!#A>$_@!sa83envO5S1}!sL%`e!sL@~!sL%bF!tR@O5S20!sP%cm!ss:4S21!sI%eO!uJKO7S22!s[%g6!s[CO6S23!sS%hX!uK?24!sL%j9!sL<!tO+6S25!sT%kb!sQ&!sK$!sE&3S26!sE%mJ!sE97!sE%o3!sE9!wr%10[!sE99!sE%2D!vMB!xi'6S2:g013l!uPD!sZ,7S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2G!}K,Rfwfvfuft!|s$!|c7UfTfVfSfxQ1\fT!}K%!sZ's!}U[Q1cfV!}K'}Q2GQ1KQ1~Q2F!ti,Vf{fzfyfx!t7$!t#7YfXfZfWf|Q1\fX!ti%!sZ'!tq\Q1cfZ!ti'!t`%KQ20Q2E!ti,Zp+01@f~f}f|!t:$!t&7]f\f^f[p+01AQ1\f\!to$!s`/!tz\Q1cf^!tr&!ti&KQ21Q2D!tr,^p+01Dp+01Cp+01B!tV$!tC$!t37af`fbf_p+01EQ1\f`!t{+!si3!u7`Q1cfb!u/'!t~%KQ22Q2C!u/,bp+01Hp+01Gp+01F!tb$!tI-!t97efdfffcp+01IQ1\fd!u5+!so7!uIhQ1cff!uA'!u8%KQ23Q2B!uA,fp+01Lp+01Kp+01J!tn$!tU,!t98ifhfjfgp+01MQ1\fh!uA+!so7!uUtQ1cfj!uM'!uD%KQ24Q2A!uM,jp+01Pp+01Op+01Np+01M!ta,!t98mflfnfkp+01QQ1\fl!uM+!so7!ua~foQ1cfn!uY'!uP%KQ25Q2@!uY,np+01Tp+01Sp+01Rp+01Qp!tm0!tE@qfpfrfop+01UQ1\fp!ue+!s{7!uy~!uy1Q1cfr!uq'!uh%KQ26Q2?!uq,rp+01Xp+01Wp+01Vp+01Up!ty0!tQLuftfvfsp+01YQ1\ft!u}+!t/7!v9~!v9=Q1cfv!v1'!v$%KQ27Q2>!v1,vp+01\p+01[p+01Zp+01Yp!u,0!t]Q!tI$zfwp+01]Q1\fx!v7+!t57!vK~!vKIQ1cfz!vC'!v:%KQ28Q2=!vC,zp+01`p+01_p+01^p+0!uH%!u9,!tiQ!tI$~f{p+01aQ1\f|!vC+!t57!vW~!vWUQ1cf~!vO'!vF%KQ29Q2<!vO,~p+01dp+01cp+01bp+01ap!uE0!tuU!tR,!ta$@p+01eQ!st%A!v^+!tD7!vr~!vrUQ!tl%C!va'!vX%KQ2:Q2;!va+p!u]'hp+01gp+01fp+01ep!uK0!t{U!tX,!tg$!xQ$i!vd&E!vd+!tD7!vx~!vxU!vd&G!vd':Q2;fap!w@0JQ!s3%jp!uH'GfvO8g015VS2HQ!sv%JO2f{!#oK&p!v6'!t>$k!sq$O!#N2$172S2I!s[&!tb$I!#p\$p+01lO2S2JO4Q1KQ1PQ1Qg018LS2K!s|+HO2g019jS2LO2!sd$!#WF%Pg01;KS2!#?M$g01;hS2NO2Q2J!sH'Q2MQ2JQ1^Q17O1S2O!sr$=HS2PO2Q1MQ10g01>jS2QQ2JQ!sF&?JS2RO3!#[_1p!vA'np+01m!u3$!ub+!x`,!x8U!wm,!u@$!vE$o!yo&K!yo+!tD7!wf$ip!z5~!z5N!yo&!#]Z&!x`+!zN$K!x`,nO2!x]-Q!xX-KO2Q!xS'L!x1-!s6$Q!xI$!sl+oO2S2S!xV0S!x-$Q!xI,Q2Q!s<,!x?-!tI6L!tI-M!tI2M!tI120O2S2T!tI0T!tI8T!tI1!y`0Mp+022p+021!sz$!uJ$p!xG0!wwU!wT,!wc$Np+023!y`&O!y`'!tD8!yt~!ytU!y`&!#`0'!ws3N!ws-O!ws2P!ws23O2S2U!ws0U!ws8U!ws3!s{-Q!s{24O2S2V!s{0V!s{8V!s{/!xn0Qp+026p+025!sx$!tz$p!wU0!w,U!vb,!vq$Rp+027!xn&S!xn+!tD6!y&~!y&V!xn&U!xn,!wM%S!wM26!wo0!s>,7O2S2W!wW8W!wW1!sa48O2S2X!sa8X!sa,!x80Up+02!sc$9!sh$!tP$!vw0!vOV!v+,!v;$Vp+02;!x8&W!x8+!tD7!xL~!xLU!x8&Y!x8/!w3,:O2!w07!sF+;!sF+RO3g01?h!s?&<!x&,R!sU,<O2S2YO2g01@[S2ZQ2Yg01A7Q1:!$0t$f>!#:4+]!tn&!sc'=!#:4,2R!u8$!t3+!sK+>!t'$A`S2[Q!$5J%!$?4$2\!s6$9O1S2]O2S2^O2Q10!sf%!v2$f0O2Q2Zf0!st,?!#:-'g01B=S2_!uz$Cg01BVS2`!tx&`g01CSS2af1O1O3Q1FQ1BO1S2b!$09$1DjS2cQ1B!s%$!sg&EDS2d!sg&aQ2af2O1!vb$F\S2eQ1Bf0O2S2fO3i211bpB012!vB$!$6@$i221apB112!#:V2[p+02@!u5$!v0$!vZ$p!zE/!yuV!yR,!ya$\p+02A!{T&]!{T+!tD7<p+02;p!{r~!{rN!{T&_!{T-!y`$]!y`5AO2Q!y;4_!y;6BO2S2g!#5?&!y9'Q!y4+cQ!y/+!y#%Q!xz1Q!xu+d!xu+Q2f!#~-%!xa-!x\,!{j%g!tn5`!tn6C!#B3+!tk5d!tkLe!tkG!zG0_p+02D!tQ$!vF$!vt$p!y-0!x^U!x;,!x8$`p+02E!zG&a!zG+!tD7!z[~!z[U!zG&c!#Aw,!wv'D!z77c!xG6F!xG?g!xGLh!xGGg01G>!#Ce$,2AFp!wP'!uI$XO5!#=?'g01HbQ2LO2!#D>-bO2S2hO2!sJ$hQ2PO2O2g01JBS2i!#}S3!v8%2O2S2j!#}Y5!tF$O1O2S2kQ1vO2S2l!t%$g01JiS2mQ2jO1S2nQ2MQ2mQ2kO1S2oQ2mQ1vO1S2pO2S2qO2S2rg01KIS2sQ1p!w6$s!sL$Pg01KnS2tQ2jQ2ng005@S2uQ10Q2nO2Q2lQ2qg01LPS2v!sa$p!sg'0!#Qg$M6S2w!tK$!s%%Mg01MVS2xQ2kQ2oQ!ss&oO2Q1vQ2p!s7'!ti$yOBO<p+01CO4Q2rQ!vA&uQ1up,5lv_ofg01N9S2zO1!s8-O\S2{!v7%|!s=-Q?S2}!s=%~!s='!$FV%!#GB&MQ2m!sA+2zO1O1S30!s;0{!s;%1O2S32!s@0}!s@%3O2S34!s@/!t2$1S35O2S36Q!w+4Q2tQ2~Q34Q!vd7Q!v_1Q2xQ2|Q32!sSJ!uE0Q30!w$&30O2!uK0Q31!sA'1O2OB!uN0Q33!sC'3!sC01SO1Q35!sC'5O2O<p,3HlvO4S37Q36!w|%p,6cf!$Q4$1RbS38!ww$fk!wI2m!sN+Q38!vS%9!vh%!sQ-1S3:O2S3;!vh8!sh1Q39!tj'9!ug$!sn,Q3:!sA'!su$<O<p,5Hfk_dO4S3=Q3;!u2'!s\&2}!u+<!sH-O1S3>!sz&?!tq:!sU-Q3>!tU'>!tp6!te-eO4S3@Q3?!te3{!teD!zs&A!te&B!teB!x}$A!te'A!teAcO4S3CQ3B!te3z!teD!|o&D!te&E!teB!{#$D!te'D!teAzO4S3FQ3Eg01TIS3G!yq5H!#A/$!y1$S3IQ3G!~Z4J!sI'0O2S3KQ3G!#6:$3L!s?&2pO2S3M!sb%!uM1N!sb'DO2S3O!t,0!wW&P!sI'1O2S3Q!sl0!sI&R!sI'AO2S3S!sl0!z+&T!sI'3O2S3U!ts$!#8y323O!t3$VO1!u1'mQ3V!w]$!tE/!sz&W!sz'>O2S3X!tE/!};'Y!sI'5O2S3Z!tE+!#:],23O2O2S3[!tC0[!tC3!sx'\!sx'!x}$]g01TnS3^Q2\Q2]O2S3_Q2Z!sl$\O2S3`!sz']O2!s?'^!#=F&S3a!s/'b!sN'!s\$cg01UVS3dg01V2S3e!t,%f1O3pB0000i232HapB0123S3fQ3cQ3d!si'^!#>N/3S3gf1Q2ug01VVg01W<!t7'O2Q3`eS3hO1S3iQ3ap-!#7J&10g003fS3jg01W]S3kg01XIg01Y5S3l!#<$$Y^S3m!s1%ZGS3nQ3ng01ZfS3o!vK%pO2Q!sS$Q!sN$Q3nQ!sA$2!s6'oO2O3O3g01[EO2g004FS3qQ3kO1O3S3rg01\1S3s!s8$g01\QS3t!s`$!$gH$1\oS3uQ10O1f3!s;%Q!s62g01]MS3vQ10f!xW$wf3!sJ'O4O4O4f1!s`9!s65!sk$!{$$x!sk3O4g01]kS3y!s;$g01^IS3zg01^mS3{!s;'_XS3|g01`7S3}Q3}g01`WS3~g01a7S40Q!sQ&Q3|Q!sG$Q!sB%[S41!sB:b?S42!u_%bjS43!s1%cMS44!x8$^Q!$mh3!s%7<!$b0,!$bK-!s2%!#TH$45O1S46O1S47O1!s$GS48O2S49g01d0S4:!t`$!t6%=O1S4;!~P$4<!xr$dSS4=Q!sK&3Q!sC'>!vz$e:S4?O7g01eZS4@!v'7f5O6O7Q1FQ3}O1Q3z!sK7Q!vg9Q!vb'f>S4AQ10Q4>Q4<O3Q!ta,4O2S4BO4Q4?!t5-!sv?Q49!sf$!s['O8O8g01fa!sY,~O2S4Cg01gCf0f2!}_%h5S4Dg01hUS4EO2S4FQ1MQ!s9$i5f!{/$Q4EO3dg01iaQ10Q2Rf1O3O4S4Gi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#K0$9i2:4__p!sP%:!#33-!#a3+48f2O2f1O2f3!#<<$1Qf!s2$S4Hf!#<O%!sK%!$h:1127!s+$8!s+$9!s+$:!#UP%!#Ke'29O2S4I!#]{$2LQ4Ip+02:fFfZO6i2;7__arith!uQ$;i2<7__sat13!s7$<i2=!s7&2!s7$=!s='>6cstr10!s6$>i2?5cstr9!s5$?i2@!s5$8!s5$@i2A!s5$7!s5$Ai2B!s5$6!s5$Bi2C!s5$5!s5$Ci2D!s5$4!s5$Di2E!s5$!t^%Ei2F!s5$!t\%Fi2G!s5$1!s5$Gi2H!s5$!td%Hi2I4cstr!s4$Ii2J6Hfk_z!sD%Ji2K!s6$c!s6%Ki2L!s6$e!s6%Li2M!s6$d!s6%Mi2N4Hlv!s4%Ni2O4Hb!sB&Oi2P2R!s2%P!wv%!#ON%g01j@S4JQ1;!$i@$p+02IO2S4K!s9$!#VQ,d!sA$p+02Hp+02Gp+02Fp!#U=/!#TmT!#TJ+hp!#TO%2J!#VQ%fOHS4L!#VT%!tG7Ep!#Vm5f0p!#Vj~!#Vj8!#VQ%hOSO3i2Q2a0!|a$Q!#cD$j^S4MQ1J!$p{{!vh'2IQ1HO@Q1GQ1MQ1ZQ1HQ2eQ1Gf0O2O3S4N!t_%l;!tY3f1O4S4OQ1K!#@c$p+02K!#@p%M!s3$g01m\S4!}]$[Q!#fQ%<!s%14!#8v-QO1S4RO2S4S!#X{$!#dk&R1g!~j$R!yu&4Lg01o@S4Tg020ZS4Up!x_O!zv,JO!w|$!xj~!xj,OO!xl$!tK%Q1cO2S4V!xz&FQ1;O1S4W!y&$g0224S4XQ1JO1O7O3p+01^Q!y$~!y$&ip+02K!y$+!xk$Q!xR2N!xR/NQ!xM$!wv1!wq&4J!#:3$Q10!~t0hp+0!sd%L!t=$p+02Jp!ww0!wGT!|h-!w3$if0!~q&jOHQ4TQ!y8%!tD7!yL8!$yo%0!y5%!#by~!#by'!y5%nQ!y&%mQ!xz%lQ!xu-i2S4filepB012Sg023XS4YQ!$$0$kO1p+01`O2g0258S4Z!s?,O1Q4Y!${1]!w}'!w,/!$4A$!vl%J!w:$O@S4[p+01gO2Q4ZQ4[!tF&U!sk+i!uR$O3S4!wc$_!sO&\O1g026RQ3jQ1!$zs+!#u3/NO2S4]g0283S4^!%2{$4!sg$]O4Q3qQ1iO1S4`O3S4a!vi$!v$$8QS4bQ!s8&!s=%3g029m!#d~%o!sL$;NS4c!s8'!s=%3g02<j!s:%!wi%m!t[,PO2S4dQ3n!s%|p!#Gi0eO!#G|3f!s95g!s95hfQg02>JS4i!#hk%mQ1QQ4dQ2mQ4hO1S4jO2S4kO2!sF21!w''lO2S4mO2Q2s!#Cq&PQ10f0i2T1x!zK$T!s9%Q10g02?5Q1Pf1f0O2O1i2U1y!sJ$U!sP%S4!#5o+m!#Xt$!y'%2Q4kQ4mQ2v!#E&,!s%+Q!t@$!t;'!s19Q!yM'u!tW&SS4o!te+@6S4pQ1Q!th&4O2i2V1m!sc$Vi2W1!%%&$WQ4d!v=$uQ10Q4dO2Q4jQ4lg02@ZS4q!#cN0mQ2m!t];!#gM'mf0O1O2!uv'rQ4hQ4l!t0'!v}$sO<S4tOBO<Q!#k%9lO2O2S4u!#k%9o!#M?$v!#k%$4w!#]]&Q4uO1S4x!#j|%4vO1S4y!#[W$4zO2S4{!#fi84uQ4x!tr'xO2Q4wQ4z!#fzJ4vQ4y!sd'y!#jV+!#jK'LO4Q4{Q!#eS$!#cM$!#al$!#`3$3FQ3EQ3HQ3IQ3JQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ!#\;;<!v3%|!#Zv-4|!#V|$WQ3XQ3YQ!#[Y9<!w5%}!sa0}!sa%\Q3]Q3_Q3bQ3fQ3gQ3iQ3a!v&&!#Wb%Q!#WX%!#V6&wf1!#V++S4~Q!#U|%!#QYVQ43!s+$BQ!#U6J9!~w3!~}&50O2S51!#RA/!$&c%2S52!#Qi%S53!#RIIB!sn$AQ10Q52!tl&!{G$54O3!#R_'Q4CQ4GpB212!#M&$!#M?$6!|/$7!s+$8!ys'PQ2Mf0Q50!#P`$S5!#3c$Q1Qf2!t%$!#?\/!#PM%!#vv-fO2S56p+02Cf_O!#N3$;!s+$<!s+$=!s2->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$!u@%H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$OO4!%1o$!$/c&!#9U&4kO4Q2cQ3s!$,h$57Q57g02A?S58!sQ&1!%:Z'p+02QO2Q4jO2S59Q3jg02B]S5:g02D:S5;Q4hf0O2Q3qQ5:O1O3S5<O4i2X4junk!w-$X!#z2'!tZ'1p+01nQ59!tZ%!tR$Q!tM+2!tM0R!tM&Q5<O4!sv'!#Cs/np+02S!sR$!t~$p+02Pp!#Bd/!#B7T!#Al'!$7t$oQ2R!#Ct$20!#Ct-!tE7Op+02Np!#D:0!#Ha%2RO2S5!tD$!#JiKp!#D>]O!t[$4!#Cx$23!#Cx$22!#Cx-!$I-,!#Dd$0!wF0S!wF&!wq85!sQ0U!wq8!s\56!s\0V!s\5!xM/!#FC$!u,$!u:$!w=$Tp!w30!vZU!#GO+!vF$3!xM,4!xM/!tE7!xa8Q!xB%!#IsKp!xV^!xB%8!xB&7!xB&6!xB2!w7/8!w70X!w7/!#>I925O2O2S5>!#>I828!#7d$?!#>I$5@!#>I'5>O1S5A!#>I%5?O1S5B!#>I$5CO2S5D!#>I85>Q5!#vf&5AO2Q5@Q5C!#>IJ5?Q5B!sd'B!#>I5UO4Q5D!#>I~+02E!v3%E!#=f-5E!#>IGE!w5%F!sa0F!#>IB!#>F3vQ10!#:a$G!#>;'!#=|N4_O2S5HO3S5Ig02EW!#<W%4BQ!#<L,!#<J@!wk$!$C^$Mf!sy'JQ1Qf!#=>$O3!#<5$!#</-oO2S5KO!#bo$!#<$~!#<$E!u3+!tm,YO2S5L!uA$Q1QQ5L!u?&!#V~%!|k/ZO2S5M!sF$!zK$!}9';f0Q3jQ5:Q!#;z$3!#;z-O4i2Y1z!v^$Yf1Q2MQ5M!vX&Nf0O6!sn,:Q5N!so02!so1!ta6[O2S5O!ta+!#8;'<p+029f0!#6t%Yf7!tG$O!tG&Pf1O6!sT,;!#3O$5PO4g02F>!sk'!vG0\O2!sd&Q!tc'Q4hf4!s3+3jQ1pQ4e!s/@qQ1p!uD$!s$$S5Rf!$0_$pQ4hO2O:!v+,<Q5Qg02GdS5SQ5:!t5+!s4$g02HAQ5Rf4!vA0!vC';g02IaS5!}6$]g02KDS5UQ12Q46O1S5Vg02KlS5WQ5V!#F}6<Q4QO1S5X!#Fj-YO1S5Zg02LOS5[Q5VQ5ZO2O3S5!#{O$1;!yu$;f0!#>O&!v\-^O2S5]!v_&!s3$_!$<+&!uv$;!sZ6]!w8&O2S5`O!$Mh$;Q5`Q5`O3eg02MBS5ag02MjS5b!ua'NVS5c!uN$:Q5\O3S5dO3S5eg02OAS5f!sN$!u4$\O3O6!s|'eQ5`Q1;eO3g02PfS5g!#==+!t\$_!u=$!sd$!x}$p+02!sD$Wp!#AJ5p!#;iC!#;F+>p+02;!#==+<OHS5h!#==%!tE7[p+02Zp+02Yp!tT+!#==%!#=cAp!tzX!#=e2!#==$@!#==%?!#==%>!#==&Q5WQ1?!#h~,!#{W7!#N$7!s>-5Y!z</i!#N;4j!s95kQ5[Q1?Q5k!zX%lg02RKS5mQ5b!td$>Q2\!sJ$>Q1^Q!si$2O3!sA7i!sA'\O4S5n!uD$5O1S5oQ4Tg02S7S5p!yQ$!s+?g02Sd!#hl$5qQ2eQ1;!v`%2Q5qO4!s8,QO2S5r!s;2YO2S5s!sv'!sf-I!sf&S5t!sV/]O2S5u!tT1!s\-M!tD4UO2S5v!sQ6E!sQ&O4S5w!sX/!}w$x!ue7!sd-O!tm+y!s;,WO2S5z!sT6G!sT+{!t8/[O2S5|!t2<K!uC4SO2!sN6C!u@-}O4O4Q4W!wz=!s_-P!t/4XO2S5~!sQ6H!t2+!s:,\O2S60!t+<L!t+4TO2S61!sQ6D!t++O4S62!s?%Q5_!ue,!t2:N!vw'63!s['=O2S64!sR6F!sR+5!tc/ZO2S66!t0<J!s\+7!s;,RO2S68!sT6B!sT+9!$1i&S6:p+02@!#r5&^!~m4bO1S6;O1S6<!~H+2S6=p!#4$6O7Q2uQ1AQ1@O1S6>!tJ$@Q5lO2S6?!#9:$6>g02TQS6@Q1JQ4VO2Q6?O3dQ2uQ4Dg02USS6AO2S6B!$+a&2V3S6CQ5lO1Q6A!sR&1AQ1fg02W3S6DQ10O2S6EO1S6FQ2eQ6EQ1YQ!s?$Q5nQ5oO4O2S6G!tR&Fg02W_S6H!s{&GO3dg02XPS6IQ!%x;%2Z2S6Jg02[:S6KQ4T!zu=!s+$69Q68!yk%66Q67!x6/^O2S6L!sO'3!s?,VO2S6MQ65!z|1`O2S6NQ62O4S6O!|AB!#4f&5sQ5tO4Q5uQ5wO4S6P!sw%f!v:$Q!s]1yQ64Q!~P$5|Q5}O4S6RO4O4p+02AQ!xN%@!xN&?!#Og,2i2Z1tpB012ZQ5aQ!#>8$^Q5dO3Q5_f0O5Q!#=S$5hQ!yt'!yE:!#:G9!#:>4!#|b-!s8+!%|0$6S!#9}2!s$3S6T!#:5%6TO2O3S6Ug02\AS6Vg02\mS6W!#9w5!s~$!#::+1^Q14O1!sF,!#bD$!sF%!#CL$47O1S6XQ!#B{$6X!t:%YO4S6ZQ5oQ4TQ!||;<Q!|l1[!vM'g02]YS6\!vU%2aQ2MQ5^Q2mQ4gO1S6]O2S6^O1g02^]S6_p+02_O1O3S6`!w{,S6aQ2uQ!}F+6UO2S6b!}F'Q!}A%6=O2Q6bO3dQ!}1'Q6CQ6U!}+/!|l5!uS$!|l%c!|l'Q6H!s^&c!|g%`5S6d!~N$!tb%!uF$g02a_S6eQ1:Q5_Q!#De'6YO3O3S6fQ4eg02bDS6gQ4e!#Ep+_O2S6hO2Q6`Q1DQ6J!~h%cAS6iQ1DO2S6j!to$iQ1Dg02cjS6k!}3'!|\-!|/'!#F{+6h!#GJ$6lO2O2Q!{y0!tv$6=!sS&5oO2S6mO3!|7'O5f0O4!#p6&Q6JQ6KQ6aO2S6ng02dSS6o!#Jz%>Q5^!#N$,eg02f=S6pQ1BQ4ef6O3O2!sF/Q!sA'g02f\S6q!sO,S6r!sT<Q!sO'Q6rO3S6s!sPGsO3O3O2S6t!#LG/!wW$uQ4gQ6tQ6f!wL$!#MR%A!#M/$2eQ5:Q6t!vW$!#Mj%eO2S6vg02g:S6wQ6f!z~$]Q4^!}u$S6xO2S6yQ6^g02haS6z!w]$f!wW,5^!|X$S6{O2S6|!s?&6yO2Q!sS5!y7$!#=0$!}5$2Q6|g02i?S6}!yx$V!yr$g02jeS6~!t''O6g02lOS7!#[L$!x}&O1S71Q6{!u%&2MQ4_!s}&S72g02llS73Q10Q72Q6{g02mHS74!uU$!sO$3O4O6!t&$mkS75Q5]Q6xQ4_Q4g!#\>%6xO2O5O5O<g02oKS76Q6nO1O;g030lS77Q3s!v{%6uO2!s3+4sg032IS78!sF,lf0Q2mg033df0O1O1S79Q4lO5g035E!z6&@!#OF/`!#SX&7:f1f3!sQ$6iS7;!$@Z&RQ7:!#_d%MQ7:!#`h$2^O2O2O1f!$A%'R!s|0a!s|+<!sb,<!sb/S7=eQ7=g038CS7!#UD&B!#54%!sr/b!sr+?Q6]O2O1S7@g039mS7Ap+02cO1fgg03;JS7Bg03;fS7C!sw+7?f3Q4g!{R=!s/3f:!{R'O2S7Dg03=MS7EQ!t;+O1f5!{Z57D!{Z-7EQ7DO1O2O:O7Q2HQ1JQ!#7f$BQ!u3$>iS7F!sy/O3O2g03@FS7G!u2&C!u}0c!u}+Hf4!uGQ;!uG/I!tD&dO1f6!u=6I!|A%vQ7BO;!#XX$!u1&C!wc&7H!wN&Q!u9+d!u9%Q7Hg03AjS7J!tr%!sD,3O4Q!{1-7Jf5!sG,e!uv%!{B-Q!{=-!u|/e!u|&f0Q!{A&Q!xb$CIS7K!}[$6!#_,$4l!}4$S7LeQ7LQ4i!zd,!sv/g!vt+M!uK$S7NO2S7O!sT,7M!#4&$7P!$+l5!$%]&PQ4n!sV$R!~3&2RO2S7QQ7NQ7P!$+=82M!$+=D!sJ$Q!$+=&Q!$+8&Q4pQ2M!$+3+!sT$V!s+$WS7RQ7!u,$!sZ%7MO2S7SQ6]Q6XQ!$+&M4rQ4gQ6X!#4U&XO2O<S7T!$'g'!~~+!t0$U!~E'M!#wt$7V!~H$S7W!#wC$!sG0l!~f-Xg03DcS7YQ7UQ7W!sO0!t]/lO1S7ZO2S7[!sb$g03ELS7\!s]$UQ2up-0Q7UO2Q1M!s1%Q7UO3eO3!w}A7VQ7[!wi`!w8+7SQ4jQ7ZQ4tOBQ2^!s%$!x~%!v%$]!#fz&^Q2^O3eS7^O<O6f5O4Q7X!#p9:D!vF%_!#p99GO1O2S7`!#p9$7a!#p9'7_O1S7b!{Y$mQ7`O1S7c!#p9$7dO2S7e!#p987_Q7b!yT'bO2Q7aQ7d!#p9J7`Q7c!sd'c!#p95dO4Q7e!#p9~+02T!v3%f!#oV-7f!#p9GT!w5%g!sa0gO1S7h!#p<<!$U\%!#p?2!#p5,!$/J:0!$/aU4Q!#3i'iQ4=Q5I!#pH'!$[X83O6S7jO7S7k!$/+H!s~%!#qt$5I!t@&!#L<%7l!$/+N!$Xo'!#35&5J!$/,%7m!#7:-f1!#7/%n!#6n%o!$/<5!$XW&!#7k/3>O2S7p!se&q!#3d+Q7pfF!$/U~!$/ULi2[3HB!$VJ$[O4Q7OQ4J!#nN%1p!uJ,!#::-iO2S7r!uM&s!#:=%t!$<9'!$iX%!$=E$i!si9h!#:}'u!sf&vQ2mQ4eO1S7wO2S7x!#4I%y!sg,7u!wH&zQ1!#Hq%7{O2S7|!vt%!#6L@xQ7|!#6LcvQ7z!skduQ7u!#47&uO2S7}!#;K%7TOBQ7wQ7{!#;VReQ7{!sy'{!#;V$~!#88'7]!#;_%!#;\$v!#7/%RQ7zO2S80!#>|F7QQ7v!wK&!sI-6XO1S8!xc$!v3g!v$%81!v$$O<f0O4Q80!#=k0sO2S8!#I2's!#=k$83!yE%84!#=k$!sG0!#=k,85Q7YQ82Q84!sJ07ZO2S86!}T&\!sH$2!#=Q%82!#=Q'!s=$!#=QE83Q86!v1dsQ7s!xC'sO2!#=Y4!#=<%7O4Q85!#=<:F!uo%7!#=<9IO1O2S88!#=<$89!#=<'87O1S8:!}2$mQ88O1S8;!#=<$8<O2S8=!#=<887Q8!%%M&8:O2Q89Q8<!#=<J88Q8;!sd';!#=<5fO4Q8=!#=<~+02V!v3%>!#<Y-8>!#=<GV!w5%?!sa0?O1S8@!#=<~!#=<07j!$D:Bg03F2S8Ag03FYS8BQ!#=U+\O2S8CQ1:O3S8D!#<A&7S8E!$E?I!#Vu$l!sv&7{O2S8F!$FE$!sv,!#=9Pf1!%<`$!}}'G!}q'o!t-$!$|C2!#='0!%Le+3@O2S8HO2Q8Hfs!#<p~!#<pL!s+$[i2\4dHa!#<w$\O4Q7ye!ys$BQ!#df$iO1O2g03G<S8I!s7'6!u}'v!}6$!sU$!#RZ'!#{[$2!#=%'S8JeQ8JQ!#[]$2MQ7rQ!#[~%]O2O2Q7tQ74Q7r!s9&3O4Q7!$'=$0Q7t!sX&6xO2O3O1Q1F!$Zt$8KQ1A!s1&Lg03H[S8!#>-3kO2S8N!#R`$6]O2S8O!u$6lO1O1S8PO2O1S8QQ8Ng03J?S8RQ2eQ!#]%%S8S!s4&2RO2!tU$0!t]&0O1Q8KO5S8Tf3f2g03KZS8U!u9&8OQ2MQ8N!sl&V!&C`%!$4c&8OQ8QO2S8W!sM&2RO2O3S8XQ1KQ3d!s+&3dO2S8YO2S8ZO2f1Q8UQ8XQ8ZQ6z!sp,!zS%MQ8V!{f&[!s{'MQ6x!#=:$2S8\Q7!#8i/f!|=%!{c$ZS8]!tc$Vf1O6!w|&8\Q8[Q74!u=%Q7{!#`V$Q8UQ3dQ8YQ7B!s2&3dQ7BQ7BO4O4S8^!%%8$3L5S8_Q8N!t#$WQ8TO4eO7g03MOS8`!uz%!sE$T!$@p%!#CC6lO2S8a!#CF$8b!x>&c!x>6m!x>%d!x>%eO2S8f!#<Q$!s~+8bQ6XO2Q8e!zd+g!#<JAf!sa,81O2S8h!sK/8eO1S8i!#?xd8cQ8h!skdbQ8!#Qi&8b!{c$!#@m&Q8eQ8i!sB'iO!%Zs&!s=$O3e!#=|/f3O4Q8g!#CL+!wY2mO2S8j!wY&k!wY&l!#Co'2MQ8k!#gE&8m!#CwI8l!s_&!#Cgf8kQ8k!ud'k!v$0O<f5O4Q8m!#Co/!uU/n!#JM&8nO2S8o!yV&8n!#D+%p!yQ&q!#D+%!sG/!#D+-rQ7YQ8oQ8q!sJ0!#D+$s!#D++oQ8o!#D+&o!#D++oQ8o!#D+FpQ8s!vNdnQ8n!vN'n!#D+=<O4Q8r!#D+:K!uo%t!#D+9N!#@w$u!#D+%v!#D++tO1S8wQ!#D+%uO1S8x!#D+%yO2S8z!#D+9tQ8w!u,'wO2Q8vQ8y!#D+KuQ8!$c^&8x!#D+5kO4Q8z!#D+ZG!#4O13:!#4O${O2S8!$bg/8!$bg%!#D^I\!ve%!$bo/8}!#D^G\!wg%~!sa0~O1!#D[]g03Nm!#Zsk5I!#Zh1!#D&D5IQ54!$c>%!%5q'7Q7j!$LqB!s+$!#C|%g03OQS9!#Z?&5JQ5J!#90'5J!~7$f0O!%4<%!#C}0g03OkS91!#D#+FO2S92O!%1?$!#Cx5i2]!%3%$!$Ma$]!s+$!#D0~!#D03!s+$\i2^4dHl!#D6$^Q!uu+8b!#96$!#4b%b!#5-$8aO2O2Q91O2S93eQ93eg03PH!$wR28bQ8aO4Q4`O3S94!sf&!sS$QeQ!s7,S95eQ95g03S>S96!sm4kQ8j!sm+7p!$Cp&MQ8l!#>4+n!|c$98Q8jQ8Tf1fNg03T`S99Q97Q8k!#oi$Q7{f0Q4FO7O:Q4bQ!su&!#r1%MQ2aQ8lO1Q98!%Dp$3V?S9:!#t0%N!s'$!#rU%8n!#v}&9;!tT,!%Ey$9<fNO6Q!$y6&2N!t-&NQ9;Q9<!t%&WaS9=!sH&Op+02L!yz$K!#9j$9>Q2MQ9>!#<D$9?!#3E+!#zi$9@Q5KQ8Tf3fCO:!$O_$!t5&OQ2aQ9?O1Q9@!$&j$LQ9>O4!sE&P!#yL430!#;1%!#ty23!$0M$3Q1DQ!$J]-Mp+032!sG$!se$!ur$p+02kp+02jp+02ap+02`p!$IfM!$IE+Qp!w0%!$J]&OOH!$8wA!$7_'61!$?j1dO2S9A!s;2lO2S9B!s\-0!$=\$9C!sL-30O2S9D!t04N!ss2hO2S9E!$92,~!$B|&9F!su/2O2S9G!u,9!ss+b!$?7&9H!s;,jO2S9I!tQ-6!sJ&J!tV/nO2S9K!t}4L!t}2fO2S9L!sG-M!t}+M!$D{Nc!tx+N!s;,kO2S9O!v&-|!t'&!sI,oO2S9P!s}35x!tu2gO2S9Q!sG-z!sp&O4S9!#NY$!$Sh531O2S9S!|R&TO2S9U!$E'Ca!u@+VQ!$Dx-5s!s=&W!tg/mO2S9X!u64u!sR&Y!sP,eO2S9Z!sJ-v!sJ&[!$DZ'9!{F$SQ!$:=$RQ4Wf0!$=aS!%N#79!#3,$]O1!s$AS9^!$=a%9^O2O3S9_Q6VQ!$=W7!st$!$=W+7{!sA&7{!$=M,2O!$=E%2O!sv%`O4S9a!$=E%!ug'!$GC5<Q6;O1S9!'2o+2S9c!v6'Q6\f0!#4i%9TQ2mQ4fO1S9!~>$eO1!#WX%!%U;$9f!$=@,9gQ!$=@-9!y1$hO!$=@1[O2Q9h!$=@29_!$=@@!uN$O4O2S9!#Mc%!$=@$!s^$9i!su$!$=;-f0!$;;%9U!$=3+9`O3O3S9jQ4eQ!$=-$8NO2Q9f!$<y%!$<i,Q!$<d'!s+;9[Q9Z!|[%9XQ9Y!#41-!vq$!sg'9V!zi,iO2S9lQ9W!}b033O2S9mQ9R!~uD!#6a%S9nQ9BQ9CO4Q9DQ!#5W+!}a62!#Mv&9oO2!}[29HQ64Q9JO4Q9KQ!#4G$!$>t$T!$>t&[Q!$>i&S!$>i:9gO2S9pQ6oQ1Jf0Q9Tf<Q4f!$2KCfI!$2@'9qQ9j!yo$f=Q2!$2>29qO!$2>%6wQ9j!zZ$SQ4!&Ec%9rO2S9sQ9e!$<G%9j!u},9!&>z$S9tO2S9u!s?&9s!$<t'!sS/!vR$Q9UO!&0=$O2Q9uQ6}!y\$V!yV$Q6~!sy'O6!#[#&;Q71Q9t!te&!#_]$!sf%S9v!#Z{%9vQ9tQ74!u/$!sE$!$<S%Q75Q9SQ9rQ4_Q4f!#M7%9r!$<N&Q76Q9pO1O;f@!#SG+9T!#D^'9T!$:A/9weQ9wQ7>Q1Jf1!~$'oQ9!#ZH$9x!#_v+f?Q7BQ7C!sP%9of=!w|HJ!w|,yQ!$9Z'lO1O1f>!x'6yO!$9Z/9yO!$9Z2f1Q9xQ8PO3O2Q7GQ1Jf2!{&03!{&+zf>!tsHK!ts,{!#]H+f?!tn6{O!$936f2!vZ'z!vZ&Q8dO3Q9zQ7J!tS%!#^G+!$8w4?!sG,n!$8wJ35!$8w6Q!$8r$!sK+6!#Ds&4l!y]$S9|eQ9|!$8|:37!vZ+}!u?$S9~O2S:0!sT,9}!|2%:1O2!#\,I9~Q:1!#XUb9}!tI$!{W%}O2S:2Q9dQ2O!#{hRfQ2O!sn&!}-$<S:3!$8@3!t0%4!|D'}!#\M$:5!#\M$:6!#\M$!sG0!#\M,:7Q7YQ:4Q:6!sJ07ZO2S:8!#\M':4Q:4!#\M%:4!#\M'!s=$!#\ME:5Q:8!vvi:!#\E<5O4Q:7!#\E%7g!#\-9WO1O2S:9!#\-$:!$Gw%7h!yw$mQ:9O1S:!#y+%:<O2S:!#y+97g!s\$!#{3$hO2Q::Q:!#y+K:9Q:!#y+&:!#y+524O4Q:!#y+~p!$D=%2S:!#y+/:!#y+Hd!yW%!#y+/:?!#[L_!#y%:!$6$_!~b%@O3S:A!#wpV!$5q-7n!su&B!$5gKNO2S:C!#4Y$:D!$5g,:C!$5g~!$5gN!s+$[O4Q:0!$5`C39O2S:E!uF&F!#6y$:G!$5`N38!#7a&:H!sf&IQ7wO2S:J!#4d%K!s_,:H!w9&L!#tE$:M!v]%!#3v@JQ:M!#3vb:IQ:L!skdH!u8$!~E%HO2S:N!#8[%:3!$5P'!$4g;:I!#ov':LO2S:O!#:gI:I!vZ&!t_/OO1S:P!#o~d!uJ%!u?%:P!u?$!$4g%:O!#::/:FO2S:Q!x;&:F!#::%!%~O$S:!&`,%!sG0!#::-TQ7YQ:QQ:S!sJ0!#::$U!#::+QQ:Q!#::&Q!#::+QQ:Q!#::FRQ:U!v1dFQ:F!xU'F!$4gA:T!#:B%8?!#:B9Y!#7=$V!#:B%W!xt%8@Q!#:B%VO1S:X!#:B%YO2S:Z!#oB9?!s\$!#n\$@O2Q:WQ:Y!#:BKVQ:!$Q&&:X!#:B56O4Q:Z!#:B~+02!&BL$:!&/4/:[O1S:\!#:EEf!yb%]!sd0]!#:Ew!$34P:AQ!$3%`!$2p':B!$2pPPO2S:^O2Q:!'7W$!#9|~!#9|R!s+$\O4Q:K!$2k/3!$23$8I!s2'!$2f&:IQ!$'L3!sG$!$2f/:_eQ:_!$2f+:EQ!#R/$9dO2O2Q:GQ74Q:E!s9&!$2f/:G!sX&9r!$2f%8KQ8LQ!$2Q33;O2S:`!#L5$!#:w$a!tk65!tk'S:bQ:`Q!$2I'9rO2S:cQ8S!$2A8:df3f2Q!$2<':a!tg$`!s_&e!$2<1:aQ:bO2S:f!sM&!$4v$S:gQ!$1~+!s3$!$1~+:a!$1~':e!#<_%h!se&2MQ9r!$1~&:i!$1~+8]!t:$e!$1k,:iQ:h!vq$`!s[&!$1k%^O4O4Q8_Q:`!s[$fQ:dO4eO7Q8!s7%!v1$:dO4Q!#r'4!w2/<O2S:!$+m%:kQ:!#rC':lp+02\f;!u,$k!wO&m!wF,!$zE$:nQ:jQ:df0f>Q99Q:lQ:k!#Q3$Q7{f?!#rF,!sx&Q6!s{$aQ:mO1Q:nO3O3Q!#r>']f<!#p%5=!#R4&!#WN%:o!tV,7!tV%pf>!#rM-]Q6\f<Q:oQ:p!t0%=Q1Jf=p+02[Q7qQ2MQ7q!uL&q!st,!&B<$:rQ7pQ:df2f>!#r7,f=!u-$qO1Q:r!#^5$[Q7qO4Q6\f>!u-6?O2S:s!u1/!t8,!%`K$!#r43\p+03!sG$@!sh$p+03>p+03!#De$p!#rH/np+02mp+02!vz$!#rW+ip+02hp+02gp!#r\/`!v;%!#r4'^!#r4C9NQ9m!#m-0!}X%t!#bW,O!#bW$:u!sL/!ut$v!#c'3P!ss27O2S:w!sG-Q!#or&:x!sN/AO2S:y!#d$9k!tO&z!sV,9O2S:{!sJ-l!sJ&|!s|/=O2S:}!sv4X!ts25O2S:!%6b,!#f\%O4S;0!#qgE9G!tJ%;1!sy,:O2S;!%8i,9I!sy&!sI,>O2S;3!ss4K!tk26O2S;!#pB,9!#su$!tm%5!#fz28H!~M%;!s]$7!#qP:9D!u%&8!#qF/9E!s=&9!tP/<O2S;:!si4B!sR&;!sP,4O2S;<Q9n!#q5';!}K$bQ!#m}$a!#q5X!'{@1!sG2_O1S;>!~9$;?!s,%@O1!s$AS;A!#qJ%;AO2O3S;B!#qJ;!st$!%/{0!tA$C!sI&;C!#qR,!#qh$!s/$!s~%DO4S;E!#qR%!v+'!%/q4!#qJ/;F!vK'!#qJ-;6!#Oh$;G!#qB&39O1O3S;H!#qB,;I!#qB/;BO2S;J!#qB19cO2Q;J!#qB2;B!#qB@!u>$O!xS$K!#qB-!s^$;K!#qB<;7!#qB+;DO3O3S;L!#qB+:EO2Q;H!#qBWnQ;<!|@%;:Q;;!zv/@O2S;M!sO&;8!s?,8O2S;NQ;9!}G1!vI$OQ;5!~PE!#62$S;PQ:tQ:uO4Q:vQ!#5$+!#qB5A!#U#&;Q!#qB3:zQ64Q:|O4Q:}Q!#3z$!#qB$c!#t{&c!#qB'b!#qB:;IO2S;R!#qB';6f;Q4e!#jO:fX!#jD%;SQ;L!yd$f<!#jB4;S!#q7,;L!#3j&!%8H%;TO2S;UQ;G!#pb%;L!ur,;6!#AT$;VO2S;W!s?&;U!#q7'!sS/!#q7$;7O2!#Au%Q;WQ6}!yQ$V!yK$Q6~!sy'!#q71;V!te&!#F-$!tC%XO2S;Y!#BJ%;YQ;VQ74!#5v$!#BJ'!#q:$8HQ;TQ4_Q4e!#O/%;T!#q:-;RO1O;fO!#Tc+;6!#q:';6!#q:/;ZeQ;Z!#q:1;Q!}p$O1S;[!$?I+f>!#q:-;Qf<!wt?Y!wt'\!#q/'!$@6$!#v46;\!#q/0;\!#q/6;[Q8{!#q/;B!zo+]f=!th?Z!th'^!te&;!#rl8;^!#p|@;]!vD&!#A}+;O1O1O3!sA$J!tT%!s?,!#q04>!sG,<!#q0KD!#q0FE!#q0,7{O3S;_eQ;_!#q029!vQ'`!#7Q%aO2S;!&[+'MQ;`!z\&c!#p~K;aQ;c!#Yrb;`Q;`!{C'`O2S;d!#_>,!#p=1!sG%e!{G'`!#]%$;!$TR$S;g!#]%$!sG0!#]%,;hQ7YQ;eQ;g!sJ07ZO2S;i!#]%';eQ;e!#]%%;e!#]%'!s=$!#]%E;fQ;i!v5i;d!#p=?;h!$M\:!&uY$;jQ1uQ:[!#\w$;!&6T$Q2mQ;jO1S;lQ2MQ:\!#\w$;mO2S;n!#\w8;jQ;!&3%&;lO2Q;kQ;m!#\wK[!t4$!#\w$\!#\w5CO4Q;n!#\w~+03!&fJ$;o!#\9-;o!#p;F3!&eh$;p!sa0p!#p;~!#p;R8FO3S;q!#p0e!~c%r!#p0K]O2S;!#Pz$S;t!#p0,;s!#p0~!#p0W;b!#p0DHO2S;u!uF&v!#6'%w!#p0OG!#:>'x!sf&y!s-&z!#4W%{!s_,;!$e3$S;|!s-&}!#p0E;zQ;}!#3icyQ;!%#Gc;xQ;!$XO&;xO2S;~!#o}-!#p0A;y!#p0';|O2S<!$}qJ;y!vZ&!sI-7{O1S<!$a0e!uJ%!u?%<1!#9~%f0O4Q<!$}q0;vO2S<!#BN'v!#:,$<!$}q%<!$}q%!sG0!#:,,<5Q7YQ<2Q<4!sJ07ZO2S<!$}q+<2Q<!$}q&<!$}q+!s=$!#:,E<3Q<!$}qc;vQ;v!xU'v!#p0A<!$}q;e!uo%!$}q:hO1O2S<!$}q%<!$}q+<7O1S<!$}q&<8O1S<!$'k%<<O2S<!$'k9<7Q<!$}q&<:O2Q<9Q<!$'kK<8Q<!$'k&<!$'k6EO4Q<!$'k~p!#h?%2S<!$'k/<>O1S<?!#:YE!&1T$<@!sd0@!#pO~!#pOI;q!#pOj;!#iM$!#pOK_O2S<AO2Q<Ap+01S!#pO~!#pO[;{!#pO0@!#pO,@!#pO,;y!#nb5@O1O1S<B!#pR-<CeQ<C!#pR+;uQ!#QJ%w!#R2$wQ74Q;u!s9&!#pR/;w!sX&;T!#pRAJO2S<D!#KW$7wO2S<E!tn6C!#\<$O1S<FQ<D!#pR+;TO2S<GQ:c!#pR8<H!#pR0<EQ2MQ<D!s_&I!#pR1<EQ<FO2S<J!sM&!#rb$S<K!#pR,!s3$!#pR+<E!yd&MQ<I!#=%$<L!se&2MQ;T!#U[%S<M!#pR/<EQ<I!#pR,<MQ<LQ74!tl%Q!#pR5<D!s[$JQ<H!#pR'!u$$!s@$H!#pRCKO2S<!%$1$S<OQ<N!#pR&<Pp+02k!#pR$<O!wO&Q!wF,D!y6%RQ<NQ<H!#pR&<PQ<O!#PU$Q7{fN!#pR,!sx&!#pR'<QO1Q<R!#pR0l!#pR7L!#QV&!#Vf%<S!tV,E!tV%T!#pR0l!#pR$<SQ<T!#pR2j!t&0MO2S<U!ux&V!ud$V!ud&W!t4,F!t4%XQ<UQ<H!#pj7<WO1Q<X!#]]$jQ<V!#pj0:D!#UV3G!#UV%!#pU1kp+03Pp+03Op+03N!tt$p+03!}o$Hp!#pi/=p+03<p+03!#k_$p!#px&8p+037p+036p!#p}/o!v>%!#pU'm!#pUC;1Q;O!#k~1!}[$Y!#aj+;!$]Y%<Z!sL/NO2S<[!#b>2;3!ss2!|n$\!sG-4!#n`&<]!sN/PO2S<^!#c;8;!$a}$S<_!sV,HO2S<`!sJ-!$di$S<a!s|/LO2S<b!sv4:!ts2DO2S<c!sG-<!ts+d!#pUE:y!sv2IO2S<e!sG-{!sv&!sI,!zZ$f!sp4}!sp2EO2S<g!sG-!$g#&O4S<h!#f2;OO2S<i!{`&jO2S<k!#p_::!$ap%<l!#p_/:w!s=&m!t]/KO2S<n!si4t!sR&o!sP,CO2S<pQ;P!#p_'<qp+031Q;Fp+030!$bn[!#p_6!#pM$O1S<rO1!s$AS<s!#pO%<s!#8<$t!#pO;!st$!#pO/;>O1S<u!sI&<u!$b{-R!$b{&!%5~$<vO4S<w!#pO%!ut'!$b{5!uM/a!ts'xO1S<y!u,+2S<z!vU'!#pi-<jQ2m!'9[%S<{!#pn'?O1O3S<|!#pn,<}!#pn/<tO2S<~!#pn1;FO2Q<~!#pn2<t!#pn@!u]$O4O2S=0!#pn-!s^$=0!#pn<<k!#pn+<vO3S=1O3S=2!#pq,sO2Q<|!#pqV;PQ<p!|_%<nQ<o!{0/OO2S=!#zb&<l!s?,GO2S=4Q<m!}f1QO2S=5Q<h!~lD!#6N%S=6Q<YQ<ZO4Q<[Q!#5D+!}e,:^!}X%=7!#pg3<_Q64Q<aO4Q<bQ!#44$O4p+032!#tH&F!#pg&31!#pg:<}O2S=8!#pg'<jf;Q3o!#j/1fgO3O2S=9Q=2!yR$!#p\6=9!#p\,=2Q<jQ<{!#ot%=2!uJ,<j!%^-$=:O2S=;Q<k!sK6!#pA$<kO2!|;%2Q=;Q6}!x|$V!xv$Q6~!sq'!#pA1=!t5%iQ!$bR%!sf$S=<!#B6%=<Q=:Q74Q<i!sE&!#p>,!s:%4_Q3!'X5&4_!#p>-=8O1O;f^!#Tq+<j!#p>'<j!#p>/==eQ==!#p>1=7!}E,O1S=>!#H@+!#pC0=7f<!wP6h!wP%?!#p8+@O!#p89=?!#p80=?!#p86=>Q<B!#p8;Q!#\x&=@f=!t]6i!t]%A!tZ&A!#p,8=A!#p,@=@!v3/!#AZ+AO1O1O3Q=@!#p2$3o!s?-!#p26!sG+B!#p2KS!#p2FT!$b<-RO3S=BeQ=B!$b<;U!vU+C!#6|,=DO2S=E!sY,=C!{q&F!#pAK=DQ=F!#Z'b=C!tI$!{F$=CO2S=G!tu'Q2R!$bFQ3o!ti%O<S=H!#q#3!t,%I!|0&=C!#]x$=!$TX%=K!#]x$!sG0!#]x,=LQ7YQ=IQ=!sJ17ZO2S=M!#]x'=IQ=I!#]x%=I!#]x'!s=$!#]xE=JQ=M!vsi=G!#q#?=L!#]p932!ug%NQ1uQ<>!#]W$=O!#]W'=NO1S=!#3m$?!#]O$=QO2S=R!#]O8=NQ=P!xQ'PO2Q=OQ=Q!#]OK>!t4$!#]O$?!#]O5RO4Q=R!#]O~!}{&2S=S!#\i-=SO1S=T!#]OEBO2S=UO2S=!'Y4/=V!#q,~!#q,R7iO3S=W!$b7fRO2S=X!#q,KlO2S=Y!#4T%Z!#q,,=Y!#q,~!#q,W=E!#q,DWO2S=[!uF&\!#6t-]!#q2OV!#7a'^!sk/!#]}$S=`!#4g%a!sd,=^!wC&b!#[4$=c!#q7E=`Q=!$%1c=_Q=b!skd^!u8$!#30$!uR$d!#8[-=H!#q<D=_!#q<'=bO2S=e!#:lJ_!v_&!td/RO1S=f!#q<d!uO%!uD-=f!uD$!#qA%=e!#:G0\O2S=g!xE&=\!#:G%h!x^&i!#:G%!sG/!#:G-jQ7YQ=gQ=i!sJ0!#:G$k!#:G+gQ=g!#:G&g!#:G+gQ=g!#:GFhQ=k!v6d\Q=!$&+&=\!#qAA=j!#:O:4!uo%l!#qA837!|F%m!#:h%n!#:h+lO1S=o!|K$mQ=mO1S=p!#:p%qO2S=r!#:p9lQ=!#Hc&=oO2Q=nQ=q!#:pJ=mQ=!'9x&=p!#:p5TO4Q=r!#:p~!#df%2S=s!#://sO!$+qFDO2S=tO2S=u!sd0uO!#qA~!#qAH=W!#qAj=X!#qAPnO2S=vO2Q=vp+01b!#qA~!#qA[=a!#qA0!&|[$!#qA$F!#qA,=_Q!#oQ'<X!#q2-=weQ=w!#q2+=[Q!#R;%!#MM'2Q=]Q74Q=[!s>/!#q</=]Q=\!#q4?YO2S=x!#;F%y!#;F-zQ!#q<4I!#\g$O1S={Q=x!#q<+4_O2Q<G!#q98=|!#q90=zQ=y!#q-1=zQ={O2S=}!s4$x!#s>%S=~!#q-,!s3$!#q-+=z!#q-'=y!#<x$>0!se'XO2S>1!#p~/!tF$!#p~,>1Q>0!v`$x!$G--!#p~,=x!s[$}Q=|!#p~'!tx$!s@$|!#p~CZO2S>!#?D%>3Q>2!#p~&>4p+03:!#p~$>3!w>->5!w5,JO1O1S>6Q>2Q=|!#q'&>4Q>3!#QN$Q7{f]!#q',!s}&!#q''>5O1Q>6!#q'/3;!#q'7[!#RO&!#WS->7!t[,K!t[%8!#q0/3;!#q0$>7Q>8!#q0139!t/0\O2S>9!v&&:!un$:!un/!%W>+3L!t9%<Q>9Q=|!#q57>;O1Q><!#^'$9Q>:!#q50;tQ!#V^7M!#V^%1D!&}=$Q5TQ5=Q5U!#\S%2S>=O!&|8/5=!&{m&S>>Q!'fu,!v_$RQ>=!}A$>!#XS$!&lO$!sc%!t#$=O3e!#]{25=O2S>?!sa'6~!sn+6!&d~$Q5=Q=1O3S>@Q5f!sn$!#^A$!&{t'>@Q5=!&{t$!#sS-!#rt$`p+03_p+03^p+03]p+03Yp+03!sI$!#sl1Lp+03Kp+03!x>$!#s{+Gp+03Fp!#t$/?p+03<Q!#sS&3=!#sSC=6!#d^+RO2S>!%X&1!|1%!%X&,<Y!#dY$>!%X&/^O2S>!%X&3<[!sR&E!sP,VO2S>F!sJ-\!#qn&>G!sx/`O2S>!u48qQ<^!s~&I!sV,XO2S>J!sJ-`!sJ&KO4S>L!sO,!{N$M!sy4b!sU&!%V|+3TO2S>!%V|,<c!sJ&PO4S>Q!u'%R!#h%A=5!s[&S!t#,YO2S>T!t#-e!sJ&UO4S>!%M^+3]O2S>W!tz4f!sU&X!sP,UO2S>!#xO,<g!vu+ZO4S>[!#i?2<A!#dw$2O2S>\!u2:!#xh$S>]!#sn/=!#x^$S>^!ww/[O2S>_!tz4n!sR&`!sP,SO2S>a!sJ-!#l_$S>b!u#%c!#jV&AQ!#pP$@Q4Wf1!'%sM!s8;=O1S>dO!#se2>!']T4>f!#sx%>fO2O3S>gQ!'%Z-!%WR'1^Q!sd$!#sx/>dO1S>h!sI&>h!sD$<vO4S>i!#sb%!us%!yT;>SQ64Q>UO4Q>WQ>ZO4Q>\Q!v7/!$ek4!#t$/>j!vV5!&xI$!#sS'>gO2S>k!#sS1<zO2Q>k!#sS2>g!#sS@!uN$O4O2S>l!#sS-!s^$>l!su$!&w]%!#oN%!&wSC>bQ>a!#4;$>_Q>`!z&/_O2S>m!sO']!s?,WO2S>nQ>^O4S>!#sC/aO2S>pQ>[O4S>q!}kB!#5\%S>rQ6QQ>CO4Q>DQ!#4O+!#}U5!&f&'>s!|b%t!uD1I!x@$KO4Q>MQ>QO4S>u!x='BQ!wv%AQ4Wf!'Mv-!&/l%!#9E$f0O5!#;\'g03YAS>v!#;a%!'9_/!&w2,!'9W/>wO1S>x!#{9%>!$~{$>yO2S>zO!'9U54!+]H->{O2S>|!#<[+}!#<[6z!#<[$!%L\$;Q>|!#<['>|Q>|!#<[/>?!sV'!#<P%z!#<P,>v!#y[+>yO3O3S>~Q5f!s?$V!s9%!#<['~Q>|!#<[5<!xf$p!#<`4Zp!#<`&!$1N6!#<`@!$1b+@p+03=!#<[+>!#<['!yv;>r!xs$!ye-S?0Q>tQ!xyC!#5IE<!#5I9!s%->w!x{-?!#5H1O1S?2!s953!#5]%?3!yD$?4!#5]/!#5:'1^Q!sd$!'89,R!sA-1!sA&>yO4S?5!#5Z0!vK-!v+%!|F2!}$%>|O2S?6!|Q0!vS,!$'%5<Q<xO1S?!+7l'S?8O2S?9!v}5!#5p1?4O2S?:!#5p1>jO2Q?:!#5p2?4!#5p@!ud$O!sx$;!#5p-!s^$?;!#5pWPQ>!$7g%>MQ>NO4Q>HQ>L!#5E-bO2S?<!z<3>B!z<$S?=!z?'!$%QC!#7&%S?>!zz$`O4Q>mQ!#6Z+!#5a5!&sg'?!#{6$!tS0SQ6Q!#:x/!x3'CQ!wa%BQ4Wf3!#5[6~Q>|f0O5g03Yf!#Y}$!+[D%!~I%@f2Q>sp+01C!#^a:!'jT$?@!#^a9?O1O2S?A!#^a$?B!#^a'?@O1S?CQ!#^a$?AO1S?D!#^a$?EO2S?F!#^a8?@Q?!#w~&?CO2Q?BQ?E!#^aJ?AQ?!+N#&?D!#^a5\O4Q?F!#^a~!#OT%2S?G!#]{-?!,hK$!#^aBLO2S?HO2S?I!sd0IO!#^a=Q!#ds-3rQ!'ng6!+FJ?4!+FJ/4O2f4!+FG2!'oDf<Q!'nW1!+2M%2S?J!#_Y%Q!+C-]!'Y4,2O3S?K!t8$<!t$3!si@!s[&!t~$?JQ5HO!'oK+!'oMH!s+$9i2_4__x!'UB$_!wg01PQ2Mf3!'og$2!|?%1Qf1f2O2f4!s6%4HQ2Mf4!#K7%!+AJE_f0p+03S!#3Z'46O2Q2L!+A\,3RO2S?Lp!'k0&4O!+@'$!'[G~!'[GG;Q2_g03[F!{o/=O2S?M!,fd&!s8&Q??!uW%!&xy%1f7!#_-$2_!#ol&!#6T,bO2S?!$OB%?O!s_&!z+$PO2Q2ZQ?PQ?N!#56$QO1S?RQ3dQ?Qf1g004f!sx6!'$D'?!w/&f!sc$T!su&T!+j7%Q90g03\eQ?TO1!s3%^J!uS/?O2S?UQ!s_$!sE$_i!u`/!sE$V!sE$g03aJQ!s3&!s$%!#7P/?UO2S?WQ1uQ=S!#7'%XO2S?Y!#7-&WO1S?ZQ2MQ=T!#6~%[O2S?\!#6~9WQ?Z!#6@&ZO2Q?XQ?[!#naKS!t4$!#na$T!#6~5_O4Q?\!#6~~+03O!#3Z$!%Qg/?]!#6~GOO2S?^O2S?_!sd0_!#6~H!#6{9x!#6>E!&BC\!'}k'?`!sVB2Q8A!&B;/!#6l_!#7{$BQ:@!#7{$!#7k4!uK:!tvI!su+!#6zR!wU,!&D3&f1!}X$!',9%!$@:%f1Q2O!+QH&!~I&f!$;O%3!sV%3f4!#6~Df0Q2!+xM%fHO!,5S+49O2fF!+1@$!tz%!+$3~!+$3F3O1i2`4Hin'!vH$`Q?ReQ7BO4g03c2!#lf2?OQ?!$^N&Q?PO2e!#E0%!#R0$2f4O:!+=a,3<f2O3g03dPp!#PU&_p!#Ob/?p!%LO&=Q1If3p+01Ef6f5f@f0f!'ut0?MO2S?a!#EN9@!~A%b!#5I%c!#EN+aO1S?d!#EN&bO1S?e!#5N%fO2S?g!#5N9aQ?!+81&?dO2Q?cQ?f!#ENKbQ?!%8l&?e!#5N5]O4Q?g!#5N~!#lz%2S?h!#4h/h!#5NGM!#;M$i!sa0i!#5KE!#}-2!+4vD!+3AK!#3f&!&O|&!#5?'!~kIS?j!tr&55!~P+4l!#BS$!~'5S?k!'uz,47O2p+03Tp+021!#}%~!#}%M!,X1&KOBg03f?S?l!|xI!+Hh$!#oX%f3O<f0Q!sb%bp!#[3&!sX,!sg$B!sv$!sb,!t%%f4O<!-Ei'!sM+Af5!sO$NQ1:Q?S!vX%!td$@O7!sU$!,{Q%!sW+!s'+Cf5p+03cg03giS?m!+5]%HQ1Jf5!#7?%!#3h+?f5!#|T$2I!sG$!t1$Q?S!,>V%!-5X:!tX%!-9#C!tm$O1Q?U!-159!sG+!&lt%?Y!#~0%3sQ1qO1S?nQ?V!sE+!#~I%K!#C^0oQ?!-FS$g03iOS?p!+N<&4addrQ?UQ?U!w=%O6Q1Of5O1!#D$&!s$1!+1,-!wz%!u8$d!vn$p!xJ'!#v/+!tQ$Sp+03Rp+03Qp!#`\CCp!ww'Dp+03A!#`H+B!+1,$!#YlA^Q>!#o3$Q>mQ>!$i@/cO2S?q!sO&?>!#i#&!sI/eO2S?r!#YZ9!#vR%?sQ>WQ>XO4S?tQ>pQ>V!#Z@FF!sd&uQ64Q>EO4Q?<Q?=!#Z@=d!#Ip%O2!$gI:!#\O%S?vQ?6!#\R/!#ZN&F!#ZN%EQ4Wf!+2_1!|`,!w1$Cf7!|`,!tV/!'Ih&!|r%!xU$B!|r4E!sn+!s'$Ff8p+03fQ!|m18!|m4Bf8!|m/!s\$!'N5/3f!tM'!}#ECO2S?w!}&GEO1Q=!}&?EO1!#M5-BO2S?!-KG&sQ=V!#>b9!+2&$!-7P$!}F&?nQ?xQ!sc+!}W3!t$$yQ?!$1B%!}R3=UQ=!}R08!}R=!wW0F!w\+!s'$Gf!xv$g!wW29!wW4Cf9!wW/!s\$D!wW0g!wWB=t!wHGFO1Q?w!wH>F!wH1!xJ$!-Iu&!#C7'!-M>8p!$8<'!wP4zQ!sk+!wP3!t0${Q?{!wP9?wQ?w!wP/9!wP9!#5z/!{s$ip+03h!vY$p+03fp!#6#&ap!$+~&Wp+03Vp+03Up!#66C!$,'+Hp!~:$!#5z'F!#5zG`Q>_!#5z$?qQ?>!#5W-gO2S?!'yd3!#6Q%S?}!#6T&!sZ/iO2S?~!#4P9T!s`%@0Q>pQ>SO4S@1Q?rQ?t!#63F!%fO%@2Q64Q>r!tD/fO2S@!$m>&?uQ>DQ>E!tg,!#4v5h!#6NDJ!t>&4Q?6Q>I!t>/dO2S@5!t>'v!#lC&!#6i+J!#6i%IQ4Wf:!#6i2!}O,!#tT+!s'$If!vc%!}O2<!}O4Ff<!}O/<!sh$!uW0j!#6$LGO2S@6!}^GIO1!s_/FO2S@7!}m>I!}m1!sV$8!}m2@7!}m<I!}m8@8Q!sk+!}m3!t0$9Q@9!}m9@7Q@7!}m/<!}m;!wA'=!wA4G!-eO$!wA'=!x5$!wA0k!wAMH!#DDHJO1Q@6!w/>J!w/1!x@$:!w/36!w/<J!w/9:Q!sk+!w/3!t0$;Q@;!w/:6Q@6!w//=!w/7!#5t/!{q$mp+03l!vc$p+03jp!#5y&!tu$\p+03[p!#~N/!#60@!#~S+Lp!}E$!#5t'J!#5tG]Q>!%yv%?|Q?}!~b/kO2S@<!#3<3!#6K$S@=!#6N&!sZ/mO2S@>!#3v9W!s`&?Q?rQ?sO4S@@Q?~Q@1!#5tF!%v0%@AQ64Q?!%{R/jO2S@!$=g&@2Q?<Q>r!#5t3=ZO!#5b<!%1R%@CQ?6Q?v!t+/hO2S@!$>G&@!#EK$I!#5b-N!#5b%MQ4Wf>!#5b0!|t&?!|t4Jf@!|t/@!x;$Q2MQ=v!|jKKO2S@E!|mGM!#5,0JO2S@F!||>M!||1!sV$G!||3F!||%?h!|f5GQ!sU+!|f3!sr$HQ@H!|f:FQ@F!|f/@!|f9!vj0KfA!vj/!$IG$!#4`/o!#4`A?H!veGNO1Q@E!vV>N!vV1!wg$I!vV3E!#4T;N!#4T8IQ@I!vl:!t0$JQ@J!vl:EQ@E!vl/A!vl5!#4R/Lp+041p+040!vU$p+03np!#4W&ip!$Ia9!#4f@!#R]+Pp!|5$!#4R'N!#4RF?>Q?q!#4R$@<Q@=!}R/oO2S@!&wx3!#5%%S@L!#5+&!sZ-41O2S@M!~f:!$C>%@NQ?~Q@0O4S@OQ@>Q@@!#4RE?!%<_$S@PQ64Q@2!tx/nO2S@!&wT&@AQ@3Q?u!#CH>40!#CHDH!t>&RQ?6Q@!#70/lO2S@S!t>'CQ@5Q?v!#4d-R!#4d%QQ4WfB!#4d1!|k-MfC!|k/D!x@$!tw02!|kC^!|kGQ!#4R0NO2S@T!|z>Q!|z1!sV$U!|z3T!|z<Q!|z9UQ!sk+!|z3!t0$VQ@V!|z:TQ@T!|z/D!|z7!ve'E!{u$!ve03!#B4LP!#B4HRO1!wC$!vb<R!vb1OO2S@W!vb+?!'ra93R!vZ9WQ!sc+!vZ3!t$$XQ@X!vZ9?^Q?^!vZ/E!vZ3!#4T/Pp+045p+044!vW$!zC$p!#4Y&mp!#`34!$Ai6!#4h1!#Q7+!u$$Q!#4T+R!#4TG}Q?!''Q$Q@KQ@!$:X-43O2S@Y!#343!#5'$S@Z!#5-&!sZ/5O2S@[!#3n9!+Ar$S@\Q@>Q@?O4S@]Q@MQ@O!#4TE@!$Ra%@^Q64Q@A!tD/2O2S@!$RP&@PQ@BQ@2!#4T?4!#4TC@!$V,%@`Q?6Q@!$Y[-40O2S@!$S>&@RQ@DQ@4!#4T-V!#4T%UQ4WfF!#B:2!|Y$G!wj$!tc05!|YMSO2S@b!|\GU!#4O0RO2S@c!|k>U!|k1!sV$d!#4O2c!#4O;U!|s9dQ!sk+!|s$?LQ?L!#4@9cQ@c!|d/H!|d5!v<BT!#3oHVO1Q@b!v&>V!v&1!w;$e!v&3b!v&<V!v&9eQ@e!#3w9!t0$fQ@f!v9:bQ@b!v9/I!v91!#3u/Tp+049p+048p+047p+046!#3z&41p!#^-4!u'$!#41@!#O8+!t2$U!#3u+V!#3uF@=Q@!&;~%@YQ@!%Wz-47O2S@g!#3;3!#4L$S@h!#4O&!sZ/9O2S@i!}w9?!%T\$S@jQ@MQ@NO4S@kQ@[Q@]!#3uF!#]m&lQ64Q@P!tD/6O2S@!$XC&@^Q@QQ@A!#3u?8!#3uD!#P7&nQ?6Q@R!t>/4O2S@o!t>'`Q@SQ@C!#3u-Z!#3u%YQ4WfJ!#AK2!|8?VO2S@p!|;GYO1Q@p!|;>Y!|;1!t$$q!|;3p!|;<Y!|;9qQ!sk+!|;3!t0$rQ@r!|;:pQ@p!|;/L!|;3!u^8Z!#6-0WO2S@s!um>Z!um1!sV$t!um3s!um<Z!um9tQ!sk+!um3!t0$uQ@u!um:sQ@s!um/M!um/!#3$/Xp+04=p+04<p+04!z&$:!#3,'5p!#[:4!#jD6!#3<1!#Mf+!~u$Y!#3$+Z!#3$GLQ@!&QB%@gQ@h!{n/;O2S@!&US3!#3W%S@w!#3Z&!sZ/=O2S@!+fC9@>!s`&y!~u$\O4S@zQ@iQ@k!#3$F!&VR$S@{Q64Q@!$kI-4:O2S@!#ki&@lQ@_Q@P!#3$?<!#3$DS!t>&}Q?6Q@!$e]-48O2S@!#lM&@nQ@aQ@R!#3$-^!#3$%]Q4WfN!#3$2!{l5\!{l1YO2!{i>]!{i1ZO2SA0!{i2!ss-!sF$1!{x<]!{x8A0Q!sz+!{x3!sw$2QA2!{x9A1QA1!{x/P!{x1!uL:^!uL1[O2SA3!uL=!sF$4!uL<^!uL93Q!sz+!uL3!sw$5QA5!uL:4QA4!uL/Q!uL,!~D0\p+04Ap+04@p+04?p+04>!~I+9p!#Y+4!#fl6!~X2!#KV+`p!ym$!~D+^!~DHZQ@!$'1$Q@vQ@!+q,-4?O2SA!+kN3!~s&SA7!~v'!sZ/AO2SA8!|F:!#dS%A9!~9$jO4SA:Q@xQ@z!~DG!#g_%A;!~D$l!tD/>O2SA!#h9&@{Q@m!~e$!~D>@!~DE!$`t%A=!~D$n!t>/<O2SA!#hu&@}Q@o!~e$!~D,b!~D&aQ4WfR!~D6!{K4`!{K1]!~F+!{H6^O2SA?!{H<a!{H8!t'-!sf$@QA@!{W:!sF$AQAA!{W:?QA?!{W/T!{W/!u%9_O2SAB!u%<b!u%C!sf$CQAC!u%:!sF$DQAD!u%:BQAB!u%/U!u%'!}X0`p+04Ep+04Dp+04Cp+04B!}]+=p!#V03!#cr7!}l2!#I9+d!wd$!}X,b!}XHhQ@!%$H$QA6QA!+pp-4CO2SAE!zx4!$6:%AF!~2'!sZ/EO2SA!']{9@!%,t%AH!}M$yO4SAIQA8QA:!}XG!#de%AJ!}X$!+|G-4BO2SA!#e?&A;Q@|!}y$!}X>D!}XEo!t>&L!}X$!#t'-4@O2SA!#e{&A=Q@~!}y$!}X,f!}X&eQ4WfV!}X3!{$6!'jr$!z}9d!z}CbO2SANQAN!z}:!sF$OQAO!z}9!tU-!sP$PQAP!{4/X!{4,!tK6cO2SAQQAQ!tK:!sF$RQAR!tKD!sP$SQAS!tK/Y!tK%!|W0dp+04Ip+04Hp+04Gp+04Fp!|\'Ap!#Rj4!#_u5!|k3!#Fh+h!x$%!|W+f!|WHwQ@!%}|$QAEQA!'fx-4GO2SAT!yw4!}-%SAU!}1'!sZ/IO2SAV!zY:i!s`&W!|L$9O4SAXQAGQAI!|WG!#Sq%AYQ64QA!&iK-4FO2SA!'c9&AJQA<!|x$!|W>H!|WE!#TO%A[Q?6QA!#p0-4DO2SA!%4{&ALQA>!|x$!|W,j!|W&iQ4WfZ!|W3!zJ3eO2SA]QA]!zJ:fO2SA^QA^!zJD!sP$_QA_!zJ/\!zJ'!t%6gO2SA`QA`!t%D!sP$aQAa!t%/!#G4%!{K-hp+04Mp+04Lp+04Kp+04Jp!{P'Ep!#O54!#[K6!{_1!#Co,l!vt%!{K+j!{KGA7QA!'n:$QATQAU!x9/KO2SA!&1}3!{z&SAc!{}'!sZ/MO2SAd!yM:!'m$$SAe!{@$HO4SAfQAVQAX!{KFA!#P<%Ag!{K$!'p7-4JO2SAh!uI'YQAK!{l$!{K>L!{KDA!#Pr%Ai!{K$!#k#/HO2SAj!t>'[QAM!{l$!{K,n!{K&mQ4Wf^!{K5!z$1iO2SAkQAk!z$DjO2SAlQAl!z$/`!z$%!s_@kO2SAmQAm!s_/aO1!z_0lp+04Qp+04Pp+04Op+04Np!zd'Ip!#KP4!#W&6!zs1!#@v+!#7@$m!z_,n!z_HFQA!'#L$QAbQAc!wM/OO2SA!&5n3!{6&SAo!{9'SAp!s]/QO2SAq!xd:!,3c%AVQAWO4SArQAdQAf!z_G!#LW&s!z_$!'km-4NO2SA!%0e&AgQAZ!{$$!z_>P!z_E!#M5&u!z_$[!t>/LO2SA!#Yg&AiQA\!{$$!z_+42!z_%41Q4Wfb!z_2!y^>mO2SAwQA!$H:/dO1!%8D/op+04Tp+04Sp+04Rp!ym'!#5S+!#GQ+!#R?6!ym7!#=x+3p+040!y^+41OHSAx!wa=!u{%JQA!'pS%AtQAg!vL/RO2SA!'2k&AsQAh!x,$SAz!sL/T!wO<!%MV$SA{QAvQAi!s[/PO2SA!#\>&AuQAj!wp$SA!,C,FA!'2G%A~!yh$eO4QAqQAr!yM>S!yME!'1&%B0!yM$cO4QAnQAp!y2%SB!w%$5!y5&4Q4Wfe!%;JA!'0:7!&?$:!s;745O1SB!%;A,SB3!s3/!-7h,!s$9SB5!%;k%B5O2O3SB6g03k!s'$!%JN6B!,9N,!%;o1!tH$!sA'2QB2O1SB7!%I]/!s+%!t~/O1SB8Q5[QB7QB8!tP%9O4SB:!%<V%!vt'4DQ1;g03lTSB;Q1:!%XO&SB<!x;&1!00f1!'~F4`!uz;=O2SB>!sn6!%<o,B?O2SB@n010!s#$20000SBA!x[5!%=$1B6O2SBBO!%=$0?9O2QBB!%=$2B6!%=$@!v6$O4O2SBCO!%=$,!s^$BCO3dg03mAQ!%=#LAUQA!$R+$!{4$!%K>-4!,MJ+B0!#9;&!sF/!++~2A~QAd!|}0!}`E!#3a%64!#3a$AyQ!#3C+!}]6T!}];A{!}L$iO4QA|Q!#3+$!#7X$6f0!yZ&Wff!%=23U!yq%Q!yl+>vO3!&@B%?9Q5cQB7Q1:QB9O3!s?/6mO3!x{-101QBAg03ncQB<Q?8QB=QB?Q5o!{A$!-gi&B=O2!s1'?O2O9O4g040!$ID%!$m7%o!#8Y0!#8J1!#8h1!#8YY!#8^$fep!#?E%!t9%!#@L,!,[x$4LQ>|p!#@W/!#Pv1!#Zc1!#HG?!#dh$\fafqQ8Ug0427Q!0B%~ocks!#;4,feQ>|OCSBDQ1K!s%$Pg043[Q4SO1SBEQ1[!%3E$1[!-Al%SBF!#LP&ZQ1HQ1HO3SBGQ1OfeO1O2SBHO!%n;';Q>|g0448Q1kQ!0?5%\O3SBIO1SBJO3!0?R$p-0Q1j!sG0K!0<q~!0<q&p+042ffQ2RQBKOBQ3dn10112T00021012R00!%Ru/BIO2SBL!s7$!uU&f0O!,en0BLO2QBJg045WQBIO1O6Q7BO4Q8UQBFQBH!%FK:o!v}%M!#[-842!v|%NQ1vO2SB!&9p+BMO1SB!&/S$mQBNO1SBQ!%#{$BRO2SBS!%#{8BMQB!&9x&BPO2QBOQBR!%#{JBNQBQ!sd'QO2!%#{23OO4SBTQBS!%#~~+04!%I[$BUO1SBV!%#F+BU!s>%W!%$+B4?!w>%XO1SBY!sg-X!sg%Z!%$2&^Q2\Q4RO2Q!-jB'!s4$!-jB$4S!$~6&SB[!s/%!-iZ%!-j&$4R!-j&+!yF$3!-iy/!se,pB1!sC$!%%I2f4Q3hO1QB[!%%M3!%G4%!,x5+!%7UTg04!+ee%B!s+$CQ12Q4QO1O3SB\O2Q4=!'vn%>{O2SB]O!+SBFB]Q8AQB\!%&9&!+S2;!#4%$QBE!t,$Q2ZQ>{!#3w%f!+PG$;i2a!-^G%!sZ%a!s+$!%%f/i2b!sI&!t'%b!sO-!%D_~!%D_-BFe!~H$!#5h&!|1$ZQ1HO2f!'GC%Q1KQ!#6o,QBEQBI!ul%BI!ul&!#6b+BKQ1HO3!#6_'O2O2eg047V!#7n35ep+03fQ!},qBVQ!|T2BYQ!{},!%113?jQ!%-l0iO2p!#;b%2c!%-l~!%-lLOg!#WS%Ax!#Gy3Q4EQB>Q!#FW2p!#FT5O3eOBi2c4Hec!-h2$ci2d4_H1!~B%d!%=k$n20!sq%1012!sz&i2e1H!sK$ei2f3_H9!s3$f!sX=!sS'g3_H!%?3$g!sSEh3_H!%3y$h!sS+1!sS;i3_H!%4T$i!sSEj3_H5!s3$j!sSEk3_H!%P}$k!sSEl3_H!#<B$l!sSEm3_H!#F5$m!sSEn3_H!wn%n!sSEo3_H!s3%o!sSEp2_!x<%p!sR'1!sR62!sR$q2H!zc%qi2r5HART!+`0$rOBi2s3sf!{A%sO!{[%si2t2m!sI%ti2u3Hs!-on$ui2v2W!{>%vi2w2MU!s2$wi2x3dS!|;%xi2y9diet_hull!s9$yi2z3dHd!s3$zi2{3dH!s@%{i2|3dH!#60$|i2}3zhT!s3$}i2~3zhS!s3$~i304zhL!~%$30i312C!}3$31i323Hmi!s3$2i332H!u;$33OBi342m!u{$3!#7E$u!u0%!u&%!t{%!tn%!tg%!t`%!tY%!tR&354zhS!sj%5i364zhL2!s4$6!tM%!tF%!t@'!s\$t!t:Y!s+$~i374zhL!s~%7!t2;!uF7i383zh!xV$38!t?K35i394zhL!uY%9!t?5i3:3zh!tD%:p!tr&;3zhL!s9$;OB!yL+3<2FR!s<$!#6Y$u!s2-epB0!s2$012X!{D7!#G'$!{D&3=2ST!sX$=!{DB!+h[$!uy+>4KAR!yW$3>i3?4Ken!sB$3?i3@3Kec!s3$@p+02Mf1O!#4&$pi3A5H!-ao&3A!}3=!-I1/cp!-&k9Ap!-AC&!-j-T!/G;+gp!-s$'!#<c$1e!/IG'!-BpKQ4Kp!/IY~!/IY8!-qr%gOSO3ep!-DC%1]O6i3B4Hseg!wL$B!#5A$!#4s0!#5G;3C4Hlo!s4$3C!sT?2!sT$D3Rsp!t5$D!xR'E4Htop!sg$E!#:fC3F3Hrt!sS$F!tjEG4Hsp!tj%G!sTC!s+$u!u8C!u1$2i3H3Lcw!t#$Hi3I5Lcse!u9%I!u9EJ6Labov!{<%J!sVEK5Lmon!wW$3K!sUEL6Ltrans!sV$L!sVEM5Lrefl!sU$M!sUEN4Lloc!sT$N!sTEO4Lp!xK&O!sTEP5Lpush!sU$P!xMEQ4Lown!sT$Q!sTER5Lperm!sU$R!sUES5Ls!xC'S!sUET4Lstk!sT$T!sTEU3Lmi!sS$U!z0Ci3V3Hbd!sS$Vi3W3Hcf!s3$W!vnEX3Hc!xG%X!sSEY5Hli!zT&Y!u9EZ3Ht!v<%Z!sSE[5Henv!s5$3[!uhE\5Hcal!u0%\i3]4HAR!#9n$]i3^3Hf!z>%^i3_3Hl!|$%_i3`3He!s@%`i3a3H!/$&$3ai3b2H!vS%b!u~Ec4Henv!sT$ci3d2Σ!s2$di3e2!t:&ei3f1!|o%fi3g1!tC%g!sh$Vi3h2!to&hi3i1F!s1$ii3j2t6!s2$ji3k2t5!s2$ki3l2t4!s2$li3m2t3!s2$mi3n3s11!s3$ni3o3s!#Jj$3oi3p2s9!s2$pi3q2s8!s2$qi3r2s7!s2$ri3s2s!t<%si3t2s!t<%ti3u2s!t<%ui3v2s!t<%vi3w2s2!s2$wi3x2a!sn%xi3y2a!sn%yi3z2a!sn%zi3{2a!sn%{i3|2a!sn%|i3}2a!sn%}i3~2a!u7%~pB012Qi402s!s8$40i412s!uH$41i422t!s\$42i432t!sJ%3i442t!sJ%4i452!z/%45i462g!s2%6i472s!s2%7i482ra!s2$!#M/$So").
Qed.

(** ** The tail: gz_error, free(path), close(fd), free(state) *)

(** gzclose_w once the buffers are gone, the result so far [rv]: gz_error(state, Z_OK, NULL), free(path), close(fd),
    free(state). *)
Definition gw_tail (g : G) (rv : Z) : M St (option G * Z) :=
  gbind gops (gz_error gops g Z_OK None) (fun g1 =>
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, gw_val rv rr))))).

(** From gz_error's return (0x8b10c): path's check passes; a0 := path; jal free. *)
Lemma gwA_aE : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  (forall m2 a0, P m2 a0 ->
     rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b62c (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HP HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  pose proof (HP m2 a0 Hr) as Hhead2. pose proof (HPm m2 Hk) as Hpm2. clear Hr.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 32). hb (addr (g_self g) + 32).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(path)'s return (0x8b128): fd's check passes; a0 := fd; jal close. *)
Lemma gwA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b648 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b648 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud _ Pm ms HK ltac:(rewrite gw_hde_size; change (Z.of_nat 136) with 136; lia) Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 28). hb (addr (g_self g) + 28).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From close's return (0x8b144): s1 := ((ret != -1) - 1) | s2, the result (sltiu, addw, or); a0 := the state
    block; jal free. *)
Lemma gwA_aC : forall (g : G) (h e rv : Z) (rr : Z + Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b664 (wz 2147450880) (gzw rv) (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 (gw_closeR rr st) ms ->
  evt bsegs (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g h e rv rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ Hhead). rewrite gw_hde_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia]. }
  pose proof (HPm m2 Hk) as Hpm2.
  destruct Hr as [Hr _].
  assert (Ea0 : a0 = wz (gw_rc rr)).
  { destruct rr as [v|v]; cbn [gw_rc]; [destruct Hr as [_ E]; exact E| rewrite Hr, gzw_wz; reflexivity]. }
  subst a0. clear Hr.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep.
  unfold keep in Kh, KI.
  rewrite gw_or_val.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(state)'s return (0x8b158): a0 := s1, then the epilogue. *)
Lemma gwA_aS : forall (file rv : Z) (rr : Z + Z) (O0 : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (A : Z)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) ms,
  env c s m O0 sp tp lo -> tp = wz TP_A -> lo + 32 <= bv_unsigned sp -> in_int rv ->
  gw_atR 0x9b678 (gzw (gw_val rv rr)) (gzw rv) A O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file rv rr O0 K sp gp tp A lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms Henv0 Htp
         Hlo Hrv (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI &
                  FR & _ & _).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec2).
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ FR) as KFR. clear FR.
  zstep.
  unfold keep in KI, KFR.
  apply (gw_exit file (None, gw_val rv rr) O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m2 lo);
    [exact Henv0| exact Htp| exact KI| exact KFR| | exact Hfc| exact Hlo].
  unfold gw_R. cbn [fst snd].
  split; [split; [reflexivity| exact I]|].
  split; [destruct rr; cbn [gw_val]; unfold Z_ERRNO, in_int in *; lia| split; [reflexivity| exact Hec2]].
Qed.

(** From gz_error's entry (the buffers gone, what the gz layer owns the state block, the message and the path) to
    gzclose_w's post: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state), the result.  The budget so far
    leaves gz_error's credit and live chunks. *)
Lemma gw_tailA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gw_tail g rv) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> &
                   (-> & -> & ->) & Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & Hfrm1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & HecI).
  (* errno's cell lies in the image, below the frame (close's footprint) *)
  pose proof (af_sp0_range RT AF Σ m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  (* gz_error(state, Z_OK, NULL) *)
  unfold gw_tail. rewrite (gbind_mbind _ _ (gz_error gops g Z_OK None)).
  pose proof (HERR g Z_OK None 0 [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inp outp start skip how eof past rst
                pad0 pad1 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 ltac:(unfold GZ_STATE_SIZE; lia)
                Hplen (or_introl eq_refl) ltac:(cbn; lia) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact HE. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [exact Hhead|]. split; [exact Hpcs|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1 & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 _] & _).
  destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                   _ & _ & _ & _ & _ & HR1).
  destruct HR1 as ((h' & e' & msg' & Eg' & _ & _) & _ & Hnone & _).
  subst g'. pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'. clear Hnone.
  cbv beta.
  change (implMA bsegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gw_val rv rr))))) st1
            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f)
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gwA_aE g h' e').
    7: exact (gw_after 0x9b62c _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ _ ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr1 Hsp01 Hlk1 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf HecI) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - intros m2 a0' (_ & _ & _ & Hh2 & _). exact Hh2.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms2 c2 Hat2 HA2.
  destruct Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & ->
                    & Hfc2 & HI2 & [Bcr2 Blen2] & FR2 & Hhead2 & _).
  pose proof HI2 as (_ & Hfrm2 & _ & HART2 & _ & _ & _ & _ & _ & Efr2 & Esp2 & _ & Hec2).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI2 ltac:(left; reflexivity)) as (_ & _ & HAst2 & _).
  (* free(path) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) (zlen (snd (g_path g)) + 1)) as HF.
  rewrite Hcpc_f in HF.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA2.
  { exact HF. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_p|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI2 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc2. }
  { exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true). }
  { exact HART2. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI2 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 (eq_trans Hvs1 Hvs)) as Ec. lia. }
  { rewrite Efr2. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HA3 & Hfr2' & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta. rewrite (gbind_mbind _ _ (c_close gops (g_fd g))).
  (* to close's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gwA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gw_after 0x9b648 _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI2 FR2 Hfr2' Hsp02
                 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec2) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - lia.
    - exact Hhead2.
    - intros m3 _. exact I.
    - split; lia. }
  intros ms3 c3 Hat3 HA4.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & _).
  pose proof HI3 as (_ & Hfrm3 & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  (* close(fd) *)
  pose proof (HCLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(unfold in_int; lia)) as HCl. rewrite Hcpc_c in HCl.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA4.
  { exact HCl. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfrm3 Hwr0)| split; [reflexivity| exact Hec3]]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros rr st3 cf3 (Σ3 & HA5 & Hfr3' & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  cbv beta. rewrite (gbind_mbind _ _ (gfree gops (Some (g_self g)))).
  (* to free(state)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
           (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gwA_aC g h' e' rv rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gw_after 0x9b664 _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 gw_closeR rr ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr3' Hsp03 Hlk3
                (fun _ H => H) HXf3 (fun _ _ _ HR => proj2 HR) Hpost Haft).
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m4 _. exact I.
    - split; lia. }
  intros ms4 c4 Hat4 HA6.
  destruct Hat4 as (m4 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & ->
                    & Hfc4 & HI4 & [Bcr4 Blen4] & FR4 & _ & _).
  pose proof HI4 as (_ & _ & _ & HART4 & _ & _ & _ & _ & _ & Efr4 & Esp4 & Hlk4 & Hec4).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI4 ltac:(left; reflexivity)) as (_ & _ & HAst4 & _).
  (* free(state) *)
  pose proof (Hfree [] [] (g_self g) GZ_STATE_SIZE) as HFs. rewrite Hcpc_f in HFs.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA6.
  { exact HFs. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_s|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI4 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc4. }
  { exact (pin_fdfs_only _ (cfg_model cf3) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf3) mat_stable_true). }
  { exact HART4. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI4 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs)))) as Ec. lia. }
  { rewrite Efr4. lia. }
  { lia. }
  { lia. }
  intros u' st4 cf4 (Σ4 & HA7 & Hfr4' & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4').
  cbv beta. rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_post Σ4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st4) cf4
           mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA7)).
  - intros ms [Hpost Haft].
    exact (gwA_aS file rv rr (owned f) _ sp gp tp (addr (g_self g)) lo c s m m4 Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 _ ms Henv0 Htp Hlo32 Hrv
             (gw_after 0x9b678 _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI4 FR4 Hfr4' Hsp04
                Hlk4' (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec4) Hpost Haft)).
  - intros c' H. destruct (asta_unpin RT Σ4 (fun _ => True) _ _ c' H) as [HA' _].
    exists Σ4. split; [exact HA'|].
    split; [rewrite Hfr4'; exact Efr4|]. split; [cbn [fst cr_backo]; lia|]. split; [rewrite Hsp04; exact Esp4|].
    split; [exact (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))))|]. split; [lia|].
    exact (live_keep_trans _ _ _ _ _ _ _ Hlk4 Hlk4').
Qed.

(** ** The buffers: deflateEnd and free(out) unless direct, free(in) *)

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action (PGzclose_rB's). *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA bsegs node nstep obsF act s Q cf.
Proof using.
  intros A act s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC0 Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
         Hlv0 HA Hk.
  eapply implMA_mono; [exact (HC0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
                               Hfk Hcr Hlv0 HA)|].
  exact Hk.
Qed.

(** What gzclose_w does once gz_comp has run (the plain model, cut at its callees): with buffers,
    deflateEnd and free(out) unless direct, then free(in). *)
Definition gw_bufs (g : G) : M St unit :=
  if negb (g_size g =? 0) then
    gbind gops (if g_direct g =? 0 then
                  gbind gops (match s_z (g_strm g) with
                              | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
                              | _ => gunr gops
                              end) (fun _ => gfree gops (b_ptr (g_out g)))
                else gret gops tt) (fun _ => gfree gops (b_ptr (g_in g)))
  else gret gops tt.

(** At 0x8b098 (size's check passed, a0 = &state->size): a0 := size. *)
Lemma gwA_wS : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 <= g_size g < 2 ^ 31 ->
  gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
    st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
               st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. rewrite sx32_wz by lia.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size = 0: beqz to 0x8b0fc. *)
Lemma gwA_wZ : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atP 0x9b61c (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
               s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  rewrite Hsz.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. if_lit.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct = 0: a0 := the stream; jal deflateEnd. *)
Lemma gwA_wD : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh. rewrite Hdir in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  do 2 zstep.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct <> 0: to 0x8b0e0. *)
Lemma gwA_wI : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g <> 0 -> - 2 ^ 31 <= g_direct g < 2 ^ 31 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao
               s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "#3jep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g00>Kp,3ptrp,2DSp,2ISO3g01\1S10g00W;S11!sH%g000dS12O2S13O1S14Q14g007;S15g007^S16g001`S17Q!s%1g002jS18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&2p,2Clp,2StQ1>g008hS1?Q15Q16Q1:O1S1@O1S1AO1pB1000S1Bg009JS1Cp,2RTO1Q!s0+!sm'!s%Jp-0Q12!s%=0Q1AO1S1DQ1DQ1Bp-0!tQ%g02[:S1Eg01@[S1Fg01?JS1Gp,4addrg049AS1H!w73fXO4O1O2Q!sX$;KS1I!sX&Q!sS6YO4O1g001BS1J!w#0ES1KQ!s%,!w3&LO1S1MO1S1NO1!s$%S1OO2g01A`S1PQ!sl&!sU&Q!s6$KQ1NO1S1RO1S1SO2S1TO2g003OS1UQ13g00QSS1V!tl%!v3$!tx5ZO4g01m\S1WO4fX!yn$B=S1Xg000JS1YQ12g04:^S1Z!sc4[O4Q1GO3!ub$BhS1[g00G4S1\Q1GQ!sW6\O4S1]!vd$Q1]Q1PQ!uB&!u?$^O2S1_O2O2Q1XQ!tI'<;S1`!sp4]!tI+Q1[Q1\g043[Q1_O1S1aQ!sW6^O4S1b!tI&bQ!t6%g04=ZS1cQ!wl,!wd/7!s/17!s>4!|3$d!wy'!wc%e!s/'f!s>/!s9%g!uL$>g00DbS1hQ1=!vD7_O4!u{%!sG%JQ!}a4!s%@K!s%@R!td3!s$GS1iO2S1jfN!{[>_O4O1f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfMfLfKfJfIfHfGfFfEfDg04?GS1k!sx3!t:&f_fCfBfAf@f?f>f=f<f;f:f9O@f8f7ORg01DjS1lQ1B!s%$l!#3&&!s/~!s/Pg008<Q16!yR'!}|&mO1S1nQ1>O2S1oQ1o!sZ$!#6:$;O1S1pO1S1qQ1q!{I$YQ1EfKg01o@S1rg020ZS1sfA!y='Ig00GmS1tQ1=fpO2g0283!sp&uO2S1vO2fofn!ve%!s\%!x<>sO4O1S1wO2Q1j!w;,f8f7f6fbfaf`f_!x\05f4f3f2OOf1!tb'gO2S1xf0g00=iS1yQ1>O1S1zfBg0224S1{g00AKS1|O1O7O3!u_'!tm&!|'7sO4O2f=!sR$g00J:S1}f0!~e$g03f?S1~fpfnfmflfkfjfifrfqfhfgfBO<Q1[fX!sP$2A?S20Q1|fBQ1vg003fS21g02B]S22g039mS23fcO1Q21Q22Q23fd!s3/e!s3/fO1g004FS24Q22O1O3!s$&4Q1[Q!t6+wQ!{K=s!|:6NfMO@O4fLfBO1O2!s$/i202fcpB0120O2i211F!s3$1O2i222t6!s4$!sO$32t5!s4$3O2i242t4!s4$4O2i252t3!s4$5O2i262a7!s4$6O2i272a!sl%7O2i282a!sl%8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a2!s4$;O2i2<2a1!s4$<O2i2=2a0!s4$=O2i2>2t!sP%>O2i2?2t!sP%?O2i2@2t!sP%@O2i2A2ra!s4$AO2i2B2m!sP%Bg00NLS25Q1|Q!#7m/!#5p:e!}2$26!#5-%27!#5=/28Q1>g01UVS29pB0000S2:Q1jfP!|9>aO4O1!{u4!#5S2!x=$!#5S0!x}>afEfD!#5N4O@f:OQf9O3f0!#5C~!#5C\Q!#4y+!#4i0MQ1rQ!#4_/Q!#4Z$rO2Q1uO2S2;O2fqfp!#4PIuO4O1S2<!#4P8dfc!#4T3!#4P/xf0Q1zfBQ1{Q!#4-Mu!#4-,Q!#4%'Q1~frfpfo!#4$'tfsfjfi!#3|&Z!~g/2;!#3N<!s3,g!s3/hO1Q!#3c?2<!yd>u!#<{8O@S2=O4fN!#3f4!|m$0!s-&1!s-&!s>'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:O!~w+!s-$<!s-&=O!~e+!s-$?!s-&@!s-&AO2!{>~!{>K!{PLN!{P;s!{P+>O2frfq!{PJv!{P%?!{P9e!{R6!{P7C!{PRv!{P<s!}\$!{R'uftfkfjfC!{P%[!zT,CQ2>!{CL!s3'i!{PACQ2?!{P>v!#EO8O@O4fOfC!{M~!{MfQ!#:g'28Q!#9n$T!y,>eO4O1!#5?7!uz/!#?5/!#9v$!v^>e!#Hg-!#9v+O@f>OQf=!#9n$!};~!};lP!};;u!};+@O2ftfs!};Jx!};%A!};9gff!}?4!};7E!};Rx!};<ufsfr!}?+wfv!}C$E!};%]!|?,EQ2@!|y?!s3'j!s3/k!};AEQ2A!y[>x!#A;8!};$QfE!};~!};`!{3~!{3K!{<CQ!{<&B!{<3v!{<+BO2fuft!{<Jy!{<%C!{<9h!{>6!{<7F!{<Ry!{<<v!}H$!{>'xfwfnfmfF!{<%^!z@,FQ2B!{/L!s3'l!{<AFQ2C!{<>y!#IS8O@S2DO4fRfF!{?~!{?^!#9L5X!y$>iO4O1!xh8!#9T-!#Qc5!vY>i!#[=6fCO@fBOQfA!#9L~!#9LP!},:S!},&D!},3x!},+EO2fwfv!},J{!},%F!},9jfi!wG4!},7H!},R{!},<xfvfu!}1+zfy!}5$H!},%`!|1,HQ2E!|k?!s3'm!s3/n!},AHQ2!#Rh>{!#@f8O@O4fTfH!}&~!}&X!{'~!{'bT!{'&E!{'3y!{'+GO2fxfwfA!{'H|!{'%H!{'9k!{,6!{'7I!{'R|!{'<y!}7$!{,'{fzfqfpfI!{'%a!z/,IQ2G!zvL!s3'o!{'AIQ2H!{'>|!#Hm8!{'$UfI!{'~!{'V!#9#5\!xu>mO4O1!#eD'!#9/:!#D>5!vN>m!#Ky2!#9/$O@fFOQfE!#9#~!#9#G!|q:V!|q&G!|q3{!|q+IO2fzfyfC!|qH~!|q%J!|q9m!w<6!|q7K!|qR~!|q<{fyfx!|u+}f|!|y$K!|q%c!{u,KQ2I!|W?!s3'p!s3/q!|qAKQ2!#Qp>~!#Rd8!|q$WfK!|q~!|qP!zr~!zrYW!zr&H!zr3|!zr+KO2f{fzfDf@!zrEp+01@!zu%L!zu9n!zw6!zu7L!zuQ!tG'!zx9|!}+$!zz'~f}ftfsfL!zx%d!y|,LQ2K!zkL!s3'r!zxALQ2L!zx=!u-$!#H58!z{$XfL!z{~!z{N!#8f5`!#4j=qO4O1!#j2/!#8n6!#;\5!~C>q!#ux4fLfKO@fJOQfI!#8f~!#8f>!|i:Y!|i&J!|i3~!|i+MO2f}f|fFfB!|iIB!|i%N!|i9!w47!|i7N!|iUB!|i<~f|!~}$!|m$p+01A!{9%vfufN!|o%f!{s,NQ2M!|U?!s3's!s3/t!|oANQ2N!|oAB!#R&8O@S2OO4fZfN!|r~!|rH!zs~!zsPZ!zs&K!zs2!#6]$!zv'PO2f~f}fGfCf?!zvGC!zv%Q!zv9q!zx6!zv7O!zvUC!zv;!zc%}!z{,!y>$!z~$fwfvfO!zy%g!y},OQ2P!zlL!s3'u!zyAOQ2Q!zyAC!#Z#8O@O4f[fO!zv~!zvF!#8b5dQ2<!#`T/!#8M6!#;55Q2=fNOQfM!#7l~!#7l5!{n:\!{n&M!{n6B!{n+RO2!#5H,IfE!#n/&!{tAE!{t%S!{t9!vY7!{t7Q!{tUE!{t?!{c$@!~6$!{{$p+01D!zA%yfxfQ!{w%i!z{,QQ2R!{]?!s3'v!s3/w!{wAQQ2S!{wAE!#Ps8!{w$]fQ!{w~!{w@!zn~!znG]!zn&N!zn6C!zn+T!zn%!#5=%JfF!#ma&!znAF!zn%U!zn%>!zn2!~K7!zn7R!znUF!zn$>!zn9C!}1-!zs&!y6$!zv$fzfyfR!zq%j!yu,RQ2T!zdL!s3'x!zqARQ2U!zqAF!#Xh8O@S2VO4f^fR!zt~!zt>!#7e5hQ2C!#U:,!#7m8!}56Q2DfROQfQ!#7e~!#7e+!{l:_!{l&P!{l6E!{l+W!{l%!#52%LfH!#lH&!{lAH!{l%X!{l%@!{l2!vN7!{l7T!{lUH!{l$@!{l9E!{q+B!{v1p+01G!z<%|f{fT!{r%l!zv,TQ2W!{X?!s3'y!s3/z!{rATQ2X!{rAH!#Op8O@O4f`fT!{o~!{o8!zf~!zf>`!zf&Q!zf6F!zf+Y!zf%!#5#%MfI!#l'&!zfAI!zf%Z!zf%Af=!zf0!~87!zf7U!zfUI!zf$A!zf9Fp!}%+!zk4!y-$!zn$f}f|fU!zi%m!ym,UQ2Y!z\L!s3'{!ziAUQ2Z!ziAI!#W]8!zi$afU!zi~!zi6!#7R5l!#Yu=}O4O1!#TH-!#4O7!uT6!#Yu=}!$8v8O@fVOQfU!#8H~!|W;b!|W&S!|W6H!|W+[!|W%!#5d%OfK!#ki&!|WAK!|W%\!|W%Cf?!|W0!vt7!|W7W!|WUK!|W$C!|W9H!|\+E!|a;J!z|$p!#8X%W!|]%o!{a,WQ2[!|C?!s3'|!s3/}!|]AWQ2\!|]AK!#a@8!|]$cfW!|]~!|]0!z^~!z^5c!z^&T!z^6I!z^+]!z^%!#5Y%PfL!#kU&!z^AL!z^%^!z^%Df@f<!z^-!~V7!z^7X!z^UL!z^$D!z^9!z6$!|y%p!zc:Kp!zc'!#8P%X!za%p!ye,XQ2]!zTL!s3'~!zaAXQ2^!zaAL!#WV8!za$dfX!za~!za-!#885pQ2Np!#L\3!xQ8!u76Q2OfZOQfY!#7Hv!{_:e!{_&V!{_6K!{_+_!{_%!#4^$fRfN!#jK&!{_AN!{_%`!{_%FfBf>!{_-!v87!{_7Z!{_UN!{_$F!{_9!{<$!{d$!~#%p!{i5M!y{$p!{s+fZ!{_%r!zc,ZQ2_!{E?!s3&p+01@!s62A!{eAZQ2`!{eAN!#`A8O@S2aO4fffZ!{h~!{h$!zY~!zY+f!zY&W!zY6L!zY+b!zY%!#4Y$fSfO!#j1&!zYAO!zY%c!zY%G!#>t%!zY'!}m7!zY7[!zYUO!zY$G!zY9!z1$!#>T+!z^7Np!z^'!#Rv%[!zY%s!yW,[Q2b!zLR!s6-B!z\A[Q2c!z\AO!#gy8O@O4fgf[!zY~129!#7;5tQ2Up!#Be>!#7O8!#YI5Q2Vf^OQf]!#7Gm!{c:h!{c&Y!{c6N!{c+d!{c%!#4]$fUfQ!#i~&!{cAQ!{c%e!{c%IfEfAf=!{c'!v0;!{f7]!{fUQ!{f$I!{f9!{C$!{k$!#?a+!{p2Pp+01Op!{z+f]!{f%u!za,]Q2d!{IE!s6-C!s62D!{iA]Q2e!{iAQ!#_y8!{i$if]!{i{!zN~i!zN&Z!zN6O!zN+f!zN%!#4R$fVfR!#i^&!zNAR!zN%g!zN%J!#>h'!zN+!}]:!zQ7^!zQUR!zQ$J!zQ9!z%$!#>N+!zV7Qp!zV'!#Qp%^!zQ%v!yI,^Q2f!zAU!s6-E!zQA^Q2g!zQAR!#gN8O@S2hO4fjf^!zTy!#775x!x|AJO4O1p!#C&C!#7k?!#Y=5!v=AJ!$4k8O@fbOQfa!#8?d!|f:k!|f&\!|f6Q!|f+i!|f%!#5R$fXfT!#jX&!vhAT!|f%j!|f%LfH!#Q3%!|f+!vb@!|l7`!|lUT!|l$L!|l9!|I$!|q$!#@f+!|v2!}Y%p!x~+f`!|l%x!{d,`Q2i!|LE!s6-F!s62G!|lA`Q2j!yUAT!#`G8O@O4flf`!|is!zFul!zF&]!zF6R!zF+k!zF%!#5G$fYfU!#j8&!zFAU!zF%l!zF%M!#?X,!zF&!~/C!zI7a!zIUU!zI$M!zI9!yy$!#?D+!zN7Tp!zN'!#Rh%a!zI%y!yA,aQ2k!z9U!s6-H!zIAaQ2l!zIAU!#gl8!zI$mfa!zIq!#8+5|Q2`p!#;zC!#7xK!#Y45Q2affOQfe!#7<[!{k:n!{k&_!{k6T!{k+m!{k%!#4F$f[fW!#iL&!{kAW!{k%n!{k%OfK!#Q+'!{k&!#:~H!{q7c!{qUW!{q$O!{q9!{N$!{v$!#@i+!{{2Vp+01Up!xQ+fc!{q%{!zi,cQ2m!{QE!s6-I!s62J!{qAcQ2!#=kAW!#pc8!{q$ofc!{qk!z>lo!z>&`!z>6U!z>+o!z>%!#4;$f\fX!#i+&!z>AX!z>%p!z>%P!#>M/!z>$!}IL!zA7d!zAUX!zA$P!zA9!yq$!#>9+!zF7Wp!zF'!#R^%d!zA%|!y9,dQ2o!z1U!s6-K!zAAdQ2p!zAAX!#f}8!zA$pfd!zAi!#7+4p+01AQ2gp!}z?!#7CY!#Us5Q2hfjOQfi!#78R!{o:q!{o&b!{o6W!{o+q!{o%!#49$f^fZ!#i<&!{oAZ!{o%r!{o%RfN!#Q$,6p!#:DT!{u7f!{uUZ!{u$R!{u9!{R$!{z$!#?j+!|#2Yp+01Xp!xU+ff!{u%~!zm,fQ2q!{UE!s6-L!s62M!{uAfQ2r!{uAZ!#ox8O@S2sO4frff!{xc!z9cr!z9&c!z96X!z9+t!z9%!#41$f_f[!#ht&!z9A[!z9%u!z9%S!#>D0p!#A\S!z98g!z9U[!z9$S!z99!yi$!#>,+!z>7Zp!z>'!#QX%g!z9$p+01@!y4,gQ2t!z+U!s6-N!z<AgQ2u!z<A[!#w88O@O4fsfg!z9a!#7'8E!y#AV!#X:&!~:A!#7_T!#MhA!vFAV!$3Q8O@fnOQfm!#83I!|o:t!|o&e!|o6Z!|o+v!|o%!#5'$faf]!#j$&!vnA]!|o%!%bn%UfQ!#P|-p!#;:S!|o8i!|oU]!|o$U!|o9!|L$!|t$!#@`+!x}2\p+0!|^%!y/%fi!|o+B!{g,iQ2v!|OE!s6-O!s62P!|oAiQ2w!yOA]p!#pb=!|u$ufi!|u[!z-Zu!z-&f!z-6[!z-+x!z-%!#4x$fbf^!#i`&!z-A^!z-%y!z-%V!#?40p!#BGSf6!z-6j!z-U^!z-$V!z-9!yM$!#>l+!z37!x6$!z3$!#4<$fj!z-+C!x~,jQ2x!yvU!s6-Q!z-AjQ2y!z-A^p!#wo@O@S2zO4fvfj!z4Y!#7{8IQ2!tM$!vcA!#7oT!#XhMQ2sfrOQfq!#73@!{z:w!{z&h!{z6]!{z+{!{z%!#4'$fdf`!#ht&!{zA`!{z%|!{z%XfT!#P{-p!#:lSf8!{z6l!{zU`!{z$X!{z9!{W$!{F$!#@Z+!xG2_p!z/'!xQ%fl!{z+E!zr,lQ2{!{ZE!s6-R!s62S!{zAlQ2|!{zA`p!#p0FO@O4fxfl!{}S!y~Qx!y~&i!y~6^!y~+}!y~%!#3{$fefa!#hT&!y~Aa!y~%~!y~%Y!#>+0p!#AqSf9f5!y~4m!y~Ua!y~$Y!y~9!yV$!#=d+!z'7!x-$!z'$!#R7%m!y~+F!xv,mQ2}!ynU!s6-T!y~AmQ2~!y~Aap!#w5I!z%$yfm!z%Q!#6x8MQ2yp!#:?/!}kA!#74J!#DEPQ2zfvOQfu!#6{7!{r:z!{r&k!{r6`!{r'30!{r%!#3s$fgfc!#h[&!{rAc!{r$31!{r%[fW!#Pk-p!#JoSf;f7!{r4o!{rUc!{r$[!{r9!{O$!{w$!x<<bp!z#'!xF%fo!{r+H!zj,oQ30!{RE!s6-U!s62V!{rAoQ31!{rAcp!$$3O!{x${fo!{xK!yvH{!yv&l!yv6a!yv+2!yv%!#3k$fhfd!#h;&!yvAd!yv%3!yv%\!#=l0p!#@{Sf<f8f4!yv2p!yvUd!yv$\!yv9!yN$!#=L+!y{7!w~$!y{$!#Pw%p!yv+I!xn,pQ32!yfU!s6-W!yvApQ33!yvAdp!#v6R!yy$|fp!yyI!#6k8Q!y&Ab!#Wb&!w/$!#:U+!~1A!#7GE!#=NP!vXA!xK$!$2XIO@fzOQfy!#7|-!|{:}!|{&n!|{6c!|{+4!|{%!#4t$fjff!#iG&!vwAf!|{%5!|{%^fZ!#Pg-p!#K&S!#iO$!|{2r!|{Uf!|{$^!|{9!|X$!xwAep!{0'!y%%fr!|{+K!{s,rQ34!|[E!s6-X!s62Y!|{ArQ35!yIAfp!$$=XO@S36O4f~fr!}+C!yq?~!yq&o!yq6d!yq+7!yq%!#4o$fkfg!#i#&!yqAg!yq%8!yq%_!#>h0p!#QzS!$$M%3!yq0s!yqUg!yq$_!yq9!yI$!#>H+!yv7!wy$!yv$!#Qc%s!yq+L!xi,sQ37!yaU!s6-Z!yqAsQ38!yqAgp!#vpWAO@O4p+01@fs!yqA!#7o8UQ35p!}80!#;?+!#7c^!#X5PQ36f~OQf}!#6^$!{b6p+01A!{e&q!{e6f!{e+9!{e%!uG%fmfi!#gu&!{eAi!{e%:!{e%af]!#PE-p!#J]S!$9{%5!{e0u!{eUi!{e$a!{e9!{B$!w{Ahp!yr'!x,%fu!{e+N!z],uQ39!{EE!s6-[!s62\!{eAuQ3:!{eAip!$#aX!{e'Bfu!{e;!yc9B!yc&r!yc6g!yc+;!yc%!#3K$fnfj!#gR&!ycAj!yc%!&DH%b!#=?0p!#QGS!$#h&OOf2!yc+v!ycUj!yc$b!yc9!y;$!~eA!wk$!yh$!#Q;%v!yc+O!x[,vQ3;!ySU!s6-]!ycAvQ3<!ycAjp+!$-KWO@S3=!yf%Cfv!yf9!#6E8YQ3<p!v@0!vm$!#9s+!#6YY!#3{PQ3!z}$CO!s:$B!#6K$!{]1D!{]&t!{]6i!{]+>!{]%!u?%fpfl!#g5&!{]Al!{]%!&DU%df`!#Ou-p!#IgS!$9:&OOf4!{]+x!{]Ul!{]$d!{]9!wx$!wsAkp!yj'!w}%fx!{]+Q!zU,xQ3>!{=E!s6-^!s62_!{]AxQ3?!{]Alp!#~SX!#6B&Efx!{Z3!yR0E!yR&u!yR6j!yR+@!yR%!{p%fqfm!#fa&!yRAm!yR%!&@l%e!#<p0p!#P@S!#}o&OOf5Q1xf1Q1zfy!yRUm!yR$e!yR+1!yR/!y&$!~LA!wZ$!yW$!#OQ%y!yR+R!xJ,yQ3@!yBU!s6-`!yRAyQ3A!yRAmp+!$,+W!yR'Ffy!yR1!#5~8]!xsAn!#V6&!t]$!vZ,!sb$!#6Z^!ySQ!vIAnp+!$0TWO@p!vP$!s\$F!#7C$!|i'G!|i&w!|i6l!|i&!|f%!v-%fsfo!#gU&!vqAoO!&y,%j!#gY$!#O>+p!#Z/S!$9G&OOf7Q1xf3Q1zf{!|c/g01j@S3BQ!#33'x!uH6m!#33'C!uK%!xX%ftfp!#c&&!uK@20!#33$D!uN%h!#9a0p!#KwS!#yx&OOf8Q1xf4Q1zf|!uN,!uD$!#34E21O4O2fiO3S3!sX%}f5!#37-np!{=C20p+01op!#EK+}!#37'V!~/,}!vn0n!vn&!~q0a!#3%1b!s62c!s62d!#3I@}!wXA1O4O!#j$@2!$:'Z!#3i&Jf}!#3i-S3F!#3l:a!tzA2!yT%G!tc'!w:-!wg$!#4'^!#S5P!vOA!$KI,p!vTO!#3o$KOQS3Hf1O3!',N$i2C2mspB012C!{4I0!{4$h!#;B'4!{1/!vC$!v>A!vp,!#T;%|!{1+U!yo,|Q3C!#:j4!{/S!zw=|Q3D!w-A!xm$!$0fU!zW'If|!#;B11[Q3EQ3F!z]&3H!#5c%z!#5c5o!#8,/!z?%fvfr!#gg'3G!#5=$jff!#PY-p!#Z@S!$95&OOf:Q1xf6Q1zf~!#7e-!#:1%!y,A3!y,$kO3g04@gS3I!sWC4O4O2!sK$!y]$9!y]-!{J$!}6A24!tC$p!z$0B!y`+!&o>+!s>$!vy/!#uv$!#5n2e!yU2f!s62g!s62!&o_@!tC$!#3u@5!#5qD5p+!$$3W!z@'!x{$!&pQ,S3J!#5r:e!t{A6!#5r$K!td'!wD,!wq%!#6-^!#RbP!vPA6p+!$'bW!#5r$OOQS3L!}K&~!}K5!$4=$!}K$S3M!us,fzfv!#[x'3KO2S3NQ1jf1!}S1p!#ULS!#qy&OOf>Q1xf:Q1zp!$AI$!}T,!#7n$pB012=!|Z&8!|Z/1p!w]C!x7,!wg-A!|Z+Y!{=0A!v001!|Z7d!|:2!|jH!|Z@A!z]A4!|ZE!{w$!$1bU!|Z'M!tU$!#7w-!#4f,3J!#7y&!yT,!y76!y+$!#5j?6O4O2!yL~!yL,f0Q1}f;!y?/5p!~2C27p!|s'!y],E!y?+]!wz0E!y?05!y?7h!xw2i!s62j!s62k!y?D!$XL@28!y?E8p+!$#nW!y?'!yW$!&mb,!v~,6p!#67B!tK$!w'$!}b-F!v~+^!ua0F!v~06!v~7!vnH!s6-l!v~DF!v~A9!v~E9p+!$'sW!v~'!{w$!&iI'!#:l8i!ttA:!#:l$O!t]'!w=,!wj%!#;$^!#W0P!vIA:p+!$/CW!#:l$SO!&qL%p!~Z%!#:l37!#E9-!up&f~fzfv!#:i&OO2!#4`B:O4O2!#oi$!#4b&p!#Z4S!#oj&OOfBQ1xf>!#4`%G!#4`2~!wt+!woA:p!xI'!wy,H!|V+a!{90I!v309!|V7l!|62m!s62n!s62o!|VDI!z`A<!|VE<p!#|uX!|V'!yA$!&`p'!v8&b!ts0J!v80:!v87!v$H!s6,20!v8DJ!v8A=!v8E=p+!$$4W!v8'!{#$J!v8%!#3f8m!trA>!#3f$P!t['!wr$2;!zW1!#3zY!#W#P!vGA>p!$'ZX!#3f$W!#3f-G!#3f5;!#3f/!up+1Cf~!#RQ'3P!#3iD>O4O2fr!#3k-p!#Z-S!#|W&OOfFQ1xfB!#3i%!&bb/f!w3$d!zN0M!uJ0=!{k6!{;%!s6-1!s622!s623!{kDM!ywA@!{kE!wi$!#yUU!{k'!xX$M!{k&!ti/N!v-0>!v-7!uvH!s6-4!v-DN!v-AA!v-EAp!#|bX!v-'!z1$NO1!~q:21!tpA!&Xm$3Q!tY'!wf$2?p!}<&!#3,_!#S~P!vEABp!$$-X!~q%[!~q/!&TW5!&z#$!~q+!up+!#yh$C!#Sz'3Q!~tE!&[>$v!~v/p!#W0S!#^t&OOfJQ1xfF!~t&O!#?_1!zG+P!uE0@!{d7!{D8!s6-5!s626!{dD!$M,@2D!{dEDp!#u{X!{d'!xS$Q!#s8$!tg-R!tgAE!tgEEp!#wiX!tg'!zA$RO!$?m825!tnA!&J\$3R!tW'!vE$2Cp!{n&!}_`!#J]P!vCAFp!#{3X!}K%_!}K/O!}K6C!}K0!up+!#iE$!}P%!}N'R!}NE!&M0$z!}P/p!#MjS!#XK&OOfNQ1xfJ!}N&S!}N;T!xXAG!zHE!u_$!$#=U!zH'!w9$UO1g04AC!w|'!yhBH!tG'!#5a,V!u9:IO4S3S!$m~$^O?Q1[g04C2S3T!uy&V!uy'3SO1S3UQ1O!#3N$1FQ1GQ3U!}s%1\Q1IQ!sE%2g00GPS3Vg018LS3Wp,2RT!t^$O2g019jS3X!#>@$UQ11!'yz$O2S3YQ1V!'z0%3UQ1WO4g00XUS3Z!sh/O3!#XQ+!tu+W!wpAJ!}J%[!u43[!u40!sE$2Q3VQ!u&-?O2Q!t},!tr0[!tr$Q!tm-?!tm'!#3@8:!ttA!&<o$3\!u$$!wd$!x=1!xj$!#3YY!#J<P!{;A!}y$!#zaU!#3@$d!#3@-!&8w52H!#3@/!up+!#dn$Lp!$jS$!#3@$\!#3@DKO!$]U%@f{fw!$-J$fgp!#MLS!$-N&OOfSQ1xfO!#3C%X!#3C1!zQ+Y!x[AL!#3C$!zN/!sWAM!y4%]!zq0]!zq7B!zq=]!zq4B!zq+!tUI!&4;$3^!tU0^!tU7C!tU=^!tU4C!tU%!|F9>!taA!&-C$3_!tm$!vI$!w#$p!zi&!|Z`!#GiP!|FAOp!#u5X!|F%h!|F/X!|F6L!|F0!up+!#cp$!|K%!|F'_!|FEO!|F'D!|K2p!#J|S!$7s&OOfWQ1xfS!|I&\!#_o2!z<EPO!$8p%!z9&!sTA!&'g$3`!z\7F!z\=`!z\4F!z\&!tEI!%}^$3a!tE7G!tE=a!tE4GO2O!%#$82!#~FAS!tQ%b!t]$!v%$!v\$p!zD'!|5_!#F?P!{yA!t{$!#jBU!{y%l!{y/!%y152P!{y0!up+!#`%$!{~%!{y'b!{yES!{y'H!{~5p!#IUS!$id$f_OOf[Q1xfW!{|&`!{|3!z/ET!#9B&!z+3I!z+;!svAU!sv%!zL2JO2O3g04DKp+01c!siAV!z?%cQ1OQ1IQ3!+#U$<O1S3dO2S3ef9g01JBS3fg00\MS3gg00]GS3hQ3hp,5lv_ofg01N9S3iO1!s8-O\S3jO1O2S3k!s=-Q?S3l!s=%m!s=,0HWS3n!#3:$\!y2$Ig01JiS3o!sK'Q3iO1O1S3pQ!s;/j!s;%qO2S3r!s@0l!s@%sO2S3t!s@0n!s@%uO2S3vg01KIS3wg00ZMS3x!~C$gQ3oQ1\g01KnS3yQ3mQ3tg01LPS3zQ3x!s%&!+B9&g01M6S3{Q3o!s%&!u6$MVS3|Q3kQ3rQ!s]7Q!sX1Q3|!uc0Q3pg005@S3}!sS$pO2!un0Q3qQ!sA&qO2OB!uq0Q3s!sC's!sC1nO1Q3u!sC'uO2O<p,3HlvO4S3~Q3vQ3fQ3gp,6cfk!w{%RbS40!xL$!s8$Q!wq,3o!sN+Q40!vv$41!w3%!sQ-1S42O2S43Q3wQ!w%1Q3y!sh1Q41!tj&41!ug$!sn,Q42!sA'!su$4O<p,5Hfk_dO4S45Q43!u2'!s\'l!u+<!sH-O1S46!sz&7!tq:!sU-Q46!tU'6!tp6!te-eO4S48Q47!te3j!teD!{>%49!te&:!teBjO1Q49!te'9!teAcO4S4;Q4:!te3i!teD!}:%4<!te&=!teBiO1Q4<!te'<!teAzO4S4>Q4=g01TIS4?!yq5@!~}$G!y1$S4AQ4?!~N34B!sI&!~W$4C!sI%!xZ1D!sl'6O2S4E!sl0!uW&F!sl'pO2S4G!sl0!sI&H!sl'<O2S4I!sl0!x+&J!sl'qO2S4K!sl0!sI&L!sl'9O2S4M!sl0!|I&N!sl'uO2S4O!sl0!sI&P!sl'!w\$Qg01TnS4RQ1QQ1SO2S4S!#SR%1QO2S4T!sU&1SO2!s?'TO2!+QG%4U!s/'V!sN'!s\$WQ29g01V2S4X!t$%!$J%$0000i2D2H!+:,$DS4YQ!sS$!sd'!t%+pB1!sF$ZQ!tj&^O2S4[Q!t_,^!t_,_O2S4\!tY']!s/'^!t&&!tR&^!tR,!tL'_!tL1_!tL3`f1Q3}g01VVg01W<!uX'O2Q4TeS4aO1S4bQ4]f4Q!s3%cQ4UQ12Q24g01W]S4dO1Q10Q4dO1g01]MS4eQ12f!zT$fg01]kS4gQ12!sE$a[S4hg01^mS4i!s;'_XS4jg01`7S4kQ4kg01`WS4lg01b?S4m!#9L$d0S4nQ12Q18O2S4og01dSS4pg01bjS4q!|e$og01cMS4r!}=$dO2O3S4sO4g01e:S4tO7g01faQ!tK&Q4lO2S4ug01gCf0f2!v'%h5S4vg01hUS4wO2Q1YQ!s6$i5f0f!v:$wO3dg01ia!t_$Gf1O3O4S4xi2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!+@<$H!sr$\f0Q1If0!u4%2!wo$Hf0!#@J@kO4O1S4yO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g04EnQ3eQ1J!+]-$4zQ!#>=$!#<7$!#:V$!#8u$4>Q4=Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4SQ4VQ4YQ4ZQ4[Q4^Q4_Q4`Q!|p$Q!|i%24Q!|a2\oS4{!zm&!|W%Q4h!{$,jQ!|C$Q4lQ!|9$Q!{c%1GO2S4|g03F2S4}!s<&4zO2S4~O4Q4tO7Q4uQ4x!uz$E!s+$F!s+$G!#3}%4zO2f!vA%I!s+$J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S50!$Xp%\Q1Gg01>jS51Q3e!uA%52!#5{$5!uQ%O2!w~~!w~4g04FUS53!#L\C!%-|$54!~2$S55!tz$!#7:%55!s1+!s</1Q1IQ4y!sX&6!uT&!#7c'000f2Q4aO1Q4]f5!#7B$57Q4U!+d#+!y`6QS58!xu$eQ12f2O2f1Q!yr&O4Q!#7M+^IS59!yy7g01a7S5:!z=9!zT@|Q4pQ!#7h%!+X4%2S5;!zI&g01eZS5<!sh7f4O6S5=O7Q1yQ4k!{fDq!#9#$f>!s4$sQ5;O3!{|'JQ1LO1S5>O2O3Q4}Q!#9/&!sG'OO2O3S5?!tf&O8!|3;!#7Z$i2\4__x!%$M$\i2]4__p!#7v$]!+hR,!z~&f!uj$@f2O2S5A!|u$IQ3VQ1If1!xY&Bf2O2Q5>O2!s<%!t_$!#=L-H!s+$\!s+$]!#\r$!yD$!zAA!$xO$5C!t4$!|J&D!z0%5DQ5CfFO!#7K$Ii2^!#8F%!#7z$^!s+$!~A%!~S;!sJ%!~Yri2_1H!s1$_!#74~!#74?!|U5Q4f!#7,'!|29!{nE}Q4o!yv&S5E!{<J!|N%s!s^+F!zYCS5G!z:$FQ1Gf0!#3a+B!ye1S5Hf0Q4yp!#jy$!sh$!#8=~!#8=?O8g04GF!#nO%cQ1Ig04HcS5I!#=5&!+o|'5JO2Q1i!$,L$1!'TE$@!#;=$5KQ24Q1AO1O3S5LO4g04IC!s{&dQ1IQ5I!|@DWO4O!}K%Q!t9+S5MQ5Lg01ZfS5Ng01ZGS5OQ5NO1f0g02>JQ3gQ!s8&!s-'!w@&J!u/$!s-'O2S5P!#P@7!se+!sX'!#P@$!s^-Q!sI45QO<!#@@~!#@@NQ!#@;V!uS,RQ4pQ5R!#@0B5P!#@$~!#@$FO4!w|$hQ5N!xX,g00\gQ1AQ5LO2O2eO8Q1YQ1?Q1DO1S5Sg04JhS5!#vp&dg01CSS5U!zR$MQ3o!sn&!yT-4g01F\S5VQ1Dg02f=S5W!t0$!sF%g02f\S5X!s9$NQ5LO3O3O2S5YO3Q3I!v|$I!{YJX!{Y8Z!|c$!so$YQ5SQ!u4+fQ5Uf0!ty/Q5YO3i2`1zpB012`f0Q5Zg04KmQ5ZO1O6!si3eQ5U!sA$!sj2Q3B!+x,$LNS5[!u/DY!u/+S5\!+y-%5J!#gl$!#<l,0O2S5]Q1Ff0!+yS,!+f{$M!#3[$^O1S5_O2S5`O!%?<&`g03KZS5a!#6@&[Q5\!#<2%!+y%%5bQ5`O!u#$k!sC%!}E~!}EA5GQ5!#P?Cn!#>M$cp+02E!#8C~!#8CFQ50O4g04ML!vY&5`Q50!v_yR!y1$!xO$d!#Yb+5_!#Yb'5`!#[C'5e!s/'f!#Y_/5_!#Y_35g!#Y_/!sk,!#Y_%5h!x&Gf7!#I?%iQ5e!#?bu5?Q4}g03FYS5j!#6|,QO2S5kQ16!+~>$3!#?J'l!#@&Is!s~$4N!#J{$~Q!t+%!sy%5^!$Bo%!#GwH!#@A&If0!#r~$1TO2S5m!|t$Bg04N[!y9%!#G=2!{YB31O!%:\$2G!{V'i2a!#Fh%!#Ws$a!s+$!{gG^!sV-!#9Mr5O4Q5IQ5\Q5JO2S5ng04O8!s6%!#=z~!#=z}!#F9$!z&$5JO2!#V|C!|R%J!#V|~!#V|HO3O6!#95'Q5n!#8;%n!z=&fB!$Ap+g!#6o@ZO!$ApCZp!$Q|XO@O4g023XS5o!$fY%Xp+02Vp+02Up+02Tp!$$G&!$&8+!t<$Yp!$&B-1hO<S5pfOO2g0258S5qQ5pO1Q5o!u^,!$m&A\!u^E\p!$J,XO@O4S5rfDO2Q5qQ5rO1g02PfS5s!$,E5L!tvA!&JN$5t!t_+[p!v30!v`$Wp!veD!$,w6!$7%P!vKA]p!$MWXO!sU$6OQ!$,B%!&G'52!&N3&O2S5up!up/!$Hb$^p!%1x$!s_$5tO2S5v!$,HB]O4O2S5wp!$si&Np!%H6&Fp+01Bf}fyp!$1<Sfu!%Qb$OOfeQ1xfa!$,Q%!&GI'g02KlS5xQ1p!#P5&K!,:S3!,+&@7!sJ:!#Q$+yO1S5zO!,+;$5{O!,+H+5|O1!s$AS5}g02LOS5~Q1pQ5}O2O3S60g03k6S61g03kbQ5xQ1n!#El&mO1S62O1S63Q5~!s?&!t8$2O3!sQ'G!sA-{O1S64!sD+6Q1KQ!u'$65O1S66Q64Q5~Q!s/$!tM%7O4S68!t?$9O1S69Q1rg02S7S6:Q1>Q!s+@g02Sd!,6r$6;Q5VQ1>fiO2Q6;O4!s5%!x`$O2S6<!s;2ZO2S6=!ss';!s?+2GO2S6>!sT$S6?!sY-2YO2S6@!tT1!s_-KO2S6A!s_&B!t8,RO2S6C!sW6CO2S6D!sW$O4!tj/fO2S6E!uk7!u['y!u[&S6F!s8%Q1jO2S6G!t56EO2S6H!sU&I!t6/bO2S6J!uG<IO2S6K!s_&L!s],JO2S6M!ta3q!ta+N!uF&1z!x+=!s\'}!s\+O!u?&5vO2!t[6FO2S6P!sR&Q!w]/XO2S6R!u<<!t|$S!s_&T!u<,NO2S6U!t^3u!t^+V!wZ,Q5u!tb,!t5:LO2S6W!sb&X!s^'w!uB8DO2S6Y!sR&Z!wX/^O2S6[!t3<HO2S6\!s_&]!s],!v;$^!uB3m!uB+_!wX%O4feQ4v!|G$3lTS6`Q1=Q5!%VS'!{a$aO3S6!&od'!,JU3!,9G16cO2S6d!sU4!#4m1f!sS%eO1S6fO1S6g!sh,hO2S6in010!s#$20000S6j!#6`4O7Q3}Q1?Q1qO1S6k!u]$qQ60O2S6lO2Q1YQ6kg02TQS6mQ1|Q1xO2Q6lO3dQ3}Q4vg02USS6nO2S6o!#|C&2V3S6pQ60O1Q6n!sR&1?Q11g02W3S6qQ12O2S6rO1S6sQ5VQ6rQ1VQ!s?$Q68Q69O4O2S6t!tR&sg02W_S6u!s{&tO3dg03mAS6!wC%2Z2S6w!%XS%!|2<!xs6fj!#543CO2S6x!s;2[O2S6yQ6]!|7/ZO2S6!}J+X!sT,SO2S6{Q6Z!#450gO2S6|!t\?z!yx+}Q6GQ!}N01!y0$~!sY'!}0-KO2S70!sr3r!sr'71!#3FM~!s\+2!s8%!zH%!#BY@^O4O!$uf$6?O4Q!#7z+!#7\,OO2S73!t=3v!t=+!#7Y,!#@g5!&`l&!t3%!u5<p+02MO2S75!s|&6!sx1Z!u4;2S77O2Q!#7u0_O2S78!t1'!#7W,GO2S79!uB3n!uB&!~z+ff0fb!}'&k!$G8,2i2b1ypB012b!#3E$Q!#3@&g03YAS7:O3g02a_S7;!u-$xg02NVS7<Q66Q1=Q67O3O3Q!sD'!uU&69O2S7=O3!~Z-101Q6jg03ncS7>Q6bQ1gQ6cQ6hQ69Q66Q6!~c%2Q6cO!$?#&6hO2O9O4Q6!tn$!~I$f0O2S7?!~C%!t~&77Q6aO3f0O3!u>$!sA-!w7?`O4O2!s`,!$P&7P!z0A!&V/$7@!su$p+02_!x8$p!#H-&!#Iw^!$PkP!#Ic@ap!$cuX!#Ic$:!$P&$!}k<!s+%_Q6^!#4]$6[Q6B!#4P-]O2S7A!|9<!}J$B!|9&C!{F,VO2S7D!~'$!{v/jO2S7!#A}1OQ6GQ6LO4Q!#B?'76Q6UQ!#>-$!#3|C!#Dv%S7F!}`07@!~H%T!uD/\O2S7G!uD<NO2S7!#Bv%7IQ6CQ6F!#3[?^!#3[LP!#4V'J!#3XEa!#3X$KO2!#9$$!#DB+XQ6MQ!#CW&O4fi!~^%f1Q6dQ!#=K2fe!#3C%n!$SU-i2c1KpB112cf1!}&L_!}&+S7LQ4wO3!#t4&G!#<S$!s1$!v:%Q6aO2S7MO3S7NdS7OQ7N!#l,$Q7M!sO$!#>#$4OaS7P!sZ&!tK?bO4S7QO2O2S7R!#3O$S!tR$!#mj%1!#l9$6!uD&!sz+!v`$!#6l$T!u&&I!tT$R!tT+Q7Pf0!sJ&U!sz/0Q7Qg04P>S7V!s1%QiS7WQ7Q!#_Yw5dQ5fQ5gQ!#g>2RQ1Q!#o-$7X!#hm+3d!#hm'!#nu$!sH%Y!#hx'7Z!s/'[!#hx/3d!#hx37\!#hx/!sk,!#hx%7]!#a;87ZQ5iQ4Uf:!#hr$7^!#hr[!$2]]!$%m'7_!sVBoQ4}!#hV/1NO1O3S7`!si+a!$2p,!tb:!t5S=O3S7b!#ia&!#icH[Q!#tB'_O2S7cO!s;%@Q1Ff1!wh$!#i`2!|H93=O4S7d!#40%!t6$Ii2d!#iZ%9!s7$d!s+$!#i`Si2e!sm&8!s7$e!ss-!#eJr!~W$e!~>/7Q!}j&f!~6%!$5k+!~3'1!#3-$g!sF&YQ12f2f!x^$h!|%'i!s>&1f0O3S7j!sd,!$K4$7k!sd$S7l!sX%Q7l!sX&3f2O3S7m!s>%g04SH!t@%f1n20!#7+&12!s-%0i2f1m!xO$fi2g1n!s1$gS7!$:Z$2Q7i!x6$f!s+$gS7o!x?;2dO4S7p!$J?%S7q!#6y%!s9$O3S7rg04ShS7s!#AM8!%'TAe!#AM$t!t8$p+02cp+02bp!#?p&!#Aa^!#dUE!#Aa,!#AM@ep!$t|X!#AM$>!#AMGNQ6M!#AM%JQ7C!#?/-aO2S7u!#>';S!#>''vQ6=Q6B!#A=0nO2S7w!sd07FQ6GQ76O4Q!#AW2!s~-Q!s~+x!#@++!#AXD!#Cc$S7y!#AX0tO2S7zO2Q7!#K{-2`O2S7{!tR<R!tR+|Q7DQ6O!#AX?b!#AXLT!t#+}!#AXEeO!,zP$6X!#Dh/J!#Dh-O4fmQ6dfi!#A<$22!#A<-!#=[~!#=[4!$&w:iQ5ep-0!$C]%!#;~2!$H$$!$H-%!#v]$f1!s6;f!$HG-!us$!$HW5!$?FX!$H0'K!#hP$7~O1S80O2S81g02EWQ4|!#<1&82!#</+!#>&r81!#xv&!$IL93O6!#=W-!$K694TG!t9882O6!sc,=O8O8!#=DB!$Hd$i2h4__p!$29$h!x>,!#8y$0Q1GO3Q5A!#9{&!s6$g03OkS8!%s&%f5!$NF-!$Hi3]!s+$hf0Q83Q1FQ7dQ1_O2Q7dfHp!#6J&QO!$H+$!#{a$!$$H~!$$HL!#?Y$c!s+$_!s2-!s8+012c!#<d&LQ6nO3Q!#JM9Q7S!sF$!#Ii9T!sc%!#IV5U!s]/0Q7QQ!#?1-f!s^%!#>~2g!s=&XQ7h!-8Z'84!s7$jO!#MM&7k!sM$S8!x,&Q85!sH$m!sY'g04Tk!#>W>!#Zc$i2i1x!s1$iS86!t[&84!xd$b!s+$iS87Q7q!t+$rO1!v=$>g02IaS88Q7zg02KDS89Q16Q5zO1S8:Q5xQ8:Q3dQ5~!s/%O2O3S8;O2S8<O!&'g$YQ1>f0!#7`'!#>\@!&nK$8=!#K3$8>O2S8?O3i2j1b!u4$jS8@!ti%!#8Z+7tQ8<O2O2Q8@Q3}!sB3!$br$S8A!#PT%>Q8AQ8AO3!'IJ2Q7zO2!sq&g02jeS8B!t'+6g02MBS8Cg02MjS8DQ7zQ7<Q8:Q1=Q8;O3S8EO3S8Fg02OAQ7zQ8:!s>$!xx%1>Q8FQ8AQ1>eO3Q!#~}7UQ8=p!#?b&!#ASm!$#&J!#AS$!#AN@fp!%7QX!#AN$?OQ!#?/<!#<O$1Q70!#AK%~Q7J!#>w-bO2S8!#YT&7}Q6yQ6X!#A00oO2S8H!#@59!#jQ$S8IQ6G!#?z01kO2S8!#XR&7|Q6{Q6}!#;+$S8K!#A6A79!t#&L!#?>/8=O2S8MO2!#Cb$!#CU'7v!tF,WO2S8NQ72!t8%O!#@v;c!#@v,S8P!tW9!vH+U!#@y&8Q!#@yEf!#@y%76O4Q!#lm'7xQ73Q7!tf$R!#>/%nQ6ifj!#@|%3!#@|&Q!$%98!$%B17!$%E<!s>%<O1S8S!#s+'8TO!$$]28U!s95VQ!$$k$8V!#4'$Wg02RKQ8D!$$;%!$$V-!sf$!$$V+4z!sA-!+lS$3Q8!vU$XQ69!#I8+!xp/8OQ!wE2!w&+8?!vc-!vR-!wB&!#vW,!#uc+O2S8Y!vq5!#uO$!#uG'8!y>$Z!#uG&Q!#uB$6iO2Q8ZO3dQ!#u2&Q6pQ8W!#u,-!#tm4!uS$O4O2S8[!#tm&Q6u!s^%8[O3dg02XPS8\!yO$>Q!#tfXsO!#tf2LO2S8]!s;2dO2S8^Q7xO4S8_!{%,cO2S8`!w%2p+01\O2S8a!w-$!~{/0O2S8b!{~A1D!{~+c!~b$!#N2-1lO2S8d!{d'!}[-TO2S8e!uV3{!sr+f!}s%gO4S8h!#trFp+!+g/$!se%i!}Y/!#;f@!&|@$8j!}e%JO4Q!#5f-!t&+XO2S8k!tC6@!tC+l!u&%m!tJ/!#3w/d!#3w/n!uDA2V!t#+o!v=&!wV$pQ7IO4S8q!tQ,hO2S8!ya'7|!s?,PO2S8s!w+3w!t#+tO4S8u!|c&oQ8Yfk!|D&4!#th0k1tpB012kQ8CQ8DQ8MQ8EO3Q8?f0O5!#@g&4ULQ8?!uf$6!$3w$8vQ5xQ8vQ5JQ5~!s/%!#3Z$w!w6$!#@\35IQ1IQ8j!#@<%x!$F{$8yO2S8z!#D?%j!#E>%8>!#H~&!w3'5If0!$UG&!sU+`!#@O/5IQ8>!sJ&S8{O2!#@7%8?O2S8|Q7VQ8>Q7WQ8>!#P|~!#P|37XQ7[Q7\Q!#f7BQ!#f0^l!#ONCE!#dyB5F!$OkEQ!#dk/!#dmF!$O@$!$p%$!$H9+1If!%'F$S8}!#jZ$8}!#dx2!$O`KA!~H%~p!#CP&XO!%#h$!#N;$!#e%Y!s+$!#dv~2O2!#Fn'!{&,|!{N+{O3eQ8Cg04VoS90Q8?g04W[Q8v!{>$wO3S91O3S92g04XFQ8?Q!}4$!sz'92Q8{!#Gj>VQ8!s-$fp!#Gop!$GsO!,Xh@2gp!%XBX!#Gj$@!#Gj'!#9c-8mQ!#7K1!#70&!#Ed&xO2S93!#_t&8rQ!#6K$S9!#6N<!#C_BK!#C_0!s+465!#C+%95!#C?396!s957!#CR%97O2O3S98g04YkQ90!$E:+7~O1S99!#C?+!sn$!#CZ+!#Cu-!tD$2O3Q8wO4S9:!#CZ/!vI0_Q!#?Q3Q8z!#CT%O4Q8bQ8g!#d6$!vM&!#CZ2!#C]$fO1S9;!uI+2S9<!#:D6!#Cb/98O2S9=!#Cb18YO2Q9=!#Cb298!#Cb@!u[$O4O2S9>!#Cb-!s^$9>O3dQ!#C]at!#C]3MO2S9?!s;2eO2S9@Q7|O4S9A!#>g+dO2S9BQ8q!#CB-!vH$C!tD>p+!,;1$6;O4S9DQ6G!#P%01mO2S9!#e{'!#AA,UO2S9F!u;3|O!$4w+S9G!$90Hp+!+{e$!tS%H!|l/!#C<@hO4O1S9I!#C<$xO4Q!#FW7YO2S9J!tC6A!tC+KO!#j&>e!#j&LW!sy+L!su39I!#:c$9M!t~%!#GJ/iO2S9N!w-'!#GJ,QO2S9O!w-3x!w--O4S9PO4fpQ9<fl!{{&5!#CA-!#C<+90Q93Q91O3Q8z!#C</ZWQ8zQ!&~[$!#\L4Q5IQ9M!#Bf$9Q!$rj$9RO2S9S!#Bn&S9T!#\/28y!$+P&jO2S9UO2O2S9VQ!sP9i!sE%W!sE$}Q1>Q9W!#\I'9WQ9WO3eQ9Vg04\9Q1iQ8y!#:_$!wv0!#3e$!t:%Q8BQ8y!s3%6!#F3&!u[$3S9Xg04]e!uk'!#;O+XQ9W!#;O>WQ9Ip!#9c&!#;Tm!$\IP!#;O@hp!%lpX!#;O$A!#\;79AQ9B!|l'!#;I09!zc$Y!#;I%O4Q9CQ!~['!zY>!#;L<K!#;L67!#;d9!-oz,S9Z!#;C4[!s95\!#;V&\!#;V$]g04_I!#X&+!#;N/[!#;N/!sA0Z!$Yu0J!t[$S9^!sI&9^O2O3O4S9_!#;i;!vu89S!vj?!#;i2KQ!#;a0`!~d7!#;a0]O2S9a!#;a19<O2Q9a!#;a3]!#;aA_!#;a'b!#;a/]O1Q9b!#;aWVQ6U!#;?$6EQ7vO4S9c!#6c+eO2S9!#VO&9LQ8pQ7C!#W\02O2S9e!s{07yQ6G!#8u$!#}Z'8Q!#{Q+S9f!#}$D!$#>$S9g!{g05!#`v%|O4!x<06=Q7!$?/@f!#9QC6R!tA&h!tA15O2S9i!#WU&7!#=:,!$#G,S9jO4fqQ9`fm!y&&6!#8h88DQ9YQ1jO3Q9S!#8h+Q88Q9SQ89Q!#nU'!$bD$!s/$!|L%kO2S9l!#9/+?!$a=$9m!%-j$Q9m!%'j'26f0!%'d-!uG$7<Q1@Q1=g04`5S9n!s1&^S9oQ1@g04a<S9pf0O1O4O3S9qO2S9rQ1zi2l2bsn10112i00021112l00!s~%g04b<Q5KO1S9sO2S9t!#:I+u!#9w29RQ9l!wK$9ug02mHS9vQ9QQ1i!#xR$!$0z$9R!sR&!uq%!%/y+5IQ55!%/N,9w!#W<%!u{87!tF%f0O2S9x!v--!uL$!uF6!u1+`Q3BQ5S!uW$DQ5LO2Q5S!t62f0!sn@i2m1o!ss$m!u{&9s!x$&9mQ8p!t;,jQ3}Q9mQ9!$YC%!s1$!sE$e!wz+Q!wu$Q!wp$Q9pQ5L!wl%g04cT!wC$O6!xl-!#9#&wO2S9!%:<'O4f@O6!vy$w!vy$f0!#{X%!+_&2!#5p$!wp&8B!w}+6!$R/%9S!#sB+9kO3S9zO3S9{g02i?S9|!{2$:!sA$!#>0$9mg04e:S9}!tq&5Q9{!%;Y+DQ9q!v&$lS9~O5S:!vb%e!v,&!s5$Q9m!#>k;XQ54p!#=#&!#>pm!$t;P!#>k@ip!%{SX!#>k$BOQS:1!#4i59cQ!#7J-!#:w%y!#Fx%O4Q9eQ!#6p&!#4T=Q!$q};7!#>c;80!#>/1:2!#>B3:!#R-$pQ:3O2O3S:4g04f`S:5g04gLQ4w!#>/5!sn$!sT$6!sD399!~p$9kO5S:7!#>,<!v419t!v+:S:8!'^;+!$fI1KQ6eO1S:9O1S::!uH,;O2S:<!#876S:=!#>>/:4O2S:>!#>>2`O2Q:>!#>>2:4!#>>@!ud$O!sx$?!#>>-!s^$:?O3dg04h8S:@!|/$!tb%!to%!}k&yQ9zO3!}++9~!#4A%6w!$fx$cAS:AQ1BO2S:BQ1VQ!s4$g02cjS:Cg04iaS:D!wj$>Q:6f0!#<86!s+-74Q73!#?E%|Q7}O4S:E!#>z+fO2S:!#R9&!#<e1!%A2H!'[[$:!$Nk$S:H!#8h+O!#mw&!#@;-3O2S:I!tq08LQ6G!#?7$!#|e'8oQ!#zq+:J!#@;C!#~-%S:K!u90:G!tS%vO4!zJ06yQ8I!t&%L!#@>;g!#@>,S:M!tG96@!tG&N!tG1HO2S:O!#TZ'!#TA&8Q!#~U&S:P!tO%QO4O5fr!y7'`Q7=O3fnQ1zO5p+027O!+S8&i!#E&%:=O2S:Rf0g02oKS:SQ:RO1O;!#7>%:1Q!|`$!|-7!#3i<!#K]4!#Ko:7!s%4L!#3s-!#|a,S:!#|[3!s$3S:!#|k&:!#|k$:WQ61g04jQS:X!#4F6U!$~F;:T!sA,66!#3R,!/<K%S:YQ!$~E$:Y!t:%ZO4S:[!#4p%!vS$!$tV%4kCS:\!$[x%9sQ6aO3O1S:]!#KX5!vD226!u\7^O2S:_!sd6!#5+-`O2S:a!$tB1:b!#5=6!#5:0WO2S:c!#5:1:<O2Q:c!#5:3!#}qA!v-$!#5:$d!#5:/WO1Q:d!su$!$kT$!#LO<:EQ!#3\-9t!~f':IQ:JO4S:eQ1zQ:QO4S:ffrf0!{W$!{U$!#I&3!$ll&!wV/7:O3O1!|B&:<Q!$lb':Z!$lb,:<Q!$lW5:bQ7>Q:]Q:;Q:^Q:`!$lR%:Z!$`{%:^!$lR':`!$lR%!#J@+iQ!#Iw,!#Fr8!#Io%!s%+!/J\+:g!#J%/pQ!#E,/pQ!#Ir,:hO2S:i!#F\8!#Il&kaS:!%3_'`!#7F9S:kO2S:lO1S:mO2S:!$>h&jS:o!#J<255!#EJ&:oQ9vQ54Q3d!#J7-55!sM&!#J7/:H!#I|>8Q9xQ!ur$!uG@Q!uBBk!zU%pO1O2S:q!#JG6g03>ig04m:S:rQ!uj%sO1!#J[9!t\;!t&+!#JV&:mQ!#JV-!sF+!#JV&:n!#JV':nQ:n!#JV&!xO6g04nW!th$!#J]'oo!s6%!#J],7Q:O!vP$g051!s;-!-_H&:!'=F%g053:g054W!xk<tO!%Xg$!s_$g02D:S:uQ:gQ!%X^$:gg0561!se8p+02EO5S:v!&N1$!&g]%!tI%p!$md$!&gu,!ta+7NQ!tE1!t~/8j!#?-:!sU8:G!sUE!ta+!#@9$g00W[!s\%Q10Q12O1g05;b!so;3!ty8!$:H9!tw<=?!twN!$|q$!s>8L!t,/s!s/'!wx0Q!%]N$:gQ!w`$!wb,!t]'p!%5_$!sn,!se7!#4R-:!%/A+:w!s|3!tl/K!us6p!%2C$!s>8G!vK9>\!vzP@:!sUMp!&NE%!ur0p!%4o$!uG6J!t@9A[!t@F!vtDw!vt,x!vt;g05C7!#Qk=jO5!tB%!&q[1!s$NS:y!#:00!s%~!s%W:xO1!s$~!s$-S:zQ:s!|H$Of?Q!%62$22O1Q5V!}#%O2S:{!#qC%!sA%g05DUQ:yQ:zO2Q:{O3eQ3}Q3xQ:g!sO%!s1$g03=MQ:sO1!sG&1>Q!%hp$:GQ3oQ:z!#3m$S:|!t,&>Q:OQ:|O3eO<!#[[$:H!#[[Bi!#[[/!#=D&!#Pn'iQ9zO3S:}Q9|Q9i!#[H2Q!#[C'6Q:}Q:gQ1DQ:h!#[>%:~O5S;!#<{Ii!{q%O2S;1!#[m+;0Q;1!#[m>YQ:Gp!#Z%&!#[rm!%Q/P!#[m@!tw$!&XGU!#[m$COQS;2Q:ffrQ:a!#FW4!#[,B7!#N&3!s/$62O1S;3!{52;4!{H4;5!#Mh%;5O2O3S;6Q:5g05F3!#[0+!$-a-!si$!sO$7!sD363!#[0+;8!#[0/!#I8$!s2&LQ!#R~1:NQ:n!#RZ'!#RI$O4!+3]+!$-r0:9O1S;9!u8,:O2S;;!#J26S;<!#Li/;6O2S;!$-x2:aO2Q;!$-x3;6!#Li@;!%AK';!$-x/!s^$;>O3dQ!#Zx37!#K2&O!#Zx$:gQ:~!#D^%6wQ!#Zc,Q:CQ!#ZY';7!#ZYC8tQ8s!#ZY$8rQ8!%J\/gO2S;?!w3,9t!w3$!sI/!u=$!%O^08iQ6G!#X\$!$Km'9LQ8kQ!$HZ$O4S;A!#Y`A!$MS%S;B!#X?/4y!#Y`$}O4!#Oa/8aQ8c!t$%C!#Y`;h!#Y`-;D!tG96z!tG&E!sn056!#t>+!$MP'8oQ8eQ8fO4S;!#r}%O5fs!wq'a!#YZ$o!#YZ'8!#YZ3;<O2S;Gf0Q:SQ;GO1O;!#J%&lQ1>!$yn8Z!&+=%!s3$!#57m!%_@P!#52@kp!&fXX!#52$D!$yK-!yB/;CQ!x#2;EQ8p!w^+!wM'fsQ;;!w@$p!&fr$!#UC'!#Mg&!#9+$;!#xq&!#3nC!#:K%l!#_R,!#3v&S;HfrQ!#3O6!#^FH!#704!s8/<!#4^+I!#7'2!s$3S;J!#7;&!$O6$;KQ61Q!#]x'!#76/I!#]x;1;!#]x5!#8b$S;L!#]s%;L!t0%MO4S;N!#7[%!v$$!#Y>1:l!#]n&;!'0f&28O2S;P!#7M3KQ!#7E-QO2S;R!#]>1;S!#7V6!#7S0KO2S;T!#7S1;;O2Q;T!#7S3K!#7SAN!#7S'U!#7S/KO1Q;U!#]>;!ztD!yg&p!#3\,!z|,f0!z{8!#]@9:l!#]@0;;!#]@+;MO!#]@+;;!#]@6;SQ7>Q;OQ;:Q28Q;Q!#]@%;M!#]5%28!#]@';Q!#]@%;OQ4vQ!%Jb'!tZ,p!x\&!%Jg0!sF+!#Cr>mO!%@f&!se&!#5U7]Q!&%O$mp+02lp!#3s&!#5dc!%K,P!#5U@np!&u>X!#5U$G!%/zG}Q6{!#=N%JQ9h!#='-jO2S;V!sU1;Q7G!#:y%WQ9tQ7}!#=_07O2S;X!#5M0KQ6GQ8o!#e$$!zx+!#o='!#p>D!#rr$S;Y!#<;0c!$+F$L!tN/iO2S;Z!sh3!sE+[!$CM&;[Q78Q8LO!$1{>kO!$1{B7!%h[%;\!sk1!zW8n!~_%]O2!#AW$!#sG':N!#sG+!}p$vQ!%Iz&;PQ!#4k2fr!~2&;!#:/-i2n2K!&[P$n!%I{'!|>Hl!|>-S;^!%<L$!$~1::\Q!%IV2!s{8oO4S;_!#AZ$`f0O2O1S;a!%IX=!t#/!vA$1G!s[%b!%I]-;`!tY1UO1S;c!%I[051Q;_Q7YO2S;dg05F_Q;_O1S;e!t;2;d!t3+!%?Z$g05HHS;g!sL051!uY930O4!#~A3!s%~!s%f!$s3+!s$~!s$4S;h!x=&S;iO1S;j!%CG'!%D$$!w$<1O4Q!sc-!%'a$!%'^%!sd%;i!%'u$;l!wz,;kO1S;m!y'&!%'z$5HcQ;iO1f0O4Q;lQ86Q87!yB%!tI92!tI&S;n!%Bx&;o!08a'Q!s<$O3S;pO1g05ID!#9X5b!$c7@3O4O1S;q!t<$!ud$!yk$!|K$p!#8K&!#:<Y!$KlP!#9{?33p!&%[XO@S;rp+02LOQS;s!#:%D8lQ8k!#:%%bQ;\!#7}-oO2S;t!#6|3u!#6|%uQ9tQ:N!#:%0<O2S;v!#7^8!#Qb%S;wQ6GQ;[!s^/8O2S;x!#99;_!#99'y!s;+1`O2S;zQ8i!#:oG8e!sh&{!#9+/;qO2S;|O2Q;W!t_/nO2S;}!us4!#=M$S;~Q8^Q;B!#:h>30!#:h%S<0O2S<1!#:n:8!#=s%<2!#:nD33O4S<3O2S<4O2Q;EO4Q;!%}R<^!vV'<5!#So+O4O4S<6f{Q;Pfw!#:v%@!#Y8,<7g05JbS<8!0<I~!0<I_!+x::!$a`M!#Ba%S<9Q8J!{i%6D!vb53!x'$:!sR&!$au-3B!x@3!s\-4O2S<!%e'%<=Q9t!wd6l!wd+>!y_$7B!tx:~!sM&?Q!&%@-;}!s=&@O4Q6!%h,;32O2S<!#Aj%<B!#D>+6;Q6y!s=&C!|RH6|!vF%!ze-!#6n@!'\o$<DO2S<E!vL,;Q;t!tG&F!vo/AO2S<!%h$;3!{]$!%h$%<IQ!#Fq+;Q78!s=&J!}I@!/&n'<KO2S<L!$baB35O2S<M!ul4!}S:FO4!#F5-!xY-!&$B'<NO4Q6!t?=1O2S<O!sR&P!#F,+6;Q8N!s=&Q!}|'p+01OQ;Pp!'h\$!~#$!'\0,Q!+6i$AQ<L!zm$!w%$!/i_%<EQ!/4o4!uh$!z|$p!#9{%!#;lB!,_u/;Pf0Q!06Y629!}W$!+gi03C!t^$p+03@p+03?p+03!uz$!wq$<p+03Ep+03Dp+03;p+03:f!+F?'2kQ!'f#&fBQ<!/Oa+p+036!#{},p+037!s628!s629O!+Ly?BQ<!+Ly@3Fp!#Q}X!'_B%2_!07/~!07/h!s-$Bp+02@Q<8Q1!#8^~!#8^~!#8^<C!|m&RQ7E!~P-p!&kE$S<SQ<FO4Q!#4O'<I!#7}8k!~J+T!#7}$!%C1:!#9l$S<UQ6GQ!~w%S!t&'PQ!$_X+;Q6=!sQ&!%wtIE!#7NQ!/@e$<WO2S<XO2Q<@!#7=-@O2S<Y!th'!&+{+26O2S<Z!tF-[!tu&[!#7+?!/Bd'<\O2S<]!#7+1<=!#6iEEO4S<^O2O2Q<>O4Q6!%@=&<;!$bp+6;Q7!&?/$S<_!#63-N!#63%!'k=%2R!#636]p!#4N'!#63&X!#639!#6-K!y6$!#636!tT2!#66>Bp!#61>;p!#61&Cp+03:p+039!t+$!#69'!/<D+!tD%<\!#5d/!'wf1!#6LH!'x->2RQ<!+`B@3Ep!#a9X!#6?&^!uX%!#6B~!#6Bcp+02<!#6:~!#6:R!#61c9!#@7&`Q9N!#611AO2S<a!#3P$!#3C-!#61-;V!sf&b!#6#$5!t59!sz'1aO2S<c!sZ&dQ6G!~Z&K!~Z,!%'$+;Q9!#6_&e!#64G9@!#64QD!#64$fO2S<gO2!#7i$!#64'?O2S<h!th'P!v8,5O2S<i!uU6]O2S<j!u&&k!#6A?A!#6A'lO2S<m!#6A2I!#6AED!#F+%<TO4Q6!#:C&<FQ!%,z'6;Q9F!t^&n!#6>-M!#6>%I!#4h%Q!#6>2p+02MQ<mp!#4Y'!#6A&g!#6A9!#6<Kp+02j!#6A:Q!#6AHAp!#6<>:p!#6<&Bp!#6<%38!t+$!#6A'i!#56/QQ<l!#5i/!+/91!#6QH!#6A?QQ<f!#6A@Dp!#pOX!#6A&]!uX%!#6A~!#6A[p+028!#69~!#69I!#60Z;wQ8r!#5w1@O2S<o!#3;$!#3--!#5w/Z!}4&p!~l$6W!#4h8;!$-x%<qQ6G!~-&\!~-,!%V0+;!#`|&S<r!#5jG8^!#5jQ!/gU$<sO2S<t!#B{&!#5j'>O2S<!%aY&<;!#]Q,;Q8a!th&v!#5P?!/iA'<wO2S<x!#5P2B!#5PEC!#5P&bO4Q6!#:;'@Q8dQ;{!#5?-L!#5?%H!#3f%P!#5?6LQ<xp!#3W-2H!#5B$t!#5B9!#hIP!#5B:P!#5BH@p!#5=>9p!#Up'p!#5=%37!t+$!#5B'h!#47/PQ<w!#4j/!+=e1!#5RH!#5B?PQ<s!#5B@Cp!$5LX!#5B&\!uX%!#5B~!#5BSp+024!#5:~!#5:@!#51[Y!#aM0p!+3B$S<y!~Z%!~M/!#S57h!#S5'z!#5;$!#cP0<JQ6G!}`&>!}`-HQ!#^F&!#4q8<?!#4cL!+KC$<{O2S<|!#AH&!#4c'=O2S<!#ly&<FQ:IQ<C!#4R?!+I<&S<~O2S=0!#4R2P!#4REBO4S=!z_$Q<p!#hj-<NQ8JQ<9!#4U-K!#4U%G!~y&O!#4U6KQ=0p!~j/!$<l$Cf>Q<|!#4X9!#uvP!#4X:O!#4XH?p!#4S>8p!#ae/7p+036!t+$!#4X'g!#3M/OQ<~!#4$/2!#481!#4hG!#4X?OQ<{!#4X@Bp!$ByX!#4X&!uN$O!#4X~!#4XLp+020!#4P~!#4P7!#`gd!%@L$S=2!#^W0p!+Bc$S=3!~O%!~B/!#Bc/!%UM$S=!#3t$!#`2'!sS&[Q6G!}Y&!#\r'NQ7wQ!#\a&!#4N9U!~c08~O2S=5!#?{&!#4''<O2S=6!sZ'@Q9eQ<V!#4'?!+\`&S=7O2S=8!#4'2;!#4'EA!#AW&zO4Q<!#bs'>Q7EQ<R!#4$-J!#4$%!+Uo%2N!#4$6JQ=!}t$!~:+!$Ii$!|&$>Q=5!#4'9!$&vP!#4':N!#4'H>p!#3~>7p!#_Z/!#p8'2N!#4''f!~x0NQ=!,o@/3!+a&1!#4;H!#4'?NQ8!-7w@3Ap!$OyX!#4'&Z!uX%!#4'~!#4'CQ<!#AK~!#AK/!#^Nd!#30&9!#\;0p!+j7$S=:!~<%!~/0!#3p,:!#Yc%=;!#3p$K!}p1kQ6G!}I%!#ZL+>Q9EQ!#Z;&!#3p9d!#A@L!0I7$=<O2S==!#?a&!#4;';O2S=!s}+NQ9CQ!#_B$!#4;;!+l}&S=?O2S=@!#4;2F!#4;E@O4O2S=AO2Q=4O4Q<a!sd'TQ9NQ<`!#4>-I!#4>%E!~\&M!#4>6IQ=!~&$!~M+!$e5$!|=$=Q==Q1jQ=A!#4?3!$82Q!#4?:M!#4?H=p!#4:>6p!#]X/!#}L'2M!#4?'e!#34/MQ=?!#3g/!+qK1!#4OH!#4??MQ=!,m8@3@p!$kFX!#4?&Y!uX%!#4?~!#4?;Q9s!#47~!#NA^B!#ZF';v!}i%!}\0!#3h,9d!#3h%!$9q$!#[l'!sS&vQ6G!|s%!#Xd+T!#Xd-!#3h9q!#3hL?!#3h$CO2S=D!#?I&!#3h':O2S=!#hM&<>Q8bQ!#]@$!#3h;<!#3h'FO2S=G!#3h2@!#3hE?!#3h$HO2Q=;O4Q<o!sd'bQ8rQ;w!#3h-H!#3h%D!~,&L!#3h6HQ=Gp!}v/!%Nf$!{f$<Q=DQ1jQ=HQ9s!#3i2!$DpP!#3i:L!#3iH<p!#3d>5p!#\#/!#{&'2L!#3i'!+~H/2LQ=F!#39-2!,-[1!#3yH!#3i?LQ=C!#3i@?p!%TxX!#3i&X!t5$!#3i~!#3i4p+01d!#3cx!#3ZZ:K!$>u&!#@Q+;O2S=I!}h%!}[/!#3g/!'#n%=!$<7$!$:H1<CQ6G!|r%!#Wv+b!#Wv-!#3g9J!#3gL!,2{$=KO2S=L!#>r&!#3g'9O2S=!$lQ&<T!#\6+!#3g;!,0t&S=NO2S=O!#3g2N!#3gE>!#3g$PO2Q=BO4Q<y!sd'pQ6|Q;Y!#3g-G!#3g%C!~'&K!#3g6GQ=Op!$'f/Cp!',\&;Q=LQ1jQ=PQ9sp+01o!#3j0!$QWP!#3j:K!#3jH;p!#3e>4p!#[9/!~d%!t+$!#3j'c!~_0KQ=N!#3j/!,;W1!#3zH!#3j?KQ=!&U6@!#lR$!%yQU!#3j&W!t5$!#3j~!#3j+p+01`!#3bo!#3YZ9g!$:Q&!#3Y+:O2S=Q!}Z%!}M/!#3Y-8`!#3Y%R!#3Y$!&Pg0<VQ6G!|d&!#WO'p!#WO-!#3Y9[!#3YL=!#3Y$SO2S=T!#>c&!#3Y'8O2S=!'L`&<b!#[A+!#3Y;!,Cp&S=VO2S=W!#3Y2>!#3YE=!#3Y$XO2Q=JO4Q=!'B3&<zQ6EQ=2!#3Y-F!#3Y%!,='%2J!#3Y6FQ=Wp!$$~/!#Z?$!wn$Q=TQ1jQ=X!#3Y%np+01j!#3\-!$^0P!#3\:J!#3\H:p!#3W>!~G$!#Zj+!#vm'2J!#3\'!,HW/2JQ=V!#3L/!,HE1!#3lH!#3\?JQ=!$s@@!#kY$!&BXU!#3\&V!t5$!#3\~!,E5$\!#3Tf!#3K[HQ!$7h%!#3K+9O2S=Y!}L%!}?/9tQ<!{m$!#X~+!sB&eQ6G!|E%!#VK+z!#VK-!#3:9k!#3:L<!#3:$ZO2S=[!#>6&!#3:'7O2S=!$'%'p!#Zc+!#3:;!,S>&S=]O2S=^!#3:2T!#3:E<!#3:$_O2Q=RO4Q=:!sd&=4Q9@Q=!#sZ/E!#3:%A!}P&I!#3:6EQ=^!}A0!#Y;%!w]$Q=[Q1jQ=_!#3:%mp!,&,&e!#3=+!$}XP!#3=:I!#3=H9p!#38>2p!#Yh/!#uR+I!#3='!,X$/2IQ=]!~u0!,Wn1!#3MH!#3=?IQ=!0Kr@!#jn$!&NjT!,WN&!$m3$!19@yp+01X!#35]!#3+Z8i!$5&&Q;x!}1%!||0tQ;uO!#X5/!sB&r!~w$R!#UZ-=4!#UZ-!~w:v!~wM;!~w%`O2S=a!#=T&!~w+6O2S=!$6n&<z!#Yr+!~w<8!~w+cO2S=d!~w3b!~wF;!~w%eO2Q<2!#\5$!us&;!$ng+!~w'D!~w&@!}2&H!~w7DQ=d!|{0!#XJ%p+028Q=a!~w$e!~w&lp!,5y&dp+01`!~z'!$^PP!~z;H!~zI8p!~u?!~k$!#Xy+!#tI+!,c|'2`!}o0HQ=c!~J0!,lz1!#32H!~z@HQ=!0=m@!#iR$!~uQp+02U!~z'T!t5$!~zqp+01T!~rU!~i\L!$lK&Q;X!#GQ%!|n-9tQ;~!~i%!%<V0<QQ6G!{t%!#T\'=;!#T\-!~i:C!~iM!,p6$=fO2S=g!#='&<!#Lu&=4!#Xg+!~\<!,mz&S=hO2S=i!~\3p!~\F:!~\%jO2Q;uO4Q=!$r@&=BQ6~Q:K!~\/CQ;Pf~!|i&G!~Y7CQ=i!|Z0!#W<%p+027Q=g!~Y$j!~Y&kp!,AO&cp!,Rt&[!~\%!$ZmP!~\;G!~\I7p!$nzB!#M-,!#rf+G!~\+_!}Q0GQ=h!~+0!,xh1!~lI!~\@GQ=!$O8A:p!~WTp+02T!~\'S!t5$!~\ip+01P!~TL!~K[7y!$gj&Q<Z!|]59tQ;y!|]$<!$1;1_Q6G!{c&3!{c-!#SN+!~K:V!~KM9!~K%kO2S=l!#<W&<<!t<';!#WY+!~K<!-#j&S=mO2S=n!~K3z!~KF!%KX$=oO2Q;~O4Q=!&Uv&=JQ6JQ9g!~K/BQ;Pf}!|X&F!~K7BQ=n!|I0!#V-%p+026Q=l!~K$o!~K&jp!,Lo&bp!+3M'p!,rp%!$VzQ!~N;F!~NI6p!$k=B!#LB,!#qK+!-+Z'2!-+Z/2FQ=!/zx/2!-+H1!~^I!~N@FQ=!,]]@!#g,$!~IQp+02!-+$&!%7~$!1nKap+01L!~FC!#US[DQ!$cf%Q<i!|O59tQ<5!~=%a!|#1n!~=$~!#RQ/J!#RQ-!~=:e!~=M8!~=%pO2S=q!#<8&<!#Vv&=B!#V\+!~=<!-7%&S=rO2S=s!~=2=4!~=F8!~=%tO2Q;yO4Q=!#LO&=RQ<cQ9H!~=/AQ;Pf|!|G&E!~=7AQ=s!|80!#U1%p+025Q=q!~=$t!~=&!#U1$p!,`:&]p!,u=&!z&$!$SuS1Q!~@9E!~@I5p!$g<B!#Kc,!#oy+!-;t'2!-;t/2EQ=r!}h0!-;b1!~PI!~@@EQ=!/~z@!#?d$!~;Qp+02!-;B&!%C;$!2%~Yp+01H!~8:!#Hk[c!$`E&Q;@!|A6tQ;\!~/%o!s^0;{!~/$y!#Qa/R!#Qa-!~/:r!~/M7!~/%!}F$v!#;t&<!$V[&=J!#Ul+!~/<4!~/+wO2S=!$bJ2=!$GqF7!~/%yO2Q<5!#Wv$!uB&2Q!%ET,!~/%@Q;Pf{!|6&D!~/7@Q=x!|#0!#TA%p+024Q=v!~/$y!~/&!#TA,p!,}G&Xp!,P>%!$QLT!,Yp%!~27D!~2I4p!$d+B!#K<,!#nO+D!~2+\!}#0DQ=!$bj/2!-VC1!~BI!~2@DQ=!/yy@!#?H$!~,Qp+02Q!~2'P!t5$!~2Qp+01D!~&1!}y\I!%CL&Q:I!|359tQ;W!}y%y!}A19Q6G!{9%!#P~'<2!#P~-!}y:Q!}yM!-Xd$=zO2S={!#;X&<!&|o&=R!#T|+!}y<!-VP&S=|O2S=}!}y3!$mEF6!}y%~O2!%R@$!%Dg';u!%bo+O4O4f~Q;Pfz!{z&C!}v7?Q=}!{k0!#S^%p+023Q={!}v$~!}v&!#S^2p!-?K&!y]$!$O?S!-Sx$!,zT$!}y5C!}yI3p!$aMB!#Jj,!#m3+C!}y+[!|n0CQ=|!}I0!-Wb1!~1I!}y@CQ=!0%T@!#?%$!}tQp+02P!}y'O!t5$!}yIp+01!%A8$!#S'[F!%=f&Q9e!{z59tQ;!%<-$!#Ri'!}0&RQ6G!{$%!#PC';u!#PC-!}h:_!}hM5!}h$>0O2S>1!#;9&<!#I&&<2!#TA+!}h<2!}h'>2O2S>3!}h3J!}hF5!}h$>4!%Z5&!%?K';~Q6[Q7y!}h+}Q;Pfy!{i&B!}h7>Q>!{Z2!#R{$p+022Q>1Q1jQ>4!}h&!#R{:1!yL$!$LhS!+_K3!}k3!%MAI2p!$_5B!#J@,!#k|+!%MD+!-l]/2BQ>!-790!-b_1!}{I!}k@BQ>!,}Q@!#>b$!}fQp+02!-l'&!%cx$!%MMAf{!}`$!#RERK!%91&Q9C!{i59tQ;E!}W%:!|w1`!}W$W!#O]-;~!#O]-!}W:n!}WM4!}W%5O2S>6!#:o'!$6l&;u!#S[+!}W<!-ha&S>7O2S>!$h/2=R!}WF4!}W%9O2!%fG$!%:n';yQ<jQ9D!}W+|Q;Pfx!{U&A!}W7=Q>8!{F1!#R=$p+021Q>6!}W$9!}W&!#R=:1!y8$!$JVS!-i,$Ip!/Eb&AOO!u$%0!u$5!}W?1p!$\MB!#Ih,!#jw+!-mZ'2!-mZ/2AQ>!$hL/2d!}72!}gH!}W@AQ>!/_\@!#>@$!}RQp+02!-m$&!&%b$A!}W9fwQ5a!}F&<!xz-<Q<!vi2!#M0$p+020Q;|Q1jQ<!#7S&!#M0:1!t[$!$CfS!-1G%p!,vO'OO!%jB<>:!x}2w!x}/0p!$UaB!#Do,!#eN+@O<S>;!y$&X!wu0@Q<!/vP/2!/3N1!y8I!y$3S><!t42;qQ;rO4S>=p!&-h&@O1O2S>>O2S>?O2S>@O2S>AO2S>B!&2|%EQ>:O2Q5aQ29Q>Bg03;J!xO$!v6%>AfkQ5aQ>;Q>@fGQ5!w]$XQ>?fc!s>$<Q>>f_!s1$!tF0fFfZ!#3P&!s$O!%xe3Q!%xB~!%xBK!%wB%Q<7ORe!,NU%n!&T5$!s2-n!s>1012nQ!%|h%^!+'b@;a!+'b=;b!+'b-!&'[-;c!+'b0;dQ!&'>,;!+'b%!&'%';j!+'\%!s4%k!%~3,!s:'i!+C7$>C!s7'm!&#,,g05K<!%~X+>CQ7nQ7oQ;oQ;pQ!+Ai'!%z]$!%tV$R!}:7O!{>$Eg05K^Q<3!ud$!'gH~!'gH353Q<^!&$@$>!,p}&<^O!,NN&!&%|$!,[<'!#<67G!&%%%O!'dl/S>E!'hA557Q4Uf8!+OL$>F!+OL~!+OL2g0473!z+$`O2!+OV/Q7aO7S>G!'hs'>G!,QuC>!+Mu&1\Q1af0O2Q!+Mr&!s8%1O2!+My$!3<\$!'gy-S>If0!vk:L!#9n$]O!,A,-!'g/$!'gA$!'geR!,AEr!z[~!z[4>DQ!y\=Q!yU%!,8KB!+Uf]!+?p&!,Y&F!+UP'!,91>!'n?'GO2Q4\!,991!xT~!xTSO5O1!z@&!#8&Gn0112j01!&Ha$f0O1!sJ-jOBQ:mg05MBQ:k!+GT~!+GTPQ>HQ!}@$=1p+02S!}%0!+A'~!+A'MO6OBi2o3sf!ya%o!#9O%:1Q!'0[/Q6nQ:_Q!'/>2!'Nc73eOBOB!su%!s-;!s+$!+BKA!xc:!sJ%jOBi2p3Kh!'tm$pi2q2K!vy%qi2r2H!,xP$ri2s2Hb!s2$si2t2RD!s2$!,yy$ti2u2S!,e=$ui2v3_H!,i4$vi2w3_H!+A&$w!+AL$!+AJ'1012!u{&!sF$_i2x2_!+H/$x!sREy4Hac!3?D$y!sT+1!sT3i2z1!xb%zi2{3Hp!+Z2${i2|3Hhd!s3$|!t;E}2FR!s2$}!sR'1!sR<~2HB!s2$~!te=!sR&302HIpB0130!sRE13H!3B+$31!sSCfl!&q'$!s2$!sRBp+01H!sU51!sU;B012!t|8!',M$!sL-1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLHB!sLCi325HdirrpB0132i334Hdi!s4%3i344Hsz!s4%4i353Hsz!s3$5i365Hself!s5$6i373HA1!s3$7i383HA!t/$38!t5$Ci392Pm!s8$9i3:4pad!sS%:i3;4pad!sT%;i3<3rst!s3$<i3=4pa!s4&=i3>3eo!t>%>i3?3how!s3$?i3@4skip!s4$@i3A5star!s]%Ai3B4out!sC%Bi3C3in!s3%Ci3D3nx!sN%Di3E3Bud!s3$Ei3F3s1!tp%Fi3G3s1!to%Gi3H2s9!s2$Hi3I2s!uW$3Ii3J2s7!s2$Ji3K2s6!s2$Ki3L2s5!s2$Li3M2s4!s2$Mi3N2s3!s2$Ni3O3s2v!s3$Oi3P3s2o!s3$Pi3Q3s!']O$3Qi3R3s0!s3%Ri3S3ra!s3%Si3T2!vE&Ti3U2Σ!s2$Ui3V3Σ!u0%VpB012fi3W1s!s7$Wi3X1!#6Q$Xi3Y2l!ss%Yi3Z2!vM&Zi3[2g!s2%[i3\2s!s2%\i3]1O!s1$]i3^2O!t1%^i3_1g!s1$_o").
Qed.

(** From deflateEnd's return (0x8b0c4): out's check passes; a0 := out; jal free. *)
Lemma gwA_aD : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b5e4 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b5e4 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 56). hb (addr (g_self g) + 56).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0e0 (free(out)'s return, or a direct handle): in's check passes; a0 := in; jal free. *)
Lemma gwA_pO : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
    s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself
         (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
          HB & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 48). hb (addr (g_self g) + 48).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0fc (the buffers gone): a0 := the state block, a1 := 0, a2 := 0; gz_error(state, Z_OK, NULL).  What the
    gz layer owns is reordered for gz_error's statement (the message, then the path). *)
Lemma gwA_wE : forall (g : G) (O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) (Pa0 : word -> Prop) ms,
  gw_atP 0x9b61c Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
               (wz 2147450880) s2v (addr (g_self g)) O0
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
               sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using Hlaws client.
  intros g O0 sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm Pa0 ms
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof (gwI_perm sp tp lo c s m Σ0 O0 _ ((g_self g, GZ_STATE_SIZE) :: msg_allocs g
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Σ st m1 HI
                (perm_skip _ (Permutation_cons_append (msg_allocs g) _))) as HI'.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ HI') as KI. clear HI HI'.
  do 4 zstep.
  unfold keep in Khd, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; [reflexivity| split; reflexivity]|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** What deflateEnd's call needs of a compressing handle with buffers (PGzclose_rB's [gc_iend_pre], for the
    deflate state). *)
Lemma gw_dend_pre : forall (g : G) (pi po : ptr) (d : DS),
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  owned (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) ++ dblocks d
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
               :: fp_of addr (dblocks d))
       [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
        (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
  /\ owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)]
  /\ Forall (fun iv => addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= addr (g_self g) + GZ_OFF_STRM)
       (fp_of addr (dblocks d))
  /\ Forall (fun iv => 0 < fst iv) (fp_of addr (dblocks d))
  /\ (forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), zlen (snd (g_path g)) + 1)
                                :: msg_allocs g) ++ dblocks d) sp'
                    [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
                     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))])
  /\ (forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (owned (Some g)))).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g pi po d Ez Ein Eout Hsz Hdisj Hrng.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hdb : forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Dpath : Forall (fun jv => addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) <= fst jv
                                    \/ snd jv <= addr (fst (g_path g))) (fp_of addr (dblocks d))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply gw_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  split.
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  split.
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply gw_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply gw_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  split.
  { apply Forall_cons; [| apply Forall_nil]. exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  split.
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  split.
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hdb _ Hj). }
    exact (proj1 (R _ Hj')). }
  split.
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
      split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|]. cbn [fst snd]. lia. }
  intros iv Hiv. right. exact (Hdb iv Hiv).
Qed.

(** From free(in)'s entry (what the gz layer owns: the state block, in, the path and the message) to gzclose_w's
    post: free(in), then the tail. *)
Lemma gw_freeinA : forall (g : G) (pi : ptr) (n : Z) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: (pi, n) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gfree gops (Some pi)) st
    (fun _ s' cf' => implMA bsegs node nstep obsF (gw_tail g rv) s'
                       (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf') cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi n f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI ltac:(left; reflexivity)) as (_ & _ & HAst1 & _).
  (* free(in) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) pi n)
    as HFi.
  rewrite Hcpc_f in HFi.
  eapply implMA_callAu0.
  17: exact HAe.
  { exact HFi. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_i|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta.
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply gwA_wE.
    eapply (gw_RtoP 0x9b61c _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b61c _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02
                Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_tailA g f file rv CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp
           Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From deflateEnd's entry (a compressing handle with buffers) to gzclose_w's post: deflateEnd, free(out), then
    free(in) and the tail. *)
Lemma gw_dendA : forall (g : G) (pi po : ptr) (d : DS) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt start skip how eof past rst ni no ti to ao : Z)
    (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gd_end gops d) (fun _ => gret gops tt)) st
    (fun _ x1 y1 => implMA bsegs node nstep obsF (gfree gops (Some po)) x1
       (fun _ x2 y2 => implMA bsegs node nstep obsF (gfree gops (Some pi)) x2
          (fun _ x3 y3 => implMA bsegs node nstep obsF (gw_tail g rv) x3
                            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) y3) y2)
       y1) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi po d f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt start
         skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall
         Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8 HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (gw_dend_pre g pi po d Ez Ein Eout Hsz Hdisj Hrng) as (EO & HKx & HOS & HSEP & HIP & HKO & Hdb).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & (Hpcs & ZS1 & ZR1)).
  pose proof (gwI_eqO _ _ _ _ _ _ _ _ _ _ _ _ _ EO HI) as HI'.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _).
  (* deflateEnd(&state->strm) *)
  rewrite (gbind_mbind _ _ (gd_end gops d)).
  pose proof (HDEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                     :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                (addr (g_self g) + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d (gz_live g) p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia) HIP)
    as DC.
  rewrite Hcpc_d in DC.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact DC. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI' Htp). }
  { split; [exact ZS1|]. split; [exact ZR1|]. split; [reflexivity| exact (HKO _)]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros rc st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  apply implMA_gret. cbv beta.
  (* to free(out)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gwA_aD g (owned f) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gw_after 0x9b5e4 _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ rc ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI' FR Hfr2 Hsp02 Hlk2 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_OFF_STRM. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  destruct Hat3 as (m3 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & Hcs3).
  pose proof HI3 as (_ & _ & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI3 ltac:(left; reflexivity)) as (_ & _ & HAst3 & _).
  (* free(out) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) po (zlen (b_data (g_out g)))) as HFo.
  rewrite Hcpc_f in HFo.
  eapply implMA_callAu0.
  17: exact HT3.
  { exact HFo. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_o|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Hvs)) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros u st4 cf4 (Σ4 & HT4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
  cbv beta.
  (* to free(in)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ4
               /\ (length (rt_live RT Σ4) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gwA_pO g (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi)
              (addr po) start skip how eof past rst pad0 pad1 _ ms HA0 HA1 ltac:(left; reflexivity)).
    eapply (gw_RtoP 0x9b600 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m3 Σ0 Σ4 st4 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b600 _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ0 Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr4 Hsp04
                Hlk4 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec3) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m2 Hk2. eapply (gw_path_keeps m3 m2 _ _ _ Hcs3 _ Hk2). Unshelve. right. right. left. reflexivity.
    - split; lia. }
  intros ms5 c5 Hat5 HT5.
  exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ4 st4 (fun _ => True) (cfg_model cf4) c5 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt (addr pi) (addr po) start skip how eof past rst pad0
           pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs4 (eq_trans Hvs2 Hvs)) Hfk
           Hcr Hlvr mat_stable_true fdfs_only_true
           ltac:(eapply asta_mono; [exact HT5|]; intros x <-; exact Hat5)).
Qed.

(** From the test on size at 0x8b098 (the handle [g] after gz_comp, the result so far [rv] in s2) to gzclose_w's
    post: the buffers, then the tail. *)
Lemma gw_restA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_WRITE -> msg_ok g -> fresh_ok g ->
  in_int rv ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gw_bufs g) (fun _ => gw_tail g rv)) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start
         skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmode Hmok Hfresh Hrv Hfields Hdisj Hrng HA8
         Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd HA.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  pose proof Hfields as (Fin & Fout & _).
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - (* no buffers: gz_error at once *)
    destruct (proj1 Hfresh Hsz0) as [_ Ezn].
    assert (EO : owned (Some g)
                 = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
    { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
      replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
    unfold gw_bufs. rewrite Hsz0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    apply implMA_gbind. apply implMA_gret. cbv beta.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
             (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
                (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
                ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
             cf Hms HA).
    { intros ms Hat.
      eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt inp
                                outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
      intros ms1 H1.
      eapply evt_cut; [exact (gwA_wZ g _ _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _
                                ms1 Hsz0 H1)|].
      intros ms2 H2.
      eapply gwA_wE.
      eapply gw_atP_conv; [exact EO| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_tailA g f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp
             outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil
             Hvs Hfk Hcr Hlvr Hms Hfd).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - destruct (Fin Hsz) as (pi & Ein & Einp). subst inp.
    destruct (Z.eq_dec (g_direct g) 0) as [Hdir0|Hdir].
    + (* compressing: deflateEnd, free(out), free(in) *)
      destruct (Fout (conj Hsz (or_intror Hdir0))) as (po & Eout & Eoutp). subst outp.
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      rewrite Hdir0. replace (0 =? 0) with true by reflexivity. cbv iota.
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
      * (* no deflate state: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
      * apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. rewrite Ein, Eout.
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
                 (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
                    (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11
                    (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                     /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
                    (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                               /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM)
                                    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                               /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d))
                 cf Hms HA).
        { intros ms Hat.
          eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                    (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
          intros ms1 H1.
          eapply (gwA_wD g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9
                    s10 s11 _ nxt (addr pi)
                    (addr po) start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1 ltac:(left; reflexivity) Hsz ltac:(lia)
                    Hdir0).
          eapply gw_atP_conv; [reflexivity| exact (fun H => H)| | exact H1].
          intros m1 (Hc1 & Hz1 & Hq1). unfold gz_zstate in Hq1. rewrite Ez in Hq1. destruct Hq1 as (Hq1 & _ & _).
          exact (conj Hc1 (conj Hz1 Hq1)). }
        intros ms3 c3 Hat3 HT3.
        exact (gw_dendA g pi po d f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
                 m lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0
                 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8
                 ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
      * (* an inflate state on a write handle: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
    + (* direct: free(in) only *)
      destruct (proj2 Hfresh Hdir) as [Eout0 Ezn].
      assert (EO1 : owned (Some g)
                    = (g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                      :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
      { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ezn, Ein, Eout0.
        replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
        destruct (g_msg g) as [[p bs]|]; cbn [app]; rewrite ?app_nil_r; reflexivity. }
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hdir). cbv iota.
      apply implMA_gbind. apply implMA_gbind. apply implMA_gret. cbv beta. rewrite Ein.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
               (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
                  (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                   /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                  (head_cells addr g nxt (addr pi) outp start skip how eof past rst pad0 pad1)
                  (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
               cf Hms HA).
      { intros ms Hat.
        eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
        intros ms1 H1.
        eapply evt_cut; [exact (gwA_wI g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5
                                  s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1
                                  ltac:(left; reflexivity) Hsz ltac:(lia) Hdir ltac:(lia) H1)|].
        intros ms2 H2.
        eapply (gwA_pO g (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi) outp
                  start skip how eof past rst pad0 pad1 _ ms2 HA0 HA1 ltac:(left; reflexivity)).
        eapply gw_atP_conv; [exact EO1| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
      intros ms3 c3 Hat3 HT3.
      exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 c s m lo nxt (addr pi) outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv
               HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
               ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
Qed.

(** ** The front: the pending seek, gz_zero, gz_comp *)

(** No head cells (a callee's entry carries the handle in [gzf] instead). *)
Lemma gw_cells_nil : forall (m1 : mem) (A : Z), 0 <= A < 2 ^ 63 -> rw_cells bsegs m1 A [].
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 A H. unfold rw_cells, cells_at, bytes_at, wr_at. cbn [cells_wf cells_bytes cells_size length Z.of_nat].
  split; [split; [exact I|] |]; (split; [lia| split; [lia| intros i Hi; exfalso; lia]]).
Qed.

(** A callee's return with its memory and a0 named. *)
Lemma gw_atR_pin : forall rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (P : mem -> word -> Prop) ms,
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  exists m2 a0, P m2 a0
    /\ gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11
         (fun m' a' => m' = m2 /\ a' = a0) ms.
Proof using.
  intros rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & Hfc & HI & FR &
          Hk & HP).
  exists m2, a0. split; [exact HP|].
  exists m2, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact FR|]. split; [exact Hk| split; reflexivity].
Qed.

(** What gzclose_w does once it has called gz_comp (the result so far [rv1]): the buffers and the tail, the result
    the handle's err if gz_comp failed. *)
Definition gw_comp_k (rv1 : Z) : G * Z -> M St (option G * Z) :=
  fun y => match y with
           | (g2, r2) => gbind gops (gw_bufs g2) (fun _ => gw_tail g2 (if r2 =? -1 then g_err g2 else rv1))
           end.

(** 1.4: the ghost seek is (skip <> 0) (gz_ok): a zero ghost seek is a zero skip, and a nonzero one a nonzero skip. *)
Lemma gw_skip0 : forall g : G, gz_ok g -> g_seek g = 0 -> g_skip g = 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [apply Z.eqb_eq; exact E | discriminate Hs].
Qed.

Lemma gw_skipne : forall g : G, gz_ok g -> g_seek g <> 0 -> g_skip g <> 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [exfalso; apply Hs; reflexivity | apply Z.eqb_neq; exact E].
Qed.

(** From gzclose_w's entry, a writing handle with no seek pending: the frame pushed, s0 := the state block, the
    shadow base in s1, mode and seek read behind their checks; s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_wN : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g = 0 -> Bud ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
               (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof Hf1 as Hf2. destruct Hf2 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & _).
  unfold gz_head in Hhead.
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skip0 g Hgok Hseek) as Hsk0.
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; seek = 0: to 0x8b010 *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep.
  lazymatch goal with |- context [bv_eqb ?x ?y] =>
    let Eb := fresh "Eb" in
    assert (Eb : bv_eqb x y = true) by (rewrite Hsk0; reflexivity); rewrite Eb; cbv iota end.
  (* li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  do 4 zstep.
  unfold keep in Kf1, KI.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** From gzclose_w's entry, a writing handle with a seek pending: as [gwA_wN] to the seek, then seek = 0 stored
    (GzBS/GzWalkAS's [head_storeA]), the skip's shadow byte read after it, gz_zero(state, skip). *)
Lemma gwA_wK : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g <> 0 -> Bud ->
  evt bsegs (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
               s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client Hstk_rt cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. pose proof Hgok as Hgok0. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (Henv1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof (keep_intro _ Hf1) as Kf1. destruct Hf1 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skipne g Hgok0 Hseek) as Hsn.
  unfold gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; skip <> 0 (1.4: no store of seek; gz_zero reads skip itself) *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep. br K4.
  (* mv a0,s0; jal gz_zero *)
  do 2 zstep.
  unfold keep in Kf1, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** gz_zero's return (0x8b008), done (0): s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR0 : forall (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 <= A < 2 ^ 63 -> Bud -> (forall m2 a0, P m2 a0 -> a0 = gzw 0 /\ Pm m2) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK) A O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Pm P ms HA HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hpm]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hpm) as Kpm. clear Hpm.
  (* li a1,-1; beq a0,a1: not taken; li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  zstep. zstep. first [if_lit | br K1].
  do 4 zstep.
  unfold keep in KI, Kpm.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; exact HA| exact Kpm].
Qed.

(** gz_zero's return (0x8b008), failed (-1): s2 := the handle's err, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR1 : forall (g1 : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St)
    (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (P : mem -> word -> Prop) ms,
  In (g_self g1, GZ_STATE_SIZE) O -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw (-1) /\ gzf st m2 A (Some g1)) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw (g_err g1)) A O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud []
               (fun m3 => gzf st m3 A (Some g1))) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g1 A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud P ms Hself HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hf2]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof Hf2 as Hf3. destruct Hf3 as [[Hfile Hrel] Hok]. cbn in Hfile. subst A.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]]. clear Hok. unfold GZ_STATE_SIZE in Hhi.
  gz_ok_parts Hgok.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g1) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g1) + 120). hb (addr (g_self g1) + 120).
  clear Hacc.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hh & _).
  unfold gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hf2) as Kf2. clear Hf2.
  (* li a1,-1; beq a0,a1: taken, to 0x8b040; the check on err passes; s2 := err *)
  zstep. zstep. first [if_lit | br K1].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  (* li a1,4; mv a0,s0; jal gz_comp *)
  do 3 zstep.
  unfold keep in KI, Kf2.
  rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf2].
Qed.

(** gz_comp's return (0x8b020 from the call after s2 := 0, or 0x8b064 from the one after s2 := err): s2 := the
    handle's err if it failed; the check on size passes; to the test on size at 0x8b098. *)
Lemma gwA_cR : forall (g2 : G) (rac r2 rv : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop)
    ms,
  rac = 0x9b540 \/ rac = 0x9b584 -> (r2 = 0 \/ r2 = -1) -> In (g_self g2, GZ_STATE_SIZE) O ->
  0 < addr (g_self g2) -> addr (g_self g2) + 248 < 2 ^ 63 -> in_int (g_err g2) -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw r2
     /\ rw_cells bsegs m2 (addr (g_self g2)) (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
     /\ Pm m2) ->
  gw_atR rac (wz 2147450880) (gzw rv) (addr (g_self g2)) O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880)
               (gzw (if r2 =? -1 then g_err g2 else rv)) (addr (g_self g2)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
               s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  ltac2:(KReplay.run1z (kr_t_PGzclose_wB ()) [] "#9@2p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g00>Kp,3ptrp,2DSp,2ISO3g000dS10Q!s%$g01\1S11g00W;S12!sV%Q10O2S13O1S14Q14g007;S15g007^S16g001`S17Q!s%1g002jS18O1O1S19O1S1:!s2%;O1S1<O1S1=O1S1>Q!s%&0p,2Clp,2StQ1>g008hS1?Q15Q16Q1:O1S1@O1S1AO1pB1000S1BQ1Bg009JS1Cp,2RTO1Q!s0+!sp'!s%Gp-!uz&!s%:1Q1AO1S1DQ1DQ1Bp-0!tQ%Q1B!sd%!s5%!s+%g02[:S1Eg03OQS1Fg000JS1GQ10f[g001BS1HQ!vP8ES1I!s4$!s+2!s//!vj$JO1!s$,S1K!s,%L!s6'MO1S1NO1S1O!sK,PO3Q!tT&Q!tO,I!tU1IQ!sl%S1QO1S1RO1S1S!t9/TO3O2Q1F!sq'g01?JS1U!t',g0283S1VQ!xl$3O2g003OS1WQ13g00QSS1X!yr+g049AS1Y!z[3f^O4g01m\S1ZO4fYO3g01@[S1[Q1Up,4addrQ!s]6_O4O1O2Q1[g01;KS1\!sS>`O4O1Q!wS0I!s%-!z{&]O1S1^O1S1_!u},`O2g01A`S1a!sg'!sU&b!s6$IQ1_O1S1cO1S1dO2S1eO2g05N_g05A[S1f!t\4aO4O1fD!yj%f:f1f0!vZ$BhS1g!v{$>f1g0448S1hfdO1O3Q1gg02A?S1ig00AKS1jf2!ug>fO4O1S1kg04?GS1l!sG3!sa&fffGfFfEfDfCfBfAf@f?f>f=O@S1mO4f<f2O1O2O2!{W%i202a0pB1120i212m2!s2$1g05PAfcg00DbS1nQ1=Q!{_7!s%@I!s%@!v|$o!z]/p!s3,!s$AS1qO2S1rQ1hfaO1!vS>d!w^$`f_g004FS1sQ12!~w%O2S1tO1S1uf^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGf9f8OQg01DjS1v!xa$BQ1v!#4?&!s/~!s/Gg008<Q16!w&$!{@,wO1S1xQ1>O2S1yQ1y!sZ$!#7F$;O1S1zO1S1{Q1{Q!zo&EfKg01o@S1|g020ZS1}Q!xw$fvO2S1~!s3%Q1\g00GmS20Q1=fqO2Q1V!sy%21O2S22O2fpfo!zE%!sZ%!wv>w!~a'rf=f<f;f:f9f8f7f6Q1hftO1fbfaf`f_!w{-5f4f3f2OOf1Q1~f0g00=iS23Q1>O1S24fAg0224S25Q1jO1O7!}2&0J:S26f0O1!s5$3f?S27fqfofnfmflfkfifsfrfhfgfAO<!v6$iQ1jfAQ22g003fS28g02B]S29g039mS2:fcO1Q28Q29Q2:fd!s3/e!s3/fO1Q1sQ29O1O3!s$&4!tV$5QnS2;Q1jQ1ufjfAO4fLfAf=O2!s$,i222fcpB012!s4$31F!s3$3O2i242t6!s4$4O2i252t5!s4$5O2i262t4!s4$6O2i272t3!s4$7O2i282a7!s4$8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a!sl%;O2i2<2a!sl%<O2i2=2a2!s4$=O2i2>2a1!s4$>O!s<%0O2i2?2t!s4%?O2i2@2t!sJ%@O2i2A2t0!s4$A!sX&1g00NLS2<Q1jg04=ZS2=!#8F9QO1S2!xc$?!#33,2@!#7#$!zo+Q1k!sg1wO1S2AO1S2BO1S2CO1S2D!w0%Q1rQ1hg01h5S2E!#;;$OaS2FfdQ!#;m&2Q!#8`5fO4fcn010!s#$2000!z#$k!{#6!#3zCQ1mf<OQf:O3f0!#3t~!#3tSQ!#3R+!#3B0MQ1|Q!#38'xO2S2G!wG,!#33$sO2Q!#3'$HO2frfq!#3'Iy!#3'?vO1fdfc!w-2!#3'-2Gf0Q24fAQ!~q1Q!~l+Q27fsfqfp!~k&kfuftfjfi!~g4H!~>>!s3+g!s3/h!~X:Q!~S+l!~S$N!~S3!{t$!s-'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<O!}d+!s-$!}^-!s-$?!s-&@!s-&AO2!z3~!z3K!z<CN!z<0yO2S2I!z<3t!z<+JO2fsfr!z<JzO4O1S2K!z?<wO1fe!zA4!z?0I!z?%B!z?@t!{y$!zA%lfvfufkfjfB!z?/BQ2J!z2K!s3+i!z?DmfBO4fOfB!z?~!z?\Q2<Q1jQ2=Q!#8#3!w|>j!w|%LQ!#8#0Q2EQ10Q2Ffh!#7u@jO4fg!#7u32Lff!xZ4!#DyCQ!#I3<j!#E=,!#I;,O@f@OQf>!#8N$!}/~!}/cP!}/0{O2S2M!}/3v!}/+NO2fuft!}/J|!#8E?yO1fg!wT4!}+0M!}+%D!}+@vft!~k$qfpfnfxfwfmflfD!}+/DQ2N!|j>!s3+j!s3/k!}+DofDO4fQfD!}+~!}+V!z'~!z'bQ!z'0|O2S2O!z'3w!z'+PO2fvfufA!z'H}!z'@zO1fh!z,4!z'0O!z'%E!z'@w!{e$!z,%ofyfxfnfmfE!z'/EQ2P!yvK!s3+l!z'DpfEO4fRfE!z'~!z'T!#8%Xn!#8%$Q!#8%;l!#8%@nO4fk!#8%4Qfjfi!xT2!#I-0!#815!#8%=n!#VH5FfEO@fDOQfB!#8%~!#8%G!|s:S!|s0~O2S2R!|s3y!|s+SO2fxfwfC!|sGp+01@!|v@|O1!wL6!|v0R!|v%G!|v@yfw!~Z$tfsfqf{fzfpfofG!|v/GQ2S!|\>!s3+m!s3/n!|vDrfGO4fTfG!|v~!|vN!yu~!yuYT!yu/!y#%2S2T!yx3z!yx+UO2fyfxfDf@!yxIA!yx@}O1fk!yz4!yx0T!yx%H!yx@z!{]$!yz%rf|f{fqfpfH!yx/HQ2U!ykK!s3+o!yxDsfHO4fUfH!yx~!yxL!#7hXr!#7h$V!#7h;p!#7h@rO4fo!#7h4V!#`W'!xN,!#Up4!#7p1!#7h=r!#Z>8O@fHOQfF!#7h~!#7h>!|h:V!|h3BO2S2W!|h3|!|h+XO2f{fzfFfB!|hIC!w}%Y!|k;!~,%1!wJ4e!|n1W!|n%J!|n@|fz!~U$wfvftf~f}fsfrfJ!|n/JQ2X!|T>!s3+p!s3/q!|nDufJO4fWfJ!|n~!|nF!ym~!ymPW!ym3CO2S2Z!ym3}!ym+[O2f|f{fGfCf?!ymGD!#7W>!#7x$1!~86!yj0Z!yj%K!yj@}!{U$!yl%u!zk$f~ftfsfK!ym/KQ2[!y`K!s3+r!ymDvfKO4fXfK!ym~!ymD!#7UXv!~V%\!#7U;t!#7U@vO4fs!#7U4\!#^-,!xK'!#M{4!#7]1!#7U=v!#Yv8O@fLOQfJ!#7U~!#7U5!|]:Y!|]3EO2S2]!|]2!#AO%!|`&^O2f~f}fIfEfA!|`GF!|`CCO1!w?2ifh!|`1]!|`%M!|`?!|R%}!~M$zfyfwp+01B!}i$fvfufM!|f/MQ2^!|L>!s3+s!s3/t!|fDxfMO4fZfM!|f~!|f>!ye~!yeGZ!ye3FO2S2_!ye6A!ye+`O2!#5S&JfFfB!yhGG!~a%a!yk%>!yk8DO1!~-4i!yk1_!yk%N!ykCA!{V$!ym%x!zo$!yp$fwfvfN!yk/NQ2`!y^K!s3+u!ykDyfNO4f[fNf>!yk~!yk:!#7K=Q2K!#7';x!#7'@zO4fw!#7'4K!#S-'!#n;-!#M84!#73/!#7'=z!#Xx8O@fPOQfN!#7'~!#7'+!|;:\!|;3HO2S2b!|;6C!|;+c!|;%!#5'%LfHfD!|>GI!#7$+@!|;8FO1!w:0!|?%!|;0b!|;%P!|;C!|&$A!~1'}f|fzp+01E!}J$fyfxfP!|A/PQ2c!|#>!s3+v!s3/w!|AD{fPO4f]fPf@!|A~!|A4!y`~!y`>]!y`3IO2S2d!y`6D!y`+e!y`%!#4x%MfIfE!y`GJ!y`,Af=!y`6GO1!}v2mfl!y`1d!y`%Q!y`CD!{Q,!ye,{!zm$!yh$fzfyfQ!yc/QQ2e!yVK!s3+x!ycD|fQO4f^fQfA!yc~!yc2!#GCX~!#;`$f!#7>;|!#7>@~O4f{!#7>4f!#R^,!#7F&!#C84!#7F1!#7>=~!#XN8O@fTOQfR!#7>~!|S;_!|S3KO2S2g!|S6F!|S+h!|S%!#52%OfKfG!|SGL!|S,Cf?!|S6IO1!#;O5!|S0g!|S%S!|SCF!|X+C!|]3}p+01Hp+01Gf|f{fS!|Y/SQ2h!|?>!s3+y!s3/z!|YD~fSO4f`fSfC!|Y~!|Y+!yX~!yX5`!yX3LO2S2i!yX6G!yX+j!yX%!#5#%PfLfH!yXGM!yX,Df@f<!yX4JO1!}c0!yZ%!yX0i!yX%T!yXCGp!{I+!y]2f~p+01I!y]$f}f|fT!yX/TQ2j!yKK!s3+{!yXCp!zy$TO4fafTfD!y[~!y[&!#F~?Y!#6f:!v>$!#6i?!vj$O4!uF$!#6o4Y!#K9,!#bW+!#C%4!#6w/!#6o<!t;$!#Wk8O@fXOQfV!#6rv!|7:b!|73NO2S2k!|76I!|7+l!|7%!#4]%RfNfJ!|7GO!#;V$m!|:%FfBf>!|:4LO1!#:{3q!|:1k!|:%V!|:C!{r$!|?$!~0%p!|D0Ap+01Kp+01Jp!#@_%V!|@/VQ2l!{~>!s3+|!s3/}!|@GBfVO4fcfVfF!|@~2!yS~!yS+c!yS3OO2S2n!yS6J!yS+o!yS%!#4X%SfOfK!ySGP!#6d+G!#=@%!yP1MO1!#AO5!yP0n!yP%W!yPC!y$$!{D%p!yU5Bp+01Lp!yU'!#=W%W!yS/WQ2o!yFK!s3+~!ySGCfWO4fdfWfG!yS}!#6e?a!#6e>E!#6eCG!#6e$D!#6e4ap!#AO6!#[4,!#<35!#6y/!#6q@G!#WY8O@f\OQfZ!#6qm!|;:e!|;3QO2S2p!|;6L!|;+q!|;%!#4V$fUfQfM!|;GR!|;,IfEfAf=!|;2OO1!#:o1uft!|;1p!|;%Y!|;C!{p$!|@$!~1%p!|E0!|@$Np+01Mp!#RA+Y!|;/YQ2q!{y>!s3'p!#y9$!s60A!|AGEfYO4fffYfI!|Aw!yH~f!yH3RO2S2r!yH6M!yH+s!yH%!#4N$fVfRfN!yHGS!#=2$t!yK%J!#=4'!yK/PO1!#A>3u!yK1r!yK%Z!yKC!x{$!#<l+!yP2Ep+01Op!yP'!#=K$fZ!yK/ZQ2s!y>Q!s6/B!yNGFfZO4fgfZfJ!yNu!#VPW!vS$!wo%u!#7+>I!#7+CK!#7+$H!#7+4up!#Al>!#7@0!#3H4!#7@1!#78@K!#WS8O@f`OQf^!#78d!|e:h!|e3TO2S2v!|e6O!|e+w!|e%!#4x$fXfTfP!|eGU!#7/+LfH!#P-%!|b/RO1p!#;-1!vn%!|e0v!|e%\!|eC!|B$!|j$!#@-+!|o,!xD$Qp+01Pp!#RF+\!|e/\Q2w!|HD!s6/C!s62D!|hGHf\O4fif\fL!|ho!y@ui!y@3UO2S2x!y@6P!y@+y!y@%!#4m$fYfUfQ!y@GV!y@,M!#=K,!y@,S!y@%!#AM3yfx!yC1x!yC%]!yCC!xs$!#=1+!yH2Hp+01Rp!yH'!~p%f]!yC/]Q2y!y3T!s6/E!yCGIf]O4fjf]fM!yCm!#F`?m!#6Z>M!#6ZCO!#6Z$L!#6Z4mp!#;<>!#Q\;!~{5!#6k/!#6c@O!#WG8O@fdOQfb!#6c[!|@:k!|@3WO2S2z!|@6R!|@+{!|@%!#4H$f[fWfS!|@GX!|@,OfK!#O|'!|@,U!|@%!#Jq=!|F0z!|F%_!|FC!{{$!|K$!#@1+!|P,!xH$Tp+01!#x<$p+01Hf_!|F/_Q2{!{~D!s6/F!s62G!|FGKf_O4flf_fO!|Fg!y8ll!y83XO2S2|!y86S!y8+}!y8%!#4=$f\fXfT!y8GY!y8,P!#<n/!y8'V!y8%!#@n:!y=%!y;0|!y;%`!y;C!tN$!#<Z+!y@2!~b$Up!y@'!~l%f`!y;/`Q2}!y'T!s6/H!y;GLf`O4fmf`fP!y;e!#6S?t!#6S>Q!#6SCS!#6S$P!#6S4tp!}@:!#J}@!xbA!#6g/!#6_@S!#W58O@fhOQff!#6_R!|D:n!|D3ZO2S2~!|D6U!|D'30!|D%!#4;$f^fZfV!|DG[O4O1S3!|G&RfN!#Ou,!|G'X!|G%!#JAD}!|M1~!|M%b!|MC!|&$!#Wq$p!|W5!xR$Wp+01Vp!#RJ+b!|M/bQ30!|,D!s6/I!s62J!|MGNfbO4fofbfR!|M_!y3co!y33[O2S32!y36V!y3+3!y3%!#43$f_f[fW!y3G\!#6Q+S!#<e0!y0&Y!y0%!#PPI!y3/32!y3%c!y3C!xc$!#<Q+!y82!~d$Xp!y8'!~n%fc!y3/cQ33!x{T!s6/K!y3GOfcO4fpfcfS!y3]!#U~[W!}|%4!#6u>U!#6uCW!#6u$T!#6u33!s>$!}X<!#716!#FmE!#71;!#7%@W!#V~8O@flOQfj!#7%I!|k:q!|k3]O2S35!|k6X!|k+6!|k%!#4Q$faf]fY!|kG^!|k,UfQ!#On-!|k&[!|k%!vhL!|n15!|n%e!|nC!|K$!|s$!#@1+!xX,!xS$Zp+01Yp!#RF+e!|n/eQ36!|ND!s6/L!s62M!|nGQfeO4frfefU!|nW!x}Zr!x}3^O2S37!x}6Y!x}+8!x}%!#4C$fbf^fZ!x}G_!}y%9!y$%V!#<y0!y$&\!y$%!#P^JBf6!y$/7!y$%f!y$C!xX$!#<_+!y,2!~Z$[p!y,'!~d%ff!y$/fQ38!xpT!s6/N!y$GRffO4fsfffV!y$U!#F<>31!#6E>Y!#6EC[!#6E$X!#6E4!x+$!vx<!#A3;!#F_@!#6YG!#6Q@[!#Vl8O@fpOQfn!#6Q@!|I:t!|I3`O2S3:!|I6[!|I+;!|I%!#3v$fdf`f\!|IGa!#6H+XfT!#Od-!|F&^!|F%!vfLf8!|F/:!|F%h!|FC!{{$!|K$!#?w+!xV,!tx$]p+01\p!#R<+h!|F/hQ3;!{~D!s6/O!s62P!|FGTfhO4fufhfX!|FO!xlQu!xl3aO2S3<!xl6\!xl+=!xl%!#3b$fefaf]!xlGb!xl,Y!#<80!xl&_!xl%!|YLf9f5!xl,<!xl%i!xlC!xD$!#;p+!xq2!~D$^p!xq'!~N%fi!xl/iQ3=!x\T!s6/Q!xlGUfiO4fvfifY!xlM!#6+?9!#6+>]!#6+C_!#6+$\!#6+49p!#9`/!|h<!#::1!#En@!#6@P!#65@_p!#VE:O@ftOQfr!#687!|A:w!|A3cO2S3>!|A6^!|A+?!|A%!#3]$fgfcf_!|AGd!|A,[fW!#OB-!|A&a!|A%!vdLf;f7!|A,>!|A%k!|AC!{v$!|F$!xT7!xO$`p!w-'!#Qr%k!|A/kQ3?!{yD!s6/R!s62S!|AGWfkO4fxfkf[!|AG!x[Hx!x[3dO2S3@!x[6_!x[+A!x[%!#3L$fhfdf`!x[Ge!x[,\!#;f0!x[&b!x[%!|FLf<f8f4!x['@!x[%l!x[C!x3$!#;F+!x`2!~1$ap!x`'!~;%fl!x[/lQ3A!xKT!s6/T!x[GXflO4fyflf\!x[E!#T^[c!#Ic$B!#69>a!#69Cc!#69$`!#694Bp!w8'!#9j+!|w<!wB$!#EbE!#6MP!#69@cp!#UaFO@fxOQfv!#6E-!|_:z!|_3fO2S3C!|_6a!|_+D!|_%!#3j$fjfffb!|_Gg!x'%E!|b%^fZ!#Nl-!|b&d!|b%!veL!#eF$!|b'C!|b%n!|bC!|?$!xU<!xP$!w/$bp!#QG+n!|b/nQ3D!|BD!s6/U!s62V!|bGZfnO4f{fnf^!|b?!xM?{!xM3gO2S3F!xM6b!xM+G!xM%!#3\$fkfgfc!xMGh!#6-+_!#;e0!xJ&e!xJ%!|6L!#zG%3!xJ%F!xJ%o!xJC!wz$!#;E+!xO2!}y$dp!xO'!~'%fo!xJ/oQ3G!x:T!s6/W!xJG[foO4f|fof_!xJ=!#Dn?E!#5[>e!#5[Cg!#5[$d!#5[4Ep!{f0!#9T+!|@A!#E9@!#5oP!#5[@gp!#TwRO@f|OQfz!#5g$!|77}!|73iO2S3H!|76d!|7+I!|7%!vI%fmfife!|7Gj!|7,af]!#N;-!|7&g!|7%!v`L!$4t%5!|7%H!|7%q!|7C!{l$!xP<!xK$fp+01ep!#Pk+q!|7/qQ3I!{oD!s6/X!s62Y!|7G]fqO4f~fqfa!|77!x96~!x93jO2S3J!x96e!x9+K!x9%!~x%fnfjff!x9Gk!#:q$L!x<%b!#:s0!x<&h!x<%!{{L!#y;&OOf2Q3J!x<%r!x<C!wl$!}k<!}f$!|E$!xA$!}p%fr!x</rQ3K!x+T!s6/Z!x<G^fr!$g$%frfb!x?5!#5H?L!#5H>i!#5HCk!tH%h!#5H4L!v=1!vj$!#8s+!vo<!#DH@!#5\P!#5H@kp!#T;XO@p+01AOQf~!#5Q$!|5,!s?$!|83lO2S3M!|86g!|8+N!|8%!vG%fpflfh!|8Gm!#5K+df`!#Mh-!|5&j!|5%!v^L!$3m&OOf4Q3!%s1%t!|5C!xS$!xN<!xI$ip+0!#d,%p+01]ft!|5/tQ3N!{mD!s6/[!s62\!|5G`ft!zk%Bftfd!|5/!x-0B!x-3mO2S3O!x-6h!x-+P!x-%!{T%fqfmfi!x-Gn!x-,e!#:U0!x-&k!x-%!{kL!#w[&OOf5Q3Of1Q24fu!x-61!x-/!t9$!}[<!}V$jp!x3'!#:l$fu!x-/uQ3P!wvT!s6/]!x-Gafu!x-%Cfufe!x+-!#RWZo!#9_$Q!#5X>m!#5XCo!tc%l!#5X4!|b$k!v]1!#?r$p!w7:!#DEE!#5lP!#5X@op!#SZX!#5X$EO!uW$C!#5[$!|M'D!|M3oO2S3R!|M6j!|M&!|J%!v<%fsfofk!|JF20!|J,gfc!#M4-!|J&m!|J%!vSL!$2n&OOf7Q3Rf3Q24fw!|J/g01j@S3SQ1E!u[220O2S3T!u[6k!#3&'U!u^%!xy%ftfpfl!u^G1!u^,h!#840!u^&n!u^%!y8L!#t=&OOf8Q3Tf4Q24fx!u^,!uT$gQ26f5!#3'-lp!{-?!{%$np+01mp!#I4+y!#3'-y!v60l!v6&!~e0^!~u2_!s62`!s62a!#3=Fefy!}X%Gfyfi!#3;&S3V!#3@\23!#3@$W!#3@=21!#3@B23!tf$20!#3@4!wz$o!vr1!wG$!#3T;!#B=E!#3TP!#3@?23p!#Q?X!#3@$IOQS3Xf1O3!&Y6&B2mspB012B!z:&4!z:/!ul$!#6=;!ug$!vA,!uq%fx!z:/xQ3U!#9g3!z8S!z$Ddfx!z$%Ffxfh!#?E0!|]&3V!z2&3X!#3I2!zS$Y!#3I5m!#5~/!xu%fvfrf!%$<&3W!~~%jff!#ME-!~~%20!~~%!xlL!$1_&OOf:Q3Yf6Q24fz!#5^-f0Q26f7!wh/!zj$!ze<g!{v$!t[$p!#Fe+|!wh/|!ui0o!~|7a!wZ2b!s62c!s62d!wzGhf|!wz%Jf|fl!wx07!u#+!};<!w#$2!uT'!#D-&}!uO/}!uO/20!uO7!u?G!s6/e!uOGif}!uO%Kf}fmO!#A`_27!#5F$Z!#5F>5!#5FC7!#5F$4!#5F4Z!#3Z&!vk,!w@%!#5Z;!#B'E!#5ZP!#5F@!$?D+!#Q=P!#5F$MOQ!~L36O2S3[!~L5!y3%!~L'!u{&fzfvf!$|'&3Z!~L%n!~N1!~L&4!~L%!urL!#mA&OOf>Q3[f:Q24f~!~L37!wa+!w\<j!tL$!x6'!wf-@!{t-p!#R~$!ue-3!{w7e!{W2f!s62g!s62h!{wG!tt$A!{z%N!s2$fp!~L,!tm+B!tm04!tm7!t]G!s6/i!tmG!vh$B!tm%!yR$Bfq!}j`;!}j%\!}j?9!}jD;!}j%8!}j5\!{~'26p+025!xn0!}~8!#@UE!}~Q!}jA;p!#MOX!}j%Q!}j5:O2S3!%tD525!}j0!u{%f~fzf!$}0&3\!}j%!}l2!}j&8!}j%!urL!#d:&OOfBQ3]f>Q!tB$1C!}m2!{:+D!t|06!{:7!zr7!s6/j!s62k!{:F!xi%E!{:%R!s2$ft!#<M'!sN-!uu$F!sN%!wJ$Ffu!{`^?!{`%^!{`?=!{`D?!{`%<!{`5^!yt'!v%$29!x2$p!{t?!#:oE!{tQ!{`A?p!#IoX!{`%U!{`5>O2S3!%v?529!{`0!u{+1Cf~f!$v9&3^!{c%v!{e1!{c&<!{c%!uuL!#ly&OOfFQ3_fB!{c&G!#:R2!yv-3p+01H!yv%!~Q$Ifx!#Gt$Np+01Jfyf0!#^Y$!y}$fy!tj&@O!'#I$!|X,J!z8ABO4O1!wbABp!#@-XO@!u6%!wu$JO1O!#c>,>fz!u$&A!u$4K!u$AC!u$ECp!#B5X!u$'!y|$K!|x$!~0[D!~0%`!~0?B!~0DD!~0%A!~05`!x\$p!|I&2>p+02!{F$<p!~I:!#;:J!~IL!wJADp!#F^X!~0%Z!~05CO2S3a!~06>!~00!u{+!#a5$!tU$!$=o&3`!~6%{fw!#`E$!$C:&!zH'p!u{O!#`N&OOfKQ3afG!~6&L!#:s2!{V$|!t4&C!{V4N!y`AF!{VEFp!#?tX!{V'!w@$N!zF%!tg-O!tgAG!tgEGp!#AbX!tg'!y-$OO1!}=\H!}=%b!}=?F!}=D!#7/$2E!}=5b!{Q'2Cp!#6%%2Ap!}Q?!#<oJ!}QL!wHA!{k$!#F1U!}=%^!}=5GO2S3c!}=6B!}=0!u{+!#_2$!}B%!}='b!wN$p+01@!}B1!|2&E!}@$!u~M!#jj&OOfOQ3cfK!}@&P!#E5:Q!yLAI!{@EIp!#J-X!{@'!w+$RO1g04@gS3d!{9$!us$IO1!s3$GQ1>p+01Df0O3i2C1bpB012Cf5!wS,IO2S3eg045WS3f!sd&O6!sc,CQ3eO3Q3S!|A+p+02JO2S3gQ1>!|f\M!|f%h!|f?K!|fDM!|f%J!|f5h!w&'!{#$2Gp!#5<%2Ep!}#:!#;MJ!}#L!xnAMp!#G<X!|f%c!|f5LO2S3!%uJ52G!|f0!u{+!#ZW$!tU$!'$r&3h!#:}$!u6$Af|fx!#qk$fh!yq&J!|f%!u~L!#qt&OOfTQ3ifP!|f&U!|f/!zT$0g04AC!to+!#5h;!wg$!xA,!#=C+T!z#:LO4S3jfCp+01]O?Q1gg04C2S3k!~%&T!zg'3jO1S3lQ1`!#O=$1[Q1UQ3lO2!'=M$G4S3mQ1\Q!sJ%2g00GPS3ng018LS3op,2RT!tc$O2g019jS3p!{@%WQ1tQ1XQ!'P$$3lQ1ZO4g00XUS3q!s]/O3!{s'gQ!to+UQ3h!tc3h!sJ&!t^%!sE$2Q3nQ!tT->O2Q!tO:h!tO$Q!tJ->!tJ'!~/\N!~/%r!~/?L!~/DN!~/%K!~/5!|C$Jp!~4N!#F[O!{4G!~/ANp!#RJX!~/%d!~/5MO2S3s!~/6H!~/0!u{+!#Vn$!#OE$!~/'r!wN%3!tH$Bf}fyfu!$0{&!~0$K!~0%!v#L!$1+&OOfUQ3sfQ!~0&V!#;p1!z|+W!yMAO!#;p$!{D/!sWAP!y~%t!{g0t!{g7A!{g=t!{g4A!{g+!tUIQ!tU%u!tU0u!tU7B!tU=u!tU4B!tU%!}<\R!te%v!}<?P!}<DR!}<%O!}<5vp!{P&2Mp+02Lp+02Kp!}P?!#FZO!}PG!}<ARp!#QQX!}<%h!}<5QO2S3w!}<6L!}<0!u{+!#Yd$!}A%!}<'v!wN&!sz'PO2S3xp!$Ad&!}N-!}L&O!}L%!v7Lfi!}N%OOfYQ3wfU!}L&Z!#F>2!{?ESO!$0K%!{<&!sTAT!z-%y!{_7E!{_=y!{_4E!{_&!tEIU!tE%z!tE7F!tE=z!tE4FO2O3!||\V!tU%{!||?T!||DV!||%S!||5{p!{8'Qp+02Pp+02Op!}8?!#FkJ!}8L!||AVp!#Q8X!||%l!||5UO2S3!%Uu52P!||0!u{+!#a`$!}%%!||'{!||2T!#c~$J!|~5!||&!%eC$!v7M!$YY$faOOf]Q3|fY!||&^!#;J2!{/EW!#;E&!{+3H!{+;!svAX!sv%!{L2IO2O3g04DKS3}p+01a!slAY!{>%~Q1`Q1\Q3~!{G$S40f9g01JBS41g00\MS42g00]GS43Q43p,5lv_ofg01N9S44O1!s8-O\S45O1O2S46!s=-Q?S47!s=%8!s=,0HWS49!|A$!#<H$1\g01JiS4:!sK'Q44O1O1S4;Q!s;/5!s;%<O2S4=!s@07!s@%>O2S4?!s@09!s@%@O2S4Ag01KIS4Bg00ZMS4CQ10Q42Q4:Q3mg01KnS4DQ48Q4?g01LPS4EQ4C!s%&!'rZ&g01M6S4FQ4:!s%&!u6$MVS4GQ46Q4=Q!s]7Q!sX1Q4G!uc0Q4;g005@S4H!sS$;O2!un0Q4<Q!sA&<O2OB!uq0Q4>!sC'>!sC19O1Q4@!sC'@O2O<p,3HlvO4S4IQ4AQ41Q42p,6cfk!w{%RbS4J!xL$!s8$Q!wq,4:!sN+Q4J!vv%K!w3%!sQ-1S4LO2S4MQ4BQ!w%1Q4D!sh1Q4K!tj'K!ug$!sn,Q4L!sA'!su$NO<p,5Hfk_dO4S4OQ4M!u2'!s\'7!u+<!sH-O1S4P!sz&Q!tq:!sU-Q4P!tU'P!tp7!te,eO4S4RQ4Q!te35!teD!{>&S!te&T!teB!x}$S!te'S!teAcO4S4UQ4T!te34!teD!}:&V!te&W!teB!{+$V!te'V!teAzO4S4XQ4Wg01TIS4Y!yq5Z!~}$U!y1$S4[Q4Y!~N4\!sI'!~W$]!sI%!xZ1^!sI'PO2S4_!sl0!uW&`!sI';O2S4a!sl0!sI&b!sI'VO2S4c!sl0!x+&d!sI'<O2S4e!sl0!sI&f!sI'SO2S4g!sl0!|I&h!sI'@O2S4i!sl0!sI&j!sI'!w\$kg01TnS4lQ1bQ1dO2S4m!#VF%1bO2S4n!sU&1dO2!s?'eO!'wO%S4o!s/'p!sN'!s\$qg01UVS4rg01V2S4s!t,%!$Ey$0000i2D2HapB012DS4tQ4qQ4r!si'!t-+pB1!sF$uQ!to&H!'{L$4vO2S4wQ!tl+4v!tl,aQ1b!s7$S4x!tw,y!s/'z!t:&!tb%4v!tb,!t\'{!t\0!sk,!t\'|f1Q4Hg01VVg01W<!um'O2Q4neS4}O1S4~Q4yf4Q!s3$50Q4oQ10Q1sg01W]S51O1Q11Q51O1g01]MS52Q10f1O2S53g01]kS54Q10!sE$a[S55g01^mS56!s;'_XS57g01`7S58Q58g01`WS59g01b?S5:!#9a$d0S5;!tH$8O2S5<g01dSS5=g01bjS5>Q10Q!s<$cMS5?Q10!#F+$3S5@O4g01e:S5AO7g01faQ!tK&Q59O2S5Bg01gCf0f2Q4HQ2Eg01hUS5CO2Q1G!s6%i5f0f2O2Q5CO3dg01ia!tZ$Uf1O3O4S5Di2E4__ffpB212Ei2F8__varmap!s8$Fi2G5__wit!s5$Gi2H4__x!'qP$HQ10Q3mf0Q1\f!u/&!'~g$Hf!#A@A!'N\$5EO1i2I7__arith!t1$Ii2J7__sat15!s7$Ji2K!s7&3!s7$Ki2L!s7&2!s7$L!s='M!s=&4!s7$M!se'N5cstr7!s5$Ni2O!s5$6!s5$Oi2P!s5$!t:%Pi2Q!s5$!sh%Qi2R!s5$!tG%Ri2S!s5$!tE%Si2T!s5$1!s5$Ti2U!s5$0!s5$Ui2V4cstr!s4$Vi2W6Hfk_z!sD%Wi2X!s6$c!s6%Xi2Y!s6$e!s6%Yi2Z!s6$d!s6%Zi2[4Hlv!s4%[g04EnS5FQ40!}I$:O1S5GQ!#>P%!#<J$!#:i$!#90$XQ4WQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4mQ4pQ4tQ4uQ4wQ4zQ4{Q4|Q!|n$Q!|g&sQ!|_2\oS5H!zk&!|U%Q55!z~,7Q!|A$Q59Q!|7$Q!{a%1UO2S5Ig03F2S5J!s<&5GO2S5KO4Q5AO7Q5BQ5D!u}$E!s+$F!s+$G!#4'%5GO2f!vD%IS5!y0%J!s+$K!s+$L!s2-M!sD-N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[S5M!#~E$3mQ1Ug01>jS5NQ4!uD'O!#6+$5O!s6$O2!x%wg04FUS5P!#LUCh!}C%!$g]$S5R!tb$!#6{%5R!s1,!u0$S!s4'N!s~DjO4O!%ZL$!u\&!+;Z-!yoG!+<s,!yx5Q!y2$2Q10f2O2f1Q!z/&O4S5TQ!#7c+^IS5U!z97g01a7S5V!zU9!zl@IQ5=Q!#7~%!+/t%2S5W!za&g01eZ!se7f4O6O7S5XQ23Q58!{{D>!#9:$f>S5Y!s7$@Q5WO3!|<'HQ1]O1S5ZO2S5[O3Q5JQ!#9H&!sJ'`!#9C$\!ti&O8!|N;!#7x$i2\4__x!$|V$\i2]4__p!#8<$]!wT-!{>&f1O2f2O2S5]!}5$\Q3nQ1\f!xc%S5^!#9r$ZO2!s<%1`O2S5_!#=e/H!s+$\!s+$]!#^C$!yqE30!zq%!$6>$S5a!z[&b!zy%5bQ5`fFO!#7l$I!s+$!~cBi2^!#93%!#8g$^!s+$!~tri2_1H!s1$_!#7R~!#7R@!|[4Q53!#7K+U!{tYJQ5<!yy&S5c!{EJ!|T%@!s^+d!z\CS5e!u6$[Q1Uf0O2S5!#H`&5^!yk1S5gf0Q5Ep!#v<$!sk$!xvH!s+$!xerO8g04GFS5h!#q+%aQ1\g04HcS5i!#=Y&!+E4'5jO2Q1q!$L=$1!'CP$@!#;a%kQ1sQ1AO1O3S5lO4g04ICS5m!s~&bQ1\Q5i!#7?CZ!#7?,!t<'S5nQ5lg01ZfS5og01ZGS5pQ5oO1f0g02>JS5qQ42Q!s;&!s-'O2S5!#Hx$H!u8$!s-'O2S5s!#Q$7!sh+!sX'!#Q$$!s^-t!sI45tO<S5u!#@p~!#@pNQ!#@kV!uV,v!{_$v!#@`B5s!#@X+w!s/$!z{~!z{<4!x&$3Q5o!xa,g00\gQ1AQ5lO2O2S5xeO8Q1GQ1?Q1DO1S5yg04JhS5z!zY'g01CSS5{!za$nQ4:!sq&!y`-4g01F\S5|Q1Dg02f=S5}!t3$!sF%g02f\S5~!s9$oQ5lO3O3O2S60O3Q3d!w&$\!{hJ[!{h761!|u$!so$GQ5yQ!u4+dQ5{f0!ty/Q60O3i2`1zpB012`f0Q61g04KmS62Q61!$6f&!sl/cQ5{!sA$!sm2Q3S!+>A$LNS63!u2D\!u2+S64!#St%5jO2S65!u3&!#=5&0O2Q1[f0!sK&!+@++^O1O1S66O1S67O2S68O!%;c&`S69g03KZS6:!#6[%63Q64!#<P$6;!#F7$6;Q68O2g04LkS6<!sF%!}T~!}TA5eQ5g!#Q%A31O4O1S6=p!$#6$!{D$!#8a~!#8a?Q5MO4g04MLS6>!v\&68Q5M!vbylQ1bQ!xX%?!#ZR+67!#ZR'68!#ZG'6@!s/'A!#ZG/67!#ZG36B!#ZG/!sk,!#ZG%6C!x,Gf7!#ZC$6DQ6@!#@-v\Q5Jg03FYS6E!#76,bO2S6FQ16Q1cO1O3!#?n&6G!#@NI@!s~$4N8!s4$KQ!t+%!sy%66!$a~$S6H!#HII!#@h&\f!#I,$Q1eO2S6IQ1[Q5^g04N[!y<%O2S6J!#@}0!{bC4!{b%Kp!$S/$!tE$Ii2a!#Fq%!#Xi$a!s+$!{sG^!sV-!#9er5O4Q5i!{y$jO2S6Lg04O8S6M!s9%!#>@~!#>@}!#Fi$!#Wu$jO2!#>8B!#FS%j!#Wr,6!w/%!#>@~!#>@:3O6!#9J'Q6L!#8P%L!zI$O2Q!#zS$e!#:S@]!z@%O!#zS%6O!#:+%!#9z$PO1S6QO2S6Rf=!xQx6?Q6AQ6BQ!#4BHQ!#4;G!xa@<!xa$!#T=06QO2O3S6S!xoB!#e56!sb$!#e5H35!w4%TO!#by$!#;,$!~>~!~>MQ5FQ6R!#>kz!xTY!#a]%!v>~!v>MS6U!#ao,Q5N!vL%O2S6V!}/&V!#aj}!v`<5PQ1\Q5`!zE$S6W!#aZ-6WO2Q!#aOM32!z]%X!ss$!#aR7!wv3f5Q4}O1Q4of8!s0%6@!#aT;Q!#a6+!#>o;!#_iNQ!#_d$6S!#_d%!#_Q&!#_;J!#_3$!#_'2!#^r3!vx%Y!#^r+!#^hg!%4X$6Z!w2,S6[!x+%6[Q6ZfI!#^e&i2b!#>N%8!s7$b!s+$!{R%!{vM!s\%!{|r!s+$_!#8g~!#8gp!z3:!#^WO!#8s'S6\!#^WC6]!s_$!#^M&6Y!#^M16^f0Q6!$Bj&!sa$!#8c~!#8cQO8Q!#^Z'e!#Tp%6R!#TH+Q5lO4Q!#]}'f!#U;I^O4O!|e%!#U;-_Q5l!#Ws,f0Q5qQ5rQ5sQ!#\Oy!#:4Yw!w7-!wg~!wgH4Q!#[%'!#Wx-fQ!#Zo$6_!#Zo8Q!#Z:V_!w}8`!#Z::h!#Z:8!#Z5+`Q62Q6`!#Z06gQ5{!sA$!#Z07Q!#Z'E`!t{+S6aQ65O2Q69Q!#Y1/!#n[%6b!#=V%bQ68O2Q6<!sA%!z1~!z1S6]Q6^!#E2B8!#9G$cp!$FF$!y7$!#E7~!#E7R6UO4Q6>!v{&68Q6U!#9/~!#9/~!#9/&!#W8J6SQ5JQ!#VpO!#V^$6YQ!#VQ4Q!xR%G!#8~~!#8~Y!#U{&a!#U{%dQ6M!s4%!|\~!|\TN!ux-!vP~!vPH!#Tr0!$>I%6d!#Tr%fG!${C+i!#5G@aO!${CCap!$W4XO@O4g023XS6e!%My%\p+02Zp+02Yp+02Xp+02Wp!$WB&Tp+02^p+02]p+02!tn$Rp+01jO<S6ffYO2g0258S6gQ6fO1Q6e!u^,k!u^Ac!u^E!|,$!$YvUO@O4S6hfIO2Q6gQ6h!th$p!v'&1lO1!sA&!s9/O1!,AY'p+02dQ!,B\+!s6&T!$^&]!,=]$6i!$^&>d!$^&Cf!$^&$!,,w46ip+02bp!y3'`p+02_p!x+0!xY$[p!x^'!xY2Up!x^'!xT+!$^uK!$i/$!x:Afp!$_AXO!s7$<!$^&4eO2S6j!$^&5`!$^&/!u{+!#B/%p!#}]$!s\$6iO!$^&0d!$^&$!$^T,p!$rr'p!$^>'!$^6%c!$^6$!vCL!$^u&OOfmQ6jfi!$^6%!&E~/p!$al$!z4'e!zD%!#Ad$1P!yB$!z@:5R!ym:f!ymDh!ym%e!ym45!uS$dp!}B'!ywF!#3R;!yw[!ymA!%-#T!yw%!ym%>OQS6!'A}/f0O2S6l!ym6!&G@&O2S6mp!u~/!$ot$hp+01!+3B&5QO2S6n!ys0fO2S6op!%=F&Xp!%U[&Pp!%6e2!uL$!&GO$!vLP!%76&OOfoQ6lfk!yy%20!yy/i2c3ra!,?,$cS6p!#5M/eQ1UO3S6q!s90!yV&3S6r!z>&!vT1Q1PO2S6sQ!v8?!v,%!ux~!ux5s!ux9p!%\w$!uW'f!uj&t!|v'U!s+$B!%7&$2A!,O=$Q!%Li'1Q1hf3!%D6/!,O%>p+02m!#8M$u!{3Amp!$xmR!{L%O@S6v!}z%C!,ON0pB112!s+%1S6w!#:][!&@p$6x!#:]%S6yO2S6z!#3t1f!%yxDkO4S6{p+02!&<o46xp+02gp!#8|&ep!#4'C!#:w6!#4'_!wgAkp!w]Op!#4''O@S6|p+02AOQS6!&K'&6!%,t6e!#3m,~p!uw/!$r`$kp+01!+6\&6xO2S70!#3m'f1O2S71p!%HW&[p!%Y`&Sp!%fd&!|4$G!|p&!&El$!vBP!%Y`$fvOOfrQ6sfn!|p&3!#3j0d2HP!z6$di2e2r!$-z$eS72!|g,@!|g%S73!|j1Q1U!|kPl!z[$7!%$iAlp!|fTp+02CO@S75!|k%B!|k%S76!|n877!%C/$g02IaS78g03YAS79g02KDS7:Q16!,L&,!$?3$7;O1S7<O1S7=g02KlS7>Q7!,LX$pO1S7?g02LOS7@Q7=Q7?O2O3S7AO2S7BO2!%E?'f0!ya'!}6'S7C!#ZB%CS7D!%Dp-Q1\Q1UQ7BO2O2Q7DQ4HQ1>Q7!$]-%!s1$Q7CO3e!z]2!s5'UO2S7EO2!si&g02jeS7F!s{+6g02MBS7Gg02MjS7HQ!uz$NVS7I!uR$=Q7AO3O3S7Jg02OAS7KQ79!uW$AO3O6S7L!tX'JQ7CQ1>eO3S7Mg02PfS7N!#4r+!#41&p!{2%!#3I~!#3IL!~I,7O!~F&!~%?!}v%7E!}l~!}lFQ7>Q1z!$Fh&I!zg-!,St-!,hL4!s%2!,`[,S7PO!,`P27Q!s95RQ7@Q1zQ7R!{C%Sg02RKS7TQ7H!td$x!td'wO1S7UO1S7V!sZ$!s?$!sy$2O3!sQ'U!sA-P!sA'AO4S7W!sn$9O1S7XQ1|g02S7S7Y!y~$!s+?g02Sd!,\E$7ZQ5|Q1>fvO2Q7ZO4!s5%!wm$O2S7[!s;2gO2S7\!ss'Z!s?+2R!sf&S7]!sV-2dO2S7^!tQ1!s\-V!s\+_!s;%!}l$S7`!sR6N!sR&O4O4S7a!sV&6sO2S7b!ua7!sb,1G!t6+c!s^&1rO2S7d!t66P!sR+e!up/oO2S7f!u@<T!s\+g!sZ,WO2S7h!sT2f~!sQ+i!uB%jO4S7kQ24!w}=!uB-K!se+l!vR'0O2!ta6Q!sO+m!wY/cO2S7n!u?<U!s\+o!tB,[O2S7p!t[6C!sT+q!uB%r!w^'~O2S7s!uB>!~Z,!sj+t!uG'EO2S7u!tl6O!sR+v!wc/kO2S7w!uJ<S!s\+x!sZ,SO2S7y!wc3z!sQ+zO4S7{!uL%|O4S7}!&+o'1!,ti-!,u5+7~O2S80!#?$6Q4HQ1?Q1{O1S81!t:${Q7SO2S82O2S83Q1GQ81g02TQS84Q1j!{@$Q82O3dS85!$q#&2USS86O2S87Q!$q&%2V3S88Q7SO1Q86!sU$9!t='2g02W3S8:Q10O2S8;O1S8<Q5|Q8;Q1XQ!s?$Q7WQ7XO4O2S8=!#;z$8<g02W_S8>!s~&=!s~$?g02XPS8@!x,$>g02Z2S8A!&H\%!z{<!w\6fwO!#3v2PO2S8B!s;2hO2S8CQ7xO4S8D!x@,eO2S8E!x_<W!x4'8F!t>&!uu$GQ7v!x?$8HQ!#3:CH!sj+IQ7dQ!|S1!su$J!s\'!|8-XO2S8K!su6@!su+L!tQ%MO4S8N!~TKL!se+O!s;%!zI&7!w}$PO2Q7]O4Q!#6j+_!sb,\O2S8Q!s{6D!s{+R!tb%S!t&0!#I=-f!#I='O2S8T!t|>!~6&i!~6,8UQ7uQ!#6M0lO2S8V!sa'!#62,TO2S8W!sz2f{!sr+XO4S8Y!t}%ZO4fsQ80fo!}$&4!#I&,2i2f1tpB012f!#BV$f0O5Q!#BL$7OQ!~-$!}d7!#>x97!s57!#>l1!-%j7JO1S8[O1S8\O1S8]!#>j,8^!#>}2!s$3S8_!#?5%8_O2O3S8`g03k6S8ag03kbS8b!#?:+2AO1S8c!#>o+!t-$!#?2+!#?M-!tV$!sA'6Q1IQ7!~|$dO1S8e!#59+8[!tW'fQ7@Q8eQ8f!tW%gO4S8hQ7X!~[$}frQ2E!~t$3lTS8i!z\$EQ7CO3S8j!#686IQ1SO1S8k!uc,!y,$m!sS4!sV%NO1S8n!sS,oO2S8p!#S}0S8q!#6~:!#6v'8`O2S8r!#5A%1Q!#6n$80O2Q8rO3dS8sQ!#6^&Q88Q8`!#6Y+t!sp$!#6A3!u~$!#6A$u!#6A&Q8>!sa&u!sa$vg03mAS8wQ1>Q!#64=8DQ!#51'8FQ7`!#4d'xQ7bQ!#3?$yQ24Q8!{x$zfsf!{i<g1y!{i$g!wc%Q8jg02a_S8{Q1=Q80Q7IQ8e!s2$gO3O3S8|Q!sB+!#3i%XO2S8}O3S8~!w3-101Q8qg03ncS90Q8jQ7~Q8lQ8oQ7X!y>$g!$e?%!xD$9!$eM&!w}$92O9O4!#O+%78Q70Q7:Q7=Q!#P<$2DQ!#P/$!%,r%93O2S94!#P/7\Q7!'c/$S95O2S96!#P5'97!#P526xQ94O2O2Q9!#=%$>Q6y!#P5'6yQ6y!#P5570O2S98!sa'7F!sn+6Q7GQ7H!u5$!#Oq&93O3S99O3S9:Q7K!sB$!s<%O6S9;!t:&9:Q6y!#Oo%9<Q!#Oj-!sG&6O2S9=!#Ou+iO1Q7!xQ$!s5$!#OzJ!#p>;!#OzZQ75p+02BOQS9>Q8zfsQ8p!z=5!#N>B!#6+1!s%5!s>$2CO1S9!,{M'S9@O!#5w29A!s95B!#62%9B!yU%CQ!#N<-!#5x-!sd$!#5x+5G!sA-@!sA&93O4S9D!#5@&!}O%y!#=P+8SQ!#;X18U!#;R%96O2!#;@$8VQ!#:U%9EO4fs!#5g5!#52+O2S9F!~17!#4v/9CO2S9GO2S9H!#4y0pO2Q9GO3dS9I!#4y/9C!#4y'9J!#4y8!u_$O4O2S9K!#4y-!sa$9K!sa$LQ!#D2&Q!#D,Xx!#D,3QO2S9M!s;2iO2S9NQ7gO4S9O!s>+2fO2S9P!t%8!{<$!#>l&9QQ7`!wF$O4S9R!#C{DI!s`+SQ7dQ!#R'0!w]$!xW+!#B?,YO2S9U!su6A!su+V!tQ%WO4S9X!#C{JM!se+Y!yf&!#dU%u!#47$xO4!#8y/!s_+]O2S9Z!sx6E!sx+[!t_%\!t#0!#Cx-g!#Cx-9]!ty>!#4O%j!#Cx+9^Q8G!#GY01mO2S9_!sa'!#GY,UO2S9!#UH2f|!sr+aO4S9b!t}%cO4S9dftQ9Ffp!|,&5!#;8-!#Cv&GQ7HQ8PQ!#7/$eQ96f0O5!#cV&4ULS9fQ96!ue$6!#A1$9gQ7>Q9gQ5jQ7@!s/%!#3E$hO2S9i!#9t65iQ1\Q6!+M$$S9j!$2}$9kO2S9l!#:#&!#q=%95Q!$?3$!w5+5if!$`,%2S9mQ!sX+`!#::%!t2+95!sM+nO2!#:5%!#8p$og04P>S9pQ95g04QiS9qQ95!$4E~!$4E4!%H9'<O1S9rO2S9s!$le+9rO!%H90!sH%t!$lp'9u!s/'v!$lp/9r!$lp39w!$lp/!sk,!$lp%9x!$5{89uQ6DQ4of:!$lj$9y!$;cg!$N6D!%7T9d!$lYE!$lN,=O3S9z!$<U&7O8!$N_C9{Q!$<\'!%5O$S9|!$78+1\f2!zs&}!wd%9}!vl$!$Xg0!$O4%9~!$C'B!,B$$:0p!#?1&WO3S:!$aD%i2h!$U?%9!s7$!%G_$!$:FXb!sh-!$:Rr2O2!&3s&!}2-o!}2&Q9nO3eQ7Gg04VoS:2Q96g04W[Q9g!}F$hO3S:3O3S:4g04XFS:5Q96Q9hO2O6S:!t$':4Q9n!#D%%:7!#D%5!tI%9jO2S:8O2S:9!#D4+jO1Q6up+02ip!#D9M!$5Q@!#D9UQ6vp+02COQS::!#7b%!#:w-9\Q!#9&19^!#8|%:8O2!#8j$9_Q!#8#%:;O4!#7|9!#l7Q!s+48d!#DD%:<!#DW3:=!s95>!#Dj%:>O2O3S:?g04YkQ:2!#SK5!sf$!#Dl+!#E/-!t<$2O3Q9hO4S:@!#Dl/!v60OQ!#@Y'9Q!vB&9l!#Df%O4S:AQ7bQ9WO4Q24Q!vH&!#S$5!ug%MO1S:BO1S:C!uL+2S:D!#;u6!#D|/:?O2S:EO2S:F!#D|/9FO2Q:EO3dS:G!#D|/:?!#D|':H!#D|8!uo$O4O2S:I!#D|-!sa$:I!sa$J!#D|by!#D|3RO2S:K!s;2!|_$LQ7oO4S:M!s>+2gO2S:N!t%8!|+$!#?p&:O!#@d&O4S:P!#D|DJ!s`+QQ7d!#C6$!s}+2O2S:R!s\&!#CC-ZO2S:S!su6B!su+T!tQ%UO4S:V!#D|J!#pO&S:W!y|&!#5:%E!#D|$gO4!zH5p+!+,|$:X!sx6F!sx+!#LH$:Z!t#0!#D|-h!#D|-:[!ty>!#5?%k!#D|+:!#E{35!'U<$S:]O2S:^O2!#Hx01nO2S:!#EB'!#Hx,VO2S:!#EB3}!t8+aO4S:!#4A%cO4fuQ:Dfq!|H&6!#E?8:2Q:8Q!#8G$dQ9l!#E?/ZWS:eQ9lQ1r!#Wd95iQ:]!#Df$:f!$\j$:!zP$h!#Wo':i!#Wo29k!$$Q&rO2S:!#DJ$:kQ!sP81q!sE%lQ:i!#E0%:l!#XD':lQ:lO3eQ:kg04\9S:mQ1qQ9k!#;S$!#XY09lO2Q!t=%Q7FQ9k!s3%!#XV&!u^%3S:ng04]eS:o!uq'O6S:p!t@'nQ:l!#;G&q!#;G5:!z0$r!#;<+kO1!%GB%jp!#;AM!$IlE!#;AP!$0`@np!$J8Ip!$0j0O@S:sp+02DOQS:t!|&6:MQ!#4O':!#lo0:fO2S:u!#<A%O4S:vQ7bQ:U!#8}%!{+=!#<G<I!#<G67!sG38\!#;y&w!#<44x!s95y!#<G&y!#<G$zg04_I!#Z5+!#<G/x!#i/;!t<$!$%V,H!#k$$:{!sI&:{O2O3O4S:|!#<b;!vn8:h!vc-}!vc6!#<b2IQ!#<R0~!#306!#<R0zO2S;0O2S;1!#<R/:DO2Q;0O3dS;2!#<R0z!#<R';3!#<R9|!#<R&;4!#<R/zO1Q;4!sa$5!#<RTzQ7y!#<0$7wQ7_O4S;6!#6H'2hO2S;7!sX1!#;{,Z!#6Q&;8Q8GQ7]!vu$;9!#;{3lQ7d!#9r$!sb+3O2S;!#E''QQ7pQ!$#E%;;O4S;<!#;8A!$-4%S;=!|8/!$;z@!'Jh$;>O2S;?O2Q7oO4!y:5p+01_O2S;@Q7c!t`%A!#;9;i!#;9%S;BO2S;CO2S;D!u$9!#;?-l!#;?+;E!t'3;>!#;?$;FO2S;GO!#[K%!$,o'8FQ7hQ7iO4S;H!to%IO4fvQ:~fr!z[&7!#X~;:u!#7e$;JQ:h!#:e+Q78Q:h!#kg/!$3\$!s/$!~'$;KO2S;L!#;%+?!$2~$;M!%Mx$Q;M!$ok'27f0!$oe,!uX%7IQ1@Q1=g04`5S;N!s1&^S;OQ1@g04a<S;Pf0O1O4O3S;QO2S;RQ24i2i1xi2j2bsn10112i00021112j00!t'%g04b<Q5kO1S;SO2S;T!#<H';U!#;v2:gQ;LO2O2Q;Ug02mHS;VQ:fQ1qQ!-xp+Q:g!sR&!uv%!$sx+5iQ;F!$sM,;W!#[;%!v$88Q6l!v%-!uG$!u<6!u#+`S;XQ3SQ5y!uP$DQ5lO2S;YQ5y!t22f0!st@i2k1o!sy$kS;Z!uz&;!v$%!sn$8G!tD,CQ4HQ;MQ;T!#3d$!s1$!sE$e!w~+Q!wy$Q!wt$Q;PQ5l!wp%g04cT!wB$O6S;[!xs-!w9&;WO2S;\!u|,fCO6!{Q$W!v{$f0O!%cg$!&{C2!#7V$!wr&7F!x#+6!#tn%:h!#qJ+;KO3S;]O3S;^g02i?S;_!sG$!sA%!#UK$;Mg04e:S;`!tq&6Q;^!%Zw+DQ;Q!v,$jS;aO5S;b!uy%S;c!v3'b!v6$MeS;dO3S;e!#@i5;GO2S;f!#@i+lO1Q;>p!$Mc&!#@nJ!$c\J!#@nK!#@i@op!$d$Np!#@n'O@S;!u:$EOQS;h!#5T5;6Q!#9=';8!~l&;\!#II%O4S;iQ7bQ;;!#<y$!#4}=Q!$'>;7!#@^>7U!#@93;j!s95k!#@L%;k!#5G$lg04f`S;mg04gLQ5C!#@95!sn$!sT$n!sD37VO2O3Q;KO5S;o!#@7;!v<2;T!v4+p!v4'S;q!v7'S;r!'4_'!$%s1:BO1S;s!uF,tO2S;u!#8c6S;v!#@C/;lO2S;wO2S;x!#@C0~O2Q;wO3dS;y!#@C/;l!#@C+z!#@C8!uk$!#@C${!#@C-!sa$;{!sa$|g04h8S;}!|T$!tn%!t{%!~A%;\Q!~3%~!}]+;a!#4u%8A!$:]$cAS<0Q1BO2S<1Q1XQ!s4$g02cjS<2g04iaS<3!ww$>Q;nf0!#=86!s+-8XQ8W!#AM$8VQ8FO4S<!#@J,iO2S<5!#=v7p+02[!#=q&<6!#=q25iQ5a!#90+O!#r@&O4S<7!#Am28OQ7d!#@3$!t&+4O2S<8!sG&:OQ8QQ!$7>%<9!|K%!uP<ZQ!$<$%S<:!tf05`O2S<;O2Q7_O4!}`5p+!+SP$<<Q8I!t:%=!#AG;!'ae&S<>O2S<?O2S<@!t]9!#AG-m!#AG+<!#BL05aO2S<BO!#Wc%!$<?'9QQ8KQ8LO4S<C!td%DO4O5fw!#8j&~Q8}O3S<EfsQ24O5p+028O!+K$&i!#GJ%;vO2S<Ff0g02oKS<GQ<FO1O;!#7~%;hQ!}#$!|U7!#4;<!#4J7!#4SC!#cB%S<H!#4C,<I!#4V2!s$3S<J!#4f%<JO2O3S<KQ8aQ!$8C'!#4\-!st$!$PG8<HO1S<L!sD'8eQ<LQ!$7t$!s<%S<MO4S<N!#4w%!v5$!$37%i!}`$SQ7EO3S<!'q<&2@O2S<P!#Mj5!#4S,<QO2S<R!$7H1<S!#4d6!#4a/<KO2S<!#@=%!#4^';uO2Q<TO3dS<U!#4^/<K!#4^'<V!#4^8!uR$O!|r$W!#4^-!sa$<W!sa$XQ!$7CC<4Q!~}+<6Q;T!~B+YQ7bQ<9O4S<ZQ24Q<DO4S<[fwf0!zc$!za$!#I13g!w,49O3S<\!#5x&u!$7G+<MO3O3!s?,8}O3!$760S<]Q<SQ90Q<OQ;tQ2@Q<Q!$74%<M!$6~%!x$%^!s4&<QO2O9S<_O4g05IDS<`!|%&!xu'<P!#9[7<ag05JbS<b!/8I~!/8IV!s/-!+>=8!#SBD!#e8&p+!+D$$<c!#hY02>O2S<!$V<,<5!#57%!$Fc-3;O2S<!$V2<mO2S<g!s_&h!yb$!sJ'8E!s=&!$Uy$<j!#h{;:X!sP&kQ!$Wu-:N!s=&l!u,/FO2S<m!t_<kO2S<n!s_&oQ!#eX+ZQ:`!s=&p!t_%qO4S<r!#i1JbO2S<s!sh&t!#8R-!#z4@BO4O1S<uO2S<vO!$X3,;7!ss&w!w6/:O2S<x!uU<lO2S<!#Xa$S<zQ!#l''7ZQ:S!s=&!$UG$<|!#;K:3<!#;K'}O2S<~O2S=0!uu>!#;K$3?!#;K'!t$3<!,SU&S=1O2S=!u\-9P!td%=3!x3/BO2S=4!u\<jO2S=!zM&=6Q:L!u\-!#p`$S=7O4S=8!ua$=9!'1w$JQ<Pp+01F!~J&!-Wn,!$r=$fAQ<~!{<$!w1$!-{4%<vQ!-H]:3?!#Ct$mp!$nl&!#M8A!+yh/<P!+-z$!/,3,S=:!'JB,Q=1f=O3S=;Q1!+/833<!ts$p+039p+038p+03!s?$6p+034p+03!yI$!xB$3p+032!/,j%p!%4$$!$qb&BQ<!,;R/2n!'T602o!s6130!s621O!'TV3S=<!&z?%!t1'!$|7@3Bp!%-0M!#PK,O@S==!$rJ$XfBO!#qv%!#q|%=!-SF&!%|x&!,l&c!s-&!/6KUi2l2r!&U3$lO2i2m2m!&=[$!yS$7Q<bQ1!#9S~!#9S~!#9S2!$=c&p+01eO2S=?!#9S1=O2S=@Q<wO4Q!#4}'<z!#8o/7^!~%&A!}|%B!#8o;9Z!sP&CQ7dQ!#3Q0EO2S=!#cZ&=6Q!$=6+ZQ9!#8@%=E!t0%FO4S=G!#8@JaO2S=H!sh&I!#8@LAO4O1S=JO2S=KO2Q!#:^/39O2S=!#5#&<oQ!$Bl+ZQ9U!t<&M!t~%N!#7i;;!#7i&=OO2S=PO2S=Q!uF>!#4}%>!#7i;=J!#7i'RO2S=SQ<i!w,/AO2S=!ty'<eQ9N!u,-!$Fr$S=UO4S=!$DU$=!,5Q%I!#7:%E!#7:%I!#7:5=Pp!#5@'!#7:%=K!#7:<>!#7:$!#75Fp+02d!#7:6!tY2S=X!#7=/Rf=!+?L7!#9/$!#7565p!#7'&!#<Q$p+032p+03!tz$I!#7='cQ!'O5,2IQ=O!#70/m!#7@1!#7PF!'dp7!t1/!%<^@3Ap!#7;Sp+02X!'G^%!#`d$I!#7@-S=YO2S=Z!#5s%!#7C~!#7CI!s-$lQ6s!#7,~!#7,R!#6|Z8!#ri,dO2S=!${%12<O2S=\!#4#$!#3r-!#6|/!#GK%=!#`[$=^!#6|;8Q!sP&_Q7d!~u2DO2S=`!~u,!$j-+Z!#]:&S=a!t0%bO4S=c!#6|A<<!s[&d!#6oL@!#6o$eO2S=fO2!#8o038O2S=g!t0&=6!#ZA+7ZQ8!#D|&h!tq%i!#6o;:!#6o'jO2S=kO2S=l!u99!#6o-=!#6o<e!#6o'mO2S=nQ=A!vx/@O2S=o!vx'wQ8CQ<:O4S=!#L+$=q!#6^$H!#6^%D!#5'%H!#6^2Q6sQ=k!#4e+!#6_&f!#6_<=!#6_$!#l{K!#6_:!/'-3!#6\%m!#6\::p!#6W94p!#6M&<p!#7+&1p+030!t6$!#6\'b!#5Q/HQ=j!#6</l!#6L1!#6lF!#6\@HQ=e!#6\@@p!#p9X!#6\&V!t5$!#6\0rO2S=s!#5+%!#6\~!#6\Gp+023!#6V~!#6VI!#6MZ!%,[&p+!,,8$=t!#6M1;O2S=u!#3]$!#3P-!#6M-!sS+b!#gO&=!$oX$=w!#6W;7p!sP&xQ7d!~]2CO2S=y!~],!%+I+Z!$/:&S=z!t0%{O4S=|!#6WA;@!s[&}!#6WL!'{J$=~O2S>0O2!#8J037O2S>1!tq'e!$+0+7ZQ7h!t<%>2!tq$>3!#6W;!'xK&S>4O2S>5O2S>6!u99!#6W-<!#6W<~!#6W&>!tp$8Q=!$d1/?O2S>9!u,'lQ7\Q;=O4S>:!ty%!+-'$1G!#6W%C!#4{%G!#6W6>5!#4`/2!/Ac$>0!#6Z<!'zH$!$>BL!#6Z:G!#6Z8>7!#6Z:9p!#6U93!#6K'!#Xd$p!#6U&o!t6$!#6Z'a!#5O/GQ>4!#6&/k!#6:1!#6jF!#6Z@GQ=~!#6Z@?p!$#hX!#6Z&U!t5$!#6Z/><O2S>!#5R&!#6Z~!#6Z?p+01o!#6R~!#6R@!#hC[QQ!#dR%!|~,:O2S>>!#3B$!#35-!#6<7a!#6<&>?!}D%@!#6<2<{Q7d!~1%!#ax'<lQ:LQ=7!sY%AO4S>B!#5e8<k!#5TL>O4O1S>CO2S>DO2!#7G036O2S>!$nw&<wQ:_Q!#h#%>F!#5C;8!#5C'GO2S>HO2S>I!vl7!#5C0;!#5C;>C!#5C'JO2S>KQ=vO4Q!#lF'=3Q<cQ:WO4S>!%6s$>!'lP$1F!#56%!+-y%2F!#567H!#3</!%eI$>f>Q>D!#59<;!#59$!$`kK!#59:F!#599J!#59:8p!#5492!#5&&!#d}+!#54$n!t6$!#59'`!#4-/FQ>!,+]/2!+9u1!#5IG!#59@FQ>C!#59@!{|$!$5vU!#59&T!t5$!#590NO2S>O!#59~!#59>p+01k!#51~!#517!#cp[SQ!#a:%!#4S+9O2S>P!~n%!~a/!#5$7`!#5$'Q!}6%!$}Y3=MQ7d!}n%!#_H'=3Q9NQ=U!sY%SO4S>T!#5$8=C!#5$L=!#5$$UO2S>VO2!#AO035O2S>!%?]&<lQ9_Q!#dg%>X!#5$;7!#5$'YO2S>ZO2S>!$^YD3:!#5$<U!#5$'\O2S>]Q>?O4Q=!$0t&<iQ=?Q9YO4S>^!tl%!,RO%E!#5$%A!#3F%E!#5$7Z!#3'/!#L+$=!xD$Q>V!#5'<:!#5'$!#4~F!xd$!#5':E!#5'9\!#5':7!#4~:!t^$op!#bn-!#4~$m!t6$!#5''_!#3x/EQ>Y!#4S/!+H21!#5;G!#5'@EQ>!+f7@3!w6$!$CvU!#5'&S!t5$!#5'0`O2S>a!#5'~!#5'6Q;G!#4y~!#4y-!#ad[I!#_;&!#4C+8O2S>b!~^%!~Q/!#4p7_!#4p'!$V-$>d!#4p3hQ7d!}^&!#]I'i!#]I&O4S>eO4S>f!#4p9_!#4pL<!#4p$gO2S>hO2!#64$!#4p'4O2S>i!s}'3Q8VQ!#b[%>j!#4p;!+Q@&S>kO2S>lO2S>m!vl7!#4p09!#4p<g!#4p'nO2S>oQ>QO4Q=!%aj&=AQ=[Q8OO4S>!#D`%!#`[%D!#4p%@!#33%D!#4p7l!~p0!&%3$<!xD$Q>hQ1rQ>n!#4q79!#4q$!#4lF!xe$!#4q:D!#4q9nQ>n!#4r86!#4m9!#Pv$np!#SJ/!$&J+D!#4r'^!#3g/DQ>k!#4B/!+V61!#5&G!#4r@DQ>g!#4r@!w8$!$QeU!#4r&R!t5$!$$^1>r!#4o~!#4o-Q;S!#4g~!#_u^c!#]B&!#41+7O2S>s!~L%!~?/!#4^7^!#4^'t!|l%u!#4^2>2Q7d!}L%!#[P'=A!#[P&O4S>vO4S>w!#4^9x!#4^L!+d-$>xO2S>yO2!#5z$!#4^'3O2S>z!s}&<iQ7wQ!#`b%>{!#4^;!+`v&S>|O2S>}O2S>~!vf7!#4^08!#4^<!&+1'?0O2S?1Q>cO4Q=!%hK&=]Q=tQ7lO4S?!#`]$?!+~s$1CQ<Pf~!~u&C!#4[7}!~Y0!&=\$;!xA$Q>yQ1rQ?0Q;S!#4\5!+bn$!%xAK^!#4\:C!#4\8?0Q?0!#4\85!#4W:op!#4M%!#Rp,!$#l+C!#4\']!#3Q/CQ>|!#4+/!+kp1!#4lG!#4\@CQ>!-7I@3!w9$!$_>U!#4\&Q!t5$!#4\1?4!#4\~012=p+01_!#4Vx!#]y[Y!$EF&!#3x+6O2S?5!~;%!~-/!#4M7]!#4M&?6!|[%!$Xh3<pQ7d!};%!#Zg+]!#Zg&O4S?8O4S?9!#]y9{!#4ML:O4O1S?:O2S?;O2!#5i$!#4M'!xR$<!tO'A!#_J,?!$Xp;3!+t[&S?>O2S??O2S?!$XpD37!#4M;?:!#4M'AO2S?BQ>tO4Q>!#75'vQ<sQ:QO4S?!$Xx$?!+_J$1BQ<Pf}!~f&B!#4M6??!~J0!&J~$!}'$6Q?;Q1rQ?AQ;Sp+01j!#4P37!#4P$!#4KF!xf$!#4P:B!#4P9AQ?A!#4P84!#4K:np!#4A%!#R@,!#}]+!$Cc+\!#3E/BQ?>!#3x/!+yR1!#4`G!#4P@BQ?:!#4P@!so$!$lcU!#4P&P!t5$!#4P2E!#4Pzp+01[!#4Ho!#]8[[!$@n&!#3j+5O2S?F!~,%!}x/!#4?7\!#4?'G!|M%!%xh3=EQ7d!},%!#Y~'=v!#Y~&O4S?IO4S?J!#Af9M!#4?L9!#4?$KO2S?LO2!#5[$!#4?'1O2S?M!s}']!#^a,?!$@y<!,'c&S?OO2S?PO2S?!$@yE6!#4?<!/f$&S?RO2S?SQ?6O4Q>!%>v&>?Q=HQ9SO4S?!%@4$?U!#4?$AQ<Pf|!~U&A!#4?7P!~90!#]0%!xA$Q?LQ1rQ?R!#4?%ip+01e!#4B16!#4B$!&TMK!#4B:A!#4B9RQ?R!#4B83!#4=:mp!#43%!#Qj,!#{E+A!#4B'[!#37/AQ?!$@h0!,0]1!#4RG!#4B@AQ?K!#4B@!w?$!%;jU!#4B&O!t5$!#4B2V!#4Brp+01W!#4:f!#\Q[R!$={&Q<8!}j%!}]/;TQ<!#@z%W!#3a3aQ7d!|O%!#Xo'>?!#Xo&O4S?XO4S?Y!#3a9h!}S06cO2S?ZO2!#4Z$!#3>'0O2S?!#hd&=v!#]/,?!%f{;32!#3>']O2S?^O2S?_!uy7!#3>05!#3>;6c!#3>'`O2S?aQ?GO4Q>!v/'>QQ!$t2%S?!%HN$?!-,f%@Q<Pf{!}Q&@!#3>7^!}51!#[V$p+024Q?ZQ1rQ?`!#3>%hp!+i?&`!#3A/5!#3A$!$YYK!#3A:@!#3A9`Q?`!#3A82!#3<:lp!#32%!#PP,!#yM+@!#3A'Z!~60@Q?]!~i0!,EQ1!#3QG!#3A@@Q6c!#3A@!wB$!%\CU!#3A&N!t5$!#3A2d!#3Ajp+01!#[G^!#Z{[q!$:T&Q;:!}\%!}O/;TQ;!$ej$?e!#303zQ7d!|A%!#WA'>Q!#WA&O4S?fO4S?g!#308>2!#300ZO2S?hO2!#4%$!#AB'oO2S?!#\O&>?!#[Y,?!#gh<1!#30'kO2S?lO2S?!#ghE4!#30<!,Kj&S?nO2S?oQ<6O4Q>!&D:&>!#^a$cO4S?!#gh$?qO4f~Q<Pfz!}=&?!#3,7l!|y1!#Z$$p+023Q?hQ1rQ?n!#3,%gp!+uA&!&Q7$!#30,!,Hm$!$UIL!#30:?!#309nQ?!#go9!#uJ'!#3'2kp!~y&!#O3,!#wR+?!#30'Y!}}0?Q?!#go0!,Qk1!#3@G!#30@?Q6Z!#30@!wE$!&,[U!#30&M!t5$!#302!#gocp+01O!#3$T!#YM[T!$t/&Q:R!}K%!}>/;TQ:!#>N%s!~w47Q7d!|0&!~M+c!#Uk&O4S?tO4S?u!#X}9p!#KdL6!#Kd$vO2S?wO2!#4;$!#3B'!}a$!$hz&>Q!#ZN-y!#3B;!,YB&S?zO2S?{O2S?!vJ8!#3B03!#Kd<!+h8&S?}O2S?~Q;8O4Q?!%'8&>tQ:XQ:YO4S@0!tl$@1O4f}Q<Pfy!}O&>!#3B7{p!}30!{g$6p+022Q?wQ1rQ?}!#3B%!&|@$p!,3[&Zp+01V!#3E'3!#3E$!$R2K!#3E:>!#3E9}Q?}!#3E8!#su'!$w77hp!#N9/!#u~+>!#3E'X!~:0>Q?z!~m0!,^B1!#3UG!#3E@>Q?v!#3E@!wH$!&bqU!#3E&L!t5$!#3E1@2!#3EZp+01K!#3=K!#XB[V!$oR&Q9T!}=$S@3Q!}3/;TQ9!~\%@4!#373UQ7d!{}%!#Tc+t!#Tc&O4S@5O4S@6!#K:9!%W806TO2S@7O2!#40$<!$U6&>c!#Xn,@8!~_;2!,gL&S@9O2S@:O2S@;!uo7!~_12!#>{<T!%Xn$@<O2S@=O2S@>Q:OO4Q?F!sr&?6Q9ZQ9[O4S@!$GN$@@O4f|Q<Pfx!|l&=!~b7@!zu$!|P,!#W@$p+021Q@7Q1rQ@=!~b&ep!,57&]p!,Gf&Up!,}e$!u8'p!$N=N!~e;=!~e9@=Q@!$5i8!#q~+!$rb7gp!#M`/!#t/+=!~e+W!}Z0=Q@9!~50!,lR1!~uH!~eA=Q6T!~eA!wK$!~`Qp+02LO@S@!,b-$!%Qy$=!~h3B!~hSp!$XK$!~`A!#Vh[L!$k:&Q8J!}$$S@C!}'0;TQ8F!{:%D!#pg3:Q7d!{r%!#S|'?6Q!%I0+@EO4S@F!~W:a!~W1KO2S@GO2!#3P$<!$_S&>t!#Wd,@H!~W<n!~W+IO2S@JO2S@K!uo7!~W11!~W=!#bv$S@LO2S@MO2S@NQ9Q!#Z3$!uc&G!%M%&S@!to&PO4f{Q<Pfw!|^&<!~W8Jp!|B0!#VY$p+020Q@G!~W$M!~W&!#VY$p!'1H5!u8,p!$K[Q1L!~Z9<!~Z:MQ@MO3S@Q!~]7!#p3'!$n`7fp!#M8/!#r<+<O<S@R!~`&V!}U0<Q@!-Kv/2!-'j1!~pH!~`4S@S!t426!#c6A!v2$!~^Qp+02KO@S@TO4S@!sb$!xY$<O!zY$VO2S@WO2S@XO2S@Y!~r%!$}/Kp!$+S$!~j8!#VA[i!$gD&Q7f!}2$S@[!}50;TQ7_!{D%\!~a3;=Q7d!{|%!#SU'?GQ!%o4+@]!%V#:=z!#JHL!-0&$@^O2S@_O2!#3z$<!&s9&?6!#W],@`!#3%;!-%k&S@aO2S@bO2S@c!v17!#3%00!#3%;@!,gu$S@dO2S@eO2S@fQ8F!#Z+$!sr%<6!%ss&S@g!to%hO4fzQ<Pfv!},&;!#3%7bp!|f0!#VU$p+01oQ@_Q1rQ@e!#3%%!#VU,p!'$f0!u8,p!$IYQ!'%E%!#3+6;!#3+9eQ@e!#>`8!#nr'!$k/7!~r$!#Lw+!#p{+;!#>`'U!}p0;Q@a!~N0!-0h1!#36G!#>`@;Q@^!~{A3p!~vTp+02JO@S@i!#>`$I!t8$!#>`2j!~lCf~!~a1!#Uz[a!%MZ&Q:_!|a$S@k!|d0;TQ7o!zs%l!~X3:WQ7d!{S%?!%V},!#Rk%O4S@mO4S@n!~[:7!#>;0XO2S@oO2!#3Q$=!sw'?G!#Vv,@p!~8<!->8&S@qO2S@rO2S@!&~$Eo!#>;<X!~8&tO2S@uO2S@v!%c7$!%Nb';8Q:SQ:TO4S@w!to%xO4fyQ<Pfu!|9&:!~88rp!{u0!#UK$p+01nQ@o!~8$u!~8&!#UK2p!,<$,!u8'p!$FwQ!,2F/!~;4:!~;:uQ@u!~;9!#ml'!$h17!~+$!#LP+!#ou+:!~;+T!}00:Q@q!}c0!-<51!~KH!~;A:Q6X!~;A2p!~6Tp+02IO@S@!-DH$!%ta$:!~;3z!~;;fz!~3$!#Tp[a!%GD&Q9_!|S5;TQ7!#9t%{!~#39YQ7d!{B%!#R0';8!#R0&O4S@|O4S@}!~#:U!~#1=O2S@~O2!~x%!%bw-!#Uf+A0!~#<!-LI'A!s'$2O2SA3!ul7!~#1n!~#+SA!~&5!&qk$SA5O2SA6O2SA7!%oO$!%H{':OQ9UQ9VO4SA!#p?$A9O4fxQ<Pft!|$&9!~&7A!y@$!{d,!#Tk$p+01mQ@~Q1rQA6!~&&!#Tk7p!-b1$!u;'p!$DEQ!-SL$!-aY$f|!~&39!~&9A6QA6!~&9!#lf'!$e07!}s$!#K{+!#no+9!~&+!#H109QA!}R1!-GI1!~:H!~&A9Q6=!~&A!vs$!}}Qp+02HO@SA:!~&%G!t8$!~&2A;!~&3fv!}z$!}q4<[fwQ<P!%k:6!y`,<?p!wB0!#Ot$p+01lQ<;Q1rQ<B!y`&!#Ot7p+01!-Tm%2!-WM$!$=UO!,wr-f{OO!u$%0!u$5!y`/<BQ<BO3SA<!yc7jp!$kh>!#F]1!#i5+8!yc+R!xX08Q<!$AM0!-a#1!ysH!ycA8Q5`!ycA0p!y^Tp+02GO@SA!%^5%F!t8$!yc3!%^8'frQ6:!yR&<a!y6,;Cp!vm0!#J%$p+01kQ;?Q1rQ;G!y6&!#J%7p+01!-]]%2l!y6%!$6IN!-`4$Cf~fzOO!%q:<A?!y6/;GQ;GO3SA@!y6&r!y6/!#aU'!&3U<!#A[+!#c^+7O<SAA!y9&Q!x-07Q;B!xa0!-gJ1!yIH!#V74AB!t43>Q;gO4S!,kV$E!td%1O2SADO2SAEO2SAFO2SAGO2SAHO2SAIQ4HQ1EQA?O2Q6:QA@QAH!&RY%;G!s:%!v?&AGfj!sI$AQAFf<Q6!ti$QQA!t7$<!sA$BQADfb!s1$!tR0f;f:O4!s$,SAJ!s5/!s$?!&8c%!&8X~!&8X[!&7X%Q<aOReO!/?=&!%xa,!%zQ$5CQ<PQ!%}u3AK!&E@73eOBOBi2n3sf!&nn$nOB!s-9!t?&7OQ1!'8g-Q86Q8mQ!'7X2!'_W8!t<$!su%!~H$!vN$gf0p+025O!2'g$_!#6@$!'im,!'lF'AL!'ir&!s9%Q!'`6&Q!'`'4!s[&1O3Q!'^G9AMQ7LQ7MQ!'ZI6Q6{!'ZG~!'ZGXAN!#5_%!'ZGECp!'ZG~!'ZGES!'KH$!#I-,!'Rk-rQ!'PU2t!';Z&Q7wQ!'Na%AOO4SAP!'CY9O7Q85Q89Q8?!&SN;!'HZ-!'207!',`%!'2$,AQ!'EW?!zc$!'ER4ANQ!tw<Q8`Q!'B2'!sL$!&,5-!'cN%SAR!|W7SAS!up9sQ8tQ8v!&/C8!'4w$AQO4SAT!'?0<!uB$!&-k&ARQ8|Q!'>L3ASQ90QAR!'>G591Q!'>1A6Q!&QH%!+]I%AUO2SAVO!'>1;6QO2SAWO2SAX!&Ov'AY!'>15AVO2O2QAY!'&u/!sB%!+]{$SAZ!&d~'AZQAZ!'>D/98!si'!'>9$!s3$!'>96AUO3SA[O3SA\!'>9+AUO3O6SA]!t/'\QAZ!&dm%A^!#3Z/!'>-&!'ss9lO4!'>C~!'>CXA_QATfsQ8m!'>Cz6!'eN,SA`!&;j3Aa!s95b!&;}%Ab!yd%c!'>@;!sd$!'>@8!t:$2O3QAUO4SAd!'>@VAXO!'>@3Ae!'>@7!ui+RO1SAfO1SAg!uJ+2SAh!'>PCAcO2SAi!&;~18mO2QAiO3dSAj!&;~/Ac!&;~'Ak!&;~8!ul$O4O2SAl!&;~-!sa$Al!sa$m!#6S59dftQAh!'7LH!|B%nQAX!&]L,9fQAXQ!'6vA!~d%!''i$SApO2SAq!'6v1A!&Za&1>Q9mQ!sF+!'6d3AW!'6d&ArO!'6d&AXO2SAsQ9pQAWQ9qQAW!'6Z~!'6Z39sQ9vQ9wQ!'50BQ!'5%~!'5%E6\!+JJF!'4sO!'4p%!'4f3!xc%tO2Q1[QAt!'4f;Q:!+nM-!'3|~!'3|sAs!'3|&Ar!'3|$Q:2QAX!&zF$AuQ:5!|+$!'3b$Av!#9R&uQAr!#9R&w!#9R/!'3L&!#9R9mO4!'3a~!'3aXA!$;[&!'3aI!v]%AoO2SAyO!'3l3AzO4!#4D9Q:?Q!'1[RAqO!'1['A{Q!'1[,!t7&!#8/2IQ!#7w0|!'1K7!'151Ah!'15'A}Q:HQ!'0>=!'+{-:ZQ!''-1!'&f7!|Z%~!#@m$]!#u4%!vM%B0O4fuQA|!'%xEAy!zX%B1QAq!#7k,:eQAq!'%s?A~!#7c$B!&k8%B3O2SB4!#CY'B5!#CY2Ap!'$Q%SB6Q!sE8!'%h%B7QB5!#84%B7!#Ch'B7QB7O3eQB6Q!'%c$Ap!'%c6!xN$!'%c+!tE'!#D$&!uN%3SB8Q:o!u\'O6SB9!t6'8QB7!}C&B:!}C1r!}C@n!}C$!'%h~!'%hK!'$h+B!$C`6!'$h=B!wI$<O!&}''B=Q!&}',!yt>Q:zQ!&~<RB4!t7->!t76!#BL5IQAfO1SB!2Xu+2SB@!&~D7!&~-1A|!&~-'BAQ;3Q!&}7=!&{6-;AQ!&y:1!&xr7!}K$BBO2SBCO!&xr+!&xa%BDO4fvQB@!&xaEB<!zc&EQB4!&xa0B4Q;LO2Q!&vB4B3!&vB+Q;VQ!}Q$!&v=-B3!sM&!&v=5BB!&v=,BFQ!&uH';YQ;ZQ!&sJ6BFO2SBG!&sJ,?!&sJ$BF!&sJA!xd$!&sJ+!u/'!&sJ&B4!&h/$BHQ;_QB4!&s72Q!&s2,BH!&hS,O5SBI!&r~%BJ!sS&BIQ;dO3SBK!~&0!#a:&!~&:oO4SBL!#aR~!#aRUOQSBM!|i6!&r+7BGO!&r+'BNQ!&r+,!zH>Q;lQ!&p#1!&oO$BDO4SBO!&oO5IQ!}@,SBPO2SBQ!#jV7BRQ!&o11B@!&o1'BSQ;zQ;|Q!&n5;BG!y+&T!&n57!&m},Q<2Q!&msB!&aH1!#<P2iQ6W!&m+8BUQ!&ah%!~~,<=Q!&jq1!&jQ16WO2SBVO2SBW!&jT'!&jC%BX!&jC/B@!&jC$BY!&jC?BRO2SBZf0Q<GQBZ!&j>,BMQ!wn$!wL7!&j>QI!sD4!sJ-!'lN$SB[!#7,'1SB\!s3,!s$9SB]!#U:%B]O2O3SB^Q8ag04jQSB_!&j>5!sy$!&j>8B[O1SB`!&j>,B`!&j>%!s<%SBaO4SBb!{6&!v5$!'{4%4kCSBcQ<OO1SBd!{;61!'<@7K!u<'e!uO5fO2SBg!#:P6!s%$2>O1SBhO1SBi!s[,jO2SB!2I71SBl!&k2CB^O2SBm!#V21BQO2QBm!|_$n!#V2/B^!#V2'Bo!#V28!vF$O4O2SBp!#V2-!sa$Bp!sa$q!#bm8!&jZ$BXO4SBr!&jZIBcQ<\O1SBs!{`'Q!&jT+BaO!&jT+BQ!&jT6BtQBlQ90QBdQBPQBfQBj!#cA%Ba!&jF%BfO2!s1'jO2O9SBu!#cT-BCQ!'5U,!'2K8!'5M%!s%+!2~4'SB!%`X'Q7I!|f$!'0_-zQ!'5P,BwO2SBx!'298!si$g04kaSBy!yV'!#:4630O4SBzO2SB{O1SB|O2SB}!#HB+~!#>Q3B!#<U&B~Q;V!#@3$!#>Q/B!sM&!#>Q/6!'5U?9Q6lQ!ur$!uG@Q!uBB1O4SC0O2SC1O1O2SC2!#[$'!'6&,g03>ig04m:SC3Q!um$C!$zd$!'6;6!t_;!t&+k!v@&B|!xb,8G!sF,!'63&B}O!'63&B}QB}!'63&!xR6g04nW!th$!'6:'oo!s6%6!'9&-BV!vS$g051T!$&j-!#}2$C3!vK%g053:g054W!xn;C5O1O2!#}k&g02D:SC6QBvQ!,cM$Bvg0561!se8p+02HO5SC7!-[g$!#~U%Q3!1f`-!tW+7NQ!t;1!tt/8j!to:!sU9:G!sUE!tI'!$,b%g00W[!s\%Q11Q10O1g05;b!so;3!ty:4:^!tyP=?!tyH3x!u/5+02O!tR9<;!tRF!x40Q!,hQ$BvQ!wt$!wv,C3Q3i!s[A!#4_-Bv!#4_'C8!sr3!u0/N!u06p+02K!s>13g!vS7>\!w&P@:!sUH3e!u^1p!,,?$!wK-!20#+C4!v0KC8!v0,9!v0;g05C7!ts4!$5<,O5!tz$!$/q2!s$NSC:!#9Q0!s%~!s%~!s%~!s%IC9O1!s$~!s$~!s$CSC;QC4QBvQBVf!-T'$?!z,$Q5|!{Z%O2SC<!#^b%!sA%g05DUQC:QC;O2QC<O3eQ4HQ4CQBv!sO%!s1$g03=MQC4O1!sG&1>!,BD%5`Q4!sd$1O2O1SC=!#_i+VQC=O3eO<!#U?$6!'IcBBC!#U?0B!#U?1C!#O9$C>Q;_QBC!#U?<7QC>QBvQ1DQBwpB012jSC?O5SC@!#?T2BLO!+iV$CAO3eSCB!sr&C@QCAQ;MeO3SCC!'I[5<BO!,#_&BzO1Q5`p+!&k:Mp+!&gyWp!#UU?QA=p+02FOQSCDQBrfwQBk!#H'4!'GkB!#O21!s+$2B!z&3E!z=5F!#Nk%CFO2O3SCGQ;mg05F3!'Ga+1HQ8[O1!#NU+!sn$!sT$!#}O38cO!'Gf'CI!#Ve/!#Ja$!#SV:!s+&ZQB}!$Tp$!#SN4CJO4f!-pr'!#WE-!#N,'O2SCK!#Ka6SCL!#Mt/CGO2SCM!#Mt2kO2QCMO3dSCN!#Mt/CG!#Mt'CO!#Mt8!ue$O!}f$P!#Mt-!sa$CP!sa$Q!#XL48!|9'V!|9&RQBvQC?!#F@%!#XG=CH!#XG'!$W?-A0Q!$V+1!$Ud7!$00$O2SCS!$U^'!$UM%CTO4O5fx!th'k!#WW$CUft!#WW'9!#WW3CLO2SCV!#WW$CVO1O;!#HZ&{Q!/7j7A6!}F+C0O1Q!,|B$!',nKp!%P$Np!}KJQA:p+02GOQSCW!z{,!w#A!z{+8G!z{%!vr6XO4fxQCK!$YA6!$%P/>Q78Q<;Q!+M-2A!+Lp+C!$5e35`!+L5&C!$5e&<BO2QA<!+Le3<;O2!+Lb,!s`'!#pM&<;!+<K$CZQ7KQ<;!+LT,C[!x#&CZQ<B!#pP%C\!#6h%CW!vJQ!zQ%C!$]J'C]!vU7^!vU<Q9CQ!+I41!tHAC]Q!$^2,!t/'_!t/$!#3[2!#3^$hO1SC`!#3c-a!$^H7!+Hv1CK!+Hv'CbQ9JQ!+H#=!$m2-@pQ!$kwAn!#St<2O4SCc!xD%!vm$d!zL$!$kt%!$kc%CeO4fyQCa!$kc6!#na1@~!xw&fQA6!$1v16!$1v<@t!#y-$CgO2SCh!$1k25!$1k/!sF+!$1k4!+AQ'Ci!$1k+6O2SCjQ9pQA5Q9qQA5!$1k~!$1kc9{Q!+<QDLO4!$]@,\O!-[&$!$/B~!$/ByCj!$/B&Ci!$/B,6!$#h$CkQ:5!yP$!$/B$Cl!#3S&kQCi!#3S&m!#C=5@u!#8u+cO1Q6Xp!%GY>!$q7;!#8znQ@yp+02HOQSCn!~%HCdQ!$v<,!}F'o!}F<!$-xA!$zC1!#6K%hO2!$zK&CpQ7bQ@m!#o,$!t7&!#Ar4!#550q!$w[7!$-x1Ca!$-x'Cr!$-xA!u%0!%/x0!#4L%O4SCs!ty$!%/K/@`Q!%,mA!#5b=3O4SCt!#5b'Q!%,g,!%,V%CuO4fzQCq!%,V6!$/j1@u!{$&vQCh!$/j0Ch!$/j?@d!#5b%w!#|e$CxO2SCy!#=^+z!#=^2Cg!$/j&C{Q!sE8!$/j%C|QCz!#63%C|!#O#'C|QC|O3eQC{!$/j%Cg!$/j6!y@$!$/j+!tE'!#>C&!uN%3SC}Q:o!u\'O6SC~!t6'}QC|!}k&D0!}k7e!}k,tO1Q@!|s$!%^e;!}p7!&-CKp!}pJQ@!t0$IOQSD1!z_E!y~/CwO2SD!vL$!zr%D3!zr/!ye>!$/[A!tB8Cy!t7-4!t76!#@=57Q2?O1SD5!~--D6!%5u7!$/[1Cq!$/['D7!$/[A!u10!%Fc08G!%Fc&D8!u%$E!~-0HQ!%DxA!~->!s{$9O2SD:!~1+!%Du+!%Dd%D;O4f{QD6!%Dd6!#@j1D2!{F%D<QCy!$0M0Cy!#s8C<!+%_/!'~\CCSD=!~#4x!#Y+&D=Q;VQCw!$1A1Cx!sM&!$1A5@L!$1A,D>!#r%>=!+$XR!$23;!1<D&D>O2SD?!s{,fH!#[r$D>!#[rA!{<$!#[r+!uy'!#[r&Cy!#R_$D@Q;_QCy!#[r<;QD@!tN'!$23$DA!$23%D!#[S&DA!$23$D!#[O6@MO2SDD!#4N%D9O1SDEQ6Kp+!%xB=!%Hg:!#4VoQ@Tp+02JOQSDF!}&E!|I%D?!%,A%O4SDG!}2/!{z>!$2#5!%Ps$D;O4SDHf{!#>l5!#3d+SDIO2SDJ!|{7SDK!$2#2D6!$2#'DL!$2#:<!xx&D?!xx&M!xT-!$2#[!%_k1!#XX15iQ@<!$2#1!%`3%DN!vi$5!#4u/8Q!%^HA!#4u=5O4O2SD!,:K&Q!%^B,!%^1%DPO4O5f!+}B&D6!#Yp$DQfx!#Yp'=!#Yp3DKO2SDR!#Yp$DR!$2I,DFQ!x8$!wn7!$2IKI!s81!'ua9!s%&!,/,-D!40m-DT!s3,!s$9SD!$1q$zQD!+9t$DVQ8aQ!$2S7!st$!$2S8!tD$!$2P+1!$2P&!-t1%DWO4SDX!{_&!v<$!$-,%!$2C:!ua'!$215DYO2SDZQ<!1sK1SD[!%Wb7!#ba-DVO2SD\!#ba1DJO2QD\!|7$]!#ba/DV!#ba'D^!#ba8!uM$!y{%_!#ba-!sa$D_!sa$`!$1W8!%h$$DPO4SDaf|f0!%eK6!$1W2!$1O&DJ!$1O+DWO!$1O+DJ!$1O6DbQD[!$1O%DIQDYQ2@!$1O%DW!$1D%DYO2Q<^O9SDc!$1G'D:Q!#b#7@=O!/mh$!-9Q$!&=I<!%e2:!#7ooQ@Ap+02KOQSDd!y{$a!%i=;SDe!#Xp'!'wI$!uN%!#:;$D:!#:3~!#:3Wf!|D+!%`,8SDgQ<!'y2~!'y2~!'y2>=zQ7w!#7^$=!,J=,?x!#_U$Dh!&=3-@O2!#8m2?!&t^%;TQ=!&>w$DiQ!'G+:!'H=%SDjQ7dQ<z!%}i-K!t&6!+M0%DkQ;:Q=!$E^$Dl!+2|C7\!%Nv4:0O2SDmO2Q<!uI0?O2SD!,P-3?!'cm%DoQ>sQ=}O4!%Om4!&#>'!37;'DpO2SDq!u?3!s{'!#<8DG!#5;$rO!%Q/8:!/=[&SDsO2Q<!+6N/GO2SDt!u?4i!u?&uQ7fQ!'Hq$O4SD!,n-$1O!&tt%!0'9%2O!#7{,1|!'f1$Dqp!'R:%3?!'VP%Dm!'&\6D!%M5'!#4XG!'v>CDw!%8~-Ds!'&U:Ap!'DN%!'uz,!'V:+9p+03Cp!'tE%!&tk%!'v;,i!%7f'fBQDp!$/t'p!&%u$!s604!s625!s626!%?+?fBQ:!/u]@3Gp!${rR!#5I$!&#H&]!'v53DxO!%E`1!s-&!'8K~B!'ep>!s-&!x}$<!'Fv~!'Fv@!#6Jv7Q:L!#6J%4!#3n$!#3a'DoQ;TQ<!$kE$Dy!#5y2<tQ7d!~02J!#3O'DuQ:RQ!+'t%Dz!#5WC!+1w/!#3F$!#ks@FO4O1SD{O2SD|O2!#7A03>O2SD}!tZ'kQ?5Q<k!#5i?!3Le'D~O2SE0!#5i\FO4O2SE!%_r:D!/mU&SE2O2Q=6O4Q!+2Q'Dh!'Hy+O4SE!&ua%N!#5K%J!#5K%N!#5K5E0p!#3['!#5K&|!#5K6E1p!#BxN!&&8:!tR-SE4!#5N-E2!#5N:@p!#5I9:p!#5?&Bp!#5v&!sX$6!t9$!#5Q'h!%F9/NQD~!#4|/2!#541!#5dF!%MZ@NQD{!#5W@Fp!#F9X!#5W&\!uX%!#5Z0E!#5:&!#5Z~!#5ZOQ!'tL~!'tL~!'tL0=UQ9!+<h$Q=T!#3;$!#3--;TQ<!#ro$E6!#5G2=IQ7d!}f%!#5G'I!#5G+hQ9TQ!+%R%E7!#5GC!+,k/!#5GFEO4O1SE8O2SE9!#B&23=O2SE!%wL&DuQ?FQ=C!#5G??!#5G&E;O2SE<!#5G\E!#5G$=!#5G9E8!#5G'>O2Q<eO4Q!+/:'<h!'I@+O4SE!0b1$1M!#5G%I!#3s%M!#5G2Q6sQE<p!#3U'!#5H%E9!#5H7!&G3$p!#NyI!#5H:!3]&3!#5E%>!#5E:?p!#5@9!'cu+Ap!#5m&!&vR+M!#5E'g!#4:/MQE!1~n/31!#4}1!#5UF!#5E@MQE!/~A@3Ep!#R7X!#5E&[!uX%!#5E1!#3u&!#5E~!#5EGp!%`%$!'s5~!'s5~Q<:Q8C!#56%o!#3&$!~u/;TQ<!&,/$EA!#563dQ7dQ!+M7/2H!~t+<hQ8JQ!+#q%EB!#56D[!#56Q!0cG$ECO2SED!#AO&!#56'<O2SE!'Wt&DhQ<8Q=_!#56?!0`4&SEFO2SEG!#56\D!#56$H!#56:!'cl'EIO2!+>T$!+,L+z!'I^+O4SEJ!#56$L!#56%H!#3a%L!#567Gp!#3F-2H!#59$!'cc7EHp!#}lN!#59:L!#599I!#59:>p!#549!'cu+!#T6$p!&wI/L!#59'f!#4-/LQEF!#4a/0!#4q1!#5IF!#59@LQE!'c\ADp!#`EX!#59&Z!uX%!#591K!#3i%!#59~!#59?p+024!#51~!#51@!#5$Z;=!#^\'>9!~t%!~g/;TQ=3!|j%L!#5$3}Q7d!}G%!#\V'<z!#\E+SEM!#4v:Dj!#4hL!4,v$ENO2SEO!#@p&!+\E'<h!#aA+!#4[;=!#4['PO2SEQ!#4[\C!#4[$R!#4[:N!#4['S!+I4&!+'P+o!'I[+O4SET!#4[$K!#4[%!0n-%2K!#4[7Qp!~h/!%y[$Cf>QEO!#4^7Rp!$>9N!#4^:K!#4^9S!#4^:=p!#4Y9!sD$5p!#_~/4p!&:x&K!#4^'e!#3S/KQE!1Z5/!+VkG!#4n2!#4^@KQEN!#4^@Cp!#mxX!#4^&Y!t5$!#4^2U!#4^~!#4^>p+020!#4V~!#4V7!#4MB!+dz-<|Q!+b1A!}W>B!}W%!-AP&Q=!+CY%=4Q!+a$%E!+Pl%!+a$CQ6s!+a%/p!%|~&!'{P$!+a29EVp!$Z;N!}1;!4;N3!+`vk!t+$!}#+d!{t0JQ<}Q!+`+/!s<&uQ!+_/'!sf%!{52X!{5~!{58Q@M!{'~!{'0!zzC!+[\-=NQ!+YBA!zz>A!zz%!,Yg&Q!+Y?&=TQ!+Xh%EZ!zz%!+XhCQ6s!+Xi/p!%~5&!'uJ$!+Xr$Q=R!z{3Yp!$lXN!z{;I!#9-8=RQ=RO3Q=YO2SE[!yI~!yI0!'cu~!'cuH!+Qp-=iQ!+OcA!y8>@!y8%!'I+&Q!+O`&=oQ!+OB%E]!y8%!+OBSp!-]x&!'mj$!+OK$Q=m!'`02E\p!%I=N!y9;!+OF;Q=mO3Q=rO2SE^!y9~!y9$p+01d!y3y!y&D!+HC,>3Q!+F6A!y&>?!y&%!'wP&Q!+F3&>9Q!+Em%E`!y&%!+EmXp!'f9'!+Es$Q>7!&8I%o!y,/_p!%O?M!+EqTQ>7O3Q><O2SE!'~${p+01`!x}p!xtC!+?R->FQ!+=gA!xt>>!xt%!+PP&Q!+=d,!+=S%E!'E#%!+=S]p+02:!+=V$Q>J!xt&np+01j!xw,b!xrKp+!+=WVQ>JO3Q>NO2SEd!xwsp+01\!xog!xfD!+78,>XQ!+5MA!xf>=!xf%e!xf+!+5J+!+59%E!/2D$!+59iQ>\!xf&mp!'W/+!xi&ep!$-+N!xi;!+5=;Q>\O3Q>`O2SEg!xikp+01X!xa^!xXD!+-x,>jQ!+,5A!xX><!xX%h!xX+!+,2+!++y%E!&fi$!++yl!xX&lp!'PI1!x[$!$3\P!x[;!+,#0>!'@IgT!x=U!x4D!'~N,>{Q!'|cA!x4>;!x4%j!x4'!'|`,!'|O%E!2?8%!'|Okp!&@A'p!'IM16QEjp!#swN!x4;!'|W0!'xj\p+01P!x+L!w{C!'u|-?=Q!'t9A!w{>:!w{%l!w{+!'t6+!'s}%Em!w{%!'s}pp!'B-:QElp!#jdN!w~;!'t,0!'p@Tp!#p{$!'2N`!'mR-?NQ?!#SF[9!wm%n!wm+!'kd+!'kS%E!2:J%!'kSup!&eL5QEnp!#asQ1Q!wp9!'k[0!'gnLp!#Or$!''LW!'eP-?\Q!'d0A!w_>8!w_%p!w_+!'d,+!'ct%E!+@T%!'ctzp!&cK0QEpp!#fOQ!&c{%!wb7!'c|0!'`7Dp!#=:$!&|EN!']q-?jQ?!#?+[7!wQ%!$Ox'!'\N,!'\=%Es!'\=~!&S,0QErp!$YlQ!&S]-!wQ5!'\E0!'XX<p!z&%!&u[E!'V:-?yQ!'TOA!w@>6!w@%t!w@+!'TL+!'T;%Eu!'T;~!'T;'p+01RQEtp!$^%Q!/Qo3!wC3!'TC0!'PV4f{!w8$!w/1De!uP,!'K%hDOp!$`NQ!1S>%p!&u5'OO!$bh$!uP'!'K-0!'G>+fw!&j^+Dg!u?-!'AigD:p!$bbQ!/Lc-p+01@OO!$b`<Ev!#Mu$!'A`'wO1Q@YO2SEwO2SExQ!&gl$Ev!&gX$@QQEw!%/q%@M!&gl'!s\%fo!sI$RQ@XfA!&gl%VQ@Wp+02A!sA$SQ@Vfg!s1$Up!'?Q,f@f?O!&gA,SEyO4!s$I!$g'~!$g'bQDg!&ge$DEQ3f!$|'$EzO!3F&&DFQ!$pe086Q!$p/6E{!%',7!&f_-!&gn;B|g05MBQBz!0&h~!0&h~!0&h'!0k{Tg0473Q10!0Ht/1_O1O3SE|O2Q5=!0cJ+!0=qDJQE|!sS&O7SE}!&O5'E}!0I_GgQ3mg043[Q4xO1SE~!0T[+4xO2O!1GR&E~f1!s?%1!s?&!/rC1!#9S8!1nQ%VO!/rZ~!/rZX2SF0O6!&oC1BMQ!&+v/Q86QBgQ!&'G3F1!&p\=!sx%!&pUAANQ!&g205C!&pUun20!su%10211000!s'$p+02f!%1_$!&p~4e!/lp$!%Nn$1TQ!/^x$6qQ!/^S;TO2SF2!/^S~!/^SUF2!/^S>!/^C1!/[y'!/W['F2!&prF1p!&pr~!&pr/F2!xy9!/V{$!x7$eSF3Q77!&u'/!/NY$!uDIE!uD~!uDF!&s86!s+%!']{&F2O2SF4Q7jO4SF5Q24Q7|O4SF6!/Bb57Q!/3H,F7O2SF8!&pW8!/BD%!%'H%F2!/B?'F9!&scA!s+%8HQF4!/17$F:Q!/17%fsQF8!&sGO7OQ!u?$!tu7!%1cB!%1B1I!s24!&:H4!sD%c!%/6/F;!s3/!-e/3!s$3SF=!%1h%F=O2O3SF>!%1h/!&kV-F<!%1h/!%2'-!tD$!%1h,!&;`317Q!65b-!tI%?!%26%F!/[s$F@O4SFA!yU&!vg$!&9='8jO1SFBQ8pQ8m!#7p2C!/8gCF>O2SFD!%1`1F8O2QFD!y>$E!%1`/F>!%1`'FF!%1`8!tw$O4O2SFG!%1`-!sa$FG!sa$H!-$E>8x!z2,I!z2'SFJ!&x9IFB!%1X%F8!%1q+F@O3O3SFK!sB,8}O3SFL!&x`1FCQ90QFBQF7Q8oQ8l!%1t%F@Q92Q91O9O4Q9;Q!/4p'9>QFJ!/2p:!%fF4!uH%!//w%!//X99I!%e0A!s+%9RQF4Q9WO4SFM!s|$cO4SFN!/#RD!/#D+:6Q!-r/'!-o|'!st%!-oG>!%Z_::A!ta'!sh-!-l89:G!%YWG:PQF4Q:UO4SFOQ!-[f@!uY-!-c^+:pQ!-`A'!-]A1:v!t&'!t#B!%RH;:}!sh7!-YM8;2!%Q8G;9QF4!-A^$FPQ!-Do@!ug-!-R`+;cQ!-I?'!-F?1;i!t&'!t#B!%Gi5!sh&p!tl,Q!sk'SFR!-9K9O7SFSQ;y!&R?<!-A@9!%G0K<7QF4!&QJ'!-;|'!-;nAFSO2SFT!%E-$FT!-;i0!uD<Q<KQ!-9$'!sL$!-8$9<UQ<VQ!-6\@<Y!u/'SFU!u2'SFV!&JaC!-5I$<_O4Q!-4i-!t^%!'BU8F!+P~$!%:X~!%:X~!%:X%<j!vP$qO4SFXQ24Q!-+8F=:O3Q!,~w~!,~wR!s-$!%/h/!,~k~!,~k~Q1>Q=BQF4Q=FO4SFY!wZ$!,xXE=XO3Q!,s6~!,s6YF2!wP~!wPT!wGJ^!wG$bO4SFZ!wG$!,mAKF2!,mA~!,mAL!,iR~!,iR~!,iR~!,iRF=w!xi${O4SF[Q24Q!,cSLF2!,cS~!,cSO!,_d~!,_d~!,_d~!,_d5>@QF4Q>AO4SF\!x[$!,ZxKF2!,Zx~!,ZxR!,W1~!,W1~!,W1~>Q>R!xM$SO4SF]!xM$!,REKF2!,RE~!,REU!,NV~!,NV~!,NVm>d!x=$eO4SF^!x=$!,IjKF2!,Ij~!,IjV!,E}~!,E}~!,E}\>u!x,$vO4SF_Q24Q!,A9IF2!,A9~!,A9W!,=L~!,=L~!,=LM?7QF4Q?8O4SF`!wt$!,8`HF2!,8`~!,8`Z!,4s~!,4s~!,4s<?H!wf$IO4SFa!wf$!,0/HF2!,0/~!,0/]!,+B~!,+B~!,+B'?W!wX$XO4SFb!wX$!,$IHF2!,$I~!,$I`!+|\~!+|\v?e!wJ$fO4SFc!wJ$!+xcEF2!+xc~!+xcc!+tv~!+tve?s!w9$tO4SFdQ24Q!+pZFF2!+pZ~!+pZf!+lm~!+lmT@4QF4Q@5O4SFe!w'$!+h{EF2!+h{~!+h{i!+e3~!+e3C@D!vu$EO4SFf!vu$!+aAEF2!+aA~!+aAl!+]9~!+]92@\!vg$!&JT%!+X|FF2!+X|~!+X|o!+U4z@l!vS$mO4SFg!vV$!+QBEF2!+QB~!+QBr!+MRi@{!vH$|O4SFhQ24Q!+I`FF2!+I`~!+I`r!+EpLFV!+EpBF2!+Ep~!+Epr!+A}8FW!uC,!+A}~!+A}lFiO3Q!+>r'FiO2Q!+=_~!+=_~!+=_8FW!+=_4FRfvQ!+=B?!$KdG!+=;$!$<4,5C!$<+6!+=;b!+<~3F3Q!+<D1!+:Q$!$F?H!+:Q~!+:Q1!$F?I!$E{$AOO4SFj!$Cb9O7Q!$E?C!$E-$!+9O%!$E-QANQ!tJ<QF>Q!$Ak+j!$Ak-ARO1SFk!$Ak8l!u=9EQFFQ!$@G:!$=l$AQO4SFm!$@6JkQFKQ!$?g4lQ90!sC$!$?g=A]Q!+6F'A_QFm!+4<:AcQ!+1{1!ty&!+1F$!+0o9AjQAkQ!+/K7FN!+/KD!+/=+AvQ!'}j'!'{`'!$?E$!'zxVA{Q!$?E,!sh'!'z28!'ypC!$?4$!'y$H!'xr+B9Q!'uo'!'se1B=Q!$>J,!'s3VB>!sh6!'r=9!'q{C!$>{$!'q0H!'pz+BJQ!'mC'!'k61BNQ!$>{,!'jgP!$>j$BDO4SFn!'ew9O7SFoQ!'j'>!'iubBUQ!$>j,!'hK'!'h=AFoO2SFp!$>j%p!'h=0!uD<QB^Q!'eT'!sL%!'c`8BnQBoQ!'b<:!$>Y$BXO4SFq!$>YC!'aN$BuO4QCBQ!'Cp'CDQFq!'Au:CGQ!'?u1!tB%!'?:%!'>s9FrQCNQCOQ!'=O8!'=AW!#H>$!'<Q'!'<CAFrO2SFs!w]&s!'<C9!':H-!t-&!'9eGC[Q!'7e4!sg&!'6wO!sZ&!'6J$!'5{9!'5aC!#Nr$!'4QH!'4C+ClQ!',L'!''Q'!sq&!'&|UCp!#PR&!sh/!'&68!'%tICs!#Tz-!'$HH!'$:+C~Q!&}7'!&{<1D3!t#J!#72;D4!sh6!&yl9!&yRID8!#[I&Q!&o#@!ud-!&wm+DBQ!&rP'!&pO1DG!t#J!#7@6f!sZ'SFt!&jn9O7SFuQ!&oD>!&o6bDN!#bS&Q!&f&%O5f|Q!&m4AFuO2SFv!~a&v!&m40!uD<QDVQ!&jD'!sL%!&iI8D]QD^Q!&g}:!#dK$DPO4SFw!&g}C!&g?$!&fo9!&dz$Fw!&dz<Fx!&dz1!&c4$!u4$!%#R9FyQ<!$OZ~!$OZ~!$OZ+DiQF4Q!&a#&!&]JFDwO3Q!&XA~!&XA~!&XA~!&XAhDy!wW$!&W#%!&SVFE4O3Q!&N>~!&N>Y!$OT~!$OTzE6QF4Q!&L|&!&ISLF2!&IS~!&ISE!&Eg~!&Eg~!&Eg~!&EgFEA!x_$!&DM%!&@|LF2!&@|~!&@|H!&=8~!&=8~!&=8~!&=85EL!xQ$!&<$%!&8rLF2!&8r~!&8rK!&5-~!&5-~!&5-z!$hi$!&3yLF2!&3y~!&3yN!&21~!&21~!&21g!$i4$!&0|LF2!&0|~!&0|O!&0f~!&0f~!&0fV!$iZ$!&/YL!$iZ1p!&/Y~!&/YB!&/C~!&/C~!&/CG!$hP$!&-6L!$hP6p!&-6~!&-6@!&,x~!&,x~!&,x6!$gF$!&+kL!$gF;p!&+k~!&+k>!&+U~!&+U~1>Q!$f<$!&'HL!$f<F!&'H~!&'H7!&'2~!&'2p!$e4$!&%}L!$e4I!w5&!&%}~!&%}~!&%}m!$d-$!&$pI!$d-Lp!&$p~!&$p~!&$pb!$c$$!&#cI!$c$Qp!&#c~!&#c~!&#cO!$az$!%~VI!$azVp!%~V~!%~V~!%~V<!$`t$!%}II!$`t[p!%}I~!%}I~!%}I%!$_n$!%|<F!$_n`p!%|<~!%|<r!$^h$!%{/F!$^hep!%{/~!%{/SFx!uP,!%{/~!%{/~!u?%y!u?-!%{/~!%{/jFzO3Q!%zm'FzO2Q!%yZ~!%yZ~!%yZ1Fy!%yZ'!%yR3Ftf{Q!%y5`Q!%qp;FnfvQ!%qSj!$G6,86!$Lmu!%qSK!sO9i2o3Kpm!t8$oi2p3Khd!s3$pi2q2K!%vj$qi2r2H!+=\$ri2s3Hb!3<x$si2t3RD!s3%!3ul$ti2u2S!3`g$ui2v2H!+>B$vi2w2R!%y>$w!s+-ui2x3_H!0NP$xi2y3_H!1Z/$y!2F1$!u--12!vW&!uL%i2z2_!3,g$z!sRE{4Hac!2T8${!sT+1!sT3i2|1!%xy$|!}6$f0O6i2}3Ea!u[%}i2~3Hpm!sn$~i303HhdpB0130!tQC!s+$}!sL?212|i312Hr!sx$1!uQJ322FR!sX$2!sR'1!sR<32HI!sR$3!u{=!sR'43H!8oi$34!sSCp+01E!z/-!tV'1!v&>2!s{7!+,'$!sL-3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH0!sLH?!sLH@!sLHA!sLH1!sLHdi352HBpB0135i363He!}[%6i373HA!}b$37i383HA!s_$38i395Hself!s5$9i3:3H!2TK$3:i3;4H!2aP%3;!t1$Bi3<1P!s7$<i3=2Pm!s2$=i3>4pad!t0%>i3?4pad!t1%?i3@3rst!s3$@i3A4pa!s4&Ai3B3eo!tJ%Bi3C3how!s3$Ci3D4skip!s4$Di3E5star!s]%Ei3F4out!sC%Fi3G3in!s3%Gi3H3nx!sN%Hi3I3Bu!#5Q$Ii3J3s1!tp%Ji3K3s1!to%Ki3L2s9!s2$Li3M2s8!s2$Mi3N2s7!s2$Ni3O2s6!s2$Oi3P2s5!s2$Pi3Q2s4!s2$Qi3R2s3!s2$Ri3S3s2o!s3$Si3T3s!19f$3Ti3U3s0!s3%Ui3V3ra!s3%Vi3W2!v8&Wi3X2Σ!s2$Xi3Y3Σ!t{%YpB012mi3Z1!wA%Zi3[1s!s1$[i3\1!wt%\i3]2l!s~%]i3^2!vK&^i3_2g!s2%_i3`2s!s2%`i3a1O!s1$ai3b2O!t<%bi3c2rv!s2$!#:5$e!s+$ci3d2g!y=%do").
Qed.

(** From gz_comp's entry (handle [g1] at [A], the result so far [rv1] in s2; the budget so far leaves gz_comp's
    credit and live chunks and gz_error's) to gzclose_w's post: gz_comp(state, Z_FINISH) by [gz_comp_stmtA] (the
    pending input is the state's own, so no caller buffer), the handle's err if it failed, then the buffers and the
    tail ([gw_restA]). *)
Lemma gw_compA : forall (g1 : G) (A rac : Z) (f : option G) (file rv1 CT : Z) (Σ0 Σ1 : rts RT) (st1 : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z),
  rac = 0x9b540 \/ rac = 0x9b584 -> addr (g_self g1) = A -> A mod 8 = 0 ->
  g_mode g1 = GZ_WRITE -> fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> src_ok g1 -> room_ok g1 -> in_int rv1 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ1 = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ1 (WalkB.pin PMc mo0)
    (gw_atX rac 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw rv1) A (owned f) (owned (Some g1))
       sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ1
        /\ (length (rt_live RT Σ1) + lv_of FGz_comp + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       [] (fun m1 => gzf st1 m1 A (Some g1))) cf ->
  implMA bsegs node nstep obsF (gbind gops (gz_comp gops gfuel g1 Z_FINISH) (gw_comp_k rv1)) st1
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hphi HKC HC Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g1 A rac f file rv1 CT Σ0 Σ1 st1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo Hrac
         EA HA8 Hmw1 Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hrv1 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
         HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  assert (Erac : ret_pc (wz rac) = wz rac) by (destruct Hrac as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
  destruct (asta_eq RT Σ1 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & [-> ->]
                   & Hfc & HI & [Bcr Blen] & FR & _ & Hf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  pose proof (af_sp0_range RT AF Σ1 m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hain1 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh1 Es) as [Ea _]; lia|].
    destruct (Hsrc1 N0) as [off Eoff].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & _ & _ & _ & Hmem1 & _).
    destruct Hmem1 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom1 Ns N0). unfold in_off in Hroom1. rewrite Eoff in Hroom1. lia. }
  assert (Hcn : cr_compaN C KC phi PHI0 (cr_of FGz_init) g1 <= cr_compa C KC phi PHI0 (cr_of FGz_init) g1).
  { unfold cr_compaN, cr_compa. pose proof (cr_compN_le C KC phi HC HKC g1).
    assert (0 <= g_skip g1) by (unfold gz_ok in Hgok1; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
    lia. }
  (* gz_comp(state, Z_FINISH) *)
  pose proof (Hcomp g1 A Z_FINISH 0) as HCo. rewrite Hpc_c in HCo.
  rewrite (gbind_mbind _ _ (gz_comp gops gfuel g1 Z_FINISH)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HCo; [unfold Z_FINISH, Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | exact Hain1]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hf1| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0)|].
    split.
    - intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - split; [| exact Hec1]. intros bs off Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate. }
  { (* the pending input is in the state's own buffer: no caller buffer *)
    cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros [g2 r2] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  unfold gw_comp_k. cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after rac _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s st1 st2 m m1 Σ0 Σ1
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g2, r2) ms Erac Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ H => H) HXf3 (fun _ _ _ HR => _) Hpost Haft) as Hat2.
  { cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  apply gw_atR_pin in Hat2. destruct Hat2 as (m2 & b0 & HR2 & Hat2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr02 & Hsz2 & Hxp2 & Hs0r2 & Hdir2
                   & Hs02).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
  destruct (Hok2 g2 eq_refl) as [Hgok2 [Hnz2 Hhi2]]. unfold GZ_STATE_SIZE in Hhi2.
  destruct Hrel2 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hmem2 as (_ & _ & _ & Hpm2 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc8 &
                       _).
  assert (Hcs2 : GzContracts.cstr bsegs m2 (addr (fst (g_path g2))) (snd (g_path g2))) by exact (conj (proj1 Hpm2) Hpc8).
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  destruct Hwb2 as (Emd2 & Efd2 & _).
  assert (Hb2 : 0 <= cr_back C KC phi g2) by exact (gz_Phi_nonneg C KC phi HC HKC Hphi g2 ltac:(lia) ltac:(lia)).
  rewrite Hfile2 in Hhead2, Hzs2, Hz2, Hat2.
  (* to the test on size *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
           (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880) (gzw (if r2 =? -1 then g_err g2 else rv1))
              (addr (g_self g2)) (owned f) (owned (Some g2)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m3 => GzContracts.cstr bsegs m3 (addr (fst (g_path g2))) (snd (g_path g2))
                         /\ rw_cells bsegs m3 (addr (g_self g2) + GZ_OFF_STRM)
                              (zs_head ni (s_ain (g_strm g2)) ti no ao to p1 p2)
                         /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m3 (addr (g_self g2) + GZ_OFF_STRM) g2 ti
                              to))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
  { intros ms' <-.
    apply (gwA_cR g2 rac r2 rv1 (owned f) (owned (Some g2)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 _ nxt inp outp start skip how eof past rst pad0 pad1 _ (fun m' a' => m' = m2 /\ a' = b0) ms
             Hrac Hr02 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(unfold in_int; lia)).
    - split.
      + assert (Hbn : 0 <= cr_backN C KC phi g2).
        { assert (Hph : 0 <= gz_phi phi g2) by (apply gz_phi_nonneg; exact Hphi).
          assert (Hid : 0 <= gz_ind g2 <= 1) by (apply gz_ind_range).
          assert (Hs2 : 0 <= s_ain (g_strm g2)) by lia.
          unfold cr_backN, gz_PhiN.
          assert (0 <= C * (s_ain (g_strm g2) + gz_phi phi g2)) by (apply Z.mul_nonneg_nonneg; lia).
          assert (0 <= KC * gz_ind g2) by (apply Z.mul_nonneg_nonneg; lia).
          lia. }
        lia.
      + lia.
    - intros m' a' [-> ->]. split; [exact Eb0|]. split; [exact Hhead2|].
      split; [exact Hcs2|]. split; [exact Hzs2| exact Hz2].
    - exact Hat2. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_restA g2 f file (if r2 =? -1 then g_err g2 else rv1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp
           gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip ni no ti to how eof past rst ao
           pad0 pad1 p1 p2 ltac:(lia) ltac:(lia) Hgok2 ltac:(rewrite Emd2; exact Hmw1) Hmsg2 Hfresh2
           ltac:(destruct (r2 =? -1); unfold in_int; lia) Hfields2 Hdisj2 Hrng2 ltac:(rewrite <- Hfile2; exact HA8)
           Henv0 Htp ltac:(rewrite Efd2; exact Hwr0) Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr
           mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From gz_zero's entry (the seek cleared, the frame pushed) to gzclose_w's post: gz_zero(state, skip) by
    [gz_zero_stmtA], then gz_comp from either of its returns ([gw_compA]).  Clearing the seek moves its zeros from
    the potential to gz_zero's bytes, so gz_zero costs gzflush's share of the credit (as in gzflush). *)
Lemma gw_zeroA : forall (g : G) (f : option G) (file CT : Z) (Σ0 : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z),
  f = Some g -> api_ok f -> gz_room f 0 -> g_mode g = GZ_WRITE -> g_seek g <> 0 -> gz_ok g ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat ->
  CT = cr_flusho C KC phi PHI0 (cr_of FGz_init) f + cr_of FGz_error -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ0 (WalkB.pin PMc mo0)
    (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880) s2
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ0 s ra s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g)
       (fun x => match x with
                 | (g1, r1) => gbind gops (gz_comp gops gfuel g1 Z_FINISH)
                                 (gw_comp_k (if r1 =? -1 then g_err g1 else Z_OK))
                 end))
    s (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file CT Σ0 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo -> Hapi Hroom Hmw Hsk0
         Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk ECT Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
  { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
      by (symmetry; apply Z.eqb_neq; exact Hsk0). cbv iota in Hr. lia. }
  pose proof (gw_skipne g Hgok Hsk0) as Hskn.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal0.
  assert (Hskc : gz_skp g = g_skip g).
  { unfold gz_skp. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk0). reflexivity. }
  assert (Hzc : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  assert (Hzc2 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g + cr_alloc C PHI0 (cr_of FGz_init) g + KC
                 <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  destruct (asta_eq RT Σ0 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & ->
                   & Hfc & HI & _ & FR & _ & Hgzf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  (* gz_zero(state, skip) *)
  pose proof (Hzero g (addr (g_self g))) as HZ. rewrite Hpc_z in HZ.
  rewrite (gbind_mbind _ _ (gz_zero gops gfuel g)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HZ; [lia | exact Hmw | exact Hrm | exact Hfresh | exact Hmsg | exact Hout | exact Hsrc | exact Hroom0]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hgzf1| reflexivity]|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0) | exact Hec1]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros [g1 r1] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after 0x9b528 _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s s st2 m m1 Σ0 Σ0
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g1, r1) ms
                ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ o => o) (fun b a => ltac:(pose proof (af_sp0_range RT AF _ _ HART1) as Hsp0r; unfold SEGTOP_A in Hsp0r; unfold ERRNO_IV, TP_A; cbn [outside]; split; [lia | exact I])) _ Hpost Haft) as Hat2.
  { intros m2 a0 Hf HR. cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  pose proof Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & _ & _ &
                      _ & _ & _ & HR2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh1 & Hmsg1 & Hout1) & Hwb1 & Hused1 & Hr01 & Hdir1 & Hxp1 & Hxp1' & Hsz1 & _ &
                   _ & Hs01).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile1 _] Hok1]. cbn in Hfile1.
  destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]]. unfold GZ_STATE_SIZE in Hhi1.
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hwb1 as (Emd1 & Efd1 & (Hsr1 & _)).
  destruct (Hsr1 Hsrc Hroom0) as [Hsrc1 Hroom1].
  (* gz_comp's gz_init part is no more than the entry handle's *)
  assert (Hal1 : cr_alloc C PHI0 (cr_of FGz_init) g1 <= cr_alloc C PHI0 (cr_of FGz_init) g).
  { apply (cr_alloc_le C PHI0 HC HPHI0 (cr_of FGz_init) g g1 Hcri). exact Hsz1. }
  assert (Hcc : cr_compa C KC phi PHI0 (cr_of FGz_init) g1
                <= cr_alloc C PHI0 (cr_of FGz_init) g + cr_back C KC phi g1 + KC).
  { unfold cr_compa. pose proof (cr_comp_le C KC phi HKC g1). lia. }
  assert (Bud1 : rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat) by (split; lia).
  destruct Hr01 as [Er | Er]; subst r1.
  - (* gz_zero done: s2 := 0, gz_comp from 0x8b01c *)
    change (if 0 =? -1 then g_err g1 else Z_OK) with Z_OK.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR0 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms ltac:(lia)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b540 (Some g) file Z_OK CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra
             sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - (* gz_zero failed: s2 := err, gz_comp from 0x8b060 *)
    change (if -1 =? -1 then g_err g1 else Z_OK) with (g_err g1).
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw (g_err g1)) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0
                s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR1 g1 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1
                s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ ms ltac:(left; reflexivity)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b584 (Some g) file (g_err g1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2)
             c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(right; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

Theorem gzclose_w_okA : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Halign Hzri Hzrd Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z Hpc cfk_of cstack_of cpc_of gunr_munr gbind_mbind gret_mret.
  unfold gzclose_w_stmtAr, call_contract_Ar. intros f file Hroom Hmode Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
       change (gzclose_w gops gfuel None) with (gret gops ((None : option G), Z_STREAM_ERROR)).
       rewrite gret_mret.
       apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
                (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
                Hms HAp).
       - intros ms <-. exact (gwA_wexit file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
       - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
         exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
         split; [reflexivity|]. split; [cbv beta; cbn [fst cr_backo cr_flusho]; lia|].
         split; [reflexivity|]. split; [reflexivity|]. split; [lia| exact (live_keep_refl _ _ _)]. }
  pose proof (Hmode g eq_refl) as Hmw.
  destruct Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi. clear Hok.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal.
  apply Forall_cons_iff in Hal. destruct Hal as [HA8 _].
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  pose proof (Hwok g eq_refl Hmw) as Hwr0.
  unfold gzclose_w.
  replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  unfold gz_seek_pending.
  destruct (Z.eq_dec (g_seek g) 0) as [Hsk0|Hsk0].
  - (* no seek pending: gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with false by (rewrite (gw_skip0 g Hgok Hsk0); reflexivity). cbv iota.
    rewrite (gbind_mbind _ _ (gret gops (g, 0))), (gret_mret _ (g, 0)). apply implMA_mret_bind. cbv beta iota zeta.
    change (0 =? -1) with false. cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK)
                (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11
                (rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
                 + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ) + lv_of FGzclose_w)%nat)
                [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      apply (gwA_wN g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ _ Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0).
      pose proof (cr_compa_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) g Hcri). split; lia.
    + intros ms' c' Hat1 HA1.
      apply (gw_compA g (addr (g_self g)) 0x9b540 (Some g) (addr (g_self g)) Z_OK
               (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) Σ Σ s PMc (cfg_model cf) c' ra sp
               gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) eq_refl HA8 Hmw Hfresh Hmsg
               Hout Hsrc Hroom0 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil eq_refl Hfk Hcr Hlvr
               Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
  - (* a seek pending: seek = 0; gz_zero(state, skip); gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact (gw_skipne g Hgok Hsk0)).
    cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
                s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      exact (gwA_wK g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ True Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0 I).
    + intros ms' c' Hat1 HA1.
      apply (gw_zeroA g (Some g) (addr (g_self g)) (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
               Σ PMc (cfg_model cf) c' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo eq_refl Hapi Hroom Hmw
               Hsk0 Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk eq_refl Hcr Hlvr Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
Qed.

End GzCloseW.
