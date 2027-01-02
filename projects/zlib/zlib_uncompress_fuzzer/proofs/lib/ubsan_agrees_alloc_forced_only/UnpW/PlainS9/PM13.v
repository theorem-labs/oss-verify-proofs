(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require F_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocNat.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM05.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM03.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM18.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM20.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RASlot_W2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RASlot_W4.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM10.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM13 () := KReplay.lz_vm "#%?pI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C:!t5tUnpW!t5&:!s,%Tree3mem!t;z7PlainS9:R!t=%Rep5rmrepI!w/+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yJ>Z01C!w_~oc5c_seq!t2~loc3ctx!uv>t!uv@2I!sD?0!u0~loc7bounces!t4~loc9unmap!wNy3Lib3Mem7mem_inv!#3>:?!s<23Run<run_segments!|Z~inS94PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!y9y5Frame:munch_reflC=!x]~S94PM13:RASlot_W157CANSEC13SEQ5rseqW!u^~e5!u^$!vh~e:wmono!vh%!u?~5!t5$!#9m19Datatypes6option00!#:772eq!#6>~lloc>account_!#6F$C!#Av?7Z_to_bv!#8y;3b2z!t~~loc;is!ty%ingC!vR78eq_ind_rK!w:;4list!#:T-!sF3prod!#DV-!sF81!u{=add!tKB1!z1y4Exec3evtI!#9:I>Riscv!sE+=machine_!#D9%!zS:x!zSw3Lib6MState2MS!}I~e3mkRC;!#6;w!zc&4MM159!#EQ'2wzK!~_C2!uhu6Common8PropExec7seg_ro!#HB~inS9<!#HB%Kit_B>rmrep_seq_read!#At|2waK!#6A:1I!}DA0C!|=Zov!uL$_bytes!xQ<3nat!#PB-!sE71!y7D1!zq~!zq6b8!#7n~oc?sc_in!y/%ange!wi=bool00C!sF<andb!sD=negb!#7P<eq!sC>su!sC>ltb!v?~loc:se!#='+!{?66!#;-$!#9?yStep<evt_step_genK!#YOC1!#>z@D!#>z%_obligation_1K!#Xr?5Instr5instr06!sRHmsize!|\>!yd%2!#Z:H9bv!#O\$t!#4f|3zxbK!t\H4tree02!sSO1!#5/Y:fetch_word!shZ8is_ecallI!xPM0!w\BDecodeC:d!s-$_any!#;z~!#;z$6v_addi!{AA9bv_signed!#BVY>!#BV&result00!vTA3Sem4core!sO=!#:XBaccess_report00K!u-i1K!t]h!~uB!uu,1!}~I4zext!x1A:bv_extrac!#^&>N!|`M6BvBase@le!#>\$_to!|^&!tU?6b!z-$I!#>j?!#@=[memory_!w3%!skZ@range_meets_vvar!yQj3!snj2!#7Q|Azext!y<'!xD$!x;A;bv_un!~w%!#==}D!t2'_!#<P&add!|#Jsext!#6C~!#6C$9b_add!t:y!#RU'8evt_done!#I}9x!#>T3!#lk,!#H'~!#H'46zxb_b8I4!#E3%9micromega:ZM!s1';!#EH$!tZ$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula0!tZ7=Ring!t]+7!sQ'0C!su;5eKin!#4j<4uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#On<!v>%!t8J5!wL<8B!uN&C!yu@CZ!sT$Checker_sound!#G\A1!sxA=!sx0C!zQ<4f!#K}w!#X<3!#C@$w!#7J@8bv_swr!#|p>1Z!#}bB3Sem5alu32!#KjGaluop!#@JB!sz$low3!#[_~!#[_&w!vI&!#7Dw8StepFast;sf_!#Pa&!#O_M;!te~Fast8sf_congT!wWE2w!#d#~te6w0_lit!z+I64!y0~!y0&8alu!y2$!wvN8!sRN5!sRG;branch_cond05!#@hH6bv_ltu!yQ~!yQ/1!t6~Fast<sf_!u{&pc!#]&;4la!#[Vz7ZBridgeA!#EB'lit_!t>$!t\;6ltb_lt!sF<;lt_ge_cases!#m~8or!$0c=3leb!#^V;sym!tf>eb_gt!#Cw~oc4MM08<!#i~+A3=swrap32_small!tl<>pow_pos_nonneg!uu=pow!vT84True!vV>:pow!t'&!#@;D6!sIE7!sIE3!u<=opp!{5=ones!x5=modulo!sF<9land_ones!#Ga?!#wl<9mod!ws&!sg59SatDivModCZ_mod!vp&!vw=!#Eu23!|FAge!tC+4Bool!s'$<andb_false_r!#6cM3!#4L~ast7sf_btgt!}E89F!t~$i!#30=7div_mod!sf83no!#3J<3mu!|Y=3di!$$7<=mod!|v$bou!ti>!sM$neg!sM25!xB$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Gr?!#Oc/3!#J1C5Psatz!}e8!sO82!sOK4!~<>3Pol!#Ku7!u>;!tDL5!sOK7!tLN1!~f@3!}jF7!teD3Op2!#P]F5!#7a75!|9$!#uA3!sC&proj2!#3<=eb_le!#D@~!#D@$5!#\M$!#]e|F!#]e6_r!#Lt~!#Lt%!#Fj%!#6XM:!$&%~!$&%2B!$&%$!$F-%_read!z$E4C3!#R]$7tactics<f_equal_help!$MT~!$MT0;rregions_wf!tD~!tD29!vQ%ctx!tB~!tB2=!tB%globals!w$~!w$4!tF$area!tD~!tD3<!ud&roup!tE~!tE:shadow!#4;}8rw_cel!x6~!x644RCTX!t=~!t=2?rctx_head!u_&!vkx3Arr6u64arr!#k0~!#k037actives!#lM~!#lM4usage!vh~5u8!vg~!vg8:!$Wg'!vj~!vj68!#;5%!tD~!tD6>ctx_tail!{z~!{z$:!x8$!$@i$!uW~!uW%3;!s2%!$B7$!x?,_nth!#]W~!#]W%load_goal!t:~Fast?sf_install!tB$!#R\~!#R\%!$U[x!#o85sltiu!#m{M5!td~!td&9alu!tf%!t:~!t:&6v_xori!#[y<lxor!$W%Abv_!#rN$!vcL6!uO~!uO&8alu!uQA8ltb_spec!#|N;8BoolSpec!#a4=8le!sl%!#6M~!#6M3;wz!$//'!#l_S1!#l_L!$H\>6eqb_eq!#\s<eqb_n!$kfv!#SH5sub!z>N2!#RZ~!#RZ,!tdJ!wd03!#qEN!#=[~!#=[$059!$h?'@!#nh,!#fF$!#=]{>!#=]$store_ok!zC=of_nat!#gw5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!$dE8!t_%fl!siEapp!$SV;6length!#@{~!#@{5?!#Dt&_!tM&!zs:!$K[B!xO+!sfY<write_to_mem!$D7Q=Z_to_!$D<&!{1zMem3le1!#SW}>!va%!$FQ$1'!#Bz~ast=sf!}K&goal!#`gM7!tg~Fast@!#Ez,!to$!{wz!$w3-8=!#b+,A3@!$e0&!$[l'!}J~!}J%4!#{X,B37le1_li!$CZy!$kq$;!${5$!}-$!#4gA7!#6t%!#6GBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!ur~e6insid!umC8or!#97$!#ogE6!wq~e;!$|>$!wq%!#55{=!%/K%!}+&!t6x!$73%<!$/R-!#`_~!#`_06RMLOCK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RASlot_W15.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. Import MM08.F_malloc_bigw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM05. Import MM05. Import MM05.ASlot_W15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. Import PM18. Import PM18.RMallocKit_A3. Import PM20. Import PM20.RF_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W4.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Section SEQ.
Variables (sc : Z).
Hypothesis SC : 0 <= sc < 48.

Definition rseqW : list (Z * Z) := [(RCTX + 848, RCTX + 913)]%Z.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma rbounce_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> (forall i, 0 <= bounces st i < 256) -> (forall i, 0 <= unmap_seq st i < 256) ->
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (t0' t1' a3' a5' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 a5' (wz (c_seq (ctx st))) a7' s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a6c8) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (account_bounce sc st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a414) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM13 ()) [] "#4SOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg002;Q!tn$2gS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@g003LS1Ag0053g006`S1Bp,4RCa1p,2rcf1f0O4g008PS1Cg008kS1Dg009GS1Eg009eS1Fg00;IS1Gf2!tF%HO2g00<kS1IQ1Hg00=GS1J!vR'!v/$KO1S1LO1S1MO2!sU$=eS1NQ1CQ1DQ!t%$>CS1Of4f0O2S1PO2Q1IQ1PQ!sW%i201ipB1120Q!s]1?iS1Qf5!s]%R!s]&R!s]&!sX%g00AQS1Sg00C3g00Clg00EV!uo&O1g00G6!s4/HU!s4+O4S1Tf4!u%$J4g00K[S1Uf5!s7$M\S1VQ1Uf5f5O3g00O>Q1Tf6!sC$PeS1W!s5$f6O3Q1A!x+%RGS1X!wb'!yR$YO1S1ZO1pB1!zB$[!xg7!wm17f6O4S1\g00RiS1]Q1Af8g00SCS1^p,2scfAO2S1_O3S1`Q1SQ1Tf8O2S1aQ1]Q1:f6g00U0S1bQ19g00UVS1cg00V3S1d!sg%CO2O1O2O3S1eg00W]S1f!tY$bQ19Q1cQ!sO'D!sO%!sB$Vg00X;S1gg00X[S1h!wt$NO2S1ig00Y;S1j!s9%g00Y[S1kQ!y@,!s%%;Q!{<&!s+/!s>/!s2%!}2$lO1S1mO1S1nO1!zK%o!s/%!s5'p!s51q!t=7!s+/!|Y&rO1S1sO1S1tO1S1u!sj/vO2S1wQ1kQ!su&;!su4!t}+!su&xO1S1y!s2%z!sn'{!s,%|O2S1}!}+$Z8S1~Q1iO1S20O3S21fDf;O3Q!y_%Ef<!y|$ZXS22Q1Tg00\7S23g00]>S24!yB&!s/K[!s%$CQ1]Q23!y#$]XS25g00_8S26fmflfkfjf5f4fg!xe%!x_$O2S27fffefdfcf3faf2g00`XS28Q1FQ1GfN!uY&29f1f]f\f[fZ!yN'J!vK4!wi12:O2S2;fYfXfWfVfUfTfSfRfQOOfP!sk=!yO2!s/%t!sx%<!t%'=!s/'>!t?/?O2S2@fOg00bHS2AQ1:O1S2Bf0g00bjQ1TO1S2CO7O3S2D!vP&1:f3!{q5N!{q%S2EO3S2F!sR$VQ21fMf0O3!s5$!x8$!s5,!}P$0O2S2G!~C2Q!~$'NO2f0O4O2O2S2HO2!#5f$12m'pB0121O2i223a7!s5%!sC$33a5!s5%3O2i243a3!s5%4O2i253t1!s5%5O2i263t0!s5%6O2i273ms!s5%7Q25Q26!xY+<f;f`Q27f_f^!xE$2fZf9f8f7!wn'Q2;fRfQfPfOfNfMfLfKfJOOfI!x#4!wg$2>O1S2I!wQ,JO2S2KfHQ2Bf=Q!w:%!#5m$!s+%i283a3v!tl$8!vy&Cf:O3S2L!vy&!|?$S2Mg00dTS2N!#66/=f<g00fOS2O!}v-2Q!}B&2PO2S2QO1S2Rf5g00glS2S!|>$RO2S2TO7!xj$Xg00hFS2UQ1ZO1S2VO1S2Wg00hfS2XQ1Tf<Q2Rg00ikS2Yg00jJS2ZO1!~C$jiS2[Q2VQ1gQ1Zg00kKS2\!|H&!z`&Q1~!t%&]O3O2O3Q!tU%!vd%2QO2O2!zD%!vw'kQ2:!{~4!#3q&2^O1S2_O1S2`!y]%aQ2RO3S2beS2cQ2bQ!#8&$2R!sy$]Q2WQ!u?%?f0Q2YQ!u4%Q!u/-Q!u&+@!t2%dO1Q!t}'i291b!wl$9f1Q2af0O6!s}0>Q2a!s~C?!s~%e!s~-!tu$A!|$+IO2S2!s8%]Q1N!s^&0!v`%!s2$J!sj%gO3i2:3stX!tc$:g00m;S2h!#4~$1g00niS2iQ2i!sp/!s5$Af0!s-%g00oIS2jg00ogS2kg010ES2lQ1QfKg010bS2m!sw$!wN$xO1S2nO2S2oO2S2pQ1EO2O1g011?S2qQ2m!tq&K!tq%rQ2pO2!x1'<O1S2sO1S2t!xZ$!tP$Q2q!zt$OfKQ!s|%u!sV$3!#3z$v!|m31rO1S2wO1S2x!t3%yO1S2zO2S2{g011\S2|Q2oQ2vfKO3Q!s3%!sk&!#6C$m!yX'}O1S2~fKO3n010!s#$20000fK!s6-1!s65!wR$2rO3f0Q2jQ2kQ!vP%J!u8%30!v6&Q!v1%2gQ30O2Q!um,!wY?!v/,L!su$!v+-31Q2zO2!uJ&31fL!uW+2~fL!u=4L!u,6!wf%L!uw$32!u9%{!tb?!v^%!t_$M!uV&3!tb,fM!tQ/M!tQ3!tA-M!tA%4!tA%SQ1NQ32O2S35Q35n0112901!s\%pB2129!sK&2rO2!sE-1!sE3g!sE:!uC0f!tW-I!tW%6O3ef@f7!}{%1NQ2dQ36O3g013ES37!}2,A!sW%8!s8$!~N-A!~N0S39!~Q2f0!#3D/;1z!}_$;f1Q2g!#3D3@!#3D?2g!sr-g013aS3:Q1TQ23Q!#A[b!#;X%qfpfofnf5f4fkQ27fjfifhfgf3fef2Q!#A?'R!|M&3;f1faf`f_f^Q2;!#AJ&!#@s+OOfTQ2@fSQ2Bf0!#;@%S3<!#?T?R!#Hp'3=!#?Q+Q!#?Q0!s5+!#?G<R!#?G,3>!#?G$!#?A&!#?:&!#?3&!#?+&!#>}&!#>v&!#>o&6!v%+@f?fdQ27fcfbfaf`!u65K!#Ad%3?f^f=f<f;!v1'Q2;!#D%-!#?6$O!|d$KfLQ2BfAQ2Cg015IS3@Q1?!#HV&!#HY-!s%5;!s/1!#D_,2_O!#D@+3A!s3,!s9'B!s95!tN$lS3DQ1?Q3C!wO%Eg016_S3Fg017KS3Gg0187S3HQ3@Q1=!tv$6O1S3IQ3D!s7&!t'$!sd$J!sL-!to%<!t:%KO1S3L!sY-A!sY%!sV$1Q2wO1S3MQ2`Q3DQ!s/$!sw%NO5S3O!sv$4O1S3PQ25g018WS3Q!sq$:Q3Jg019GS3R!|K$rO1S3SO1S3Tg01:eS3U!sL$!s+?g01;R!#G]$3VQ2[Q1:fNO2S3WQ3VO4S3X!s;&=O2S3Y!s;$!s8&dO2S3Z!ss'!sc'VO2S3[!sc&\!sS+hO2S3]!tN1!sY'YO2S3^!sY&_!s;&aO2S3`!sQ3RO2S3a!sQ&bO4S3c!t1+jO2S3d!u_7!sd';O2!u7/cO2S3e!sK3TO2S3f!t1&g!sS+@O2S3h!s~9WO2S3i!sY&j!s;%Q3?O2!sO3PO2S3k!sO&lO4O4O4S3mQ2B!wl=!sb'<!u3&S3n!t0&27O2S3o!sO3UO2S3p!sR&q!u7+gO2S3r!t&9XO2S3s!sY&t!s;&`O2S3u!sQ3QO2S3v!sQ&wO4S3x!t1+iO2S3y!u;?ZO2S3z!sd&{!s;&bO2S3|!sQ3SO2S3}!sQ&~O4S40!s@&?O2S41!t/8Q2!xR'S42!sU&^O2S43!t,3OO2S44!sQ&5O4S46O4S47!w[$5fMQ2@!#4]+O7S48Q2SQ1XQ1@O1S49!sm$@Q3EO2S4:O2S4;Q1]Q49g01<?S4<Q1TQ2KO2Q4:O3dQ2SQ2iQ3HO2S4=Q1]Q2ig01=AS4>Q3EO1Q3HO3dS4?!t5'hg01>AS4@!#Y{$4AO1S4BQ2[Q4AQ1jQ!s?$Q3OQ3PO4O2S4C!#Jw$4Bg01>mS4D!s~%4C!s~$E!#JF$g01?^S4FQ2;g01AGS4GQ3MQ3!t1$!tk$IQ1:Q1]g01AoS4JQ23O1Q4J!t_%C7S4KQ1[O2S4LQ!sD,g01C`S4MQ4LO1S4NQ4J!s1&OQ1XQ2V!s7$NO1S4P!#>H%B!#Ke-S4Qg01DgS4RQ4Ng01EoS4SQ4L!u`$KQ1[g01G6S4TQ!#5T0G_S4UQ1YQ19g01HJS4V!s1%I3S4WQ1Yg01IQS4Xf0O1O4O3S4Y!|z=!s+%lQ41!#3--fO2S4ZQ3tO4Q!#3g2!ye'!v0$!#5M%4\Q3eQ3gO4S4]O4S4^!sK&lO2S4_!|-9!#6Z%S4`!sS&eO2S4aQ!#6B,BO2S4b!sY'!#6#%!#=24M!#=2%4cO2Q3bO4S4dO4O4S4e!#3oG>O2S4!#5W%4gQ3oQ3jO4Q3yQ40!tZ+kO2S4h!sm?\O2S4!#5k%4jQ3ZQ3qO4S4k!sF&AO2S4l!s\&42Q3uQ3w!tv%m!};%S4nfOg01JQS4oQ19Q2K!ud&3PO2S4pO3fNQ2BO5fCO4Q1gQ1h!{I%K6S4qO2S4rQ1j!t-$qf1!#EM,1~g01KUS4sO1O3S4tO3!#Ky$4Pg01LZS4uQ1T!z_-3g01MbS4v!{'&wg01NjS4x!s6&y!#J/0S4zi2<1xi2=2bsn10112<00021112=01Q4RQ4LQ!|>$Q4Lf0f1i2>1ai2?<access_valuei2@?!s6%ed_range!ss&>00012012?12@O2S4{Q4x!}$&|Q4v!s1&}i2A1ri2B6report!sc%A00031112B0000Q1h!|p%!~,'f0Q4RQ23Q25!s?$>f1f4i2C1ci2D6c_regsi2E7c_f!s1%F4c_pci2G6c_fcsri2H!sM$svn0112C00015012D12E12F12G12H!t%+3!sKC:f1f2!sKC@f1f1!sKCX!#@w$4~f1f0!sS>!#I=&2i2I6resultn200112I!w>$112C121S50Q4x!#5Y%v!s-$!w#2I!w#$!vl+!#4i,Q!#C:$32O1O1!}J=!|'%5Q!}F&Q4a!}C1!}93n!|v'Q!|i+!#=f&!#3/4L!#3/%51O2!}2&O4S52!#3+84`!~i$\O4Q3]Q3c!#5c-4]Q!#AR'!#<f'_O2S53Q3lO4S5!t$$5!t/%6O5fNQ2@fMQ2BfB!w2&S57O3!#\g$Q!#nm/kQ2:Q4HO2O2S58!s?$]!#9q,Q!#:#/Q4NQ!#9j+PQ4Q!|z$NQ!#9D0Q4TQ4nfOQ2@!#3I,S59Q!~j&4z!}l7{Q4|Q4}!|U8!x{J!u\12WQ!#Ra-3SQ2]O3S5:O2Q2W!u_N!}k%!u^+59Q1gQ!#5U,!#kE6!#Ms7;Q!#q>+S5;!#MN/5!#kU$2S5=!#6K/Q!#6F$!#6C+Q4uQ1TQ!sM-3Q4wQ!#5}2!w%~i2J1o!w-$J!yd&3T!yQ3!}M6f0Q!z]:!x#/2S!sk248O2O2Q!#?p&Q4V!s+$WQ1YQ4XQ5:!#?b$g01P2S5>Q3SO1O6Q39!#Xn$!{N&g01Q^S5?Q19Q2;O2S5@!{^+Ag01RHS5B!{s'S5CO6Q!#;^%;g01T8S5DQ3MQ19Q3NO3O3S5Eg01TcS5FQ2;!#Cm%3S5GO6!#g[&8!#PD$5H!s4$2!#Yam!#5%@3\!#3'%!uS$I!#53%!#AQ'VQ43!#>x$5J!#?Y'pO2S5K!sm1VQ3`!sO&LQ3yQ3{O4S5M!sZ+rO2S5N!tO7!#@5&1!#JN&5OQ4hQ4j!sb+5O2S5P!s\35!tg'Q!sM&3O2S5RQ3t!#6>$!#BAF!#\T+S!|j&!#QN%!#O34]O2S5S!tA&T!tj+oO2S5U!v&4u!sO&VQ3]Q3_O4S5W!sZ+qO2S5X!te93|!s`&YQ3dQ4\O4S5Z!s^&4O2S5[!sR&42Q4ZQ3j!uc%O4fUQ2@fT!#^:-!#^7?S!#^7&!#^4%1gQ1iQ!$#@&!#4N92Q!#470O1O1!#[}%!#4A%4Q20O3S5\fR!#_&0R!#_&DS!#_&+!#_#`!{['!#<0:!xI20O2S5]!w>&^!#<K6!#;w$!#4;4!#46%g01VOS5_!}l~!}l2qQ!}b+hQ!zM$5UQ!yy$!yo25O!y^'Q!|Q+5JQ5R!yQ+!|6H3;!|$-!}Q-nO2S5!#[c&5QQ3r!}6$S5aO4Q!#3&'5MQ!zv0!#Mc$S5b!zy&!#f54Q1CQ!#eg'5\!#eX%!#e/b!vu+!#[/GQ5H!~m/qO4!uU$x!#C|%7!u1$!#WE35cg01X3S5dQ!xs^!xqFg!wI&CO2S5e!tv&d!wc%5`Q!wH1!uV24l!{T&f!#7R&!ss&FO2S5g!w}'T!v#&!#3C3Q!#F/&hO2!x:$!#6oTQ!#6o34!#Sg+mO2S5i!tU'J!#5@&S5!s'$kQ!#6p'5W!sX&EO2S5!#Q{-!#RD%5!#Qy$4fSQ2@fRQ2BfG!wo$!w$H!|s'!vvB5O!ve+!|s,T!|s$!v:4!u425[Q!tq6!#7h65h!#7R'5\fP!#6\0P!#6\DQ!#6\`f@Q!{9K!{0S~Q4b!w-&y!#4Y%iQ5!w6$U!sV7VQ3h!z~&n!#<N&Q!xk,j!zt;P!zt'oO2!y4$!ztUP!#>e4{!#Ag-5T!#54+pO4S5qQ!#5u+a!zj&DO2S5!#g#&42!#]:'5s!xw&RQ2@fQQ2BfF!zjK~!zj,!vbA5O!vQ85R!v06!u425[Q!tq6!zj8o!zj/O!zj1O!zjEP!zjYf?!zbC!zYSb!#6%&!vS$!xY&5p!~i%!sV6V!#c8&S5t!#;S&Q!xZ,\!zY;O!zY'uO2!x{$!zYUO!zY%S5v!z\/_!#>a$4k!y$%!x:&jQ5!#p}&42Q3|Q3~!tA%S5wO4fQQ2@fPQ2BfE!z>Kb!z>,!vGA5O!v685R!um0!tU2!yz8uO3S5x!y},N!y}1N!y}EO!#}K,5y!z$GQ3!yy;!ypSw!#4s&!v,$!wm8!v;&g!#;E&!w{,!#qh&Q2EO2!x'$S5z!yIM9!y8/!#jk%4]!#4v/pQ!#iW'42Q3`Q3!#C3%S5{O4fPQ2@fOQ2BfD!y8Kw!y8,!ugA5O!ug/!uN,!tG2!y&4Q2EQ2E!#4#-!$Ci$!$C6&!xH9f=!x?1!x6:!#kyHQ28Q34O1S5|!w%/!#a_14mO4S5}O4!#^5+fC!ve84^Q!#ne15O!#9W&Q4bQ!#mf$!v;$!su1!v;54cQ4c!v;/L!|=1L!|=EM!|=/~!vs7f;!vk$!vb:!#NMH!vb$2O1S60!vb/!#NP7S61!#NS3Q25Q!s=0!v&551Q51!v&/K!v&1K!v&EL!v&-6!#:C/fAg01XMS63!uv&5cQ5c!tM/3?Q3?O3S64!tP,JfAO3S65!tS,!s8&6!s8$SQ1TfAO2S67!t`;KO2S68fAO4S69O2S6:O2S6;O2S6<O2Q2S!tZ%O2Q63Q64Q6<!$FO%3?!s:&5Q6;f6!s1$6Q6:f5!s1$7Q69f8Q37Q1AfBQ1A!$XW20fBO4i2K1m!uw$Kf:Q68f9O6!#37$!s$5Q3Tg01XhS6=Q2rQ1N!#re$Z\S6>O1Q2UQ6>O1g01[HS6?Q1Nf1O2S6@g01[fS6AQ1N!sE$\DS6Bg01\hS6C!s;']SS6Dg01^2S6EQ6Eg01^RS6Fg01_2S6GQ!sQ&Q6DQ!sG$Q!sB%VS6H!sB:`:S6IQ1Ng01`eS6J!u$$EO2S6Kg01aHS6Lg01aoS6M!sA$3O2S6NO4g01bRS6OO7S6PQ!t,9Q!t$$Q6Ng01c2S6QQ!t-&MO2S6RO4Q6OO7O7S6SQ2AQ6EO1Q6SO8g01cY!sw,FO2S6Tg01d;f0f!x\%ig01dmS6UO2S6VQ!$$x&eMf0f2O2Q6UO3dg01f9!uG%f1O3O4S6Wi2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x1!xl$OS6X!su$!$aT%f0O2S6YQ1If0!$aG%S6Z!sE,!xH$[Q1If1!sE+\!$P}'!sv$]f0Q32fIO2i2P7__arith!tI$PO2O6OBi2Q3RDS!s9$Qi2R3SQX!s3$R!s9'S1H!s1$!sJ+T3WM!$KN$Ti2U3MU!s3%Uf7f0O6!s2$Si2V3MI!s?%Vi2W2E!s2%Wi2X3MR!s3%Xi2Y3a7!$Rm$Yi2Z3a6!s3%Zi2[3a5!s3%[!s+$8i2\3t1!s9%\i2]3t0!s3%]i2^2m!sy%^!s+$:!|x$!#D\$!s%2\Q1`Q1aQ1eQ2LQ2M!#gVp26!$\b%if5f4ffQ27!$Vz%bf3f`f2Q5|f1!$As&Q2;!$[k2fPOO!#:%>f3!#:$-21!#9q%!#9H8!#Ia:!s-&!#Z{/26!tw+;f:f_Q27!$Xs%[f9fYf8f7f6!tv'Q2;!$Xs2fIOOfHQ2KfGQ2Bf<!#`r'!$XK+!s+>12Y!s+$Z!s+$[!s+$8!s+$\!s+$]!s+$^!s+$:!$1z'fXQ27Q!$1r%@Q3M!$A|&!#rf-!s%/xO1S6^O1S6_O1S6`!#Il%6a!s/'bO1S6c!$?j%6cO2O3S6dO2S6eO2S6!#ww$!wN$0!#KN$g01hBS6gQ1?Q1kQ!#o]%7O2S6hg01hiS6i!tF&j!wi%S6k!#q9-1:Q6k!$X[1!su+6hQ6e!s]%Q6kO3e!sM&6f!s5&5D!sP$9g01iGg01ioS6lg01j[Q27O1Q!#pZ%?Q6dO3O3O3S6mg01kCQ27Q6dO2!$M$%:Q6mQ6kQ1:eO3g01lmS6n!{~q`!$_\%5f4fZQ27!$JZ'3fT!$K9$38O1f1!ym'Q2;!yp'fHfGfFfEfDOOfCQ2@fBQ!#kqJA!#kq2Uf@!#@?0@!#@?=_!#jrh6!$g40Q27!$bD4!u]'Q2;fEfDfCfBfAf@f?f>f=OOf<!#{C3;!#{=0!s%'!$gU$S6oO1S6pO1S6q!s7%rO!#n8+2S6sf;Q2Bf9Q2CQ!$KJ5;!|X:!#o?6!s>%6b!t/,S6t!t<-!s9&u!s95vQ!$KE$6v!|z%wg01nX!$Jd+!}d%x!$JW+!sk$!$JW&!$K/$5O1!sF-t!sF&6dO3S6yQ3P!#MvD!$9e&!}A%!#G]$}!#H%+5!#fp%6zO4Q3i!#HH7f!#if&S6{Q3kQ5fO4S6|O4Q3^!#I#=fJ!s]+}Q3a!tB-!#hd$S6~O4S70Q3p!sf35g!sH%71Q3WQ5!#w`MfK!tC'72!#wT/5r!s=&3O4Q3[!sc9G!sc+4Q44Q5nO4S75O4Q3s!tB?I!s]+6Q3v!sD,!#cE%S77O4S78Q3f!sB&!$0Q'MO2S79Q4!#X1%O4!{r6!zB$6rO1S7:!yv+2S7;!{K,O7Q2SQ!$F2'6wO2S7<!$D]%9Q!$F&$6sO2Q7<O3dQ!$Ew&Q4>Q6w!$Er&!sj$!$EW3!y~$O4O2S7=!$EW&Q4D!s^%7=!#DZ$oDS7>Q!#5~$!$'=+!wr;!uz%gQ!#v[%Q3fQ71!w+%78O4Q3z!sP072Q3}Q73O4S7?Q3[Q75O4S7@!y$JL!wd+AQ3oQ!{P'!{#1!zE/42!z4/S7BO4f=Q7;f<Q2Bf:!#7A$2i2_1tpB012_!#9X$f0O5Q1fQ1Np,2scQ1N!#B_s!$]=%f5f4f[Q27!$]='3fU!$]r-!$X`%f1!#70&Q2;!#732fEOOfDQ2@fC!#9hKB!#9h4A!#9h0A!#S%DB!#}ehS7C!y{H!#e0-!#?d&f0Q6jO2S7D!#?h%!zE;!y{'!xr9!#@z$;!$0z%4Fg020lS7E!#C>26_O1S7F!#BZ%7FO2O3S7GO2S7H!%&{%!#BW-!sH$S7I!#B&&S7J!$;w0EO2S7K!s^+Q4Ff0Q!sq$!s[,!$<Q21E!sH$O2Q7J!#B{%7IO2!sG,!#Cf$7KO2S7L!sR&S7MQ5B!sb+!#B/&7M!t7$!#C9&4FQ7K!tN,eQ7Eg021QS7NO6g0235S7OQ6lQ7E!#C<&9Q7GO3O3S7Pg023]S7QQ7E!v<$GO3!t7,PQ7I!#C@$Q!#C;$7C!x`Y!}I%!xc%RO2S7SO2S7TO2S7U!xl8S7V!xoBQ!$cd8!$cO:!s%:!y2%W!#>u'7X!#?037Y!s95Z!#?C%7Z!yc%[g025HS7\Q6l!#>~,sO1S7]!#?%+!sq$!#?I,E!sA-X!sA&7GO4S7^!#?D5!v1%!s2&?!#<4+7!#}6%!yh$S7_Q5n!#=H+7BO4S7`f=!#Ck5!#:o+S7aO2S7b!|n/!#:r/7[O2S7c!#:r17;O2Q7c!#:r27[!#:r@!uT$!#:r$d!#:r-!s^$7dO3dQ!#:mR5tQ!y`+pQ74!#9S$70O4S7eQ4!#?W07AQ3fQ6zO4S7f!#BU+6{Q5]Q5f!#@}G79!#:t%gQ3o!#<-9!wk/42!#@a&!#:t$hO4f>Q7bf=Q2Bf;!#:t%!#:o%!}/$f0O5!},,!x1$!wg/Q!$lL;!s5;;!s24!s;-!${N$O1S7i!{O/j!{b3!s$3S7k!{r'k!{r%lg0264S7mg026`S7n!{T&!{o0j!{o0!#HU-!tN$!$l-+!|R%o!#Bo2!s=%!%56'S7qQ3DQ7oQ7q!tT%rO4S7s!|T&!v[$2iQ1:g027RS7tQ19Q7IQ7TO3S7u!#Lo<!s%'6o!t5%v!s,%w!uw/xO2S7y!#Dg6!ss'6qO1S7zO1S7{O1S7|!sc,}O2S7~!$X,180!}?=lO2S81!}?3bO2Q81!}?4l!}?Bs!}?'82!}?0lO1Q82O3dg028?S83!}A<!|l/!|[27_!|[0!{Y%f0!{X1i2`1y!{]$`!wh%Q7u!$HE%7bQ5!xB$19Q7rO3O3!s?,4p!$~c/101Q80g029gS84Q7uQ7aQ7xQ7}Q3P!y,$r!$~$%7x!#k<$1NQ7}O2O9O!sU$2i!#es$f0O2S85!va&7uf0O3S86Q2iQ86!#E#s!#^V&5f4!#^V03fY!#E#-F!yB$87O1f1!#^hE@!#^h$!#E&GF!#E&4E!#E&0E!#E&DF!$Cir!s+;77!#85+sQ6}O4Q4!z0'7gQ3pQ71!z-$!$nO+!#6|$5Q3iQ6{!#7D/2Q7_Q73!#8=?lQ3oQ76O4Q4[Q7fO4Q5S!sH1XQ3[!#9g'!t<&2Q3aQ6~!#Pd'A!{A%f1Q7yQ!~L3f@Q2Bf>!ws&i2a1KpB112af1!zE+Q6U!%:H%NQ7F!#`c%NQ7F!#Df&IO2S88O3S89dS8:Q8!#EX$NQ8!%,G'iQ2qf0!sW'TO2S8;O2S8<!t'$!#Gr$f1Q7F!%,''iQ2qQ7FQ!sN%=!tS%!%-R$8;!s}/!s[%2S8>!sr/0g02;SS8?Q7S!#:F,!s%~!s%f!#f0&!s$~!s$2S8@O2S8Ag02<1Q7SO1S8B!wH3AO2S8C!wH%!$O1%C!xD,1!wD%D!sF&If2f1O2S8E!%RW%8FQ1I!sL'G!s^,!sM&H!s^$S8I!sU'JQ8IQ1If3f!}r$1000g02=aS8K!sl'Lf1n20!{/'1!{0$000!xi$Ki2b1n!s1$bS8!#v|$NQ8F!{=$!{C%bS8Nf0!uQ%f1O3S8OQ1I!ua'g02>A!#JR$2nO2S8Pg02>fS8QQ1I!s>/RQ1DQ2n!s9$O2S8SO2S8TQ8QQ8RQ8S!u`'jg02?@S8U!sR/VQ2q!#V%%!zZ+lO1S8WO1S8XO1S8YO2S8ZO2Q3HO3f0Q8Rg02?]S8[Q2iQ8VQ3H!wT38U!v@%!sY$!w<%2O2S8!#v<%Q1If0f!#=U%!sU%!wK$!sU$!wE']Q8\!sF,!wK$!sF-g02@9!t3%f0!wJ<`!s+$<!wB'!#oM$`!s+$<f0!u~'!sE$~Q!#}w-Q6@Q!#}c%Q6B!#{c8!#{z@Q!#{u'!wk%^!#{u%S8_!#{s'8_O8Q6TQ6W!#zm$!#za$!#zX$!u0$O!ti$I!ty$O2!#z$$2n!zL'!#y{$f0!#9u$!w#$`!#yr%3!#yI$O4!v`&3HQ8V!#4f$!s4%!%?I$!y,$f0Q8ZO2S8a!v~&0129Q4=Q8V!#yg$212Si2c2L7!sB$cf0O1Q8S!#5[%7S!ts%!zu$?f0Q!~$%b!#:n%;f3Q7Rg02@Y!s-%BWS8c!#DP&!%Wf$8d!#7v%IQ1EQ8dO2S8e!#|s$!s?-g02C?S8fQ!sU&S8g!v$-!ym$D!sf,hg02C\S8ig02D8S8j!s]%f1!uX$000i2d2Ha!tr$dQ8hQ8i!sf'!s}/12d!y5Z!$'T7Q!$&KD!yO,!#Gl'2wO1S8k!vJ%lO2!ya+mO7S8n!$&[+G!zhTg02D\S8o!s1%E?S8p!tU$!tO$!vh%qQ11Q6_O1O3S8rO2Q6Lg02EbS8s!u$'!sT$6jO2O3S8t!tm&!u_A8tQ6QQ8r!$+t'!{qHCQ!$'6&8lO2S8uO2S8vQ1CQ1Dg02FES8wQ8gO1Q1kf1!#Yb$8x!yX%8x!xI$!|L8p,2SCO2S8y!|O%i2e7__sat12!s7$ei2f!s7&!|i%fO2S8zO6!{_+Q7R!{`&{O2!#>^&?!{Y%Fb!x:$8O1S8|O1O2S8}!|C+f0!|8'S8~f0g02G@!ss$!{O$8|O2S90O2S91g02G`!sA$|!zO3g02HCS92!w4&!zY'!z$@KQ6L!xW'|!yk+!wK;!|''!t^$3f0!#3o&S94!u|+91!uq+91Q8~f0!uv%HaS95Q7RQ90g02ID!s1%O2S96!~D'RO2!s1&!s?%7!s4'1O2S98!~E/S99Q8c!v;,:Q8eQ93!#3D%!se%;!sW1<!~?&!~d%8|!~d,!~^%S9=!sH&97!~Y/S9>p-0Q!#8nt8^!wC$N!~$'9?!}{,!#3VNg02J5S9@!sB7f3O6S9AQ8mO7S9B!#3+^!yC&!~9Qp!s2$qQ19O3S9C!~G-!~ICi2g4__p!$6t$gS9D!wK'DQ2nf!xO$EQ1Cf!#;X%8lO2O2!~c%Q1EQ1kf2!~Y%9!#93%9F!y-$!#8}0!~_%!s+$gS9Gf!#96%!#AQ&9H!#<F$6!~z%4!{W%!~l%!~a%i2h!~r&!sC%h!#g\$!{q$!{7$!#AX%Z!#AX6D!#AR%D!#AR%9!#EN&9JQ1D!#AU0H!sR$S9K!sI'LQ9I!#F?+3!sg%M!#AU0JY!#E|%9N!#AXDS9!#6^$NQ9L!#A[-S9P!#5x%Q8Y!{nv!#4,$7FO2S9Q!yL$!yy+!zm+!sfE8YO2S9R!|a0!#B8H!wq$D!#4&$8Yf1!#8k0Q!#B-?Z!#B-9!#An$2!#B',g02K9S9SQ8VO1Q8Z!#B5+!s+$a!s+/i2i2G!#BG$if0O!#J~-211000!s'$!sR$J!tA'!%bF&!y=&TeQ9T!#ro'Q!#rj2E!#rb%1EO2O3S9UO2S9VO!#rb/7K!#rW'9W!sq&!#rL3!s[$!sP,!#rL59V!}P$9W!#rL&KO!#rL,7L!sG&S9X!#rA%!s6$!#q0&9X!t+$!#rA0!tC+eQ7EQ7NO6Q!#r749UO3O3S9YQ!#r2'!s9$!t$+Y!uD%!#r2+!#]el!$?E$hf5f4feQ27!#]t%af3f_f2Q60f1!%Z:&Q2;!$?E2fOOO!$OF>f3!$OE-1U!$O6%6!#ze`9Z!#\aA6{!#\a'4!%6+$Q!%L{+~Q4[Q7AO4S9[O4S9\Q3!sv2qQ5SQ3XO4S9]Q!%Nm+wQ7_Q6}!#\j?\Q3oQ45O4Q!%So+bQ3zQ72O4S9^O4Q!%R}+!s+%gQ4iQ7gO4S9_Q53!#\~,sQ7!$Nx%S9`O4fGQ7yfFQ!$[1%!#mc+7vO1S9a!#lB%9a!|7%bQ!#u1-!#l8'7]!#t|7!|l$Q9UO4S9c!#tw5!vE/!v42!#tw%KO2S9d!v?09`O4S9efG!$0p8!#kY/9fO2S9g!uV,!#jc19bO2S9h!#jc2yO2Q9h!#jc29b!#jc@!uY$O4O2S9i!#jc-!s^$9i!#t|V76!z2+53Q3w!xX%9_O4S9jQ4a!y>343!y>$S9k!yA05]!yA$!yy>jQ3o!{:+9[O4!w_942Q3^!wT+S9lO4fHQ9g!#h6$E!#tk09YQ7K!#tk,9ZQ!w}$!wV/!#tk3!s%%!#}GE!s%+!%b6-!s$1S9m!s95n!{8'n!{8%og02KYS9p!#|z5!sf$!#t1,;Q2s!sl%qQ1JQ2^O1S9rQ3DQ9qQ9r!sw%sO2S9t!{T&!ug$2K!z?=oO2S9u!z?29gO2Q9u!z?4o!z?Bt!z?+v!z?0oO1Q9vO3dQ!#qw=!yg/!yV29d!yV0!xe%f0!xd6`!#qP%9gQ5!v4$19Q9sO3O3Q2Kg02LES9wQ9fQ2J!vR$s!#iB%2JO2S9xO5O4f<fEfDf`f_Q7KQ7TfVfUfCQ1f!#?M/1AfFQ!%tX1!%uR,F!%rz$9y!%uR087Q9y!%uR/!%u8-!s['z!zN$!%u;$9{!%u;-9{fF!%sh-F!%u;3F!%wR1!s62O!$Mn-AfEO2!#@I+f1!#=3%AfE!#p`'EO2O3ef?!uv4!#?s$!#q|&!#]Y$UQ2zQ9zO2!#r&&!t;-!$tD,2jQ3H!sT&1OfE!um$!s[+!t`7!t;1!#s9&E!t5'ef>f=O>OBOBi2j3sfEpB212ji2k2HO!s2$k!#Cg,!#Cy4S!tw$a!{Q&7u!#J7$!#n}:8<!#E/+!#nh38=!sc%!#n]48>!s]/0Q8AQ!#j~,8C!#KT%!#Kk&9JQ9LQ9KQ1Df2f3!#G=&Q9N!#ih=!#Jj'|!so&9J!#Jj0}Q8OQ1DQ8A!#`e%!uT$7RQ!$?Mu!%s,&5f4!%s,/f3f^f2Q5Hf1!%rlE!%4n%!#Be63?!#Be-J!#x}0J!#x}<68!#xt~!#xt,4!$9;-f0O!$>b'5S!#B/'!#Av0!#Ae-3lQ7_!#Ae'!#<$9qQ3oQ3XO4!#@M/!#;l'!#DR+9[!#z'+42!#y}&!s$%fFQ7~fEQ!$s0'!ze'!#h/0DQ8b!yM$!{&+7RQ!#_i$DQ8{!yh%!{_&!#_D$Df0!sW-S9~f0Q91Q!#]G$DQ91!sZ%8PQ!#p<-!zGe!&<s$!&<M'1U!$wSG!x`e6}!$>u/7RO2S:0O2S:!%gP%3uQ3b!#@m$9]O4Q4!#Hu1jQ!%XY&:2!#IV/7_Q7A!xx@t!xx$!#C&,!#<>842!#I1&!xj&IQ7~!&<>$!%2,$!#sh+Ml!~rtn!&Db%5f4fhQ27fg!&>z%3fbf2Q5vf1!$,S&Q2;!&%v-!~z%OO!%'>9!%'1'1U!%&z%!%&QH!~<^2Q!xD+`Q3~!w7%9kO!%#i$!sP%x!#M1,g!x3$!%0L@_!x3$!y88!y#/42!#OW&!x3&JQ7~fIQ!%>~'O3g02NK!#fe&g02NlS:3Q!$'6$90Q1EO3S:4O1!s9&7RQ1kg02OES:5!#gL$Ob!#gL':6O2Q9!#=j%!#]t%P?!sE'Q9;Q1CQ98Q1I!~=$!#`w,g02Pf!sO+1I!tJ&!#ab$!s4$91!#[C$91!#Ac$!s_,QM!s_+:4!tv&:6!u1$!sJ+R3!sJ591Q7R!sJ'!sX$!s:$1NQ9:Q9<Q9=Q9>p-0!s%%!#<a&NQ1gQ6>g02RYg02SES:7!#qJ$SnS:8Q1NQ2Y!s%-ZO1O1S:9O1S::O1S:;O2S:<Q!s\'TW!s-%U!$XN$i!#CY%Q!sq%::O2S:=O3!s6'9O2S:>O3!x$$UaS:?!sp+VM!s-%W!u@$1J!#K^G!s%~!s%MLO1!s$~!s$9!w$'2ZO2S:@O3!vf%Q!wa'Q:>Q!x=,ZO1O2S:A!$lk$g02W_S:BO2O2!#e?&O3!#rA,XKS:C!x>$?Q1Nf2O2S:Df1!s5&3!#qz$!#edAB!#lkXQQ!#l0'!#m_e!%#3%!#~?%2S:E!#oo&:FQ!#o495O6O7O8!#p6CB!#p69XiS:!u#V9Cg02YMS:HQ6K!#h&&6!#hlH8tQ:HQ8s!|O%Z4!sv%!ut';!ut+IO3Q:EO3!#i1+!u[B!$+r,!x?W:EQ6LQ9Q!x?4!$$YR!wq:6O6!s|-!sK:7O6O8!s$'!#rnBl4__x!#;c$li2m4__x!#DS$!%0f$gi2n4__p!sH%ni2o4__p!sH%o!#6j5!#9%$!%'+$2O2f4!#8F&Q:4g02ZWS:J!s7&!#7{%FQ1kQ:5Q90f4O2!|z$!#81&1If2!$0n%Df4!#LH%!t+'4O2f8O2f:!#t$1!s+5!#t:&l!s+$m!#tF$!s+$n!s+$of0Q:J!$7a'8lO2S:KQ1If3Q90O2f4f3!#QQ$8f9f:f=!#tf$;!vg$Pi2p6__sat8!s6$pi2q!s6%9!s6$q!s+$Ai2r1!s1%ri2s2H!#o]$si2t2H!$%?$ti2u2H1!s2$ui2v2H!#nJ$v!#R%$!#@O%!$2A191Q9~f!#;r$!#~F%Q96Q99!#;Y-Q9DQ9Gf0Q!#vw&4!#vw;!s+$!#vl%DQ7R!#P\'2iQ6UQ!#qB'8a!$B$+9!sF62jQ6Uf0!%2N%!sM&6VQ8Zg02[4S:L!so'Z!$=s$:M!wF,YO2S:N!yM'NQ:M!s2&8K!sH,!z-$!#~yqt!}s0S:O!#v%INQ6QQ9R!#uvNDQ7D!#wD$:P!#|Z%YO!$9471O!y6%PO4O6Q8VQ!vZ,V!vZ&QQ8S!vA'SQ:Q!#A|'[O!$?8+!vOY!$%u,9?!uPG9E!$#3%!#x@;4!$Dk+!#v]'!u>%ReQ:R!%-c&2[oQ2;Q!#M}$!#\X$!$i}/!%~W$!#NI$TO2S:!z#+S:VQ!&#%4!$Jw$!su%WO2O2S:XQ!sP+:UQ:V!#]h%:UO2Q:Xg02]WQ7RQ2:!#v9$!$j&'@Q!sh'YQ!%w9$!s6$!#]k&:YQ:U!#v\+:S!s5&!#vL$!uJ%3S:Zg02_I!uZ'!sd,ZQ:U!#v@k!&PW$!%iK'1U!%iKh!#MY@3X!#MY+Z!&+b<!#S'+jQ7_Q!&FP$S:[!#M\:4j!%j16!sB&0Q4aQ46!si%\O4fMQ7~!#\R$J!$kU?!$_23!#Fk2!s;$!$kJ&S:]!#Ep2S:^!s95_!#l~%:_O2O3S:`g02a3S:a!#u=+!$b4-!si$!#uB+!&OW-!t?$!$bj56xO2O3O4S:b!%'qG!&NI&!{E$S:c!wf<!wG'!vd&!$k^5!$aV'O2S:d!w',!#nD1:`O2S:e!#u]2~O2Q:e!#nD2:`!#nD@!u\$O4O2S:f!#nD-!s^$:f!#u]V45!%#J'!&5o;4k!#UL,t!ze$w!#U@>5TQ!&5=>4ZQ5!#U2&NQ:d!$#r$K!#u80!~`$f0O5g02a_!%Ld/KfJQ2oQ!&o'%!&o--!zm-7pO1S:g!zI'h!s,%iO2S:j!#nJ$:kO1S:lfI!#8cc!sH:!#<%-!#L:Zg02c^S:m!#<Q%8^O3S:n!#=3'o!#HXAn!$H}07O1S:p!$B''!$;3FS:q!#:p+8x!#EV0Q2m!#Es%S:r!#XQ$:rQ!t0$!$:j5S:s!#=f&4f3!$4c%P!#9f&lO2O9!{q$!&cn&JQ:l!&cn=u!&cn/2dAS:t!u_$!#;9%O1S:uQ:uQ1kQ:T!$$Z2!y1'O1S:vO1S:wO2S:xQ:k!#v5%1!#Gz%Q:uO2S:y!y<C!#B3?s!s+,!$S|%:O2Q8tO3S:z!s9&:w!#5|${!#O<'!sX01qO2S:|!sS'iO2O3Q:nO3S:}!$GCA!#BQ,!&ia$k!#>w&DO2S:~!tI$S;0!vH$jQ2m!$U$%S;1O2S;!#KR$!#Bl+O!#Hn$PS;3O8S;!#]0$!#?N&:xO2S;5Q:lO3S;6eQ;!&6#&:l!sL$!xO-Mf!&v\>OfN!}_%;7!xX-!#@l$f1Q;5!&j73LQ;5!sw=33!sm-!&q8$1S;8!{3,;7!{%%;7!%Rn%Q!sD/1QfO!t^&9!sN&9!sN'!&k#rvfuftfsf5f4fpQ27fo!#h'%3fj!$n2-!#<~%f1!'$3&Q2;!#t6%!'$3&[fZOOfYQ2@fXQ!$n/JW!$n/4V!#t00V!$n/DW!$n/i!#=hA~Q!#=]'!%v}:5W!#:j,!#BE$!%yy?5L!%yU-!%pY05aQ3d!%w3'S;:fRQ:d!%w6$O!$~1?!#B#'!s25;!#BZ2:v!#A~,;!&7_3S;<!s95=!#BL%;=O2O3S;>Q3FQ3GQ!&kC/;Q15!sU%?!#B<+!st$!sZ$@!#Bu5!tM$!#BZ%3MQ:w!$C#%!#4^%;AO5S;B!#B]&!&D6&;@!&N]%1OfP!|F&CO1S;DO1S;EQ;:O5fR!$8v9{O1S;F!uS+2S;G!w$,O7S;H!#BB/;>O2S;I!#BB1:dO2Q;I!#BB2;>!#BB@!uA$O4O2S;J!#BB-!s^$;JO3d!$F:+:U!$F:%;AO2S;KO2S;L!~<$!&MtL!#4i$P!#5a-S;M!&N0;!w#/!&_mDq!|'+!&9c1S;N!&9f+5Z!%z?,J!|-$jO4S;OO!%02D3!%K0%;PQ!&9V&!&0y35M!|V$b!|@%QO4O5S;RfT!$4?%:dQ4pO3fS!&PS$QO4!&PP~!sM$!&K~4!zn/Q!zn&SO!&VWD3g!#4-+!&3q0S;T!uy3!s2&T!w%$\O4S;U!#44=YQ!&6Y&!#5$9!&4,$S;!wF$WO5fSQ;G!&45$P!#Gt%S;X!$Lo::TQ;KO2O2S;YQ!zrQ!z^>!xF$;G!x;-S;Z!x>~!x>%!u\1!&Uh1;D!&Uh$;[!&Uha;Z!&Uh2!#?V/!&Ts<!sM-!&Ts~!&Ts2!v4+!%F[&;E!xW3!{n6f0Q!yc:!w,/!&Tn3;!%Fy$!&Tn:;[!&Tn$Q5>Q;DO1O6!#5P%O!vc0f!#\S0!#]E$UO2S;\!zl+]Q5B!z|'S;^!&Tq':U!$Si+;AO3O3S;_Q5FQ:U!#7J%3S;`O!&Tg,;CO1!s1$!&Td~!&Td04\!&&k'5XQ;PO!&Ao&uO2S;!$JT1VQ4Z!#6]%bQ5`Q5!|]$!&}E+wO2S;!&p\05OQ5KQ5LO!&@_,!st+3!st'eQ5RQ5T!#A;>!s[+!#Y#$!#EJ'!%Gc&!%~_+5Y!t_+tO2S;f!u;4!'#T%;gQ5iQ5JO4S;h!sZ+vO2S;i!tJ93!%\A%;jQ5UQ5!s1$k!&KX0!&Vn$!#VM%ZQ2@fY!#FfKX!#Ff4W!#Ff0W!#FfDX!%5ox!#94-!xI&^!&F&'4_Q!#91+;VO4!}d5!#M@&N!%~s2PfOO4Q1Cg02d^S;l!sC0Q!ud$g02fTS;m!sA1fP!s^'hHS;n!s{1!s^'j@S;o!s^;l6S;p!sC&!s>$3g02mmS;q!s;0!vg'!}N~!}N5j!}N,NQ;eO4Q;iQ;k!ze+xO2S;!'+&05OQ5X!{e%!|z+;g!|i$J!|iWY!|i4!~~$;aQ!~R$;!'0g93!&XO%;s!~Y'S;t!|31_!~K+O4f[Q2@fZ!|3LY!|35X!|31X!|3EY!|3zNQ!&_u:!vz,OfR!$M]$!vx,!&YN&iQ!#Fc+;QO4!#@J+fQ!$>/+!|22S!uc%!|,2TfS!{M$Q!|$2!sT'o!sT:!{v+T!sQ$!{q,!s6$!{q+!t?5UfT!t?8T!t?8!sT,!t?+U!sQ$!t?,!s6$!}0~!}0:5V!}0+;iQ;s!}$+zO2S;u!xF34!&PO%;v!sM&sO2S;w!}i$S;!'5_+|O2S;!'5_05O!|Z$b!#;b8y!s~&z!}w$Y!}wW]!}w5!&_W+yO2S;{!tE4d!tE&|Q5N!~N$!sW+{O2S;}!tG94_!s]&~Q;fQ;gO4S<0!~R0!~i&!~R&_Q2@f^!~RL]!~R5\!~R1\!~RE]!%JP~!%JP-3_!#NB'5U!#A2$;w!sB&;e!#5T+Q!#B>2!x55OfV!#321!#BU%!#S4,YQ7_Q4!&^y?;jQ3oQ5!#9D%!s:&P!#@;+Q!#A[';h!#=}+42!#=w&!w|&XQ;GfWQ2BfU!#4<,!~e1WfV!#<M&odS<1Q1TfWg031HS<2g0337S<3!sQ%XO2!sQ&351S<4!sQ$Q1kQ<2!#Yy/2sO1S<!#[n$<6O1O2S<7g036RS<8fX!#L[$CQ!sg=!#]j%yO!#]9-2S<9g038GS<:!sk+g03:;S<;!sp0vO2S<<g03;[S<=!t?-!sM0:iO2S<>g03=SS<?!sM&!uw&!sJ&2PO2S<@g03?IS<A!sJ%!#6R/!#6:0X!#6:7YfX!#6:2Y!sQ$!#6:+!s6$!#6:~!#6:8;e!#6:+uQ;~!#3B'~O2S<!zX2VQ5!$no$S<CQ;dQ;sO4S<D!sZ'p+01AO2S<E!s]05OQ;{Q;|!#6375!'9S%<FQ5RQ;b!#63Va!#634v!u>+}O2S<G!tE4!&zO%<HQ;iQ;j!#63+p+01@O2S<I!tJ95K!s`&JQ;rQ;zO4S<K!#66/!#6M%!}8&cQ2@fb!#66Ka!#664`!#660`!#66Da!#66~!#66-5T!#66';w!ul$!y,$tO4Q!#:G2!x&5OfZ!#6$2N!#F-'!sV%;bQ7_Q5Q!#6$?v!x`$!#H>-!#H41;z!#H4';!&'d,!#PX%!wn&\Q;Gf[Q2BfY!#Lm'1000f0!~p&YQ<2Q!#5_&Z!#5_%!#4q%ZQ<7Q<8f[!#500ZQ<9Q<:!s=-;!s=&<Q<=!s=6>Q<?!s=&!tC%ZQ<@Q<A!s:%!#3}-!t/%[!tF&\!tF1[!tF&\!t/1[!tF&!s=5!tF$\!tF-[!tF&\!tF,!#5C5\!#5C7]f\!#5C2]!sQ$!#5C+!s6$!#5C~!#5C9s!#5C'<BQ<J!~R/CO2S<L!zl3;w!~L&MQ;}Q;~O4S<N!s]/EO2S<O!s]05OQ<GQ<H!#5F8X!sw&PQ5RQ;|!#5FVe!#5F3<C!tb/BO2S<Q!tH4N!tH&RQ;uQ;v!#5I0DO2S<S!tM9;!'Jf%<TQ;yQ<FO4S<U!#5I0!#5`$!|Y&gQ2@ff!#5IKe!#5I4d!#5I0d!#5IDe!#5I~!#5I/L!#5I+d!ul$Q;}Q<0O4Q!#9]2!x,5Of^!#5I1!#9t%!#6,+;|Q7_!#I=%!y/;<CQ3o!#LW$;uQ;xO4Q!#Ko1<F!#Ko';!&st,!#5]%!wn&`Q;Gf_Q2Bf]!#5I34Q1Tf]!#3e%^!#3e0^!#3e%_!#3N0^!#3e%!s=5>Q<?!s=&!#3e$^!#3e%_!#3e0!t,%_!t,&`!sn1_!t,&!s=5!t,$`!t,-_!t,&`!t,'!#4j5`!#4j7af`!#4j2a!sQ$!#4j+!s6$!#4j~!#4j9!&x4+<LQ<T!}s/GO2S<V!z53;!#P#%<WQ<IQ<J!~O1IO2S<!'2N3<QQ<R!#4g7;!#eY%<YQ5RQ<H!#4gVi!#4g4M!tb/FO2S<Z!tH4!#DQ&[Q<BQ<C!u>1HO2S<\!tM9;!#f{%<]Q<EQ<PO4S<^!#4g0!#4~$!{w&kQ2@fj!#4gKi!#4g4h!#4g0h!#4gDi!#4g~!#4g-;!#y^+;}!ul$!y,$KO4Q!#8{2!x,5Ofb!#4g2!#9:$!#5K+<HQ7_!#Gq%!#4g;MQ3o!#K+$<BQ<DO4Q!#JK1<P!#JK'!#5%'42!#4{&!wn&dQ;GfcQ2Bfa!#4g8a!#3I%b!#320b!#3I%c!s=4>Q<?!s=&!#3I$b!#3I%c!#3I-!sU%c!sl&d!sl1c!sl&d!sl-c!sl&!s:$!#457d!#457efd!#452e!sQ$!#45+!s6$!#45~!#458<J!#45+VQ<]!}A/KO2S<!'dH1VQ;!'lm%<`Q<SQ<TO4S<a!s]/MO2S<b!s]05OQ<ZQ<[!#488{!sw&cQ5RQ<R!#48Vm!#484W!tb/JO2S<!'gL3;!'Hi%<eQ<LQ<MO4S<f!s]/LO2S<g!tP9;!#aU%<hQ<OQ<YO4S<i!#4;/!#4R'!|R&foQ2@fn!#4>Km!#4>4l!#4>0l!#4>Dm!#4>~!#4>/z!#4>'<I!uo$!y6$UO4Q<Z!x3COff!#4>1!#8i%!#4z+<RQ7_!#Ff%!#4>;W!xi$J!#<C%NO4Q!#IC1<Y!#IC'!#4X'42!#4R&!wn&hQ;GfgQ2Bfe!#4>3!~z$e!#39%f!#390f!#39%g!#39,f!#39%g!#39;g!#397hfg!#392h!sQ$!#39+!s6$!xC%g03AEQ1Tfh!th&iO1Q2oQ2\Q1Qfi!vz&S<k!$1d/!$;l1!+Mm+S<lO1S<mO2S<nO2S<of2g03Bj!sq$Q:qQ!$N8+RfQ!$N8&O3Q!$RXb:o!$d=L!$P=$!%xp$S<pO!$fg7RO!$fg%Q!$O3'!$O'$<nQ1kQ1w!v:$Q!$NMf!$N7'<m!$Mb$!$N40!$N%'1!&b;$<qQ:n!$vC'!$N%M:~!t0$!u5&;!%,?&!$Mf4O8!#3c$Q<!$X'&<<!|u'3eO;Q!$LZ-h!sL$!$LZ7<k!+Cx0!$@90!$CL$<m!$CL%!us%S<rO2S<sO2S<tQ1!$3&$~!$5^&~!tB&j!$Nn21:Q4YO2S<uQ2B!$4s3!+#R%!$<F&Qfk!$<F$<!&B?$<wO2S<x!$i#'<y!$:@5<sO2O2Q!sB%!$7~1!s{%j!|<+z!$85$<{!$85+!u9,f0Q!tt:S<|Q!tU+!'cp'RQ<zO1S<}!v+,5]!sN,!$5W$~!uX&<}O2S<~!$5U=<{O!$5U'<z!$5U,i!x60!'cR/Q;\!uv&S=0!$5J%!s6$6!we9iQ=!wf/!w[;<~!$k]%!sh7<t!shL!$6s4<rO3O3S=1!$6s+!s9$!t~&g03DhS=2!tz&!'yC'!tQ$Y!vu$=S=3O5S=4!tt0!s5$Q4~!%d>s!#;i@<Y!#BK+!#?<'VQ<G!#?0$=5!#?b-PO2S=6!#;y2<E!sR&7Q<XQ<cO4S=8!s]/RO2S=9!s]05OQ<_Q<`!#B\7<B!sw&:Q5RQ<W!#B\Vr!#B\4h!tb/OO2S=;!tH4!v%%S=<Q<\Q<]O4S==!s]/QO2S=>!tP9<Q!sc&?Q<dQ<eO4S=@!#B\0!#EG$S=!%=N%ftQ2@fs!#B\Kr!#?t$S=B!#B_-q!#B_0q!#B_Dr!$W\~!$W\'<H!#B\+O!#H8$!#Ud'<c!#U^&S=CO4S=DQ<_!xGCO!#6[%O1S=E!#Bs'!#Ig%=FQ!#WF'<WQ7_Q<JO4S=G!#By=h!y-$YO4!x\$^O4Q!#H_'<f!#DQ+42!#Ul+O4S=HO4fmQ;GflQ2Bfj!$X_K;!s;4!$X_0<l!#@{&O1S=!+^2'!s9,J!s95K!$X_%=KO2O3S=L!$X_6<O1S=M!$X<+!so$!sU$N!$XZ5!tH$2O3Q<rO5S=O!$s{5!wu/=FQ<xQ!w-,!v=&!$XC2;Q!$X;/=P!v\,O7S=Q!$X;/=LO2S=R!$X;1;GO2Q=R!$X;2=L!$X;@=!+:Y'=S!$X;-!s^$=SO3dg03FTS=TQ1TQ2Cfj!#7^-=3Q<w!xt$R!$WM;=Nf0!z{7!z&/C!{s,Z!#Op$<dQ<fO4S=UQ!#O7:!{b/l!{b+V!{b+!#OK%=WQ!#]6'<]!{b$PO4S=X!{b==5!{b$!}K&=CO4!x@,<a!|Y,42!#`h+O4S=YO4O5fn!#;_%;G!$W|$m!$Rg$kO!#32&<!$MG%=QO2S=Zf0g03HCS=[Q=ZO1O;!$Ke+<v!$Ke~!$Ke7<[!#;:+bQ=:O4Q=>Q=@!#87-SO2S=!#a&05OQ<g!#9=$!#:R'=<Q5RQ<]!#:AVs!{s'!#:A'=5O4Q=6Q=8O4Q!#;x1!sl+<L!#9]%]!#<1&S=!#bP0<V!#;{'O4fuQ2@ft!#9ZKs!#U84r!#9W0r!#9WDs!&wBi=_!#4$3!|;-=WQ5]Q!{L,=YO4fnQ=P!zN$fk!$JB/!%34&3IjS=`Q=!&&p02z!#JI%2z!#5o$aO2O!&&m/=`Q=V!sE$S=b!#GG-1:!sB$E!sB&cO2Q7Og03KTS=dQ=!&%I,=aO3S=eO3S=fg03L@Q=EQ3M!s>$!%24'=fQ=c!%24/=_!ux?!yk,Q!#3%%S=g!#6a$h!v:A!%/P<!#:S1!s/5!#:b,2!$5W,S=i!#:@4!&k@3S=!&k0&=!&k0$=lQ7\Q=dQ3!&j~3=!&j~0!$l?-=!&j~&=aO4S=m!#:E6!vI1=!$p-&<]!vU&=bO2Q<!#u_,!vE&!$kx5!$k{$zO1S=nO1S=!,#'+2S=p!z0/!#:h0lO2S=q!#:h1=PO2Q=q!#:h3!&i]A!u[$!#:h$r!#:h/lO1Q=r!%/AV<J!#:6+!#eC%<_Q<!vq$sQ!#db1!s+&!#:60m!z3&tO1S=u!#:9'!#Fi&v!z`0m!#_9'S=!$@L&<cQ5]!#e;A=:!#do'!#;}%!xH,<iQ<\Q!#cX$S=xO4foQ=p!#c[$l!~b%!#3V$_Q7OQ=dQ=VQ=eO3Q=b!'0:':g03MlQ=b!'Fj33!';A$!s4,!zq%yO2S=!~O${Q1!'F033OUS=|!$`i%=`Q=u!~|&}O!+n@,O2S=~!#3Q1!z8%!sb,bO2S>0!sZ0>1!xj%!sT/>0g03P3S>2!s7$!%w%$2Q>1!%?D+={!s5&7Og03PYS>3Q=b!#4L,yO3S>4O3S>5g03QEQ=bQ3M!s>$!#4L'>5Q>1!&6tv!zdBW!#=H'!#=8'NO2S>6Q=<!#;r$=^!sC/TO2S>!#Kg05OQ<b!#<Q$!#=U+7Q5RQ<c!#=UV!'B\&!#=U,!#?0-=!#y#9<!+6c%>8!#?4&S>9!#=U0\!#?7'O4fvQ2@fu!#=UKt!#=U4s!#=U0s!#=UDt!#P-u!#3T-=vQ!~\/!#72%}O2!~d0!~%6!#:QQ!#M~,3KO1S>:!#:&3>!%#^4><!#:=%><!~J$>=Q7\Q>3!#:=5>;!#:=/!sA0:!#:=&yO4S>>!#:=6!v1D~!v19!#Mr4!#:,+S>?O2S>@!#5V-!#:0/>=O2S>A!#:02pO2Q>A!#:02>=!#:0@!uN$O4O2S>B!#:0-!s^$>B!#:0WP!#:0+\!}R$!|7$iO4Q>6!s\7!#:,0n!#qk2V!#vv,!#9|%!sJ/!tB%eQ5]Q<M!#9y?<Q3o!#;h/!#;e2=5!#yI'!#X7'42!#X7&!~-&pQ>@foQ2Bfm!#::3>3Q=}Q>4O3Q=~f0O5!&/K%=t!&2K%!%Y55!&0F'1Ofo!#<y$>CO2O2!&Xo%129Q85!&/z,T!%S\'!#3:&n!~M$3S>DeQ>D!t4%f1Q!&1_'!#:22`!w1&p!t=&EO!,&$$!#:z1>F!#4M'f0!{s%!#HY,NQ>C!#mY&!t14!'%w$2qf0Q!#:p$!t,'!{_+!%f5$>GQ7K!,%Z1!tS0!#5w+!vC%>!&2R'!tY$;g03S0Q>C!t/$g03SRS>HQ1I!s9'Q1D!s]$CO2Q2q!s<'O3!s3$!#Ii$Q2iQ!sZ%1Ofq!v1&I!sd0I!#=G4!u^-f1Q!u>T1Ofs!t9&JO2S>K!uK%f1!tV&r!sC&L!uO'T6!tX$!sS$M!t~$D!s7'!ue$J!u#%>KO3S>N!t4,t!|9%2S>O!u_'D!sA&u!t2&PO2S>Q!sl$P!#@u$>R!yU+!y}-xO2S>S!z$%T!v-9>G!yZ3U!yZ,!xa&VO3i2w4NOSEpB112wi2x3nospB212xf1!to,v!to&WO2S>X!|F&>T!&aE9!%r5$!&eV%f1Q6@O4S>Y!&Xje!v2%ZQ6LQ:I!%K]&>[!%mV`IQ6QQ>Z!su+\!%_e+A!%KxD!s+$g!&_z,zf!%}5$f!~%%f3!%j99gf0!#D9&!wa,Q6U!wb%]O3Q1Ofz!w?&^f3f7!%gd+012w!wl%!s2$vf0O!zn$>W!vA&_!&>^%>TQ!&>113H!t/%`!#6,%!sn4n200212900001!&Y]-f6O1i2y2b!%jC$!&m3$9!s_$S!tO%!{o%LO2Q>MQ>NQ!{P+>QQ!{0'!zo57L!zg1aQ>V!#{:%w!zI+!z4-!uH&>]!u8;Q!uu-!za:!zLE!xu-!sH;[!y?^If0!#5/,f1!y?IaQ>`O3Q!x}G!x5@!x/9!sY<!sU/!#6n&8Q>CO1S>b!#5k$XS>cQ>C!%oj/!$+]W!'{E-!&y+^!&k&,S>d!%VvC>e!sa$ZQ1CQ!'zE&!&0K$S>f!%VU/>gf0Q>LfSO!$,R%!s+$!%r'%!%g{,!#>&4>b!#=s7h!#7?+1!#9s$e!#88'!~[$i!%Q1&1:Q!sT-Q>!#ZV&!$%?/!#L0+p!#Bx%1!#g:~!#g:4`!#Pp'=9Q>!#z^/VO2S>j!#EK2<V!#O/%kQ=;Q=<!#Dh$!sZ'XO2S>l!sZ05OQ=>Q=?!#{:8O!st&mQ5RQ=5!#QHV!'L$%!#QH-!$A3/UO2S>n!tH4!%5F%>oQ>6Q=:!u>1WO2S>p!tM9<\!s`&qQ=6Q=7O4!#Q~0!#R=$!#Fv%zQ2@fy!#Q~C>SO!#Qu1w!#Qu0w!#QuDx!#hLi>r!yNF!$h,+<_!#m3$=;Q==O4S>sQ!#~i:!x#+>I!wv,!#~s&>t!#Ks/!#E%&uO1S>vO2S>!#P6&=5Q5]Q<[!#K|?]Q3o!$&G$!#MT'=:!#m9+Q!$'V'=8!#_9+42!#sb&O4O4S>xO4fsQ>@frQ2Bfp!#jw3!#K\-1!'Ck$!&W~5>u!&Wt0!zt%qO1O1Q>uO!&W}7>I!#Ie-y!#H@%|Q2oQ>yfq!&Ws-q!&Ws3q!&Wc0S>z!s93Q>z!#_g/A!u&31Q!#LU'{!u47p!u4%{!u4:E!u4/|!u40|fp!u4/p!u44p!u43}O!&X&-V!#6\%!,WR+pO2Q>}O3S>~eQ>~!#`/%>!$n$0!zT/>tQ!yc/!z4%!#773q!#MI%2!z%0>xO4S?0!y,2!$%?<!$%N4;!s24!sG22Q<6!#W{%?!#Z?-?2O1!s$AS?3!#Zb%?3O2O3S?4Q7mg03VQ!#ZI%!$%E-?!#^q&3!&dp3!tF$!sA&!'Ys2!u#$!%#$$!tF,5Q!'Yu$?5!tF%6O4S?7!#[C%!vM$2!'Yu$3WCS?8Q19Q>vQ7KO3S?!,3?,!t70;Q=nO1S?!'c++?;O2S?<!'X|1?=!}V/!#[;/?4O2S?>O!#[;0>@O2Q?>!#[;2?4!#[;@!uF$O!sx$?O!#[;,!s^$??O!&e~@!s+5<Y!#6B+g!#{KH!#6?+L!#6?,!$8`%!#6<-!#Rg$O1S?@!#[4'=:!sI&=BO2!$8nA>8!$8J'!#7~%!|M,=@Q<bQ!$73+f!xM$Bfq!#Zw-!'Zl&!xZ,E!'Z^'>@!'Zw+?6!'Zw,>@!'Zw6?=Q84Q?9Q>?Q2JQ?;!'Zr%?6Q9xQ!%qH$?;!'Zj%?9Q2iQ!'Z`'!tM%?@!z%$f0O3Q!#TN'!sA%!vM%!#UE%1!sM-!#Bb~!#Bb0=<!#Bb'>jQ>q!#?n-ZO2S?A!xu3<!%80%?BQ=\Q>8O4S?!$sn/\O2S?D!s]05OQ>nQ>o!#Be8!$uR%?EQ5RQ=?O!#BeU|!}Y%F!#Bh/>k!te/YO2S?!%'x3<!$j+%?HQ=9Q=]O!#Bh/[O2S?!%'x9<!+-#%?JQ>7Q>mO4S?!%'x0!#C#%!zi&~Q2@f}!#mkK|!#mk4{!#Bt0{!#BtD|!$ZT~!$ZT-<]!#3U'=;!#Em$=\Q>9O4Q!#F|2!x04>P!w|,!#G4%!#3U/u!#3U'L!#3U+?!#<$:u!#<$+e!#3k?kQ3o!#tx0!#tk1>m!#tk'!#C7'42!$GV&!xD&wQ!#b-&2KQ!#8l2fvQ2Bft!x]&i2z2K1pB112z!'_E'!~g/s!~g/S?M!'__-!&Yu$!$Ti$EQ7LO3S?NdS?OQ?N!#fZ%7L!sD$!#hr$l!#T++1Q!#_|%O1!x}$2S?P!'_]01E!'_]-!sa'!w5$1EO2S?Q!'[C8l!';1%?R!sF&]Q1Nf2f1O3S?!&@C%S?!#Ze$N!sR$3S?U!sd,!'[I$?!&@x%?W!&$g%?W!sX&3f2O3S?X!s>%g03X0!'Vz%!'[F=!s+$b!tz&?T!w6$!'[>%!'b`'!v4%w!v4+S?Y!+Qd%S?Z!w,&!s9$O3S?[!&H]%!sa/x!#Ev$?\!sd%!w^%!u&$!&`4%?!+N1$;f0Q?\Q>cQ?\!#X@/>eQ>gf0Q1Qf{!sr$f[!#U|8S?_!#EK%NQ?\!t'&`fpfyfx!t[&y!t[&aO1p+01T!{{5y!u]'bQ:Up+01K!#me%!sa'cO1fw!y^$!#H\3?a!#HR6!--t$?dQ?a!#HU8?c!#HU,?e!#HU-?efy!#HU-y!#HU2S?ffy!#JS1!,x\%Afzf!&{X&K!{_&1E!wE'Afz!u52f0!u47zO1O!'^h$!#J_6^!u0/g!u00gfz!u0/z!#J_3z!&}R7;!#LW9E!tk1?d!~F%!tc&!u|5O2Q?!,|d%^!xH+f8O6f!'%K$:Q?bO2frfqO>!yW$z!s+-S!s21012z!#43&!'FB$Q!#3T:?P!&|'0!#36/?Q!&{K1!s=&R!s=%:3Q?SO1S?h!~n'i!s:$UO!#5Y'V!sP$S?j!sH'kQ?j!sK$X!-;E&g03XP!#3t&l!&|;D!~]'!->[$!&|8%Q?Z!s|$[O1!~1&!}o%:3Q?^O1!}g/!}'$:3Q?`O1Q!-,D1!}/$RfwQ!-+g&!$d&'xQ2R!&1^<?!-&%-Q!-&~@{f!&3H=?FO1S?m!$b4$?nO2S?o!#SX&!-&v8z!-&vE{!#LV$!$ey3!,a&%!$_|5|f!$`eF!#=>$!$eB%!t8$}!#3B$p!s,%qO2S?r!u6'S?s!tG&58Q!s2%2WQ?o!$dg+<|Q!sU+!$dD,?mO1S?!$gJ,5]!sN,!$dD0?tO2S?u!$dD=?n!$dD+?m!$dD,{!vg0!w-$5AQ5C!$d%:{Q5A!vBF?u!$d%;{Q4I!shL5EQ!,I8$!$b}$2!tQ&E!$Rx,O5S?v!t?0!s5$!$cL~!$cL8>q!$8n4^O2S?w!#DR+=6!#H2%x!sL/bO2S?!,ma1VQ=!#dH%?zQ?IQ?JO4S?{!s]/dO2S?|!s]05O!sE,]O2S?!+R=,>!tJ'~!#K|7=>!sE%@0Q5RQ?!%4gVp+01E!#V^%!#K|+!t0,;!t0&1!u</aO2S@2!t\4!+7x%@3Q?AQ?BO4S@!#L8/cO2S@!wY8VQ>7!sc&6Q!#Nv+VQ<!+Q9%@7O4S@8!#LI/>lQ?E!#G'&p+01GQ2@p+01F!#LOJ!us%!#LR2p+01D!#LU/!s80!#LX;!st&!$dP~!$dP%=7!#LX'>p!u{$!z,$KO4Q?}!xdCOf}!#EJ'!sj&j!#Q],!#CV%!sJ'S@9!#L_'?H!#L_:}!#L_'!#Qt$O4S@:!zF9@1Q3o!#U;$?AQ?CO4Q!#TW1@7!#TW&S@;Q>!,@L,!#pU%O4S@<!xc'@Q?<f~Q2Bf|Q2CQ3E!,sy$!~Z,!tW;!v9+?r!{^+!te3!t5/!#`/2;Q?!+Wv-@=!tT,O7S@>Q!,vo&!#_[%?<!,vj'4?Q4EQ!$an'|!#5t0Q?qQ!$an@3J!$anC=?!y9,l!~y$!uF$;O4S@?Q!#56+!v%1!y</~!y<3p!v=$S@@!y?0!sM%S@AO1S@B!yB,B!yB;~!yB+>8O4S@C!x?%D!wl9?xQ3o!{I@?~!{#'S@EQ!#YT'42!#YC+S@!%A?$5p+01A!#_R%?<Q4pO3!xK%2BO5f}!$be3@>O2S@Gf0Q=[Q@G!$b`0?pO1S@!,]0~!,]06?E!#:Q4_O2S@IQ@0O4Q@5Q@!#zd/eO2S@J!sj05OQ?wQ@1!#9K-@3Q5RQ?B!#9:Y!+<P$@K!#9=/?xO4Q?yQ?{O4Q!#;=1!sr+>n!#81%LQ?}Q?~O4S@!,Rw0?G!#:z'!}C%H!#87%G!#87NF!#877E!#873E!#87G!+=HiS@N!#4X,!{j:!,Ys$!{j3!{:%!{8%@=!{,'f}!$cD8Y1Q@HQ@9O2S@OQ1!&oR22m!#VY,FQ1Gf~!x?%PO1S@QO2S@R!sH&@BO2S@SO2O2S@T!$W,7!st+@HO2!s1'9!vF%S@U!$@d'@UQ@!&o-,@O!s5&7Og03ZYS@V!u'&3S@Wg03[E!u;'!$,8'@WQ@U!$VW/@N!vmB!{+2@Q!zp/!w'6S@X!w-:!$Pe<!#u--!#u43!s%0!sS/K!#rE%@!+Y$,S@Z!s3,!s9'[!s95\!#uO%@\O2O3S@]Q:aQ@V!#uM5!sd$!#uM+!->,-!t:$!sA,!s\0!+Yq%O4S@!+YS6!#9L-!#8q'@TO2Q!#80$Q2BQ!vg,!#uD5!v0-6!#NU$@_O1S@`O1S@!+?;+2S@b!{S2!#uH/@]O2S@!+Y_2@=O2Q@!+Y_3@]!#uH@@!+Y_'@!+Y_/!s^$@!+Y_W=!#ht+?GQ?B!y~&EO4S@eQ@I!zi?28Q1O!us&!#=20!#G1$S@fQ5!-?k&?J!#<p9!sg$!#<s+mO4S@g!#8CW!-YU$@h!#8C0!#?R/i!#?R2@1!#?0+jQ!#r9'42!#r$'@k!#=J$l!yC%BQ!x_%AQ2Bf~!$RZ3@VQ@QQ@BO3Q@T!+o&+Q@PQ!'VYr!xGA?H!#=/4`O2S@mQ@3!#;F$@!%[Y/fO2S@!#nW05OQ@I!#;}$!#=/'?zQ5RQ?J!#=/YG!wj%o!wj0!#>h-S@pQ!#>^1!su+>j!#=2%q!#>o&S@r!#=20!#OP&s!#=5+I!#=5%H!#=5NG!#gE%@t!#=81F!#=83F!#=8GGO2S@u!#=;hv!#5D3!}a-@f!|w02m!#lQ0!}f,S@w!}'%!}/$!}&,!{P?!#f:&!{;&A!{;,!tcRQ@h!'[O$!tIX!+#47J!+If$@x!$oO%@x!#9q$yO2S@zO!+rx5@xO2S@{!#_O'@|!t+&!+#G3!sf$!sP,Q!$C{/kQ1E!sH$O2Q@|!#?a%@{O!+#G0!sG%S@}!+#G%!s6$!#>v'}!t+$!+#G0!tC+!+#G>@yO3O3S@~!+#G+@!$oQ-@~Q@{!#?x0v!wmPQ@w!u/$A0!wq+SA1!wt@!$iVB!$6F7!s%/!-zB&A!$5y3SA3!s954!#?S%A4!x`$A5Q!+qp2rO1SA6!#>}+A3O!$6&:A!#Hf&@yO4SA7!#?C/!uo%!vK&!#9C,@!,iE&@{O2SA8Q!#9+$O4SA9!vA%!#T^4!#?++SA:O2SA;!{Y2!#?//A5O2SA!,,\2@bO2QA!,,\3A5!#?/@A!$5Q'A!,,\/!s^$A=!#?/V>8!#?/+AQ?JO4Q?wQ@jO4Q@m!s\7!#?+3A!#?+1!#M~%!zP3!#9A'!-dp$A>!#5'%!se&!zi$!-Ub+@7!#?]=A!#?]+o!wu'@!#:qJA>!#?N0!#Aq-AA!#Aq2?x!#AL'AB!#AL+42!$/P'AC!#:Q+CQ!x{%BQ2B!#7W%!#?N-!~2$!'}i,@vQ!y}'!y[2!$@WH!$@`7!sG5;!$@W%SADO1SAE!}9/F!}L3!s$3SAG!}\'G!}\%H!$@Z$\o!};&!}V0F!#Ip;!tF$!$@Z2AD!t2%I!$@F%AI!t2%JO4SAK!}y&!vB'!$@I&]aSALQ19Q@{QA0O3SAMQ2@!#J'6;Q@`O1SAN!uD,OO2SAP!#};1AQ!}y@HO2SA!%CU2A;O2QA!%CU3AH!}yBK!}y+!%CU/!s^$AS!$@L;!{G/!ze/ABQA8Q!zC0f0!zB<!$>M&AM!#]U%A;!$>B+AJ!$>B,A;!$>B6AQQ84QAMQA:Q2?QAO!$>B%A!,/t$NQ2?O!+r6&AO!$>J%AMQ!$>J-!x&,?!$>J2!sA+!#3<4CO1O1!#39%C!#39,T!$>g~!$>g8?!&#O+?|Q@!$>g/hO2SA!-9h3?!%W6%AVQ@2Q@3O4SAWO4SAX!s`,jO2SA!&x|05OQ@5Q@6O4SAZ!#qo5>!-cE%A[Q5RQ?xO4SA\!#IUW!-}9$A]!#IU0L!uP/gO2SA^!tQ4!,Fx%A_Q@mQ@0O4SA`O4SAa!s`,iO2SA!%719?A!sf&cQ?yQ?zO4SAd!#J90!#JP%Ae!{I,M!#J9%L!#J9N!-qC&Af!#J91J!#J93J!#J9GK!#`K0SAg!#J9Z!#==Ek!#==+}!#eJ$@2Q@4!#N?$!xTBOp+01D!#==2DQ@7!#===!#7@%h!}&&!se&2SA!x=$j!#ki+x!#=@=D!#=@'!#vb&!#==K!#Ue1~!#?w-@0!#fL+Q!#|-'?{QA8!yO,!#Uv%!yL,!+4`$:f1Q2@Q!#8R2p+01E!#61%!+#'&i2{2K!/GI${!$@5'!#4R=B!vQ%k!vQ&B!#Nm$Al!y6$3SAm!+wa-4G!sn%O2SAnQ1!+xk/!sB%A!~q$!si$p!+ww/Q@xg03^NSAqQ@x!+\y%1JQ6`O1SArO2SAsQ!+i6'A!'C=%1E!+``%!sH%tO!'CF/SAu!+]9/Ar!+]93Av!+ht/!sh0!sF$w!$ny3!+aF3!'GKU8o!s+$!+Zk'1!u^$O3SAxO2SAy!+a{+@!s7$z!%r^'!s|?AzQ6QQAx!$oW'!+bU<CQ1DQ8wQAtO1SA{!t5$Q1IQ@x!uz$O2!+bj&!$@=1A|!$Dx+!wo$!xE&T!|V%}!x|/Ao!xq/Q@xf0O2SA~!xf1AiQAq!s+$sQAuQAvQAwQ1!'xK+Q!'vt&Q:=!'s4,@O3O3Q:BO2!sM4!'s['A!sM1!'sB&!'sD+!%$0%:Df!xE+O4SB0!+nEY:!'mxEQQ!,qZ,!%$>CS!'NI_!y^%!'ND':EO3SB1!yaHB1!ya2!$zvIl!x%&6\Q6\!y}&A{Q2m!+;7$SB2!y~%B2!y~&!${29lf0!#3x%G!#3x$B3Q@off!#7#$4!zZ8B4!zZ2AiO2SB5!zR%8MQ8Nf0Q@xQ2mQ@K!t,&F!#8R&B6f1O3SB7!{m&B6O2Q!-Mx~!-Mx1@0!#B`'A^QA!#d[/kO2SB8!#9N2?D!#?N$B9Q?|Q@LO4SB:!s]/mO2SB!%p`05OQ@nQA!&5z/AcQ5RQ?zO!#duXNO1O1SB<!#:z/A_O4Q!#D%13VQ?!%r+%B=!#D4'B>O4SB?!u+,lO2SB@!tL9?!&8e%BAQ@JQ@qO4SBB!#B9/!#Eb&B!#J\,P!#B9%O!#B9N!/O<&BD!#B91M!#B93M!#B9GN!$ZL~!$ZL-?!%rD+!#k$2@!$ZLB!#B6$!}&'EO1SBF!xE'!#kF&!#B<1@oQB!~9$GO2SBH!#A{+z!sP&@tO2!#kl5!#j{-@rQA8Q!#jH:!}^&CO7SBIQ!-RF~Q!#D'$!v]+n!{/+B>O4Q!zU;!v]2M!#Em1!zi&!#Em;!/D$$BJ!#4A%M!#Oq'!vj+AV!#Eg=!-~4&BKO!{c%!}}OBJ!}n1[O4QAbQAdO4SBLQ!#3|'B:!#E_/!#M/&BM!wy,O!wy&N!wy&L!#Vu%!w7F!#5P&!w7B5O!vj+!#4l+VQ5R!um6!u325[Q!tz;!~q8BK!~U2L!~U4L!~UHM!~UaQBH!-Rez@1!{O,J!xh0Q!#9c2!s+%!{O4L!#N>2|!#Sg,!{O6!/Ml$BN!{O&L!{O-SB!&Ay&A_!{R>!-zW&BPO2!z@$!{RPN!#Ub0qO4QAUQAWO4SBQ!#:M+B>!{R1!#5N$SBR!yV,N!yV&M!{R&K!{RJ@1!{R,!w:A5O!vm+!v9/5R!um6!u325[Q!tz;!{R9P!{R2K!{R4K!{RHL!{RYQ@{!-SMq?!'_E+!#]e&!xW&!#?{3!s+%!{A4K!#7j2!#@=$!{A3A]!{2&K!{20!&j2&A[!sW&AfO2!y\$!x#1AaQ!#\4'AdQA8Q!#[Y$SBT!#[\4p+01J!y~8AX!uM,AZQBSQ!#^r+!sp7!xt,!#Z~DQ@t!-Q7h@!$Mq+@5!{?%A^QA`!{i%!wZG!/\,%BU!#3x,!#_G$!#3x;!/aA$BV!wl&!sh'W!wo'!%[[&@q!#3{=J!#3{&YO2!#`G$BZ!#3~OV!#3~06!#Bh-A[!#3g+!~m$!#e@&AW!#44/!$CH%!y4%\O4SB]!x=&@!z>&!y7$I!#47J7!#47+!wTA5O!w++BXQ!up,B\!yo%!tP/!#3e4QBYQBY!#3f1I!#3f3I!#3fGJ!#3fHQ:U!-SiG!s+;?!%w$+?y!wu+B[O4SB^QA!-gI9!zk2I!z%&_!#3J,!#B}$!zk<!/__$B`!zk&!sh'aO2SBb!zn%c!x,'L!zn>I!zn'dO2!$Im$Be!znP`!#c-0z!#FB%r!y;%!sW%A`!z]1!#eQ$!z]%f!y0%K!y0&J!zZ&H!zZ8!vq55O!vI+BcQ!u2,!s~7!z07dQBd!z02H!z04H!z0HI!z0AQBF!-V~>!s+;?B!#5a+2!v~:!wc;!yt%H!y2&g!yt-!#Ha$!yt<H!yt%!#is&!sh'iO2SBjO!#K2+@6!yq>H!yq'kO2!x_+!ynL!#iv0!#QP8B[!yn1I!#PI'O4SBl!xf&@!|/&!yn$!-v^+!sF5!y67kQBk!y62G!y64G!y6HH!y69p+01FQ!-Z/'BIQBI!tQ/@tQ@tO3SBm!tT0F!s'$O3SBn!tZ0!s>,o!s>$S!s>'O2SBp!tm3@u!sB%4SBqO2SBrO2SBsO2SBtO!-Z5&BI!-Yy$BmQBt!$85&t!s:&nQBsp+01@!s4$oQBrf~!s1$pQBqp!$K+$!%#26B3!%,#$Bu!${:$BGQ2tO2SBv!$|r1B!%HS-Bw!$|r-Bw!wC$!$|u,!s6&!$$m1Bx!s>$!%H_1ByQ!-[u5!sh%4!wa$K!,D-%BvQ3HQ9OQ9Pf0QBjQ2t!#hD&!#l^1!#g5E!#k[D!#eM+!+JuH!%ht$!v[$zQ6L!sf,!#e\O!#cP$2m!,F7$SB{O!%a^$tQ2m!,F`%B|O2!#eT7BaQB`f2O!&eL'!s-$!,BK/BvO!,BK1!zG1!y53!%,A&!%&y$!x~/_!x~/}!x~0}p+01I!x~2I!x~5!s>%!x~1p!}X$!xg%!%Rt&!tx=f0Q!slE!|i$!uJ-i!{Y%C0O1SC1Q3HO2Q9SQC1!$yM$q!yq%O2SC2!,E7+Q@ufE!-c5<!sK${!sQ%!s2-{!tP${!wF&Am!%&`$!#pz%!#vm,Ap!%'V-0Q@xQ!#qm,A}!s^0!#qZ,A~!s^1AiQ!#jq,B5!s^%9|Q9}QB7Q1DQB6!#s?%!~l$!}3&]!/}B4Bg!xN-C3!xN/C3!v}%!xN1H!/{n33!}t1u!,N|/?iQ?kQ?h!ty&2l!,hh3Q?l!,h`K?k!%,,-f0!xS%!,Vq[!+dNV6NQ!+dI0SC4!+b/]AO7SC5!sg+C4!%m|Q?^Q!+`I+CQ6[f2O2SC!%9o%f2Q1EO3!sI+!#r19gf0Q1I!~d$MO2QBaf?fh!#r%&!#3e7u!#3e2]!#9k1!0##$qQBb!|r&7O2!}z9QB!&=,+!yY%C2Q6U!yY,8FQ8JQ8E!tM&9!%B=$!uj&8L!yS>!%?9%SC!,2n$NQ8J!%?<-SC9f0!tp%Q!#9WwB1Q6LQ!#~a+!#9WG!#x-$Bz!#9LWDQB!#~p+B|!wB$!#9:8WQBV!+Fr+!xS46UQC2!xS+!%c63!#6e%3H!#9%6U!#3Y-:!#3Y/:p+01J!#3Y1J!#9%3C;!s>$!y?2C;O!$k?-AQB~O2QC7!#7d,C0!#7q3!u,&@uQBx!$uP$F!#9Z1p+01H!#?p%Q1C!'kd1!#;'&1!'jN2!s?$!#9x%Q!&}m3!#6:&!&}p3!s]4!&}v&!s?-!&}|,!s</!#FH&!$>}~!$>}2@6!#{C+YQB9O!#zd,nO2SC<!#Js2@!#y@%C=QA^QA_O4SC>!s]-20O2SC?!s]05OQAbQAc!#mU-BAQ5RQ@!/<JVp+01!/DC4B=O4QB!&nF3?!'O:%C@!#|o&!uZ/oO2SCA!tC9@m!s`&BQAUQA!s1$C!$>M0!#gN$!#>{%+01S!#Lo%R!#{7N!/GI%!#M/1P!#M/3P!#M/GQ!#{4l!#^#&APp!#^#3!'u?5!sK$!|Y;L!sD%!|Y:K!|Y;!s]0!|Y/!s?&!|Y2!s<'!|Y+!tZ8M!sQ$!tZ;L!tZ;!s]0!tZ/!s?&!tZ2!s<'!~3~!~3:A_!~3+C<QCB!}T/2O2SCD!{Q45!{Q&EQB8!~e$SCF!s]/4O2SC!%`405OQB;QC@!%<u7@!}N%SCHQ5R!~X$!~DXU!~D4C!&y:-21O2SC!$sf1VQ?!'<j%CJQAY!~v$!sZ/3O2SC!/RL9?!/_:%CLQB@QBAO4SC!%'?0!~h&!~Q,W!~Q&V!~QOU!~Q8T!~Q4T!~QHU!$-_~!$-_-@0!#^}'!$5A&B8QB:!#6w5!xB5Op!#ui$!#r<0!$5&%!#^z1B<!#^k%N!$&q5!&O9&BDO2!$5T5B?!$$L+BBQA8Q!$3Y0!#4|$O!#4|%M!#4|,!#3/3!u%%!'=Z%1!wZ&O!'g@,!sx$!'gC/!sH&7Q<8!sC%1!sC59Q<:!sC1;!sC,<Q<=!sC<>Q<?!sC,!ta/@Q<A!s@+!#5U/!#573P!#57:!w8$P!#575!s?&!#571!s<'!#57~!#578B9!#57+DQC!$Uq-26O2SC!/mU1VQA!0?R%COQCAQCBO4SCP!s]/8O2SC!'Rw05OQCIQCJ!#578J!sw&RQ5RQC@!#57Y!+7%4CE!te/5O2SCS!tK4!%8n%CTQC<QC!#5717O2SC!#p:9A!'wx%CVQC?QCHO4SCW!#57/!#5N%!|@,[!#57%Z!#57NY!#577X!#573X!#57GY!#57~!#57/!'fm+B8!u~$!yE$CO4QC!%-EH!+8I2!#9w%!#572!xo+RO1O1SCX!#5F%R!#5F4C@!sc0!w-1!0Pc&2!#FX%!zAMCX!#Gd09!#>l%>O4Q!#I51CH!#I5'!$0m/J!#I5'!y@%T!#6Z%S!#6Z%!+:q&!#QY$!'vY&!s@%!#6B0R!#6B3R!#6B+S!#6B3R!#6B+S!#5}3R!#6B+!sC8!#6B&S!#6B0R!#6B+SO!'v}6!uP%!td+T!td4S!td,T!tG4S!td,!sC8!td'T!td1S!td,TO!'wC=!sG%!#7~9!#?C$!#7~5!s?&!#7~1!s<'!#7~~!#7~8CB!#7~+NQCV!#5+-:O2SC!$K^3B8!#4~%ZQCKQCLO4SC[!s]/<O2SC!',S3CSQCT!#7~7A!%YT%C]Q5RQC!%3iZ!+=04CO!te/9O2SC!$i73A!0D?%C_QCDQCE!#7~0;O2SC!/b&9B@!s`&aQCGQCRO4SCb!#7~/!#8=%!}d,_!#7~%^!#7~N]!#7~7\!#7~3\!#7~G!+=H~!+=H/AV!#7~'CA!u~$!yE$MO4QCS!xBCOp!#IU$!#7~/!#<f%!#7~;V!#7~$c!#7~%V!#7~5!%?s>V!#7~'!#L,$!#7~Mc!z51B!#A[%FO4Q!#O$1CR!#O$'!#7~-!#8:%!y@,X!#7~%W!#7~%U!#7~3!#5Y&U!#5v+V!#5v3V!#5v+W!#5Y3V!#5v+!sC8!#5v&W!#5v0V!#5v+WO!'yT4!u+%!tE+X!t$4W!tE,!sC8!tE'X!tE1W!tE,!+=y'!#7;8X!#7;:Y!sD%!#7;4!s?&!#7;1!s<'!#7;~!#7;9L!#7;+YQC!'l;-2>O2SC!'jW3C!$vF%CeQCUQC!s1$!'jW-2@O2SC!'BF05OQC^QC_!#7;7B!%k9%ChQ5RQCT!#7;Y!+>84CZ!te/=O2SC!/A#3C<!tK&jQCNQCO!#7;0?O2SCk!tP9C?!s`&lQCQQC]O4SCm!#7;0!#7R$!|y,c!#7;%b!#7;Na!#7;7`!#7;3`!#7;G!+>M~!+>M/BA!#7;+K!u~$!yE$WO4QC!$6KH!+>P2!#;{%!#7;;Z!#7;$n!#7;%Z!#7;5T!#7;=Z!#7;'C!#7;Rn!z51L!#@p%PO4Q!#Q+1C]!#Q+'!#7;-!#7O%!y@,\!#7;%[!#7;%Y!#7;;Y!#5W+Z!#5:3Z!#5W+[!sC7!#5W&[!#5W0Z!#5W+[O!'{z2!te%!s~+\!s~4[!s~,\!s~1[!s~,!+?3%!#6U8\!#6U:]!sD%!#6U4!s?&!#6U1!s<'!#6U~!#6U9!+\u+CdQCl!#3[-BO2SCo!yd3C!+Jj%CpQC`QCa!#470DO2SCq!sZ05OQCiQCj!#6R7C!#q~&rQ5RQC_!#6RY!+?D4Ce!te/AO2SCs!tK4!$oh%CtQCYQCZ!uA1CO2SCu!tP9C!%4+%CvQC\QChO4SCw!#6R0!#6i$!|8,g!#6R%f!#6RNe!#6R7d!#6R3d!#6RG!+?V~!+?V/C!$mY+CU!u~$!yB$bO4QCi!xBCOp!#J,$!#6R0N!#L%,!#6R5^!#6R$x!#6R%^!#6R5!$aN>^!#6R+!%0cQCx!z51!#@/&[O4Q!#OX1Ch!#OX'!#6R-!#6f%!y@,`!#6R%_!#6R%!+@w4!#4p&]!#55+^!#553^!#55+_!#550^!#55+_!#55+!s_+_!s_,`!s_1_!s_,!+@`'!#5l4`!#5l:a!sD%!#5l4!s?&!#5l1!s<'!#5l~!#5l9a!#5l+oQCv!~u/FO2SC!&2~3C!#cX&zQCkQClO4SC!&2~-2HO2SC!&2~3CsQCt!#5o8!'DD%C}Q5RQCj!#5oY!+@L4Cp!te/EO2SC~!tK4!+N5%D0QCdQCeO4SD1!s]/GO2SD2!tS9C!'o\%D3QCgQCrO4SD!&sN0!#61%!{X,k!#5r%j!#5rNi!#5r7h!#5r3h!#5rG!+@a~!+@a/CR!#5r+`!u~$!yH$mO4QCs!xECOp!#Hd$!#5r0Y!#J`,!#5r5bO1O1SD5!#5r%b!#5r5j!#5r=b!#5r+O!zDQD5!z81a!#?L%fO4Q!#N71Cr!#N7'!#5r/S!#M~'!y@%d!#5r%c!#5r%a!#5r;a!#4t+b!#4t0b!#4t+c!#4t<c!#4t:d!sD%!#4t4!s?&!#4t1!s<'!w7%g03`L!#=K&!tp,eO1Q2oQ;5f2Q1fQ4qQ2Y!s%u:!'LI3!s$KSD6Q4q!|e$!+4A$oO2SD7Q1IQ2og03b5SD8!'CZ%!{p%bg03bUSD9Q1CQ!sP'QD8QD6O1SD:O2SD;!#9o$!sD+:pO2SD<!vD$c@SD=QD7QD;!s+$<g03ciSD>!s4$7Q2Sp-0QD7O2O3g03dOSD?!$?G&IQ1Nf!$B<$<!s4%Q1Ng03e4SD@Q8G!&NL%!$I,&2o!s%$!%Ss$oO2QD:Q:pg03eRSDA!un$!s~%N!u6$8!t+0!s1,4q!sj&!v$'!s>%SDBQD6Q:p!sD&:pO2O<O<O6!+9Y/p+01Np+01M!$@}'4g03f7SDCQ1Z!y>,!v<$fW!s4'6Q!,\9';5!+5W&>!#3$%SDDO3e!,aW%ig03hVSDE!z=+!,Bf/!&_J$!%mh=;Q1;Q8kO1SDFO1SDGO1SDH!%mx%DHO2O3SDIO2SDJO!%mx5DHO2SD!-nA+DL!%mx:!sf$D!-nA>DJO2O2QDL!$\i%D!-nA2!sG%SD!/a\&!s6$!%lv&DM!t+$!%mx0!tC+!%mx>DIO3O3SDN!%mx+!s9$!t$+NQDK!'^K~!'^K8Cr!#@='!#='+VQC!$#T%D!#lb/KO2SD!#?U4!&LN%DQQCqQC!-OP$!sZ+MO2SDR!sZ05OQCyQCz!#@K8!#mX%DSQ5RQCp!#@KY!%ob%!#99,D3!te/JO2SDT!tK4!+u}%DUQCuQC!+gZ02LO2SDV!tP9C!+ZS%DWQC~QD0O4SDX!#@H0!#C6$!#:-'20!#@H%o!#@HNn!#@H7m!#@H3m!#@HGn!&:OiD!,XfBC!,,G+Cg!#F6$!#UA'C}!#U;&SDZO4QCy!xSCOp!#Rs$!#4W%[!#@\'k!#W,,!#@\5g!#:-$\!#@\%g!#@\5p!#@\=g!#@\+a!x5%SD]!#@_K\!#@_0rO4!yz$wO4Q!#Gl'D1!#@Q0!#VX&SD^!#@T&i!#@T%h!#@T%f!%xxH2!s;@!s%$DG!#=K-!-m_3SD`!s95!-ui&D!-ui$D!-ui0!&9<-!sd$!%xz8!t:$2O3QDIO4SD!-us0!w$JD!0%Z'Dd!v~7!v_%SDe!vb%!xM&!%y>,!%nT,DfO2SDg!w+3!%nF1DbO2SD!-v,2APO2QD!-v,3D!-v,AD!-v,'D!-v,/!s^$D!-v,WCZ!}%,s!#Ny$C~QD1!#88/!zk:!|p%h!|p+j!|p+!#NT$!|p<hO!%m-+h!|m6v!|m>h!|m,!#OH%SDk!xk9!&F{$!#3M&!#3<0C!%bV0!#bG'SDl!|R'jQ!xL%i!xL&g!#6{$!#4|$_!#<y$!%xg,DYQ!yN'!y+5Q!':CS;!sP7!sM-8!/v+'SD!-wZ,SDnO1!s$ASDo!}F'o!}F%pQ7mQ!/mC'!+%$-!st$2!&Cw7DmO1SDqO!%xm+D!/lw&!s<%SDrO4SD!/lw&!v;'!%t{$!/lu$D[QDKO3SDt!|z6!uy/!1{'&!u</uO2SDv!s_4!se'@_!sM%!/$k'SDxO2SD!1Ef2Dz!}yCpO2SD{!}y2DgO2QD{!}y4p!}yB!/le'D|!}y0pO1QD|!%yA;!{J;!#4v%!{J2!{'-!$yT$!{&8!%yO&Dt!%y6%Dg!%yO+D!/ld-Dg!%yO6DzQ84QDtQDfQDuQDx!%yO%D!/l_&Du!%yO'Dx!%yO%DtQ!%yO-!xv&j!xv$f0!%yO-!sA%!#3n'!+VO&!sP-!#`>~!#`>1}!#G#+PQD!+j4-2OO2SD!&dj1VQC!'5v%D~QC|QDOO4SE0!s]/QO2SE!,o,05OQDTQDU!#Fq8!'7Q%E2Q5RQC!%]dY22!{q$E3!#Ft0Q!th/NO2SE4!tN4!1`'%E5QD2QD3O4SE6!s]/PO2SE!&hN7VQC!1_$%E8!sV,IO2SE9QDSO4SE:!#G+0!#GC%E;!#G/+4!#G/$23!#G/M22!#8|$SE<!#G2021!#G22!s8,!#G2>22!#`T~!#`T/j!#=/+q!v+$Q!#f\'D!#fV'O4Q!#Kf2!xi5!|M$!+Q>'E=!#=='u!#hH,!#==5kO!#==+k!#==5z!#===k!#==+l!zh?!#4n%}!#?V$D4O4QE!'HO0DSQC!#g{%!#=H/!#g]$!y6+1m!#4|$f1QDvQ!#842p+01l!#5Z%!+N~$O3i2|2K!'j]$|!/rN+!#3{0i!#3{-SE>!':2-DHO!':2&DH!&I,%DKO2SE?O3SE@dSEAQE@!&HN%E!#\'$!$~>$q!&I\,O!tj&!#eH%f0O2SEB!':@0DH!/rw0!sd%!x8$DHO2SEC!%lr0!t+2!+:a,EDQDHf1O3SEEQ1IQ!s6$O2!'823!s^$!+$C$SEF!sa%G!u8$If0!tC&H!tn&0QEFQ>cQEF!'828O!|m$!sr&Ip!$L6$!#\q$!s+$!%oH+EJO6!td$F!v|&!#[t&!ta+o!{,+KQ=zO2SE!-'_&!-SE0!u@120!tL&MO1SENO2SEO!$wE+O2SEPO!&bl6!so+E!xF$Q!sZ1!&8l%!sT/EQ!+:h%QER!#[G+EL!s5&!#[7$EKQ>4O3SESQ7QQEK!+:Q3ESQER!#[+~!#[+8DS!#;''!#7n+VQCo!#7b%!,5t-2TO2SE!&5K3C~!sR&VQDRQE2O4SE!#;s/VO2SE!,5w3D}QD!'$68C!,#C%EYQ5RQDQ!#;<Y7!#D3%!#;9+E!&oP-2SO2SE!,5z3Cq!tK&[QDVQD!'cD$!sZ+UO2SE!+;y9C!$jy%E]QE4QE5O4SE!+RP0!#>#%!#:~+9!#:~%8!#:~N7!#[/626!#:{36!#:{G7!#[/iE_!wd=!s+$Cp!#:{'E9!#A#$!#a4'E2!#a-&SE`O4SEaQD!'$$?EN!#:o'!#BG$!#:o:20!#:o+!~p&!s$%SE!%Uh&DQ!#:r<20!#:r+}O4SEc!#:uBDSO4!yP$XO4Q!#B0'E6!#:g0!#ay&O4SEdO4SEep+022QDvp!#66$B!#5O%!+?2I!s24D!&Ig3SEf!s95g!#O|%EgO2O3SEh!#ZD/!#O|-!sd$!#O|+!#P?/!&J'&=yO4SEi!&l]5!x?EP!x?3EbQ!w4,Ed!|?%2!#Oa5!2G],EjO2SEk!vb3!#OC1EhO2SEl!#OC2vO2QEl!#OC2Eh!#OC@!ue$O4O2SEm!#OC-!s^$Em!#Z>Wv!|8+DT!#Hv$E4QE6O4SEnQ!#H=15^Q!#Gw%!{i<!v:$!{i&1!{i0!$<6&DW!{i>1!{i+!#Hn$p!{iD!~:&E`O4!xe,E0!{i1!#m#&O4SEqO4SErp+023Q!x,%2!x,%20!#Yw0!#<;%N!+?d$EP!&l0,EMQ!&l0~!&l04DU!#<%+1QEYO4QE\QE!+OG-2WO2SE!$&_05OQE7!#:%$!#;A'E[Q5R!#9c%!#;0U8!{g&!#;0,TO4QEUQEWO4QE!,},9D!#dF%Et!#<{+!#:L-P!#<j'!}3%:!#:L%9!#:LN8!#:L77!#:L37!#:LG8!#:Lju!#4P3!|h4!w72!#Cv&f!+X5/!w:'!}:'EoQ!|/,Eq!vW%!{;:!&jP0!-K4'1XQ1[O1SEvQ2iQEvQ!#|K&20f!-Jx-E!/`M$[g03iVSEx!sH&g03jZSEy!sP'Q5?Q1Y!'Ie/!#F9+!'{=-EzO2SE{!v|%SE|O3O2Q2A!t[&}!%?91!tI$Q!tD&Q;5g03kWSE~QE{O1O3SF0O2SF!+IS'SF!#IP&;YQ!s2%2VQE~!tZ-!+]Q-2SF3O1SF4Q2VQ1]Q!v&6!-[g3!t]0f0!u5$!u,3SF5QF1O3i2}1l!th$}Q!+#?1!t9'f0QF1!sg4Q!uI,Q2S!sS$!tH,1oQ;5QF4O3O2SF6O2!t}+!s@%!x&,F7f:O6Q!wl@F3!wQ&F8g03m5SF9QF3!$&|$]Q;^!#JY$!v841oQ;]!t9/:!tq3]QF8!v<8QF6!#L/%!s|8L!s|/;!s|3L!s|B;_Q!-C8$]QEvg03n_SF<!t',_!v$+F8O5SF=!t[0!s5$QEv!#M4+Eu!}uQE{!}aDSF>!}d;!#l:?!#hR01!#lX4!s;+;Q:hO1SF?!#Bb,F@!#Bs0!s$5SFA!#C,%FAO2O3SFBg040LQ3G!#Bl%!,%N-!sv$!#C/8!tF$2O3Q;AO4SFC!#C/%!um'2K!um'QF!#4Q$SFD!#Ap/FBO2SFE!#Ap1EkO2QFEO3dSFF!#As/FB!#As&SFG!#Av8!tT$O4O2SFH!#Av-!sa$F!sa%Ig0418SFJQ1TQ2C!~B&!yH,E|QF0Q1[!'FC6!y$5!s+-C}!#BH+!#fa%D}QE0O4SFKQE1!#8^F!#Vl%2Q2!2Yn0FLO2SFM!z4'!#fc&!#C'1E3!#Bw%2!#Bw-F!%0s&E!0{A%QE<O2!#M7$FO!#B^C!#D`,!{|,E:QA8Q!#e4$SFP!#e7&!#l[$EkQ4pO3SFQ!xy&BO5!#<W$pB!'Ew,FDO2SFR!'Ew$FRO1O;g042hSFS!$?w121!|I&oQEz!~A%!$9O2Zp+01Y!$9O&SFTO8!%cI3|!sg+21O3!#8-'DD!'`Y+Ez!'`P&3O4Q:tQ2V!#8Y+1Q:lO2SFU!s6+;5O2SF!'aA,FL!sf&SFWQE~QFMO1SFXQ:tQ1:!ss%!$CN$SFY!sl'O1!s0-:lQ;5!#\1%FY!%YT%!sE+O2!,Lm2:kQ:x!,Lea:}Q:HQ:{!,L1Q;2Q;0O!,KyA!uF$O3eO8SFZ!#=?%FW!#<w%!'ds/!{b'3!#_P$F[!{e/\!vu+]f!%cq&}Q2S!su%O2QFXg044kQFL!0:Xx!0Ew-DHO2SF!0LH'F!/FTC!%b8,!09|]!0EM0!v;-`O3SFa!&VtGFa!&Xo1!%cnQEHQC!1Qu$!09i+!tX-bO2Q1IQFb!3+W+!%co=F[!%co$F[f4p!%/`$!yT&2O6!yX&!}2/QFW!}m+1Q;5QFXO3!%ko%!sN'2!sN$]O3Q1[!#N~~!#N~2E2!#N~+UQE!+KJ-2XO!$//1VQE9!#OR+!-?i$!sT+Z!sT25OQEZQE!&VO/EtQ5RQD~!#OIY!$M;&!#OI,!t[$!$ge4!%M}$!#Pr&!tu/YO!$1T9DT!sZ%!sP+RO2SFc!#R2$!#Oy-!#c^%!#Oy+=!#Oy%<!#OyN;!#Oy7:!#Oy3:!#OyG;!#OyiFd!#Z8E!,e@+DR!v%$!#>c+ET!#f^+SFeQE!,eQ?!#>|14!#>|3f!#Pj+!#hV%!#>y2!y2+4O!#Z~+4!#?,/!$Wu&D~!tE1!wU04!#Z~+OO4SFh!#?FBE2!yv&:O4QFc!sH0EY!#V6&!#[4/!#~|%!v:%i!yR%6!#EG%5!yR/!wS$!'#K&D8Q!$Pv$F]O2O1SFj!#v|'FjQFjO3g046cSFkQ!#?V$3!s'$Q:k!#=u,f!#9~'lp+01mg048KSFm!so&D8!#LD'1SFnQFnO3SFo!sD&!wW&!w_+3SFpQ!$U&+]!#7[$!$T%-!s9+!t'$@Q?U!$U/1Fn!sV0!t#&1SFqQ!$U-MDB!#F|'!tr'!vR%!#SJ+<SFrQFnQFqQFrO<SFsf0O4SFtQFp!#<`[!#;^-!#;GD!/4='!+f>PCQ6Y!0Jt$!#:Q%Q:jQ<pO2SFuO2!#::7:!/Ri$!/Tw$!#E%%i2~4LEN!&qk$~!ss&:kO2eSFv!#{D%!wT$!sA$kQ:kf0O2Q9!0X5'QD9!sA+QFnO2SFw!/m?$Fx!s?,!}k-y!/kh$!y7,D!x,0D!y,,1D!+'a$!y31SFzQFwQFyg0492!xx,!s%,k!x~:!s1/k!sS&!y#$g049!1aB$Ng04:;Q1k!tH&!#5a&!+8M&:k!/;8+:kO2!v:$!yr&FrOBSF{Q90Q9!2|w&90O2O<Q!yf$!/n01Q!yrX!0UP-!&xw?!,lC$}Q!#A}$|Q6L!+h`,!z$Qf1Q8u!z$&kQF!3+u,!xv&!z&6!/[}%!z&0!s+$!/[{-~O4QFxeQFnf0O6SF}!z//g04:_SF~Q21!z4%3!z/,8Q!#C3&w!wM$SG0Q1DQFwQ1}O2SG1O2SG2Q:JO2!sR&!sG&y!sG&3O2SG4!sG$g04<BQ!sT$Q!s9$QD=QG0QG1!s+$3QD>!s/$0!$c@%G0!$MD$!z~<!z^'QF{Q1}Q1}!#3|&}O2O<O6QD@Q:JO1O6Q!#3n&!&,:\O!#HsLg04<j!yI9!#I4U<q!#4k/!#HnA|!#Ia+!,so+|O2!/k++7!/hh:4!/n$$!zrJB012n!vp,:PQC6!yE0!#6#$:rO2SG5!{;+G5!{;-!wo$!/hU,!{G5!s+$n!/g%$!#6T&+01]!{U%5!{U-!{I$!{&&!#;~$G6eQG6!{[+G7O9Q1V!#=3&!#If%3Q:lQFl!/t6$4=NSG8!#Cw%!#W9%:l!#Pr55!#AX1!#=l&G9p+01mO6!#Df+4!t7&!sp$G9!t7&?6SG:!sH&5!t296!t2;;p+020!#Tw3xQ:kQ:yQFmQFoQFpQFsf2O4QFpQ;!~v%~O8Q;6eSG<Q;6!~`$:Q;5Q!#lW$2i!#iE+7f0!#@z%!te58!te;=!/N}$!/`w'fAQ:l!&'M+O6!&G<$!v,&!uk$G;!#ez$!s8$6!u}97!t>9!#N_%SQ1[f0O2SG>!#OU$f!#X<&7!t/$=O3O3!vN%!#Z]$!s~+9!#Fc2G?!s=$O3SG@f1!#FX59!#FX,9!#FX'SGA!'6V+!#FJ09!$:Q%GBQ:UQD!+c-&G?O2f7!&Ho0qQG?!,'W$GCQG@!&/~-!ta%D!$O[1GE!&=a'!uP3:!uP4F!s=$O3SGGf!&=?2GCQ6UQC8QC9f0QGFQ2z!#5xX!#Wm-!#VAD!,0T'!-'nFE!,89$kf1!uL/H!vO$!#3:-!$=B';!#[J$GIf<O2SGJ!#3-$O!&545GC!&548!vq'G!#tC,!t$$O3SGKQ!&Ee&GK!wq0!sD$L!wq3M!$=1/AQGGO2!xa$F!xa&N!&4\,!#P[,9O2SGOfaO6!1}U$1:QGBO2SGPf4f3O>i303Em'pB2130i312m0!s2$1i322MI!s2$2i332W!vp$33i342MU!s2$4i353LEN!s3$5!#XK';5!#u]+F\!z~$3!tk,i363MR2!sZ$6OB!s;$jQEOQ>cQEM!$Ar7F[!#Z8$!,%x9!sk'!s+$|!s+-S!s21012|!w{&E!0Ha$Q!$Er:EB!&GK-!$EQ1EC!&GJ-EEQ1DQDHQED!$Dp'!$DS%D!s^%2SGQ!sp&0QEFQ!$Cf$!sZ%!0HY&!$x\62~!$xD%2~O2O3SGRO2SGSO!$xD52~O2SG!+#3'SGU!$xD:!sf$!sP,!$xD5GSO2O2QGU!yE'TO!$xD0!sG%SGV!$xD%!s6$!$C<&GV!t+$!$xD0!tC+!$xD>GRO3O3SGW!$xD+!s9$!t$+WQGT!$D>/E_Q!$8u'yp!$8uh!s%22}!#td,G!1YR4G!1YR4G!1YR&G!1YR$G[!$99;G!1YE<G!1YE&GRO4SG\!$99V!x$$3VO4SG]!$9<<SG^p!$9?7;Q!$am,G_O2SG`p!$9?@G[O2SGaO!$9?1yO2QGa!$9?2G!1Y\A!uk$O4O2SGbO!#vG,!s^$Gb!$9?8!$63&!ty%!$639!ya$!$i+,E_Q!u{'!uY5!y_4!#{C,!yP>!s%9!sY'8W!yH/c!y[3!sC/d!s95e!yx'e!yx%fQ!0a}7!sa$!yu&!0ap$GcO1SGgQ!0ap$G!$@r$GhO2SG!$@3&!v#'!$>sCGfO2SGj!xZ2G`O2QGj!xZ4f!xZB!$>s'Gk!xZ0fO1QGkO!+zy@!$%b4G]!$%L=Gl!y:$f0!y9<!0b,&G`!0b,+GhO3O3QEkQ9wQG_QEj!vb$h!#P?%EjO2O5O4!$4k2!$,O'!$4L&!#xB&f0!$/T@GT!$/T%Gm!$,\82!$2@1QE~QGTO1SGnO3SGoO2SGp!#8a+q!$3u+!s2%2VQGn!$3U+F5Q!sU+!$2b>Gp!tY5!t6,Q!$2b9GnO3O2SGrO2Q!$2J%GmQF9!u$$!$1w9!$1_6!v';Gr!$1_2!$1G6!sdA!$1G/Q!$1B8GmO5SGs!t>0!s5$!$1B2!y{&!$0I6FBQ!$-%'!sM'!$-%,G!|{%SGtQFFQFGQFIQ!$+X;GmQGo!$+XD!$+'4G]!$'H'FNQ!$&b+!$&#+!$%qAGtO2SGu!$%q$GuO1O;Q!$%l>!&TO$oQ!$%M<!#F~$!$%M:2~!#P5'v!$%P0FUQFVQGvQGvQFZQ!#}$$GvO2!#wf6Gv!#wf0!ss$!#wf5!sN$!#wf'!#pZ4!#ow4G]!#o?'FgQ!#n4+!#m5UGvO2SGwO1SGxO!#m8&GxQGxO3Q!#m35Gvp+01mQFvQF}Q!#WL=!ud&!#WG5!si&!#Vu<!s`&!#Vp/!s[$20Q!#UdGGw!#U2Sv!#U22!w\'!#TY9v!#TY+GDf1Q!#S^$!#SB'GT!#S:'!#RZ4!z<%:O3SGy!#R@6!&sO,!#R@]!#R5@!1?A0!#RjH!,]7$!$&Z'!#RjFGQQ!,Y4$GH!#R[0Q!#RE;3H!#RE-!&f$-GLQ!#QT4yO2Q!#QI/!#Q:'!#Q/&pB213!#Pz%!s+$!#Oy$!tF$34p!#Pa3Gv!#PT-p!#PM/OB!#OjN!3i^/1f0!$2N%!sJ%9!sr,i373SOK!t9$7i383_H5pB0138i393_H4!s3$9i3:2BA!s2$:!#nG$!&gk'1012!#9^%!tI$Si3;3_H!vJ$3;!sS+1!sS;<3_H2!sS$<!sSE=3_H1!sS$=!sSE>3_H!s3$3>!sSC!uJE?2_H!sr$?!sR?!#US$@3AB!xX%@!s9$!&uW;!wl:{!wl3Q@SQ>cQ@A!#V97Alfa!#V6:Q@R!s`$P!s`9kf~!#VpBQ?qQ6=Q?pQ6XQ6]f0Q@Pf{!s\'!#WB3Q!ub-!s2%!+}1A!uz:!sJ%9OBi3A2A!t0$3AQ>Ff0O6i3B2A!|S%!tI%!,`9%!|9,!s-%Q<wQ6=Q<v!u1+=gfL!u17i3C3RD!#[8$C!{Y%!z~%i3D2U!tx$3D!y[C!{'I!z|I!zui!zoIQ;EQ6=Q;C!vE+;S!1gz$!vE,i3E4USR7!v@$Ei3F3B!s3&Fi3G3RD!wh%Gp!xT+3G!v{,H2I!#_#$!2[Q$!1]l$!1Dm0!,dL4J!sR'212aQ7SQ8z!#5p%!1$xA!yh:!sJ%!|d/6hg04@!#a~$!,e=d!1^#,!,dLDQ1NQ8vQ!,d70Q!1Z}&!s+$!}B6i3I4EXITpB213I!$;}p26!037'5f4fXQ27!0tJ'3fR!03|$2eO1f1!1zk&!#YD$g04BHO2SGz!2Ss0fCfBOOfAQ2@!1v<$!$8xFf?!$8u3f>!$8r/!s5,!$8o;f?!%12l26!1G%0Q27!2T#8fEfDQGz!2T#0f<f;OOf:Q6sf9Q2Bf7!uz&!xK$!#>G+0132i3J3USR!s3$Ji3K2B!s2%Ki3L3SEQ!s3$Li3M2M!s?%M!tt$Ki3N2st!s8$Ni3O2fc!s2$Oi3P1F!s1$Pi3Q2t6!s2$Qi3R2t!#=z$Ri3S2t!tM%Si3T2t!#=L$Ti3U3s1!#<W$Ui3V3s1!#<7$Vi3W2s!#5r$Wi3X2s8!s2$Xi3Y2s7!s2$Yi3Z2s!t0%Zi3[2s!t0%[i3\2s!t0%\i3]2s!#>5$]i3^2a!sb%^i3_2a!tx%_i3`2a!sn%`i3a2a!sn%ai3b2a!sn%bi3c2a!sn%ci3d2a!u'%di3e2a!u&%ei3f2s!s>%fi3g2t!sV%gi3h2t!s>%hi3i2t!sV%ii3j2tp!s2$ji3k2g!s2%ki3l2s!s2%li3m2ra!s2$mo").
Qed.
(* [comment removed for export] *)
Lemma rseq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m0 m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  munch rseqW m0 m -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a6f4) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch rseqW m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 (wz (c_seq (ctx st))) a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a6c8) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until m. intros MR SEQ MI MU WM. unfold rseqW in *.
  set (q := c_seq (ctx st)) in *.
  pose proof MR as (_ & (_ & _ & _ & US & _ & C6) & _).
  unfold RCTX, RMLOCK in *. atop_facts. unfold ctx_tail_cells in C6.
  replace (602800 + 912) with 603712 in C6 by reflexivity. replace (602800 + 848) with 603648 in US by reflexivity.
  (* [comment removed for export] *)
  assert (TL : forall (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> rmrep stj mj -> ctx_tail_cells stj = ctx_tail_cells st -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mj ->
    munch [(602800 + 848, 602800 + 913)]%Z m0 mj -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 mj ->
    evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 602792) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a6f4) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch [(602800 + 848, 602800 + 913)]%Z m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (upd_ctx (set_seq ns) stj) m')
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 255) (Z_to_bv 64 ns) a7 s2 s3 s4 s5 (Z_to_bv 64 602792) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x1a6ec) fc None mj (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))).
  { intros mj stj ns NS MRj CTj MIj MUj WMj.
    pose proof MRj as (_ & (_ & _ & _ & _ & _ & C6j) & _). rewrite CTj in C6j. unfold ctx_tail_cells in C6j. unfold RCTX in C6j.
    replace (602800 + 912) with 603712 in C6j by reflexivity.
    pose proof (rw_cells_store_ok_at (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (602792 + 920)) C6j eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    (* [comment removed for export] *)
    step. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (rmrep_set_seq stj mX ns MRj NS) as MR1; unfold RCTX in MR1 end.
    rraw_store_finish0 (602800 + 912) [b8 ns] MUj WMj SOK.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    split; [exact MUj|]. split; [exact WMj|]. split; [assumption| exact MR1]. }
  (* [comment removed for export] *)
  step. step. if_cases K2; zify_cond K2; rewrite ?(wz_unsigned q), ?unsigned_lit in K2 by lia.
  - (* [comment removed for export] *)
    step. rewrite (wz_unsigned q) by lia.
    eapply evt_mono; [eapply (TL m st (q + 1)); [lia| exact MR| reflexivity| exact MI| exact MU| exact WM]|].
    intros ms' PO. rewrite (step_seq_eq st). fold q. replace (q =? 255) with false by (symmetry; apply Z.eqb_neq; lia). exact PO.
  - (* [comment removed for export] *)
    pose proof (rw_cells_of_u8arr (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ US) as USC. rewrite unmap_seqs_length in USC. clear US C6.
    pose proof (munch_refl [(602800 + 848, 602800 + 880)]%Z m) as MUz. pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WMz.
    step. fix_lit_store. step. fix_lit_store. step. fix_lit_store. step. fix_lit_store.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (UZ : u8arr (run_segments psegs rc_inp rc_sp rc_mb) mX 603648 (zeros 32));
    [ apply (u8arr_of_rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 603648 32);
      lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 603648 _ |- _ =>
        apply (rw_cells_congr (run_segments psegs rc_inp rc_sp rc_mb) mX 603648 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 32 (zeros 32)]); [reflexivity| reflexivity| cbn; split; [reflexivity| exact I]| exact H] end |] end.
    set (stz := upd_ctx (fun c => set_unmap_seq_map ∅ c) st).
    pose proof MR as (_ & (_ & _ & _ & _ & _ & C6) & _). unfold ctx_tail_cells, RCTX in C6.
    lazymatch goal with MUc : munch _ m ?mX, WMc : wmono (run_segments psegs rc_inp rc_sp rc_mb) m ?mX |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MRz : rmrep stz mX);
    [ eapply (rmrep_ctx_frameW st stz _ mX _ MR MUc WMc); try reflexivity;
      [ intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia]
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia]
      | left; unfold stz; rewrite unmap_seqs_empty; unfold RCTX; exact UZ
      | right; split; [reflexivity| intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia]
      | right; split; [| intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia];
        unfold ctx_tail_cells, brk_word, ctx, stz; cbn [s_ctx upd_ctx c_seq c_brk set_unmap_seq_map]; reflexivity ]
    | clear MUc WMc ] end.
    (* [comment removed for export] *)
    step. step.
    lazymatch goal with MUc : munch _ m0 ?mX, WMc : wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 ?mX, MIc : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      eapply evt_mono; [eapply (TL mX stz 1); [lia| exact MRz| reflexivity| exact MIc| exact MUc| exact WMc]|] end.
    intros ms' PO. rewrite (step_seq_eq st). fold q. rewrite K2. cbn [Z.eqb Pos.eqb]. exact PO.
Qed.
(* [comment removed for export] *)
Lemma rmm_seq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> (forall i, 0 <= bounces st i < 256) -> (forall i, 0 <= unmap_seq st i < 256) ->
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (t0' t1' a3' a6' a7' : word) m',
      ms' = MS (mkR ra sp gp tp t0' t1' t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3' a4 (Z_to_bv 64 31) a6' a7' s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a6f4) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq (account_bounce sc st)) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a414) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until m. intros MR SEQ BR USR MI.
  eapply evt_cut; [eapply rbounce_walk; eassumption|].
  cbv beta. intros ms' (t0' & t1' & a3' & a5' & a7' & m' & -> & A3 & MU & WM & MI' & MR').
  assert (SEQ' : c_seq (ctx (account_bounce sc st)) = c_seq (ctx st)).
  { unfold account_bounce. destruct (sc_in_seq_range sc); [|reflexivity].
    destruct (negb _ && _); [|reflexivity]. destruct (_ <? 100); reflexivity. }
  rewrite <- SEQ'.
  eapply evt_mono; [eapply (rseq_walk _ _ _ _ t0' t1'); [exact MR'| rewrite SEQ'; exact SEQ| exact MI'| exact MU| exact WM]|].
  cbv beta. intros ms'' (a6'' & m'' & -> & MU'' & WM'' & MI'' & MR'').
  do 6 eexists. split; [reflexivity|]. subst a3'.
  repeat (split; [first [reflexivity| assumption]|]). exact MR''.
Qed.
End SEQ.
End CANSEC1.
End RASlot_W15.

Module RF_am_D.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. Import MM06.F_ntf_C. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM09. Import MM09. Import MM09.F_am_D.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM20.RF_ntf_C. Import PM15. Import PM15.RF_am_A.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac ctx_cells_cbn :=
  cbn [ctx set_head upd_ctx s_ctx set_free_meta_head set_avail_meta set_avail_meta_count c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
       c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma ram_deq : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (h nx pv : aptr),
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  c_free_meta_head (ctx st) = Some h -> meta_slot st h ->
  m_next (get_meta_rec st h) = Some nx -> m_prev (get_meta_rec st h) = Some pv ->
  meta_slot st nx -> meta_slot st pv -> (nx = h <-> pv = h) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m (dequeue LFree h st) (Z_to_bv 64 (conc st h)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19bb4) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until pv. intros MR MI FMH MSh HN HP MSn MSp SELF FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_slot_bounds st m h MR MSh) as (HB0 & HB1 & HB2 & _).
  pose proof (rmeta_slot_bounds st m nx MR MSn) as (NB0 & NB1 & NB2 & _).
  pose proof (rmeta_slot_bounds st m pv MR MSp) as (PB0 & PB1 & PB2 & _).
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite FMH in C1.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (conc st h, conc st h + 40); (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40); (602800, 602800 + 928)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM.
  (* [comment removed for export] *)
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  st1. st1.
  assert (CF : bv_eqb (Z_to_bv 64 (conc st h)) (Z_to_bv 64 0) = false) by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  (* [comment removed for export] *)
  rmeta_chunk MR MSh CH. rewrite HN, HP in CH. cbn [oconc] in CH.
  st1. clear CH.
  (* [comment removed for export] *)
  st1. if_cases K; zify_cond K.
  - (* [comment removed for export] *)
    assert (Enx : nx = h).
    { rewrite ?unsigned_lit in K by lia. exact (rconc_meta_inj st m h nx MR MSh MSn ltac:(first [exact K | symmetry; exact K])). }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(RCTX + 16, RCTX + 24)]%Z mX) as MUc; pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) mX) as WMc end.
    unfold RCTX in MUc.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MR1 : rmrep (set_head LFree None st) mX) end.
    { eapply (rmrep_ctx_frameW st _ _ _ _ MR MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. ctx_cells_cbn. unfold pw at 1. cbn [oconc]. unfold pw. unfold wz at 4.
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602800 _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia. }
    clear MUc WMc C1.
    st1.
    assert (EQ : dequeue LFree h st = upd_meta h clr_links (set_head LFree None st)).
    { rewrite dequeue_mid. unfold deq_mid. rewrite HN, <- Enx, optr_eqb_refl. reflexivity. }
    rewrite EQ.
    change (conc st h) with (conc (set_head LFree None st) h). change (Z_to_bv 64 602648) with (Z_to_bv 64 RSSP_GUARD).
    eapply evt_mono.
    { eapply (ram_tail sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc _ junk lo (set_head LFree None st) h);
        [exact MR1 | | apply meta_slot_same_areas with st; [reflexivity| exact MSh] | | | atop_facts; lia | lia].
      - lazymatch goal with H : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX |- _ => exact H end.
      - lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk (run_segments psegs rc_inp rc_sp rc_mb) ?mX lo _ |- _ => exact H end. }
    intros ms' RP. unfold ram_ret_post in RP |- *.
    destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
    do 15 eexists. split; [reflexivity|].
    split.
    { apply (rpres_except_of_munch_cov (ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
      - eapply rpres_except_trans; [exact MU|]. eapply rpres_except_mono; [exact PE'|]. intros a Ha. apply (proj1 (ram_fp_same st _ lo _ a eq_refl)). exact Ha.
      - cbn [ivs_covered]. repeat split; intros x Hx.
        + apply ram_fp_stack. lia.
        + eapply ram_fp_meta; [exact MR | exact MSh | lia].
        + eapply ram_fp_meta; [exact MR | exact MSp | lia].
        + eapply ram_fp_meta; [exact MR | exact MSn | lia].
        + apply ram_fp_ctx. unfold RCTX. lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
  - (* [comment removed for export] *)
    assert (NEn : nx <> h) by (intros ->; apply K; reflexivity).
    assert (NEp : pv <> h) by (intros E; apply NEn; apply (proj2 SELF); exact E).
    (* [comment removed for export] *)
    rmeta_chunk MR MSh CH. rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. clear CH.
    (* [comment removed for export] *)
    rmeta_open (conc st pv) MUp WMp.
    rmeta_chunk MR MSp CH.
    st1.
    rmeta_close2 MR MSp MUp WMp CH (put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) MR1 HP HN.
    set (st1 := put_meta pv (m_set_next (Some nx) (get_meta_rec st pv)) st) in MR1.
    assert (MSh1 : meta_slot st1 h) by (apply meta_slot_put_meta; exact MSh).
    assert (MSn1 : meta_slot st1 nx) by (apply meta_slot_put_meta; exact MSn).
    (* [comment removed for export] *)
    rmeta_chunk MR1 MSh1 CH. unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. st1. clear CH.
    (* [comment removed for export] *)
    rmeta_open (conc st nx) MUn WMn.
    rmeta_chunk MR1 MSn1 CH.
    st1.
    rmeta_close2 MR1 MSn1 MUn WMn CH (put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) MR2 HP HN.
    set (st2 := put_meta nx (m_set_prev (Some pv) (get_meta_rec st1 nx)) st1) in MR2.
    assert (MSh2 : meta_slot st2 h) by (apply meta_slot_put_meta; exact MSh1).
    (* [comment removed for export] *)
    st1. st1.
    rewrite bv_eqb_refl. cbn [negb]. cbv iota.
    (* [comment removed for export] *)
    rmeta_chunk MR2 MSh2 CH. unfold st2 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEn; symmetry; exact E).
    unfold st1 in CH. rewrite ?get_meta_rec_put_other in CH by (intros E; apply NEp; symmetry; exact E).
    rewrite HN, HP in CH. cbn [oconc] in CH.
    st1. clear CH.
    (* [comment removed for export] *)
    clear C1. pose proof MR2 as (_ & (C1 & _) & _). unfold rctx_head_cells, rsecw, RCTX in C1.
    replace (c_free_meta_head (ctx st2)) with (Some h) in C1 by (symmetry; exact FMH).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (munch_refl [(RCTX + 16, RCTX + 24)]%Z mX) as MUc; pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) mX) as WMc end.
    unfold RCTX in MUc.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MR3 : rmrep (set_head LFree (Some nx) st2) mX) end.
    { eapply (rmrep_ctx_frameW st2 _ _ _ _ MR2 MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. ctx_cells_cbn. unfold pw at 1. cbn [oconc]. change (conc (set_head LFree (Some nx) st2) nx) with (conc st nx).
        unfold pw. unfold wz at 4.
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602800 _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst. unfold RCTX. lia. }
    clear MUc WMc C1.
    (* [comment removed for export] *)
    st1.
    assert (EQ : dequeue LFree h st = upd_meta h clr_links (set_head LFree (Some nx) st2)).
    { rewrite dequeue_mid. unfold deq_mid. rewrite HN, HP. cbn [optr_eqb negb]. rewrite (aptr_eqb_neq nx h NEn). cbn [negb get_head].
      rewrite !upd_meta_put. fold st1. fold st2. rewrite ctx_put_meta. unfold st1. rewrite ctx_put_meta. rewrite FMH, optr_eqb_refl. reflexivity. }
    rewrite EQ.
    change (conc st h) with (conc (set_head LFree (Some nx) st2) h). change (Z_to_bv 64 602648) with (Z_to_bv 64 RSSP_GUARD).
    eapply evt_mono.
    { eapply (ram_tail sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc _ junk lo (set_head LFree (Some nx) st2) h);
        [exact MR3 | | apply meta_slot_same_areas with st; [reflexivity| exact MSh] | | | atop_facts; lia | lia].
      - lazymatch goal with H : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX |- _ => exact H end.
      - lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX (bv_unsigned sp + -64) _ |- _ => exact H end.
      - lazymatch goal with H : stk (run_segments psegs rc_inp rc_sp rc_mb) ?mX lo _ |- _ => exact H end. }
    intros ms' RP. unfold ram_ret_post in RP |- *.
    destruct RP as (v0 & v1 & v2 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & m' & -> & PE' & WM' & MI' & ST' & MR').
    do 15 eexists. split; [reflexivity|].
    split.
    { apply (rpres_except_of_munch_cov (ram_fp st lo (bv_unsigned sp))) in MU; [|exact WM|].
      - eapply rpres_except_trans; [exact MU|]. eapply rpres_except_mono; [exact PE'|]. intros a Ha. apply (proj1 (ram_fp_same st _ lo _ a eq_refl)). exact Ha.
      - cbn [ivs_covered]. repeat split; intros x Hx.
        + apply ram_fp_stack. lia.
        + eapply ram_fp_meta; [exact MR | exact MSh | lia].
        + eapply ram_fp_meta; [exact MR | exact MSp | lia].
        + eapply ram_fp_meta; [exact MR | exact MSn | lia].
        + apply ram_fp_ctx. unfold RCTX. lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|]. exact MR'.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ram_take_walk : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o s2o s3o s4o : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (q : aptr),
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) <> 0 -> 0 <= c_avail_meta_count (ctx st) < 2^64 ->
  c_avail_meta (ctx st) = Some q -> meta_slot st q ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m
               (am_took st q (c_avail_meta_count (ctx st) - 1)) (Z_to_bv 64 (conc st q)))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19bb4) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until q. intros MR MI FMH CNT CR AVM MSq FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_slot_bounds st m q MR MSq) as (QB0 & QB1 & QB2 & _).
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite FMH, AVM in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. atop_facts.
  (* [comment removed for export] *)
  st1. st1.
  rewrite bv_eqb_refl. cbv iota.
  st1. st1.
  assert (CF : bv_eqb (Z_to_bv 64 (c_avail_meta_count (ctx st))) (Z_to_bv 64 0) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; exact CNT).
  rewrite CF; clear CF.
  st1. st1. st1. rewrite ?(unsigned_lit (c_avail_meta_count (ctx st))) by lia.
  replace (c_avail_meta_count (ctx st) + -1) with (c_avail_meta_count (ctx st) - 1) by lia.
  change (Z_to_bv 64 602648) with (Z_to_bv 64 RSSP_GUARD). change (Z_to_bv 64 602792) with (Z_to_bv 64 RMLOCK).
  eapply (ram_b0 sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc m junk lo _ st q);
    [exact MR | exact MI | exact MSq | lia | exact FR | exact ST | atop_facts; lia | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ram_disp0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) = 0 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                                   s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19c08) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19bb4) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until st. intros MR FMH CNT.
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite FMH, CNT in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1. unfold RCTX, RMLOCK in *.
  st1. st1. rewrite bv_eqb_refl. cbv iota.
  st1. st1. rewrite bv_eqb_refl. cbv iota.
  apply evt_done. reflexivity.
Qed.
End CANSEC1.
End RF_am_D.

Module RF_am_E.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. Import MM07.F_am_K. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM10. Import MM10. Import MM10.F_am_E.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM15. Import PM15.RF_am_A.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rmemcpy_callZ3 : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D S n : Z) (src junk : list byte),
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m S src -> length src = Z.to_nat n ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m D [CB (Z.to_nat n) junk] ->
  0 <= D -> D + n <= 2^64 -> 0 <= S -> S + n <= 2^64 -> 0 < n ->
  (S + n <= D \/ D + n <= S) ->
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ munch [(D, D + n)]%Z m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m'
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' D [CB (Z.to_nat n) src])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x201b0) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until junk. intros SRC LEN DST D0 D1 S0 S1 N0 SEP MI.
  assert (ED : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (EN : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { eapply (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)); rewrite ?ED, ?ES, ?EN;
      [exact SRC | exact LEN | exact DST | exact SEP | exact MI]. }
  intros ms' P. unfold memcpy_post in P. rewrite !ED, !EN in P.
  destruct P as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & m' & -> & MU & WM & MI' & DST' & _).
  do 15 eexists. split; [reflexivity|]. auto.
Qed.

Lemma ru64s_read : forall m A ws (i : Z) w a,
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m A (u64s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 8 * i) ->
  ov_read_bytes (run_segments psegs rc_inp rc_sp rc_mb) m a 8 = Some (le8 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u64s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (8 * i)%Z with (Z.of_nat (8 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read (run_segments psegs rc_inp rc_sp rc_mb) m A (u64s ws) (8 * Z.to_nat i) 8 Hb).
  2:{ rewrite Eu, !length_app, length_le8, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le8; lia).
  rewrite length_le8, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma rrw_cells_app_split : forall m A cs1 cs2,
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A (cs1 ++ cs2) -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs1 /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 H. split; [eapply rw_cells_prefix; exact H|].
  destruct H as [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [_ B2]. rewrite cells_bytes_length in B2 by exact WF1.
  split; [split; [exact WF2 | exact B2] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.

Lemma rrw_cells_app_join : forall m A cs1 cs2,
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs1 -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[WF1 B1] W1] [[WF2 B2] W2]. split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact WF1. exact B2.
  - rewrite cells_size_app. destruct W1 as (H0 & H1 & X1). destruct W2 as (H2 & H3 & X2). split; [lia|]. split; [lia|].
    intros i Hi. destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))).
    + apply X1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply X2. lia.
Qed.

Definition ram_entry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s1x s4x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' junk,
    ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) s1x a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x19bb4) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m'
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (bv_unsigned sp + -64) (ram_frame junk s4 s3 s2 s1 s0 ra)
    /\ stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp + -64)
    /\ rmrep (am_init_st st) m'.

Lemma ram_entry : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate),
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> rauxv_ok m (bv_unsigned sp) ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x19b00) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until st. intros MR MI AUX ST LO LOLE INIT SEC0 SECR.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR as (WF & (C1 & _) & (_ & _ & PGS & G4 & G5) & _). unfold rctx_head_cells, rsecw in C1.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts. unfold wz in G4.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM. unfold RCTX in MU.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUh.
  destruct AUX as (av & vs & r & rnd & AVC & AVL & RND & AB & BAV & AVH & BR & RH & XR).
  Ltac skip_iter i key HB :=
    let RD := fresh "RD" in
    st1;
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ i (wz key) (wa (_ + 8 * i)) HB eq_refl ltac:(lia) eq_refl) as RD end;
    st1; try clear RD;
    st1; change (bv_eqb (wz key) (Z_to_bv 64 25)) with false; cbv iota;
    st1; change (negb (bv_eqb (wz key) (Z_to_bv 64 0))) with true; cbv iota;
    st1.
  (* The scan is the same for both kernels up to AT_EXECFN; a CONFIG_RSEQ
     kernel lays two more pairs before AT_NULL. *)
  destruct r.
  - try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
    pose proof sec_range as SECR'.
    unfold RAUXV_CELL in AVC.
    (* [comment removed for export] *)
    st1. carve_frame 64%nat ST. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. rewrite sx32_wz by lia. st1. st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) _ (bv_unsigned sp + -64) (CB 8 ?j :: _) |- _ => set (junk8 := j) in H; clearbody junk8 end.
    destruct INIT as [I0|I1].
    2:{ (* [comment removed for export] *)
        rewrite I1. change (negb (bv_eqb (wz 1) (Z_to_bv 64 0))) with true. cbv iota.
        st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
        apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FR|]. split; [exact ST|].
        unfold am_init_st. rewrite I1. cbn [Z.eqb Pos.eqb].
        eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]. intros l h [E|[]]; inversion E; subst; atop_facts; lia. }
    (* [comment removed for export] *)
    rewrite I0. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    skip_iter 0 33 AVL.
    skip_iter 2 40 AVL. skip_iter 4 41 AVL. skip_iter 6 42 AVL. skip_iter 8 43 AVL.
    skip_iter 10 44 AVL. skip_iter 12 45 AVL. skip_iter 14 46 AVL. skip_iter 16 47 AVL.
    skip_iter 18 51 AVL. skip_iter 20 16 AVL. skip_iter 22 6 AVL. skip_iter 24 17 AVL.
    skip_iter 26 3 AVL. skip_iter 28 4 AVL. skip_iter 30 5 AVL. skip_iter 32 7 AVL.
    skip_iter 34 8 AVL. skip_iter 36 9 AVL. skip_iter 38 11 AVL. skip_iter 40 12 AVL.
    skip_iter 42 13 AVL. skip_iter 44 14 AVL. skip_iter 46 23 AVL.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 48 (wz 25) (wa (_ + 8 * 48)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 25) (Z_to_bv 64 25)) with true. cbv iota.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 49 (wz rnd) (wa (_ + 8 * 49)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD. st1. st1. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?rest) =>
        destruct (rrw_cells_app_split mX _ [c1] rest FR) as [FRm FRc];
        cbn [cells_size csize Nat.add] in FRc;
        replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) in FRc by lia;
        apply (rw_cells_merge (run_segments psegs rc_inp rc_sp rc_mb) mX _ [] [c1] []) in FRm; cbn [cells_size csize Nat.add cells_bytes cbytes app] in FRm;
        rewrite app_nil_r in FRm; clear FR
      end end.
    (* [comment removed for export] *)
    st1.
    call rmemcpy_callZ3.
    1:{ exact RND. } 1:{ reflexivity. } 1:{ exact FRm. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ lazymatch goal with H : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX |- mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX => exact H end. }
    lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX (bv_unsigned sp + -64) [CB _ (le8 (wz SECRET))] |- _ => rename H into DST end.
    (* [comment removed for export] *)
    st1. st1.
    (* [comment removed for export] *)
    (* AT_EXECFN and the CONFIG_RSEQ pair follow AT_RANDOM. *)
    skip_iter 50 31 AVL. skip_iter 52 27 AVL. skip_iter 54 28 AVL.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 56 (wz 0) (wa (_ + 8 * 56)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (* [comment removed for export] *)
    lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : rmrep st mX) by (eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]]; inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(RCTX, RCTX + 16)]%Z mX) as MUc; pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) mX) as WMc end.
    clear MUh. unfold RCTX in MUc.
    (* [comment removed for export] *)
    st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : rmrep stI mX) end.
    { eapply (rmrep_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602800 _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia. }
    clear MUc WMc MRX.
    (* [comment removed for export] *)
    st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -56) ?csc |- _ =>
        pose proof (rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge (run_segments psegs rc_inp rc_sp rc_mb) mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in J2; rewrite app_nil_r in J2 end
      end end.
    apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
  - try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
    pose proof sec_range as SECR'.
    unfold RAUXV_CELL in AVC.
    (* [comment removed for export] *)
    st1. carve_frame 64%nat ST. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. rewrite sx32_wz by lia. st1. st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) _ (bv_unsigned sp + -64) (CB 8 ?j :: _) |- _ => set (junk8 := j) in H; clearbody junk8 end.
    destruct INIT as [I0|I1].
    2:{ (* [comment removed for export] *)
        rewrite I1. change (negb (bv_eqb (wz 1) (Z_to_bv 64 0))) with true. cbv iota.
        st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
        apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FR|]. split; [exact ST|].
        unfold am_init_st. rewrite I1. cbn [Z.eqb Pos.eqb].
        eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]. intros l h [E|[]]; inversion E; subst; atop_facts; lia. }
    (* [comment removed for export] *)
    rewrite I0. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    skip_iter 0 33 AVL.
    skip_iter 2 40 AVL. skip_iter 4 41 AVL. skip_iter 6 42 AVL. skip_iter 8 43 AVL.
    skip_iter 10 44 AVL. skip_iter 12 45 AVL. skip_iter 14 46 AVL. skip_iter 16 47 AVL.
    skip_iter 18 51 AVL. skip_iter 20 16 AVL. skip_iter 22 6 AVL. skip_iter 24 17 AVL.
    skip_iter 26 3 AVL. skip_iter 28 4 AVL. skip_iter 30 5 AVL. skip_iter 32 7 AVL.
    skip_iter 34 8 AVL. skip_iter 36 9 AVL. skip_iter 38 11 AVL. skip_iter 40 12 AVL.
    skip_iter 42 13 AVL. skip_iter 44 14 AVL. skip_iter 46 23 AVL.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 48 (wz 25) (wa (_ + 8 * 48)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 25) (Z_to_bv 64 25)) with true. cbv iota.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 49 (wz rnd) (wa (_ + 8 * 49)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD. st1. st1. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?rest) =>
        destruct (rrw_cells_app_split mX _ [c1] rest FR) as [FRm FRc];
        cbn [cells_size csize Nat.add] in FRc;
        replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) in FRc by lia;
        apply (rw_cells_merge (run_segments psegs rc_inp rc_sp rc_mb) mX _ [] [c1] []) in FRm; cbn [cells_size csize Nat.add cells_bytes cbytes app] in FRm;
        rewrite app_nil_r in FRm; clear FR
      end end.
    (* [comment removed for export] *)
    st1.
    call rmemcpy_callZ3.
    1:{ exact RND. } 1:{ reflexivity. } 1:{ exact FRm. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ lazymatch goal with H : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX |- mem_inv (run_segments psegs rc_inp rc_sp rc_mb) ?mX => exact H end. }
    lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX (bv_unsigned sp + -64) [CB _ (le8 (wz SECRET))] |- _ => rename H into DST end.
    (* [comment removed for export] *)
    st1. st1.
    (* [comment removed for export] *)
    (* AT_EXECFN follows AT_RANDOM; this kernel lays no CONFIG_RSEQ pair. *)
    skip_iter 50 31 AVL.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 52 (wz 0) (wa (_ + 8 * 52)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (* [comment removed for export] *)
    lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : rmrep st mX) by (eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]]; inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(RCTX, RCTX + 16)]%Z mX) as MUc; pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) mX) as WMc end.
    clear MUh. unfold RCTX in MUc.
    (* [comment removed for export] *)
    st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : rmrep stI mX) end.
    { eapply (rmrep_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602800 _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia. }
    clear MUc WMc MRX.
    (* [comment removed for export] *)
    st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (bv_unsigned sp + -56) ?csc |- _ =>
        pose proof (rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge (run_segments psegs rc_inp rc_sp rc_mb) mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in J2; rewrite app_nil_r in J2 end
      end end.
    apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
Qed.
End CANSEC1.
End RF_am_E.
