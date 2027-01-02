(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require F_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocNat.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_AS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_I.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM05.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM03.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM18.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM20.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RASlot_W2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RASlot_W4.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM10.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM13 () := KReplay.lz_vm "#%@+I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t6u!t1&:!s,%Tree3memC:!uGuUnpW7PlainS8:R!t>%Rep5rmrepI!w,+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yH>Z01C!w]~loc5c_seq!t3~lloc3ctx!ux>t!ux@2I!sD?0!u1~lloc7bounces!t5~lloc9unmap!wQz3Lib3Mem7mem_inv!#3A:?!s<23Run<run_segments!|`~!|`$4PImg5psegsC8!#3+tRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!y>z5Frame:munch_reflC=!xb~!xb$M13:RASlot_W157CANSEC13SEQ5rseqW!u`~me5!u`$!vk~me:wmono!vk%!uA~e5!t6$!#9{19Datatypes6option00!#:E72eq!#6J~!s>$>account_!#6R$C!#B'?7Z_to_bv!#9-;3b2z!u#~lloc;is!tz%ingC!vT78eq_ind_rK!w<;4list!#:b-!sF3prod!#Dd-!sF81!u|=add!tKB1!z4z4Exec3evtI!#9FI>Riscv!sE+=machine_!#DG%!zV:x!zVx3Lib6MState2MS!}N~me3mkR!#<$u!zb&4MM159!#E`'2wzK!~`C2!#HQvCommon8PropExec7seg_ro!#HS~ainS8<!#HS%Kit_B>rmrep_seq_read!#B%}2waK!#6E:1I!}FA0C!|>Zov!uM$_bytes!xT<3nat!#PR-!sE71!y:D1!zp~!zp2b8!#7m~loc?sc_in!y,%ange!wf=bool00C!sF<andb!sD=negb!#7O<eq!sC>su!sC>ltb!v@~lloc:se!#=++!{=66!#;-$!#9?zStep<evt_step_genK!#Y^C1!#>|@D!#>|%_obligation_1K!#Y%?5Instr5instr06!sRHmsize!|[>!yf%2!#ZIH9bv!#Oi$t!#4f}3zxbK!t]H4tree02!sSO1!#5/Y:fetch_word!shZ8is_ecallI!xQM0!w]BDecodeC:d!s-$_any!#;}~!#;}%6v_addi!{CA9bv_signed!#BXY>!#BX&result00!vUA3Sem4core!sO=!#:YBaccess_report00K!u-i1K!t]h!~wB!uu,1!~$I4zext!x1A:bv_extrac!#^;>N!|aM6BvBase@le!#>]$_to!|_&!tU?6b!z-$I!#>k?!#@>[memory_!w3%!skZ@range_meets_vvar!yQj3!snj2!#7S}Azext!y='!xE$!x<A;bv_un!~x%!#=A~D!t3'_!#<T&add!|%Jsext!#6F~!#6F%9b_add!t;z!#R['8evt_done!#J&9x!#>Z3!#m&,!#H0~!#H006zxb_b8I4!#E7%9micromega:ZM!s1';!#EL$!tV$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula0!tZ7=Ring!t]+7!sQ'0C!su;5eKin!#4j<4uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Oo<!v>%!t8J5!wL<8B!uN&C!yu@CZ!sT$Checker_sound!#G^A1!sxA=!sx0C!zQ<4f!#L$x!#X@3!#CA$w!#7J@8bv_swr!#}&>1Z!#}tB3Sem5alu32!#KmGaluop!#@KB!sz$low3!#[d~!#[d'w!vJ&!#7Cx8StepFast;sf_!#Pf&!#OdM;!tf~!tf$8sf_congT!wZE2w!#d,~ate6w0_lit!z0I64!y4~!y4'8alu!y6$!wyN8!sRN5!sRG;branch_cond05!#@lH6bv_ltu!yT~!yT01!t7~!t7$<sf_!u}&pc!#]6;4la!#[a{7ZBridgeA!#EI'lit_!t?$!t];6ltb_lt!sF<;lt_ge_cases!#n18or!$1#=3leb!#^b;sym!tf>eb_gt!#C|~M08<!#j,+A3=swrap32_small!th<>pow_pos_nonneg!uq=pow!vP84True!vR>:pow!t'&!#@@D6!sIE7!sIE3!u<=opp!{2=ones!x1=modulo!sF<9land_ones!#Gf?!#wt<9mod!ws&!sg59SatDivModCZ_mod!vp&!vw=!#Ez23!|BAge!tC+4Bool!s'$<andb_false_r!#6bM3!#4J~Fast7sf_btgt!}B89F!u#$i!#3,=7div_mod!sf83no!#3G<3mu!|Z=3di!$$A<=mod!|w$bou!ti>!sM$neg!sM25!xC$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Gx?!#Oi/3!#J7C5Psatz!}f8!sO82!sOK4!~=>3Pol!#K{7!u>;!tDL5!sOK7!tLN1!~g@3!}kF7!teD3Op2!#PcF5!#7b75!|9$!#uK3!sC&proj2!#3==eb_le!#DA~!#DA%5!#\R$!#]k}F!#]k6_r!#L{~!#L{&!#Fm%!#6\M:!$&5~!$&53B!$&5$!$FH%_read!z+E4C3!#Rf$7tactics<f_equal_help!$Mr~!$Mr1;rregions_wf!tE~!tE39!vS%ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!#4D~8rw_cel!x:~!x:54RCTX!t>~!t>3?rctx_head!ua&!vny3Arr6u64arr!#k@~!#k@/7actives!#lY~!#lY0usage!va~r5u8!v`~!v`4:!$X#'!vc~!vc28!#;0%!t@~!t@2>ctx_tail!{h~!{h%:!x,$!$@m$!uT~M13;!s2%!$B7$!x4,_nth!#]N~!#]N&load_goal!t;~!t;$?sf_install!tC$!#RW~!#RW&!$Uby!#o95sltiu!#m|M5!te~!te'9alu!tg%!t;~!t;'6v_xori!#[x<lxor!$W1Abv_!#rQ$!veL6!uP~!uP'8alu!uRA8ltb_spec!#|S;8BoolSpec!#a4=8le!sl%!#6M~!#6M/;wz!$//'!#lZS1!#lZL!$Ha>6eqb_eq!#\n<eqb_n!$kvw!#SC5sub!z<N2!#RT~!#RT-!teJ!wf03!#qBN!#=Y~MM059!$hF'@!#n^,!#f@$!#=[|>!#=[$store_ok!zB=of_nat!#gr5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!$dH8!t_%fl!siEapp!$SZ;6length!#@y~!#@y1?!#Dk&_!tI&!zl:!$KXB!xK+!sfY<write_to_mem!$D3Q=Z_to_!$D8&!{-{Mem3le1!#SD~>!vc%!$FO$1'!#Bx~Fast=sf!}J&goal!#`]M7!th~!th$@!#Ez,!tp$C;!t?t!$w<38=!#a{,A3@!$e3&!$[p'!}K~M14!#{P,B37le1_li!$CTz!$ko$;!${<$!}0$!#4eA7!#6r%!#6EBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!us~me6insid!unC8or!#96$!#o`E6!ws~me;!$|D$!ws%!#59|=!%/Z%!},&!t7y!$70%<!$/K-!#`O~!#`O16RMLOCK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RASlot_W15.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. Import MM08.F_malloc_bigw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM05. Import MM05. Import MM05.ASlot_W15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. Import PM18. Import PM18.RMallocKit_A3. Import PM20. Import PM20.RF_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RASlot_W4.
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
              F (Z_to_bv 64 0x1a74c) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (account_bounce sc st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a498) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM13 ()) [] "#4S;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg002;Q!tn$2gS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@g003LS1Ag0054g006]S1Bp,4RCa1p,2rcf1f0O4g008NS1Cg008iS1Dg009ES1Eg009cS1Fg00;HS1Gf2!tF%HO2g00<kS1IQ1Hg00=GS1J!vR'!v/$KO1S1LO1S1MO2!sU$=eS1NQ1CQ1DQ!t%$>CS1Of4f0O2S1PO2Q1IQ1PQ!sW%i201ipB1120Q!s]1?jS1Qf5!s]%R!s]&R!s]&!sX%g00ASS1Sg00C6g00Cog00EZ!uo&O1g00G;!s4/H[!s4+O4S1Tf4!u%$J;g00KcS1Uf5!s7$MeS1VQ1Uf5f5O3g00OHQ1Tf6!sC$Q0S1W!s5$f6O3Q1A!x+%RSS1X!wb'!yR$YO1S1ZO1pB1!zB$[!xg7!wm17f6O4S1\g00S5S1]Q1Af8g00SOS1^p,2scfAO2S1_O3S1`Q1SQ1Tf8O2S1aQ1]Q1:f6g00U=S1bQ19g00UcS1cg00V@S1d!sg%CO2O1O2O3S1eg00WkS1f!tY$bQ19Q1cQ!sO'D!sO%!sB$Vg00XIS1gg00XiS1h!wt$NO2S1ig00YIS1j!s9%g00YiS1kQ!y@,!s%%;Q!{<&!s2A!}2$lO1S1mO1S1nO1!zK%o!s/%!s5'p!s51q!t=7!s+/!|Y&rO1S1sO1S1tO1S1u!sj/vO2S1wQ1kQ!su&;!su4!t}+!su&xO1S1y!s2%z!sn'{!s,%|O2S1}!}+$ZFS1~Q1iO1S20O3S21fDf;O3Q!y_%Ef<!y|$ZfS22Q1Tg00\FS23g00]MS24!yB&!s/K[!s%$CQ1]Q23!y#$]gS25g00_HS26fmflfkfjf5f4fg!xe%!x_$O2S27fffefdfcf3faf2g00`iS28Q1FQ1GfN!uY&29f1f]f\f[fZ!yN'J!vK4!wi12:O2S2;fYfXfWfVfUfTfSfRfQOOfP!sk4!y'2!s8+!s2%t!sx%<!t/1=O1S2>!s6,?O2S2@fOg00bUS2AQ1:O1S2Bf0g00c7Q1TO1S2CO7O3S2D!vP&1:f3!{q5N!{q%S2EO3S2F!sR$VQ21fMf0O3!s5$!x8$!s5,!}P$0O2S2G!~C2Q!~$'NO2f0O4O2O2S2HO2!#5f$12m'pB0121O2i223a7!s5%!sC$33a5!s5%3O2i243a3!s5%4O2i253t1!s5%5O2i263t0!s5%6O2i273ms!s5%7Q25Q26!xY+<f;f`Q27f_f^!xE$2fZf9f8f7!wn'Q2;fRfQfPfOfNfMfLfKfJOOfI!xl6!wI/IO2S2JfHQ2Bf=Q!w2%!#5e$!s+%i283a3v!td$8!vq&Cf:O3S2K!vq&!|7$S2Lg00dbS2M!#6-/=f<g00f^S2N!}n-2Q!}:&2OO2S2PO1S2Qf5g00h<S2R!|6$QO2S2SO7!xb$Xg00hVS2TQ1ZO1S2UO1S2Vg00i6S2!tT$<Q2Qg00j;S2Xg00jZS2YO1!~;$k9S2ZQ2UQ1gQ1Zg00k[S2[!|@&=!v$%Q1~!t%&\O3O2O3Q!tU%!v\%2PO2O2!z<%!vo'kQ2:!|c4!#3i&2]O1S2^O1S2_!yU%`Q2QO3S2aeS2bQ2aQ!#7z$2Q!sy$]Q2VQ!u?%?f0Q2XQ!u4%Q!u/-Q!u&+@!t2%cO1Q!t}'i291b!wl$9f1Q2`f0O6!s}0>Q2`!s~C?!s~%d!s~-!tu$A!{x+!yE$e!s8$]Q1N!s^&0!v`%!s2$J!sj%fO3i2:3stX!tc$:g00mGS2g!#4v$1g00o6S2hQ2h!sp/!s5$Af0!s-%g00oVS2ig0104S2jg010RS2kQ1QfKg010oS2l!sw$!wN$xO1S2mO2S2nO2S2oQ1EO2O1g011LS2pQ2l!tq&K!tq%qQ2oO2!x1'<O1S2rO1S2s!xZ$!tP$Q2p!zt$OfKQ!s|%t!sV$3!#3r$u!#5f02Q1!sg$vO1S2w!t3%!tc$yO2S2zg011iS2{Q2nQ2ufKO3Q!s3%!sk&!#6;$m!yX'|O1S2}fKO3n010!s#$20000fK!s6-1!s65!wR$2qO3f0Q2iQ2jQ!vP%J!u8&~!v6&Q!v1%2fQ2~O2Q!um,!wY?!v/,L!su$!v+-30Q2yO2!uJ&30fL!uW+2}fL!u=4L!u,6!wf%L!uw$31!u9%z!tb?!v^%!t_$M!uV%3!tb-fM!tQ/M!tQ3!tA-M!tA%3!tA%RQ1NQ3!uK$4Q34n0112901!s\%pB2129!sK&2qO2!sE-1!sE3f!sE:!uC0e!tW-I!tW%5O3ef@f7!}{%1NQ2cQ35O3g013SS36!}2,A!sW%7!s8$!~N-A!~N0S38!~Q2f0!#3D/;1z!}_$;f1Q2f!#3D3@!#3D?2f!sr-g013oS39Q1TQ23Q!#ASb!#;P%qfpfofnf5f4fkQ27fjfifhfgf3fef2Q!#A7'R!|M&3:f1faf`f_f^Q2;!#AB&!#@k+OOfTQ2@fSQ2Bf0!#;@%S3;!#?L?R!#Hh'3<!#?I+Q!#?I0!s5+!#??<R!#??,3=!#??$!#?9&!#?2&!#?'&!#>|&!#>u&!#>n&!#>g&6!v%+@f?fdQ27fcfbfaf`!u65K!#A\%3>f^f=f<f;!v1'Q2;!#Cy-!#?-$O!|d$JfLQ2BfAQ2Cg015XS3?Q1?!#HN&!#HQ-!s%5!#DQ7!s/$2^O!#DH+3@!s3,!s9'A!s95Bg016;S3CQ1?Q3B!wO%Dg016nS3Eg017ZS3Fg018FS3GQ3?Q1=!tv$6O1S3HQ3C!s7&!t'$!sd$I!sL-!to%<!t:%JO1S3K!sY-@!sY%!sV$1Q2vO1S3LQ2_Q3CQ!s/$!sw%MO5S3N!sv$4O1S3OQ25g018fS3P!sq$:Q3Ig019VS3Q!|K$qO1S3RO1S3Sg01;5S3T!sL$!s+?g01;b!#GU$3UQ2ZQ1:fNO2S3VQ3UO4S3W!s;&=O2S3X!s;$!s8&dO2S3Y!ss'!sc'VO2S3Z!sc&[!sS+hO2S3\!tN1!sY'YO2S3]!sY&^!s;&aO2S3_!sQ3RO2S3`!sQ&aO4S3b!t1+jO2S3c!u_7!sd';O2!u7/cO2S3d!sK3TO2S3e!t1&f!sS+@O2S3g!s~9WO2S3h!sY&i!s;%Q3>O2!sO3PO2S3j!sO&kO4O4O4S3lQ2B!wl=!sb'<!u3&S3m!t0&27O2S3n!sO3UO2S3o!sR&p!u7+gO2S3q!t&9XO2S3r!sY&s!s;&`O2S3t!sQ3QO2S3u!sQ&vO4S3w!t1+iO2S3x!u;?ZO2S3y!sd&z!s;&bO2S3{!sQ3SO2S3|!sQ&}O4S3~!s@&?O2S40!t/8Q2!xR'S41!sU&^O2S4!wQ4OO2S43!sQ&4O4S45O4S46!w[$5fMQ2@!#4]+O7S47Q2RQ1XQ1@O1S48!sm$@Q3DO2S49O2S4:Q1]Q48g01<OS4;Q1TQ2JO2Q49O3dQ2RQ2hQ3GO2S4<Q1]Q2hg01=QS4=Q3DO1Q3GO3dS4>!t5'hg01>QS4?!#Ys$4!tE$AQ2ZQ4@Q1jQ!s?$Q3NQ3OO4O2S4B!#Jw$4Ag01?=S4C!s~%4B!s~$D!#JF$g01?nS4EQ2;g01AXS4FQ3LQ3MO2S4!tk$HQ1:Q1]g01B@S4IQ23O1Q4I!t_%CHS4JQ1[O2S4KQ!sD,g01D1S4LQ4KO1S4MQ4I!s1&NQ1XQ2U!s7$MO1S4O!#>H%B!#Ke-S4Pg01E8S4QQ4Mg01F@S4RQ4K!u`$JQ1[g01GGS4SQ!#5T0H0S4TQ1YQ19g01H[S4U!s1%IDS4VQ1Yg01IbS4Wf0O1O4O3S4X!|z=!s+%kQ40!#3--fO2S4YQ3sO4Q!#3g2!ye'!v0$!#5M%4[Q3dQ3fO4S4\O4S4]!sK&lO2S4^!|-9!#6Z%S4_!sS&eO2S4`Q!#6B,BO2S4a!sY'!#6#%!#=24M!#=2%4bO2Q3aO4S4cO!{H$d!#3oG>O2S4!#5W%4fQ3nQ3iO4Q3xQ3~!tZ+kO2S4g!sm?\O2S4!#5k%4iQ3YQ3pO4S4j!sF&AO2S4k!s\&41Q3tQ3v!tv%l!};%S4mfOg01JbS4nQ19Q2J!ud&3!}t$oO3fNQ2BO5fCO4Q1gQ1h!{I%KGS4pO2S4qQ1j!t-$pf1!#EM,1~g01KfS4rO1O3S4sO3!#Ky$4Og01LkS4tQ1T!z_-3g01N3S4u!{'&vg01O;S4w!s6&x!#J/0S4yi2<1xi2=2bsn10112<00021112=01Q4QQ4KQ!|>$Q4Kf0f1i2>1ai2?<access_valuei2@?!s6%ed_range!ss&>00012012?12@O2S4zQ4w!}$&{Q4u!s1&|i2A1ri2B6report!sc%A00031112B0000Q1h!|p%!~,'f0Q4QQ23Q25!s?$>f1f4i2C1ci2D6c_regsi2E7c_f!s1%F4c_pci2G6c_fcsri2H!sM$svn0112C00015012D12E12F12G12H!t%+3!sKC:f1f2!sKC@f1f1!sKCX!#@w$4}f1f0!sS>!#I=&2i2I6resultn200112I!w>$112C121S4~Q4w!#5Y%u!s-$!w#2I!w#$!vl+!#4i,Q!#C:$31O1O1!}J=!|'%4Q!}F&Q4`!}C1!}93m!|v'Q!|i+!#=f&!#3/4L!#3/%50O2!}2&O4S51!#3+84_!~i$[O4Q3\Q3b!#5c-4\Q!#AR'!#<f'_O2S52Q3kO4S53O4S5!t/&5O5fNQ2@fMQ2BfB!w2&S56O3!#\g$Q!#ne/kQ2:Q4GO2O2S57!s?$]!#9q,Q!#:#/Q4MQ!#9j+OQ4P!|z$MQ!#9D0Q4SQ4mfOQ2@!#3I,S58Q!~j&4y!}l7zQ4{Q4|!|U8!x{J!u\12VQ!#Ra-3RQ2\O3S59O2Q2V!u_N!}k%!u^+58Q1gQ!#5U,!#l&6!#Ms-!#Mm-!#q6'S5:!#MN/5;!s/$2S5<!#6K/Q!#6F$!#6C+Q4tQ1TQ!sM-3Q4vQ!#5}2!w%~i2J1o!w-$J!yd&3S!yQ3!}M6f0Q!z]:!x#/2R!sk247O2O2Q!#?p&Q4U!s+$VQ1YQ4WQ59!#?b$g01PCS5=Q3RO1O6Q38!#Xn$!{N&g01R0S5>Q19Q2;O2S5?!{^+@g01RZS5A!{s'S5BO6Q!#;^%;g01TKS5CQ3LQ19Q3MO3O3S5Dg01U6S5EQ2;!#Cm%3S5FO6!#g[&8!#PD$5G!s4$2!#Yam!#5%@3[!#3'%!uS$H!#53%!#AQ'UQ4!#I<%5I!#?Y'pO2S5J!sm1UQ3_!sO&KQ3xQ3zO4S5L!sZ+rO2S5M!tO7!#@5&1!#JN&5NQ4gQ4i!sb+5O2S5O!s\35!sU'P!sM&3O2S5QQ3s!#6>$!#BAF!#\T+S!|j&!#QN%!#O34]O2S5R!tA&S!tj+oO2S5T!v&4t!sO&UQ3\Q3^O4S5V!sZ+qO2S5W!te93{!s`&XQ3cQ4[O4S5Y!s^&4O2S5Z!sR&41Q4YQ3i!uc%O4fUQ2@fT!#^:-!#^7?S!#^7&!#^4%1gQ1iQ!$#8&!#4N92Q!#470O1O1!#[}%!#4A%4Q20O3S5[fR!#_&0R!#_&DS!#_&+!#_#`!{['!#<0:!xI20O2S5\!w>&]!#<K6!#;w$!#4;4!#46%g01VcS5^!}l~!}l2pQ!}b+gQ!zM$5TQ!yy$!yo25N!y^'Q!|Q+5IQ5Q!yQ+!|6H3:!|$-!}Q-nO2S5!#[c&5PQ3q!}6$S5`O4Q!#3&'5LQ!zv0!#Mc$S5a!zy&!#f54Q1CQ!#eg'5[!#eX%!#e/b!vu+!#[/GQ5G!~m/pO4!uU$w!#C|$!#WG$!#WE45bg01XHS5cQ!xs^!xqFf!wI&CO2S5d!tv&c!wc%5_Q!wH1!uV24k!{T&e!#7R&!ss&FO2S5f!w}'S!v#&!#3C3Q!#F/&gO2!x:$!#6oTQ!#6o34!#Sg+mO2S5h!tU'I!#5@&S5!s'$jQ!#6p'5V!sX&EO2S5!#Q{-!#RD%5!#Qy$4fSQ2@fRQ2BfG!wo$!w$H!|s'!vvB5N!ve+!|s,S!|s$!v:4!u425ZQ!tq6!#7h65g!#7R'5[fP!#6\0P!#6\DQ!#6\`f@Q!{9K!{0S}Q4a!w-&x!#4Y%hQ5!w6$T!sV7UQ3g!z~&m!#<N&Q!xk,i!zt;P!zt'nO2!y4$!ztUP!#>e4z!#Ag-5S!#54+oO4S5pQ!#5u+`!zj&DO2S5!#g#&41!#]:'5r!xw&RQ2@fQQ2BfF!zjK}!zj,!vbA5N!vQ85Q!v06!u425ZQ!tq6!zj8n!zj/O!zj1O!zjEP!zjYf?!zbC!zYSa!#6%&!vS$!xY&5o!~i%!sV6U!#c8&S5s!#;S&Q!xZ,[!zY;O!zY'tO2!x{$!zYUO!zY%S5u!z\/^!#>a$4j!y$%!x:&iQ5!#p}&41Q3{Q3}!tA%S5vO4fQQ2@fPQ2BfE!z>Ka!z>,!vGA5N!v685Q!um0!tU2!yz8tO3S5w!y},N!y}1N!y}EO!#}K,5x!z$GQ3>!yy:!ypSv!#4s&!v,$!wm8!v;&f!#;E&!w{,!#qh&Q2EO2!x'$S5y!yIM9!y8/!#jk%4\!#4v/oQ!#iW'41Q3_Q3!#C3%S5zO4fPQ2@fOQ2BfD!y8Kv!y8,!ugA5N!ug/!uN,!tG2!y&4Q2EQ2E!#4#-!$Ca$!$C-&!xH9f=!x?1!x6:!#kyHQ28Q33O1S5{!w%/!#a_14lO4S5|O4!#^5+fC!ve84]Q!#ne15N!#9W&Q4aQ!#mf$!v;$!su1!v;54bQ4b!v;/L!|=1L!|=EM!|=/}!vs7f;!vk$!vb:!#NMH!vb$1O1S5~!vb/!#NP7S60!#NS3Q25Q!s=0!v&550Q50!v&/K!v&1K!v&EL!v&-61!v&/fAg01XbS62!uv&5bQ5b!tM/3>Q3>O3S6!tP-JfAO3S64!tS,!s8&5!s8$SQ1TfAO2S66!t`;KO2S67fAO4S68O2S69O2S6:O2S6;O2Q2R!tZ%O2Q62Q63Q6;!$FO%3>!s:&4Q6:f6!s1$5Q69f5!s1$6Q68f8Q36Q1AfBQ1A!$XO20fBO4i2K1m!uw$Kf:Q67f9O!#}X$!s$6Q3Sg01Y=S6<Q2qQ1N!#re$ZmS6=O1Q2TQ6=O1g01[YS6>Q1Nf1O2S6?g01\7S6@Q1N!sE$\US6Ag01]9S6B!s;']dS6Cg01^CS6DQ6Dg01^cS6Eg01_CS6FQ!sQ&Q6CQ!sG$Q!sB%gS6G!sB:`KS6HQ1Ng01a6S6I!u$$EO2S6Jg01aYS6Kg01b@S6L!sA$3O2S6MO4g01bcS6NO7S6OQ!t,9Q!t$$Q6Mg01cCS6PQ!t-&MO2S6QO4Q6NO7O7S6RQ2AQ6DO1Q6RO8g01cj!sw,!t\$Sg01dLf0f!x\%hg01e>S6TO2S6UQ!$$x&e^f0f2O2Q6TO3dg01fJ!uG%f1O3O4S6Vi2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x1!xl$OS6W!su$!$aL%f0O2S6XQ1If0!$a?%S6Y!sE,!xH$ZQ1If1!sE+[!$P}'!sv$\f0Q31fIO2i2P7__arith!tI$PO2O6OBi2Q3RDS!s9$Qi2R3SQX!s3$R!s9'S1H!s1$!sJ+T3WM!$KN$Ti2U3MU!s3%Uf7f0O6!s2$Si2V3MI!s?%Vi2W2E!s2%Wi2X3MR!s3%Xi2Y3a7!$Rm$Yi2Z3a6!s3%Zi2[3a5!s3%[!s+$8i2\3t1!s9%\i2]3t0!s3%]i2^2m!sy%^!s+$:!|x$!$b^7\Q1`Q1aQ1eQ2KQ2L!#gVp26!$\Z%if5f4ffQ27!$Vr%bf3f`f2Q5{f1!$As&Q2;!$[c2fPOO!#:%>f3!#:$-21!#9q%!#9H8!#Ia:!s-&!#Z{/26!tw+;f:f_Q27!$Xk%[f9fYf8f7f6!tv'Q2;!$Xk2fIOOfHQ2JfGQ2Bf<!#`r'!$XK+!s+>12Y!s+$Z!s+$[!s+$8!s+$\!s+$]!s+$^!s+$:!$1z'fiQ27Q!$1r%?Q3L!$A|&!#ro-!s%/xO1S6]O1S6^O1S6_!#Il%6`!s/'aO1S6b!$?j%6bO2O3S6cO2S6dO2S6e!xl$!wN$0!#KN$g01hTS6fQ1?Q1kQ!#o]%7O2S6gg01i;S6h!tF&i!wi%S6j!#q9-1:Q6j!$X[1!su+6gQ6d!s]%Q6jO3e!sM&6e!s5&5C!sP$9g01iYg01jAS6kg01jmQ27O1Q!#pZ%?Q6cO3O3O3S6lg01kUQ27Q6cO2!$M$%:Q6lQ6jQ1:eO3g01m@S6m!{~q`!$_T%5f4fZQ27!$JZ'3fT!$K9$37O1f1!ym'Q2;!yp'fHfGfFfEfDOOfCQ2@fBQ!#kqJA!#kq2Uf@!#@?0@!#@?=_!#jrh6!$g+0Q27!$b<4!u]'Q2;fEfDfCfBfAf@f?f>f=OOf<!#{C6!$g]42Q2<O1S6n!{7%oO1S6!$hg%S6q!#Yx%1O2S6rf;Q2Bf9Q2CQ!$KJ5;!|X:!#o?6!s>%6a!t,+1S6s!s3,!s9't!s95uQ!$KE$6u!|z%vg01nl!$Jd+!}d%w!$JW+!sk$!$JW&!$K/$5O1!sF-s!sF&6cO3S6xQ3O!#MvD!$9e&!}A%!#G]$|!#H%+5!#fp%6yO4Q3h!#HH7fH!#w%&6zQ3jQ5eO4S6{O4Q3]!#I#=fJ!s]+|Q3`!tB-!#hd$S6}O4S6~Q3o!sf35f!sH%70Q3VQ5!#w`MfK!tC'71!#wT/5q!s=&2O4Q3Z!sc9!#lG&S73Q43Q5mO4S74O4Q3r!tB?I!s]+5Q3u!sD,!#cE%S76O4S77Q3e!sB&!$0Q'MO2S78Q4!#X1%O4!{r6;Q!{C079!{C,O7Q2RQ!$F&'6vO2S7:!$DU%8Q!$Ez$6rO2Q7:O3dQ!$Eo&Q4=Q6v!$Ej&!sj$!$EO3!yv$O4O2S7;!$EO&Q4C!s^%7;!#DR$oXS7<Q!#5v$!$'5+!wj;!ur%fQ!#vS%Q3eQ70!v|%77O4Q3y!sP071Q3|Q72O4S7=Q3ZQ74O4S7>!xxJL!w\+?Q3nQ!{H'!zw1!z=/41!z+/S7@O4f=Q79f<Q2Bf:!#79$2i2_1tpB012_!#9P$f0O5Q1fQ1Np,2scQ1N!#BWs!$]5%f5f4f[Q27!$]5'3fU!$]j-B!y<%f1!#7$&Q2;!#7'2fEOOfDQ2@fC!#9`KB!#9`4A!#9`0A!#RyDB!#}]hS7A!y{H!#e$-!#?\&f0Q6iO2S7B!#?`%!zE;!y{'!xr9!#@r$;!$0r%4Eg021AS7C!#C626^O1S7D!#BR%7DO2O3S7EO2S7F!%&k%!#BO-!sH$S7G!#Az&S7H!$;o0!s`$I!s^+Q4Ef0Q!sq$!s[,!$<I21E!sH$O2Q7H!#Bs%7GO2!sG,!#C^$7IO2S7J!sR&S7KQ5A!sb+!#B#&7K!t7$!#C1&4EQ7I!tN,eQ7Cg021fS7LO6g023KS7MQ6kQ7C!#C4&9Q7EO3O3S7Ng0243S7OQ7!v<%EO3!t7,NQ7G!#C8$Q!#C3$7A!x`Y!}I%!xc%PO2S7QO2S7RO2S7S!xl8S7T!xoBQ!$c\8!$cG:!s%:!y2%U!#>m'7V!#?$37W!s95X!#?;%7X!yc%Yg025_S7ZQ6k!#>v,sO1S7[!#>y+!sq$!#?A,E!sA-V!sA&7EO4S7\!#?<5!v1%!s2&=!#<++73!w:&7GO2S7]Q5m!#=@+7@O4S7^f=!#Cc6!#:x'pO1S7_O1S7`O1S7!#BE'S7bO2S7c!}-/!#;2/7YO2S7d!#;2179O2Q7d!#;227Y!#;2@!ul$!#;2$e!#;2-!s^$7eO3dQ!#;,R5sQ!yx+oQ73!#9k$6~O4S7fQ4!#?g07?Q3eQ6yO4S7g!#Be+6zQ5\Q5e!#A5G78!#;4%hQ3n!#<F9!x'/41!#@q&!#;4$iO4f>Q7cf=Q2Bf;!#;4%!#;/%!}G$f0O5!}E,!xI$!wg/Q!$l\;!s5;;!s24!s;-!${^$O1S7j!{g/k!{z3!s$3S7l!|2'l!|2%mg026KS7ng0277S7o!{l&!|/0k!|/0!#He-!tN$!$l>+!|j%p!#Ks3!s=$!#C/'S7rQ3CQ7pQ7r!tT%sO4S7t!|l&!v[$2!$Ws$27iS7uQ19Q7GQ7RO3S7v!#M#<!vF-!#Lw$!t@,w!s1,xO2S7y!#Dy5!|p/zO2S7{!$X#17|!}%=mO2S7}!}%3cO2Q7}!}%4m!}%Bt!}%+~!}%0mO1Q7~O3dg028VS80!}'<!|V/!|E27]!|E0!{C%f0!{B1i2`1y!{G$`!wR%Q7v!$H?%7cQ5!x+$19Q7sO3O3!s?,4o!$~]/101Q7|g02:?S81Q7vQ7bQ7xQ7zQ3O!xo$s!$}z%7x!#k6$1NQ7zO2O9O4Q7vQ2h!#em$f0O2S8!#m4$hQ7vf0O3S83Q2hQ83!#E%s!#^P&5f4!#^P03fY!#E%-F!yB$84O1f1!#^bE@!#^b$!#E+GF!#E+4E!#E+0E!#E+DF!$Ccr!s+;76!#7w+rQ6|O4Q4!z0'7hQ3oQ70!z-$!$nI+!#6f$!#K<$z!#7-/1Q7]Q72!#8#?kQ3nQ75O4Q4ZQ7gO4Q5R!sH1WQ3Z!#9Q'!t<&1Q3`Q6}!#P^'A!{A%f1Q7yQ!~L3f@Q2Bf>!ws&i2a1KpB112af1!zE+Q6T!%:B%NQ7D!#`]%NQ7D!#Dh&GO2S85O3S86dS87Q8!$Q3$NQ85Q!%,A%hQ2pf0!sW'RO2S88O2S89!t'$!#Gt$f1Q7D!%+}'hQ2pQ7DQ!sN%:!tS%!%-L$88!s}/!s[%2S8;!sr/0g02;lS8<Q7Q!#:0,!s%~!s%f!#f&&!s$~!s$2S8=O2S8>g02<JQ7QO1S8?!wH3>O2S8@!wH%!$O'%C!xD,1!wD%A!sF&If2f1O2S8B!%RI%8CQ1I!sL'D!s^,!sM&E!s^$S8F!sU'GQ8FQ1If3f!}r$1000g02>;S8H!sl'If1n20!{/'1!{0$000!xi$Ki2b1n!s1$bS8!#tp$NQ8C!{=$!{C%bS8Kf0!uQ%f1O3S8LQ1I!ua'g02>[!#JT$2mO2S8Mg02?@S8NQ1I!s>/OQ1DQ2m!s9$O2S8PO2S8QQ8NQ8OQ8P!u`'ig02?ZS8R!sR/SQ2p!#V'%!zZ+lO1S8TO1S8UO1S8VO2S8WO2Q3GO3f0Q8Og02@7S8XQ2hQ8SQ3G!wT38R!v@%!sY$!w<%2O2S8Y!ve%Q1If0f1O2!sU,!wK$!sU$!wE'ZQ8Y!sF,!wK$!sF-g02@S!t3%f0!wJ<`!s+$<!wB'!#o_$`!s+$<f0!u~'!sE$~Q!#}q-Q6?Q!#}]%Q6A!#{]8!#{t@Q!#{o'!wk%[!#{o%S8\!#{m'8\O8Q6SQ6V!#zg$!#z[$!#zR$!u0$O!ti$I!ty$O2!#yz$2m!zL'!#yu$f0!#9u$!w#$]!#yl%3!#yC$O4!v`&3GQ8S!#4f$!s4%!%?C$!y,$f0Q8WO2S8^!v~&0129Q4<Q8S!#ya$212Si2c2L7!sB$cf0O1Q8P!#5[%7Q!ts%!zu$<f0Q!~$%_!#:n%;f3Q7Pg02A!s-&BmS8`!#D8&!%WX$8a!#7v%IQ1EQ8aO2S8b!#|m$!s?-g02CUS8cQ!sU&S8d!v$-!ym$D!sf,eg02D2S8fg02DNS8g!s]%f1!uX$000i2d2Ha!tr$dQ8eQ8f!sf'!s}/12d!y5Z!$'N7Q!$&ED!yO,!#GT'2vO1S8h!vJ%iO2!ya+jO7S8k!$&U+F!zhTg02E2S8l!s1&US8m!tU$!tO$!vh%nQ11Q6^O1O3S8oO2Q6Kg02F8S8p!u$'!sT$6iO2O3S8q!tm&!u_A8qQ6PQ8o!$+n'!{qHCQ!$'0&8iO2S8rO2S8sQ1CQ1Dg02F[S8tQ8dO1Q1kf1!#Yd$8u!yX%8u!xI$!|L8p,2SCO2S8v!|O%i2e7__sat12!s7$ei2f!s7&!|i%fO2S8wO6!{_+Q7P!{`&xO2!#>^&<!{Y%G8!x:$8O1S8yO1O2S8z!|C+f0!|8'S8{f0g02GV!ss$!{O$8yO2S8|O2S8}g02H6!sA$y!zO3g02HYS8~!w4&!zY'!z$@JQ6K!xW'y!yk+!wK;!|''yO2S90f0!#3o&S91!u|,}!uq,}Q8{f0!uv%I7S92!u/$|g02IZ!s1%O2S93!~D'PO2!t0'!s?$4!s4'}O2S95!~E/S96Q8`!v;+97Q8bQ90!#3D&!se$8!sW19!~?&!~d%8y!~d,!~^%S9:!sH&94!~Y/S9;p-0Q!#8nt8[!wC$M!~$'9<!}{,!#3VNg02JKS9=!sB7f3O6S9>Q8jO7S9?!#3+^!yC&!~9Qm!s2$nQ19O3S9@!~G-!~ICi2g4__p!$6n$gS9A!wK'DQ2mf0O2S9BQ1Cf!#;X%8iO2O2!~c%Q1EQ1kf2!~Y%9C!~Y%9C!y-$!#8}0!~_%!s+$gS9Df!#96%!#AQ&9!s0%f6!~z%4!{W%!~l%!~a%i2h!~r&!sC%h!#g^$!{q$!{7$!#AX%W!#AX6A!#AR%D!#AR%9!#EN&9GQ1D!#AU0E!sR$S9H!sI'IQ9F!#F?+3!sg%J!#AU0Jo!#E|%9K!#AXDS9!$=o$NQ9I!#A[-S9M!#5x%Q8V!{nv!#4,$7DO2S9N!yL$!yy+!zm+!sfE8VO2S9O!|a0!#B8H!wq$B!#4&$8Vf1!#8k0Q!#B-?W!#B-9!#An$2!#B',g02KOS9PQ8SO1Q8W!#B5+!s+$a!s+/i2i2G!#BG$if0O!#J~-211000!s'$!sR$J!tA'!%b@&!y=&QeQ9Q!#rq'Q!#rl2E!#rd%1EO2O3S9RO2S9SO!#rd/7I!#rY'9T!sq&!#rN3!s[$!sP,!#rN59S!}P$9T!#rN&IO!#rN,7J!sG&S9U!#rC%!s6$!#q2&9U!t+$!#rC0!tC+eQ7CQ7LO6Q!#r949RO3O3S9VQ!#r4'!s9$!t$+V!uD%!#r4+!#]el!$??$hf5f4feQ27!#]t%af3f_f2Q5~f1!%Z4&Q2;!$??2fOOO!$O@>f3!$O?-1U!$O0%!$N_0!#\aRS9W!#\aA6z!#\a'4!%5~$Q!%Lu+}Q4ZQ7?O4S9XO4S9YQ!%Sr+!s+%pQ5RQ3WO4S9ZQ!%Ng+vQ7]Q6|!#\j?[Q3nQ44O4Q!%Si+aQ3yQ71O4S9[O4Q!%Rw+!s+%fQ4hQ7hO4S9\Q52!#\~,rQ75!#m|%9]O4fGQ7yfFQ!$['%!#mM/6oO1S9^O1S9_!#l4%9!%X=$9`Q!#u;-!#l&'7[!#u-7!|t$Q9RO4S9a!#u%5!vM/!v<2!#u%%IO2S9b!vG09]O4S9cfG!#jw6!#kD+9dO2S9e!uY,!#jf19`O2S9f!#jf2yO2Q9f!#jf29`!#jf@!uT$O4O2S9g!#jf-!s^$9g!#tiV75!z5+5!%>6$Q3dQ9\O4S9hQ4`!yA342!yA$S9i!yD05\!yD$!y|>iQ3n!{=+9XO4!wZ941Q3!zp,S9jO4fHQ9e!#h9$E!#tX09VQ7I!#tX,9WQ!wx$!wV/!#tX3!s%%!#}LE!s%+!%b3-!#_:19!#tQ3S9!#tA&9!#tA$9mg02KoS9n!#}#59k!#sv0;Q2r!sl%oQ1JQ2]O1S9pQ3CQ9oQ9p!sw%qO2S9r!{O&!ug$2J!z?=mO2S9s!z?29eO2Q9s!z?4!#r#A!tD$!z?%t!z?0mO1Q9tO3dQ!#qz=!yg/!yV29b!yV0!xe%f0!xd6`!#qS%9eQ5!v4$19Q9qO3O3Q2Jg02L[S9uQ9dQ2I!vR$q!#iE%2!~B$vO5O4f<fEfDf`f_Q7IQ7RfVfUfCQ1f!#?P/1AfFQ!%tU1!%uO,F!%rw$9w!%uO084Q9w!%uO/!%u5-!s['x!zN$!%u8$9y!%u8-9yfF!%se-F!%u83F!%wO1!s62O!$Mk-AfEO2!#@L+f1!#=6%AfE!#pc'EO2O3ef?!uv4!#?v$!#r#&!#]\$RQ2yQ9!$oM$!zw$!t;-!$tA,2iQ3G!sT&1OfE!um$!s[+!t`7!t;1!#s<&E!t5'ef>f=O>OBOBi2j3sfEpB212ji2k2HO!s2$k!#Cj,!#C|4S!tw$a!{Q&7v!#J:$!#o$:89!#E2+!#nk38:!sc%!#n`48;!s]/0Q8>Q!#k%,8@!#KW%!#Kn&9GQ9IQ9HQ1Df2f3!#G@&Q9K!#ik=!#Jm'!#X-$NQ9G!#Jm0{Q8LQ1DQ8>!#`h%!uT$7PQ!$?Ru!%s&&5f4!%s&/f3f^f2Q5Gf1!%riE!%4k%!#Bh63>!#Bh-J!#y$0J!#y$<67!#xw~!#xw,3!$9@-f0O!$>g'5R!#B2'!#Ay0!#Ah-3kQ7]!#Ah'!#<$9pQ3nQ3WO4!#@H/!#;l'!#DU+9X!#z-+41!#z$&!s$%fFQ7{fEQ!$s,'!ze'!#h20DQ8_!yM$!{&+7PQ!#_l$DQ8x!yh%!{_&!z?%Df0!sW-S9|f0Q8}Q!#]J$DQ8}!sZ%8MQ!#p?-!zGe!&<h$!&<B'1U!$wPG!x`e6|!$>z/7PO2S9}O2S9~!#~o%tQ3a!#@m$9ZO4Q4!#Hx1iQ!%XV&:0!#IY/7]Q7?!xx@s!xx$!#C&,!#<>841!#I4&!xj&IQ7{!&<;$!%2&$!#sk+NC!~rtn!&DW%5f4fhQ27fg!&>o%3fbf2Q5uf1!$,V&Q2;!&%s-!~z%OO!%';9!%'-'1U!%&w%!%&NH!~<^1Q!xD+_Q3}!w7%9iO!%#f$!sP%w!#M4,f!x3$h!x3@^!x3$!y88!y#/41!#OZ&!x3&JQ7{fIQ!%>{'O3g02Nb!#fh&g02OCS:1Q!$'9$8|Q1EO3S:2O!s9'7PQ1kg02O\S:3!#gO$P9!#gO':4O2Q8}!#=j$!#]w%PV!sE'Q98Q1CQ95Q1IQ8}!#`z/g02Q=!sO+1I!tJ&!#ae$!s4$8}!#[F%}!#Ac$!s_-d!s_+:!$,D&:4!u1$!sJ+RJ!sJ58}Q7P!sJ'!sX$!s:$1NQ97Q99Q9:Q9;p-0!s%%!#<a&NQ1gQ6=g02S0g02S\S:5!#qM$TES:6Q1NQ2X!s%-YO1O1S:7O1S:8O1S:9O2S::Q!s\+n!s-%UWQ1NQ6h!#CY%Q!sq%:8O2S:;O3!s6'7O2S:<O3!x$$V8S:=!sp+Vd!s-%WM!tt$J!#K^G!s%~!s%MLO1!s$~!s$9!w$'2YO2S:>O3!vf%Q!wa'Q:<Q!x=,YO1O2S:?!$lh$g02X6S:@O2O2!#eB&O3!#rD,XbS:A!x>$>Q1Nf2O2S:Bf1!s5&3!#q}$!#egAA!#lnXPQ!#l3'!#mbe!%#0%!#~B%2S:C!#or&:DQ!#o795O6O7O8!#p9CA!#p99Y@S:E!u#U9@g02YdS:FQ6J!#h,&6!#hoH8qQ:FQ8p!|O%ZK!sv%!ut';!ut+GO3Q:CO3!#i4+!u[B!$+u,!x?W:CQ6KQ9N!x?4!$$\R!wq:6O6!s|-!sK:7O6O8!s$'!#rqBl4__x!#;c$li2m4__x!#DS$!%0c$gi2n4__p!sH%ni2o4__p!sH%o!#6j5!#9%$!%'%$2O2f4!#8F&Q:2g02ZnS:!#p}%!#7{%9CQ1kQ:3Q8|f4O2!|z$!#81&1If2!$0q%Df4!#LH%!t+'4O2f8O2f:!#t'1!s+5!#t=&l!s+$m!#tI$!s+$n!s+$of0Q:H!$7d'8iO2S:IQ1If3Q8|O2f4f3!#QQ$8f9f:f=!#ti$;!vg$Pi2p6__sat8!s6$pi2q!s6%9!s6$q!s+$Ai2r1!s1%ri2s2H!#o`$si2t2H!$%B$ti2u2H1!s2$ui2v2H!#nM$!$%q$S!#@O%!$2D18}Q9|f3Q7PQ!#~I&Q93Q96!#;Y-Q9AQ9Df0Q!#vz&4!#vz;!s+$!#vo%DQ7P!#P\'2hQ6TQ!#qE'8^!$B'+9!sF62iQ6Tf0!%2K%!sM&6UQ8Wg02[KS:!#ps&8W!$=v$:K!wF,VO2S:L!yM'LQ:K!s2&8H!sH,!z-$!#~|qq!}s0S:M!#v+IMQ6PQ9O!#uyNDQ7B!#wG$:N!#|]%VO!$9771O!y6%PO4O6Q8SQ!vZ,S!vZ&OQ8P!vA'PQ:O!#A|'[f!$?;+!vOY!$%x,9<!uPG9B!$#6%!#xC;4!$Dn+!#v`'!u>%PeQ:P!%-`&2\FQ2;Q9}O2S:!&]1&!$j&,!%~T$7PO2S:RO2S:S!#vZ':TQ!%~~4!$Jz$!su%UO2O2S:VQ!sP+:SQ:!#vM&:SO2Q:Vg02]oQ7PQ2:!#v<$!$j/'?Q!sh'WQ!%w6$!s6$!#]k&:WQ:S!#v_+:Q!s5&!#vO$!uJ%3S:Xg02_b!uZ'!sd,XQ:S!#vCk!&PT$!%iH'1U!%iHh!#MY@3W!#MY+Y!&+_<!#S'+iQ7]Q!&FM$S:Y!#M\:4i!%j-6!sH&~Q4`Q45!si%ZO4fMQ7{!#\R$J!$kZ?!$bH1!#m44!s;$!$kO&S:[!#Ep2S:\!s95]!#l~%:]O2O3S:^g02aMS:_!#u8+!$ay-!si$!#u=+!&OT-!t?$!$bW56wO2O3O4S:`!%'nG!&NF&!{E$S:a!wf<!wG'!vd&!$bG77`O1S:b!uh+2S:c!w3,!#nL1:^O2S:!$kP3{O2Q:!$kP3:^!#nL@!ud$O4O2S:!$kP/!s^$:!$kPW44!%#W'!&5t;4j!#UT,s!zm$v!#UH>5SQ!&5B>4YQ53!#U:%NQ:c!$#}$K!#u@0!~h$f0O5g02b9!%Li/KfJQ2nQ!&o0%!&o3-!wk/qO1S:f!zQ'g!s,%hO2S:i!#nR$:jO1S:kfI!#8kc!sH:!#<1-!#LBZg02d9S:l!#<Y%8[O3S:m!#=;'n!#H`Am!$I007O1S:o!$B6'!$;>FS:p!#:x+8u!#E^0Q2l!#E{%S:q!#XY$:qQ!t0$!$:u5S:r!#=n&4f3!$4n%P!#9n&kO2O9!{q$!&cs&JQ:k!&cs=t!&cs/2d\S:s!u_$!#;A%O1S:tQ:tQ1kQ:R!}{3!y1'O1S:uO1S:vO2S:wQ:j!#v=%1!#H&%Q:tO2S:x!y<C!#B;?p!s+,!$T/%:O2Q8qO3S:y!s9&:v!#6+$z!#OD'!sX01qO2S:{!sS'hO2O3Q:mO3S:|!$GNA!#BY,!&if$k!#?#&BO2S:}!tI$S:~!vH$iQ2l!$U3%S;0O2S;1O3!#Bt/O!#Hv$PS;2O8S;3!#=R%!#6&$:wO2S;4Q:kO3S;5eQ;5!#?L&k!sL$!xO-Mf!&va>OfN!}_%;6!xX-!#@t$f1Q;4!&j<3LQ;4!sw=32!sm-!&q=$1S;7!{3,;6!{%%;6!%Rs%Q!sD/1QfO!t^&8!sN&8!sN'!&k+rvfuftfsf5f4fpQ27fo!#h3%3fj!$n=-!%%9%f1!'$0&Q2;!#t>%!'$0&[fZOOfYQ2@fXQ!$n:JW!$n:4V!#t80V!$n:DW!$n:i!#=pA}Q:!%zfB5V!#:j,!#BM$!%y~?5K!%yZ-!%p^05`Q3c!%w8'S;9fRQ:c!%w;$O!$}~?!#B/'!s25;!#Bb2:!'6--;!&7d3S;;!s95<!#BT%;<O2O3S;=Q3EQ3FQ!&kH/;Q15!sU%>!#BD+!st$!sZ$?!#B}5!tM$!#Bb%3LQ:v!$C2%!#4^%;@O5S;A!#Be&!&D;&;?!&Nb%1OfP!|F&BO1S;CO1S;DQ;9O5fR!$8y5!#B7/;E!vx,O7S;F!#B:/;=O2S;G!#B:1:cO2Q;G!#B:2;=!#B:@!u9$O4O2S;H!#B:-!s^$;HO3d!$F=+:S!$F=%;@O2S;IO2S;J!~4$!&MqL2!&+q&!&`U,;K!&N,;!vw/!&_jDp!{{+!&9`1S;L!&9c+5Y!%z<,I!{~$iO4S;MO!%/wD3!%K,%;NQ!&9S&!&0v35L!|N$a!|8%OO4O5S;PfT!$4?%:!$~l$fS!&PP$QO4!&PM~!sM%!&K{3!zf/Q!zf&QO!&VTD3f!#3~+!&3n0S;R!uy3!s2&S!w%$[O4S;S!#4+=XQ!&6V&!#4x9!&4&$S;TO4S;UO5fSQ;E!&42$P!#Gl%S;V!$Lr::RQ;IO2O2S;WQ!zrQ!z^>!xF$;E!x;-S;X!x>~!x>%!u\1!&Ue1;C!&Ue$;Y!&Uea;X!&Ue2!#?N/!&Tp<!sM-!&Tp~!&Tp2!v4+!&Tk&;D!xW3!{n6f0Q!yc:!w,/!&Tk3;!%F~$!&Tk:;!vB$O3Q5=Q;CO1O6!#5P%O!vc0f!#\S0>!~~$SO2S;Z!zl+[Q5A!z|'S;\!&Tn':S!$Sl+;@O3O3S;]Q5EQ:S!#7J%3S;^O!&Td,;BO1!s1$!&Ta~!&Ta04[!&&h'5WQ;NO!&Al&uO2S;!&4E1UQ4Y!#6]%`Q5_Q5PO4S;a!sZ+wO2S;b!#3<0NQ5JQ5KO!&@\,!st+3!st'cQ5QQ5S!#A3>!s[+!#Y#$!#EB'X!#='&!#5K%nQ5X!t_+tO2S;d!u;4!'#Q%;eQ5hQ5IO4S;!&~Q+vO2S;!&oj93!%\>%;hQ5TQ5!s1$i!&KU0!&Vk$!#VE%ZQ2@fY!#F^KX!#F^4W!#F^0W!#F^DX!%5rx!#94-!xI&]!&F#'4^Q!#91+;TO4!}d5!#M8&N!%~p2PfOO4Q1Cg02e9S;j!sC0Q!ud$g02g0S;k!sA1fP!s^'heS;l!s{1!s^'j^S;m!s^;lUS;n!sC&!s>$3g02nMS;o!s;0!vg'!}N~!}N5i!}N,MQ;cO4Q;gQ;!&S3+xO2S;p!wW1NQ5W!{e%!|z+;e!|i$I!|iWY!|i4!~~$;_Q!~R$!~H2!sl+3!&XL%;q!~Y'S;r!|31^!~K+O4f[Q2@fZ!|3LY!|35X!|31X!|3EY!|3zLQ!&_r:!vz,OfR!$M]$!vx,!&YK&hQ!#Fc+;OO4!#@J+fQ!$>/+!|22S!uc%!|,2TfS!{M$Q!|$2!sT'm!sT:!{v+T!sQ$!{q,!s6$!{q+!t?5UfT!t?8T!t?8!sT,!t?+U!sQ$!t?,!s6$!}0~!}0:5U!}0+;gQ;q!}$+zO2S;s!xF34!&PL%;t!sM&sO2S;u!}i$S;v!sd+|O2S;w!t81N!|Z$`!#;b8x!s~&x!}w$X!}wW]!}w5h!t_+yO2S;y!tE4c!tE&zQ5M!~N$!sW+{O2S;{!tG94^!s]&|Q;dQ;eO4S;}!~R0!~i&!~R&_Q2@f^!~RL]!~R5\!~R1\!~RE]!%JS~!%JS-3^!#NB'5T!#A2$;!%s#&;c!#5T+Q;_!x5COfV!#321!#BU%!#S4,XQ7]Q4!&^v?;hQ3nQ5!#9D%!s:&!&p$'O4Q!#A[';f!#=}+41!#=w&!w|&XQ;EfWQ2BfU!#4<,!~e1WfV!#<M%30ES;~Q1TfWg031jS<0g033ZS<!sQ&XO2!sQ'5US<2!sQ$Q1kQ<0!#j5/2rO1S<!%:^$<4O1O2S<5g0377S<6fX!#L[$CQ!sg=!#]b%yO!#]1-2S<7g038hS<8!sk+g03:XS<9!sp0vO2S<:g03<9S<;!t?-!sM0:hO2S<<g03=mS<=!sM&!uw&!sJ&2OO2S<>g03?_S<?!sJ%!#6R/!#6:0X!#6:7YfX!#6:2Y!sQ$!#6:+!s6$!#6:~!#6:8;c!#6:+sQ;|!#3B'~O2S<@!{N35T!#3<$<AQ;bQ;qO4S<B!sZ'p+01AO2S<C!s]05NQ;yQ;z!#6375!'9P%<DQ5QQ;`!#63Va!#634t!u>+}O2S<E!tE4!&zL%<FQ;gQ;h!#63+p+01@O2S<G!tJ95J!s`&HQ;pQ;xO4S<I!#66/!#6M%!}8&cQ2@fb!#66Ka!#664`!#660`!#66Da!#66~!#66-5S!#66';u!ul$!y,$rO4Q!#:G2!x&5OfZ!#6$2M!#F-'!sV%;`Q7]Q5P!#6$?t!x`$!#H>-!#H41;x!#H4';!&^6,!#PX%!wn&\Q;Ef[Q2BfY!#Lm'1000f0!~p&YQ<0Q!#5_&Z!#5_%!#4q%ZQ<5Q<6f[!#500ZQ<7Q<8!s=-9!s=&:Q<;!s=6<Q<=!s=&!tC%ZQ<>Q<?!s:%!#3}-!t/%[!tF&\!tF1[!tF&\!t/1[!tF&!s=5!tF$\!tF-[!tF&\!tF,!#5C5\!#5C7]f\!#5C2]!sQ$!#5C+!s6$!#5C~!#5C9q!#5C'<@Q<H!~R/CO2S<!'-T3;!'S$%<KQ;{Q;|O4S<L!s]/EO2S<!'-W05NQ<EQ<F!#5F8W!sw&NQ5QQ;z!#5FVe!#5F3<A!tb/BO2S<!tH5M!tH&PQ;sQ;t!#5I0DO2S<Q!tM9;!#kh%<RQ;wQ<DO4S<S!#5I0!#5`$!|Y&gQ2@ff!#5IKe!#5I4d!#5I0d!#5IDe!#5I~!#5I/K!#5I+b!ul$!y0$}O4Q!#9]2!x,5Of^!#5I1!#9t%!#6,+;zQ7]!#I=%!y/;<AQ3n!#LW$;sQ;vO4Q!#Ko1<D!#Ko'!#5c'41!#5]&!wn&`Q;Ef_Q2Bf]!#5I2!#3N$]!#3e%^!#3e0^!#3e%_!#3N0^!#3e%!s=5<Q<=!s=&!#3e$^!#3e%_!#3e0!t,%_!t,&`!sn1_!t,&!s=5!t,$`!t,-_!t,&`!t,'!#4j5`!#4j7af`!#4j2a!sQ$!#4j+!s6$!#4j~!#4j9|!#4j+JQ<R!}s/GO2S<!'9<3;b!}m&UQ<GQ<H!~O1IO2S<V!sZ05NQ<OQ<P!#4g7;!#Ah&WQ5QQ<F!#4gVi!#4g4K!tb/FO2S<X!tH4!#T^%<YQ<@Q<A!u>1HO2S<Z!tM9;p!s`&[Q<CQ<NO4S<\!#4g0!#4~$!{w&kQ2@fj!#4gKi!#4g4h!#4g0h!#4gDi!#4g~!#4g-;e!#4g+{!ul$!y,$IO4Q!#8{2!x,5Ofb!#4g2!#9:$!#5K+<FQ7]!#Gq%!#4g;KQ3n!#K+$<@Q<BO4Q!#JK1<!#JK+!#5%'41!#4{&!wn&dQ;EfcQ2Bfa!#4g8a!#3I%b!#320b!#3I%c!s=4<Q<=!s=&!#3I$b!#3I%c!#3I-!sU%c!sl&d!sl1c!sl&d!sl-c!sl&!s:$!#457d!#457efd!#452e!sQ$!#45+!s6$!#45~!#458<H!#45+TQ<[!}A/KO2S<!&P91UQ;!'Ei%<^Q<QQ<RO4S<_!s]/MO2S<!%@<05NQ<XQ<Y!#488!'n6%<aQ5QQ<P!#48Vm!#484U!tb/JO2S<b!tH4s!tH&cQ<JQ<KO4S<d!s]/LO2S<e!tP9;w!sc&fQ<MQ<WO4S<g!#4;/!#4R'!|R&foQ2@fn!#4>Km!#4>4l!#4>0l!#4>Dm!#4>~!#4>/x!#4>'<G!uo$!y6$SO4Q<X!x3COff!#4>1!#8i%!#4z+<PQ7]!#Ff%!#4>;U!xi$H!#<C%LO4Q!#IC1<W!#IC'!#4X'41!#4R&!wn&hQ;EfgQ2Bfe!#4>3!~z$e!#39%f!#390f!#39%g!#39,f!#39%g!#39;g!#397hfg!#392h!sQ$!#39+!s6$!xC%g03A!#:@$!th&iO1Q2nQ2[Q1Qf!$QN$O1S<i!$1d/!$L$1!+Mb+S<jO1S<kO2S<lO2S<mf2g03C=!sq$Q:pQ!$N0+RfQ!$N0&O3Q!$RPb:n!$d=L!$P5$!%xs$S<nO!$fg7RO!$fg%Q!$O''!$N{$<lQ1kQ1w!v:$Q!$NEf!$N/'<k!$MZ$!$N+0!$My'1!$@n$<oQ:m!$vC'!$MyM:}!t0$!u5&;0!$L+$!$M^5O8!#3c$Q<m!$W{%<:!|u'3eO;Q!$LR-h!sL$!$LR7<i!+Cu0!$@90!$CD$<k!$CD%!us%S<pO2S<qO2S<rQ1!$3&$}!$5^&}!tB&j!$Nf21:Q4XO2S<sQ2B!$4s30!sI&!$<F%Qfk!$<F$<!+P\$<uO2S<v!$i#'<w!$:@5<qO2O2Q!sB%!$7~1!s{%j!|<+x!$85$<y!$85+!u9,f0Q!tt:S<zQ!tU+!'cm'QQ<xO1S<{!v+,5\!sN,!$5W$}!uX&<{O2S<|!$5U=<yO!$5U'<x!$5U,i!x60!'cO/Q;Z!uv&S<}!$5J%!s6$6!we9iQ<}!wf-!w[;<|!$k]%!sh8r!shL!$6s4<pO3O3S<~!$6s+!s9$!t~&g03E7S=0!t8&~!t8'!tQ$!&|l$=S=1O5S=2!tt0!s5$Q4}!%dAs!#;i@<W!#BK+!#?<'UQ<E!#?0$=3!#?b-PO2S=4!#;y2<C!sR&5Q<VQ<aO4S=6!s]/RO2S=!$R:05NQ<]Q<^!#B\7<@!sw&8Q5QQ<U!#B\Vr!#B\4f!tb/OO2S=9!tH4G!tH&:Q<ZQ<[O4S=;!s]/QO2S=<!tP9<O!sc&=Q<bQ<cO4S=>!#B\0!#EG$S=!%=N%ftQ2@fs!#B\Kr!#?t$S=@!#B_-q!#B_0q!#B_Dr!$WT~!$WT'<F!#B\+M!#H8$!#Ud'<a!#U^&S=AO4S=BQ<]!xGCO!#6[%O1S=C!#Bs'!#Ig%=DQ!#WF'<UQ7]Q<HO4S=E!#By=f!y-$WO4!x\$\O4Q!#H_'<d!#DQ+41!#Ul+O4S=FO4fmQ;EflQ2Bfj!$XWK;!s;4!$XW0<!&WE-=G!s3,!s9'H!s95I!$XW%=IO2O3S=J!$XW6<O1S=!$sp,!so$!sU$L!$XR5!tH$2O3Q<pO5S=M!$s{5!wu/=DQ<vQ!w-,!v=&!$X;2!uj'7_O1S=NO1S=O!u?+2S=P!vl,O7S=Q!$XK/=JO2S=R!$XK1;EO2Q=R!$XK2=J!$XK@!uH$O4O2S=S!$XK-!s^$=SO3dg03FdS=TQ1TQ2Cfj!#7n-=1Q<u!y+$Q!$W];=Lf0!{37!z:/A!|',X!#P$$<bQ<dO4S=UQ!#OG:!{r/l!{r+V!{r+!#O[%=WQ!#]F'<[!{r$NO4S=X!{r==3!{r$!}[&=AO4!xP,<_!|i,41!#`x+O4S=YO4O5fn!#;o%;E!$X4$m!$Rw$kO!#3B&<!$MW%=QO2S=Zf0g03HTS=[Q=ZO1O;!$Ku+<t!$Ku~!$Ku7<Y!#;J+`Q=8O4Q=<Q=>!#8G-SO2S=!+Js05NQ<e!#9M$!#:b'=:Q5QQ<!'h>W!'+:&!#:Q+=3O4Q=4Q=6O4Q=!#6n7UQ<!#~l%=]!#<A&S=^!#9m0T!#<3'O4fuQ2@ft!#9jKs!#UH4r!#9g0r!#9gDs!&wWi=_!#483!|;-=WQ5\Q!{L,=YO4fnQ=P!zN$fk!$JR/!%3D&3J<S=`Q=!&''02y!#JY%2y!#6#$aO2O!&'$/=`Q=V!sE$S=b!#GW-1:!sB$C!sB&cO2Q7Mg03KgS=dQ=!&%\,=aO3S=eO3S=fg03LSQ=!sA$=a!&%a,=fQ=c!%2D/=_!ux?!yk,Q!#3%%S=g!#6a$h!v:A!%/`<!#:c1!s/5!#8-,2x!#:=-i!#:P4j!s95k!#:c&!#Nf$=lQ7ZQ=dQ3!&j{3=!&j`-=Q!$lG-!t:$2O3Q=aO4S=m!#:U6!vI1=!$g6&<!'c|&=bO2Q<!#uo,!vE&!$l$4!#:[0n!yx/!#:X0lO2S=o!#:X1=PO2Q=o!#:X3l!#:XAm!#:X'p!#:X/lO1Q=p!%/9V<H!#9~+!#eC%<]Q<_O4S=qQ!#db1!s+&!#9~0m!y{&rO1S=s!#:%'!#Fi&t!zP0m!#_9'S=!$@L&<aQ5\!#e;A=8!#do'!#;m%!x8,<gQ<ZQ!#cX$S=vO4foQ=n!#c[$l!~R%!#3F$_Q7MQ=dQ=VQ=eO3Q=b!'0?':g03N@Q=b!'Fg33!';>$!s4,!za%wO2S=xO2S=yQ1!'F,33OjS=z!$`i%=`Q=s!~l&{O!+lY,O2S=|!#3A1!z$%!sb,bO2S=}!sZ1!&oL%!sT/=}g03PHS>0!s7$!%d$%Q=~!%?D+=y!s5&7Mg03PnS>1Q=b!#4<,wO3S>2O3S>3g03QZQ=bQ3L!s>$!#4<'>3Q=~!&6wv!zdB!$MU+!#=$'NO2S>4Q=:!#;b$=^!sC/TO2S>!s|15NQ<`!#<A$!#=E+5Q5QQ<a!#=EV!'BF&!#=E,!#>x-!#>k1!sl+<Q!#=E$>6!#>|&S>7!#=E0Z!#?#'O4fvQ2@fu!#=EKt!#=E4s!#=E0s!#=EDt!#P-u!#3T-=tQ!~\/!#6z%{O2!~d0!~%6!#:AQ!#M~,3JO1S>8!#9r3>9!s95:!#:,%>:!~J$>;Q7ZQ>1!#:,5!sd$!#:,+!sA08!#:,&wO4S><!#:,6!v1D|!v19!#Mr5;Q=NO1S>=!u=,>O2S>?!#5^-!#:8/>;O2S>@!#:82nO2Q>@!#:82>;!#:8@!uV$O4O2S>A!#:8-!s^$>A!#:8WN!#:8+Z!}Z$!|?$gO4Q>4!s\7!#:50n!#qs2T!#v~,!#:+%!sJ/!tB%cQ5\Q<K!#:%?:Q3n!#;p/!#;m2=3!#yQ'!#X?'41!#X?&!~6&pQ>?foQ2Bfm!#:B3>1Q={Q>!yT$|f0O5!&/S%=r!&2S%!%Y=5!&0N'1Ofo!#=%$>BO2O2!&Xz%129Q8!&0&-T!%Sd'!#3B&n!~U$3S>CeQ>!&4`%f1Q!&1g'!#::2`!w1&p!t=&DO1!#GV$!#;&0>E!#4U'f0!{{%!#HQ,NQ>B!#ma&!t14!'&&$2pf0Q!#:x$!t,'!{g+!%f=$>FQ7I!,%_1!tS0!#6#+!vC%>!,Du%!tY&;g03SFQ>B!t/$g03ShS>GQ1I!s9'Q1D!s]$BO2Q2p!s<'O3!s3$D!&6a%hQ!sZ%1Ofq!v1&H!sd0H!#=O4!u^-f1Q!u>T1Ofs!t9&IO2S>J!uK%f1!tV&r!sC&K!uO'TL!tX$!sS$L!t~$D!s7'!ue$I!u#%>JO3S>M!t4,t!|9%2S>N!u_'D!sA&u!t2&OO2S>P!sl$O!#@}$>Q!yU+!y}-xO2S>R!z$%S!v-9>F!yZ3T!yZ,!xa&UO3i2w4NOSEpB112wi2x3nospB212xf1!to,v!to&VO2S>W!|F&>S!&aP9!%r=$!&ea%f1Q6?O4S>X!&Xue!v2%YQ6KQ:G!%K]&>Z!%m^`GQ6PQ>Y!su+[!%_m+>!%KxD!s+$g!&`,,yf!z0$If!~%%f3!%jA9gf0!#DA&!wa,Q6T!wb%\O3Q1Ofz!w?&]f3f7!%gl+012w!wl%!s2$vf0O!zn$>!#SV%>^!&>f%>SQ!&>913G!t/%!&tL&!sn4n200212900001!&Yh-f6O1i2y2b!%jK$y!s+$9!s_$S!tO%!{o%KO2Q>LQ>MQ!{P+>PQ!{0'!zo57J!zg1`Q>U!#{B%w!zI+!z4-!uH&>\!u8;Q!uu-!za:!zLE!xu-!sH;Z!y?^If0!#5/,f1!y?I`Q>_O3Q!x}G!x5@!x/9!sY<!sU/!#6n&8Q>BO1S>a!#5k$nS>bQ>B!%or/!$+eW!'{J-!&y7^!&k5,S>c!%VvC>d!sa$YQ1CQ!'zJ&!&0S$S>e!%VU/>ff0Q>KfSO!$,Z%!s+$!%r3%!%h',!#>&4>a!#=s7g!#7?+1!#9s$e!#88'oO2S>h!%Q1&1:Q!sT-Q>h!sU%!$%G0!#L8+p!#Bx%1!#g2~!#g24^!#Px'=7Q>!#zf/VO2S>i!#EK2<!$h>%>jQ=9Q=:!#Dh$!sZ'XO2S>k!sZ05NQ=<Q==!#{B8!$XQ%>lQ5QQ=3!#QPV!#_h&!#QP,]!tb/UO2S>m!tH4!+~T%>nQ>4Q=8!u>1WO2S>o!tM9<!,#s%>pQ=4Q=5O4!#R-0!#RE$!#Fv%zQ2@fy!#R-C>RO!#Q}1w!#Q}0w!#Q}Dx!#hDi>q!yNFR!#Kt+]!#m'$=9Q=;O4S>rQ!#~q:!x#+>H!wv,!#~{&>s!#Ks/!#E%&tO1S>uO2S>v!so&=3Q5\Q<Y!#K|?]Q3n!$&O$!#MT'=8!#m1+Q!$'^'=6!#_A+41!#sZ&O4O4S>wO4fsQ>?frQ2Bfp!#jo3!#K\-1!'Cv$!&X-5>t!&W|0!zt%qO1O1Q>tO!&X,7>H!#Ie-x!#H@%{Q2nQ>xfq!&W{-q!&W{3q!&Wk0S>y!s93Q>y!#_o/A!u&31Q!#LU'z!u47p!u4%z!u4:D!u4/{!u40{fp!u4/p!u44p!u43|O!#O--V!#6\%!,WW+pO2Q>|O3S>}eQ>}!#`7%>!,<?0!zT/>sQ!yc/!z4%!#773q!#MI%2!z%0>wO4S>~!y,2!$%G<!$%V4;!s24!sG22Q<4!#W{%?0!#ZG,?!#ZX1!s$5S?2!#Zj%?2O2O3S?3Q7ng03Vc!#ZQ%!$%M-!sv$2!'by7?0!sA,!'Yh2!u#$!%#0$!tF,4Q!'Yj$?4!tF%5O4S?6!#[K%!vM$2!'Yj$3WUS?7Q19Q>uQ7IO3S?8!,3D+!t7,;Q!#Zz,?9O2S?:!'Y#1?;!}N/!#[3/?3O2S?<O!#[30>?O2Q?<!#[32?3!#[3@!u>$O4O2S?=O!#[3,!s^$?=O!&e~@!s+5<W!#6:+e!#{;H!#67+K!#67,!$8`%!#64-!#R_$O1S?!,Fb+=!v4%:Q=@O2!$8nA>6!$8J'!#7v%!|E,=>Q<`Q!$73+f0!$72$q!#Zo-!'Zo&!xR,C!'Za'>?!'Zz+?5!'Zz,>?!'Zz6?;Q81Q?8Q>>Q2IQ?9!'Zu%?5Q9vQ!%q@$?9!'Zm%?8Q2hQ!'Zc'!tM%?>!yy$f0O3Q!#TF'!sA%!vM%!#U=%1!sM-!#BZ~!#BZ0=:!#BZ'>iQ>p!#?f-ZO2S??!xu3<!,NI%?@Q=\Q>6O4S?!$sn/\O2S?!xF15NQ>mQ>n!#B]8!,PZ%?CQ5QQ==O!#B]U|!}Y%D!#B`/>j!te/YO2S?!%'x3<!$j+%?FQ=7Q=]O!#B`/[O2S?!%'x9<!,A:%?HQ>5Q>lO4S?!%'x0!#Bw%!zi&~Q2@f}!#mkK|!#mk4{!#Bl0{!#BlD|!$ZT~!$ZT-<[!#3U'=9!#Ee$=\Q>7O4Q!#Ft2!x04>O!w|,!#G+%!#3U/u!#3U'J!#3U+=!#;x:u!#;x+c!#3k?jQ3n!#tx0!#tk1>l!#tk'!#C/'41!$GV&!xD&wQ!#a~&2JQ!#8l2fvQ2Bft!x]&i2z2K1pB112z!'_H'!~g/s!~g/S?K!'_b-!&Yu$!$Ti$EQ7JO3S?LdS?MQ?L!#fR%7!'X>$!#hj$!+BP'!t$$v!#k;'f0O2S?N!'_`01E!'_`-!sa'!w5$1EO2S?O!'[F8k!';4%?P!sF&]Q1Nf2f1O3S?Q!#Rb$S?R!s>&1f0O3S?S!sd,!'[L$?T!&>`$?U!&$_%?U!sX&3f2O3S?V!s>%g03XB!'V}%!'[I=!s+$b!tz&?R!w6$!'[A%!'bc'!v4%w!v4+S?W!+Qa%S?X!w,&!s9$O3S?Y!&H]%!sa/x!#En$?Z!sd%[!w@&1Nf0!s\&\!v|&0Q?ZQ>bQ?Z!#X8/>dQ>ff0Q1Qf{!sr$f[!#Ut8S?]!#EC%NQ?Z!t'&^fpfyfx!t[&y!t[&_O1p+01T!{{5y!u]'`Q:Sp+01K!#m]%!sa'aO1f!$X5$!#HT3?_!#HJ6!--i$?bQ?_!#HM8?a!#HM,?c!#HM-?cfy!#HM-y!#HM2S?dfy!#JK1!,xY%Afzf!&{X&K!{_&1E!wE'Afz!u52!wV%!u43zO1O!'^k$!#JW6]!u0/e!u00efz!u0/z!#JW3z!&}R7;!#LO9E!tk1?b!~F%!tc&!u|5O2Q?_!}b%^!xH+f8O6f!'sl$:Q?`O2frfqO>!yW$z!s+-S!s21012z!#43&K!&zf$!#3T:?N!&|'0!#36/?O!&{K1!s=&P!s=%:1Q?QO1S?f!~n'g!s:$SO!#5Y'T!sP$S?h!sH'iQ?h!sK$V!-;:&g03Xb!#3t&j!&|;D!~]'!&U`$!&|8%Q?X!s|$YO1!~1&!}o%:1Q?\O1!}g/!}'$:1Q?^O1Q!-,A1!}/$QfwQ!-+d&!$d&'xQ2Q!&1V<?b!&1V,Q!-&{@{f!&3@=?DO1S?k!$b4$?lO2S?m!#SP&!-&s8z!-&sE{!#LV$!$ey3!,a#%!$_|5|!ts0!$eBG!t8$}!#3B$!+NG$?oO2S?p!u6'S?q!tG&57Q!s2%2VQ?m!$dg+<zQ!sU+!$dD,?kO1S?!$gJ,5\!sN,!$dD0?rO2S?s!$dD=?l!$dD+?k!$dD,{!vg0!w-$5@Q5B!$d%:{Q5@!vBF?s!$d%;{Q4H!shL5DQ!,I5$!$b}$0!tQ&D!$Rh,O5S?t!t?0!s5$!$cL~!$cL8>p!$8n4^O2S?!+Lq,=4!#H2%v!sL/bO2S?w!#D~2=!%h<%?xQ?GQ?HO4S?y!s]/dO2S?z!s]05N!sE,]O2S?!,m},>!tJ'|!#K|7=<!sE&}Q5QQ?!%4gVp+01E!#V^%!#K|+!t0,9!t0&~!u</aO2S@!,oD3=7!sR%@1Q??Q?@O4S@2!s]/cO2S@3!td9>5!sc&4Q!#Nv+UQ<!%ut%@5O4S@6!#LI/>kQ?C!#G'&p+01GQ2@p+01F!#LOJ!us%!#LR2p+01D!#LU/!s80!#LX;!st&!$dP~!$dP%=5!#LX'>o!u{$!z,$IO4Q?{!xdCOf}!#EJ'!sj&i!#Q],!#CV%!sJ'S@7!#L_'?F!#L_:}!#L_'!#Qt$O4S@8!zF9?~Q3n!#U;$??Q?AO!x_/!s+$@5!#TW&S@9Q>!,@I,!#pM%O4S@:!xc'@Q?:f~Q2Bf|Q2CQ3D!,sv$!~Z,!tW;!v9+?p!{^+!te3!t5/!#`#2!s%-9^O1S@;O1S@<O1S@!#`?'O2S@>!tl,O7S@?Q!,w+&!#_s%?:!,w#'4>Q4DQ!$av'|!#640Q?oQ!$av@3I!$avC==!yQ,kQ?F!u^&9O4S@@Q!#5N+!vA1!yT/~!yT3o!vU$S@A!yW0!sM%S@BO1S@C!yZ,@!yZ;~!yZ+>6O4S@D!xW%E!y]:vQ3n!{a@?|!{?'S@FQ!#Yl'41!#Y[+S@G!zl$5p+01A!#_j%?:Q4oO3!xc%2BO5f}!$bm3@?O2S@Hf0Q=[Q@H!$bh0?nO1S@I!s4$!#_'~!#_'0?C!#:i4_O2S@JQ?}O4Q@3Q@!#zt/eO2S@K!sj05NQ?uQ?~!#9c-@1Q5QQ?@!#9RY!+<k$@L!#9U/?vO4Q?wQ?yO4Q!#;U1!sr+>m!#8I%MQ?{Q?|O4S@N!#8O/?E!#;:'!}[%H!#8O%G!#8ONF!#8O7E!#8O3E!#8OG!+=ciS@!#4p-!{j:!,Z0$!{j3!{:%!{8%@>!{,'f}!$cL8YCQ@IQ@7O2S@PQ1!&oj22l!#Vq,FQ1Gf~!x?%QO1S@RO2S@S!sH&@CO2S@TO2O2S@U!$WE7!st+@IO2!s1'7!vF%S@V!$@t'@VQ@V!$W$+@P!s5&7Mg03ZlS@W!u'&3S@Xg03[X!u;'!$,H'@XQ@V!$Vo/@O!vmB!{+2@R!zp/!w'6S@Y!w-:!$P}<!#u>-;!#9@5!s%,!sS/K!#r]%@Z!#9O'1S@!&m>4@!&m>4@!&m>&@!&m>$@^Q:_Q@W!#u]5@!&m91!->B,@!&m90!s\0Z!sA%O4S@_!$Qc5!#9L-!#8q'@UO2Q!#80$Q2BQ!vg,!#uT4!#<;0`!{62!#uC/@^O2S@a!#uC1@>O2Q@a!#uC2@!&luA!uC$O4O2S@b!#uC-!s^$@b!$QPV=]!#<j'?EQ?@!ya&FO4S@cQ@J!zL?28Q1O!us&!#<m0!#G+$S@dQ5!$\%&?H!#<S9!sg$!#<V+lO4S@e!#7~W!-YM$@f!#7~0!#?5/g!#?52?~!#>k+hQ!#r4'41!#q{'@i!#=,$j!x~%BQ!x_%AQ2Bf~!$RM3@WQ@RQ@CO3Q@U!+o&+Q@QQ!'VTr!xGA?F!#<j4`O2S@kQ@1!#;%$@N!sC/fO2S@l!sj05NQ@J!#;`$!#<j'?xQ5QQ?H!#<jYG!wj%m!wj1!#>K,S@nQ!#>A1!su+>i!#<m%o!#>R&S@p!#<m0!#OK&q!#<p+I!#<p%H!#<pNG!#g@%@r!#<s1F!#<s3F!#<sGGO2S@s!#<vht!#5#3!}a-@d!|w02l!#lL0!}f,S@u!}'%!}/$!}&,!{P?!#f5&!{;&B!{;,!tcRQ@f!'[J$!tIX!+#27J!+Id$@!&c-&@!%I>$@wO2S@xO!+rx5@vO2S@!$6+'S@z!t+&!+#E3!sf$!sP,Q!$Cn/kQ1E!sH$O2Q@z!#?D%@yO!+#E0!sG%S@{!+#E%!s6$!#>Y'{!t+$!+#E0!tC+!+#E>@wO3O3S@|!+#E+@!$oL-@|Q@y!#?[0t!wmPQ@u!u/%}!wq+S@~!wt@!$iQB!$697!s%/!-z2&A0!#>{3A1!s95!$5o&A2!x`$A3Q!+qp2rO1SA4!#>`+!sl$!$5u8A!$5u&@wO4SA5!#Tg0~!#5H+!#9C-@h!#?+&yO2SA6Q!#9+$O4SA7!vA%!#TY5;Q@<O1SA!$l8'SA9O2SA:!{a2!#?7/A3O2SA;!#?72`O2QA;!#?72A!$5TA!uT$O4O2SA<!#?7-!s^$A<!#?7V>6!#?7+?Q?HO4Q?uQ@hO4Q@k!s\7!#?43A!#?41!#Mi%!zX3!#9I'!-dp$A=!#53%!se&2O2SA!$5~+@5!#?e=A!#?e+n!w}'?!#:yJA=!#:j0!#Ay-A@!#Ay2?v!#AT'AA!#AT+41!$/S'AB!#:Y+CQ!x{%BQ2B!#7_%!#?V-!~:$!'}l,@tQ!z,'!y[2!$@RH!$@[7!sG5;!$@R%SACO1SAD!}A/E!}T3!s$3SAF!}d'F!}d%G!$@U$]!ts%=Q!}^0E!#I[;!tF$!$@U2AC!t2%H!$@A%AH!t2%IO4SAJ!~%&!vB'!$@D&^5SAKQ19Q@yQ@}O3SALQ2!#_C4;Q!}`/MO2SAN!#}61AO!}q@GO2SAP!}q2A:O2QAP!}q4G!}qBJ!}q+Q!}q0GO1QAQ!$@G;!{?/!z]/AAQA6Q!z;0f0!z:<!$>H&AL!#]8%A:!$>=+AI!$>=,A:!$>=6AOQ81QALQA9Q2?QAM!$>=%AI!$1N%2?O!+r4&AM!$>E%ALQ!$>E-!wz+A>!$>E2!sA+!#344!y7$!#31%C!#31,R!$>b~!$>b8?!&#J+?zQ@o!#H\-hO2SAS!#3{2?!%W1%ATQ@0Q@1O4SA!s6$V!s`,jO2SA!-2u3@3Q@4O4SAX!#qj5>!-c=%AYQ5QQ?vO4SAZ!#IUW!-}1$A[!#5i/@M!uP/gO2SA!-ha3>!,Fp%A]Q@kQ?}O4SA^O4SA_!s`,iO2SA!%7+9??!sf&aQ?wQ?xO4SAb!#J90!#JP%Ac!{I,M!#J9%L!#J9N!-q;&Ad!#J91J!#J93J!#J9GK!#`-0SAe!#J9Z!#=5Ej!#=5+{!#e,$@0Q@2!#N?$!xTBOp+01D!#=52BQ@5!#=5=D!y%%f!}&&!se&2SA!xw$h!#kL+v!#=8=!${%&2!#v]'!#=5K!#Ue1|!#?o-?}!#f/+Q!#|%'?yQA6!yO,!#Uv%!yL,!+4[$:f1Q2@Q!#8R2p+01E!#61%!'~~&i2{2K!/G9${!$@0'!#4R=B!vQ%i!vQ&B!#Nm$AjO!#F^%k!+w_-4F!sn%O2SAlQ1!+xi/!sB%AhO2SAmO2SAn!+wu/Q@vg03^bSAoQ@v!+\w%1JQ6_O1SApO2SAqQ!+i4'ApO!+iM'cQ8a!s7$SArO!'C9/SAs!+]7/Ap!+]73At!+hr/!sh0!sF$u!$nl3!+aD3!'G>U8!v<$!+Zi+1!u^$O3SAvO2SAw!+ay+@!s7$x!%rY'!s|?AxQ6PQAv!$oJ'!+bS<CQ1DQ8tQArO1SAy!t5$Q1IQ@v!uz$O2!+bh&!$@81Az!$Ds+pQ@v!xE'R!|V%{!x|/Am!xq/Q@vf0O2SA|!xf1AgQAo!s+$qQAsQAtQAuQ1!'xF+Q!'vo&Q:;!'s/,>O3O3Q:@O2!sM4!'sV'?!sM1!'s=&!'s?+!%#{%:Bf!xE+O4SA}!+nCY:D!'msDPQ!,qR,!%$1CR!'N<_!y^%!'N7':CO3SA~!yaI~!ya2!$ziI!~T%NQ6[Q6!#?h$DQAyQ2l!+;2$SB!%%=$QB0!y~&!$z}9lf0!#3x%G!#3x$B1Q@mff!#7#$4!zZ8B2!zZ2AgO2SB3!zR%8JQ8Kf0Q@vQ2lQ@L!t,&F!#8R&B4f1O3SB5!{m&B4O2Q!-Mp~!-Mp1?!-<7+A\QAT!#@6-kO2SB6!#9N2?B!#?N$B7Q?zQ@MO4SB8!s]/mO2SB!%p[05NQ@lQA!&5u/AaQ5QQ?xO!#duXNO1O1SB:!#:z/A]O4Q!#D%13UQ?!%r#%B;!#D4'B<O4SB=!u+,lO2SB>!tL9?!&8`%B?Q@KQ@oO4SB@!#B9/!#Eb&BA!#;k+P!#B9%O!#B9N!/O+&BB!#B91M!#B93M!#B9GN!$ZG~!$ZG-?!%r?+!#k$2!#js1!xD6O!}&/CO1SBD!xE'!#kF&!#B<1@mQB!vG$EO2SBF!#A{+x!sP&@rO2!#kl5!#j{-@pQA6Q!#jH:!}^&CO7SBGQ!-R>~Q!#D'$!v]+l!{/+B<O4Q!zU;!v]2M!#Em1!zi&!#Em;!/Cx$BH!#4A%M!#Oq'!vj+AT!#Eg=!-~+&BIO2!x]$!}}OBH!}n1YO4QA`QAbO4SBJQ!#3|'B8!#E_/!#M/&BK!wy,O!wy&N!wy&L!#Vu%!w7F!#5P&!w7B5N!vj+!#4l+TQ5Q!um6!u325ZQ!tz;!~q8BI!~U2L!~U4L!~UHM!~UaQBF!-R]z?~!{O,K!xh0Q!#9c2!s+%!{O4L!#N>2z!#Sg,!{O6!/Md$B!#<j&L!{O-SB!&At&A]!{R>!-zO&BNO2!z@$!{RP!$5}0!y^$ASQAUO4SBO!#:M+B<!{R1!#5N$SBP!yV,N!yV&M!{R&K!{RK~!{R,!w:A5N!vm+!v9/5Q!um6!u325ZQ!tz;!{R9N!{R2K!{R4K!{RHL!{RYQ@y!-SEq?|!#VY+z!xW0!#?{3!s+%!{A4K!#7j2!#@=$!{A3A[!{2&K!{20!&j,&A!-pP%QAdO2!y\$!x#1A_Q!#\4'AbQA6Q!#[Y$SBR!#[\4p+01J!y~8AV!uM,AXQBQQ!#^r+!sp7!xt,!#Z~DQ@r!-Q/h@!$Ml+@3!{?%A\QA^!{i%!wZG!/[}%BS!#3x,!#_G$!#3x;!/a9$BT!wl&!sh'U!wo'!%[N&@o!#3{=J!#3{&WO2!#`G$BX!#3~OT!#3~04!#Bh-AY!#3g+!~m$!#e@&AU!#44/!$C'%!y4%ZO4SB[!x=&@!z>&!y7$I!#47I@5!#47+!wTA5N!w++BVQ!up,BZ!yo%!tP/!#3e4QBWQBW!#3f1I!#3f3I!#3fGJ!#3fHQ:S!-SaG!s+;?!%v{+?w!wu+BYO4SB\Q!#j%2!s+%!zk4I!z%&]!#3J,!#Kb$!zk<!/_W$B^!zk&!sh'_O2SB`!zn%!-Xi&@M!zn>I!zn'bO2!$IP$Bc!znP^!#c-0x!#FB%p!y;%!sW%A^!z]1!#eQ$!z]%d!y0%K!y0&J!zZ&H!zZ8!vq55N!vI+BaQ!u2,!s~7!z07bQBb!z02H!z04H!z0HI!z0AQBD!-Vv>!s+;?@!#5a+0!v~:!wc;!yt%H!y2&e!yt-!#Ha$!yt<H!yt%!#is&!sh'gO2SBhO!#K2+@4!yq>H!yq'iO2!x_+!ynL!#iv0!#QP8BY!yn1G!#PI'O4SBj!xf&@!|/&!yn$!-vV+!sF5!y67iQBi!y62G!y64G!y6HH!y69p+01FQ!-Z#'BGQBG!tQ/@rQ@rO3SBk!tT0F!s'$O3SBl!tZ0!s>,m!s>$S!s>'O2SBn!tm3@s!sB%4SBoO2SBpO2SBqO2SBrO!-Z,&BG!-Yq$BkQBr!$85&r!s:&lQBqp+01@!s4$mQBpf~!s1$nQBop!$Jg$!%#,6B1!%+z$Bs!${5$BEQ2sO2SBt!$|m1BCQ!$|m+Bu!$|m-Bu!wC$!$|p,!s6&!$$m1Bv!s>$!%HR1BwQ!-[m5!sh%4!wa$K!,D+%BtQ3GQ9LQ9Mf0QBhQ2s!#hD&!#l^1!#g5E!#k[E~!+Uh3!%hgE!v[$xQ6K!sf,!#e\O!#cP$2l!,F5$SB!%aQ&sQ2l!,F^%BzO2!#eT7B_QB^f2O!&eG'!s-$!,BI/BtO!,BI1!zG1!y53!%,<&!%&t$!x~/!%&m-B!%NF/B{p+01I!x~2I!x~5|!s>$!x~1p!}X$!xg%!%Rg&!tx=f0Q!slE!|i$!uJ-g!{Y&}O1SB~Q3GO2Q9PQB~!$yH$p!yq%O2SC0!,E5+Q@sfE!-c,<!sK${!sQ%!s2-{!tP${!wF&Ak!%&[$!#pz%!#vm,An!%'Q-0Q@vQ!#qm,A{!s^0!#qZ,A|!s^1AgQ!#jq,B3!s^%9zQ9{QB5Q1DQB4!#s?%!~l$!}3&]!/}:4Be!xN-C1!xN/C1!v}%!xN1H!/{f33!}t1s!,Nz/?gQ?iQ?f!ty&2k!,hf3Q?j!,h^K?i!%,$-f0!xS%!,Vo[!+dIV6MQ!+dD0SC2!+b&]>O7SC3!sg+C2!%moQ?\Q!+`D+CQ6Zf2O2SC!~i$1Nf2Q1EO3!sI+!#r19gf0Q1I!~d$MO2QB_f?fh!#r%&!#3e7s!#3e2]!#9k1!/~w$pQB`!|r&5O2!}z9QB!&=$+!yY%C0Q6T!yY,8CQ8GQ8B!tM&9J!#zD%!uj$8I!yS>!%?4%SC6!st&8G!%?7-SC7f0!tp%Q!#9Wx~Q6KQ!#~a+!#9WG!#x-$Bx!#9LWDQB!#~p+Bz!wB$!#9:8UQBT!+Fe+!xS46TQC0!xS+!%c%3!#6e%3G!#9%6S!#3Y-8!#3Y/8p+01J!#3Y1J!#9%3C9!s>$!y?2C9O!$jz-AQB|O2QC5!#7d,B}!#7q3!u,&@sQBv!$u3$F!#9Z1p+01H!#?p%Q1C!'k_1!#;'&1!'jI2!s?$!#9x%Q!&}h3!#6:&!&}k3!s]4!&}q&!s?-!&}w,!s</!#FH&!$>}~!$>}2@4!#{C+WQB7O!#zd,nO2SC!#Js3@!&Xm%C;QA\QA]O4SC<!s]-20O2SC=!s]05NQA`QAa!#mU-B?Q5QQ@o!#L8P!#Mk'!/D;4B;O4QB!&nA3?!'O5%C>!#|o&!uZ/oO2SC?!tC9@!$?5%C@QASQATO4SCA!$>M0!#gN$!#>{%+01S!#Lo%R!#{7N!/GA%!#M/1P!#M/3P!#M/GQ!#{4l!#^#&ANp!#^#3!'u:5!sK$!|Y;L!sD%!|Y:K!|Y;!s]0!|Y/!s?&!|Y2!s<'!|Y+!tZ8M!sQ$!tZ;L!tZ;!s]0!tZ/!s?&!tZ2!s<'!~3~!~3:A]!~3+C:QC@!}T/2O2SCB!{Q4!0&+%CCQB6!~e$SCD!s]/4O2SC!%`/05NQB9QC>!%<p7@!/@b%CFQ5Q!~X$!~DXU!~D4C!&y5-21O2SC!%a:1UQ?!'<e%CHQAW!~v$!sZ/3O2SCI!tP9?z!s`&JQB>QB?O4SCK!~Q0!~h&!~Q,W!~Q&V!~QOU!~Q8T!~Q4T!~QHU!$-_~!$-_/!+RN+!$5A&B6QB8!#6w5!xB5Op!#ui$!#r<0!$5&%!#^z1B:!#^k%N!$&q5!&O4&BBO2!$5T5B=!$$L+B@QA6Q!$3Y0!#4|$O!#4|%M!#4|,!#3/3!u%%!~P&~!wZ&O!'g;,!sx$!'g>/!sH&5Q<6!sC%1!sC57Q<8!sC19!sC,:Q<;!sC<<Q<=!sC,!ta/>Q<?!s@+!#5U/!#573P!#57:!w8$P!#575!s?&!#571!s<'!#57~!#578B7!#57+BQCJ!~=/6O2SCL!zE3A!%KG%CMQC?QC@O4SC!$zX-28O2SC!#4u05NQCGQCH!#578K!sw&PQ5QQC>!#57Y!+6|4CC!te/5O2SCQ!tK4l!tK&RQC:QC!#5717O2SC!#p:9A!,gd$SCTQC=QCFO4SCU!#57/!#5N%!|@,[!#57%Z!#57NY!#577X!#573X!#57GY!#57~!#57-@M!#57'B6!u~$!yE$AO4QCG!xBCOp!#D$$!#57/!#9w%!#572!xo+RO1O1SCV!#5F%R!#5F4C>!sc0!w-1!0P[&2!#FX%!zAMCV!#Gd07!#>l%<O4Q!#I51CF!#I5'!$0m/K!#I5'!y@%T!#6Z%S!#6Z%!+:l&!#QY$!'vT&!s@%!#6B0R!#6B3R!#6B+S!#6B3R!#6B+S!#5}3R!#6B+!sC8!#6B&S!#6B0R!#6B+SO!'vx6!uP%!td+T!td4S!td,T!tG4S!td,!sC8!td'T!td1S!td,TO!'w>=!sG%!#7~9!#?C$!#7~5!s?&!#7~1!s<'!#7~~!#7~8C@!#7~+LQC!$Ma-2:O2SC!$K^3B6!#4~%XQCIQCJO4SCY!s]/<O2SCZ!s]05NQCQQCR!#7~7A!%YO%C[Q5QQC!%3iZ!+='4C!$i7-29O2SC!$i73A!'xx%C]QCBQCC!#7~0;O2SC!0Dq9B>!s`&_QCEQCPO4SC`!#7~/!#8=%!}d,_!#7~%^!#7~N]!#7~7\!#7~3\!#7~G!+=C~!+=C/AT!#7~'C?!u~$!yE$KO4QCQ!xBCOp!#IU$!#7~/!#<f%!#7~;V!#7~$a!#7~%V!#7~5!%?s>V!#7~'!#L,$!#7~Ma!z51@!#A[%DO4Q!#O$1CP!#O$'!#7~-!#8:%!y@,X!#7~%W!#7~%U!#7~2!#5Y'U!#5v+V!#5v3V!#5v+W!#5Y3V!#5v+!sC8!#5v&W!#5v0V!#5v+WO!'yO4!u+%!tE+X!t$4W!tE,!sC8!tE'X!tE1W!tE,!+=t'!#7;8X!#7;:Y!sD%!#7;4!s?&!#7;1!s<'!#7;~!#7;9J!#7;+WQC!'l6-2>O2SC!'jR3C!$vF%CcQCSQCTO4SC!'jR-2@O2SC!'B105NQC\QC]!#7;7B!%k4%CfQ5!#7`$!#7;W!+>34CX!te/=O2SC!0`v3C:!tK&hQCLQCM!#7;0?O2SCi!tP9C=!s`&jQCOQC[O4SCk!#7;0!#7R$!|y,c!#7;%b!#7;Na!#7;7`!#7;3`!#7;G!+>H~!+>H/B?!#7;+I!u~$!yE$!s6$!$6KH!+>K2!#;{%!#7;;Z!#7;$l!#7;%Z!#7;5R!#7;=Z!#7;'C!#7;Rl!z51J!#@p%NO4Q!#Q+1C[!#Q+'!#7;-!#7O%!y@,\!#7;%[!#7;%Y!#7;;Y!#5W+Z!#5:3Z!#5W+[!sC7!#5W&[!#5W0Z!#5W+[O!'{u2!te%!s~+\!s~4[!s~,\!s~1[!s~,!+?-%!#6U8\!#6U:]!sD%!#6U4!s?&!#6U1!s<'!#6U~!#6U9T!#6U+bQC!&FM-2BO2SC!&b/3CI!#3U%nQC^QC_!#470DO2SC!&b/05NQCgQCh!#6R7C!$l@%CpQ5QQC]!#6RY!+??4Cc!te/AO2SC!0n93C!$oh%CrQCWQCX!uA1CO2SCs!tP9C!%4+%CtQCZQCfO4SCu!#6R0!#6i$!|8,g!#6R%f!#6RNe!#6R7d!#6R3d!#6RG!+?Q~!+?Q/C!$mY+CS!u~$!yB$`O4QCg!xBCOp!#J,$!#6R0L!#L%,!#6R5^!#6R$v!#6R%^!#6R5!$aN>^!#6R+!%0cQCv!z51T!#@/%YO4Q!#OX1Cf!#OX'!#6R-!#6f%!y@,`!#6R%_!#6R%!+@r4!#4p&]!#55+^!#553^!#55+_!#550^!#55+_!#55+!s_+_!s_,`!s_1_!s_,!+@['!#5l4`!#5l:a!sD%!#5l4!s?&!#5l1!s<'!#5l~!#5l9_!#5l+mQCt!~u/FO2SC!&2y3C!#cX&xQCiQCjO4SC!&2y-2HO2SC!&2y3CqQCr!#5o8!'D?%C{Q5QQCh!#5oY!+@G4Cn!te/EO2SC|!tK4L!tK&}QCbQCcO4SC!&3%-2GO2SD!&$[7UQC!'oW%D1QCeQCpO4SD2!#5r0!#61$!{X,k!#5r%j!#5rNi!#5r7h!#5r3h!#5rG!+@\~!+@\/CP!#5r+^!u~$!yH$kO4Q!#:@2!xE5Op!#Hd$!#5r0W!#J`,!#5r5bO1O1SD3!#5r%b!#5r5h!#5r=b!#5r+M!zDQD3!z81_!#?L%dO4Q!#N71Cp!#N7'!#5r/!#M~+!y@%d!#5r%c!#5r%a!#5r;a!#4t+b!#4t0b!#4t+c!#4t<c!#4t:d!sD%!#4t4!s?&!#4t1!s<'!w7%g03`\!#=K&!tp,eO1Q2nQ;4f2Q1fQ4pQ2X!s%u:!'LD3!s$KSD4Q4p!|e$!+4<$nO2SD5Q1IQ2ng03bFSD6!'CM%!{p%bg03bfSD7Q1CQ!sP'QD6QD4O1SD8O2SD9!#9o$!sD+:oO2SD:!vD$cQSD;QD5QD9!s+$:g03d:SD<!s4$5Q2Rp-0QD5O2O3g03d`SD=!$?G&IQ1Nf!$B<$<!s4%Q1Ng03eESD>Q8D!&NG%!$I,&2n!s%$!%Ss$nO2QD8Q:og03ecSD?!un$!s~%N!u6$6!t+0!s1,4p!sj&!v$'!s>%SD@QD4Q:o!sD&:oO2O<O<O6!+9T/p+01!{@$M!$@}'4g03fHSDAQ1Z!y>,!v<$fh!s4'6Q!,\+';4!+5R&<!#3$%SDBO3e!,aJ%hg03hcSDC!z=+!,Ba/!&_E$!%mh=;Q1;Q8hO1SDDO1SDEO1SDF!%mx%D!%]X$DGO2SDHO!%mx5DFO2SD!-n?+DJ!%mx:!sf$D!-n?>DHO2O2QDJ!$\i%D!-n?2!sG%SD!/a\&!s6$!%lv&DK!t+$!%mx0!tC+!%mx>DGO3O3SDL!%mx+!s9$!t$+LQDI!'^F~!'^F8C!&LV+!#='+UQC!$#T%D!#lb/KO2SDN!#7Z2C!'1c%DOQCoQC{O!#Ly/MO2SDP!sZ05NQCwQCx!#@K8!#mX%DQQ5QQCn!#@KY!/V=&!#99+D1!te/JO2SDR!tK4!,+N%DSQCsQC!+gU02LO2SD!0YT9C!+ZN%DUQC|QC}O4SDV!#@H0!#C6$!#:-'20!#@H%o!#@HNn!#@H7m!#@H3m!#@HGn!&:2iD!-s4BC!&/G+Ce!#F6$!#UA'C{!#U;&SDXO4Q!#GH2!xS5Op!#Rs$!#4W%Y!#@\'i!#W,,!#@\5!,t5$DZ!#@\%g!#@\5n!#@\=g!#@\+_!x5%SD[!#@_KZ!#@_0pO4!yz$uO4Q!#Gl'C~!#@Q0!#VX&SD\!#@T&i!#@T%h!#@T%f!%xxH2!s;@!s%$D!%n4,SD]!#=^4!-mm3SD!-u_&D!-u_$D!-u_0!&8w-!sd$!%xz8!t:$2O3QDGO4SD!-ui0!w$JD!0$6'Db!v~7!v_%SD!#I#$!xM'!'1'3@;O1SDdO1SDe!u\,fO2SDg!w<3!%nV1D`O2SDhO!%nV1NO2QDh!%nV2D!-v8AD!-v8'DiO!%nV,!s^$Di!%yIVCX!}9,q!#O1$C|QC~!#8H/!z{:!}$%h!}$+!00='!#Nd%!}$<hO!%m>+h!|}6t!|}>h!|},!#OX%SDk!x{9!&Fn$!#3]&!#3L0C!%bf0!#bW'SDl!|b'jQ!xL%i!xL&g!#73$!#54$_!#=1$!%xo,DWQ!y^'!y+5Q!':FS;!sP7!sM-8!/vG+Dm!}3/!/jA/!s$7SDo!}V'o!}V%pQ7nQ!/m;'!+${-!st$!&Cj8DmO1SDqO!%xu+Dq!%xh%!s<%SDrO4SDs!}o&!v;'!%u3$!/lm$DYQDIO3SDt!}292=O1SD!+YR+DvO2SDw!sS4;Q!}O/xO2SDy!$_C1Dz!}`CpO2SD{!}`2DgO2QD{!}`4p!}`Bs!}`+|!}`0pO1QD|!%y8;!{1;!#4m%!{12!zj-!$yK$!zi8!%yF&Dt!%y,%Dg!%yF+Dr!%yF,Dg!%yF6DzQ81QDtQDfQDvQDx!%yF%Dr!#Ke&v!%yF'Dx!%yF%DtQ!%yF-!x]&j!x]$f0!%yF-!sA%!#3U'!+VA&!sP-!#`5~!#`51{!#Fv+NQDU!#Cn-OO2SD}!s[1UQC!'5h%D~QCzQDMO4SE0!s]/QO2SE!,nw05NQDRQDS!#Fh8!'7C%E2Q5QQC!%][Y22!{q$E!#X~0DO!th/NO2SE!+S+3C!&CN%E5QD0QD1O4SE!&[N-2PO2SE!'Ae9C!,aY%E8!sV,IO2SE9QDQO4SE:!#F{0!#G:%E;!#F~+4!#F~$23!#F~M22!#8c$SE<!#G%021!#G%2!s8,!#G%>22!#`K~!#`K/h!#<n+o!v+$Q!#fS'DM!#J=+Q!#K]2!xi5!|M$!+Q0'E=!#<|'s!#h?,!#<|5kO!#<|+k!#<|5x!#<|=k!#<|+j!zh?!#4n%{!#?=$D2O4QE!$Xh0DQQCm!#?g$!#=//!#gT$!y6+1m!#4|$f1QDwQ!#842p+01l!#5Z%!+N`$O3i2|2K!'jG$|!/rC+!#3{0i!#3{-SE>!'9|-DFO!'9|&DF!&H|%D!{;$?O3SE@dSEAQE@!&HE%E?Q1!%s&,!&IS+O!tj&!#Ni%f0O2SEB!':20DF!/rl0!sd%!x8$DFO2SEC!%li0!t+2!+:S,EDQDFf1O3SEEQ1IQ!s6$O2!'7|3!s^$!+$,$SEF!sa%!%$V$If0!tC&H!tn&0QEFQ>bQEF!'7|8O!|m$!sr&Ip!$L,$!#\h$!s+$!%o?+EJO6!td$F!v|&!#[k&!ta+o!{,+KQ=xO2SEL!zA$!#[G/1k!u@220!tL&MO1SENO2SEO!$w<+O2SEPO!&bF6!so+EKO2SEQ!sZ1!+T}%!sT/EQ!+:Z%QER!#[>+EL!s5&!#[-$EKQ>2O3SESQ7OQEK!+:C3ESQER!#Z{~!#Z{8DQ!#;''!#7n+UQC!&j^%E!$J}/TO2SEU!#3{2C!1nC%EVQDPQE2O4SEW!s]/VO2SE!+zY05NQD}QD~!#;<8!,#5%EYQ5QQDO!#;<Y7!#D3%!#;9+E!%sG-2SO2SEZ!tK4!&6a%E[QDTQD!'c-$!sZ+UO2SE!$6v9C!$jp%E]QE4QE5O4SE!+R20!#>#%!#:~+9!#:~%8!#:~N7!#Z~626!#:{36!#:{G7!#Z~iE_!wd=!s+$Cn!#:{'E9!#A#$!#a''E2!#`}&SE`O4SEaQ!#B<2!xV1EN!#:o'!#BG$!#:o:20!#:o+!~p&!s$%SE!$Bq&DO!#:r<20!#:r+{O4SEc!#:uBDQO4!yP$VO4Q!#B0'E6!#:g0!#ap&O4SEdO4SEep+022QDwp!#66$B!#5O%!+>|I!s24D!&Ic,!#Ly%Ef!s95g!#Oc%EgO2O3SEh!#Z;/!#Oc-!sd$!#Oc+!#O~/!&IW&=wO4SEi!&l75!x?EP!x?3EbQ!w4,E!%R{$22!#OT6!#Oy+EjO2SEk!vb3!#OC1EhO2SEl!#OC2wO2QEl!#OC2Eh!#OC@!ue$O4O2SEm!#OC-!s^$Em!#Y}Wt!|8+DR!#Hv$E4QE6O4SEnQ!#H=15]Q!#Gw%!{i<!v:$!{i&1!{i0!#e6&DU!{i>1!{i,}O4SEp!{iD!~:&E`O4!xe,E0!{i1!#lv&O4SEqO4SErp+023Q!x,%2!x,%20!#Y^0!#<;%N!+?N$EP!&l#,EMQ!&l#~!&l#4DS!#<%+1QEYO4QE\QE!+O9-2WO2SE!$=<05NQE7!#:%$!#;A'E[Q5Q!#9c%!#;0U!&RL&!#;0,TO4QEUQEWO4QE!,8E9D!%#f%Et!#<{+!#:L-N!#<j'!}3%:!#:L%9!#:LN8!#:L77!#:L37!#:LG8!#:Lju!#4P3!|h4!w72!#Cv&f0!#D@-!w:'!}:'EoQ!|/,Eq!vW%!{;:!&jG0!-J~'1XQ1[O1SEvQ2hQEvQ!#|B&20f!-Jj-Ew!th$[g03icSEx!sH&g03jgSEy!sP'Q5>Q1Y!'IW/!#F9+I!uB,SEzO2SE{!v|%SE|O3O2Q2A!t[&}!%?01!tI$Q!tD&Q;4g03kdSE~QE{O1O3SF0O2SF!+I='SF!#IP&;WQ!s2%2UQE~!tZ-M!#H8/F3O1SF4Q2UQ1]Q!v&6!-[Q3!t]0f0!u5$!u,3SF5QF1O3i2}1l!th$}Q!+#%1!t9'f0QF1!sg4Q!uI,Q2R!sS$!tH,1oQ;4QF4O3O2SF6O2!t}+!s@%!x&,F7f:O6Q!wl@F3!wQ&F8g03mCSF9QF3!$&s$[Q;\!#JY$!v841oQ;[!t9/:!tq3[QF8!v<8QF6!#L/%!s|8J!s|/;!s|3J!s|B;]Q!-C&$]QEvg03nnSF<!t',]!v$+F8O5SF=!t[0!s5$QEv!#M4+Eu!}uQE{!}aDSF>!}d;!#ky?2!s51!#l?4!s;+;Q:gO1SF?!#Bb,F!2Gy3!s$3SFA!#C,%FAO2O3SFBg040\Q3F!#Bl%!,%@-F@!#C/;!tF$2O3Q;@O4SFC!#C/%!um'2J!um'QF!#4Q$SFD!#Ap/FBO2SFE!#Ap1EkO2QFEO3dSFF!#As/FB!#As&SFG!#Av8!tT$O4O2SF!-Z4/!sa$FH!sa$Ig041HSFJQ1TQ2C!~B&!yH,E|QF0Q1[!'Eu6!y$5!s+-C{!#BH+!#fa%D}QE0O4SFKQE1!#8^F!#Vl%2Q2!2Y]0FLO2SFM!z4'!#fc&!#C'1E!$A-%!sf&!#Bw%F!$/h&E2!z}'<O2!#M7$FO!#B^C!#D`,!{|,E:QA6Q!#e4$SFP!#e7&!#l[$EkQ4oO3SFQ!xy&BO5!#<W$pB!'EQ,FDO2SFR!'EQ$FRO1O;g0439SFS!$?n121!|I&nQEz!~A%!$9F2Zp+01Y!$9F&SFTO8!%c@3{!sg+21O3!#8-'DB!'`K+Ez!'`B&3O4Q:sQ2U!#8Y+1Q:kO2SFU!s6+;!z%$V!sf,FL!sf&SFWQE~QFMO1SFXQ:sQ1:!ss%!$CE$SFY!sl'O1!s0-:kQ;4!#\1%F!0JK&!sE+O2!,L_2:jQ:w!,LWa:|Q:FQ:z!,K{Q;1Q:~O!,KkA!uF$O3eO8SFZ!#=?%FW!#<w%!'de/!{b'3!#_P$F[!{e/\!vu+]f!%ch&}Q2R!su%O2QFXg045=QFL!0:Mx!0El-DFO2SF^!+Vo&F_!%bNB!%b/,!09q]!0EB0!v;-`O3SFa!&VkGFa!&Xf1!%ceQEHQC4Q1!09^/!tX-bO2Q1IQFb!3+>+!%cf=F[!%cf$F[f4p!%/W$!yT&2O6!yX&!}2/QFW!}m+1Q;4QFXO3!%kf%!sN'2!sN$]O3Q1[!#N~~!#N~2E2!#N~+UQE!+K4-2X!#oX'!#8D'E9!#OR+TO!#aL/Z!sT25NQEZQE[!#OI/tQ5QQD~!#OIY!-rm&!#OI,VO4QE!-Gl3C!%Mt$!#Pr&!tu/Y!uK3!sZ'D!2/g$!sP,RO2SFc!#R2$!#Oy-!#c^%!#Oy+=!#Oy%<!#OyN;!#Oy7:!#Oy3:!#OyG;!#OyiFd!#Z8E!,e2+DP!v%$!#>c+ET!#f^+SFeQ!#h%2!xJ1!#>|14!#>|3f!#Pj+!#hV%!#>y2!y2+4O!#Z~+4!#?,/!$iD&D~!tE1!wU04!#Z~'DMO4SFh!#?FBE2!yv&:O4QF!2T_0EY!#V6&!#[4/!#~|%!v:%i!yR%6!#EG%5!yR/!wS$J!#vl&6Q!$Pm$F]O2O1SF!1L=&NQFjQFjO3g0471SFkQ!#?V$3!s'$Q:j!#=u,!2oY&SFlp+01mg048ZSFm!so&D6!#LD'1SFnQFnO3SFo!sD&!wW&!w_+3SFpQ!$Ty+]!#7[$!$Sx-!s9+!t'$>Q?S!$T~1Fn!sV0!t#&1SFqQ!$T}MD!'vT'!tr+!vR%!#SJ+<SFrQFnQFqQFrO<SFsf0O4SFtQFp!#<`[!#;^-!#;GD!/4#'!+f$PCQ6X!0Ji$!#:Q%Q:iQ<nO2SFuO2!#::7:!/R}$!/Ti$!#E%%i2~4LEN!&qb$~!ss&:jO2eSFv!#{D%!wT$!sA$kQ:jf0O2Q8|!~r&;QD7!sA+QF!tN$w!/m1$Fx!s?,!}k-y!/kZ$!y7,D!x,0D!y,,1D!+'S$!y31SFzQFwQFyg049A!xx,!s%,k!x~:!s1/k!sS&!y#$g049g!s7%g04:JQ1!+9k%!#IS'!+8?&:j!/:z+:jO2!v:$!yr&FrOBSF{Q8|Q8|!sJ&8|O2O<Q!yf$!/mz1Q!yrX!0UE-!&xn?!,l5$|Q!#A}$|Q6K!+hJ,!z$Qf1Q8r!z$&kQFu!x<,!xv&!z&6!/[o%!z&0!s+$!/[m-~O4QFxeQFnf0O6SF}!z//g04:nSF~Q21!z4%3!z/,8!1e|'w!wM$SG0Q1DQFwQ1}O2SG1O2SG2Q:HO2!sR&!sG&y!sG&3O2SG4!sG$g04<RQ!sT$Q!s9$QD;QG0QG1!s+$3QD<!s/$0!$c7%G0!$M;$!z~<!z^'QF{Q1}Q1}!#3|&}O2O<O6QD>Q:HO1O6Q!#3n&!&,1\M!#HsLg04=:!yI9!#I4U<o!#4k/!#HnA|!#Ia+!,sa+|O2!/jv+7!/hZ:4!/mr$!zrJB012n!vp,:NQC4!yE0!#6#$:qO2SG5!{;+G5!{;-!wo$!/hG,!{G5!s+$n!/fs$!#6T&+01]!{U%5!{U-!{I$!{&&!#;~$G6eQG6!{[+G7O9Q1V!#=3&!#If%3Q:kQFl!/t$$4=^SG8!#Cw%!#W9%:k!#Pr55!#AX1!#=l&G9p+01mO6!#Df+4!t7&!sp$G9!t7&?GSG:!sH&5!t296!t2;;p+020!#Tw3wQ:jQ:xQFmQFoQFpQFsf2O4QFpQ;!$4[$~O8Q;5eSG<Q;5!~`$:Q;!#K|$]Q2h!#iE+7f0!#@z%!te58!te;=!/Ng$!/gj'fAQ:k!&'D+O6!&G3$!v,&!uk$G;!#ez$!s8$6!u}97!t>9!#N_%RQ1[f0O2SG>!#OU$f!#X<&7!t/$=O3O3!vN%!#Z]$!s~+9!#Fc2G?!s=$O3SG@f1!#FX59!#FX,9!#FX'SGA!'6M+!#FJ09!$:Q%GBQ:SQD!0A6&G?O2f7!&Hf0pQG?!,'A$GCQG@!&/u-!ta%D!$O[1GE!&=X'!uP3:!uP4F!s=$O3SGGf!&=62GCQ6TQC6QC7f0QGFQ2y!#5xX!#Wm-!#VAD!,0>'!-'`FEHQ1I!0t>$!uL-!,8$$!#3:-!$=B';!#[J$GIf<O2SGJ!#3-$O!&5'5GC!&5'8!vq'G!#tC,!t$$O3SGKQ!&E\&GK!wq0!sD$L!wq3M!$=1/AQGGO2!xa$F!xa&N!&4S,!#P[,9O2SGOfaO6!1}D$1:QGBO2SGPf4f3O>i303Em'pB2130i312m0!s2$1i322MI!s2$2i332W!vp$33i342MU!s2$4i353LEN!s3$5!#XK';4!#u]+F\!z~$3!tk,i363MR2!sZ$6OB!s;$jQEOQ>bQEM!$Ar7F[!#Z8$!,%b9!sk'!s+$|!s+-S!s21012|!w{&E>!&F\$!$Er:EB!&GB-!$EQ1EC!&GA-EEQ1DQDFQE!0A,+!$DS%D!s^%2SGQ!sp&0QEFQ!$Cf$!sZ%!$Cf/!$xS12}!$x;%2}O2O3SGRO2SG!0gI1!#3i%}O2SG!#65'SGU!$x;:!sf$G!/wr/!#Tk/E!sH$O2QGU!yE'TO!$x;0!sG%SGV!$x;%G!0gT-GV!t+$!$x;0!tC+!$x;>G!0gT$GW!$x;+G!0gT-GWQGT!$D>/E_Q!$8u'yp!$8uh!s%22|!#td,GXO!#tw2GY!s95Z!#u2%GZ!w}%[!$99;!sd$!$lN8!t:$2O3QGRO4SG\!$99V!x$$3UO4SG]!$9<<SG^p!$9?7!$9B$d!uQ/_O2SG`p!$9D@G[O2SG!'~w2DyO2QG!'~w3G[!$9D@G!1Y@'G!'~w/!s^$G!'~w9!$68&!ty%!$689!yf$!$hp,E_Q!v$'!uY5!yd4!#{H,!yU>!s%9!sY'8T!vz/c!y`3!sC/d!s95e!y}'e!y}%fQ!0at7!sa$!yz&!0ag$GcO1SGgQ!0ag$G!$@w$GhO2SG!$@8&!v#'!$>xCGfO2SGj!xZ2G`O2QGj!xZ4f!xZB!$>x'Gk!xZ0fO1QGkO!+zp@!$%g4G]!$%Q=Gl!y:$f0!y9<!0a|&G`!0a|+GhO3O3QEkQ9uQG_QEj!vb$h!#PD%EjO2O5O4!$4p2!$,T'!$4Q&!#xG&f0!$/Y@GT!$/Y%Gm!$,a82!$2E1QE~QGTO1SGnO3SGoO2SG!+YA+Gq!$3z+!s2%2UQGn!$3Z+F5Q!sU+!$2g>Gp!tY5G!+YR/!$2g6GnO3O2SGrO2Q!$2O%GmQF9!u$$!$1|9!$1d6!v';Gr!$1d2!$1L6!sdA!$1L/Q!$1G8GmO5SGs!t>0!s5$!$1G2!y{&!$0N6FBQ!$--'!sM'!$--,G!|{%SGtQFFQFGQFIQ!$+];GmQGo!$+]D!$+04G]!$'M'FNQ!$&g+!$&++!$%vAGtO2SGu!$%v$GuO1O;Q!$%q>!&TK$oQ!$%R<!#G'$!$%R:2}!#P:'v!$%U0FUQFVQGvQGvQFZQ!#},$GvO2!#wk6Gv!#wk0!ss$!#wk5!sN$!#wk'!#p_4!#o|4G]!#oD'FgQ!#n9+!#m:UGvO2SGwO1SGxO!#m=&GxQGxO3Q!#m85Gvp+01mQFvQF}Q!#WQ=!ud&!#WL5!si&!#Vz<!s`&!#Vu/!s[$20Q!#UiGGw!#U7Sv!#U72!w\'!#T^9v!#T^+GDf1Q!#Sc$!#SG'GT!#S?'!#R_4!z<%:O3SGy!#RE6!&sK,!#RE]!#R:@^!15X/!#RoH!,\~$!$&_'!#RoFGQQ!,X{$GH!#R`0Q!#RJ;3G!#RJ-!&e|-GLQ!#QY4yO2Q!#QN/!#Q?'!#Q4&pB213!#Q#%!s+$!#O~$!tF$34p!#Pf3Gv!#PY-p!#PR/OB!#OoN!3iR/1f0!$2S%!sJ%9!sr,i373SOK!t9$7i383_H5pB0138i393_H4!s3$9i3:2BA!s2$:!#nL$!&gg'1012!#9^%!tI$Si3;3_H!vJ$3;!sS+1!sS;<3_H2!sS$<!sSE=3_H1!sS$=!sSE>3_H!s3$3>!sSC!uJE?2_H!sr$?!sR?!#UX$@3AB!xX%@!s9$!&uS;!wl:{!wl3Q@TQ>bQ@B!#V>7Ajfa!#V;:Q@S!s`$Q!s`9if~!#VuBQ?oQ6<Q?nQ6WQ6\f0Q@Qf{!s\'!#WG3Q!ub-!s2%!+}$A!uz:!sJ%9OBi3A2A!t0$3AQ>Ef0O6i3B2A!|S%!tI%!,`$%!|9,!s-%Q<uQ6<Q<t!u1+=gfL!u17i3C3RD!#[=$C!{Y%!z~%i3D2U!tx$3D!y[C!{'I!z|I!zui!zoIQ;DQ6<Q;B!vE+;Q!1gt$!vE,i3E4USR7!v@$Ei3F3B!s3&Fi3G3RD!wh%Gp!xT+3G!v{,H2I!#_+$!2[E$!1]f$!1Dg0!,d;4J!sR'212aQ7QQ8w!#5p%!1$oA!yh:!sJ%!|d/6gg04A!1JX%!,e+c!1]y,!,d;DQ1NQ8sQ!,c~0Q!1Zw&!s+$!}B6i3I4EXITpB213I!$<&p26!02~'5f4fXQ27!0tA'3fR!03k$2dO1f1!1ze&!#YI$g04B[O2SGz!2Sg0fCfBOOfAQ2@!1v6$!$8}Ff?!$8z3f>!$8w/!s5,!$8t;f?!%17l26!1F{0Q27!2Ss8fEfDQGz!2Ss0f<f;OOf:Q6rf9Q2Bf7!uz&!xK$!#>G+0132i3J3USR!s3$Ji3K2B!s2%Ki3L3SEQ!s3$Li3M2M!s?%M!tt$Ki3N2st!s8$Ni3O2fc!s2$Oi3P1F!s1$Pi3Q2t6!s2$Qi3R2t!#=z$Ri3S2t!tM%Si3T2t!#=L$Ti3U3s1!#<W$Ui3V3s1!#<7$Vi3W2s!#5r$Wi3X2s8!s2$Xi3Y2s7!s2$Yi3Z2s!t0%Zi3[2s!t0%[i3\2s!t0%\i3]2s!#>5$]i3^2a!sb%^i3_2a!tx%_i3`2a!sn%`i3a2a!sn%ai3b2a!sn%bi3c2a!sn%ci3d2a!u'%di3e2a!u&%ei3f2s!s>%fi3g2t!sV%gi3h2t!s>%hi3i2t!sV%ii3j2tp!s2$ji3k2g!s2%ki3l2s!s2%li3m2ra!s2$mo").
Qed.
(* [comment removed for export] *)
Lemma rseq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m0 m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  munch rseqW m0 m -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a778) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch rseqW m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 (wz (c_seq (ctx st))) a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a74c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until m. intros MR SEQ MI MU WM. unfold rseqW in *.
  set (q := c_seq (ctx st)) in *.
  pose proof MR as (_ & (_ & _ & _ & US & _ & C6) & _).
  unfold RCTX, RMLOCK in *. atop_facts. unfold ctx_tail_cells in C6.
  replace (602928 + 912) with 603840 in C6 by reflexivity. replace (602928 + 848) with 603776 in US by reflexivity.
  (* [comment removed for export] *)
  assert (TL : forall (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> rmrep stj mj -> ctx_tail_cells stj = ctx_tail_cells st -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mj ->
    munch [(602928 + 848, 602928 + 913)]%Z m0 mj -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 mj ->
    evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 602920) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1a778) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch [(602928 + 848, 602928 + 913)]%Z m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (upd_ctx (set_seq ns) stj) m')
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 255) (Z_to_bv 64 ns) a7 s2 s3 s4 s5 (Z_to_bv 64 602920) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x1a770) fc None mj (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))).
  { intros mj stj ns NS MRj CTj MIj MUj WMj.
    pose proof MRj as (_ & (_ & _ & _ & _ & _ & C6j) & _). rewrite CTj in C6j. unfold ctx_tail_cells in C6j. unfold RCTX in C6j.
    replace (602928 + 912) with 603840 in C6j by reflexivity.
    pose proof (rw_cells_store_ok_at (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (602920 + 920)) C6j eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    (* [comment removed for export] *)
    step. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (rmrep_set_seq stj mX ns MRj NS) as MR1; unfold RCTX in MR1 end.
    rraw_store_finish0 (602928 + 912) [b8 ns] MUj WMj SOK.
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
    pose proof (munch_refl [(602928 + 848, 602928 + 880)]%Z m) as MUz. pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WMz.
    step. fix_lit_store. step. fix_lit_store. step. fix_lit_store. step. fix_lit_store.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (UZ : u8arr (run_segments psegs rc_inp rc_sp rc_mb) mX 603776 (zeros 32));
    [ apply (u8arr_of_rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 603776 32);
      lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 603776 _ |- _ =>
        apply (rw_cells_congr (run_segments psegs rc_inp rc_sp rc_mb) mX 603776 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 32 (zeros 32)]); [reflexivity| reflexivity| cbn; split; [reflexivity| exact I]| exact H] end |] end.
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
              F (Z_to_bv 64 0x1a778) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq (account_bounce sc st)) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1a498) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. Import MM06.F_ntf_C. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM09. Import MM09. Import MM09.F_am_D.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM20.RF_ntf_C. Import PM15. Import PM15.RF_am_A.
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
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19c38) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until pv. intros MR MI FMH MSh HN HP MSn MSp SELF FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_slot_bounds st m h MR MSh) as (HB0 & HB1 & HB2 & _).
  pose proof (rmeta_slot_bounds st m nx MR MSn) as (NB0 & NB1 & NB2 & _).
  pose proof (rmeta_slot_bounds st m pv MR MSp) as (PB0 & PB1 & PB2 & _).
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite FMH in C1.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (conc st h, conc st h + 40); (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40); (602928, 602928 + 928)]%Z m) as MU.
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602928 _ |- _ => exact H end.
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
    change (conc st h) with (conc (set_head LFree None st) h). change (Z_to_bv 64 602776) with (Z_to_bv 64 RSSP_GUARD).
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602928 _ |- _ => exact H end.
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
    change (conc st h) with (conc (set_head LFree (Some nx) st2) h). change (Z_to_bv 64 602776) with (Z_to_bv 64 RSSP_GUARD).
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
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19c38) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
  change (Z_to_bv 64 602776) with (Z_to_bv 64 RSSP_GUARD). change (Z_to_bv 64 602920) with (Z_to_bv 64 RMLOCK).
  eapply (ram_b0 sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc m junk lo _ st q);
    [exact MR | exact MI | exact MSq | lia | exact FR | exact ST | atop_facts; lia | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ram_disp0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) = 0 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                                   s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19c8c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19c38) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. Import MM07.F_am_K. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM10. Import MM10. Import MM10.F_am_E.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM15. Import PM15.RF_am_A.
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
        F (Z_to_bv 64 0x20234) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
             F (Z_to_bv 64 0x19c38) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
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
          F (Z_to_bv 64 0x19b84) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602928 _ |- _ => exact H end.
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 602928 _ |- _ => exact H end.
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
