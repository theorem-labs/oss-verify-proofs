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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PImg.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM03.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM18.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM20.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RASlot_W2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RASlot_W4.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM10.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM13 () := KReplay.lz_vm "#%@+I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t6u!t1&:!s,%Tree3memC:!uGuUnpW7PlainU8:R!t>%Rep5rmrepI!w,+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yH>Z01C!w]~loc5c_seq!t3~lloc3ctx!ux>t!ux@2I!sD?0!u1~lloc7bounces!t5~lloc9unmap!wQz3Lib3Mem7mem_inv!#3A:?!s<23Run<run_segments!|`~!|`$4PImg5psegsC8!#3+tRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!y>z5Frame:munch_reflC=!xb~!xb$M13:RASlot_W157CANSEC13SEQ5rseqW!u`~me5!u`$!vk~me:wmono!vk%!uA~e5!t6$!#9{19Datatypes6option00!#:E72eq!#6J~!s>$>account_!#6R$C!#B'?7Z_to_bv!#9-;3b2z!u#~lloc;is!tz%ingC!vT78eq_ind_rK!w<;4list!#:b-!sF3prod!#Dd-!sF81!u|=add!tKB1!z4z4Exec3evtI!#9FI>Riscv!sE+=machine_!#DG%!zV:x!zVx3Lib6MState2MS!}N~me3mkR!#<$u!zb&4MM159!#E`'2wzK!~`C2!#HQvCommon8PropExec7seg_ro!#HS~ainU8<!#HS%Kit_B>rmrep_seq_read!#B%}2waK!#6E:1I!}FA0C!|>Zov!uM$_bytes!xT<3nat!#PR-!sE71!y:D1!zp~!zp2b8!#7m~loc?sc_in!y,%ange!wf=bool00C!sF<andb!sD=negb!#7O<eq!sC>su!sC>ltb!v@~lloc:se!#=++!{=66!#;-$!#9?zStep<evt_step_genK!#Y^C1!#>|@D!#>|%_obligation_1K!#Y%?5Instr5instr06!sRHmsize!|[>!yf%2!#ZIH9bv!#Oi$t!#4f}3zxbK!t]H4tree02!sSO1!#5/Y:fetch_word!shZ8is_ecallI!xQM0!w]BDecodeC:d!s-$_any!#;}~!#;}%6v_addi!{CA9bv_signed!#BXY>!#BX&result00!vUA3Sem4core!sO=!#:YBaccess_report00K!u-i1K!t]h!~wB!uu,1!~$I4zext!x1A:bv_extrac!#^;>N!|aM6BvBase@le!#>]$_to!|_&!tU?6b!z-$I!#>k?!#@>[memory_!w3%!skZ@range_meets_vvar!yQj3!snj2!#7S}Azext!y='!xE$!x<A;bv_un!~x%!#=A~D!t3'_!#<T&add!|%Jsext!#6F~!#6F%9b_add!t;z!#R['8evt_done!#J&9x!#>Z3!#m&,!#H0~!#H006zxb_b8I4!#E7%9micromega:ZM!s1';!#EL$!tV$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula0!tZ7=Ring!t]+7!sQ'0C!su;5eKin!#4j<4uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#Oo<!v>%!t8J5!wL<8B!uN&C!yu@CZ!sT$Checker_sound!#G^A1!sxA=!sx0C!zQ<4f!#L$x!#X@3!#CA$w!#7J@8bv_swr!#}&>1Z!#}tB3Sem5alu32!#KmGaluop!#@KB!sz$low3!#[d~!#[d'w!vJ&!#7Cx8StepFast;sf_!#Pf&!#OdM;!tf~!tf$8sf_congT!wZE2w!#d,~ate6w0_lit!z0I64!y4~!y4'8alu!y6$!wyN8!sRN5!sRG;branch_cond05!#@lH6bv_ltu!yT~!yT01!t7~!t7$<sf_!u}&pc!#]6;4la!#[a{7ZBridgeA!#EI'lit_!t?$!t];6ltb_lt!sF<;lt_ge_cases!#n18or!$1#=3leb!#^b;sym!tf>eb_gt!#C|~M08<!#j,+A3=swrap32_small!th<>pow_pos_nonneg!uq=pow!vP84True!vR>:pow!t'&!#@@D6!sIE7!sIE3!u<=opp!{2=ones!x1=modulo!sF<9land_ones!#Gf?!#wt<9mod!ws&!sg59SatDivModCZ_mod!vp&!vw=!#Ez23!|BAge!tC+4Bool!s'$<andb_false_r!#6bM3!#4J~Fast7sf_btgt!}B89F!u#$i!#3,=7div_mod!sf83no!#3G<3mu!|Z=3di!$$A<=mod!|w$bou!ti>!sM$neg!sM25!xC$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#Gx?!#Oi/3!#J7C5Psatz!}f8!sO82!sOK4!~=>3Pol!#K{7!u>;!tDL5!sOK7!tLN1!~g@3!}kF7!teD3Op2!#PcF5!#7b75!|9$!#uK3!sC&proj2!#3==eb_le!#DA~!#DA%5!#\R$!#]k}F!#]k6_r!#L{~!#L{&!#Fm%!#6\M:!$&5~!$&53B!$&5$!$FH%_read!z+E4C3!#Rf$7tactics<f_equal_help!$Mr~!$Mr1;rregions_wf!tE~!tE39!vS%ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!#4D~8rw_cel!x:~!x:54RCTX!t>~!t>3?rctx_head!ua&!vny3Arr6u64arr!#k@~!#k@/7actives!#lY~!#lY0usage!va~r5u8!v`~!v`4:!$X#'!vc~!vc28!#;0%!t@~!t@2>ctx_tail!{h~!{h%:!x,$!$@m$!uT~M13;!s2%!$B7$!x4,_nth!#]N~!#]N&load_goal!t;~!t;$?sf_install!tC$!#RW~!#RW&!$Uby!#o95sltiu!#m|M5!te~!te'9alu!tg%!t;~!t;'6v_xori!#[x<lxor!$W1Abv_!#rQ$!veL6!uP~!uP'8alu!uRA8ltb_spec!#|S;8BoolSpec!#a4=8le!sl%!#6M~!#6M/;wz!$//'!#lZS1!#lZL!$Ha>6eqb_eq!#\n<eqb_n!$kvw!#SC5sub!z<N2!#RT~!#RT-!teJ!wf03!#qBN!#=Y~MM059!$hF'@!#n^,!#f@$!#=[|>!#=[$store_ok!zB=of_nat!#gr5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!$dH8!t_%fl!siEapp!$SZ;6length!#@y~!#@y1?!#Dk&_!tI&!zl:!$KXB!xK+!sfY<write_to_mem!$D3Q=Z_to_!$D8&!{-{Mem3le1!#SD~>!vc%!$FO$1'!#Bx~Fast=sf!}J&goal!#`]M7!th~!th$@!#Ez,!tp$C;!t?t!$w<38=!#a{,A3@!$e3&!$[p'!}K~M14!#{P,B37le1_li!$CTz!$ko$;!${<$!}0$!#4eA7!#6r%!#6EBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!us~me6insid!unC8or!#96$!#o`E6!ws~me;!$|D$!ws%!#59|=!%/Z%!},&!t7y!$70%<!$/K-!#`O~!#`O16RMLOCK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RASlot_W15.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. Import MM08.F_malloc_bigw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM05. Import MM05. Import MM05.ASlot_W15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. Import PM18. Import PM18.RMallocKit_A3. Import PM20. Import PM20.RF_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W4.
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
              F (Z_to_bv 64 0x1ba24) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (account_bounce sc st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1b770) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM13 ()) [] "#4S|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%vg002;Q!tn$2gS1;!te$!t]&<O1S1=Q1:O2S1>Q10Q11Q!td%?O1S1@g003LS1Ag0054g006]S1Bp,4RCa1p,2rcf1f0O4g008NS1Cg008iS1Dg009ES1Eg009cS1Fg00;HS1Gf2!tF%HO2g00<kS1IQ1Hg00=GS1J!vR'!v/$KO1S1LO1S1MO2!sU$=eS1NQ1CQ1DQ!t%$>CS1Of4f0O2S1PO2Q1IQ1PQ!sW%i201ipB1120Q!s]1?jS1Qf5!s]%R!s]&R!s]&!sX%g00ASS1Sg00C6g00Cog00EZ!uo&O1g00G;!s4/H[!s4+O4S1Tf4!u%$J;g00KcS1Uf5!s7$MeS1VQ1Uf5f5O3g00OHQ1Tf6!sC$Q0S1W!s5$f6O3Q1A!x+%RSS1X!wb'!yR$YO1S1ZO1pB1!zB$[!xg7!wm17f6O4S1\g00S5S1]Q1Af8g00SOS1^p,2scfAO2S1_O3S1`Q1SQ1Tf8O2S1aQ1]Q1:f6g00U=S1bQ19g00UcS1cg00V@S1d!sg%CO2O1O2O3S1eg00WkS1f!tY$bQ19Q1cQ!sO'D!sO%!sB$Vg00XIS1gg00XiS1h!wt$NO2S1ig00YIS1j!s9%g00YiS1kQ!y@,!s%8;Q!{K&!s5+!s+%!}2$lO1S1mO1S1n!zI%o!s,%pO1!s$7S1q!t=4;!s+1!|Y&rO1S1sO1S1tO1S1u!sj/vO2S1wQ1kQ!su&!tn5!u-+!su&xO1S1y!s2%z!sn'{!s,%|O2S1}!}+$ZFS1~Q1iO1S20O3S21fDf;O3Q!y_%Ef<!y|$ZfS22Q1Tg00\FS23g00]MS24!yB&!s/K[!s%$CQ1]Q23!y#$]gS25g00_HS26fmflfkfjf5f4fg!xe%!x_$O2S27fffefdfcf3faf2g00`iS28Q1FQ1GfN!uY&29f1f]f\f[fZ!yN'J!vK1!s%22Q!x&<2:O2S2;fYfXfWfVfUfTfSfRfQOOfP!t+4;!s/4!xT/;Q!xK$2<O1S2=O1S2>!t6,?!s/'@!s:,AO2S2BfOg00bUS2CQ1:O1S2Df0g00c7Q1TO1S2EO7O3S2F!vt&1:f3!|=5N!|=%S2GO3S2H!sR$VQ21fMf0O3!s5$!x\$!s5,!}t$0O2S2I!~g2Q!~L'NO2f0O4O2O2S2JO2!#62$12m'pB0121O2i223a7!s5%!sC$33a5!s5%3O2i243a3!s5%4O2i253t1!s5%5O2i263t0!s5%6O2i273ms!s5%7Q25Q26!x}+<f;f`Q27f_f^!xi$2fZf9f8f7!wy'Q2;fRfQfPfOfNfMfLfKfJOOfI!y86!wI/KO2S2LfHQ2Df=Q!w2%!#61$!s+%i283a3v!td$8!vq&Cf:O3S2M!vq&!|[$S2Ng00dbS2O!#6R/=f<g00f^S2P!~:-2Q!}^&2QO2S2RO1S2Sf5g00h<S2T!|Z$SO2S2UO7!xb$Xg00hVS2VQ1ZO1S2WO1S2Xg00i6S2YQ1Tf<Q2Sg00j;S2Zg00jZS2[O1!~_$k9S2\Q2WQ1gQ1Zg00k[S2]!|d&=!v$%Q1~!t%&^O3O2O3Q!tU%!v\%2RO2O2!z<%!vo'kQ2:!}/4!#45&2_O1S2`O1S2a!yU%bQ2SO3S2ceS2dQ2cQ!#8F$2S!sy$]Q2XQ!u?%?f0Q2ZQ!u4%Q!u/-Q!u&+!x-$S2eO1Q!t}'i291b!wl$9f1Q2bf0O6!s}0>Q2b!s~C!}Z$S2f!s~-!tu$A!{x+IO2S2g!s8$]Q1N!s^&0!v`%!s2$J!sj%hO3i2:3stX!tc$:g00mGS2i!#5B$1g00o6S2jQ2j!sp/!s5$Af0!s-%g00oVS2kg0104S2lg010RS2mQ1QfKg010oS2n!sw$!wN$xO1S2oO2S2pO2S2qQ1EO2O1g011LS2rQ2n!tq&K!tq%sQ2qO2!x1'<O1S2tO1S2u!xZ$!tP$Q2r!zt$OfKQ!s|%v!sV$3!#3r$w!#5q3rO1S2!tW$!#:6$2zO1S2{O2S2|g011iS2}Q2pQ2wfKO3Q!s3%!sk&;Q!#<^%2~O1S30fKO3n010!s#$20000fK!s6-1!s65!wM$2sO3f0Q2kQ2lQ!vK%J!u3%31!v1&Q!v+%2hQ31O2Q!uh,!wT?!v&,L!su$!v#-32Q2{O2!uE&32fL!uR+30fL!u=4L!u,6!wa%L!uw$33!u9%|!tb?!vY%!t_$M!uV&4!tb,fM!tQ/M!tQ3!tA-M!tA%5!tA%TQ1NQ33O2S36Q36n0112901!s\%pB2129!sK&2sO2!sE-1!sE3h!sE:!uC0g!tW-I!tW%7O3ef@f7!}v%1NQ2eQ37O3g013SS38!},,A!sW%9!s8$!~I-A!~I0S3:!~L2f0!#3?/;1z!}Z$;f1Q2h!#3?3@!#3??2h!sr-g013oS3;Q1TQ23Q!#Arb!#;K%qfpfofnf5f4fkQ27fjfifhfgf3fef2Q!#AV'RO!#6z$3<f1faf`f_f^Q2;!#Aa&!#@q+OOfTQ2BfSQ2Df0!#;;%S3=!#?G?R!#I/'3>!#?D+Q!#?D0!s5+!#?:<R!#?:,3?!#?:$!#?4&!#?,&!#>~&!#>w&!#>p&!#>i&!#>b&6!v%+@f?fdQ27fcfbfaf`!u65K!#AW%3@f^f=f<f;!v1'Q2;!#D#-!#?%$O!|d$LfLQ2DfAQ2Eg015XS3AQ1?!#Hm&!#D3-!s%5!#DZ1!sV+;Q2`O!#EW+3B!s3,!s9'C!s95Dg016;S3EQ1?Q3D!wO%Fg016nS3Gg017ZS3Hg018FS3IQ3AQ1=!tv$6O1S3JQ3E!s7&!t'$!sd$K!sL-!to%<!t:%LO1S3M!sY-B!sY%!sV$1Q2xO1S3NQ2aQ3EQ!s/$!sw%OO5S3P!sv$4O1S3QQ25g018fS3R!sq$:Q3Kg019VS3S!|K$sO1S3TO1S3Ug01;5S3V!sL$!s+?g01;b!#GP$3WQ2\Q1:fNO2S3XQ3WO4S3Y!s;&=O2S3Z!s;$!s8&dO2S3[!ss'!sc'VO2S3\!sc&]!sS+hO2S3^!tN1!sY'YO2S3_!sY&`!s;&aO2S3a!sQ3RO2S3b!sQ&cO4S3d!t1+jO2S3e!u_7!sd';O2!u7/cO2S3f!sK3TO2S3g!t1&h!sS+@O2S3i!s~9WO2S3j!sY&k!s;%Q3@O2!sO3PO2S3l!sO&mO4O4O4S3nQ2D!wl=!sb'<!u3&S3o!t0&27O2S3p!sO3UO2S3q!sR&r!u7+gO2S3s!t&9XO2S3t!sY&u!s;&`O2S3v!sQ3QO2S3w!sQ&xO4S3y!t1+iO2S3z!u;?ZO2S3{!sd&|!s;&bO2S3}!sQ3SO2S3~!sQ%40O4S41!s@&?O2S42!t/8Q2!xR'S43!sU&^O2S44!t,3OO2S45!sQ&6O4S47O4S48!w[$5fMQ2B!#4]+O7S4!#<y$XQ1@O1S4:!sm$@Q3FO2S4;O2S4<Q1]Q4:g01<OS4=Q1TQ2LO2Q4;O3dQ2TQ2jQ3IO2S4>Q1]Q2jg01=QS4?Q3FO1Q3IO3dS4@!t5'hg01>QS4A!#Z:$4BO1S4CQ2\Q4BQ1jQ!s?$Q3PQ3QO4O2S4D!#Jr$4Cg01?=S4E!s~%4D!s~$F!#JA$g01?nS4GQ2;g01AXS4HQ3NQ3!v,$!tk$JQ1:Q1]g01B@S4KQ23O1Q4K!t_%CHS4LQ1[O2S4MQ!sD,g01D1S4NQ4MO1S4OQ4K!s1&PQ1XQ2W!s7$OO1S4Q!#>H%B!#K`-S4Rg01E8S4SQ4Og01F@S4TQ4M!u`$LQ1[g01GGS4UQ!#5T0H0S4VQ1YQ19g01H[S4W!s1%IDS4XQ1Yg01IbS4Yf0O1O4O3S4Z!|z=!s+%mQ4!#3-/fO2S4[Q3uO4Q!#3g2!ye'!v0$!#5M%4]Q3fQ3hO4S4^O4S4_!sK&lO2S4`!|-9!#6Z%S4a!sS&eO2S4bQ!#6B,BO2S4c!sY'!#6#%!#=24M!#=2%4dO2Q3cO4S4eO4O4S4f!#3oG>O2S4!#5W%4hQ3pQ3kO4Q3zQ41!tZ+kO2S4i!sm?\O2S4!#5k%4kQ3[Q3rO4S4l!sF&AO2S4m!s\&43Q3vQ3x!tv%n!};%S4ofOg01JbS4pQ19Q2L!ud&3QO2S4qO3fNQ2DO5fCO4Q1gQ1h!{I%KGS4rO2S4sQ1j!t-$rf1!#EM,1~g01KfS4tO1O3S4uO3!#Ky$4Qg01LkS4vQ1T!z_-3g01N3S4w!{'&xg01O;S4y!s6&z!#J/0S4{i2<1xi2=2bsn10112<00021112=01Q4SQ4MQ!|>$Q4Mf0f1i2>1ai2?<access_valuei2@?!s6%ed_range!ss&>00012012?12@O2S4|Q4y!}$&}Q4w!s1&~i2A1ri2B6report!sc%A00031112B0000Q1h!|p%!~,'f0Q4SQ23Q25!s?$>f1f4i2C1ci2D6c_regsi2E7c_f!s1%F4c_pci2G6c_fcsri2H!sM$svn0112C00015012D12E12F12G12H!t%+3!sKC:f1f2!sKC@f1f1!sKCX!#@w$50f1f0!sS>!#I=&2i2I6resultn200112I!w>$112C121S51Q4y!#5Y%w!s-$!w#2I!w#$!vl+!#4i,Q!#C:$33O1O1!}J=!|'%6Q!}F&Q4b!}C1!}93o!|v'Q!|i+!#=f&!#3/4L!#3/%52O2!}2&O4S53!#3+84a!~i$]O4Q3^Q3d!#5c-4^Q!#AR'!#<f'_O2S54Q3mO4S55O4S56!t/%7O5fNQ2BfMQ2DfB!w2&S58O3!#\b$Q!#o+/kQ2:Q4IO2O2S59!s?$]!#9q,Q!#:#/Q4OQ!#9j+QQ4R!|z$OQ!#9D0Q4UQ4ofOQ2B!#3I,S5:Q!~j&4{!}l7|Q4}Q4~!|U8!x{J!u\12XQ!#Ra-3TQ2^O3S5;O2Q2X!u_N!}k%!u^+5:Q1gQ!#5U,!#lI6!#oq4!s2+o!#MB'5<!#MS15!#cj$2S5>!#6P/Q!#6K$!#6H+Q4vQ1TQ!sM-3Q4xQ!#6&2!w-~i2J1o!w3$J!yi&3U!yV3!}R6f0Q!zb:!x+/2T!sk249O2O2Q!#?u&Q4W!s+$XQ1YQ4YQ5;!#?g$g01PCS5?Q3TO1O6Q3:!#Xs$!{S&g01R0S5@Q19Q2;O2S5A!{c+Bg01RZS5C!{x'S5DO6Q!#;c%;g01TKS5EQ3NQ19Q3OO3O3S5Fg01U6S5GQ2;!#Cr%3S5HO6!#g[&8!#PI$5I!s4$2!#Yfm!#5-@3]!#30%!uS$J!#58%!#AV'WQ44!#>}$5K!#?^'pO2S5L!sm1WQ3a!sO&MQ3zQ3|O4S5N!sZ+rO2S5O!tO7!#@:&1!#JS&5PQ4iQ4k!sb+5O2S5Q!s\35!tg'R!sM&3O2S5SQ3u!#6C$!#BFF!#\Y+S!|j&!#EK%!#O84]O2S5T!tA&U!tj+oO2S5V!v&4v!sO&WQ3^Q3`O4S5X!sZ+qO2S5Y!te93}!s`&ZQ3eQ4]O4S5[!s^&4O2S5\!sR&43Q4[Q3k!uc%O4fUQ2BfT!#^?-!#^<?S!#^<&!#^9%1gQ1iQ!$#\&!#4S9!s+$!#4<2O1O1!#\/%!#4F%4Q20O3S5]fR!#_40R!#_4DS!#_4+!#_1`!{`'!#<::!xN20O2S5^!wC&_!#<U6!#<%$!#4@4!#4;%g01VcS5`!}q~!}q2rQ!}g+iQ!zR$5VQ!y~$!yt25P!yc'Q!|V+5KQ5S!yV+!|;H3<!|,-!}V-nO2S5!#[m&5RQ3s!};$S5bO4Q!#3/'5NQ!z{0!#Mm$S5c!z~&!#f?4Q1CQ!#eq'5]!#eb%!#e9b!vu+!#[9GQ5I!~r/rO4!uU$y!#D-%8!u1$!#WO35dg01XHS5eQ!xs^!xqFh!wI&CO2S5f!tv&e!wc%5aQ!wH1!uV24m!{T&g!#7W&!ss&FO2S5h!w}'U!v#&!#3H3Q!#F9&iO2!x:$!#6tTQ!#6t34!#Sq+mO2S5j!tU'K!#5E&S5!s'$lQ!#6u'5X!sX&EO2S5!#R,-!#RN%5!#R'$4fSQ2BfRQ2DfG!wo$!w$H!|s'!vvB5P!ve+!|s,U!|s$!v:4!u425\Q!tq6!#7m65i!#7W'5]fP!#6\0P!#6\DQ!#6\`f@Q!{9K!{0R40Q4c!w-&z!#4Y%jQ5!w6$V!s\7WQ3i!z~&o!#<S&Q!xk,k!zt;P!zt'pO2!y4$!ztUP!#>j4|!#Al-5U!#54+qO4S5rQ!#5u+b!zj&DO2S5!#g1&43!#]D'5t!xw&RQ2BfQQ2DfF!zjJ40!zj,!vbA5P!vQ85S!v06!u425\Q!tq6!zj8p!zj/O!zj1O!zjEP!zjYf?!zbC!#6cRc!#6%&!vS$!xY&5q!~i%!sV6W!#cB&S5u!#;S&Q!xZ,]!zY;O!zY'vO2!x{$!zYUO!zY%S5w!z\/`!#>a$4l!y$%!x:&kQ5!#q/&43Q3}Q40!tA%S5xO4fQQ2BfPQ2DfE!#6&Jc!z>,!vGA5P!v685S!um0!tU2!yz8vO3S5y!y},N!y}1N!y}EO!#}U,5z!z$GQ3!#5]:!ypSx!#4s&!v,$!wm8!v;&h!#;E&!w{,!#qr&Q2GO2!x'$S5{!yIM9!y8/!#ju%4^!#4v/qQ!#ia'43Q3aQ3!#C3%S5|O4fPQ2BfOQ2DfD!y8Kx!y8,!ugA5P!ug/!uN,!tG2!y&4Q2GQ2G!#4#-!$Cf$!$C3&!xH9f=!x?1!x6:!#l'HQ28Q35O1S5}!w%/!#ai14nO4S5~O4!#^?+fC!ve84_Q!#no15P!#9W&Q4cQ!#mp$!v;$!su1!v;54dQ4d!v;/L!|=1L!|=EM!|=-60!vs7f;!vk$!vb:!#NMH!vb$3O1S6!#<U/!#NP7S62!#NS3Q25Q!s=0!v&552Q52!v&/K!v&1K!v&EL!v&/3!v&/fAg01XbS64!uv&5dQ5d!tM/3@Q3@O3S65!tP,JfAO3S66!tS,!s8&7!s8$SQ1TfAO2S68!t`;KO2S69fAO4S6:O2S6;O2S6<O2S6=O2Q2T!tZ%O2Q64Q65Q6=!$FT%3@!s:&6Q6<f6!s1$7Q6;f5!s1$8Q6:f8Q38Q1AfBQ1A!$Xx20fBO4i2K1m!uw$Kf:Q69f9O!wh$!s$7Q3Ug01Y=S6>Q2sQ1N!#ro$ZmS6?O1Q2VQ6?O1g01[YS6@Q1Nf1O2S6Ag01\7S6BQ1N!sE$\US6Cg01]9S6D!s;']dS6Eg01^CS6FQ6Fg01^cS6Gg01_CS6HQ!sQ&Q6EQ!sG$Q!sB%gS6I!sB:`KS6JQ1Ng01a6S6K!u$$EO2S6Lg01aYS6Mg01b@S6!#Y6$3O2S6OO4g01bcS6PO7S6QQ!t,9Q!t$$Q6Og01cCS6RQ!t-&MO2S6SO4Q6PO7O7S6TQ2CQ6FO1Q6TO8g01cj!sw,GO2S6Ug01dLf0f!x\%jg01e>S6VO2S6WQ!$%&&e^f0f2O2Q6VO3dg01f!tP$1Ef1O3O4S6Xi2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x1!xl$OS6Y!su$!$au%f0O2S6ZQ1If0!$ah%S6[!sE,!xH$\Q1If1!sE+]!$Q&'!sv$^f0Q33fIO2i2P7__arith!tI$PO2O6OBi2Q3RDS!s9$Qi2R3SQX!s3$R!s9'S1H!s1$!sJ+T3WM!$KS$Ti2U3MU!s3%Uf7f0O6!s2$Si2V3MI!s?%Vi2W2E!s2%Wi2X3MR!s3%Xi2Y3a7!$Rr$Yi2Z3a6!s3%Zi2[3a5!s3%[!s+$8i2\3t1!s9%\i2]3t0!s3%]i2^2m!sy%^!s+$:!|x$!$c/7\Q1`Q1aQ1eQ2MQ2N!#g[p26!$]'%if5f4ffQ27!$Vw%bf3f`f2Q5}f1!$A}&Q2;!$[s2fPOO!#:%>f3!#:$-21!#9q%!#9H8!#Ia:!s-&!#Z{/26!tw+;f:f_Q27!$Xp%[f9fYf8f7f6!tv'Q2;!$Xp2fIOOfHQ2LfGQ2Df<!#`r'!$XP+!s+>12Y!s+$Z!s+$[!s+$8!s+$\!s+$]!s+$^!s+$:!$2+'fiQ27Q!$1|%AQ3N!$B-&!#rv-!s%/xO1S6_O1S6`O1S6a!#Il%6b!s/'cO1S6d!$?t%6dO2O3S6eO2S6fO2S6g!xl$!wN$0!#KN$g01hTS6hQ1?Q1kQ!#ob%7O2S6ig01i;S6j!tF&k!wi%S6l!#q>-1:Q6l!$X`1!su+6iQ6f!s]%Q6lO3e!sM&6g!s5&5E!sP$9g01iYg01jAS6mg01jmQ27O1Q!#p_%?Q6eO3O3O3S6ng01kUQ27Q6eO2!$M2%:Q6nQ6lQ1:eO3g01m@S6o!{~q`!$_Y%5f4fZQ27!$Jd'3fT!$KC$39O1f1!ym'Q2;!yp'fHfGfFfEfDOOfCQ2BfBQ!#kvJA!#kv2Uf@!#@?0@!#@?=_!#jrh6!$g<0Q27!$bA4!u]'Q2;fEfDfCfBfAf@f?f>f=OOf<!#{M<!$J0,!s2+2<O1S6!$h{%S6q!#n0&S6rO1S6s!s6'O2S6tf;Q2Df9Q2EQ!$K^5;!|b:2!s%7!s>$6c!t,+1S6!$n\,!s9'v!s95wQ!$KY$6w!}+%xg01nl!$Jx+!}n%y!$Jk+!sk$!$Jk&!$KC$5O1!sF-u!sF&6eO3S6zQ3Q!#[RE!$9y%!}K%!#Gg$~!#H3+5!#fz%6{O4Q3j!#HR7fH!#w8&6|Q3lQ5gO4S6}O4Q3_!#I1=fJ!s]+~Q3b!tB-!#hn$S70O4S71Q3q!sf35h!sH&2Q3XQ5!#woMfK!tC'73!#wc/5s!s=&4O4Q3\!sc9G!sc+5Q45Q5oO4S76O4Q3t!tB?!#m0&S77Q3w!sD,!#cO%S78O4S79Q3g!sB&!$0e'MO2S7:Q4!#X;%O4!{|6;Q!{C07;!{C,O7Q2TQ!$F>'6xO2S7<!$Di%:Q!$F6$6tO2Q7<O3dQ!$F'&Q4?Q6x!$E~&!sj$!$Ec3!yv$O4O2S7=!$Ec&Q4E!s^%7=!#D\$oXS7>Q!#6$$!$'D+!wj;!ur%hQ!#v]%Q3gQ72!v|%79O4Q3{!sP073Q3~Q74O4S7?Q3\Q76O4S7@!xxJL!w\+AQ3pQ!{H'!zw1!z=/43!z+/S7BO4f=Q7;f<Q2Df:!#7C$2i2_1tpB012_!#9Z$f0O5Q1fQ1Np,2scQ1!#Bat!$]I%f5f4f[Q27!$]I'3fU!$]~-!$Y#%f1!#72&Q2;!#752fEOOfDQ2BfC!#9jKB!#9j4A!#9j0A!#S'DB!#}ghS7C!y{H!#e2-!#?f&f0Q6kO2S7D!#?j%!zE;!y{'!xr9!#@|$;!$1%%4Gg021AS7E!#C@26`O1S7F!#B\%7FO2O3S7GO2S7H!%'F%!#BY-!sH$S7I!#B+&S7J!$<'0EO2S7K!s^+Q4Gf0Q!sq$!s[,!$<]21E!sH$O2Q7J!#B}%7IO2!sG,!#Ch$7KO2S7L!sR&S7MQ5C!sb+!#B1&7M!t7$!#C;&4GQ7K!tN,eQ7Eg021fS7NO6g023KS7OQ6mQ7E!#C>&9Q7GO3O3S7Pg0243S7QQ7!v<%GO3!t7,PQ7I!#CB$Q!#C=$7C!x`Y!}I%!xc%RO2S7SO2S7TO2S7U!xl8S7V!xoBQ!$cp8!$c[:!s%:!y2%W!#>m'7X!#?$37Y!s95Z!#?;%7Z!yc%[g025_S7\Q6m!#>v,sO1S7]!#>y+!sq$!#?A,E!sA-X!sA&7GO4S7^!#?<5!v1%!s2&?!#<++75!w:&7IO2S7_Q5o!#=@+7BO4S7`f=!#Cm6;Q6rO1S7a!uP,bO2S7c!|v/!#:z/7[O2S7d!#:z17;O2Q7d!#:z27[!#:z@!u\$!#:z$e!#:z-!s^$7eO3dQ!#:uR5uQ!yh+qQ75!#9[$71O4S7fQ4!#?W07AQ3gQ6{O4S7g!#BU+6|Q5^Q5g!#@}G7:!#:|%hQ3p!#<69!ws/43!#@a&!#:|$iO4f>Q7cf=Q2Df;!#:|%!#:w%!}7$f0O5!}5,!x9$!wg/Q!$l`;!s5;!#IP4!s;-!${]$O1S7j!{W/k!{j3!s$3S7l!{z'l!{z%mg026KS7ng0277S7o!{\&!{w0k!{w0!#HU-!tN$!$lB+!|Z%!$|y'2Q!#KJ'7qQ3EQ7pQ7q!tG%rO4S7s!|O&!vN$2jQ1:g027iS7tQ19Q7IQ7TO3S7u!#Ll<!#3S-2Q!%5@$S7vO1S7w!ul,x!s1,yO2S7z!#Dg5!|n/{O2S7|!$X%17}!}#=mO2S7~!}#3cO2Q7~!}#4m!}#Bs!}#'80!}#0mO1Q80O3dg028VS81!}%<!|T/!|C27_!|C0!{A%f0!{@1i2`1y!{E$`!w]%Q7u!$H<%7cQ5!x7$19Q7rO3O3!s?,4q!$~_/101Q7}g02:?S82Q7uQ7bQ7yQ7{Q3Q!xz$r!$}|%7y!#k-$1NQ7{O2O9O4Q7uQ2j!#ee$f0O2S83!va&7uf0O3S84Q2jQ84!#Dos!#^H&5f4!#^H03fY!#Do-F!yB$85O1f1!#^ZEB!#^Z$!#DrGF!#Dr4E!#Dr0E!#DrDF!$C[r!s+;78!#7u+tQ6~O4Q4!z0'7hQ3qQ72!z-$!$nK+!#6d$6Q3jQ6|!#7+/3Q7_Q74!#7}?mQ3pQ77O4Q4\Q7gO4Q5T!sH1YQ3\!#9O'!t<&3Q3bQ70!#PL'A!{A%f1Q7zQ!~L3f@Q2Df>!ws&i2a1KpB112af1!zE+Q6V!%:?%!#F/$!x>$NQ7F!#DV&IO2S86O3S87dS88Q87!#Lj$Q86Q!%,C%jQ2rf0!sW'TO2S89O2S8:!t'$!#Gb$f1Q7F!%,#'jQ2rQ7FQ!sN%;!tS%!%-N$89!s}/!s[%2S8<!sr/0g02;lS8=Q7S!#:-,!s%~!s%f!#ez&!s$~!s$2S8>O2S8?g02<JQ7SO1S8@!wH3?O2S8A!wH%!$O$%C!xD,1!wD%B!sF&If2f1O2S8C!%Rj%8DQ1I!sL'E!s^,!sM&F!s^$S8G!sU'HQ8GQ1If3f!}r$1000g02>;S8!sl+Jf1n20!{/'1!{0$000!xi$Ki2b1n!s1$bS8!#v%$NQ8D!{=$!{C%bS8Lf0!uQ%f1O3S8MQ1I!ua'g02>[!#JB$2oO2S8Ng02?@S8OQ1I!s>/PQ1DQ2o!s9$O2S8QO2S8RQ8OQ8PQ8Q!u`'kg02?ZS8S!sR/TQ2r!#Uq%!zZ+lO1S8UO1S8VO1S8WO2S8XO2Q3IO3f0Q8Pg02@7S8YQ2jQ8TQ3I!wT38S!v@%!sY$!w<%2O2S8Z!ve%Q1If0f1!}x%!sU%!wK$!sU$!wE'[Q8Z!sF,!wK$!sF-g02@!t3&f0!wJ<`!s+$<!wB'!#oQ$`!s+$<f0!u~'!sE$~Q!#}i-Q6AQ!#}U%Q6C!#{U8!#{l@Q!#{g'!wk%\!#{g%S8]!#{e'8]O8Q6UQ6!#xS$L!#zS$!#zJ$!u0$O!ti$I!ty$O2!#yr$2o!zL'!#ym$f0!#9u$!w#$^!#yd%3!#y;$O!$'`$jQ3IQ8T!#4f$!s4%!%?E$!y,$f0Q8XO2S8_!v~&0129Q4>Q8T!#yY$212Si2c2L7!sB$cf0O1Q8Q!#5[%7S!ts%!zu$=f0Q!~$%`!#:n%;f3Q7Rg02A!s-&BmS8a!#D8&!%Wy$8b!#7v%IQ1EQ8bO2S8c!#|e$!s?-g02CUS8dQ!sU&S8e!v$-!ym$D!sf,fg02D2S8gg02DNS8h!s]%f1!uX$000i2d2Ha!tr$dQ8fQ8g!sf'!s}/12d!y5Z!$'F7Q!$&=D!yO,!#GT'2xO1S8i!vJ%jO2!ya+kO7S8l!$&M+H!zhTg02E2S8m!s1&US8n!tU$!tO$!vh%oQ11Q6`O1O3S8pO2Q6Mg02F8S8q!u$'!sT$6kO2O3S8r!tm&!u_A8rQ6RQ8p!$+f'!{qHCQ!$'$&8jO2S8sO2S8tQ1CQ1Dg02F[S8uQ8eO1Q1kf1!#YR$8v!yX%8v!xI$!|L8p,2SCO2S8w!|O%i2e7__sat12!s7$ei2f!s7&!|i%fO2S8xO6!{_+Q7R!{`&yO2!#>^&=!{Y%G8!x:$8O1S8zO1O2S8{!|C+f0!|8'S8|f0g02GV!ss$!{O$8zO2S8}O2S8~g02H6!sA$z!zO3g02HYS90!w4&!zY'!z$@LQ6M!xW'z!yk+!wK;!|''zO2S91f0!#3o&S92!u|,~!uq,~Q8|f0!uv%I7S93!u/$}g02IZ!s1%O2S94!~D'RO2!t0'!s?$5!s4'~O2S96!~E/S97Q8a!v;+98Q8cQ91!#3D&!se$9!sW1:!~?&!~d%8z!~d,!~^%S9;!sH&95!~Y/S9<p-0Q!#8nt8\!wC$O!~$'9=!}{,!#3VNg02JKS9>!sB7f3O6S9?Q8kO7S9@!#3+^!yC&!~9Qn!s2$oQ19O3S9A!~G-!~ICi2g4__p!$6f$gS9B!wK'DQ2of0O2S9CQ1Cf!#;X%8jO2O2!~c%Q1EQ1kf2!~Y%9D!~Y%9D!y-$!#8}0!~_%!s+$gS9Ef!#96%!#AQ&9F!#<F$6!~z%4!{W%!~l%!~a%i2h!~r&!sC%h!#gL$!{q$!{7$!#AX%X!#AX6B!#AR%D!#AR%9!#EN&9HQ1D!#AU0F!sR$S9I!sI'JQ9G!#F?+3!sg%K!#AU0Jo!#E|%9L!#AXDS9M!tp&9J!#A[-S9N!#5x%Q8W!{nv!#4,$7FO2S9O!yL$!yy+!zm+!sfE8WO2S9P!|a0!#B8H!wq$!y;$DQ8Wf1!#8k0Q!#B-?X!#B-9!#An$2!#B',g02KOS9QQ8TO1Q8X!#B5+!s+$a!s+/i2i2G!#BG$if0O!#J~-211000!s'$!sR$J!tA'!%b=&!y=&ReQ9R!#r_'Q!#rZ2E!#rR%1EO2O3S9SO2S9TO!#rR/7K!#rG'9U!sq&!#r<3!s[$!sP,!#r<59T!}P$9U!#r<&KO!#r<,7L!sG&S9V!#r1%!s6$!#px&9V!t+$!#r10!tC+eQ7EQ7NO6Q!#r#49SO3O3S9WQ!#qz'!s9$!t$+W!uD%!#qz+!#]el!$?7$hf5f4feQ27!#]t%af3f_f2Q61f1!%Z6&Q2;!$?72fOOO!$O8>f3!$O7-1U!$O$%!$NW0!#\aRS9X!#\aA6|!#\a'4!%6$$Q!%Lw'40Q4\Q7AO4S9YO4S9ZQ!%St+!s+%rQ5TQ3!sC$[Q!%Ni+xQ7_Q6~!#\j?]Q3pQ46O4Q!%Sk+cQ3{Q73O4S9\O4Q!%Ry+!s+%hQ4jQ7hO4S9]Q54!#\~,tQ77!#mz%9^O4fGQ7zfFQ!$Z{%!#v;?t!#WV19_!#lH%9_!|U%`Q!#u?-!#l>'7]!#u27!}2$Q9SO4S9a!#u,5!vc/!vR2!#u,%KO2S9b!v]09^O4S9cfG!#k56!#kZ+9dO2S9e!uo,!#j|19`O2S9f!#j|2zO2Q9f!#j|29`!#j|@!uT$O4O2S9g!#j|-!s^$9g!#t}V77!zK+54Q3x!xq%9]O4S9hQ4b!yW344!yW$S9i!yZ05^!yZ$!z:>kQ3p!{S+9YO4!wZ943Q3!{-,S9jO4fHQ9e!#hO$E!#tl09WQ7K!#tl,9XQ!wx$!wV/!zG4!zM+!zV/!s%@!%bK-!zx3!#te3S9!#tU&9!#tU$9mg02KoS9n!#}'59k!#t20;Q2!|'$S9oQ1JQ2_O1S9pQ3EQ9oQ9p!sw%qO2S9r!{O&!ug$2L!z?=mO2S9s!z?29eO2Q9s!z?4!#r=A!tD$!z?%t!z?0mO1Q9tO3dQ!#r8=!yg/!yV29b!yV0!xe%f0!xd6`!#qi%9eQ5!v4$19Q9qO3O3Q2Lg02L[S9uQ9dQ2K!vR$q!#i[%2!~B$vO5O4f<fEfDf`f_Q7KQ7TfVfUfCQ1f!#?f/1AfFQ!%tm1!%ug,F!%s7$9w!%ug085Q9w!%ug/!%uM-!s['x!zN$!%uP$9y!%uP-9yfF!%s}-F!%uP3F!%wg1!s62O!$My-AfEO2!#@b+f1!#=L%AfE!#py'EO2O3ef?!uv4!#@4$!#r=&!#]r$SQ2{Q9xO2!#rC&!t;-!$tO,2kQ3I!sT&1OfE!um$!s[+!t`7!t;1!#sR&E!t5'ef>f=O>OBOBi2j3sfEpB212ji2k2HO!s2$k!#D$,!#D:4S!tw$a!{Q&7u!#JP$!#o>:8:!#EH+!#o%38;!sc%!#nv48<!s]/0Q8?Q!#k?,8A!#Km%!#L+&9HQ9JQ9IQ1Df2f3!#GV&Q9L!#j%=!#K''z!so&9H!#K'0{Q8MQ1DQ8?!#`~%!uT$7RQ!$?Vu!%sB&5f4!%sB/f3f^f2Q5If1!%s%E!%4y%!#B~63@!#B~-J!#y>0J!#y><69!#y5~!#y5,5!$9D-f0O!$>k'5T!#BH'!#B70!#A~-3mQ7_!#A~'!#<$9rQ3pQ3YO4!#@H/!#;l'!#Dk+9Y!#zD+43!#z>&!s$%fFQ7|fEQ!$s;'!ze'!#hH0DQ8`!yM$!{&+7RQ!#`&$DQ8y!yh%!{_&!#_]$Df0!sW-S9|f0Q8~Q!#]`$DQ8~!sZ%8NQ!#pU-!zGe!&<{$!&<U'1U!$w^G!x`e6~!$>~/7RO2S9}O2S9!%nu$!wk$c!#@m$9[O4Q4!#I61kQ!%Xn&:0!#Io/7_Q7A!xx@u!xx$!#C&,!#<>843!#IJ&!xj&IQ7|!&<N$!%28$!#t%+NC!~rtn!&E6%5f4fhQ27fg!&?&%3fbf2Q5wf1!$,l&Q2;!&&3-!~z%OO!%'I9!%'<'1U!%',%!%&\H!~<^3Q!xD+aQ40!w7%9iO!%#t$!sP%y!#MJ,h!x3$!%0W@`!x3$!y88!y#03!#Op&!x3&JQ7|fIQ!%?1'O3g02Nb!#f~&g02OCS:1Q!$'O$8}Q1EO3S:2O!s9'7RQ1kg02O\S:3!#ge$P9!#ge':4O2Q8~!#=j$!#^5%PV!sE'Q99Q1CQ96Q1IQ8~!#a8/g02Q=!sO+1I!tJ&!#a{$!s4$8~!#[\%~!#Ac$!s_-d!s_+:!$,Z&:4!u1$!sJ+RJ!sJ58~Q7R!sJ'!sX$!s:$1NQ98Q9:Q9;Q9<p-0!s%%!#<a&NQ1gQ6?g02S0g02S\S:5!#qc$TES:6Q1NQ2Z!s%-[O1O1S:7O1S:8O1S:9O2S::Q!s\+n!s-%UWQ1NQ6j!#CY%Q!sq%:8O2S:;O3!s6'7O2S:<O3!x$$V8S:=!sp+Vd!s-%W!#aq$J!#K^G!s%~!s%MLO1!s$~!s$9!w$'2[O2S:>O3!vf%Q!wa'Q:<Q!x=,[O1O2S:?!$lv$g02X6S:@O2O2!#eX&O3!#rZ,XbS:!$]o$@Q1Nf2O2S:Bf1!s5&3!#r;$!#e}AC!#m+XRQ!#lI'!#mxe!%#>%!#~X%2S:C!#p0&:DQ!#oM95O6O7O8!#pOCC!#pO9Y@S:E!u#U9Ag02YdS:FQ6L!#hC&6!#i,H8rQ:FQ8q!|O%ZK!sv%!ut';!ut+GO3Q:CO3!#iJ+!u[B!$,3,!x?W:CQ6MQ9O!x?4!$$rR!wq:6O6!s|-!sK:7O6O8!s$'!#s/Bl4__x!#;c$li2m4__x!#DS$!%0q$gi2n4__p!sH%ni2o4__p!sH%o!#6j5!#9%$!%'7$2O2f4!#8F&Q:2g02ZnS:H!s7&!#7{$9DQ1kQ:3Q8}f4O2!|z$!#81&1If2!$1/%Df4!#LH%!t+'4O2f8O2f:!#tA1!s+5!#tS&l!s+$m!#t_$!s+$n!s+$of0Q:H!$7z'8jO2S:IQ1If3Q8}O2f4f3!#QQ$8f9f:f=!#u#$;!vg$Pi2p6__sat8!s6$pi2q!s6%9!s6$q!s+$Ai2r1!s1%ri2s2H!#ov$si2t2H!$%X$ti2u2H1!s2$ui2v2H!#nc$v!#R%$!#@O%!$2Z18~Q9|f3Q7RQ!#~_&Q94Q97!#;Y-Q9BQ9Ef0Q!#w8&4!#w8;!s+$!#w,%DQ7R!#P\'2jQ6VQ!#q['8_!$BA+9!sF62kQ6Vf0!%2Y%!sM&6WQ8Xg02[KS:!#q1&8X!$>4$:K!wF,WO2S:L!yM'LQ:K!s2&8!sH-!z-$!$#:qr!}s0S:M!#vBIOQ6RQ9P!#v7NDQ7D!#w]$:N!#|s%WO!$9M71O!y6%PO4O6Q8TQ!vZ,T!vZ&OQ8Q!vA'QQ:O!#A|'[f!$?Q+!vOY!$&6,9=!uPG9C!$#L%!#xY;4!$E++!#vv'!u>%PeQ:P!%-n&2\FQ2;Q9}O2S:QQ1!$j-2!%~l$7RO2S:!s'$S!#vp':TQ!&#>4!$K8$!su%UO2O2S:VQ!sP+:SQ:T!#]h%:SO2Q:Vg02]oQ7RQ2:!#vR$!$j3'AQ!sh'WQ!%wI$!s6$!#]k&:WQ:S!#vu+:Q!s5&!#ve$!uJ%3S:Xg02_b!uZ'!sd,XQ:S!#vYk!&Pl$!%iV'1U!%iVh!#MY@3Y!#MY+[!&+w<!#S'+kQ7_Q!&Fe$S:Y!#M\:4k!%j<6!sB&1Q4bQ47!si%ZO4fMQ7|!#\R$J!#tI?!$b\1!#m44!s;$!$kS&S:[!#Ep2S:\!s95!#tl$?Q:]O2O3S:^g02aMS:_!#u8+!$b5-!si$!#u=+!&Ol-!t?$!$bk56yO2O3O4S:`!%'rG!&N^&!{E$S:a!wf<!wG'!vd&!$bh8!v<-!%0<$S:bO1S:cO1S:dO1S:e!v,+2S:f!wP,!#ni1:^O2S:g!#v&2|O2Q:g!#ni2:^!#ni@!v%$O4O2S:h!#ni-!s^$:h!#v&V46!%#x'!&6Q;4l!#Uq,u!{2$x!#Ue>5UQ!&5w>4[Q55!#UW%NQ:f!$$X$K!#u]0:XQ:Sf0O5g02b9!%M</KfJQ2pQ!&o`%!&oc&7wO1S:iO2S:j!#nP$:kO1S:lfI!#8ic!sH:!#</-!#L@Zg02d9S:m!#<W%8\O3S:n!#=9'o!#H^An!$ID07O1S:p!$BJ'!$;RFS:q!#:v+8v!#E\0Q2n!#Ey%S:r!#XW$:rQ!t0$!$;15S:s!#=l&4f3!$5&%P!#9l&lO2O9!{R$!&d1&JQ:l!&d1=v!&d1/2d\S:t!u_$!#;?%O1S:uQ:uQ1kQ:R!}y1;Q2=!#4\+vO1S:wO2S:xQ:k!#v;%1!#H$%Q:uO2S:y!y<C!#B9?q!s+,!$TC%:O2Q8rO3S:z!s9&:!%:j$:{!#OB'!sX01qO2S:|!sS'iO2O3Q:nO3S:}!$GbA!#BW,!&i|$k!#>}&DO2S:~!tI$S;0!vH$jQ2n!$UG%S;1O2S;!#KX$!#Br+O!#Ht$PS;3O8S;4!#=P%!#6$$:xO2S;5Q:lO3S;6eQ;!&6=&:l!sL$!xO-Mf!&vr>OfN!}_%;7!xX-!#@r$f1Q;5!&jR3LQ;5!sw=34!sm-!&qS$1S;8!{3,;7!{%%;7!%S#%Q!sD/1QfO!t^&9!sN&9!sN'!&kBrvfuftfsf5f4fpQ27fo!#h1%3fj!$nQ-!#=+%f1!'$A&Q2;!#t<%!'$A&[fZOOfYQ2BfXQ!$nNJW!$nN4V!#t60V!$nNDW!$nNi!#:?A0Q!#=c'!%w6:5X!#:K,!#BK$!%z2?5M!%yf-!%pj05bQ3e!%wD'S;:fRQ:f!%wG$O!$~8?!#B,'!s25;!#B`2:!%Fr,S;;O!#B?2;!&8,3S;=!#BR%;=O2O3S;>Q3GQ3HQ!&k^/;Q15!sU%?!#BB+!st$!sZ$@!#B{5!tM$!#B`%3NQ:w!$CF%!#4^%;AO5S;B!#Bc&!&DL&;@!&Nx%1OfP!|F&CO1S;DO1S;EQ;:O5fR!$8w5!#Ap/;F!vx,O7S;G!#As/;>O2S;H!#As1:fO2Q;H!#As2;>!#As@!u9$O4O2S;I!#As-!s^$;!s^$!$FQ':S!$FQ%;AO2S;JO2S;!$Et&!&N/J!#4a$P!#5Y-S;L!&NC;!vw/!&`$Dr!{{+!&9l1S;M!&9o+5[!%zH,K!{~$kO4S;NO!%01D3!%K/%;OQ!&9_&!&1&35N!|N$c!|8%PO4O5S;QfT!$4=%:fQ4qO3fS!&Pf$QO4!&Pc~!sM$!&L44!zf/Q!zf&RO!&VjD3h!#3~+!&3z0S;S!uy3!s2&U!w%$]O4S;T!#4+=ZQ!&6b&!#4x9!&46$S;UO4S;VO5fSQ;F!&4>$P!#GM%S;W!$M-::RQ;JO2O2S;XQ!zrQ!z^>!xF$;F!x;-S;Y!x>~!x>%!u\1!&U{1;D!&U{$;Z!&U{a;Y!&U{2!#?N/!&U%<!sM-!&U%~!&U%2!v4+!%Fb&;E!xW3!{n6f0Q!yc:!w,/!&T|3;GO!&T|>;Z!&T|$Q5?Q;DO1O6!#5P%O!vc0f!#\Q0@!~~$SO2S;[!zl+\Q5C!z|'S;]!&U#':S!$T$+;AO3O3S;^Q5GQ:S!#7J%3S;_O!&Tu,;CO1!s1$!&Tr~!&Tr04]!&&t'5YQ;OO!&Ax&uO2S;!&oR1WQ4[!#6]%aQ5aQ5RO4S;b!sZ+wO2S;c!#3<0PQ5LQ5MO!&@h,!st+3!st'dQ5SQ5U!#A3>!s[+!#X}$!#EB'!%Gj&!%~h+5Z!t_+tO2S;!&rP34!'#g%;fQ5jQ5KO4S;g!sZ+vO2S;h!tJ93!%\@%;iQ5VQ5!s1$j!&Ka0!&V|$!#U~%ZQ2BfY!#F^KX!#F^4W!#F^0W!#F^DX!%6-x!#94-!xI&_!&F3'4`Q!#91+;UO4!}d5!#M8&N!%~|2PfOO4Q1Cg02e9S;k!sC0Q!ud$g02g0S;l!sA1fP!s^'heS;m!s{1!s^'j^S;n!s^;lUS;o!sC&!s>$3g02nMS;p!s;0!vg'!}N~!}N5k!}N,OQ;dO4Q;hQ;j!ze+xO2S;!%dt05PQ5Y!{e%!|z+;f!|i$K!|iWY!|i4!~~$;`Q!~R$!~H2!sl+3!&XX%;r!~Y'S;s!|31`!~K+O4f[Q2BfZ!|3LY!|35X!|31X!|3EY!|3zMQ!&`':!vz,OfR!$M[$!vx,!&YW&jQ!#Fc+;PO4!#@J+fQ!$>,+!|22S!uc%!|,2TfS!{M$Q!|$2!sT'n!sT:!{v+T!sQ$!{q,!s6$!{q+!t?5UfT!t?8T!t?8!sT,!t?+U!sQ$!t?,!s6$!}0~!}0:5W!}0+;hQ;!'6?+zO2S;!%m'1WQ4!&PX%;!'65&sO2S;v!}i$S;w!sd+|O2S;x!t81P!|Z$a!#;b8z!s~&y!}w$Z!}wW]!}w5i!t_+yO2S;z!tE4e!tE&{Q5O!~N$!sW+{O2S;|!tG94`!s]&}Q;eQ;fO4S;~!~R0!~i&!~R&_Q2Bf^!~RL]!~R5\!~R1\!~RE]!%Jg~!%Jg-3`!#NB'5V!#A2$;!$OU&;d!#5T+Q;`!x5COfV!#321!#BU%!#S4,ZQ7_Q4!&_&?;iQ3pQ5!#9D%!s:&O!#@;+Q!#A[';g!#=}+43!#=w&!w|&XQ;FfWQ2DfU!#4<,!~e1WfV!#<M%30ES<0Q1TfWg031jS<1g033ZS<2!sQ%XO2!sQ'5US<3!sQ$Q1kQ<1!#j5/2tO1S<4O1O1S<5O1O2S<6g0377S<7fX!#L[$CQ!sg=!#]b%yO!#]1-2S<8g038hS<9!sk+g03:XS<:!sp0vO2S<;g03<9S<<!t?-!sM0:iO2S<=g03=mS<>!sM&!uw&!sJ&2QO2S<?g03?_S<@!sJ%!#6R/!#6:0X!#6:7YfX!#6:2Y!sQ$!#6:+!s6$!#6:~!#6:8;d!#6:+tQ;}!#3B'~O2S<A!{N35V!#3<$<BQ;cQ;rO4S<C!sZ'p+01AO2S<!{715PQ;zQ;{!#6375!'9f%<EQ5SQ;a!#63Va!#634u!u>+}O2S<F!tE4!&z]%<GQ;hQ;i!#63+p+01@O2S<H!tJ95L!s`&IQ;qQ;yO4S<J!#66/!#6M%!}8&cQ2Bfb!#66Ka!#664`!#660`!#66Da!#66~!#66-5U!#66';v!ul$!y,$sO4Q;z!x&COfZ!#6$2O!#F-'!sV%;aQ7_Q5R!#6$?u!x`$!#H>-!#H41;y!#H4'!#64'43!#PX&!wn&\Q;Ff[Q2DfY!#Lm'1000f0!~p&YQ<1Q!#5_&Z!#5_%!#4q%ZQ<6Q<7f[!#500ZQ<8Q<9!s=-:!s=&;Q<<!s=6=Q<>!s=&!tC%ZQ<?Q<@!s:%!#3}-!t/%[!tF&\!tF1[!tF&\!t/1[!tF&!s=5!tF$\!tF-[!tF&\!tF,!#5C5\!#5C7]f\!#5C2]!sQ$!#5C+!s6$!#5C~!#5C9!&|2+<AQ<I!~R/CO2S<K!zl3;!''a%<LQ;|Q;}O4S<M!s]/EO2S<N!s]05PQ<FQ<G!#5F8Y!sw&OQ5SQ;{!#5FVe!#5F3<B!tb/BO2S<P!tH4O!tH&QQ;tQ;u!#5I0DO2S<R!tM9;!#E8%<SQ;xQ<EO4S<T!#5I0!#5`$!|Y&gQ2Bff!#5IKe!#5I4d!#5I0d!#5IDe!#5I~!#5I/M!#5I+c!ul$!y0$~O4Q!#9]2!x,5Of^!#5I1!#9t%!#6,+;{Q7_!#I=%!y/;<BQ3p!#LW$;tQ;wO4Q!#Ko1<E!#Ko';!&5P,!#5]%!wn&`Q;Ff_Q2Df]!#5I33Q1Tf]!#3e%^!#3e0^!#3e%_!#3N0^!#3e%!s=5=Q<>!s=&!#3e$^!#3e%_!#3e0!t,%_!t,&`!sn1_!t,&!s=5!t,$`!t,-_!t,&`!t,'!#4j5`!#4j7af`!#4j2a!sQ$!#4j+!s6$!#4j~!#4j9}!#4j+KQ<S!}s/GO2S<U!z53;!&@#%<VQ<HQ<I!~O1IO2S<W!sZ05PQ<PQ<Q!#4g7;!#P>%<XQ5SQ<G!#4gVi!#4g4L!tb/FO2S<Y!tH4!&DV%<ZQ<AQ<B!u>1HO2S<[!tM9;!'e&%<\Q<DQ<OO4S<]!#4g0!#4~$!{w&kQ2Bfj!#4gKi!#4g4h!#4g0h!#4gDi!#4g~!#4g-;f!#4g+|!ul$!y,$JO4Q!#8{2!x,5Ofb!#4g2!#9:$!#5K+<GQ7_!#Gq%!#4g;LQ3p!#K+$<AQ<CO4Q!#JK1<O!#JK'!#5%'43!#4{&!wn&dQ;FfcQ2Dfa!#4g8a!#3I%b!#320b!#3I%c!s=4=Q<>!s=&!#3I$b!#3I%c!#3I-!sU%c!sl&d!sl1c!sl&d!sl-c!sl&!s:$!#457d!#457efd!#452e!sQ$!#45+!s6$!#45~!#458<I!#45+UQ<\!}A/KO2S<!'s83;|!};&_Q<RQ<SO4S<`!s]/MO2S<!&~p3<YQ<Z!#488!#_N%<bQ5SQ<Q!#48Vm!#484V!tb/JO2S<c!tH4!'q#%<dQ<KQ<LO4S<e!s]/LO2S<f!tP9;x!sc&gQ<NQ<XO4S<h!#4;/!#4R'!|R&foQ2Bfn!#4>Km!#4>4l!#4>0l!#4>Dm!#4>~!#4>/y!#4>'<H!uo$!y6$TO4Q<!#kXEf!#4>1!#8i%!#4z+<QQ7_!#Ff%!#4>;V!xi$I!#<C%MO4Q!#IC1<X!#IC'!#4X'43!#4R&!wn&hQ;FfgQ2Dfe!#4>3!~z$e!#39%f!#390f!#39%g!#39,f!#39%g!#39;g!#397hfg!#392h!sQ$!#39+!s6$!xC%g03A!#:@$!th&iO1Q2pQ2]Q1Qfi!vz&S<j!$1d/!$L$1!+N?+S<kO1S<lO2S<mO2S<nf2g03C=!sq$Q:qQ!$N0+RfQ!$N0&O3Q!$RPb:o!$d;L!$P5$!%y/$S<!%y49RO!$fe%Q!$O''!$N{$<mQ1kQ1w!v:$Q!$NEf!$N/'<l!$MZ$!$N+0!$My'1vO2O3S<pQ:n!$vA'!$MyM:~!t0$!u5&;!%D%%!$M^5O8!#3c$Q<n!$W\%<;!|u'3eO;Q!$LR-h!sL$!$LR7<j!+D-0!$@90!$CD$<l!$CD%!us%S<qO2S<rO2S<sQ1:Q1]Q50!$5^%50!tB&j!$Nf21:Q4ZO2S<tQ2D!$4s30!sI&!$<F%Qfk!$<F$<!zw$S<vO2S<w!$h}'<x!$:@5<rO2O2Q!sB%!$7~1!s{%j!|<+y!$85$<z!$85'!u9-f0Q!tt:S<{Q!tU+!'c~'SQ<yO1S<|!v+,5^!sN,9Q2T!v7$!uX$<|O2S<}!$5U=<zO!$5U'<y!$5U,i!x60!'c`/Q;[!uv&S<~!$5J%!s6$6!we9iQ<~!wf-!w[;<}!$k[%!sh8s!shL!$6s4<qO3O3S=0!$6s+!s9$!t~&g03E7S=1!t8%=!yb+Q2WQ4Z!vu$=S=2O5S=3!tt0!s5$Q50!%dUs!#;i@<X!#BK+!+4d,<F!#?0$=!#Lw/PO2S=!sx2WQ<D!sR&6Q<WQ<bO4S=7!s]/RO2S=8!s]05PQ<^Q<_!#B\7<A!sw&9Q5SQ<V!#B\Vr!#B\4g!tb/OO2S=!sk4<H!tH&;Q<[Q<\O4S=<!s]/QO2S==!tP9<P!sc&>Q<cQ<dO4S=?!#B\0!#EG$S=@!#=l%tQ2Bfs!#B\Kr!#?t$S=A!#B_-q!#B_0q!#B_Dr!$WT~!$WT'<G!#B\+N!#H8$!#Ud'<b!#U^&S=BO4S=CQ!#IM2!xG5O!#6[%O1S=D!#Bs'!#Ig%=EQ!#WF'<VQ7_Q<IO4S=F!#By=g!y-$XO4!x\$]O4Q!#H_'<e!#DQ+43!#Ul+O4S=GO4fmQ;FflQ2Dfj!$XWK;!s;4!$XW0<!%ac,S=H!s3,!s9'I!s95!+De$?Q=JO2O3S=K!$XW6<O1S=L!$X4+!so$!sU$M!$XR5!tH$2O3Q<qO5S=N!$sy5!wu/=EQ<wQ!w-,!v=&!$X;2!$X>$dO1S=O!u7+2S=P!vd,O7S=Q!$XC/=KO2S=R!$XC1;FO2Q=R!$XC2=K!$XC@!u@$O4O2S=S!$XC-!s^$=SO3dg03FdS=TQ1TQ2Efj!#7f-=2Q<v!x|$S!$WU;=Mf0!{'7!z2/B!{{,Y!#Ox$<cQ<eO4S=UQ!#O?:!{j/l!{j+V!{j+!#OS%=WQ!#]>'<\!{j$OO4S=X!{j==!#5r$!}S&=BO4!xH,<`!|a,43!#`p+O4S=YO4O5fn!#;g%;F!$X+$m!$Ro$kO!#3:&<!$MO%=QO2S=Zf0g03HTS=[Q=ZO1O;!$Km+<u!$Km~!$Km7<Z!#;B+aQ=9O4Q==Q=?!#8?-SO2S=!&eK05PQ<f!#9E$!#:Z'=;Q5SQ<\!#:IV!&}'&!#:I+=4O4Q=5Q=7O4Q!#<$1!sl+<K!#9e%]!#<9&S=^!#9e0U!#<''O4fuQ2Bft!#9bKs!#U@4r!#9_0r!#9_Ds!&wQi=_!#403!|;-=WQ5^Q!{L,=YO4fnQ=P!zN$fk!$JJ/!%3:&3J<S=`Q=D!#JQ/2{!#JQ%2{!#5w$aO2O!&'4/=`Q=V!sE$S=b!#GO-1:!sB$D!sB&cO2Q7Og03KgS=dQ=D!#Dq+=aO3S=eO3S=fg03LSQ=DQ3N!s>$!%2:'=fQ=c!%2:/=_!ux?!yk,Q!#3%%S=g!#6a$h!v:AQ3!&t6O;!#:m6;Q2z!#:5-i!#:H4j!s95k!#:[&!&Ed$=lQ7\Q=dQ3!&k,3=!&jj-=Q!$l?-!t:$2O3Q=aO4S=m!#:M6!vI1=!$T7&<\!vU&=bO2Q<!#ug,!vE&!$kx4!#:[0n!yx/!#:X0lO2S=o!#:X1=PO2Q=o!#:X3l!#:XAm!#:X'p!#:X/lO1Q=p!%-jV<I!#9~+!#e;%<^Q<`O4S=qQ<!'gm9!#9~-m!y{&rO1S=s!#:%'!#Fa&t!zP0m!#_1'S=u!tQ'bQ5^!#e3A=9!#dg'!#;m%!x8,<hQ<[Q!#cP$S=vO4foQ=n!#cS$l!~R%!#3F$_Q7OQ=dQ=VQ=eO3Q=b!'09':g03N@Q=b!'Fk33!';8$!s4,!za%wO2S=xO2S=yQ1!'F133OjS=z!$`a%=`Q=s!~l&{O!+nK,O2S=|!#3A1!z$%!sb,bO2S=}!sZ1!&pR%!sT/=}g03PHS>0!s7$!%vw$2Q=~!%?:+=y!s5&7Og03PnS>1Q=b!#4<,wO3S>2O3S>3g03QZQ=bQ3N!s>$!#4<'>3Q=~!&7'v!zdBV!#=8'!#=$'NO2S>4Q=;!#;b$=^!sC/TO2S>!s|15PQ<a!#<A$!#=E+6Q5SQ<b!#=EV!&3c&!#=E,!#>x-!#>k1!sl+<R!#=E$>6!#>|&S>7!#=E0[!#?#'O4fvQ2Bfu!#=EKt!#=E4s!#=E0s!#=EDt!#O~u!#3T-=tQ!~\/!#6z%{O2!~d0!~%6!#:AQ!#Mv,3LO1S>8!#9r3>9!s95:!#:,%>:!~J$>;Q7\Q>1!#:,5!sd$!#:,+!sA08!#:,&wO4S><!#:,6!v1D|!v19!#Mj5!#Mm$cO1S>=O1S>!,4=+>?O2S>@!#5f-!#:@/>;O2S>A!#:@2nO2Q>A!#:@2>;!#:@@!u^$O4O2S>B!#:@-!s^$>B!#:@WO!#:@+[!}b$!|G$hO4Q>4!s\7!#:=0n!#qs2U!#v~,!#:4%!sJ/!tB%dQ5^Q<L!#:1?;Q3p!#;x/!#;u2=!#;M'!#X?+43!#X?&!~>&pQ>@foQ2Dfm!#:J3>1Q={Q>!y\$|f0O5!&/Q%=r!&2Q%!%Y;5!&0L'1Ofo!#=1$>CO2O2!&Y6%129Q83!&0$,T!%Sb'!#3J&n!~]$3S>DeQ>D!t4%f1Q!&1e'!#:B2`!w1&p!t=&EO1!#G^$!#;20>F!#4]'f0!|'%!#HY,NQ>C!#ma&!t14!'&>$2rf0Q!#;$$!t,'!{o+!%f;$>GQ7K!,%u1!tS0!#6/+!vC%>!&2X'!tY$;g03SFQ>C!t/$g03ShS>HQ1I!s9'Q1D!s]$CO2Q2r!s<'O3!s3$E!&6_%jQ!sZ%1Ofq!v1&I!sd0I!#=W4!u^-f1Q!u>T1Ofs!t9&JO2S>K!uK%f!&_H$Ofr!sC&L!uO'TL!tX$!sS$M!t~$D!s7'!ue$J!u#%>KO3S>N!t4,t!|9%2S>O!u_'D!sA&u!t2&PO2S>Q!sl$P!#A,$>R!yU+!y}-xO2S>S!z$%T!v-9>G!yZ3U!yZ,!xa&VO3i2w4NOSEpB112wi2x3nospB212xf1!to,v!to&WO2S>X!|F&>T!&ad9!%r;$!&eu%f1Q6AO4S>Y!&Y1e!v2%ZQ6MQ:G!%K]&>[!%m\`GQ6RQ>Z!su+\!%_k+?!%KxD!s+$g!&`A,{f!z0$If!~%%f3!%j?9gf0!#DI&!wa,Q6V!wb%]O3Q1Ofz!w?&^f3f7!%gj+012!&l%$x!s2$vf0O!zn$>W!vA&_!&>d%>TQ!&>713I!t/%!&t`&!sn4n200212900001!&Y|-f6O1i2y2b!%jI$y!s+$9!s_$S!tO%!{o%LO2Q>MQ>NQ!{P+>QQ!{0'!zo57L!zg1aQ>V!#{B%w!zI+!z4-!uH&>]!u8;Q!uu-!za:!zLE!xu-!sH;[!y?^If0!#5/,f1!y?IaQ>`O3Q!x}G!x5@!x/9!sY<!sU/!#6n&8Q>CO1S>b!#5k$nS>cQ>C!%op/!$+eW!'{V-!&yK^!&kI,S>d!%VvC>e!sa$[Q1CQ!'zV&!&0Q$S>f!%VU/>gf0Q>LfSO!$,Z%!s+$!%r1%!%h%,!#>&4>b!#=s7h!#7?+1!#9s$e!#88'oO2S>i!%Q1&1:Q!sT-Q>!#ZV&!$%G/!#L@+!#Bx&1!#g:~!#g:4_!#Q$'=8Q>6!#Pk-VO2S>!'hi3<!&X,$S>kQ=:Q=;O!#{y/XO2S>l!sZ05PQ==Q=>!#{B8N!st&mQ5SQ=4!#QXV!&\+&!#QX,]!tb/UO2S>n!tH4!$[=%>oQ>4Q=9!u>1WO2S>p!tM9<!%60%>qQ=5Q=6O4!#R60!#RM$!#Fv%zQ2Bfy!#R6C>SO!#R,1w!#R,0w!#R,Dx!#hLi>r!yNFS!#Kt+^!#m3$=:Q=<O4S>sQ!#~q:!x#+>I!wv,!#~{&>!#_%0!#E%&uO1S>vO2S>!'lP&=4Q5^Q<!$}d?=]Q3p!$&O$!#MT'=9!#m9+Q!$'^'=7!#_I+43!#sb&O4O4S>xO4fsQ>@frQ2Dfp!#jw3!#K\-1!'D2$!&X+5>u!&Wz0!zt%qO1O1Q>uO!&X'7>I!#Ie-!&Wy/>yfq!&Wy-q!&Wy3q!&Wi0S>z!s93Q>z!#_w/A!u&31Q!#LU'{!u47p!u4%{!u4:E!u4/|!u40|fp!u4/p!u44p!u43}O!&X0-V!#6\%!,Wh+pO2Q>}O3S>~eQ>~!#`?%>r!y#0!zT/>tQ!yc/!z4%!#773q!#MI%2!z%0>xO4S?0!y,2!$%G<!$%V4;!s24!sG22Q<5!#W{%?!#ZO-?2O1!s$AS?3!#Zr%?3O2O3S?4Q7ng03Vc!#ZY%!$%M-?!#_%&3!&dv3!tF$!sA&!'Yz-!u,+!%#0$!tF,5Q!'Z1$?5!tF%6O4S?7!#[S%!vM$2!'Z1$3WUS?8Q19Q>vQ7KO3S?!,3Z,!t7,;Q!#Zz,?:O2S?;!'Y;1?<!}N/!#[3/?4O2S?!'v>&!#[3&>@O2Q?=!#[32?4!#[3@!u>$O!sx$>O!#[3,!s^$?>O!&e|@!s+5<X!#6:+f!#{CH!#67+L!#67,!$8`%!#64-!#R_$O1S??!#[+'=9!sI&=AO2!$8nA>6!$8J'!#7v%!|E,=?Q<aQ!$73+f!xE$Dfq!#Zo-!'['&!xR,E!'Zu'>@!'[6+?6!'[6,>@!'[66?<Q82Q?9Q>?Q2KQ?:!'[1%?6Q9vQ!%q@$?:!'[%%?9Q2jQ!'Zw'!tM%??!yy$f0O3Q!#TF'!sA%!vM%!#U=%1!sM-!#BZ~!#BZ0=;!#BZ'>jQ>q!#?f-ZO2S?@!xu3<!%C\%?AQ=\Q>!|s$!$sn/\O2S?!'qi05PQ>nQ>o!#B]8W!sw&DQ5SQ=>O!#B]U|!}Y%E!#B`/>k!te/YO2S?!%'x3<!$j+%?GQ=8Q=]O!#B`/[O2S?!%'x9<!%b?%?IQ>5Q>mO4S?!%'x0!#Bw%!zi&~Q2Bf}!#msK|!#ms4{!#Bl0{!#BlD|!$ZT~!$ZT-<\!#3U'=:!#Ee$=\Q>7O4Q!#Ft2!x04>P!w|,!#G+%!#3U/u!#3U'K!#3U+>!#;x:u!#;x+d!#3k?kQ3p!#u$0!#ts1>m!#ts'!#C/'43!$GV&!xD&wQ!#a~&2LQ!#8l2fvQ2Dft!x]&i2z2K1pB112z!'_\'!~g/s!~g/S?L!'_v-!&Ys$!$Ti$EQ7LO3S?MdS?NQ?M!#fR%7L!sD$!#hj$m!#S|+1Q!#_t%O1!x}$2S?O!'_t01E!'_t-!sa'!w5$1EO2S?P!'[Z8m!';H%?Q!sF&]Q1Nf2f1O3S?R!#Rb$S?S!s>&1f0O3S?T!sd,!'[`$?U!&>^$?V!&$_%?V!sX&3f2O3S?W!s>%g03XB!'W9%!'[]=!s+$b!tz&?S!w6$!'[U%!'bw'!v4%w!v4+S?X!+Qm%S?Y!w,&!s9$O3S?Z!&H[%!sa/x!#En$?[!sd%\!w@&1Nf0!s\&]!v|&0Q?[Q>cQ?[!#X8/>eQ>gf0Q1Qf{!sr$f[!#Ut8S?^!#EC%NQ?[!t'&_fpfyfx!t[&y!t[&`O1p+01T!{{5y!u]'aQ:Sp+01K!#m]%!sa'bO1fw!y^$!#HT3?`!#HJ6!,t6$?cQ?`!#HM8?b!#HM,?d!#HM-?dfy!#HM-y!#HM2S?efy!#JK1!,xj%Afzf!&{V&K!{_&1E!wE'Afz!u52!wV%!u43zO1O!'_#$!#JW6^!u0/f!u00ffz!u0/z!#JW3z!&}P7;!#LO9E!tk1?c!~F%!tc&!u|5O2Q?`!}b%^!xH+f8O6fs!#cj%?aO2frfqO>!yW$z!s+-S!s21012z!#43&L!&zd$!#3T:?O!&|%0!#36/?P!&{I1!s=&Q!s=%:1Q?RO1S?g!~n'h!s:$TO!#5Y'U!sP$S?i!sH'jQ?i!sK$W!-;o&g03Xb!#3t&k!&|9D!~]'h!~W$!&|6%Q?Y!s|$ZO1!~1&!}o%:1Q?]O1!}g/!}'$:1Q?_O1Q!-,R1!}/$SfwQ!-+u&!$d&'xQ2S!&1V<?c!&1V,Q!-'4@{f!&3@=?EO1S?l!$b4$?mO2S?n!#SP&!-'+8z!-'+E{!#LV$!$ey3!,a=%!$_|5|!ts0!$eBG!t8$}!#3B$!-=U$?pO2S?q!u6'S?r!tG&59Q!s2%2XQ?n!$dg+<{Q!sU+!$dD,?lO1S?!$gJ,5^!sN,!$dD0?sO2S?t!$dD=?m!$dD+?l!$dD,{!vg0!w-$5BQ5D!$d%:{Q5B!vBF?t!$d%;{Q4J!shL5FQ!,IF$!$b}$1!tQ&F!$Rp,O5S?u!t?0!s5$!$cL~!$cL8>q!$8v4^O2S?!,n$,=!,k^%?w!sL/bO2S?x!#D~2=!,eK%?yQ?HQ?IO4S?z!s]/dO2S?!+JD05P!sE,]O2S?!%]l'WQ>!,IQ%?}!#K|7==!sE&~Q5SQ?!%4gVp+01E!#V^%!#K|+!t0,:!t0%@0!u</aO2S@1!t\48!sR&2Q?@Q?AO4S@3!s]/cO2S@!$199>!w+&@5Q!#Nv+WQ<!%R'%@6O4S@!$;>0>lQ?D!#G'&p+01GQ2Bp+01F!#LOJ!us%!#LR2p+01D!#LU/!s80!#LX;!st&!$dP~!$dP%=6!#LX'>p!u{$!z,$JO4Q?|!xdCOf}!#EJ'!sj&j!#Q],!#CV%!sJ'S@8!#L_'?G!#L_:}!#L_'!#Qt$O4S@9!zF9@0Q3p!#U;$?@Q?BO4Q!#TW1@6!#TW&S@:Q!#pS'43!#pM&O4S@;!xc'@Q?;f~Q2Df|Q2EQ3F!,t4$!~Z,!tW;!v9+?q!{^+!te3!t5/!#`#2!#`&$=O1S@!&>g+2S@=!t\,O7S@>Q!,w2&!#_c%?;!,w,'4@Q4FQ!$an'|!#5|0Q?pQ!$an@3K!$anC=>!yA,lQ?G!uN&:O4S@?Q!#5>+!v11!yD/~!yD3!vE%S@@!yG0!sM%S@AO1S@B!yJ,A!yJ;~!yJ+>!~;$C!xG%D!wt9?wQ3!{QA?}!{/'S@EQ!#Y\'43!#YK+S@F!z\$5p+01A!#_Z%?;Q4qO3!xS%2DO5f}!$be3@>O2S@Gf0Q=[Q@G!$b`0?oO1S@H!s4$!#^s~!#^s0?D!#:Y4_O2S@IQ?~O4Q@4Q@!$vL/eO2S@J!sj05PQ?vQ@0!#9S-@2Q5SQ?A!#9BY!+<o$@K!#9E/?wO4Q?xQ?zO4Q!#;E1!sr+>n!#89%LQ?|Q?}O4S@M!#8?/?F!#;&'!}K%H!#8?%G!#8?NF!#8?7E!#8?3E!#8?G!+=giS@N!#4`,!{j:!,Z+$!{j3!{:%!{8%@=!{,'f}!$cD8YCQ@HQ@8O2S@OQ1!&oX22n!#Va,FQ1Gf~!x?%PO1S@QO2S@R!sH&@BO2S@SO2O2S@T!$W=7!st+@HO2!s1'8!vF%S@U!$@d'@UQ@U!$Vx+@O!s5&7Og03ZlS@V!u'&3S@Wg03[X!u;'!$,8'@WQ@U!$Vg/@N!vmB!{+2@Q!zp/!w'6S@X!w-:!$Pu<!#u--!#u43!s%0!sS/K!#rM%@!+Y7,S@Z!s3,!s9'[!s95\!#uO%@\O2O3S@]Q:_Q@V!#uM5!sd$!#uM+!->H-!t:$!sA,!s\0!+Z$%O4S@!+Yb6!#9L-!#8q'@TO2Q!#80$Q2DQ!vg,!#uD4!#<;0_!{62!#u3/@]O2S@`!#u31@=O2Q@`!#u32@]!#u3@@!+YI'@a!#u3-!s^$@a!$Q@V=]!#<j'?FQ?A!ya&EO4S@bQ@I!zL?28Q1O!us&!#<m0!#Ft$S@cQ5!$vo&?I!#<S9!sg$!#<V+mO4S@d!#7~W!-YN$@e!#7~0!#?5/f!#?52@0!#>k+gQ!#q|'43!#qk'@h!#=,$i!x~%BQ!x_%AQ2Df~!$R=3@VQ@QQ@BO3Q@T!+nt+Q@PQ!'VBr!xGA?G!#<j4`O2S@jQ@2!#;%$@!%ji/fO2S@k!sj05PQ@I!#;`$!#<j'?yQ5SQ?I!#<jYG!wj%l!wj1!#>K,S@mQ!#>A1!su+>!%zL%@n!#>R&S@o!#<m0!#O;&p!#<p+I!#<p%H!#<pNG!#g0%@q!#<s1F!#<s3F!#<sGGO2S@r!#<vhs!#5#3!}a-@c!|w02n!#l<0!}f,S@t!}'%!}/$!}&,!{P?!#e}&!{;&A!{;,!tcRQ@e!'[8$!tIX!+#67J!+Ih$@u!$oB%@u!#9T$vO2S@wO!+rj5@uO2S@x!#_:'@y!t+&!+#I3!sf$!sP,Q!$C^/kQ1E!sH$O2Q@y!#?D%@xO!+#I0!sG%S@z!+#I%!s6$!#>Y'z!t+$!+#I0!tC+!+#I>@vO3O3S@{!+#I+!s9$!t$+{Q@x!#?[0s!wmPQ@t!u/%|!wq+S@}!wt@!$iIB!$6%7!s%2m!#>m+~!#?$3A0!s95!,1;$?QA1!xe$A2Q!+qg2rO1SA3!#>e+A0O!$5j:!tB$2O3Q@vO4SA4!#T\0}!#5M+!#9H-@g!#?1&xO2SA5Q!#91$O4SA6!vF%!#TN5!v,':bO1SA7O1SA8O1SA!$l2'SA:O2SA;!{v2!#?L/A2O2SA!,,k2@_O2QA!,,k3A2!#?L@!ud$O4O2SA!,,k/!s^$A=!#?LV>!#[S+?@Q?IO4Q?vQ@gO4Q@j!s\7!#?I3A!#?I1!#M~%!zm3!#9^'!-e3$A>!#5H%!se&!vE$!$6'+@6!#?z=A!#?z+!+r-&A@!#;6JA>!#;#0!#B6-AA!#B62?w!#Ai'AB!#Ai+43!$/X'AC!#:n+CQ!x{%BQ2D!#7t%!#?k-!~O$!'}o,@sQ!z='!y[2!$@WH!$@`7!sG5;!$@W%SADO1SAE!}Q/F!}d3!s$3SAG!}t'G!}t%H!$@Z$]C!}S&!}n0F!#Ip;!tF$!$@Z2AD!t2%I!$@F%AI!t2%JO4SAK!~9&!vB'!$@I&^5SALQ19Q@xQ@|O3SAMQ2!}x5;Q!}`/NO2SAO!#};1AP!}q@HO2SAQ!}q2A;O2QAQ!}q4H!}qBK!}q+R!}q0HO1QAR!$@L;!{?/!z]/ABQA5Q!z;0f0!z:<!$>M&AM!#]M%A;!$>B+AJ!$>B,A;!$>B6APQ82QAMQA:Q2AQAN!$>B%A!,/{$NQ2AO!+rM&AN!$>J%AMQ!$>J-!wz+A?!$>J2!sA+!#344CO1O1!#31%C!#31,S!$>g~!$>g8?!&#O+?{Q@n!#Hq-hO2SA!+np1WQ?!%W6%AUQ@1Q@2O4SAVO4SAW!s`,jO2SA!+;c05PQ@4Q@5O4SAY!#qo5>p!s}&ZQ5SQ?wO4SA[!#IjW!-}G$A\!#5i/@!&#a/gO2SA]!tQ4!-f8%A^Q@jQ?~O4SA_O4SA`!s`,iO2SA!%799?@!sf&bQ?xQ?yO4SAc!#JN0!#Je%Ad!{I,M!#JN%L!#JNN!-qV&Ae!#JN1J!#JN3J!#JNGK!#`C0SAf!#JNZ!#=5Ek!#=5+|!#eB$@1Q@3!#NT$!xTBOp+01D!#=52CQ@6!#=5=!#78%g!}&&!se&2SA!{I$i!#ka+w!#=8=D!#=8'!#vb&!#=5Kg!#=50}!#?o-?~!#fD+Q!#|-'?zQA!$@+,!#V3%!yL,!+4^$:f1Q2BQ!#8R2p+01E!#61%!+#%&i2{2K!/Gs${!$@5'!#4R=B!vQ%j!vQ&B!#O&$A!,[#$3SAl!+wx-4H!sn%O2SAmQ1!+y&/!sB%A!|G$nO2SAo!+x6/Q@ug03^bSApQ@u!+]8%1JQ6aO1SAqO2SArQ!+iM'AqO!+if'dQ8b!s7$SAsO!'C>/SAt!+]P/Aq!+]P3Au!+i3/!sh0!sF$v!$nq3!+a]3!'GCU8!v<$!+[&+1!u^$O3SAwO2SAx!+b:+@uO2SAy!%r^'!s|?AyQ6RQAw!$oO'!+bl<!'G6$uQAsO1SAz!t5$Q1IQ@!s9$2O2!+c%&!$@=1A{!$Dx+rQ@u!xE'!#ic$A|!x|/An!xq/Q@uf0O2SA}!xf1AhQAp!s+$rQAtQAuQAvQ1!'xI+Q!'vr&Q:;!'s2,>O3O3Q:@O2!sM4!'sY'?!sM1!'s@&!'sB+!%$$%:Bf!xE+O4SA~!+n\Y:D!'mvDRQ!,qc,!%$6CT!'NA_!y^%!'N<':CO3SB0!yaHB0!ya2!$znIl!x%&6]Q6]!y}&AzQ2n!+;5$SB1!y~%B1!y~&!${&9lf0!#3x%G!#3x$B2Q@lff!#7#$4!zZ8B3!zZ2AhO2SB4!zR%8KQ8Lf0Q@uQ2nQ@K!t,&F!#8R&B5f1O3SB6!{m&B5O2Q!-N%~!-N%1?~!#B`'A]QAU!#@6-kO2SB!$-y1WQ?C!#?N$B8Q?{Q@LO4SB9!s]/mO2SB!t415PQ@kQA!&5z/AbQ5SQ?yO!#e2XNO1O1SB;!#:z/A^O4Q!#D%13WQ?!%r+%B<!#D4'B=O4SB>!u+,lO2SB?!tL9?!&8e%B@Q@JQ@nO4SBA!#B9/!#Eb&BB!#;k+P!#B9%O!#B9N!/OB&BC!#B91M!#B93M!#B9GN!$ZL~!$ZL-?!%rD+!#k=2!#k01!xD6O!}&/DO1SBE!xE'!#k[&!#B<1@lQB!|O$FO2SBG!#A{+y!sP&@qO2!#l%5!#k8-@oQA5Q!#j]:!}^&EO7SBHQ!-RO~Q!#D'$!v]+k!{/+B=O4Q!zU;!v]2M!#Em1!zi&!#Em;!/D;$BI!#4A%M!#Oq'!vj+AU!#Eg=!-~G&BJO2!x]$!}}OBI!}n1ZO4QAaQAcO4SBKQ!#3|'B9!#E_/!#M/&BL!wy,O!wy&N!wy&L!#Vu%!w7F!#5P&!w7B5P!vj+!#4l+UQ5S!um6!u325\Q!tz;!~q8BJ!~U2L!~U4L!~UHM!~UaQBG!-Rnz@!'Vz+@J!xh0QB!$A^7!{O4L!#N>2{!#Sg,!{O6!/N#$BM!{O&L!{O-SB!$,k&A^!{R>!-zj&BOO2!z@$!{RPM!#Ub0nO4QATQAVO4SBP!#:M+B=!{R1!#5N$SBQ!yV,N!yV&M!{R&K!{RJ@!-SF+!w:B5P!vm+!v9/5S!um6!u325\Q!tz;!{R9O!{R2K!{R4K!{RHL!{RYQ@x!-SVq?}!#VY+{!xW0!#?{3!s+%!{A4K!#7j2!#@=$!{A3A\!{2&K!{20!&j2&AZ!sW&AeO2!y\$!x#1A`Q!#\4'AcQA5Q!#[Y$SBS!#[\4p+01J!y~8AW!uM,AYQBRQ!#^r+!sp7!xt,!#Z~DQ@q!-Q@h@!#qD+@4!{?%A]QA_!{i%!wZG!/\@%BT!#3x,!#_G$!#3x;!/aO$BU!wl&!sh'V!wo'!%[S&@n!#3{=J!#3{&XO2!#`G$BY!#3~OU!#3~05!#Bh-AZ!#3g+!~m$!#e@&AV!#44/!$C@%!y4%[O4SB\!x=&B!z>&!y7$I!#47J6!#47+!wTA5P!w++BWQ!up,B[!yo%!tP/!#3e4QBXQBX!#3f1I!#3f3I!#3fGJ!#3fHQ:S!-SrG!s+;?!%w0+?x!wu+BZO4SB]Q!#j%2!s+%!zk4I!z%&^!#3J,!#Kb$!zk<!/_r$B_!zk&!sh'`O2SB!/l?$B!+[C&@L!zn>I!zn'cO2!$Ie$B!$:9OB_!#c-0y!#FB%o!y;%!sW%A_!z]1!#eQ$!z]%e!y0%K!y0&J!zZ&H!zZ8!vq55P!vI+BbQ!u2,!s~7!z07cQBc!z02H!z04H!z0HI!z0AQBE!-W/>!s+;?A!#5a+1!v~:!wc;!yt%H!y2&f!yt-!#Ha$!yt<H!yt%!#is&!sh'hO2SBiO!#K2+@5!yq>H!yq'jO2!x_+!ynL!#iv0!#QP8BZ!yn1H!#PI'O4SBk!xf&B!|/&!yn$!-vg+!sF5!y67jQBj!y62G!y64G!y6HH!y69p+01FQ!-Z8'BHQBH!tQ/@qQ@qO3SBl!tT0F!s'$O3SBm!tZ0!s>,n!s>$S!s>'O2SBo!tm3@r!sB%4SB!xP$qO2SBrO2SBsO!-Z>&BH!-Z&$BlQB!$yS&@q!s:&mQB!si$@!s4$nQBqf~!s1$oQBpp!$J|$!%#26B!%,#%Bt!${:$BFQ2uO2SBu!$|r1BDQ!$|r+Bv!$|r-Bv!wC$!$|u,!s6&!$$m1Bw!s>$!%HW1BxQ!-[~5!sh%4!wa$K!,DE%BuQ3IQ9MQ9Nf0QBiQ2u!#hD&!#l^1!#g5E!#k[D!#eM+!+JsH!%hl$!v[$yQ6M!sf,!#e\O!#cP$2n!,FN$SBzO!%aV$!s:$!,Fw$B{O2!#eT7B`QB_f2O!&eL'!s-$!,Bb/BuO!,Bb1!zG1!y53!%,A&!%&y$!x~/!%&r-B!%NK/B|p+01I!x~2I!x~5}!s>$!x~1p!}X$!xg%!%Rl&!tx=f0Q!slE!|i$!uJ-h!{Y&~O1SC0Q3IO2Q9QQC0!$yM$r!yq%O2SC1!,EN+Q@rfE!-c><!sK${!sQ%!s2-{!tP${!wF&Al!%&`$!#pz%!#vm,Ao!%'V-0Q@uQ!#qm,A|!s^0!#qZ,A}!s^1AhQ!#jq,B4!s^%9zQ9{QB6Q1DQB5!#s?%!~l$!}3&]!/}U4Bf!xN-C!/}N/C2!v}%!xN1H!/|%33!}t1t!,O;/?hQ?jQ?g!ty&2m!,i#3Q?k!,hwK?j!%,,-f0!xS%!,W0[!+dLV6OQ!+dG0SC3!+b,]?O7SC4!sg+C3!%mtQ?]Q!+`G+CQ6\f2O2SC5!x[$Nf2Q1EO3!sI+!#r19gf0Q1I!~d$MO2QB`f?fh!#r%&!#3e7t!#3e2]!#9k1!0#:$rQBa!|r&6O2!}z9QB}!$Lt'!yY%C1Q6V!yY,8DQ8HQ8!#CI$jQ9K!#zD%!uj$8J!yS>!%?9%SC7!st&8H!%?<-SC8f0!tp%Q!#9WwB0Q6MQ!#~a+!#9WG!#x-$By!#9LWDQB!#~p+B{!wB$!#9:8VQBU!+Fj+!xS46VQC1!xS+!%c-3!#6e%3I!#9%6T!#3Y-9!#3Y/9p+01J!#3Y1J!#9%3C:!s>$!y?2C:O!$k7-AQB}O2QC6!#7d,B~!#7q3!u,&@rQBw!$uH$F!#9Z1p+01H!#?p%Q1C!'kd1!#;'&1!'jN2!s?$!#9x%Q!&}m3!#6:&!&}p3!s]4!&}v&!s?-!&}|,!s</!#FH&!$>}~!$>}2@5!#{C+XQB8O!#zd,nO2SC;!#Js2@I!sU$SC<QA]QA^O4SC=!s]-20O2SC>!s]05PQAaQAb!#mU-B@Q5SQ@n!#L8P!#Mk'!/DL4B<O4QB!sa4?!'O:%C?!#|o&!uZ/oO2SC@!tC9@!$au%CAQATQAUO4SCB!$>M0!#gN$!#>{%+01S!#Lo%R!#{7N!/GR%!#M/1P!#M/3P!#M/GQ!#{4l!#^#&A!#eo&!#^#,!'u?5!sK$!|Y;L!sD%!|Y:K!|Y;!s]0!|Y/!s?&!|Y2!s<'!|Y+!tZ8M!sQ$!tZ;L!tZ;!s]0!tZ/!s?&!tZ2!s<'!~3~!~3:A^!~3+C;QCA!}T/2O2SCC!{Q4!%<C%CDQB7!~e$SCE!s]/4O2SC!%`405PQB:QC?!%<u7@1!sw&GQ5S!~X$!~DXU!~D4C!&y:-21O2SC!%a?1WQ?!'<j%CIQAX!~v$!sZ/3O2SC!$mH9?!0-y%CKQB?QB@O4SCL!~Q0!~h&!~Q,W!~Q&V!~QOU!~Q8T!~Q4T!~QHU!$-_~!$-_/~!#^}'!$5A&B7QB9!#6w5!xB5Op!#ui$!#r<0!$5&%!#^z1B;!#^k%N!$&q5!&OA&BCO2!$5T5B>!$$L+BAQA5Q!$3Y0!#4|$O!#4|%M!#4|,!#3/3!u%%!'=Z%0!wZ&O!'g@,!sx$!'gC/!sH&6Q<7!sC%1!sC58Q<9!sC1:!sC,;Q<<!sC<=Q<>!sC,!ta/?Q<@!s@+!#5U/!#573P!#57:!w8$P!#575!s?&!#571!s<'!#57~!#578B8!#57+CQCK!~=/6O2SCM!zE3A]!~7&NQC@QCAO4SCO!s]/8O2SC!'Rw05PQCHQCI!#578!tN%SCQQ5SQC?!#57Y!+7%4CD!te/5O2SCR!tK4k!tK&SQC;QC!#5717O2SC!#p:9A!/nd%CUQC>QCGO4SCV!#57/!#5N%!|@,[!#57%Z!#57NY!#577X!#573X!#57GY!#57~!#57-@L!#57'B7!u~$!yE$BO4QCH!xBCOp!#D$$!#57/!#9w%!#572!xo+RO1O1SCW!#5F%R!#5F4C?!sc0!w-1!0Pv&2!#FX%!zAMCW!#Gd08!#>l%=O4Q!#I51CG!#I5'!$0m/J!#I5'!y@%T!#6Z%S!#6Z%!+:q&!#QY$!'vY&!s@%!#6B0R!#6B3R!#6B+S!#6B3R!#6B+S!#5}3R!#6B+!sC8!#6B&S!#6B0R!#6B+SO!'v}6!uP%!td+T!td4S!td,T!tG4S!td,!sC8!td'T!td1S!td,TO!'wC=!sG%!#7~9!#?C$!#7~5!s?&!#7~1!s<'!#7~~!#7~8CA!#7~+MQC!$Ma-2:O2SC!$K^3B7!#4~%YQCJQCKO4SCZ!s]/<O2SC!'gW05PQCRQCS!#7~7A!%YT%C\Q5SQC!%3~Z!+=04CN!te/9O2SC!$i73A!0TC%C^QCCQCD!#7~0;O2SC!/0l9B?!s`&`QCFQCQO4SCa!#7~/!#8=%!}d,_!#7~%^!#7~N]!#7~7\!#7~3\!#7~G!+=H~!+=H/A!+-8+C@!u~$!yE$LO4QCR!xBCOp!#IU$!#7~/!#<f%!#7~;V!#7~$b!#7~%V!#7~5!%@0>V!#7~'!#L,$!#7~Mb!z51A!#A[%EO4Q!#O$1CQ!#O$'!#7~-!#8:%!y@,X!#7~%W!#7~%U!#7~3!#5Y&U!#5v+V!#5v3V!#5v+W!#5Y3V!#5v+!sC8!#5v&W!#5v0V!#5v+WO!'yT4!u+%!tE+X!t$4W!tE,!sC8!tE'X!tE1W!tE,!+=y'!#7;8X!#7;:Y!sD%!#7;4!s?&!#7;1!s<'!#7;~!#7;9K!#7;+XQC!'l;-2>O2SC!'jW3C!$vF%CdQCTQCUO4SC!'jW-2@O2SC!'B>05PQC]QC^!#7;7B:!sw&gQ5SQCS!#7;Y!+>84CY!te/=O2SCh!uD4;!tK&iQCMQCN!#7;0?O2SC!%3Z9C>!s`&kQCPQC\O4SCl!#7;0!#7R$!|y,c!#7;%b!#7;Na!#7;7`!#7;3`!#7;G!+>M~!+>M/B@!#7;+J!u~$!yE$VO4QC!$6KH!+>P2!#;{%!#7;;Z!#7;$m!#7;%Z!#7;5S!#7;=Z!#7;'C!#7;Rm!z51K!#@p%OO4Q!#Q+1C\!#Q+'!#7;-!#7O%!y@,\!#7;%[!#7;%Y!#7;;Y!#5W+Z!#5:3Z!#5W+[!sC7!#5W&[!#5W0Z!#5W+[O!'{z2!te%!s~+\!s~4[!s~,\!s~1[!s~,!+?3%!#6U8\!#6U:]!sD%!#6U4!s?&!#6U1!s<'!#6U~!#6U9U!#6U+cQC!&FR-2BO2SC!&b43C!#Vq&oQC_QC`!#470DO2SC!&b405PQChQCi!#6R7C!$l@%CqQ5SQC^!#6RY!+?D4Cd!te/AO2SCr!tK4!$oh%CsQCXQCY!uA1CO2SC!/Mt9C!%4+%CuQC[QCgO4SCv!#6R0!#6i$!|8,g!#6R%f!#6RNe!#6R7d!#6R3d!#6RG!+?V~!+?V/C!$mY+CT!u~$!yB$aO4QCh!xBCOp!#J,$!#6R0M!#L%,!#6R5^!#6R$w!#6R%^!#6R5!$aN>^!#6R+!%0cQCw!z51U!#@/%ZO4Q!#OX1Cg!#OX'!#6R-!#6f%!y@,`!#6R%_!#6R%!+@w4!#4p&]!#55+^!#553^!#55+_!#550^!#55+_!#55+!s_+_!s_,`!s_1_!s_,!+@`'!#5l4`!#5l:a!sD%!#5l4!s?&!#5l1!s<'!#5l~!#5l9`!#5l+nQCu!~u/FO2SC!&2~3C!#cX&yQCjQCkO4SC!&2~-2HO2SC!&2~3CrQCs!#5o8!'DL%C|Q5SQCi!#5oY!+@L4Co!te/EO2SC}!tK4M!tK&~QCcQCdO4SD!&3--2GO2SD!,837WQC!'o\%D2QCfQCqO4SD3!#5r0!#61$!{X,k!#5r%j!#5rNi!#5r7h!#5r3h!#5rG!+@a~!+@a/CQ!#5r+_!u~$!yH$lO4Q!#:@2!xE5!~v$!+@d2!#:Z%!#5r;bO1O1SD4!#5r%b!#5r5i!#5r=b!#5r+N!zDQD4!z81`!#?L%eO4Q!#N71Cq!#N7'!#5r/R!#M~'!y@%d!#5r%c!#5r%a!#5r;a!#4t+b!#4t0b!#4t+c!#4t<c!#4t:d!sD%!#4t4!s?&!#4t1!s<'!w7%g03`\!#=K&!tp,eO1Q2pQ;5f2Q1fQ4rQ2Z!s%u:!'LQ3!s$KSD5Q4r!|e$!+4A$pO2SD6Q1IQ2pg03bFSD7!'CR%!{p%bg03bfSD8Q1CQ!sP'QD7QD5O1SD9O2SD:!#9o$!sD+:!s|$;!vD$cQSD<QD6QD:!s+$;g03d:SD=!s4$6Q2Tp-0QD6O2O3g03d`SD>!$?G&IQ1Nf!$B<$<!s4%Q1Ng03eESD?Q8E!&NL%!$I,&2p!s%$!%Ss$pO2QD9Q:pg03ecSD@!un$!s~%N!u6$7!t+0!s1,4!/H-&!v$'!s>%SDAQD5Q:!t0':pO2O<O<O6!+9Y/p+01Np+01M!$@}'4g03fHSDBQ1Z!y>,!v<$fh!s4'6Q!,\1';5!+5W&=!#3$%SDCO3e!,aO%jg03hcSDD!z=+!,Bf/!&_J$!%m}=;Q1;Q8iO1SDEO1SDFO1SDG!%n5%D!%]X$DHO2SDIO!%n55DGO2SDJ!$AT&SDK!%n5:!sf$!sP,!%n55DIO2O2QDK!$\i%DJO!%n50!sG%SDL!%n5%!s6$!%m3&DL!t+$!%n50!tC+!%n5>DHO3O3SDM!%n5+!s9$!t$+MQDJ!'^S~!'^S8C!&L[+!#='+WQC!$#T%D!#lb/KO2SD!0ne1WQC!'1h%DPQCpQC|O!#Ly/MO2SD!#@105PQCxQCy!#@K8!#mX%DRQ5SQCo!#@KYn!#4,%!#99+D2!te/JO2SDS!tK4!1C&%DTQCtQC!+gZ02LO2SDU!tP9C!+ZS%DVQC}QC~O4SDW!#@H0!#C6$!#:-'20!#@H%o!#@HNn!#@H7m!#@H3m!#@HGn!&:GiD!-sMBC^!#@H+f!#F6$!#UA'C|!#U;&SDYO4Q!#GH2!xS5Op!#Rs$!#4W%Z!#@\'j!#W,,!#@\5g!#:-$[!#@\%g!#@\5o!#@\=g!#@\+`!x5%SD\!#@_K[!#@_0qO4!yz$vO4Q!#Gl'D0!#@Q0!#VX&SD]!#@T&i!#@T%h!#@T%f!%y5H2!s;@!s%$D!%n4,SD^!#=^4_!s95`!%nD%D`!#7j$a!%y:/!&94-!sd$!%y28!t:$2O3QDHO4SDb!%y2/!w$JD!0&v'Dc!v~7!v_%SDd!vb%!xM&!&Nv0A8O1SD!,d4'SDfO2SDg!w43!%nN1DaO2SD!,~5&!%nN'OO2QDh!%nN2Da!%nN@!us$O4O2SDiO!%nN,!s^$Di!%yAVCY!}1,r!#O%$C}QD0!#8@/!zs:1!z%'!|x&j!|x+!#N\$!|x<hO!%m6+h!|u6u!|u>h!|u,!#OP%SDk!xs9!&F{$!#3U&!#3D0C!%b^0!#bO'SDl!|Z'jQ!xL%i!xL&g!#7'$!#5+$_!#=%$!%xg,DXQ!yV'!y+5Q!':CS;!sP7!sM-8V!zH,m!}'/nO1!s$ASDo!}N'o!}N%pQ7nQ!/mJ'!+%$-!st$!&Cw8DmO1SDqO!%xm+D!/m3&!s<%SDrO4SD!/m3&!v;'!%u'$!/m1$DZQDJO3SDt!}&9!uj%!1{4'D!+YY+DvO2SDw!s]4;Q!}Y/xO2SDy!$_E1Dz!}jCpO2SD{!}j2DgO2QD{!}j4p!}jB!/lu'D|!}j0pO1QD|!%y:;!{;;!#4o%!{;2!zt-!$yM$!zs8!%yH&Dt!%y/%Dg!%yH+D!/lt-Dg!%yH6DzQ82QDtQDfQDvQDx!%yH%D!#Kg'v!%yH'Dx!%yH%DtQ!%yH-!xg&j!xg$f0!%yH-!sA%!#3_'!+VH&!sP-!#`7~!#`71|!#Fx+OQD!+j,-2OO2SD!#]q4!'5o%D~QC{QDNO4SE!#]q/QO2SE!#6R05PQDSQDT!#Fj8!'7J%E2Q5SQC!%]]Y22!{q$E3!#Fm0P!th/NO2SE4!tN4!$`n%E5QD1QD2O4SE!'WK-2PO2SE!%Mg9Cr!sc&8!sV,IO2SE9QDRO4SE:!#F}0!#G<%E;!#G$+4!#G$$23!#G$M22!#8m$SE<!#G'021!#G'2!s8,!#G'>22!#`M~!#`M/i!#<x+p!v+$Q!#fU'DN!#J?+Q!#K_2!xi5!|M$!+Q7'E=!#=-'t!#hA,!#=-5kO!#=-+k!#=-5y!#=-=k!#=-+!15-?!#4n%|!#?G$D3O4QE9!sH1RQCn!#?q$!#=9/!#gV$!y6+1m!#4|$f1QDwQ!#842p+01l!#5Z%!+No$O3i2|2K!'jN$|!/r^+!#3{0i!#3{-SE>!':'-DGO!':'&DG!&I;%DJO2SE?O3SE@dSEAQE@!&H\%E?Q1!%s+,!&Ij+O!tj&!#eA%f0O2SEB!':90DG!/s/0!sd%!x8$DGO2SEC!%lk0!t+2!+:b,EDQDGf1O3SEEQ1IQ!s6$O2!'8'3!s^$!+$4$SEF!sa%G!u8$If0!tC&H!tn&0QEFQ>cQEF!'8'8O!|m$!sr&Ip!$L/$!#\j$!s+$!%oA+EJO6!td$F!v|&!#[m&!ta+o!{,+KQ=xO2SEL!zA$!#[I/!0Yl+!s]&20!tL&MO1SENO2SEO!$w>+O2SEPO!&b]6!so+EKO2SEQ!sZ1!&7k%!sT/EQ!+:i%QER!#[@+EL!s5&!#[0$EKQ>2O3SESQ7QQEK!+:R3ESQER!#Z}~!#Z}8DR!#;''!#7n+WQC!&ju%ET!#8<-TO2SE!,5m3C!1GZ%EVQDQQE2O4SEW!s]/VO2SE!&5A3D}QD~!#;<8!,#<%EYQ5SQDP!#;<Y7!#D3%!#;9+E!$wc-2SO2SEZ!tK4!&6c%E[QDUQD!'c5$!sZ+UO2SE\!tP9C!$jr%E]QE4QE5O4SE!+RA0!#>#%!#:~+9!#:~%8!#:~N7!#[$626!#:{36!#:{G7!#[$iE_!wd=!s+$Co!#:{'E9!#A#$!#a,'E2!#a#&SE`O4SEaQ!#B<2!xV1EN!#:o'!#BG$!#:o:20!#:o+!~p&!s$%SE!%P~&DP!#:r<20!#:r+|O4SEc!#:uBDRO4!yP$!u_$!#B0&E6!#:g0!#ar&O4SEdO4SEep+022QDwp!#66$D!#5O%!+?3I!s24D!&Ie,!#Ly%Ef!s95g!#Om%EgO2O3SEh!#Z=/!#Om-!sd$!#Om+!#P0/!&IY&=wO4SEi!&lN5!x?EP!x?3EbQ!w4,Ed!|?%2!#OT6!#Oy+EjO2SEk!vb3!#OC1EhO2SEl!#OC2wO2QEl!#OC2Eh!#OC@!ue$O4O2SEm!#OC-!s^$Em!#Z/Wu!|8+D!#5V$QE4QE6O4SEnQ!#H=15_Q!#Gw%!{i<!v:$!{i&1!{i0o!zy'V!{i>1!{i,~O4SEp!{iD!~:&E`O4!xe,E!#cA1!#lx&O4SEqO4SErp+023Q!x,%2!x,%20!#Yh0!#<;%N!+?U$EP!&l>,EMQ!&l>~!&l>4DT!#<%+1QEYO4QE\QE!+OH-2WO2SE!&`l05PQE7!#:%$!#;A'E[Q5S!#9c%!#;0U!+JO&!#;0,TO4QEUQE!tl$!%m,9D!%#h%Et!#<{+!#:L-O!#<j'!}3%:!#:L%9!#:LN8!#:L77!#:L37!#:LG8!#:Lju!#4P3!|h4!w72!#Cv&f0!#D@-!w:'!}:'EoQ!|/,Eq!vW%!{;:!&j^0!-K,'1XQ1[O1SEvQ2jQEvQ!#|D&20f!-Jq-E!&HX$[g03icSEx!sH&g03jgSEy!sP'Q5@Q1Y!'I^/!#F9+!'{--EzO2SE{!v|%SE|O3O2Q2C!t[&}!%?21!tI$Q!tD&Q;5g03kdSE~QE{O1O3SF0O2SF!+ID'SF!#IP&;XQ!s2%2WQE~!tZ-M!#H8/F3O1SF4Q2WQ1]Q!v&6!-[X3!t]0f0!u5$!u,3SF5QF1O3i2}1l!th$}Q!+#01!t9'f0QF1!sg4Q!uI,Q2T!sS$!tH,1oQ;5QF4O3O2SF6O2!t}+!s@%!x&,F7f:O6Q!wl@F3!wQ&F8g03mCSF9QF3!$&u$\Q;]!#JY$!v841oQ;\!t9/:!tq3\QF8!v<8QF6!#L/%!s|8K!s|/;!s|3K!s|B;^Q!-C1$]QEvg03nnSF<!t',^!v$+F8O5SF=!t[0!s5$QEv!#M4+Eu!}uQE{!}aDSF>!}d;!#l'?2!s51!#lI4!s;+;Q7vO1SF?!#Bb,F@!#Bs0!s$5SFA!#C,%FAO2O3SFBg040\Q3H!#Bl%!,%G-!sv$!#C/8!tF$2O3Q;AO4SFC!#C/%!um'2L!um'QF!#4Q$SFD!#Ap/FBO2SFE!#Ap1EkO2QFEO3dSFF!#As/FB!#As&SFG!#Av8!tT$O4O2SFH!#Av-!sa$FH!sa$Ig041HSFJQ1TQ2E!~B&!yH,E|QF0Q1[!'F46!y$5!s+-C|!#BH+!#fa%D}QE0O4SFKQE1!#8^F!#Vl%2Q2!2Yz0FLO2SFM!z4'!#fc&!#C'1E3!#Bw%2!#Bw-F!&/<&E2!z}'<O2!#M7$FO!#B^C!#D`,!{|,E:QA5Q!#e4$SFP!#e7&!#l[$EkQ4qO3SFQ!xy&DO5!#<W$pB!'Eh,FDO2SFR!'Eh$FRO1O;g0439SFS!$?p121!|I&pQEz!~A%!$9H2Zp+01Y!$9H&SFTO!1G~3!%RC$!sg$21O3!#8-'DC!'`R+Ez!'`I&3O4Q:tQ2W!#8Y+1Q:lO2SFU!s6+;5O2SFV!sf,FL!sf&SFWQE~QFMO1SFXQ:tQ1:!ss%!$CG$SFY!sl'O1!s0-:lQ;5!#\1%FY!%YM%!sE+O2!,Lf2:kQ:x!,L^a:}Q:FQ:{!,L&Q;2Q;0O!,KrA!uF$O3eO8SFZ!#=?%FW!#<w%!'dl/!{b'3!#_P$F[!{e/\!vu+]f!%cj&}Q2T!su%O2QFXg045=QFL!0:hx!0F/-DGO2SF^!+Vv&F_!%bPB!%b1,!0:4]!0E]0!v;-`O3SFa!&VmGFa!&Xh1!%cgQEHQC!1RC$!09y+!tX-bO2Q1IQFb!3+z+!%ch=F[!%ch$F[f4p!%/Y$!yT&2O6!yX&!}2/QFW!}m+1Q;5QFXO3!%kh%!sN'2!sN$]O3Q1[!#N~~!#N~2E2!#N~+UQE!+K;-2X!#oX'!#8D'E9!#OR+!-TW%!sT'Z!sT25PQEZQE[!#OI/tQ5SQD~!#OIY!-s/&!#OI,VO4QE!2W43C!%Mv$!#Pr&!tu/Y!uK3!sZ'DS!sZ%!sP+RO2SFc!#R2$!#Oy-!#c^%!#Oy+=!#Oy%<!#OyN;!#Oy7:!#Oy3:!#OyG;!#OyiFd!#Z8E!,e9+DQ!v%$!#>c+ET!#f^+SFeQEZ!xJ?!#>|14!#>|3f!#Pj+!#hV%!#>y2!y2+4O!#Z~+4!#?,/!1;@&D!/km0!wU14!#Z~'DNO4SFh!#?FBE2!yv&:O4QF!%$j0EY!#V6&!#[4/!#~|%!v:%!'9[$26!#EG%5!yR/!wS$!'#D&D7Q!$Po$F]O2O1SFj!#v|'FjQFjO3g0471SFkQ!#?V$3!s'$Q:k!#=u,!2|'&SFlp+01mg048ZSFm!so&D7!#LD'1SFnQFnO3SFo!sD&!wW&!w_+3SFpQ!$T{+]!#7[$!$Sz-!s9+!t'$?Q?T!$U$1Fn!sV0!t#&1SFqQ!$U#MDA!#F|'!tr'!vR%!#SJ+<SFrQFnQFqQFrO<SFsf0O4SFtQFp!#<`[!#;^-!#;GD!/4-'!+f/PCQ6Z!0K+$!#:Q%Q:jQ<oO2SF!%qE6gf0Q:!/R`$!/Tn$!#E%%i2~4LEN!&qd$~!ss&:kO2eSFv!#{D%!wT$!sA$kQ:kf0O2Q8}!~r&;QD8!sA+QFnO2SFw!/m6$Fx!s?,!}k-y!/k_$!y7,D!x,0D!y,,1D!+'Z$!y31SFzQFwQFyg049A!xx,!s%,k!x~:!s1/k!sS&!y#$g049g!s7%g04:JQ1k!tH&!#5a&!+8F&:k!/;%+:kO2!v:$!yr&FrOBSF{Q8}Q8}!sJ&8}O2O<Q!yf$!/n#1Q!yrX!0U`-!&xp?!,l<$}Q!#A}$|Q6M!+hQ,!z$Qf1Q8s!z$&kQFu!x<,!xv&!z&6!/[t%!z&0!s+$!/[r-~O4QFxeQFnf0O6SF}!z//g04:nSF~Q21!z4%3!z/,8O!#C3&w!wM$SG0Q1DQFwQ1}O2SG1O2SG2Q:HO2!sR&!sG&y!sG&3O2SG4!sG$g04<RQ!sT$Q!s9$QD<QG0QG1!s+$3QD=!s/$0!$c9%G0!$M=$!z~<!z^'QF{Q1}Q1!xz'1!xz$O6QD?Q:HO1O6Q!#3n&!&,3\M!#HsLg04=:!yI9!#I4U<p!#4k/!#HnA|!#Ia+!,sh+|O2!/j{+7!/h_:4!/mw$!zrJB012n!vp,:NQC5!yE0!#6#$:rO2SG5!{;+G5!{;-!wo$!/hL,!{G5!s+$n!/fx$!#6T&+01]!{U%5!{U-!{I$!{&&!#;~$G6eQG6!{[+G7O9Q1V!#=3&!#If%3Q:lQFl!/t,$4=^SG8!#Cw%!#W9%:l!#Pr55!#AX1!#=l&G9p+01mO6!#Df+4!t7&!sp$G9!t7&?GSG!$q6%25!t296!t2;;p+020!#Tw3xQ:kQ:yQFmQFoQFpQFsf2O4QFpQ;!~v%~O8Q;6eSG<Q;6!~`$:Q;5Q!#lW$2j!#iE+7f0!#@z%!te58!te;=!/Nn$!/go'fAQ:l!&'F+O6!&G5$!v,&!uk$G;!#ez$!s8$6!u}97!t>9!#N_%TQ1[f0O2SG>!#OU$f!#X<&7!t/$=O3O3!vN%!#Z]$!s~+9!#Fc2G?!s=$O3SG@f1!#FX59!#FX,9!#FX'SGA!'6O+!#FJ09!$:Q%GBQ:SQDJ!sK&G?O2f7!&Hh0rQG?!,'H$GCQG@!&/w-!ta%D!$O[1GE!&=Z'!uP3:!uP4F!s=$O3SGGf!&=82GCQ6VQC7QC8f0QGFQ2{!#5xX!#Wm-!#VAD!,0E'!-'gFE!,8&$kf1!uL/H!vO$!#3:-!$=B'!-$f$SGIf<O2SGJ!#3-$O!&5,5GC!&5,8!vq'G!#tC,!t$$O3SGKQ!&E^&GK!wq0!sD$L!wq3M!$=1/AQGGO2!xa$F!xa&N!&4U,!#P[,9O2SGOfaO6!1}W$1:QGBO2SGPf4f3O>i303Em'pB2130i312m0!s2$1i322MI!s2$2i332W!vp$33i342MU!s2$4i353LEN!s3$5!#XK';5!#u]+F\!z~$3!tk,i363MR2!sZ$6OB!s;$jQEOQ>cQEM!$Ar7F[!#Z8$!,%i9!sk'!s+$|!s+-S!s21012|!w{&E>!&F^$!$Er:EB!&GD-!$EQ1EC!&GC-EEQ1DQDGQED!$Dp'!$DS%D!s^%2SGQ!sp&0QEFQ!$Cf$!sZ%!0HP&!$xU630!$x=%30O2O3SGRO2SGSO!$x=53!t4$!'~|'SG!0go;!sf$!sP,!$x=5GSO2O2QG!0go&GTO!$x=0!sG%SG!0go&!s6$!$C<&GV!t+$!$x=0!tC+!$x=>GRO3O3SG!0go,!s9$!t$+WQGT!$D>/E_Q!$8u'yp!$8uh!s%22!'fW,SG!1YR4G!1YR4G!1YR&G!1YR$G[!$99;G!1YE<G!1YE&GRO4SG\!$99V!x$$3WO4SG]!$9<<SG^p!$9?7!v:'A7!uV1_O2SG`p!$9I@G[O2SG!'~A&!$9I'yO2QGa!$9I2G!1Y^A!uu$O4O2SGbO!#vQ,!s^$Gb!$9I8!$6=&!ty%!$6=9!yk$!$i#,E_Q!v,'!uY5!yi4!#{M,!yZ>!s%9!sY'8U!vz/c!ye3!sC/d!s95e!z&'e!z&%fQ!0a~7!sa$!z#&!0aq$GcO1SGgQ!0aq$G!$@|$GhO2SG!$@=&!v#'!$>}CGfO2SGj!xZ2G`O2QGj!xZ4f!xZB!$>}'Gk!xZ0fO1QGkO!+z|@!$%l4G]!$%V=Gl!y:$f0!y9<!0b-&G`!0b-+GhO3O3QEkQ9uQG_QEj!vb$h!#PI%EjO2O5O4!$4u2!$,Y'!$4V&!#xL&f0!$/^@GT!$/^%Gm!$,f82!$2J1QE~QGTO1SGnO3SGoO2SGp!#8k+q!$4#+!s2%2WQGn!$3_+F5Q!sU+!$2l>Gp!tY5!t6,Q!$2l9GnO3O2SGrO2Q!$2T%GmQF9!u$$!$2%9!$1i6!v';Gr!$1i2!$1Q6!sdA!$1Q/Q!$1L8GmO5SGs!t>0!s5$!$1L2!y{&!$0S6FBQ!$-3'!sM'!$-3,G!|{%SGtQFFQFGQFIQ!$+b;GmQGo!$+bD!$+54G]!$'R'FNQ!$&l+!$&1+!$%{AGtO2SGu!$%{$GuO1O;Q!$%v>!&TR$oQ!$%W<!#G0$!$%W:3!3[d&SGv!$%Z0FUQFVQGvQGvQFZQ!#}2$GvO2!#wp6Gv!#wp0!ss$!#wp5!sN$!#wp'!#pd4!#p%4G]!#oI'FgQ!#n>+!#m?UGvO2SGwO1SGxO!#mB&GxQGxO3Q!#m=5Gvp+01mQFvQF}Q!#WV=!ud&!#WQ5!si&!#W#<!s`&!#Vz/!s[$20Q!#UnGGw!#U<Sv!#U<2!w\'!#Tc9v!#Tc+GDf1Q!#Sh$!#SL'GT!#SD'!#Rd4!z<%:O3SGy!#RJ6!&sR,!#RJ]!#R?@^!15x/!#RtH!,]2$!$&d'!#RtFGQQ!,Y/$GH!#Re0Q!#RO;3I!#RO-!&f'-GLQ!#Q^4yO2Q!#QS/!#QD'!#Q9&pB213!#Q+%!s+$!#P'$!tF$34p!#Pk3Gv!#P^-p!#PW/OB!#OtN!3it/1f0!$2X%!sJ%9!sr,i373SOK!t9$7i383_H5pB0138i393_H4!s3$9i3:2BA!s2$:!#nQ$!&gn'1012!#9^%!tI$Si3;3_H!vJ$3;!sS+1!sS;<3_H2!sS$<!sSE=3_H1!sS$=!sSE>3_H!s3$3>!sSC!uJE?2_H!sr$?!sR?!#U]$@3AB!xX%@!s9$!&uZ;!wl:{!wl3Q@SQ>cQ@A!#VC7Akfa!#V@:Q@R!s`$P!s`9jf~!#VzBQ?pQ6>Q?oQ6YQ6^f0Q@Pf{!s\'!#WL3Q!ub-!s2%!+}4A!uz:!sJ%9OBi3A2A!t0$3AQ>Ff0O6i3B2A!|S%!tI%!,`4%!|9,!s-%Q<vQ6>Q<u!u1+=gfL!u17i3C3RD!#[B$C!{Y%!z~%i3D2U!tx$3D!y[C!{'I!z|I!zui!zoIQ;EQ6>Q;C!vE+;R!1h<$!vE,i3E4USR7!v@$Ei3F3B!s3&Fi3G3RD!wh%Gp!xT+3G!v{,H2I!#_1$!2[]$!1^-$!1E/0!,dG4J!sR'212aQ7SQ8x!#5p%!1$yA!yh:!sJ%!|d/6ig04A!1Jx%!,e8c!1^A,!,dGDQ1NQ8tQ!,d20Q!1[?&!s+$!}B6i3I4EXITpB213I!$</p26!032'5f4fXQ27!0tK'3fR!03w$2fO1f1!1{,&!#YN$g04B[O2SGz!2T#0fCfBOOfAQ2B!1vV$!$9&Ff?!$9#3f>!$8|/!s5,!$8y;f?!%1<l26!1GC0Q27!2T38fEfDQGz!2T30f<f;OOf:Q6tf9Q2Df7!uz&!xK$!#>G+0132i3J3USR!s3$Ji3K2B!s2%Ki3L3SEQ!s3$Li3M2M!s?%M!tt$Ki3N2st!s8$Ni3O2fc!s2$Oi3P1F!s1$Pi3Q2t6!s2$Qi3R2t!#=z$Ri3S2t!tM%Si3T2t!#=L$Ti3U3s1!#<W$Ui3V3s1!#<7$Vi3W2s!#5r$Wi3X2s8!s2$Xi3Y2s7!s2$Yi3Z2s!t0%Zi3[2s!t0%[i3\2s!t0%\i3]2s!#>5$]i3^2a!sb%^i3_2a!tx%_i3`2a!sn%`i3a2a!sn%ai3b2a!sn%bi3c2a!sn%ci3d2a!u'%di3e2a!u&%ei3f2s!s>%fi3g2t!sV%gi3h2t!s>%hi3i2t!sV%ii3j2tp!s2$ji3k2g!s2%ki3l2s!s2%li3m2ra!s2$mo").
Qed.
(* [comment removed for export] *)
Lemma rseq_walk :
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (st : mstate) (m0 m : mem),
  rmrep st m -> 0 <= c_seq (ctx st) < 256 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  munch rseqW m0 m -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1ba50) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch rseqW m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq st) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 (wz (c_seq (ctx st))) a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1ba24) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until m. intros MR SEQ MI MU WM. unfold rseqW in *.
  set (q := c_seq (ctx st)) in *.
  pose proof MR as (_ & (_ & _ & _ & US & _ & C6) & _).
  unfold RCTX, RMLOCK in *. atop_facts. unfold ctx_tail_cells in C6.
  replace (607744 + 912) with 608656 in C6 by reflexivity. replace (607744 + 848) with 608592 in US by reflexivity.
  (* [comment removed for export] *)
  assert (TL : forall (mj : mem) (stj : mstate) (ns : Z),
    0 <= ns < 256 -> rmrep stj mj -> ctx_tail_cells stj = ctx_tail_cells st -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mj ->
    munch [(607744 + 848, 607744 + 913)]%Z m0 mj -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 mj ->
    evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => exists (a6' : word) m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 31) a6' a7 s2 s3 s4 s5 (Z_to_bv 64 607736) s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1ba50) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ munch [(607744 + 848, 607744 + 913)]%Z m0 m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m0 m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (upd_ctx (set_seq ns) stj) m')
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 (Z_to_bv 64 255) (Z_to_bv 64 ns) a7 s2 s3 s4 s5 (Z_to_bv 64 607736) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x1ba48) fc None mj (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))).
  { intros mj stj ns NS MRj CTj MIj MUj WMj.
    pose proof MRj as (_ & (_ & _ & _ & _ & _ & C6j) & _). rewrite CTj in C6j. unfold ctx_tail_cells in C6j. unfold RCTX in C6j.
    replace (607744 + 912) with 608656 in C6j by reflexivity.
    pose proof (rw_cells_store_ok_at (run_segments psegs rc_inp rc_sp rc_mb) _ _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 (Z_to_bv 64 (607736 + 920)) C6j eq_refl eq_refl
                  ltac:(unfold wa; f_equal; lia)) as SOK.
    clear C6j.
    (* [comment removed for export] *)
    step. st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mX _ _) _) =>
      pose proof (rmrep_set_seq stj mX ns MRj NS) as MR1; unfold RCTX in MR1 end.
    rraw_store_finish0 (607744 + 912) [b8 ns] MUj WMj SOK.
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
    pose proof (munch_refl [(607744 + 848, 607744 + 880)]%Z m) as MUz. pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WMz.
    step. fix_lit_store. step. fix_lit_store. step. fix_lit_store. step. fix_lit_store.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (UZ : u8arr (run_segments psegs rc_inp rc_sp rc_mb) mX 608592 (zeros 32));
    [ apply (u8arr_of_rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 608592 32);
      lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX 608592 _ |- _ =>
        apply (rw_cells_congr (run_segments psegs rc_inp rc_sp rc_mb) mX 608592 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 32 (zeros 32)]); [reflexivity| reflexivity| cbn; split; [reflexivity| exact I]| exact H] end |] end.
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
              F (Z_to_bv 64 0x1ba50) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
      /\ a3' = Z_to_bv 64 (Z.b2z (is_bouncing sc st))
      /\ munch rseqW m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' /\ rmrep (step_seq (account_bounce sc st)) m')
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 sc) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 RMLOCK) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1b770) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. Import MM06.F_ntf_C. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM09. Import MM09. Import MM09.F_am_D.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM20.RF_ntf_C. Import PM15. Import PM15.RF_am_A.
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
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1af10) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until pv. intros MR MI FMH MSh HN HP MSn MSp SELF FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (rmeta_slot_bounds st m h MR MSh) as (HB0 & HB1 & HB2 & _).
  pose proof (rmeta_slot_bounds st m nx MR MSn) as (NB0 & NB1 & NB2 & _).
  pose proof (rmeta_slot_bounds st m pv MR MSp) as (PB0 & PB1 & PB2 & _).
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells, rsecw in C1. rewrite FMH in C1.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. atop_facts.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (conc st h, conc st h + 40); (conc st pv, conc st pv + 40); (conc st nx, conc st nx + 40); (607744, 607744 + 928)]%Z m) as MU.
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 607744 _ |- _ => exact H end.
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
    change (conc st h) with (conc (set_head LFree None st) h). change (Z_to_bv 64 607592) with (Z_to_bv 64 RSSP_GUARD).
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 607744 _ |- _ => exact H end.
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
    change (conc st h) with (conc (set_head LFree (Some nx) st2) h). change (Z_to_bv 64 607592) with (Z_to_bv 64 RSSP_GUARD).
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
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1af10) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
  change (Z_to_bv 64 607592) with (Z_to_bv 64 RSSP_GUARD). change (Z_to_bv 64 607736) with (Z_to_bv 64 RMLOCK).
  eapply (ram_b0 sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ x1 raw s0o s1o s2o s3o s4o F fc m junk lo _ st q);
    [exact MR | exact MI | exact MSq | lia | exact FR | exact ST | atop_facts; lia | lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ram_disp0 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_free_meta_head (ctx st) = None -> c_avail_meta_count (ctx st) = 0 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                                   s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1af64) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1af10) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import F_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.F_ntf_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_B3. Import MM07.F_am_A. Import MM07.F_am_K. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM10. Import MM10. Import MM10.F_am_E.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM20. Import PM20.RF_ntf_A. Import PM15. Import PM15.RF_am_A.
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
        F (Z_to_bv 64 0x2150c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
             F (Z_to_bv 64 0x1af10) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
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
          F (Z_to_bv 64 0x1ae5c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 607744 _ |- _ => exact H end.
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
        lazymatch goal with H : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) ?mX 607744 _ |- _ => exact H end.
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
