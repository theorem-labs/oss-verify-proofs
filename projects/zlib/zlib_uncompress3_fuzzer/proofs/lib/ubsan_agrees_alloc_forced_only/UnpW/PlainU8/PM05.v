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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM04.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM05.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM03.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RF_enframe.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RF_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RF_malloc_small.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM20.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM18.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RASlot_W2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RASlot_W4.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RASlot_W3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM05 () := KReplay.lz_vm "#%4'I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t6~loc4aptrI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00!w}v!vh&8ASlot_W06ta_rel!tZ45Logic2eq!xC~!xC&optr!t2~!z_$activeK!wXC1!w8~!w8&93gmf!vs~!vs%7m_freed!t5~lloc<get_me!yZ$c!x2~!x2$m_nextC!zf73not!xKD2C:!touUnpW7PlainU8:R!tx%Rep5rmrep!v0v3Lib3Mem7mem_invC4ELinuxProcessSemantics?!s<23Run<run_segments!v'~!v'$4PImg5psegsC8!|cuRunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!y>z4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!#;Z=Z03!#;5F1!u;z5Frame3stk!zp~!zp$;!}u&Tree<rpres_exceptC<!|9~!|9$M059R!#8o&7CANSEC16rta_f!#3Kv!#:128gmf_geom!#>C73and00!wDv!#>?&MM159!#69'9meta_slot!zp<2le!zo@1!#<L~!#<L$avail!to>!u3=3pow!u4@2!x`}>!s,%Facts_AS5mw_ok!vK~lloc5m_mem!t3~lloc:m_last_idx!t8~lloc;m_sizeclass!uK~!uK&freeable!#HR~loc4conc!#6^~!#6^26rimplT!#52~!#52$16ta_act!#:<y6MState2MSC!#Q/?7Z_to_bv!#6D~!#6D/2wz!t:~MM15=F_m!sG&ree3sxv!x<wCommon8PropExec7seg_rom!zj~!zj$<!zj&Kit_BAr!#:1'_bounds!ydz8RunConst4ATOP!#T@8or00!#9R;6modulo!#:6<ge!#?5~!#?5%7gmf_grp!#VQ9x!#X#w!#4}/ghdr00C3!}I%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#\^=N00!~U'7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#97~loc8s_group!#;Y~lloc6g_meta!t4~lloc<g_!#[w$_idx!zj~lloc7cellval!#[Y~!s>$9cell_rea!#[[~lloc:get_shadowC!#Z2:3fst!sC=sndK!w<~!w</2!#\>75proj2!#6%~!#6%$09tr!|G&K!#6':1!tU~!tU'8tr_g!|g$!tT76eq_ind!sB87f_equal!sC88!s_%_r!#9k~!#9k%6gmf_mw!#5>~loc8m_maplen!#@z|7RunDraw:atop_range!y2:q01!#EL@;bv_unsigned!#>R;>pow_pos_nonneg!#=K74True!#?^=:pow!sf&!#e];!#o:$2I4!sj&9micromega:ZM!s1';!t#%!vo$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!wDB!t876VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!u|C7!sQ'0C!su;5eKind!#vV<uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL1!xl>5PExpr!{lF3Op2!tg8!sp2!y`>!vb$1!t8I1!wp<8B!uN&!sH6!|7-CZ!sT$Checker_sou!xM?bool!#}w-!sF81!t@A=!t@0C!{=<4f!#;Z:6eq_sym!#Vq~te<!#8#&_lit!x>E3!wvI5!spE7!wE=prod!#FF~!s>$1M!#e1<eqb!sC<4lan!#Fy~lloc9mask_upto!t7~lloc@group!#Kl,!#O_&!#{3%;from_!s2%!#H6;2idK!x:A1!#hw=N01!t$<4negb!#Bi~loc8optr_eq!t6~!t6$:set!w/&!t8~llocDset_!xG4!{S<su!{S=3lt!v6~!v6$9span_loo!#VZ~lloc4UNIT!u`=mul!xp~!xp%ize_!#l`z!#L71!#i#$vz!ug<9mod_smal!#t,<4one!#~-<9land_!sI$!#dt~nU8!#zr'48rt1_reg!td=6eqb_eq!#3;~loc8a!#3;&!#j;~13;!s2%Kit_B;!tB'_eq!uu?!#bK04Init6Specif7sum!#@i$!#?V79False_in!#OK<9bits_inj'!#ASA2!si<7testbit!#W5~!#W5%7tr_bits!#[h<orb!#Bx'4Bool!s'$:orb_true_r!sD68orb_pro!$&0~!$&0&9gmf_a!u:$!t;~!t;/f!vO@4and!#AQ=pred!#D$D4!#UV<ones_equiv!{H=ltb_!$%N=C!yv&_!sr$!#VK$!#4rAspec!t>=!{Y$!$En85!|@$!#JH3!#X;-1!#nb~loc4meta!#GS~!s>$5guar!#Ft~lloc6ta_fin!t4~lloc=decay_bounce!#m~~!|j$upd!#n$~!#n$&;m_set!$2l%!t9~!t9,!$IM$!|C;5ldiffK:!tXy4SM095STree5stree02!|t~lloc2ev00K!t2~!t2&6!t2~lloc<undef_reason01!$@Y~!$@Y4implT_!tP$!yO<8land_0_l!#>]~!#>]%;rec!{2$gai!#<M~!#<M%8gmf_sc48!#`]E7!w`~!w`4?!w`&from_ev!$4Rz4Exec8evt_monoI!$P?I>Riscv!sE+=machine_!$`x|!$Id,mkR!$T[~!$T[1:RSSP_GUARD!tD~!tD34RCTX!t>~!t>36RMLOCK!x#~me5munch!t1~me5wmono!#RX~!#RX/3>ract_span_walk!$jh~loc6!$&V$!|nx!#7,2=tr_!$'q,!t?~!t?&<!$h:$_tran!#Mn~!#Mn%0>!t>&!#9a&!#V1~08<!s2%Kit_A3<land31!#~=$C=!zk~!$V><5PHASE:ravz_block!$#m8or0!$/P~!$/P&>!#dA%!#>6|!#3&+B!$^2&!z%%por!#XD~!#XD%9=disjoint_high!#R6<of_na!#>'z5Cells:!ut%size!$GP~!$GP3=r!#iu$!$GL%!#BN&5Lists4List2In!xi~meFstk!xd,_!wY'!#C]~!#C]2B!$ar-!#5C%!wK~!wK4I!tN0of_munch_cov!~_83and01!$cj~!$cj=:!$cj$_gr!#`d~!#`d%07tr_!$X8y!#8X+!#gc1ivs_covered!#@C~!#@C6next_walk!vy~!vy'A!#<Z,!$|[7!#9d+1!#Q;<eqb_refl!$Wa~!$Xu/A!#:4,!u,'!#P33!$7275!sOK7!#eoD5!}4~!}4Gct!#zE<7eqb_neq!#H@~!#H@7kip!z{$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RASlot_W9.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.ASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.ASlot_W3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM04. Import MM04. Import MM04.ASlot_W4. Import MM04.ASlot_W5. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM06. Import MM06. Import MM06.ASlot_W6. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM05. Import MM05. Import MM05.ASlot_W7. Import MM06.ASlot_W8. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W9. Import MM06.F_ntf_C.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM21.RF_mm_syscalls. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RF_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RF_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RF_malloc_small. Import PM20. Import PM20.RF_ntf_A. Import PM20.RF_ntf_C. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. Import PM18. Import PM18.RMallocKit_A3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W4. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W3.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Definition rta_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ RCTX <= a < RCTX + 928
  \/ (exists q, meta_slot st q /\ conc st q <= a < conc st q + 40)
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9).

Lemma rta_fp_stack st lo sp a : lo <= a < sp -> rta_fp st lo sp a. Proof. intros; left; assumption. Qed.
Lemma rta_fp_ctx st lo sp a : RCTX <= a < RCTX + 928 -> rta_fp st lo sp a. Proof. intros; right; left; assumption. Qed.
Lemma rta_fp_meta st lo sp a q : meta_slot st q -> conc st q <= a < conc st q + 40 -> rta_fp st lo sp a.
Proof. intros; do 2 right; left. exists q; auto. Qed.
Lemma rta_fp_grp st lo sp a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 9 -> rta_fp st lo sp a.
Proof. intros; do 3 right. exists b, gh; auto. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section PHASE.
Context {R : Type}.
Variables (K : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).
Variables (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (st : mstate) (m : mem) (sc lo : Z).
(* [comment removed for export] *)
Variables (ra sp gp tp t2 s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis TAF : taf st sc.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 144.
Let spv := bv_unsigned sp.
Let RR (t0 t1 a0 a1' a2 a3 a4 a5 a6 a7 : word) :=
  rt1_regs sc ra (Z_to_bv 64 (spv + -144)) gp tp t0 t1 t2 s1 a0 a1' a2 a3 a4 a5 a6 a7 a1 s3 s8 s9 s10 s11 t3 t4 t5 t6.
Let FRM (junk : list byte) := rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(* [comment removed for export] *)
Hypothesis HK1 : forall stX g3 msk k m' (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word),
  ta_rel sc st stX -> active stX sc = Some g3 -> gmf st sc g3 ->
  msk = m_avail (get_meta_rec stX g3) -> 0 < msk < 2^32 -> lowbit msk = 2 ^ k -> 0 <= k < 32 ->
  rmrep (upd_meta g3 (m_set_avail (msk - lowbit msk)) stX) m' -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' -> stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo spv ->
  rpres_except (rta_fp st lo spv) m m' ->
  rimplT o (K (upd_meta g3 (m_set_avail (msk - lowbit msk)) stX) (lowbit msk)) s Q
    (MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz k) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).

Lemma rfin_block : forall stX g3 msk mZ (t0 t1 a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stX -> active stX sc = Some g3 -> gmf st sc g3 ->
  msk = m_avail (get_meta_rec stX g3) -> 0 < msk < 2^32 ->
  rmrep stX mZ -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mZ -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mZ (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) mZ lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mZ ->
  rimplT o (ta_fin stX g3 msk K) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g3)) (wz (sxv msk)) a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1b644) fc None mZ (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until junk. intros TR HA GM HM MR0 MRZ MIZ FRZ STZ PEZ.
  destruct (gmf_geom st stX sc g3 TR GM) as (MSZ & RAZ & RFZ & MWZ & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds st m g3) as GB0.
  pose proof (rmeta_slot_bounds stX mZ g3 MRZ MSZ) as (Gpos & GC & GI & _ & _).
  destruct (lowbit_facts msk ltac:(lia)) as (k & Hk & LB).
  unfold ta_fin. riprefixT. unfold RR, rt1_regs.
  eapply evt_mono.
  { eapply (rfin_walk stX mZ g3 msk lo MRZ MSZ ltac:(lia) CLO); [| exact FRZ| exact STZ| unfold spv; lia| exact MIZ].
    rewrite unsigned_lit by lia. symmetry; exact ECONC. }
  cbv beta. intros ms' (a1' & a2' & a3' & m' & k' & Hk' & LB' & -> & MU & WM & MI' & ST' & MR').
  assert (k' = k) by (rewrite LB in LB'; apply Z.pow_inj_r in LB'; lia). subst k'.
  eapply (HK1 stX g3 msk k m'); try eassumption; try lia.
  eapply rpres_except_trans; [exact PEZ|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
  cbn [ivs_covered]. split; [|split; [|exact I]].
  - intros x Hx. apply rta_fp_stack. unfold spv in *; lia.
  - intros x Hx. eapply rta_fp_meta; [exact (gmf_slot _ _ _ GM)|]. rewrite <- ECONC. lia.
Qed.

Lemma ravz_block : forall (pc : Z) stZ g3 mZ (t0 t1 a1' a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  (pc = 0x1b5c0 \/ pc = 0x1b5cc) ->
  ta_rel sc st stZ -> active stZ sc = Some g3 -> gmf st sc g3 ->
  rmrep stZ mZ -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mZ -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mZ (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) mZ lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mZ ->
  rimplT o (ta_avz K bail stZ g3) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g3)) a1' a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 pc) fc None mZ (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until junk. intros PC TR HA GM MRZ MIZ FRZ STZ PEZ.
  destruct (gmf_geom st stZ sc g3 TR GM) as (MSZ & RAZ & RFZ & MWZ & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds stZ mZ g3 MRZ MSZ) as (Gpos & GC & GI & _ & _).
  destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & Hgh & GMg & AIR & SC0 & UNK).
  destruct (proj2 (tr_groups _ _ _ TR b) (ex_intro _ gh Hgh)) as [gh1 Hgh1].
  destruct (tr_gmeta _ _ _ TR b gh1 Hgh1) as (gh' & Hgh' & GM1 & AI1). rewrite Hgh in Hgh'. inversion Hgh'; subst gh'.
  pose proof (gmf_mw _ _ _ GM) as (LI0 & _ & _ & _).
  assert (AI1R : 0 <= g_active_idx gh1 <= 31) by (destruct AI1 as [?|[? ?]]; lia).
  unfold ta_avz, activate_group.
  destruct (m_avail (get_meta_rec stZ g3) =? 0) eqn:AV0; [|unfold guard; apply rimplT_undef].
  apply Z.eqb_eq in AV0. unfold guard at 1. cbv beta.
  rewrite EM, Hmem. cbn [default].
  replace (group_active_idx stZ b) with (g_active_idx gh1).
  2:{ unfold group_active_idx, get_group. rewrite Hgh1. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
  set (act := mask_upto (g_active_idx gh1)). set (f := m_freed (get_meta_rec stZ g3)).
  destruct (Z.land f act =? 0) eqn:MZ; unfold guard; cbn [negb]; [apply rimplT_undef|].
  apply Z.eqb_neq in MZ.
  rewrite get_meta_rec_upd_same. cbn [m_sizeclass m_set_avail m_set_freed].
  assert (EMb : m_mem (get_meta_rec stZ g3) = Some b) by (rewrite EM; exact Hmem).
  assert (HG : bv_unsigned (Z_to_bv 64 (conc st g3)) = conc stZ g3) by (rewrite unsigned_lit by lia; symmetry; exact ECONC).
  (* [comment removed for export] *)
  unfold RR.
  eapply (rimplT_evt o _ _ _ (fun ms' => exists a1x : word, ms' = MS (rt1_regs sc ra (Z_to_bv 64 (spv + -144)) gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st g3)) a1x a2 a3 a4 a5 a6 a7 a1 s3 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b5cc) fc None mZ (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))).
  { destruct PC as [-> | ->].
    - eapply evt_mono. { eapply (ravz_pre_walk stZ mZ g3 sc MRZ MSZ AV0); [exact HG| exact MIZ]. } cbv beta. intros ms' ->. eexists. reflexivity.
    - apply evt_done. eexists. reflexivity. }
  intros ms0 [a1x ->].
  riprefixT. eapply evt_mono.
  { eapply (ravz_walk stZ mZ g3 b gh1 sc MRZ MSZ AV0 EMb Hgh1 AI1R RFZ MWZ MZ); [| exact SC| exact HG| exact MIZ].
    intros i. pose proof (taf_bnc _ _ TAF i) as B0. pose proof (tr_bounces _ _ _ TR i ltac:(lia)). lia. }
  cbv beta. intros ms' (a2' & a3' & a4' & a5' & a6' & a7' & m5 & -> & MU & WM & MI5 & MR5).
  set (st4 := upd_meta g3 (fun r : meta => m_set_avail (Z.land f act) (m_set_freed (Z.ldiff f act) r)) stZ) in *.
  set (st5 := decay_bounces (m_sizeclass (get_meta_rec stZ g3)) st4) in *.
  assert (TR4 : ta_rel sc st st4).
  { eapply ta_rel_trans; [exact TR|]. unfold st4. rewrite upd_meta_put. apply ta_rel_put_meta.
    - repeat split; reflexivity.
    - cbn [m_avail m_freed m_set_avail m_set_freed]. intros i Hi Hb. fold f.
      apply orb_prop in Hb. rewrite AV0, Z.bits_0. cbn [orb].
      destruct Hb as [Hb|Hb]; [rewrite Z.land_spec in Hb| rewrite Z.ldiff_spec in Hb]; apply andb_prop in Hb; destruct Hb as [Hb _]; exact Hb.
    - cbn [m_avail m_freed m_set_avail m_set_freed]. fold f. intros _ Hf.
      pose proof (land_upper f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)).
      pose proof (ldiff_le f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)).
      pose proof (Z.ldiff_nonneg f act). lia. }
  assert (TR5 : ta_rel sc st st5).
  { eapply ta_rel_trans; [exact TR4|]. unfold st5. apply ta_rel_decay.
    pose proof (taf_bnc _ _ TAF (m_sizeclass (get_meta_rec stZ g3) - 7)). pose proof (tr_bounces _ _ _ TR4 (m_sizeclass (get_meta_rec stZ g3) - 7) ltac:(lia)). lia. }
  assert (FR5 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m5 (spv + -144) (FRM junk)).
  { eapply rw_cells_transport; [exact FRZ| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
    intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia. }
  assert (ST5 : stk (run_segments psegs rc_inp rc_sp rc_mb) m5 lo (spv + -144)).
  { eapply stk_transport_disjoint; [exact STZ| exact MU| exact WM|]. apply disjoint_high; [|lia].
    intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia. }
  eapply (rfin_block st5 g3 (Z.land f act) m5 t0 t1 a2' a3' a4' a5' a6' a7' junk);
    [exact TR5| | exact GM| | | exact MR5| exact MI5| exact FR5| exact ST5|].
  - unfold st5. rewrite active_decay. unfold st4. rewrite active_upd_meta. exact HA.
  - unfold st5. rewrite rec_decay. unfold st4. rewrite get_meta_rec_upd_same. reflexivity.
  - pose proof (land_upper f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)). lia.
  - eapply rpres_except_trans; [exact PEZ|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
    cbn [ivs_covered]. split; [|split; [|exact I]].
    + intros x Hx. eapply rta_fp_meta; [exact (gmf_slot _ _ _ GM)|]. rewrite <- ECONC. lia.
    + intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
Qed.

Lemma ract_block : forall stY g2 msk mY (t0 t1 a1' a2 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stY -> active stY sc = Some g2 -> gmf st sc g2 ->
  msk = m_freed (get_meta_rec stY g2) ->
  (forall mn, m_next (get_meta_rec stY g2) = Some mn -> gmf st sc mn) ->
  m_next (get_meta_rec stY g2) <> None ->
  rmrep stY mY -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mY -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mY (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) mY lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mY ->
  rimplT o (ta_act sc K bail stY g2 msk) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g2)) a1' a2 (wz (sxv msk)) (Z_to_bv 64 2) a5 a6 a7) F (Z_to_bv 64 0x1b598) fc None mY (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM05 ()) [] "#3;Op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001XS11g003<S12g003ZS13g004=S14g004[S15Q!s%1g005@S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005eS1>Q13Q14Q18!s\%?O1pB1!tU$@Q1=!s%5g006GS1AQ1?O1g006gS1Bp,2scp,2stf;O3g008SS1Cg008mS1Dg00:QS1Ef<!sN$O2g00<7S1FQ11f;O2S1G!s[$<YS1H!sl$!sN$f<O3Q1CQ12f<g00>BS1Ig00?iS1Jf>f=O2O1O3Q11!sK$Dg00AUS1KQ1Jf@f?O2O1S1LQ!t4%0O2S1MO3Q!t/01O3S1N!uf%i202mnpB1120g00C;S1O!t#%Q1Lg00CTS1PQ11O1O3!uo$D6S1Qp,4RCa1p,2rcfAf>O4g00EgS1Rg00GJg00HCg00In!sO&!s`$KO!s4/Lo!s4+O4S1Sf?O2S1Tg00NOQ1Sf@g00P4S1Up,3spvg00PQS1V!xg2PoS1WQ!xc%XO1S1YO1!x@%ZO1S1[O2S1\p,3FRMf8O1!tv$QTQ1SfAp,2loQ1\!s:$S5!t\&g00TnS1]!vM'lo!tN%O3S1^p,1mfB!sW$VlS1_!xi%F!vt%Ef:f8O6g00XXS1`g00Y3S1afFfEO2Q1`Q!s:$ZfS1bg00[BS1cg00[`S1dQ1J!sM%S1eO1S1f!yB$]GS1gQ1fg00]cS1hg00^@S1i!us$!{T&jQ1iQ!{K%kO2S1lO2!t;'Q1bQ1cQ1IQ!s{%mO2Q1gQ1mQ!sL+g00^^S1n!sH$!sY$!yh&`MS1o!s<&oQ1J!u_%!to$pO1S1qO3!sU'2g00b2S1r!sU&rQ!sI%s!sI1c\S1t!sI&t!sI&u!sI1eGS1v!sI&v!sI&w!{r'g00g1S1x!vm'x!ta-yO3O2!s$1!s~$afGfF!v,3!w3$!s>$S1zO1S1{!v6&{Q!v\:!sL$|!sL&|!sL/n!sC$!vW+!vJ$z!vR1!t6$}!}h%!ua&!vB$z!vJ&!sA3t!sA&t!sA5v!sA&v!sA+!s>%x!u]'x!tA+!v/3g00hUS1~!}n/p,1Rp,1og00jHS20!s6%2scp,1Kp,4bailfH!t&$7p,1sp,1Qg00l2S21p,2RRfDfCg00mSS22Q1<!tN+GO2O2fBfAg00n9S23g00oeS24fFO1O1Q!sT&jO2S25f@f?f>O:p,1F!s@'i!~C-W!s%$!s22W!s54!{u%26O1S27!~a%!~g&28!s5/!s$$2S29p,2fcQ1PQ1=O1S2:fEg011VQ1SO1S2;O7O8f0Q1afIfH!yY8JfIO2S2<O1S2=!y3%2=!yY:!sL%>!sL&>!yY12<!yY2!s7%!yY,!t6$?O1S2@!y\2!sP%rQ!sD%A!y_2!sD%t!sD&B!yb2!sD%v!sD&C!ye/!uQ$!x=+!tM$D!yh3!v06KfJO2S2EO1S2F!ub&F!v0;!sL$G!sL&G!v02E!v03E!v01!t6$H!|c4!sM%rQ!sA4t!sA&t!sA5v!sA&v!sA+!u|'!uE$!u|+J!|c3Q!|\9Q!|W:L!sv$!|W+Q!|R'HfGQ!|M1K!|M$FfEQ23Q24fJ!|C%5fDfCfB!|8'!{#&2:fIQ!zm,!wW1MfLO2O1S2I!w-&I!#59:JfNfMO2S2JO1S2K!sU&K!w]2J!w]3J!w]1!sh$L!w]5J!w]&LO1S2M!w`3J!w`&!sD$N!wc3J!wc&!sD$O!wf/!u$$!vT+!tJ$P!wi3!u]4OfNO2S2QO1S2R!u]&R!u]2Q!u]3Q!u]1!sh$S!u]5Q!u]&S!z<5Q!uZ&S!z<5Q!uW&S!z<1!tw$!uT+N!z<1!z:RP!st$!z:5LfK!z:2O!z:$JfI!z:&N!z:'!#8V$!z:4M!z:7!w/$QfP!z:%T!w+&T!#<#1JfRfQO2S2U!w53U!w51!sK$V!w55U!w5&V!w55U!w5&VO1S2W!w83U!w8&!sD$X!w;/!t`$!v'+!tG$Y!w>1!u2'SfRO2S2Z!u23Z!u21!sK$[!u25Z!u2&[!u25Z!u2&[!yA5Z!u/&[!yA1!tZ$!u++R!yA/!y?RT!sr$!y?5PfO!y?2S!y?$NfM!y?&R!y?'!#5>$!y?4Q!y?-!v_$UfTO2!v\21JfVfUO2S2\!ve1!s:$]!ve5\!ve&]!ve5\!ve&]!ve5\!ve&]O1S2^!vh/!tL$!uZ+!tD$_!vk/!tz1WfVO2S2`!tz1!s:$a!tz5`!tz&a!tz5`!tz&a!tz5`!tz&a!xa1!tI$!tw+V!xa,!x_RX!sp$!x_5TfS!x_2W!x_$RfQ!x_&V!x_'!#3c$!x_4U!x_-!vR-YfX!xe%!vO,X!#R/&!vL-1JfZfYO2S2b!vU%!sS'!s:$c!va5b!va&c!va5b!va&c!va1!t-$!uU+Y!va/!tW1[fZO2S2d!tW1!s:$e!tW5d!tW&e!tW5d!tW&e!tW1!t-$!tW+Z!tW'!x8R\!sn$!x85XfW!x82[!x8$VfU!x8&Z!x8'!~\%!x84Y!x81!v5']f\!x8%!v2,\!x84tQ1Jf^f]O2S2f!v8%!sS'!s:$g!vD5f!vD&g!vD1!sk$!u:+]!vD,!t:1_f^O2S2h!t:1!s:$i!t:5h!t:&i!t:1!sk$!t:+^!t:%!wVR`!sl$!wV5\f[!wV2_!wV$ZfY!wV&^!wV'!}S%!wV4]!wV4!up$af`!wV%!um,`!wV4vQ1Jfbfa!sP%v!sP+a!sP'!uy'!sJ$!tq+a!uy'!so1cfb!so3b!so3!sJ$!so+bO2O3!vhRd!sj$!vh5`f_!vh2c!vh$^f]!vh&b!vh'!|'%!vh4a!vh4!uM$efd!uM3d!uM3ffe!uM-eO2O3g013A!#^W/gfdfffUfMO7!vY$gQ1cQ1xfgffO2S2j!vp&bQ1UQ2j!#RV3!#[+'2kO1S2l!s2%mO1S2nO2S2og015@S2p!t<$O1!su$g016eS2qQ1bQ2o!sz1!s%8;!#Ry-S2r!s3/sO2!tm$!skD!s%%!#T<'Y!se%tO1!s$=S2uQ2j!}z0g017?S2v!v''7O1S2wO2Q1c!v}$7_S2xQ!sF+2rO1S2yO2!to,2!vO&zO1S2{O!#C?0!wE'hfgO2S2|!wE0|Q!vs%}Q!vn1Q!vi&}Q!v+'2uQ2|!#4&02v!sg$!ty'Q!tt&|Q!tl$!tW,!{`Ri!ty$!{`5efd!{`2h!{`$cfb!{`&gO!{`&af`f_!{`5f!{`-!v5'jfi!uL+!v2$1xfkfjO2S2~!v;%30!v;930!v;0~!v;5~!v;5~!v;5!tG-lfkO2S31!tG&2!tG:2!tG/31!tG431!tG431!tG1!wZRm!ti$!wZ5ifh!wZ2l!wZ$gff!wZ&k!wZ'efdfc!wZ5j!wZ-!u}'nfmO2!uz$!uw9!sL%of!vC$3!sO&!v0-3!v053!v053!v03!t,1pfoO2S34!t,54!t,54!t,54!t,/!w5Rq!tL$!w55mfl!w52p!w5$kfj!w5&o!w5'!|T%!w54n!w5,!uc/rfqO2S35!uc55!uc41xfsfrO2S36!ul56!ul1!s]1tfsO2S37!s]57!s],!vIRu!s|$!vI5qfp!vI2t!vI$ofn!vI&s!vI'!{C%!vI4r!#;n2!u;%vfuO2!u841xfwfvO2!u>,g018;!tH$!u&$fwfjO4g019fS38Q11Q11Q38g01:@S39Q39!vL'D!#JE-yO2S3:O1!#u0%1O2S3;!#@k+>Q39O1g01;fS3<!sy$9g01<:Q11g01<Ng01<lS3=g01=JS3>!#9f$=cS3?O4S3@g01><Q3=Q3>g01>]Q12Q3?g01?;O6S3AQ39O4S3Bg01?Y!t-$@Q!s<+Cf1g01@2S3D!t|$O1O6Q1FQ39f0O2S3EO3S3F!uN+g01AZS3Gf0!uF+y!#AP$!#]G+g01C@S3Hf0O!ub$IQ1bQ!s5%Q1rQ3:O!#5E11t!s;$!wR%!s9%3Hf1!#Hq0zO2S3JO1S3KO3!#xP$!sb$!tC&!t|%LQ1gf0Q1iQ1XO1S3MO2O2S3NQ38!sS$2Q1Cg01DlS3Og01FUS3Pg01H>S3Q!t5$g01IhS3RQ3=Q12f4!#Dk$Ug01JES3S!s=,f2O2!y7$JbS3T!ua$3i211hpB0121O2!#zC&21opB1122S3UO!#=m'i232g!sR%3O2i241b!s3$4O2Q!yq-Q!yl53JO1Q!yV'!w`-Q!w[0!vL$V!w^+!wJ03K!wE5J!wEC{!#Dv$!w?&!uA/!u;'!u6%!~YRzfyfx!~Y6vfu!~Y2y!~Y$tfs!~Y&x!~Y'rfqfp!~Y5w!~Y-!vi:!uR'|O2S3W!vuG!sP$X!vu91rQ3W!{A7W!vzC}O2S3YO1S3Z!w$@!y#:Y!tm+!{S$[!#3a2Q!#3\&Q3BQ3Cf2Q!~J/3E!sV,!ud2}!~8-!yX1Z!u\5Y!u\C~!yX012Q!}M1Q3OQ3PQ!}>&Q!}9+5!}9&Q!}4+5!}4'Q!}/'!}&1!|}%!v]3!zWR~f}f|!zW6zfy!zW2}!zW$xfw!zW&|!zW'vfuft!zW5{!zW,!zN9p+01@O2S3\!wP+4!wP+!xD<4!xDJ!t++]!{,=\!{,7\!xOBp+01AO2S3^O1S3_!xXU7!xX47!xXR!{~1^!v]+5!v]E5Q!#;G41O2S3`!vg21!vg/!uf$aO!#;E/!v8&!#B]$!vD&3_!vn5^!vn42!vn4B!|BY8!vh48!vhP!|:Qp+01C!t|$!v1%!|C5~f}!|C1!uR'2f|f{!|F%!sb%!|I&!#8e$!|I3!zy$!#et7!s{+C!#XN$!xd$7O2S3b!xgC8!xg64O2S3c!xg24!xg/D!#A'2Q3Hf4!xd-4!x:4DO2S3d!|h7d!xx45!sd4EO2S3eO1S3f!x~U;!x~4;!x~R!v`?9!v`65O2S3g!v`25!v`/E!v`75!#D`$h!vc&5O1Q3f!vO5e!vO46!vO4F!|IY<!vI4<!vIN!|GUG!tz$!v/%!|G4!|h,!|M5FO2O2!|C$!{}&!|S'E!|S'!#:a$!|S7D!|S1!xE9;!xE67!#6G-!xB$8!xB/H!xB78!{|-8!wm4HO2S3i!{|7i!xS49!sd4IO2S3jO1S3k!xYU?!xY4?!xYP!u|-9!u|/I!u|79!{@%l!v#&!w6$k!uk5j!uk4:!uk4J!{@Y@!ue4@!ueL!{>UK!tx$!v,%!{>8!{_%!{>5J!{>'E!zh&!{>'I!{>&p!#9e1!{G7H!#8t23Gf;!wj/K!wj7<!zh-<!w=4LO2S3m!zh7m!w{4=!sd4MO2S3nO1S3o!x%UC!x%4C!x%N!u[1=!zG%p!u^&=O1Q3o!uJ5n!uJ4>!uJ4N!zGYD!uD4D!uDJ!zEUO!tv$!wG%!zE8!zf%!zE5N!zE'I!yf&!zE'M!zE-!#7c-!zE7L!$3'53Hf?!y~-?!vt4O!vt$!wW3!sG-P!#@r$!wc0A!sm4QO2S3q!wfWG!wf4G!wfL!yY/q!tt4B!tt4R!yYYH!tq4H!tqH!yWUS!tt$!vo%!yW8!yx%!yW5R!yW'M!xx&!yW'Q!yW-!#5|-!yW7P!#{x7!t2+S!xx6D!w&4T!w&YK!w&4K!w&Hg01LKS3r!#WT,!#?J;JQ3Dp+01W!#Qk'i253gh1!t#$5O2S3s!snGK!#R[3!#Y&&!ul&!tZK!sj6S3t!#Yq/!tSA+01X!sg15S3u!tV'g01Lf!y}&!wd&V!xq$fIO5g01NS!su$tfEf=O4O4Q!uu,u!zzUX!vy$!t3$!zz9T!y[$!zz5W!zz'!{_%!zz,V!zz-Pp!{d+!zz8U!#X60!vU<M!vU&Z!vU+g01Nm!vD1[!t;$fNf1f0O7Q!#^G2!t$9O!#Xa@2O1!#Xh%O3Q2q!|Q,!s?$!#i5$!#>b32!#7b,!}3$i!$T=&W!$T=,3vO1S3wO1S3xO1S3y!#7v$1!tK,1O1Q!$b~$O!~94f1!~6+O1S3z!yR%i261g!|q$6S3!#yr'!{N'!v1JP!v1A3!v1;3!v1>3!v1-!sN$!ud%!tr3!z~U]p+01\!xm$!z~9Yp+01X!z~5\!z~'!{c%!z~,[!z~-Up!{h+!z~8Z!#`66!vt9R!vtA5!vt;5!vt5!#RZ0!vh3!tUAS!tU1!#]P26!tU%1!tU4!s?$!#]K$!xK46!xK-6!ta,!{1/2!{1'!zh'!zc%O!#JXYap+01`p+01_!xd9!y,%!xd5`!xd'[!x,&!xd'_!xd-!yI%p+01W!xd8^!#RyFU!#Ry53O2S3|!w92!sb$Gf4!w94!s?$!#[x$!xh+!#P&/!w,55!w,A!tD-:!tD%5!tD4!s?$!#Y\$!xW4:!xW-:!tP96!tP=!xUUep+01dp+01c!xU9!xv%!xU5d!xU'_!wv&!xU'c!xU-!#3A-!xU7b!#P/5<!vU%7!vU4=!vU%8!ws/!#MV/!vI59!vI=g01PYS3}!ys;[!ys1!sK&!zK,f0!z0&:O2S3~!#?L%2f5!s=&WO2S40fOO6!{$/4!s\'9!#RX$!s@,!s=%XO2S4!t50!s@'<O2S4!$@KSp+01!s'$kp+01j!xQ9hp+01g!xQ5k!xQ'fp+01e!xQ,j!xQ-!yR%!x;$!xQ8i!xQ&!wF%!~-141Q3~!u}7YO2!s0&;O2S43O3g01Q5S44!wu,9!sZ,>!#<b$f0f0f[n10112200021012600i271e!we$7!s|&ZO2Q42f0!wc%39fZ!${;&39f[f=O3!tw%39f\f>!tL%RS45Q39f?!tI$!wKSop+01np+01m!wK9!wg%!wK5n!wK'ip+01h!wK,m!wK-gp!wl+!wK8l!wK+0126Q3}Q39f]!#D?1!v9%^O2!#<%%!|S'F!#:O:G!}G%2!#4v6G!#4v,G!}S93!#4vm22p+021p+020!v~9!wB%!v~421!v~'!|5%!v~+20!v~-j!wG,!v~8o!v~&i283AI1!u?$8i293GM!s3%9i2:4Hgh'!s4$:i2;3!s3$012;!wJ5]O2S46Q46!wM/E!wM%^!wM4!wf$Hf_!wM7F!wM-F!wM9`!#5z?R0!vH%!w9$+020p+01cO4!$_+$!vd+0O!$_2&!tK'!#R[/21O2S47O1S48!t^%48!tZ+!s[/vQ!sL%9!sL&9Q1i!#ID$!sQ4t!sQ&:!sQ&:!#I{%3xO1S4;O1S4<!s\+b!$5#$SZS4=!s^&!$ud%4>Q1hQ1!$Ll,!$wf'2S4?O!#Cy'!zPS3!zU,!zP9!~q%!zP52!zP'm!}q&!zP'1!zP-k!zU,!zP720!#^25!wY13O2O1S4@!v]&@!wV:!sX-4O2S4AO1S4B!s[&B!we@!sQ$C!sQ&CQ!wU2Q4=!sI&D!wP&DQ!w6/!tU<5O2S4EO1S4F!t&&F!tU@!sQ$G!sQ&G!tU8!sI$H!tU&H!tU+!xcU7p+026!tt%!xc7!y+&!xc56!xc&!#4r%!xc,5!xc-!#9;-!xc74!xc7!vZ07!xc%I!v+&I!vW?!s]-8O2S4JO1S4K!s`&K!vf8!sI$L!vf&L!vf-!t$<9O2S4MO1S4N!t$&N!t$8!sI$O!t$&O!t$&!wfU;p+0!vJ%9!wf9!x/%!wf5:!wf'5!w/&!wf'9!wf,!~Q0!wf78!wf7!v,0;!wf%P!v&&P!v&7!sU-<!sU%Q!v6&Q!v6'!#8m-T!#8m$m!#8m6T!#8m,T!#8m'S4R!#8p/n!#8p:!sr0U!sr-U!sr-Sf=!t[,!s?$HfnO1O3g01UBS4T!x&$!#94%!$[2L!s%DW!s%:!sA>WQ4!$\|/!s$%S4U!s;5!s$SS4V!$SH-S4WQ1b!s8,!um~!um&WQ!u=iXO2S4YO2S4Zg01VoS4[!$L8$WIS4\Q1<p,2spO2S4]O2!xg%!%?g$Q4]O3S4^eS4_Q4^g01X3S4`Q1jQ1kO2S4a!$[Q&jO2S4b!|-'k!{C%1cQ1l!#iY,000S4c!sK'!sY$dg01X[S4eg01Y7S4f!t&%f!#j@$000i2<2HapB012<S4gQ4dQ4e!si'!t'/!sF$hp-0!#ke&2g01Y[S4ig01Z;S4jg01ZgS4kg01[SS4l!sI%\<S4m!s1&eS4nQ!s%'g01]DS4o!vb%pO1S4qO1S4rO2S4sQ!sf$Q!sa$Q4qO2S4t!s:1nQ!sb$2S4u!s9'oO2S4vO3S4wO!#M7$]cS4xO2Q4iQ4jQ4kQ!te'^OS4y!s1%_!#n0$V!#8D%S4zQ4tO3!t<1!x,${Q4vO3O3Q4xO!s`$YS4|Q4jO1!s<$1A!s2$g01`9S4}!s^$}!t2%`WS4~Q12O1f3!s;+a5S50Q12f2O2S5!s@$!sJ%O4O4f1Q!si-!s+&!sU%3O2S52!sU/S53!s5/!sp1g01aSS54!s7$g01b1S55g01bUS56!s;'c@S57g01c_S58Q58g01d?S59g01d_S5:Q!sQ&Q57Q!sG$Q!sB$eCS5;!sB7f5O6S5<g01egS5=!se:fKS5!$UL%g6S5?Q12Q2lO2S5@g01gYS5Ag01h@S5BQ12Q3yO2S5C!uI$hcS5DO7O7Q1PQ58O1Q55!t47Q!tK9Q!tF$Q!tA%16O2S5Eg01iCS5F!s<'W!%PY$2S5GO4Q5D!t:F:!tQV!uQ$1cO2S5HQ5AQ!t<,!s^AG!sS$@!sS&!tk/!tTW!tI%E!st&S5I!sVBE!sV$C!tL+S5JO8O8O8g01ij!s`,9O2S5Kg01jLf0f2Q4[g01k>S5Lg01k^S5MO2S5NQ1CQ!s9$l>f0f2O2Q5MO3dg01lj!v>%f1O3O4S5Oi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#w_$@i2A4__x!#lh$Ai2B4__x!#]?$Bi2C4__p!sP%C!#5A-Q1`f3Q1bf!#=Z$S5P!#7o&f1f3!#?'%bQ1cf4O2S5QQ1bf4f3!#@6/f3O2Q1bf3!#>E%!#7]-!#6d,@!s+$A!s+$B!s+$Cf0!#77&!#Kt/DO2O1S5RO2Q3HftO1Q5RQ3Hf[O1f@f5fdO7i2D7__arith!v'$Di2E7__sat12!s7$Ei2F!s7&3!s7$Fi2G7heq_spv!s7$Gi2H5ATOPR!s5$Hi2I1H!v@$If0!#@1$4S!#AR/o!#AR?!#AU,V!#AU,V!#T88p!sr9!sm0W!sm-W!sm+!$-X1X!sK-X!t:9s!t::!#Bm+4ZQ4_Q4^Q4aQ4cQ4gQ4hQ12Q!#8S%!#8O&!#7M%1O2S5SQ!#6w%!#39;J!}n,JO8Q5KQ5O!{A%!{5%!{+%!z|%!zI%Q3LQ1bf0!#D~&5T!y{,!tC$UQ5P!#=Q/@f0Q!#X^$f6O!xh%D!xn%!xc%!xX%!xO'J2H0!t>$J!xV&1f0O2n20010!s#$12!s/&!xv,!sD-211000!s'$Q4RQ45Q!$L;22>!#Xj$D!wC%!#g^$11fsO2S5V!#g^'j!s\&+02?!s\+S5Wp+01U!#gk%DQ5W!sd&rO2S5XO3!t@$2!%@B$p+02@!sg$!t@%!v]+gf0!%@K%S5Yi2K3msk!tE$Kp+01^!t=$!#K|$!z',!tR&Q1g!s0$!%A3&!t=&!#M/+@O2S5Z!s;$CQ1!zH$xp+02Bp+02AO2O3i2L1z!t=$Lg01mI!sg&+02A!sg+[Q5Zp+01JO4Q4\Q1<!#N@%5Z!u+%\g01meQ5Z!z_C!#E#%iQ1;O1S5]O2Q!#Dy'!s4$!#Dy%hQ1j!s7$S5^!#4M0!#DD%!#Dl$5]!#Dl+!#Df$!#Dc/!sb012<!#6E/!#Be0Q4{Q4w!#B,%S5_!sE4!#D4'!#D%'y!s+$zQ4uO3Q4vO3S5`!#Bp'Q!#Bk5!#Au&!#B[%!s632!s623Q52O4O4O4!}nD!#<S9<!#?WG!$&n%2S5aQ5A!#>B%4XO2!#=d5!#@eTg01oPS5b!t?,3wO2S5c!t7&2nO2O3!tG$a!#@hJ!#>{@g0203S5dQ5c!swhcQ5F!#?t+!#@hC!#@;Edg020ZS5eQ!#BR+jO2S5fQ1<O3!w>+!#@S$!#7/B!#>}$!#>u$!#>m?!xB$2!|&$Uf!$~L$f2!}&'f4!#?,'5!#?,&5QQ1gf4!|V$!#>c9!#>i@4W!#3Q%Hp+02GO2S5g!#S\-!#4V+!sB$hf6p!$D;&Mp+01QO8!#8o4i2M!#>e%4!s7$Mi2N!s7&5!s7$N!#99-O2!#7D%2Q5\Q5[!#7:%D!#7O%uO2S5i!s6$!#]C7g021=S5jQ10Q11g021]S5kp,1RO1Q5LQ!s@'O2S5lg023>S5mg023[S5np+02Ag0249S5oQ1>Q11Q12f0g025bS5pp+02Dg027RS5qQ5j!$>@$O2S5rQ5rg027mQ5rO1S5sg028IS5t!sI%g028i!#P5'4S5uf1O5O2Q1ci2O1xi2P1a!#vh$O!#vh&P00!#?^$cO2!u0$lg029GS5vg029eS5wQ1K!#:E%Cp+02BO2S5xO1S5y!$O9'2BO2!#;@$z!uF&5lQ5yQ5t!v?+;MS5{p,2scQ!x3$2DO3f0O4!sJ+!t/-4S5|!tu2000S5}!t'+f0!t&/=7S5~!v^$>kS60Q5L!v'%?HS61Q1U!#El%+02D!t4$O2S62!#Z]%!#5:$63g02?eS64Q!#UV,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^rO1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS65Q1U!#<O+1Q!#<J$EQ5qQ5r!s%$sQ5uf2!#;k%!#;a4!#B_$66Q1Ug02ANS67g02C2S68Q68g02COS69Q1tQ62O1O1Q67O2S6:Q6!$/8$6:O4S6;O2Q63Q6;n!#Q7'000!#9v,!#;V%!#:;$4Q!#;D0112600!sa25|!s7-100g02E9S6<!#@/%!%&%'1f0O5S6=i2Q3st3i2R2m3n20!t,'12012Q12R!#vU6!#R1$!#vU4BO!#vU%=p+02<!#vU+!$y:&p!#w[1!#vU6!$yC$S6>!$4O%!#Q\$!$8r+!$<k-2Q3HfYO!$8C&12f0Q5nQ!%/8&y!x+7100!#TU&!#R^%2v!#YQ&!$+j'2kO1S6?O2S6@O2S6AQ!#Rq&!t@&f!sk'LS6B!sn&!sk&6BQ4[!s6,O2Q6Ag02F!#Zk&Q6@!#RVH6?!#RN-!t\%C!#RQ%6@!#RF=6?!#RF?!sb012<Q!#[N6!#[DO!#LJ]Q!#LE%fQ14!w=$!#L?/!#\BD!#\0$5UQ1gf1!uQ$!#\,::!#\,;M!#I~53O6!ya&XO1g02GFS6DQ6?O1O2g02Gd!x<+?!x<D!vz2!#T`%!w#,!#iTEBQ12!xq$!#k#'!v79Q6Cf0!u]:!uQ/!$F^1u!$[6$2BO1O6fW!#Lr'!uZ&!#5v$BfuO2O3S6EeQ6EQ3}!}7/!$'E;!#La&Q!#Lv/lQ5mQ!#La$BQ5of!#K32Q5vQ!#K%$62O1S6F!#Jr+C!#Jr$!#Jo+6F!#Ik'Q!#Jj0E!#Jj5!#Ia%4S6G!#Jj4!so-~fwQ!#JR&Q61Q63Q64Q65Q1Uf!#8N&HQ1UQ67Q68Q6:Q6H!#8&,I!#8&%I!#8&H!sL26G!#7m0Q6=!#7CJ!#aj$!#7C4C!#7C&>p+02=!#7C+B!#7C,<p!#7H'!#7C7A!$Di-L!x2,AQ5o!xy&!x7+S6JQ5LQ4[Q5Lf0O2S6K!#p9$!xi1Q3H!%lc$!s]&f0O3!w<$!sQ1D!sQ&\!sQ3!z5Qf1!yv3!#Og$Gp+02FO2S6LO1S6M!z,,F!z,4M!z,;H!z,6!t#&4S6N!z,Bz!z,0!#QT$6L!#QE0O!zB+Q3Hf]O1!zG&P!zG-8Q!#?`%L!#?`,QQ6P!z\%QO4S6RO2Q6OQ6R!z\?G!z\%F!z\5N!z\Sg02HGS6S!$7+%2ra!z_'\O2S6Tp,2gpp,2tpp!#UE'p,2t2p,2s1!{35!%07&!#hC%!{3,E!{3-!#@5$p+02=p,2!y7$s3p,2s8p,2s9p,3s10!s+$1p,2t3p,2t4p,2t5p,2t6OK!{g6!%0t&i2S2ZRpB112Sf1!zk3C!zk&[!{u0UQ5MO3Q!#_N&!s[+!#nc$S6V!sF&CQ12f2f1O3S6W!#:j$S6X!s>&1f0O3S6Y!sd,!#qe$6Z!sd$S6[!#>O%6[!sX&3f2O3S6\!s>%g02J:!t@%f!#oa-!zN$0000i2T1m!~>$Ti2U1n!s1$US6]!u/&6X!ul$T!s+$US6^f0!ul&E!ul&]!ul%S6_!#{B%S6!$yy&!s9$O3S6a!}1,!#`{&!#pe$4[Q1Df0!#b<%D!sM,I!sR$O2!#BZ$!#I4&!sJ1Kp+02J!sJ,!sG&f2!$lE%N!#>X,0!$lT&!sE$!&O{+!#:fSvQ5wf3!#37+M!#371f3!#36:O!#365N!si%4!#33@p+01B!#365!u}%!sj&2S6b!#3E0c!#3E/d!#3E'd!#3E6b!#3E,eQ6d!#3E$eO4S6fO2Q6cQ6f!#3E>N!#3E$M!#3E4!#34BQ!#3//!~|3!x|&!~|>M!~|'!yq%!~|,L!~|-Fp+02Ep+02D!~|lK!~|+V2NN!y}$Vi2W2G!s2%Wi2X3GNY!s3$Xf1!{$6L!sm$!yV%M!{%-Q3[!{&7S6g!{,+!sI$!{-,S6hg02JZS6if!wO$N!#B:$!#<t'6if!v3$O!#<b26if6p+02Q!#<PWQ5vf1O1!{Z53bp+02SO3f7!{Z-!{3&G!{3<Sp+02RO2S6j!{31k!{30i!{3+l!{37j!{3-mQ6!#{E$6mO4S6nO2Q6kQ6n!{3?S!{3%R!{3sO!w`$!{3?!uq$o!tT%M!y9$!{6,!%-5,!#5R%p!|&&!{6i!%-i&i2Y2EQ!z1$Y!#;4'6if!tG$PO2S6p!#:Z%!{:%`!sI,1f0!$5$%!zd$1!#:w$!#:t&!$K`$1!#:t$!s[,2f1!s[&S6r!#:n&r!sR&3f2!sg'g02LBS6s!#:n>pB0124!s+$P!tn&6q!uA$4!s+$Pf0f7!w/$f1!ts+!s7%!#r[%1!xo$!}c6Up+02T!}c,6gQ6h!|=;!#Yz3!{`&L!{`<Xp+02WO2S6t!{`1u!{`0n!{`+v!{`7t!{`-wQ6v!{`%wO4S6xO2Q6uQ6x!{`?X!{`%WO5!{;LT!vO$!{;?!%-K&2Rp+02!%-K+2!%-K,2Pp!|//!{8iU!$n?+12V!#7<$!#75$!y8$0!xQ3!uA%O2O1S6!#u-,S!$qg$!y$+!s>'UO2S6z!#?T?Q6z!#7M-g02N9!$UN1V!t>%{Q1cO2g02NYS6|Q!#Ax%{!#Ax%}Q1OQ6}O1O2Q!sD+!sn1W!zY%!sU$~!sU$~!#@n<!z^;M!z^<Yp!y5$2S70!z^071!z^0o!z^'72!z^670!z^,73Q7!$[i$73O4S74O2Q71Q74!z^?Y!z^%X!z^N!}n%!z^?X!z^'!#9t$!z^,W!z^-Qp!zc,!z^kV!${J0!x@3X!x@,75!$Zw/pO1Q3H!$64$!$Zz5pO!$>C+p!$>C7p+01KO!$@N;!t6'qO!%?q12ZO2O1O3fY!sK1!t[%K!t[$!#dN&p+01LO!#[t$!$8n&!sr0\!{`$76!#e3&fw!%7_&rO1f0O6i2Z1E!sB$Z!$Bb&!u]/q!u]-q!u]<LO!$C,Ir!su-r!su<M!su9!v,,sO1Q76!$y=$!t+-t!t+-t!t+<P!t+9g02O9S77!t4,v!w`4_!vl%8O3f0!s6$p+01Df6O3O2i2[1P!vg$[i2\2_!$FW$\!$A#S!sJ$1000!zI1!tW1Y!y9%g02OX!s6$Q1c!sS$LQ45Q5Lg02P;S79!#EZ'g02P[S7!{y$\f2!#E_$S7;!#=c$Q!s?%[!#>d$LQ6KQ7;!#F>+!sD%^f4!#F>&CQ5Lf1Q79O3i2]2Ti!va$]!#@X'!sW%]f3O2S7<!#@;$!vx%5LQ5M!s_$S7=g02Q<!#3]&!uO%`p!#8r&_f4f3O7!u5+RgS7>Q7:!&cC$!sR+_O2S7?O1f4O2!sD$IQ!s5'!#A],5LQ!sc/!t<+O2S7@O1f5!sc,!s5&!sc&!#l{&!$D50a!sc+A!}3+!t12+02b!sQ$O2S7B!$GS$S7CQ7:f0f6!tkGbO2S7DO1f7!tk,!s5&!#CR&7E!{$'!~:$!zR+2R!#h?$!t$/7A!u^+!v}%5O2S7F!tVE!u8$G!u8%!tV'!s5&!vC13}!xj,`!sT$!yX,!v81c!uV+H!uG%S7I!#FU/!tY:cO2S7JO1f8!tY,!s5&!v1+K!v1-4f0Q5Mf2!v+0CQ5M!t9'!v_'!u2'>Q7I!sE&!u1&!sh$O3S7L!tf>dO2S7MO1f9O2S7N!ti'!s8+O!vG0!ti-g02SDQ7I!%4t$!|,'!ti%!u?&f0Q5NO1Q7Kg02SbQ7NQ7O!}=$!#:L$5LQ7N!vW0O!s4$!$nf'!wZ$!u#2eO2S7P!#qz$!sb0!u/%!s@1bf;!#4,1fO2S7QO1!$Ry$!t1-7QO1f;!s`&g02T>!sZ%!%$n&gp+02Zf<f;f0O7i2^2T!$A&$^!#9s$!tS/!sq2Uk!sq?!sk,!#6K4!#6k$212^!s+AQ1bf4Q78!$NF$5Lg02WXS7RQ7FQ7:!#_r%wO1O1S7S!|M%T!y@%7L!xB%S7U!sa%!x4$!yH+Rf0!sg,x!sg%V!|N00124!#3k$g02X6!#{~&U!t@&!#D:-WO2S7X!#>2060!sX0x!sX1YO2!s5/Z!#>J&!$OSI!sy${!sy/!#|4-!sE%|!sE2!$Om-!sH%}!sH1!#|[=!sV%~!u:1[!#|o?!t7%7[O2S7\!#|zP!$Li?2XTS7]Q!#|I%!$I_$!tb,^O3S7_Q5FQ7_!#y<A!u&$@!wy+Q60f0!sq/`Q7`!~}$!#|O$7\O1!#yj9!#|I5Q6DQ7WO1S7ag02Y7!s3$!#yh'7aQ60Q7X!wD-3!#ya%6DQ7YO1S7b!#:b,RQ5M!#:D$7O2S7c!zb/!#?D%Q61f6Q7YO2S7d!{N/Q5M!#7m'!{;&!#kc161!#Wg/g!#k3%7e!xw&1g!sF&!sU+!#Wa+!sI%S7fQ7e!sF,3f!#9}0g02Y[!#Wf%0!#Wf;T!s+$U!tm&7f!wA$!#kI%f0f7!zD&y!zD/!$`LE1!$WA95`!$VV3!$VT15!$VO43Q53!$V=G!$j{E!$V%&2k!z/%g!$Sag!s|%5!{,+h!{s$!t&5!$-3E!zA$7hQ7^!$--+!$SAO!wE,1b!$le$S7i!#5x%2!$Rp$gf2!$SA$!#47,!#45-!}6%!s+$!$Rh%!#Mf3gO!#MU%~O1f<f7f=O5!}`:!$+L'!s-$I!|n1d!zr&eQ7:Q7bf6O2g02Z;Q7Yf!$gMB!$Uu%!$3$U!$2u<!$vw83O6S7jO7S7k!x;J!$0'$!$[t$E!x;1!x9F!$XH'`Q3Lf!#O3%1cQ1Uf1!w{8!wu'!$o>%!#9^%3y!$o-$}O1fX!wF&!wf<!$kZV!w0EI!vN,I!$64F3LQ5U!uM/f0f;!$5x=!ys'4O6Q7Zf0O6!s7$!y|2T!y|,Ff1O6Q7:!#yQ%_Q7SO2!#@S$lg02Zh!s<'f5O3!#GV+l!#7O$!#8~$!sa%`Q7VO!|w%!sJ%c!#8o,f0Q1cfJ!sg,:Q1c!#J&$!sn&!s;+7O2Q7Uf0Q79g02[KS7mf7!#G/,79!sZ09Q5LQ5Lp-0f0g02[kS7nQ4en01124!#]`%!#8&$7g02\HS7o!#:,$6Q7nQ77Q7nf0O2S7!$x%$Ii2_3TB!v~%_!s+/i2`2IL!s2$`O!$x'$]!ta'<Q79O3!$0Q$Q79!sE'!tS-100f0!#=T%]i2a2b!#ER$a!ul&1O2Q7mf1O1O6i2b2Hi!si$bi2c1!s1%!%tW'p!#U/%O3Q45g02\dS7q!#MX%\p+02[O2S7rQ7q!$^;<^JS7sp,1R!|M$!%kA'7tQ5mQ1d!#HD$cO2S7uQ!sO&2nQ5v!$&Y$Q1!$w?%!$Hh%Q1o!s6$5oQ5p!#cU%R!#cU;^p+02]O2S7v!#CS0w!#cU/tO!#cU&x!#cU6v!#cU,yQ7xO2O2Q7yO4S7zO2Q7wQ7z!#cU>^O3S7{!$Jh1Q1o!wI$5S7|!#a8%!$I@1P0!yC$}!v<$O1g02_oS7~p,1Rg02aUS80!#b%$g02cBS81!w\$Q7qg02djS82!v]&1!v]21!v]2S!v]<_!u4%2S83!v]084!v]0u!v]'85!v]683O1S86!v`'87Q8!#X'$87O4S88O2Q84Q88!v`?_O3S89!v`62!v`$8:!v`<S8;O2g02fUS8<g02h@S8=!v4'8;O2f0O2O2i2d1r!{b$d!v4&Q!v4<]!w-$O2S8>!v41?!v40s!v4+@!v47>!yk,8AQ8@!v1%AO4S8BO2Q8?Q8B!v1;S8C!{?%3S8DO3S8E!ta&O1Q8E!vQ%\Q7}p,1KO5!#lj%!s/0!#jtI!#l}$!#jt>\O2O2S8Fp+02Wp!#id$!#jw&!%q|,!#kf&!#sK%!#jwh!%rX$S8G!$?c%T!#3X$Q7r!#3Y&8H!#7Y$!#p/:!#3v%7tf0!#4&8!~[$S8I!|O/!s:&J!|S&!zV7!{[&KO5!zW>LO2S8M!~<&Q!~7%Q!~2'Q!~,%]Q7qQ!~$'!s|&N!t[,8K!~$0T!zr67?!zc1!$>m0v!zc+!$>m67?!zc-QQ8!$>m$8QO4S8RO2Q8OQ8!$>m?`O3S8S!v>6!t$$!v;?TO2Q8<Q8=Q8NQ8T!}^'!}Y&7{O3S8!yj$]!{\%U!t?%]Q8M!{\dZ!{a%!{\>]!{\%Vp!#}i'!{\,\!{\-V!{a-!{\k[!{\&WO8S8Xf0!#AP$!s@%1!$N1<L!$1J,!{F&f0Q!zC%Y!zCKf1Q!w`,!s3&!w_6Z!w_-Z!w_+Y!w_%g02h_g02jJQ12!#:k%kng02mRS8[Q2nO1S8\O1!sD$!%TF$B0000O5S8]i2e1cn0112e!#@z&S8^!xH+8W!$KN'!#jN%c!v2>!s_-!y%T!xj5f0!xg~!xg,!uW&K!uWG!xc4f0!xXHf1!}2&1c!xQ;_!xQ-_!xQ&f0!xP%Q8]!wi1!w,oQ!%y6$S8`!w1~!w10Lg02o@S8a!y[9\!zg3!#<L\!#<5/!uW+!#<%~bO9!#38L1c!yTA\!#3-%1c!yU-L!yU2!#@?$cp!#@?+c!#@?&1c!yVC8bO8eQ5n!tY$!#=$,8>!#FR'!#H748J!#9`?dO2g0319Q8dO1O6p!#y|%6Q1I!s~$S8ep+02NO6!#6ZNQ8eQ8dO2S8f!vS&S8g!vVB8M!#;9&I!vV;h!vV-h!vV'8f!vV%S8i!vY>GO8e!#A>CQ5M!#A?,8gQ8i!#<-'S8j!#<:4!s}%!|&;[Q7t!#7p4!sc/9!taE79Q!tH<S8k!#RX%1!uf$!#RT$aQ1J!#AI%P!#AI6r!#AI0l!#AI/r!#AI'm!#AI6r!#AI,nQ8m!#AI$nO4S8oO2Q8lQ8o!#I-<!~V$\O3S8q!z#$!z:%[S8r!t{%!sG&!sB%4!z1=!$7@4!sw'!#@uL!#6T$p!#@u=[O!$5I%!#6b$!#@r+Z!#;1,!#4H%+02R!#4Mk!'NP&S8seQ8sei2f2MZ!xJ$fi2g3AI!#\x$gi2h3SCZ!|2$h!#V#$OQ75O1!#J%%!#Np$!#9M$!~b&O!$La0!sN/[p!$4j&Q!$bU71d!#3p$!#Jz$t!$Lx>!wg57{p+02]!{$/WO8i2i3AV!#_X$i!$-<'8H!#\g$6]Q6^f0Q1d!#K;%u!$Y5%!#Z=$Q!s6$!%IZ+!$8f/^!#3{$v!s@$!%jX'6O!$\H$8w!'/i+5Q2z!#<B$xO2S8y!#3z%Lg033!sv&!#{9&^p+02QO4Q1gQ8vQ8x!#nRC!#gQ\!#kyEB!u{$!u+$z!#fd%S8{!#mhAg0356!tAYFQ5H!#gt&6S8|!#nzB!#i'-!%\uU7^!%\u08}Q8{!%Bs&!#iCM8y!#nD%!&VC%7n!#tw%8~!$9t'f2O2S90!%Z6$!yE0!s8$gf3!w/$O!%ZH@!%Z<&tQ7MO1S91Q4<O2Q91f5f;fX!#nhB!s+$IQ86p+01m!%P{+!tX%Q86!#}o$86!tZ&!#g<%!%Ch$!$6K'92!#G:=!$FR:U!#8w6A!#8w/93!#8w/w!#8w&94!#8w6A!#8w+95Q9!$7t$95O4S96O2Q93Q96!#SB>a!$FC$`O5S97!#7{K!#]3$!#7{2!~Q$98!#5:+!#7q+!&G[,!#Eg&!#8e%!#7qh^!#Gq135ZS99!#:sJS!tq%!#:sL!#<%$!#:s39!#:g%!#8X$!ut,^!ut-!uo&+02V!utl!']a$S9:g037VS9;Q1Sg039;S9<Q38!+<'%!s/o@!s%$`Q1CQ9<f:Q21g03:BS9=!vO5f9f8!vI$!vD%!vu$O2S9>p!#>N0+02kp+0!'Ws$f7f6f5f4f3f2f1!vH,!sU%g03;!sj$!$ye'UQ1Ug03=YS9@!#9e&mO1O1S9AO2Q68!s;$8O1S9B!tP+CO2S9DO2S9E!s~+?IS9FO2S9!+#6'UQ9FQ9CO2O2S9H!wqNO!wq%!sl%i!%{`0!s2'!+/}&S9IO!%86+9JO2S9K!xR'f!&5]%3Q1`g03A;S9LQ4iQ5!%km$!tg$!$xj$2!#4W+kp+01_O2S9N!u:$NQ3MO2O4Q4|Q9MO1S9O!~Z%h!#?H$`g03B^S9PQ1S!s=/Q1RQ1S!~:%QQ!+?Z0!#5+%_!#i<;!x?'S9R!#5;0S!#5;-p+01B!#5>'T!#5>59R!#5>,UQ9T!#5>$UO4S9VO2Q9SQ9V!#5>>kO3S9Wf0O4O!&7A%i2j2m!&@J$jO2i2k3a7!s5%kO2i2l3a6!s5%lO2i2m3a5!s5%mO2i2n3a4!s5%nO2i2o3a3!s5%oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!s5&rO2i2s3t0!s5%sO2S9Xi2t3ms!s8%tQ9<!#9Y:!#7U+f0!#5O%tQ!~a$D!'dm/p!#:S&]p!$NH&Tfvp!#BJ/Np+02FfPfufQ!#5HHp!#Y>+!#5'dp,1F!{R$fHf!%+2$f!&mq&45g03F:S9Y!&mj3p+01VO3S9ZO2Q9YQ!&nD3f!zJ$!&n/&p+01XO3!%s$%!&n22i2u1s!s3$uf|!$6Y%3Qp+02bQ9ZO2g03Gbp!$NA/bQ9!ux$VO5O6i2v3Ho!w|%vi2w2!s2&w!%Y|%!$SY,!%kH1p!$M9$!tY&!tu$DQ3GfvO1f`O6f!$x%%_Q9<Q9X!#7u~!#7u&;Q21Q!#7p@!#7c6lp!|v$!#7c>9?Q9EQ9GQ!#6FU!#5e3S9!'J{%!#5c$!#5X4lp!&`V$S9\Q1UQ9\!#5X&!#5P&i!#59&!#5K'!s8,!#5A9`!#5A;!uu'S9]!#5A0^!#5A2C!#5A'_!#5A6]!#5A,`Q9!'C3$9`O4S9aO2Q9^Q9a!#5A>l!$}s$!#5<$S9b!#N#%j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!#FrRW!#Fr6H!vB1!$~^0y!v?+!$~^67H!v?-eQ9!$~^$9eO4S9fO2Q9cQ9!$~^?c!xl%b!#Cw+f2!$d#$!|d~f=!|dYnp+02m!|d~!|d2!|aAnp+01bO2S9g!|a$g!|a3k!|a4k!|aCb!|a<!ur'S9h!yE1i!|a3E!yH+j!|a7h!yH-kQ9!'v,$9kO4S9lO2Q9iQ9l!yH?n!|a/!|^m!z+~>!z+<:!z+?o!ud%!z+~!z+Oop+01cO2S9m!z+$m!z+3l!z+4l!z+Cc!z+<!ur'S9n!z+1o!z+3F!z++p!z+7n!z+-qQ9p!z+%qO4S9rO2Q9oQ9r!z+?oO3S9s!z/u!#7_R[!vI<gp!$]s%9!$~_09!$~_0}!vF+!$~_69!$~_,9wQ9!$~_$9wO4S9xO2Q9uQ9!$~_?g!xs%f!#7n,6!#7nm!|_1@!|_<<!|_>31p+030!|_~!|_O!t\$1eO2S9y!|_$y!|_3n!|_4n!|_Ce!y<;!ur+S9z!y<1{!|_3H!y?+|!y?7z!y?-}Q9!++d$9}O4S9~O2Q9{Q9~!y?>31!#7ep!ysuA!ys<=f9!ys=!uS&!ys~!ysO2p+01fO2S:0Q1UQ:0!ys3o!ys4o!ysCf!ys<!ur'S:1!ys0:2!ys3I!ys':3!ys6:1!ys,:4Q:!#P,$:4O4S:5O2Q:2Q:5!ys?2!yso!#7IL9Wp+02j!#5R,:!#5Rd!zT1C!zT<?f;!zT=4p+0!+/X$!zT~!zTL4p+01hO2S:6!zT$6!zT231!zT3!s8-!zT:h!zT<!ur'S:7!zT18!zT3K!zT+9!zT77!zT-:Q:9!zT%:O4S:;O2Q:8Q:!%q3>34!zTi!yblD!yb<@f<!yb=5!uB%2S:<O2S:=f8!yh~!yhJ5p+01iO2S:>!yh$>!yh32!yh42!yhCi!yh<!ux,!$GI0:@!yh3L!yh+A!yh7!$GL,:BQ:A!yh%BO4S:CO2Q:@Q:C!yh?5!yhg!#56Ms!#H]$!#56+>!#56[!zI1F!zI<Bf>!zI=7p+036O2O2f:!zC~!zCJ7p!'4H$S:D!zC$D!zC34!zC44!zCCk!zC<!ur'S:E!zC1F!zC3N!zC+G!zC7E!zC-HQ:G!zC%HO4S:IO2Q:FQ:!%n6>37O3S:J!zF_!yTcG!yT<Cf?!yT=8!u4%2O2f;f7!yT~!yTH8p+01lO2S:K!yT$K!yT35!yT45!yTCl!yT<!ur'S:!%m'0:M!yT3O!yT+N!yT7!%m-,:OQ:N!yT%OO4S:PO2Q:MQ:P!yT?8!#4q^!#SDRg!v-<!#8s$O2S:Q!v-1R!v-3J!v-+S!v-7Q!v--TQ:S!v-%TO4S:UO2Q:RQ:U!v-?3!#:N%!#6c,B!#6cR!|+1I!|+<EfA!|+=:p+039!|+$=f9!|+~!|+H:p!'?W$S:V!|+$V!|+37!|+47!|+Cn!x|<!ur'S:W!x|1X!x|3Q!x|+Y!x|7W!x|-ZQ:Y!x|%ZO4S:[O2Q:XQ:[!x|?:!|+Y!y@ZJ!y@<FfB!y@=;!tx%2O2f>f:f6!y@~!y@F;p+01oO2S:\!y@$!#sh238!y@4!s8$S:]!yC?o!yC<!uu'S:^!yC1_!yC3R!yC+`!yC7^!yC-aQ:`!yC%aO4S:bO2Q:_Q:b!yC?;O3S:c!yFU!#6DL:!ug$6!#4J,F!#4JI!z#1L!z#<HfD!z#==p+03<!z#$@f<f8!z#~!z#F=p!'Dl%:d!z#$d!z#3:!z#4:!#4AA21!y|<!ur'S:e!y|1f!y|3T!y|+g!y|7e!y|-hQ:g!y|%hO4S:iO2Q:fQ:i!y|?=!#4AP!y/QM!y/<IfE!y/=>!tg%2O2fA!#:L%!y/~!y/C>p!'GQ$S:j!y/$j!y/3;!y/4!s8$S:k!y2?2!y2<!uu'S:l!y21m!y23U!y2+n!y27l!y2-oQ:n!y2%oO4S:pO2Q:mQ:p!y2?>!y2O!#3}Mc!|K$!#3},J!#3}@!yk1O!yk<KfG!yk=@p+03?!yk$Cf?f;f7!yk~!ykD@p!'LU%:q!yk$q!yk3=!yk4=!#3tB4!yh<!ur'S:!$^00:s!yh3W!yh+t!yh7!$^3,:uQ:t!yh%uO4S:vO2Q:sQ:v!yh?@!yhI!xvHP!xv<LfH!xv=A!tV%2O2fD!#9n'!xv~!xvAAp!'Pv%:w!xv$w!xv3>!xv4!s8$S:x!xy?5!xy<!uu'S:!%J//S:z!xy3X!xy+{!xy7y!xy-|Q:!+lk$:|O4S:}O2Q:zQ:}!xy?A!xyG!#OxQ23!un<?!vY$O2S:!%T=0;0!un3V!un';1!un7~!un,;2Q;!%U{$;2O4S;3O2Q;0Q;3!un??!xF&!#5U,N!#5U7!{T1R!{T<NfJ!{T=Cp+03!+S@$FfB!#IG%!{T~!{TACp!'Up$S;4Q1UQ;4!{T3@!{T4@!#5LB7!xa<!ur'S;5!xa16!xa3Z!xa+7!xa6;5!xa-8Q;!%i+$;8O4S;9O2Q;6Q;9!xa?CO3S;:!{T?!xh?S!xh<OfK!xh=D!tH%2O2fG!#;8,!xh~!xh?Dp!'Z{%;;!xh$;!xh3A!xh4!s8$S;<!xk?8!xk<!uu'S;=!xk1>!xk3[!xk+?!xk7=!xk-@Q;!'XE$;@O4S;AO2Q;>Q;A!xk?D!#5>>!#56L;:!{4%!#3<+R!#3<-!yI1U!yI<QfM!yI=Fp+03E!yI$IfE!#HJ'!yI~!yI?Fp!'^L$S;B!yI$B!yI3C!yI4C!#33B:!yF<!ur'S;C!yF1D!yF3!&Rx';E!yF7C!yF-FQ;!vm$Q;FO4S;GO2Q;DQ;G!yF?F!yF9!xT6V!xT<RfN!xT=G!t4%2O2fJ!#8c-!xT~!xT>Gp!'bk$S;H!xT$H!xT3D!xT4!s8$S;I!xW?;!xW<!uu'S;J!xW1K!xW3^!xW+L!xW7J!xW-MQ;L!xW%MO4S;NO2Q;KQ;N!xW?GO3S;O!xZ5!~rNO!uB%!~r,V!~r%!y;-X!y;<TfP!y;=Ip+03H!y;$LfH!#GP+!y;~!y;>Ip+02=O2S;P!y;$P!y;3F!y;4F!~iC=!y8<!ur'S;!#mS0;!#mS3`!y8+!#mS6;!#mS,;TQ;!#mS$;TO4S;UO2Q;RQ;!#mS?I!~i1!xC,Y!xC<UfQ!xC=!uT%!xC$M!#80-!xCu1!xCFJp!'Io$S;V!xC$!#lr3G!%$o$!xC-!s8+!$ig$!w[$W!xM9>!xM<!u|'S;X!xM1Y!xM3a!xM+Z!xM7X!xM-[Q;!,$r$;[O4S;\O2Q;YQ;\!xM?JO3f1!xM'!#LXR?!uV<K!t&%2S;!$]|0;!$]|3b!uV+!$]|6;!$]|,;`Q;!$]|$;`O4S;aO2Q;^Q;!$]|>3K!x5%J!#4N,Z!&?d&9<f[!{'<WfS!{'=L!t%%2O2fOfK!#FZ+!{'u3!{''45Q9<!t|<XfT!t|=M!u%$!t|$P!#6H-!t|u!'}%$Q9<!}&?Np!'AD%;b!}&$b!}&3Kf5O3S;c!},0!s;$!},,5O2S;d!},9!&ao;!tI$3MO2S;!#ih0;!#ih3e!zU+!#ih6;!#ih,;hQ;!#ih$;hO4S;iO2Q;fQ;!#ih?NO3f5!},%S;j!}0UC!uY<O!t,%2S;k!uY1l!uY3f!uY+!%>Z6;k!uY-nQ;!%>Z$;nO4S;oO2Q;lQ;o!uY?!x;&NO5S;p!}3+1!+@j&pB012t!y>?Mp!'YJ$S;q!y>$!#b}3Jf4!#7B1!s8+!y;%4O2S;r!y;9A!v`<!|='S;s!v`1t!v`3!&h/';u!v`7s!v`-vQ;u!v`%vO4S;wO2Q;tQ;w!v`?MO3f4!#7B+`Q;cQ;!#By;!w',!#3+;ZfV!#3+<!yO'O2fRfN!#He+!#3+t6!#5&$8f0!xj<Pp!'i|$S;x!xj$x!xj3Mf7!xj2Nf8!xj/8O2S;y!xj9E!xj<Q!tK$O2S;!$W20;!$W23h!xj+!$W26;!$W2,;}Q;!$W2$;}O4S;~O2Q;{Q;!$W2?QO3f8!xj%!u\0Of9!u\/9O2S<0!u\9F!u\<R!t0%2S<1!u\0<!$Rs3!&hD'<!$Rs6<!$Rs,<4Q<!$Rs$<4O4S<5O2Q<2Q<!$Rs?RO3f9O4!#5VT!&jm;3!vD$RO2S<6!uR17!uR3j!uR+8!uR76!uR-9Q<!&FR$<9O4S<:O2Q<7Q<:!uR?!&jp$3R!%8>0!}N8^fZ!}N=!uG'O2fV!}P/!}Nu:!}N-!z-'Qf;!z-/<O2S<;!z-9I!wZ<Up+03TO2S<<!wZ1=!wZ3l!wZ+>!wZ7<!wZ-?Q<>!wZ%?O4S<@O2Q<=Q<@!wZ?UO3f<!z-%!uH'=O2S<A!uH9J!uH<V!st%2S<B!uH1C!uH3m!uH+D!uH7B!uH-EQ<D!uH%EO4S<FO2Q<CQ<F!uH?VO3f=O4!|NSK!uP<W!s|%2S<G!uP1H!uP3!&k^'<I!uP7G!uP-JQ<I!uP%JO4S<KO2Q<HQ<K!uP?W!|N%V!|NFbf^!|N=!uG'O2fZ!|P/!|Nu>!|N,1T!yh9!&h;;3Yp+03XO2S<!$F|0<!$F|220!w>+!$F|6<!$F|,<OQ<!$F|$<OO4S<PO2Q<MQ<!$F|?YO3f@O4!u#&N!u#<Z!sS%2S<!#WH0<!#WH221!u#+!#WH6<!#WH,<TQ<!#WH$<TO4S<UO2Q<RQ<!#WH?ZO3S<VQ10g03ISS<Wp!%6>-3[f0p+03Og03KC!sA%+03[p+02O!uS<[!t#%2S<!#TN0<!#TN222!uS+!#TN6<!#TN,<[Q<!#TN$<[O4S<\O2Q<YQ<!#TN;S<]g03M5Q<]O!+`Q$!&dh$!+eY7p+02Q!'E|$3]!+pZ,!&e@%!&h5$;!&92%!sh<S!sh&_!+fF<3c!%9:&!+eD&p!+NP$S<^p+025O!+fB/<^Q!+mx$!+ZU1p!#w+%<_!t,/!+Zr&!su$!u6$!+y`0+03cf6!%]k&3!-`U&f!+dW/<_!ts$!tA88O2Q3gO3Q!+dKDp+02:!+dN4!ur$7!sx,9O2Q<`!+dL+!s:$f!+\{%!s5%:f7O!+dR'p+02;f8!#U%$39f!+{F$!u]4ff9!u]0!+bi+p+02<!+bl6p!#c#$!+bo1!}4$FQ11f:O2S<a!vs8hf;!t<-i2x3Hg!+_d$xi2y2Hh!s2$y!tU$1!tG8<O2S<bQ<b!tJ-!t_%!tM'9!&RI'!sB'>O!%@60G!yp+0!sH&WO1!#H;$6!s{0WO1Q!u@$!st/XO!+,N5!te$!zp,!%AC+3gO2S<dp+02L!t++<d!tS$!s4&!sQ+hO2S<e!t$&!uE'>O2S<f!vl8l!-eo$!za7DQ<eQ<c!t25iO2!t#&=O2S<!za'D!~S$D!%s#&1!zW&3k!zW2P!zW/!sx%jO2Q<f!zW'!s:&f>!tI&!s5$kf?!zW'!s7%lf@!'+C&fA!t@$!uS4ofB!zW3P!wN$!sg$m!&~s43nO!'?F&!ss340!,+e/!z/'z2g!%FU$z!sq3mO2S<hQ<hO3!&NT~!&NT58}Q7j!&SK,8|!&MYR8wf1O2Q8~!%bG8g!v4,4p+04!+bP$<i!%hf$<ip+01E!&MTB!tB$xfAf1f5O7!vP$!&yL${2H!%sU${!sI$J!&G;'!+7o&0!x:&In2002!yp%00010!|c0!zV$!y&5kf>!{W4!}$%Q<cO1f0!'F5$Q<gO2!tF&I!s+$x!s+'0!s+'yf9f1f5f6O8p+02<!&Mb'!u/W!#:^7!u99bf5!u9;3!u9,!#9$&!u>3y!u8/!zy%!s+$1O6O6Q!-sA/0!%oI+!%tK'3[!&O$%!#I<If2p+03\!#GAEhfd!#GA098f`f\fXfT!#g3$!#G,t!'Oi&!uw$Lg03NnS<jQ9Jf!}y$[fCfgfcf_f[fWfS!#j_$p+03Qg03Q!&dU&9JQ1!+['0!%]P/<k!#4u%!sP$9J!&Ok$!s4$O2O3f!&xq$DQ1E!vG$p!%_q%<lQ!%Rv53\!%Rv/3OQ1E!#F}%P!#DP;\!w}&S<mO!#C:/n!#DP23O!#DP&o!#DP6m!#DP,pQ<!,QM$<pO4S<qO2Q<nQ<q!#DP<r!u6%3!uX&g03QP!u/%!sA&!s?%4!#;%'1Ef1!sS&!uw,[O2O3ep+03Nf2f3g03SBS<sQ1S!#`,8\p!'@f%<tQ1UQ<t!#`,-S<up+03YfCQ!-w3&!xM$O!t9$Hf;f7g03U2S<v!#M1$<uQ1\g03Vcg03WC!sY0!x\%wg03Xk!|&0!wI'Yp!'3k&!#g:$p+022O8Q1!',_&<t!%rc+!ty$1iQ19O1S<xO2S<y!-6i8<y!-2l-<!$JC$!z/%2vQ<tQ<xO!-/o$O!#{^+!&^[$!v@$]p!'J?$S<z!tM0z!s_$S<{!tE:{!tE0z!tE2z!tE1!wZ%g03ZfS<|!wn/f1f0O4S<}!x-9!'']$O2S<~!td$~!x-/O!+:>%!+eW-=!%ut%i2|2h!',5$|i2}2l!-'n$}f0!ut0_p!'>B%!uq/~!uq%=1!uq9=1!uq0~!uq2~!uq3!s~'!t@%ap!'?D%=2!t5&3!t5:3!t5/=2!t51!sd&!t5&!vR&!vy%!vj;d!#ER$2S=4Q1UQ=4!vj2=!%yO-|!vM0!u3'c!#FR$2S=5!tM%!-><:=4!sF&!u8-4!u824!u8Tgp!&]S%=6!t3$6!u82!'$F$!s^5!&6~&S=7!s^$7!s^'!zD+2f1O4S=8O3!tQ&=8!#3%$=9Q1bf!u_0S=:!#},%!t74ip!&B>$S=;!t7$;!t743f2O4S=!,3]%!sh5jp!&Z[%==!sh$=!sh&S=>!sW%f1!ss,6f5O4S=?!{o%6!ts/!&#Q%=@!ty+=>!s_,4f3O4S=A!tT;kp!%}k%=B!tT$B!u>45f4O4S=C!#It$9MQ12!sn$!%q8%Q12f0f0i2~1p!'S]%~0!'S]%L12!'%,$7S=D!tH3lp!'58%=E!tH$E!tH$S=FO4Q=?!#JB'2Q=Ff5!tK@1!tF?G!tF3mp!'3x%=H!tF$H!uh47f6O4S=If!&{i+=H!#r;$C!sn,np!'3h$f8!#Kv'!sA'op!'3P$f9!&j7'!s?$40p!'2%%=J!s;$!sZ%!}&&41p!'0F$!t_$f:O3S=K!'0&$!zR0L!#D8,L!sj,=J!s^%9!t]$=K!tG'!t+'2p!%Qp$!sL$!s@$bf!-Me/!sw%S=M!':&1!s`$41O2O1S=NQ12Q5!'Df&5nf1!'-3$p+02KO1!~}%c!ze$!tI,5p+02iO2S=O!xS&P!{$212Si304MSKRpB113!uT%K!#:a+=NO2Q1gQ=N!-q|'!tP&!tv,3!t{$O2O!tb-J!tb/!wQ/4p+02hO2S=Q!wQ&!|'/=OQ=PO4S=R!y,,0f>O4S=S!uS26p!%x7%=T!uS&U!uS4Zi313l!%p#$31!t;4Q!x-$Q!zG3Q=Qf=O4!u/+=P!tx7TQ=U!s[0Tf0!s[$!ts/7p!%ki$!xk%!tm623hi!tm%!t0'=RQ=R!#R2C!tC&!+%f3!'$@,!+rU'=V!&9J`!&y&&!&9M$<x!+Um&7h!'#5P!sn1!w;$3S=W!sq0!'#>H!ut&!w0$f0!ta$!&z2'Uf1!x~&Xf2O!&z/4A!}4/!wm&;p+02oO2fG!#S\GZf>f4!'::'Zf>f5f:!s4&S!x;$0!#3|&3!,Hp$p+01[O8f;f0O6i332H2pB213!#K1${f:!#R:<!#RDC~!#RD+9M!#:a%0Q=C!#:R$5!#:R4!sd$~Q=AO1S=Y!#R,$9MQ=C!#3q$Z!#R'&!'PH'!#=G%<Q9OO3Q7n!'<=$!s~-f!+;b+!'Lk,S=[n!+fo3!sI,!{\%!s+$!uG%\i342BC!s8$4!'Mt'1!sf&!'Mt1i352B!s2$35!sR?212IS=\!'2@Q5_!'2,;!|q&2f2!+|9,!|}-!|za!'1-$7O2S=]!|#$]Q!'0L$!':B+ZO1S=!-nZ$!'2HfEQ5AQ=]O!'28RA!'28+!tj&[!tb-!'2@]2Q60f1Q!uY$!s7$!&BI%b!'2B'!&N>$!&BH8!'2='!/Ht$4]!zf,p,2LOp,3CLO!&BOBQ!,3&0\O2eS=_O6O:g03[=S=`Q1SQ!#R<'!/J0&p+03Gf;f7Q!#R/+!sB%60Q1\!s1$O2S=aQ!zPK!#8/2!#7rbE!#6l/S=b!x_+=b!#6zQf0f1O2S=c!wj%2O2S=d!#6m6!ux%!wM-!wH$!#6gAS=e!w5&]1S=f!#UG%Q!/Ma$!w='+03Fg03_0S=g!sH,!w^,!#V_%a7S=!vo%`Q1bQ<z!'?n$gf0Q!#T7$3M!#Ti$S=iQ!/O$4!#L$$j!uQ-OQ4eQ12Q=ig03aR!sW5p!'kv&!&4V$!#A8-3^!sC$!#D:%`Q7i!':]'!%cF$S=!,[F$B!'I@F!y<\!#iQ8=b!&N8AhQ5dQ=W!~D'7S=l!yX,l!yXQ`Q=c!+Dz$=!-7q'=d!v+%=XO!#=S9f6Q=5f5!'8KC6og03cTS=!,vI0!wE&p!$6N$O6O8i362HxpB0136!to$OQ7oO4g03e?S=n!yg%O2eO8O7OG!x3&!#a&&Q!t,3!s?%p+03PO5O6i373TR!tb$37i383st!s3%8!$0vL<V!{5$!#faEefa!$-|<!$'+&O2f]fYfUfQ!$Y,$!#fut!+@I&ei393MR5!vz$9i3:3MI!s3%:!#=I11!#=u4;2WM!sR$;!sRE<2MU!sR$<!sRCf\!#BH$!,$@-1!s~<=2m!t~%=!s~7!&jP$!sR%!s+$k!sLHl!sLHm!sLHn!sLHo!sLHp!sLCi3>4a1'!#Ku$>!szHr!sLHs!sLHtQ9<Q!&P,~!&P,-9[O3Q!&:$t!s-&t!&ei$!%U5PV!#n?57!$>r0=!&+g/!'[t$jO2S=!&+d67!$>o,=qQ=!&+d$=qO4S=rO2Q=oQ=!&+d?bO3p+02a!$^O,!$TB,112teO6O9Q!&jX,!&{Y$1iO6i3?3SCYpB213?pB212i!s+$!xZ%iQ!&fo'!'Bu$5Q7qQ8>!'AH<!&p#-!'A#T89Q!'>m@=sQ!'3WL!'>Y=8SQ!'<D>=t!'1V'!sm&=t!'#N6=up!'#N'=u!wU%]Q=sp!'1ZB!'+8'T!'[7%!'HL$8!+'Z$4Q8kQ8t!#a;$JQ8Dp!#fU$Q!&q>$QQ!';g%!s=%!&q>P!sr&!tY-GO8S=veQ=v!,s'$i!&ta0!#RW'!y/%ai3@4SCNZpB013@f!'g7&12u01!v`%71112Ui3A3s!,?`$3!#J~$V!s+$W!s+$Xf8f0!%xu$O9!t#$!zB$2I!uA;!+Ec>MO!+<k5!$11$6!w[%RO3!#c\$w!sO-!~,$!$SZ;!+1_%O2S=!'fm0=y!~<0!$V5'=z!~<6=x!~<-{Q=!#sF$={O4S=|O2Q=yQ=|!~<?R!~<%QO4S=!%:X2!+<xa!+G[$p,!&v`<Q!{W$!+C''!&bw+P!uL$!&bw$!vK$!+Kr$!#@R+!#@FM!&bw6OQ2;O7S=~O8!zS%!+Od&6p!#48$1C!xL$!ts%3S>!$#E$!#Ig$!$4_+6y!+:E/!sh%!+DK%VO2!sq%7!/v<$!+Ez$!+5w?!+Bn$!&T&&R!+5h9TO2S>1!+5h@>1!+N?0!th&p!'/v&U!tk'!'TJ$!s@%V!u,&S>!'v</79!'g2&f0Q5MQ3r!sv&>!'t$+!th%W!s'$!'fF&!s>,!t#&3!tV0!sS&!'fx-Q6s!tV/Q4[!sg'O2!'Xw$=!u#&!'qT$!'VK%Q4eQ7n!'VF6Q7oQ79!'VA'!'V7%!~m'0!s+'!#3?07f0!%w,%1O:!s:$IQ1OQ>0O1S>3eQ>3f5f7!$4N%3b!#LA$Hp!&xw'!#o1$_!{K+T!s<%8p+02H!#6r$`Q1a!sA$f8!#L~$!$#2+!&|{&!sA$S>4O1S>5!#kc$>5!/eu9!sL%!&r|%>6!/_/0>4O!/Y<0!s7%!-}n+!t6$7!+59'!#oW$r!sM&rQ!sA4t!sA&t!sA5v!sA&v!sA+!#qm+!uc'x!tD+!$&$&!s$,!v8,Uf9!v8;!sA$S>8O1S>9!uj&9!v8;!sL$:!sL&:!v828!v838!v81!t6$;!v858!v8&;!v858!v8&;!v858!v8&;!v84!uc&x!tD+!v83!#DrM!#:<%<a!}&&f:!#P_0!#7X?!#:1$!#7X>UO!#7X%!+=<$!#7X+T!#7X,!#8G%+02L!#7XkS!$Xy,!uR$Wf;!y8;Xf<O2S><O1S>!/vy%>!/vy:!sL%!-$;%>!/vy1>!/vy2>!/vy1!t6$?!y85!-dF%!sA4t!sA&t!sA5v!sA&v!sA+!y8-!uH$!y8+<!y87!v#7Yf=O2S>@O1S>A!uY&A!v#;!sL$B!sL&B!v#2@!v#3@!v#1!t6$C!v#5@!v#&C!v#5@!v#&C!v#5@!v#&C!v#4!uH$!v#+=O!/vsI!|7>fp+02ZO3f>!|7N!'G\%!|7>YO2S>D!|:%!'82$!|:,X!|:-!}%&!|`$!|:kW!|:-!y&4[!07j%>E!xY&E!y#:!sU%\f@O2S>FO1S>!/|}%>!/|}1>F!y33F!y31!sh$!/|}4!sM%rQ!sA4t!sA&t!sA5v!sA&v!sA+!y3-!tz$!y3+@!y35!uW7]fAO2S>IO1S>J!uW&J!uW2I!uW3I!uW1!sh$K!uW5I!uW&K!uW5I!uW&K!uW5I!uW&K!uW4!tz$!uW+AO!/xCG!{b=!#L1$B!zc%^O3fB!#PQ1f0!vO6_f!#y8$>!-,_%>L!vL1!sL%`fDO2S>M!vX3M!vX1!sK$N!vX5M!vX&N!vX5M!vX&N!vX5M!vX&N!vX4!t]$!vX+D!vX3!u/-afEO2S>O!u/3!s7$q!tv3!s<$s!tq3!s<$u!tl3!s<$w!tg2!t=$Q!09Y-!x6[F!#ZM'fF!#4yM!'rC$!#4y>aO!#>2%!&|Z$!#4v+`!#4v,!&|b-!#4vj_!#4v,!we'cf!+u/%!wb-!s@%dfHO2S>P!yw1!s:$Q!yw5P!yw&Q!yw5P!yw&Q!yw5P!yw&Q!yw4!tL$!yw+H!yw/!tz6efIO2S>RO1Q!06s3!s<%!06k2!s<%!06c2!s<%C!tZ2!t+$Q!06R+!yh[J!xe%fO3fJ!yhN!+Le$!yh?e!yh'!'?[$!yh,d!yh-!zW&!'=#%!yhic!yh-!wX1gf!+s&%!yQ,!s7$!wc2!sS%hfLO2S>SO!+TE-!s:%T!yf5S!yf&T!yf5S!yf&T!yf4!t1$!yf+LO!/yu:p+02ifMO2S>UO1Q!05U3!s<%!05M2!s<%O!tB2!sn$Q!05<&!yL[N!xI%jO3fN!yLNf!y/$!yL?i!yL'd!x9&!yL'h!yL-!z;&!yr$!yLkg!yL1!w@-kfO!yL%!xt,O!yL4!$ag%2lfPO2S>VO!/w'/!s:$W!y15V!y1&W!y14!sn$!y1+PO!/{18p+02mfQO2S>XO1Q!04U3!s<%X!t&2!sX$Q!04D$!xo[R!wl%nO3fR!xoNj!xR$!xo?m!xo'h!w\&!xo'l!xo-!y^&!y=$!xokk!xo4!w$'of!/#D%!x?,S!xo4v!sS%30!04B&!/y/+!/#\%!wJ/!sM%!xN+TO!/|J6p+031fU!su$!03j/!s?+Q2_O3!x1[V!w-$32O3fV!x1N!'%N$!x1>3!-Zm&!'3\%!x1+3!'r]-!xx&!xW$!x1ko!x14!ve'3fW!w\3W!w\64fX!w\-XO!+M\+:<!sL$!w0Y!'x/$36O3fZO5S>Y!w3K!&n#%!w3-98!vg$!ud&!vw'4!vw-!wf&!wE$!vwj33!$l'/Q!'QSK!u}1Y!u}%5O3fY!z/M!&wp%!uz-:=p!'%h'!uz,3!uz-m!z<,!uzl2!#me$>ZQ9;Q1S!$$MN!$#x05!uhD!&^0$p!|q6+03;!02K%!&DA&!&U&'!yA'!ue\!t3$<kO2S>[!$1w'!%i;@9DQ1UQ9DQ9BO2S>\O4S>]!$`[$>^p!&KJ-!&K;;!y90!$#;$3;!%yP=!$'#=S>_!s1$!'K@>!}3,!'K@,>Zg03g6!sW0!&iu&!t_$4p!-hK&L!w~%!w<&!+i[$[p,2SCfep+01Kff!{,I!{&,!zpfp!'KK'Yf]fXfRfMp+02bO^Q9<Q>_!ziZ6!ziD!&_E$!zi:<f`!zi34!zn-!zi]!z^4S>`!za+!z7%9!%pF39!%pF=!zC0`!zC%<O3S>a!zF,S>b!zIK!#8wZ\!tH%8O3f!$&=,!'CgK!x'18!x'D!&[D$!x':>fb!x'36p!&rr'!x'o!x$2!&JS'!&JD;!vR0b!vR%>!#39P!viQ9!viD!&Xj$!vi:?!0?<%5!vi,7!vn-!vi}<!{k4<!{kK!+,I$3?!vuO!{]M>af`!{G-!';@A!wS1;!wSD!&VA$!wS:Afe!wS$7!wS,9p!#4x-!wS{!&F-'!&Ew;!wG0e!wG%A!wGI!vXH<!vXD!&Sg$!vX:Bff!vX$!&J5&!#3H+!v]$!vX}?!{,4?!{,Kf!vd%B!vdG!#7\Zd!t2%@O3fd!{;-!'5%8!wX1>!wXD!&QW$!wX:D!0C;%!&F9&!{]$!#4<-!wX{!&?z'!&?k;!v@0!+6F$3DO3S>c!wO?!vJ??!vJD!&O$$!vJ:E!0Eq$!&Cs'!#3-+!vO$!vJ}B!z|4B!z|Ki!vV%E!z|?!#6sMcfh!z^-!'-Q/!w11A!w1D!&J`$!w1:Gf!'dx$!&A[&!&Ps'!w;%!w1}!&;X'!&;I;!v}0k!v}%G!&?>KB!v6D!&H'$!v6:H!0IF%!&?=&!~=,!v;$!v6}E!zA4E!zAKl!vB%HO3S>d!&=%^>df!$KD,!&~&&!v{-D!v{D!&E`$!v{:Jf!'[A$!&<}&!z^$!~s/!v{{G!v{4G!v{Kn!v{%J!&:l:E!v1D!&C:$!v1:Kfo!v1$!&:k&!}n,!v6$!v1h1!v17H!&:>3!s8+!&:45!v10!,_Z$3K!&8PY!sr0p!sr%LO3fp!z9-!&wq%!w$$G!w$D!&A&$!w$:Mfq!w$$!&6h&!z^$!~e/!w$f!&6k4!t~@J!u'%!t~9Nfr!t~$!&6j&!|c,!u'$!t~h!&6m2!y%%Lf5O3S>e!y+0L!&6=&!&635!x8&5Vp!&1m$!&4H'>f!y$]t!y$%PO3ftO5S>g!y'+!&2a8!u2%K!&213!s8+!&2#5!u/'Xp!&6Q%!&0</>eQ>f!#]3;g!#dDK!&>'$!xU:P!0TM%!&0;&!{$$!#34-!xUf!&0>0!vG%N!&/f3O!&/f&!&/\5!w`0v!w`%R!&,x9P!&,x&!&,n5!sn0w!sn%S!&+2U!sn0x!sn%TO3fx!#h{MP!uk$!w]:Tfx!w]$!&&J&!x5,!}n$!w]h!&&M6R!&&M&!&&C5!uk&!&#b$V!&$X-!&$N5!v@0{!v@%W!%~jS!tA'!|/$XO3f|!w#NT!xL$!w#:Xf|!w#$!%|{&!wW,+03N!w#i!%|~@!v@0~!v@%Z!%{B%!%y:3!v%,]!s6$O3S>hp!%yM%ho!sT%!sO$3]!,0~$!%a%,Q>h!%a&51AO2!#tX\p!0D;$S>ip+03]O3!s7%!wdM!&#V$!wd-98!%_s-U!x00!wSfC!wS&pB012LQ<jQ<k!vt,ap!%]]$S>j!v9$!y$%!z5$W!&'9&!t`-!&9z'g03jd!#xg%<kQ!%aM,<k!%aM-<kO2O3S>k!%aP'5L!s+$!$~G+cO2S>lQ3aQ<!'};00Q!%aj,>i!%a`&Q!,P$1!sz'!sK$!%bW%]!t#&!sv2!sk+4!$\f&aO2Q>lg03k>!sY%1O6Q1EQ>j!sh&g03k`p!%`_'Q3a!s?%4O6fxf1f2Q!%`=$!#8+$YfB!%_b8:f6!%4T'>^Q1\Q<w!#s#%!%Uz'>^!%UJ->]Q=8O3Q=9Q!%TO,>]Q!%Ss,>]Q!%Rp,>]Q!%Ra,>]Q!%R,0=D!s:$!%Q'->\!%Q'0=G!sI$!%Oz-9D!%Oz,9D!%On/9D!%Ob,9D!uF$!s~':O3S>mQ!%O-7>\!%N~%>m!sc&>\Q!%NP33!|p$h!$GK$nQ!%NP<B!%NP1>\!%PY/>!%^i$Sp!%N17>nO!$HM$n!%N1;3j!t\$O2O!tC-A!%N14!ux+!wD&SO3Q!tK&!$q=$1!sC,!#xm,!%Ll/>\!sj0!sM/!%L^$!sw0!sP->]!%w@F!-uh+!-~55!/A}$3m[S>p!s1%n!uH$!#zW$q!-}w,>rO!,NE;!%5d[!%<9@!-||$VO2!%Lz0!,H?94O6!/=p\<Q8{!%M}Q!s+/!%Di'!/L,C!s2$!1'EA>sO2S>t!s}&9A!#6M$ug03nmS>v!t@,!wl%wQ5EO3O3Q>w!%PE1!%DROCi3B4__p2!y}$B!yP0!|I%4Vf1!-{~&`f4!%9P$!+^N%!%TB%!s%$>s!u'$S>xQ68Q9B!07:%9BO2f!05H'!%E-9C!}i$Bf!%iZ%!#78%Q4Y!%E</scf4p,2SC!%O:%!%:C<>o!$tT$!%P`H3gp!%7n%!/}^$R!%P`&p!%PZf1!%PZ0=YQ!%Oq5=[n21!%O9GS>yQ!%GY$Q!%GT$!#:-'!%GT0!#9~0!sB%=aQ>yQ!%D0$Q!%D'8Bp+03FQ!%C~/!t0+!s{$!%Cy-9D!%Cy+>!,<J$>zQ!%CZ7>zg03oPp,!%CZ2!%BiI!/3d9>p!s+$qQ4{!#4b%!#4_'!sX2tQ!#4{5!#4}~!#4}$b!tn$uQ!}x%>wQ7hO3O3S>{!+k3/!,[9L>{!~Q$!%DY'!#5SZ!,W<D!#6{,!%F;D!+ox'!/L:a>t!v6[t!#78<WQ15Q3v!#6r4|!%Sb-!#68KQ!#5v-1UQ!#5I'1!{i%}f!%Lw->}Q9B!#XC+90!%HY$!#6A&!sk$>s!/3_%f2!#6J%!ti$2!#66<f0!#5h$6f5!#5j$4!#5jA!}h&@!%``$g!+Xb$9@!t7+eO!%Br$!%H{-Q!%Hv$>^!%Hv61AO2fWO6i3C3TRNpB213!%\T$9p!%Ec0!#4z$!%D73p!%E]0!sL?!%EW'1!sL:fH!%EW;0!sx8!%EQ20!%D7G0!%D7G0!%D7G!sL8!%D/30!%C;g!$Al2>`O3Q!$7&L!s-&!%B>R!#UW/[!#UW$7O3f!,+e,!%@iB34!s]$2>O6i3D6ECONCn!vG$Di3E3_H!zs%E!y\Ci3F3_H4!sS$F!sSEG3_H3!sS$G!sSEH3_H!#=4$H!sSEI3_H1!sS$I!%Hm6!sS1J3_!/O4$3J!sSC!s+$\!syEK3MS!v_%K!sS?212Pi3L3GMn!~7$Li3M2NE!s2$M!xq;!%=j=79O1Q=wQ!%;:R!%9$,!%@U9!%?N$a!tbV5w!zY&3O2S>~!#[='2NO2!#Oj$!%?j2>~p!-^3%3O!-UW3!&x@;!-Ix%O2S?!-E=0?!-E=0!&zp'?!-E=6?!-E=,?3Q?!#9G$?3O4S?4O2Q?1Q?!-E=?!&qN$2N!-UWr!-Te%!#bd5!$\v&!0c<&!%?<%!$\v+!0c<,!-m}%p+02E!#^N]!$Wk0!0cp&!yX%!%9m/!s+$0!#5#$!%>N&!wt%!s'$I!$X1$!%=j&!%>U,!s9%!%>M@!sK+!%>R,77!zaZ!sr'!z\'L!z\2p!%2['!zR5!&|2;!sX'2S?!'Qm0?!'Qm/fc!zR+!'Qj6?!'Qj,?8Q?!'Qj$?8O4S?9O2Q?6Q?!'Qj>2M!zR%L!zRs!%F='!zR<L!zR'!z6%!zR,K!zR-!-e3%+02C!zRlJ!#jR+!#by$!y;'2O!&-4&!zg0!&VE&!%NK%P01!&^7%p+029!%f-%Xi3N2o0pB213!--i$Sp!#Pr+SQ!%D7%U!%H;%!#F='!s=%V!s=&OQ6W!&Mp&S?:!s7$YO!%FM'Z!-Du$?;!%Dl%?;!sH$\!sY'g041R!#9K$!-qO93O1ypB013O!tf$O!tX&?:pB1!s;$112OQ6`!s~$aO1!#^j%5g!sO$!#?^I!xn,O5S?<!yJL!-jh'!#kv+p!-wq'!y6,G!y6-!-wb$p+02?!y6lF!#l50!$aVJp!-t6+!$hNL!{A+!|515g!|%%!/cz$!uq,F!uq-!ul&+02>!uqlE!uq$S?=!$aMP!#FS$4!~s^!#5f,O2!$L:$!|s%!~_i!#q[+p!~_,!#\F$!$_h>?>!s1$!$_h>!{E,!$_h,?=g0423!sW0!y4'!uG$Gf{f^!vG%!#<b&6p+01nf8f]f9f7!yDIp!y9+p!y#ep!$_\'!w?$5OZQ9<Q?>!xpN!$g3C!-vw=!-yj,!xp1!-vch!xp1!-vc$S??!xsC!#5JO!-~y%!$^%P!vX%7!vXD!%[w$!vX:!%Kb$!vX3!#4<$!vb%!vXkM!|JB!uaE!$`XC!%M_+!ua7!%Dh$!ua$4!ua,I!uf-!uakN!ua@!y0P!#KF%!$[jG!vD%:!vDD!-xE<!-{8,O2!$SS$!vD%!-x-h!vD1P!vD:!uP<!$^0C!-j-+!uP7!-p\'!$^3$!uP&L!uU-!uPkQ!uP8!xfP!wM&!$Y=>!v3%=!v3D!%WP<!%N\'!v3$9f5!v3'!%W<h!v31S!v32!u?3!$[JC!,a1+!u?7!,?`$!u?$!$[M$!u?$O!uD-!u?kT!u?0!xDP!ts&!$V{5!uz%@!uzD!-sD<!%E&'!uz$!+-4$!uz$!-s0h!uz1!-s0%!$H[I!%UZ=!,db,S?@!$X{/!%UFi!u/1!%UF$!#Bu=!w~8!,f,%5S?A!#C;5!$/9$>D!#LX=!s^,!vJD!,Gi'!$92,!$Xx+!{k'!~1&!v3iX!$955p!%Ko/!tc&+02U!wh;+02OQ>!s^$!#3E-!#?41!#Bp'OGQ?@p+01cO6fA!#lp+!|d%f!#l&~!#l&~!#l&+!#LI&!#DYD!s-&!#kiPp!#^,+!#kXA5hp+01Q!$%8%!#V[/!#en9S!#enX!/S9$5lQ5zQ5}!#]f-fv!#]c55!%}b0?B!#]T/Y!#]T'C!#]T55!%}b,?DQ?C!#]T$DO4S?EO2Q?BQ?E!#]T>C!#]T$B!#]T3!/hR2!#]eB6>O8e!/\R%CfvO2f!-Pn,!#akQ!/N@&@!&/A$!to$!-#J25iO5O2S?!0ou%!/\b5!#a[$!0:S&S?GO1S?H!#bc+A!#bc%!/Uj'?H!&'95M!vD&f!/IZ2!t#&4S?I!/UjAu!xc6?!'L#0?J!xc,?F!x_&K!#c56!'Kx,?LQ?!1y$$?LO4S?MO2Q?JQ?M!x_?B!x_%A!x_4?I!x_Q!/]D,!/\{&!#c#2A!#c#&!/]$$!#Y|+@!#Y|,!#a;$p+028!/]D7?!#Px%NO8eQ1o!ux$!-wD$!yl9!0gP<!#U?,!0gP,!t#$i3P2H!&Ge$P!s+$0i3Q3EMb!s3$Qi3R4AI1R!s4$RpB013Ji3S4SCR!#u2$Sf!#v4A!s+$!#u2ET3LI!sy%T!#u2A!sy%!#:J$9!s+$:f?f1f5f7f6O9f]!'4CX10!'4C;43O!1-&U!0u,-!0v37!1$x$!yT41j!yT&!14?%!yT+1i!yT,1!&d3+a!0}]7h!#=i'1!w+'2Q3~!'6&2!':g$!vv'212:!v|/!xKH!&K?C!s+$!&K97!#<N&2127i3U4H!1M~%3U!sZ$5!tN7!sZ1V3UNK!sY$Vi3W3SC!yZ%W!u0Ci3X3AI!{8%X!z\EY3GMg!sS$Y!sSEZ3H!2/o$3Z!sSE[4Hmem!sT$[!vgH3!vg?!sL+4!w5C!t@$!{w%\!vKE\2G!#A]$!sR+!&OH<]2G!$2i$]!utE^4Gpos!sT$^!~UCi3_5ECON!t'%_i3`3EFB!s3$`!u8Ea3ES!s`%a!sSEb3EL!uf%b!sSEc2E!&S\$c!sREd3MWY!sS$d!v;Ee3RF!sS%e!sSEf3RA!sS%f!sSEg3MS!sS%g!w<BPi3h3PE!sS%hi3i3ST!s3%ii3j3FR!s3%ji3k3MI!s3%ki3l3M!s@&l!tB$!#ul%i3m2H!vK%mi3n2G!s2%ni3o2HA!s2$oi3p2T!}O%pi3q4junk!s4$qi3r2a!zw%ri3s2a6!s2$si3t2a!$2j$ti3u2a2!s2$u!tB$qi3v2t!#3\$vi3w2t!u|$3wi3x2m!tr%!'DH$Ki3y2g!sb%yi3z3st!sE%zo").
Qed.

(* [comment removed for export] *)
Definition rnclosed (stX : mstate) (P : aptr -> Prop) : Prop :=
  forall q, P q -> gmf st sc q /\ exists t, m_next (get_meta_rec stX q) = Some t /\ P t.

Lemma rm_block : forall stX g1 mX (P : aptr -> Prop) (t0 t1 a1' a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stX -> active stX sc = Some g1 -> rnclosed stX P -> P g1 ->
  rmrep stX mX -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mX -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) mX lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mX ->
  rimplT o (ta_m sc K bail stX g1) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g1)) a1' a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1b56c) fc None mX (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until junk. intros TR HA NC P1 MRX MIX FRX STX PEX.
  destruct (NC g1 P1) as (GM & mn & GN1 & Pmn).
  destruct (gmf_geom st stX sc g1 TR GM) as (MSX & RAX & RFX & MWX & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds stX mX g1 MRX MSX) as (Gpos & GC & GI & _ & _).
  destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & Hgh & GMg & AIR & SC0 & UNK).
  pose proof (gmf_mw _ _ _ GM) as (LI0 & FB0 & SCR0 & _).
  unfold ta_m, RR.
  set (f := m_freed (get_meta_rec stX g1)).
  destruct ((f =? mask_upto (m_last_idx (get_meta_rec stX g1))) && negb (m_freeable (get_meta_rec stX g1) =? 0)) eqn:FSK.
  - (* [comment removed for export] *)
    pose proof FSK as FSK'. apply andb_prop in FSK'. destruct FSK' as [FE FB]. apply Z.eqb_eq in FE. apply Bool.negb_true_iff in FB. apply Z.eqb_neq in FB.
    rewrite GN1.
    destruct (NC mn Pmn) as (GMn & mn2 & GN2 & Pmn2).
    destruct (gmf_geom st stX sc mn TR GMn) as (MSn & RAn & RFn & MWn & EMn & _ & _ & _ & ECONCn).
    rewrite <- ECONC. riprefixT. eapply evt_mono.
    { eapply (rm_skip_walk stX mX g1 sc MRX MSX SC RFX MWX); [exact FSK| exact GN1| exact MSn| exact RFn| exact MIX]. }
    cbv beta. intros ms' (a1'' & a2' & m5 & -> & MU & WM & MI5 & MR5).
    assert (TRN : ta_rel sc st (set_active sc (Some mn) stX)) by (eapply ta_rel_trans; [exact TR| apply ta_rel_set_active]).
    rewrite ECONCn.
    eapply (ract_block (set_active sc (Some mn) stX) mn (m_freed (get_meta_rec stX mn)) m5); try eassumption.
    + rewrite active_set_active, Z.eqb_refl. reflexivity.
    + reflexivity.
    + intros q Hq. rewrite rec_set_active in Hq. rewrite GN2 in Hq. inversion Hq; subst q. exact (proj1 (NC _ Pmn2)).
    + rewrite rec_set_active, GN2. discriminate.
    + eapply rw_cells_transport; [exact FRX| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply stk_transport_disjoint; [exact STX| exact MU| exact WM|]. apply disjoint_high; [|lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply rpres_except_trans; [exact PEX|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
  - (* [comment removed for export] *)
    rewrite <- ECONC. riprefixT. eapply evt_mono.
    { eapply (rm_act_walk stX mX g1 sc MRX MSX RFX MWX); [exact FSK| exact MIX]. }
    cbv beta. intros ms' (a1'' & a2' & ->). rewrite ECONC.
    eapply (ract_block stX g1 f mX); try eassumption.
    + reflexivity.
    + intros q Hq. rewrite GN1 in Hq. inversion Hq; subst q. exact (proj1 (NC _ Pmn)).
    + rewrite GN1. discriminate.
Qed.

(* [comment removed for export] *)
Lemma rta_phase : forall (t0 t1 a0 a2 a3 a4 a5 a6 a7 : word),
  a0 = Z_to_bv 64 sc ->
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> stk (run_segments psegs rc_inp rc_sp rc_mb) m lo spv ->
  (forall st1 m' (t0' t1' a0' a1' a2' a3' a4' a5' a6' a7' : word) (junk : list byte),
     ta_fail sc st st1 -> ta_rel sc st st1 -> active st1 sc = None ->
     rmrep st1 m' -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m' -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (spv + -144) ->
     rpres_except (rta_fp st lo spv) m m' ->
     rimplT o (K st1 0) s Q (MS (RR t0' t1' a0' a1' a2' a3' a4' a5' a6' a7') F (Z_to_bv 64 0x1b684) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))) ->
  rimplT o (try_avail sc st K bail) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until a7. intros A0 MR MI ST HK0.
  assert (AMS : forall g, active st sc = Some g -> meta_slot st g) by (intros g Hg; exact (gmf_slot _ _ _ (proj1 (taf_head _ _ TAF g Hg)))).
  riprefixT. eapply evt_mono.
  { eapply (ras_entry_walk st m sc lo MR SC CLO AMS); [exact A0| exact ST| exact LO| exact MI]. }
  cbv beta. intros ms' (a1x & m1 & junk & -> & FR1 & ST1 & MU1 & WM1 & MI1 & MR1).
  assert (PE1 : rpres_except (rta_fp st lo spv) m m1).
  { eapply rpres_except_of_munch_cov; [exact MU1| exact WM1|]. cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_stack. unfold spv; lia. }
  clear MU1 WM1.
  rewrite (try_avail_eq sc K bail st).
  destruct (active st sc) as [g|] eqn:HA.
  2:{ (* [comment removed for export] *)
      eapply (HK0 st m1); [| apply ta_rel_refl| exact HA| exact MR1| exact MI1| exact FR1| exact ST1| exact PE1].
      unfold ta_fail, try_avail. rewrite HA. reflexivity. }
  destruct (taf_head _ _ TAF g HA) as [GM GSC].
  pose proof (gmf_slot _ _ _ GM) as MSg. pose proof (gmf_avail _ _ _ GM) as RAg. pose proof (gmf_freed _ _ _ GM) as RFg.
  pose proof (rmeta_slot_bounds st m1 g MR1 MSg) as (Gpos & GC & GI & _ & _).
  unfold pw. cbn [oconc]. unfold wz.
  destruct (m_avail (get_meta_rec st g) =? 0) eqn:AV; cbn [negb].
  2:{ (* [comment removed for export] *)
      apply Z.eqb_neq in AV.
      riprefixT. eapply evt_mono.
      { eapply (rt1_fin_walk st m1 g sc MR1 MSg RAg); [exact AV| exact MI1]. }
      cbv beta. intros ms' ->.
      eapply (rfin_block st g (m_avail (get_meta_rec st g)) m1); [apply ta_rel_refl| exact HA| exact GM| reflexivity| lia| exact MR1| exact MI1| exact FR1| exact ST1| exact PE1]. }
  apply Z.eqb_eq in AV.
  destruct (gmf_links _ _ _ GM) as (nx & pv & GN & GP).
  destruct (taf_next _ _ TAF g nx GM GN) as (GMn & SCn & PRn).
  destruct (taf_prev _ _ TAF g pv GM GP) as (GMp & NXp).
  destruct (m_freed (get_meta_rec st g) =? 0) eqn:FZ.
  - (* [comment removed for export] *)
    apply Z.eqb_eq in FZ.
    riprefixT. eapply evt_mono.
    { eapply (rt1_deq_walk st m1 g sc MR1 MSg); [exact AV| exact FZ| exact MI1]. }
    cbv beta. intros ms' ->.
    destruct (decide (nx = g)) as [->|NEn].
    + (* [comment removed for export] *)
      rewrite (dequeue_self_eq sc g st GN).
      replace (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (@None aptr)
        by (change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc); rewrite active_set_active, Z.eqb_refl; reflexivity).
      cbn [Z.eqb].
      riprefixT. eapply evt_mono.
      { eapply (rdeq_self_walk st m1 g sc MR1 MSg SC); [exact GN| exact MI1]. }
      cbv beta. intros ms' (m2 & -> & MU & WM & MI2 & MR2).
      eapply (HK0 _ m2).
      * unfold ta_fail. rewrite (try_avail_eq sc kS bS st), HA, AV, FZ. cbn [Z.eqb negb].
        rewrite (dequeue_self_eq sc g st GN).
        change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc).
        rewrite active_set_active, Z.eqb_refl. reflexivity.
      * eapply ta_rel_trans; [apply ta_rel_set_active|]. unfold clr.
        replace (get_meta_rec st g) with (get_meta_rec (set_active sc None st) g) by reflexivity. apply ta_rel_put_links.
      * change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc).
        rewrite active_set_active, Z.eqb_refl. reflexivity.
      * exact MR2.
      * exact MI2.
      * eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
        intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
        intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
        cbn [ivs_covered]. split; [|split; [|exact I]]; intros x Hx; [apply rta_fp_ctx; unfold RCTX in *; lia| eapply rta_fp_meta; [exact MSg| lia]].
    + (* [comment removed for export] *)
      assert (NEp : pv <> g).
      { intros ->. rewrite NXp in GN. inversion GN. subst nx. apply NEn. reflexivity. }
      rewrite (dequeue_other_eq sc g nx pv st GN GP NEn NEp HA). cbv zeta.
      match goal with |- context [active ?stq sc] => set (st1 := stq) in * end.
      assert (HA1 : active st1 sc = Some nx).
      { unfold st1. unfold active, put_meta, set_metas, set_active, upd_ctx. cbn [s_ctx ctx c_active set_active_map]. apply lookup_insert_eq. }
      rewrite HA1.
      pose proof (gmf_slot _ _ _ GMn) as MSn. pose proof (gmf_slot _ _ _ GMp) as MSp.
      riprefixT. eapply evt_mono.
      { eapply (rdeq_other_walk st m1 g sc MR1 MSg SC HA); [exact GN| exact GP| exact NEn| exact NEp| exact MSn| exact MSp| exact MI1]. }
      cbv beta. intros ms' (a1'' & m2 & -> & MU & WM & MI2 & MR2). fold st1 in MR2.
      assert (TR1 : ta_rel sc st st1).
      { unfold st1.
        lazymatch goal with |- ta_rel _ _ (put_meta _ _ ?sC) =>
          lazymatch sC with set_active _ _ ?sB =>
            lazymatch sB with put_meta _ _ ?sA =>
              apply (ta_rel_trans sc st sC); [apply (ta_rel_trans sc st sB); [apply (ta_rel_trans sc st sA); [apply ta_rel_put_next| apply ta_rel_put_prev] | apply ta_rel_set_active] |];
              unfold clr; replace (get_meta_rec st g) with (get_meta_rec sC g); [apply ta_rel_put_links|]
            end end end.
        rewrite rec_set_active. rewrite (get_meta_rec_put_other _ nx) by (intros E; apply NEn; symmetry; exact E).
        rewrite (get_meta_rec_put_other _ pv) by (intros E; apply NEp; symmetry; exact E). reflexivity. }
      (* [comment removed for export] *)
      assert (REC1 : forall q, q <> g -> get_meta_rec st1 q =
                 if aptr_eqb q nx then m_set_prev (Some pv) (if aptr_eqb nx pv then m_set_next (Some nx) (get_meta_rec st pv) else get_meta_rec st nx)
                 else if aptr_eqb q pv then m_set_next (Some nx) (get_meta_rec st pv) else get_meta_rec st q).
      { intros q Hq. unfold st1. rewrite (get_meta_rec_put_other _ g) by exact Hq. rewrite rec_set_active.
        rewrite get_meta_rec_put. destruct (aptr_eqb q nx) eqn:E1.
        - apply aptr_eqb_eq in E1. subst q. f_equal. rewrite get_meta_rec_put. destruct (aptr_eqb nx pv) eqn:E2; [apply aptr_eqb_eq in E2; subst; reflexivity| reflexivity].
        - rewrite get_meta_rec_put. reflexivity. }
      eapply (rm_block st1 nx m2 (fun q => gmf st sc q /\ q <> g)); [exact TR1| exact HA1| | split; [exact GMn| exact NEn] | exact MR2| exact MI2| | |].
      * intros q [GMq NEq]. split; [exact GMq|]. rewrite (REC1 q NEq).
        destruct (gmf_links _ _ _ GMq) as (qn & qp & QN & QP). destruct (taf_next _ _ TAF q qn GMq QN) as (GMqn & _ & PRqn).
        destruct (aptr_eqb q nx) eqn:E1.
        -- apply aptr_eqb_eq in E1. subst q. cbn [m_next m_set_prev].
           destruct (aptr_eqb nx pv) eqn:E2.
           ++ exists nx. cbn. split; [reflexivity|]. split; [exact GMn| exact NEn].
           ++ exists qn. split; [exact QN|]. split; [exact GMqn|]. intros ->.
              rewrite PRqn in GP. inversion GP. subst pv. rewrite (proj2 (aptr_eqb_eq nx nx) eq_refl) in E2. discriminate.
        -- destruct (aptr_eqb q pv) eqn:E2.
           ++ apply aptr_eqb_eq in E2. subst q. cbn. exists nx. split; [reflexivity|]. split; [exact GMn| exact NEn].
           ++ exists qn. split; [exact QN|]. split; [exact GMqn|]. intros ->. rewrite PRqn in GP. inversion GP. subst pv.
              rewrite (proj2 (aptr_eqb_eq q q) eq_refl) in E2. discriminate.
      * eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
        pose proof (rmeta_slot_bounds st m1 nx MR1 MSn) as (? & ? & _). pose proof (rmeta_slot_bounds st m1 pv MR1 MSp) as (? & ? & _).
        intros lo' hi' [E|[E|[E|[E|[]]]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
        pose proof (rmeta_slot_bounds st m1 nx MR1 MSn) as (? & ? & _). pose proof (rmeta_slot_bounds st m1 pv MR1 MSp) as (? & ? & _).
        intros lo' hi' [E|[E|[E|[E|[]]]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
        cbn [ivs_covered]. split; [|split; [|split; [|split; [|exact I]]]]; intros x Hx;
          [apply rta_fp_ctx; unfold RCTX in *; lia| eapply rta_fp_meta; [exact MSg| lia]| eapply rta_fp_meta; [exact MSp| lia]| eapply rta_fp_meta; [exact MSn| lia]].
  - (* [comment removed for export] *)
    apply Z.eqb_neq in FZ. rewrite GN.
    riprefixT. eapply evt_mono.
    { eapply (rt1_next_walk st m1 g sc MR1 MSg SC RFg); [exact AV| exact FZ| exact MI1]. }
    cbv beta. intros ms' (m2 & -> & MU & WM & MI2 & MR2). rewrite GN in MR2 |- *. unfold pw. cbn [oconc]. unfold wz.
    eapply (rm_block (set_active sc (Some nx) st) nx m2 (gmf st sc)); [| | | exact GMn| exact MR2| exact MI2| | |].
    + apply ta_rel_set_active.
    + rewrite active_set_active, Z.eqb_refl. reflexivity.
    + intros q GMq. split; [exact GMq|]. rewrite rec_set_active. destruct (gmf_links _ _ _ GMq) as (qn & qp & QN & QP).
      exists qn. split; [exact QN|]. exact (proj1 (taf_next _ _ TAF q qn GMq QN)).
    + eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
Qed.
End PHASE.

End CANSEC1.
End RASlot_W9.

Module RASlot_M2.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RASlot_W4. Import RASlot_W9. Import PM11. Import PM11.RASlot_W12. Import PM15. Import PM15.RASlot_W19. Import PM03.RASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM01. Import MM01.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis AR : RAREACH st0 LB.
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis MR : rmrep st m.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis AUX : rauxv_ok m (bv_unsigned sp).
Hypothesis ST : stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp).
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - RAS_STACK sc.
Hypothesis ERR : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (errno_addr tp) [C4 errv].
Hypothesis MI : mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m.
Hypothesis TP : tp = Z_to_bv 64 RATP.
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.
Hypothesis HK : forall st1 idx s' ms',
  ras_post2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc o m st0 st s lo sc req st1 idx s' ms' ->
  rimplT o (k st1 idx) s' Q ms'.
Let F0 : RISTF st LB := MallocFacts_inv4.ist_facts_proof st0 LB st AR IS.

Variable ram_pre : mstate -> Prop.
Hypothesis AM : ralloc_meta_stmt ram_pre.
Hypothesis AMP : RAMP_AS ram_pre.

(* [comment removed for export] *)
Definition rag_regs (x1 t0' t1' t2' s1' a0' a1' a2' a3' a4' a5' a6' a7' s3' s8' s9' t3' t4' t5' t6' : word) :=
  mkR x1 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0' t1' t2' (Z_to_bv 64 sc) s1' a0' a1' a2' a3' a4' a5' a6' a7' a1 s3'
      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX + 80 + 8 * sc)) (Z_to_bv 64 RMLOCK) (Z_to_bv 64 (RMLOCK + 8 * sc)) s8' s9' s10 s11 t3' t4' t5' t6'.
Definition rFRM (junk : list byte) := rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(* [comment removed for export] *)
Definition rHAG_stmt : Prop :=
  forall st1 st2 mm m3 s' (errv' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (junk : list byte) oo,
  ta_fail sc st st1 -> ta_rel sc st st1 -> active st1 sc = None ->
  leaf_of oo (alloc_meta st1 kS bS) (Some (st2, Some mm)) ->
  IST st0 st2 -> ENTRY_REL st0 st2 -> ALLC st2 ->
  am_rel st1 st2 (Some mm) -> get_meta_rec st2 mm = meta0 -> meta_slot st2 mm ->
  rmrep st2 m3 -> ticks_ok st2 -> unk_agree st2 o m3 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m3 -> stk (run_segments psegs rc_inp rc_sp rc_mb) m3 lo (bv_unsigned sp + -144) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m3 (bv_unsigned sp + -144) (rFRM junk) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m3 (errno_addr tp) [C4 errv'] -> rauxv_ok m3 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st0 st2 lo (bv_unsigned sp)) m m3 ->
  brk_link_ps st2 s' -> ps_m s' = ps_m s -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
  rimplT o (ag_body f sc req k bail st2 mm) s' Q
    (MS (rag_regs (Z_to_bv 64 0x1b69c) t0' t1' t2' (Z_to_bv 64 (conc st2 mm)) (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 (sc * 2)) (wz (size_class sc)) (Z_to_bv 64 RSIZE_CLASSES) t3' t4' t5' t6')
        F (Z_to_bv 64 0x1b6a8) fc None m3 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Hypothesis HAG : rHAG_stmt.

Lemma rerrno_lit2 : errno_addr tp = 0x7425c.
Proof. rewrite TP. unfold RATP. rewrite unsigned_lit by lia. reflexivity. Qed.

(* [comment removed for export] *)
Lemma rconc_meta_stable stE q : mrel st stE -> meta_slot st q -> conc stE q = conc st q.
Proof.
  intros REL (ar & arr & kk & Ha & Hk & ->). pose proof MR as (WF & _). pose proof WF as (_ & _ & _ & WA & _).
  destruct (WA ar arr Ha) as (r & Hr & _). destruct (mrel_regions _ _ REL _ _ Hr) as (r' & Hr' & _ & B' & _).
  unfold aadd. cbn [fst snd]. rewrite (conc_region stE (fst ar) _ r' Hr'), (conc_region st (fst ar) _ r Hr). lia.
Qed.

(* [comment removed for export] *)
Lemma rta_fp_malloc_fp stE mE a :
  rmrep stE mE -> mrel st stE -> (forall q, meta_slot st q -> meta_slot stE q) ->
  rta_fp st lo (bv_unsigned sp) a -> rmalloc_fp st0 stE lo (bv_unsigned sp) a.
Proof.
  intros MRE REL AREAS [X|[X|[(q & MSq & Xq)|(bq & gh & Hbq & Xq)]]].
  - left. left. exact X.
  - left. right. right. left. exact X.
  - left. do 3 right.
    pose proof (AREAS q MSq) as MSq'.
    destruct (rmeta_chunk_facts stE mE q MRE MSq') as (_ & _ & _ & _ & _ & _ & (rid0 & r0 & H0 & K0 & L0 & H0')).
    exists rid0, r0. split; [exact H0|]. split; [exact K0|].
    rewrite (rconc_meta_stable stE q REL MSq) in L0, H0'. lia.
  - do 3 right. left. pose proof MR as (WF & _).
    destruct (rgroup_conc st bq gh WF Hbq) as (rb & Hrb & Cb & Kb & B0 & B16' & M16 & _).
    destruct ER as [_ EG EGR _ _ _ _ _].
    destruct (proj1 (EG bq) (ex_intro _ gh Hbq)) as [gh0 Hbq0].
    exists bq, gh0, rb. split; [exact Hbq0|]. split; [apply (proj1 (EGR _ _ Kb)); exact Hrb|]. split; [exact Kb|].
    rewrite Cb in Xq. lia.
Qed.

(* [comment removed for export] *)
Lemma rta_fp_not_image a : 0x10000 <= a < 0x95000 -> ~ (RCTX <= a < RCTX + 928) -> ~ rta_fp st lo (bv_unsigned sp) a.
Proof.
  intros Ha Hc [X|[X|[(q & MSq & Xq)|(bq & gh & Hbq & Xq)]]].
  - atop_facts. lia.
  - exact (Hc X).
  - destruct (rmeta_slot_bounds st m q MR MSq) as (_ & _ & GI & _). lia.
  - pose proof MR as (WF & _). destruct (rgroup_conc st bq gh WF Hbq) as (rb & Hrb & Cb & Kb & B0 & BE & _).
    destruct (rregion_facts st m (fst bq) rb MR Hrb) as (_ & _ & _ & RI1 & RI2).
    pose proof (round_up_pg_ge (r_len rb)). specialize (RI1 ltac:(lia)). specialize (RI2 ltac:(lia)). lia.
Qed.

(* [comment removed for export] *)
Lemma rta_fp_not_high a : bv_unsigned sp <= a -> ~ rta_fp st lo (bv_unsigned sp) a.
Proof.
  pose proof (RAS_STACK_ge sc) as ASG. atop_facts.
  intros Ha [X|[X|[(q & MSq & Xq)|(bq & gh & Hbq & Xq)]]].
  - lia.
  - unfold RCTX in X. lia.
  - destruct (rmeta_slot_bounds st m q MR MSq) as (_ & GC & _). lia.
  - pose proof MR as (WF & _). destruct (rgroup_conc st bq gh WF Hbq) as (rb & Hrb & Cb & Kb & B0 & BE & M16 & RB0 & RC). atop_facts. lia.
Qed.

(* [comment removed for export] *)
Lemma runk_agree_keep stE mE :
  s_shadow stE = s_shadow st ->
  (forall rid r, r_kind r = RKGroup -> (s_regions stE) !! rid = Some r -> (s_regions st) !! rid = Some r) ->
  (forall b, is_Some ((s_groups stE) !! b) <-> is_Some ((s_groups st) !! b)) ->
  (forall rid r off h, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> 0 <= off < round_up_pg (r_len r) ->
      cell_read (get_shadow st rid) off = Unknown h -> ~ grp_hdr_cov st rid off -> mE (wa (r_base r + off)) = m (wa (r_base r + off))) ->
  unk_agree stE o mE.
Proof.
  intros ES ERG EG AG rid r off h Hr Hk Ho Hc NG.
  pose proof (ERG rid r Hk Hr) as Hr0.
  assert (Hc0 : cell_read (get_shadow st rid) off = Unknown h) by (revert Hc; unfold get_shadow; rewrite ES; intros X; exact X).
  assert (NG0 : ~ grp_hdr_cov st rid off).
  { intros (bq & gh & Hbq & Hf & Hoff). apply NG. destruct (proj2 (EG bq) (ex_intro _ gh Hbq)) as [gh1 Hbq1]. exists bq, gh1. auto. }
  rewrite (AG rid r off h Hr0 Hk Ho Hc0 NG0). exact (UA rid r off h Hr0 Hk Ho Hc0 NG0).
Qed.

(* [comment removed for export] *)
Lemma rta_fp_not_inband rid r off :
  (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> 0 <= off < round_up_pg (r_len r) -> ~ grp_hdr_cov st rid off ->
  ~ rta_fp st lo (bv_unsigned sp) (r_base r + off).
Proof.
  intros Hr Hk Ho NG. pose proof MR as (WF & _). pose proof WF as (_ & WR & DJ & _).
  destruct (WR _ _ Hr) as (R0 & _ & _ & RC & _). atop_facts.
  intros [X|[X|[(q & MSq & Xq)|(bq & gh & Hbq & Xq)]]].
  - lia.
  - destruct (rregion_facts st m rid r MR Hr) as (_ & _ & _ & RI1 & RI2). specialize (RI1 ltac:(lia)). specialize (RI2 ltac:(lia)). unfold RCTX in X. lia.
  - destruct (rmeta_chunk_facts st m q MR MSq) as (_ & _ & _ & _ & _ & GRG & _). destruct (GRG rid r Hr Hk); lia.
  - destruct (rgroup_conc st bq gh WF Hbq) as (rb & Hrb & Cb & Kb & B0 & B16' & M16 & _).
    destruct (N.eq_dec (fst bq) rid) as [E|NE].
    + apply NG. exists bq, gh. split; [exact Hbq|]. split; [exact E|]. rewrite E, Hr in Hrb. inversion Hrb; subst rb. lia.
    + pose proof (lr_lo_group r Hk). pose proof (lr_lo_group rb Kb). destruct (DJ _ _ _ _ Hrb Hr NE); lia.
Qed.

Lemma rag_phase : forall st1 m1 (t0' t1' a0' a1' a2' a3' a4' a5' a6' a7' : word) (junk : list byte),
  ta_fail sc st st1 -> ta_rel sc st st1 -> active st1 sc = None ->
  rmrep st1 m1 -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m1 -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (bv_unsigned sp + -144) (rFRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) m1 lo (bv_unsigned sp + -144) ->
  rpres_except (rta_fp st lo (bv_unsigned sp)) m m1 ->
  rimplT o (as_grp full_lay f sc req k bail st1) s Q
    (MS (rag_regs ra t0' t1' t2 s1 a0' a1' a2' a3' a4' a5' a6' a7' s3 s8 s9 t3 t4 t5 t6)
        F (Z_to_bv 64 0x1b684) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until junk. intros TF TR ACT0 MR1 MI1 FR1 ST1 PE1.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (RAS_STACK_ge sc) as ASG. pose proof CLO as CLO'. atop_facts.
  pose proof rerrno_lit2 as EA.
  pose proof (isf_mf _ _ F0) as MF. pose proof MR as (WF & _). pose proof WF as (RS & WR & DJ & WA & WG).
  rewrite (as_grp_eq f sc req k bail st1).
  riprefixT. unfold rag_regs.
  eapply evt_cut. { eapply (rag_entry_walk sc SC). exact MI1. }
  cbv beta. intros ms' ->. apply evt_done. unfold rt1_regs.
  (* [comment removed for export] *)
  assert (REG1 : s_regions st1 = s_regions st) by apply (tr_regions _ _ _ TR).
  assert (TK1 : ticks_ok st1) by (eapply ticks_ok_same; [apply (tr_shadow _ _ _ TR)| apply (tr_tick _ _ _ TR)| exact TK]).
  assert (CONC1 : forall q, conc st1 q = conc st q) by (intros q; unfold conc, get_region; rewrite REG1; reflexivity).
  assert (BL1 : brk_link_ps st1 s).
  { unfold brk_link_ps in *. unfold ctx in *. destruct (tr_ctx _ _ _ TR) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&CB').
    unfold ctx in CB'. rewrite CB'. destruct (c_brk (s_ctx st)) as [| |rid off]; auto. rewrite CONC1. exact BL. }
  assert (AUX2 : rauxv_ok m1 (bv_unsigned sp + -144)).
  { apply (rauxv_ok_weaken m1 (bv_unsigned sp)); [| atop_facts; lia]. eapply rauxv_ok_pres; [exact AUX| exact PE1| |].
    - intros a Ha. apply rta_fp_not_high. exact Ha.
    - intros a Ha. apply rta_fp_not_image; unfold RAUXV_CELL, RCTX in *; lia. }
  assert (ERR2 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m1 (errno_addr tp) [C4 errv]).
  { eapply rpres_except_rw_cells; [exact PE1| exact ERR|]. rewrite EA. cbn. intros a Ha. apply rta_fp_not_image; [lia| unfold RCTX; lia]. }
  eapply (ralloc_meta_stmtL ram_pre AM) with (lo := lo);
    [ exact (AMP st0 LB st sc st1 AR IS SC TF) | exact MR1 | exact TK1 | exact BL1 | rewrite unsigned_lit by lia; exact AUX2
    | rewrite unsigned_lit by lia; exact ST1 | exact CLO
    | rewrite unsigned_lit by lia; unfold RAM_STACK; lia | exact ERR2 | exact MI1 | exact TP |].
  intros st2 mo s' ms' PO BL2 LF.
  destruct PO as (u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & m3 & errv3 & -> & MI3 & ST3 & ERR3 & AUX3 & PE3 & MR3 & TK3 & PSM & PSF & PSO & REL).
  rewrite unsigned_lit in ST3, AUX3, PE3 by lia.
  replace (ret_pc (Z_to_bv 64 0x1b69c)) with (Z_to_bv 64 0x1b69c) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  pose proof MR3 as (WF3 & _). pose proof WF3 as (RS3 & WR3 & DJ3 & _).
  (* [comment removed for export] *)
  assert (OUT3 : forall a, bv_unsigned sp - 144 <= a \/ (0x10000 <= a < 0x95000 /\ ~ (RCTX <= a < RCTX + 928) /\ ~ (0x7425c <= a < 0x74260)) ->
            ~ (ralloc_fp (fun k => k <> RKGroup) st2 lo (bv_unsigned sp + -144) a \/ fresh_addr st1 a)).
  { intros a Ha [[X|[X|[X|(q2 & rq2 & Hq' & Kq2 & Xa)]]]|X].
    - lia.
    - rewrite unsigned_lit in X by lia. lia.
    - unfold RCTX in *. atop_facts. lia.
    - destruct (WR3 _ _ Hq') as (B0 & _ & _ & BC & RF'). pose proof (lr_lo_ge rq2). atop_facts.
      pose proof (rreserved_disjoint _ _ RF') as (D1 & D2 & D3 & D4). pose proof (round_up_pg_ge (r_len rq2)). lia.
    - destruct X as [XC XF]. atop_facts.
      pose proof (rfresh_image st1 a (conj XC XF) ltac:(rewrite (tr_reserved _ _ _ TR); exact (rstatics_reserved _ RS))). lia. }
  assert (FR3 : rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m3 (bv_unsigned sp + -144) (rFRM junk)).
  { eapply rpres_except_rw_cells; [exact PE3| exact FR1|]. intros a Ha. apply OUT3. left. unfold rFRM, rta_frame in Ha. cbn in Ha. lia. }
  (* [comment removed for export] *)
  assert (REL02 : mrel st st2).
  { split; [| rewrite <- (tr_next _ _ _ TR); apply (amr_next_rid _ _ _ REL)| rewrite (amr_reserved _ _ _ REL); apply (tr_reserved _ _ _ TR)].
    intros rid r Hr. rewrite <- REG1 in Hr. destruct (amr_regions _ _ _ REL rid r Hr) as (r' & H' & K' & B' & L' & _). exists r'. auto. }
  assert (AREAS2 : forall q, meta_slot st q -> meta_slot st2 q).
  { intros q (ar & arr & kk & Ha & Hk & E). destruct (amr_areas _ _ _ REL ar ltac:(rewrite (tr_areas _ _ _ TR), Ha; eexists; reflexivity)) as [arr' Ha'].
    exists ar, arr', kk. auto. }
  assert (PE03 : rpres_except (rmalloc_fp st0 st2 lo (bv_unsigned sp)) m m3).
  { eapply rpres_except_trans.
    - eapply rpres_except_mono; [exact PE1|]. intros a Ha. eapply (rta_fp_malloc_fp st2 m3); [exact MR3| exact REL02| exact AREAS2| exact Ha].
    - eapply rpres_except_mono; [exact PE3|]. intros a [[X|[X|[X|X]]]|X].
      + left. left. lia. + left. right. left. exact X. + left. right. right. left. exact X. + left. right. right. right. exact X.
      + do 4 right. eapply (fresh_addr_anti st0 st1); [| | exact X].
        * rewrite (tr_reserved _ _ _ TR). destruct ER as [_ _ _ EM _ _ _ _]. apply (mrel_reserved _ _ EM).
        * intros rid r Hr. destruct ER as [_ _ _ EM _ _ _ _]. destruct (mrel_regions _ _ EM rid r Hr) as (r' & H' & K' & B' & L'). exists r'. rewrite REG1. auto. }
  (* [comment removed for export] *)
  assert (UA3 : unk_agree st2 o m3).
  { eapply (runk_agree_keep st2 m3).
    - rewrite (amr_shadow _ _ _ REL). apply (tr_shadow _ _ _ TR).
    - intros rid r Hk Hr. rewrite <- REG1. destruct ((s_regions st1) !! rid) as [r0|] eqn:E0.
      + destruct (amr_regions _ _ _ REL rid r0 E0) as (r' & H' & K' & _ & _ & G'). rewrite Hr in H'. inversion H'; subst r'. rewrite (G' ltac:(rewrite <- K'; exact Hk)). reflexivity.
      + exfalso. exact (amr_new _ _ _ REL rid r Hr E0 Hk).
    - intros b. rewrite (amr_groups _ _ _ REL). apply (tr_groups _ _ _ TR).
    - intros rid r off h Hr Hk Ho Hc NG.
      destruct (WR _ _ Hr) as (R0 & _ & _ & RC & _). atop_facts.
      transitivity (m1 (wa (r_base r + off))).
      + refine (proj1 (PE3 (r_base r + off) ltac:(lia) _)). intros [[X|[X|[X|(q2 & rq2 & Hq' & Kq2 & Xa)]]]|X].
        * lia.
        * rewrite unsigned_lit in X by lia. destruct (rregion_facts st m rid r MR Hr) as (_ & _ & _ & RI1 & RI2).
          specialize (RI1 ltac:(lia)). specialize (RI2 ltac:(lia)). lia.
        * destruct (rregion_facts st m rid r MR Hr) as (_ & _ & _ & RI1 & RI2). specialize (RI1 ltac:(lia)). specialize (RI2 ltac:(lia)). unfold RCTX in X. lia.
        * assert (Hr2 : (s_regions st2) !! rid = Some r).
          { rewrite <- REG1 in Hr. destruct (amr_regions _ _ _ REL rid r Hr) as (r' & H' & K' & _ & _ & G'). rewrite H'. f_equal. apply G'. exact Hk. }
          assert (NE : q2 <> rid) by (intros ->; rewrite Hr2 in Hq'; inversion Hq'; subst; exact (Kq2 Hk)).
          pose proof (lr_lo_group r Hk). destruct (DJ3 _ _ _ _ Hq' Hr2 NE); lia.
        * rewrite <- REG1 in Hr. pose proof (fresh_live_region st1 _ rid r X Hr) as Y. pose proof (lr_lo_group r Hk). lia.
      + refine (proj1 (PE1 (r_base r + off) ltac:(lia) _)). apply (rta_fp_not_inband rid r off Hr Hk Ho NG). }
  destruct mo as [mm|].
  - (* [comment removed for export] *)
    destruct (amr_result _ _ _ REL mm eq_refl) as [G0 MSL].
    pose proof (rmeta_slot_bounds st2 m3 mm MR3 MSL) as (Gpos & GC & _).
    riprefixT. eapply evt_cut.
    { unfold pw. cbn [oconc]. unfold wz. eapply rag_ret_walk with (gm := conc st2 mm); [atop_facts; lia| exact MI3]. }
    cbv beta. intros ms' ->. replace (conc st2 mm =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    apply evt_done.
    eapply (HAG st1 st2 mm m3 s'); try eassumption.
    + eapply ist_am; [exact IS| exact SC| exact TF| exact LF].
    + eapply ER_am; [eapply ER_ta; [exact ER| exact TR]| exact REL| exact LF].
    + eapply ALLC_am; [exact REL|]. eapply ALLC_ta; [exact TR| exact AC].
    + eapply (rauxv_ok_malloc_fp_ER st0 st m MR ER st2 m3); [exact MR3| exact AUX| exact PE03| exact CLO| lia].
  - (* [comment removed for export] *)
    cbn iota.
    riprefixT. eapply evt_cut.
    { unfold pw. cbn [oconc]. unfold wz. eapply rag_ret_walk with (gm := 0); [lia| exact MI3]. }
    cbv beta. intros ms' ->. cbn [Z.eqb].
    eapply evt_cut. { unfold rFRM in FR3. eapply (ras_ret0 sp gp tp); [exact MR3| exact MI3| exact FR3| exact ST3| exact CLO| lia]. }
    cbv beta. intros ms' (a1x & a2x & -> & ST4). apply evt_done.
    apply HK. unfold ras_post2.
    do 14 eexists. exists m3, errv3. split; [reflexivity|].
    split; [exact MI3|]. split; [exact ST4|]. split; [exact ERR3|].
    split. { eapply (rauxv_ok_malloc_fp_ER st0 st m MR ER st2 m3); [exact MR3| exact AUX| exact PE03| exact CLO| lia]. }
    split; [exact MR3|]. split; [exact TK3|]. split; [exact UA3|]. split; [exact PE03|].
    split; [exact REL02|]. split; [exact BL2|]. split; [exact PSM|]. split; [exact PSF|]. split; [exact PSO|].
    split. { constructor.
      - intros c Hc. rewrite (amr_active _ _ _ REL). apply (tr_active _ _ _ TR). lia.
      - intros a Ha. apply (amr_areas _ _ _ REL). rewrite (tr_areas _ _ _ TR). exact Ha.
      - rewrite (amr_tick _ _ _ REL). apply (tr_tick _ _ _ TR).
      - intros H; exfalso; lia.
      - intros _ H; exfalso; lia. }
    split. { rewrite (amr_counter _ _ _ REL). unfold ctx. destruct (tr_ctx _ _ _ TR) as (_&_&CC&_). unfold ctx in CC. rewrite CC.
             pose proof (mf_ctx _ _ MF) as (X & _). exact X. }
    left. reflexivity.
Qed.
End LEVEL.
End CANSEC1.
End RASlot_M2.
