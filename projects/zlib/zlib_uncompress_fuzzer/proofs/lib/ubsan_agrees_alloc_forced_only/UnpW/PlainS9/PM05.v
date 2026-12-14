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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM04.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM05.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W9.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM22.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM03.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RF_enframe.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RF_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RF_malloc_small.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM20.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM18.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RASlot_W2.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RASlot_W4.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require RASlot_W3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require PM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM05 () := KReplay.lz_vm "#%4LI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t5~oc4aptrI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00I:!vltUnpW!vl&8ASlot_W06ta_rel!t^45Logic2eq!xF~!xF%optr!t1~loc6activeK!wZC1!w:~!w:-93gmf!vu~!vu$7m_freed!t4~loc<get_me!yZ$c!x3~loc6m_nextC!ze73not!xLD2C!xLy7PlainS9:R!tw%Rep5rmrep!v-u3Lib3Mem7mem_invC4ELinuxProcessSemantics?!s<23Run<run_segments!v%~inS94PImg5psegsC8!t8s6RunCtx6rc_inp!t-|5rc_s!t,~rc_mb!y9y4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!#;V=Z03!#;1F1!u:y5Frame3stk!zj~inS9;!}m&Tree<rpres_exceptC<!|2~S94PM059R!#8b&7CANSEC16rta_fpC!#:$~!#:$+8gmf_geom!#><73and00C;!tY~c4MM159!#68'9meta_slot!zu<2le!zt@1!#<G~oc7m_avail!tn>!u2=3pow!u3@2!xg~loc>!s,%Facts_AS5mw_ok!vN~loc5m_mem!t2~loc:m_last_idx!t7~loc;m_sizeclass!uI~!uI%freeable!#HN~oc4conc!#6b~!#6b16rimplT!#57~!#57+16ta_act!#:Bx6MState2MSC!#Q0?7Z_to_bv!#6H~!#6H32wz!t>~!t>'=F_m!sL&ree3sxv!w1u6Common8PropExec7seg_rom!zs~inS9<!zs&Kit_BAr!#:7'_bounds!yiy8RunConst4ATOP!#TB8or00!#9X;6modulo!#:<<ge!#?B~!#?B,7gmf_grp!#VW9x00!#]-~oc4ghdr00C3!}Q%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#\g=N00!~]'7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#9@~oc8s_group!#;`~loc6g_meta!#X#~oc<g_!#[{$_idx!zf~loc7cellval!#[X~lloc9cell_rea!#[Z~loc:get_shadowC!#Z2:3fst!sC=sndK!w9~!w9-2!#\=75proj2!#5}~!#5}+09tr!|E&K!#6#:1!tY~!tY/8tr_g!|j$!tX76eq_ind!sB87f_equal!sC88!s_%_r!#9o~!#9o,6gmf_mw!#5C~oc8m_maplen!#@~{7RunDraw:atop_range!y8:q01!#EW@;bv_unsigned!#>X;>pow_pos_nonneg!#=M74True!#?d=:pow!sf&!#ef;!#oF$2I4!sj&9micromega:ZM!s1';!t#%!vn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!wDB!t876VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!u|C7!sQ'0C!su;5eKind!#vb<uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL1!xl>5PExpr!{lF3Op2!tg8!sp2!y`>!vb$1!t8I1!wp<8B!uN&!sH6!|7-CZ!sT$Checker_sou!xM?bool!#~'-!sF81!t@A=!t@0C!{=<4f!#;\:6eq_sym!#V{~e<!#7~&_lit!x=E3!wuI5!spE7!wD=prod!#FL~lloc1M!#e;<eqb!sC<4lan!#G#~loc9mask_upto!t6~loc@group!#Kn,!#O^&!#{8%;from_!s2%!#H;;2idK!x7A1!#i#=N01!t$<4negb!#Bc~oc8optr_eq!t5~lloc:set!w,&!t7~locDset_!xD4!{N<su!{N=3lt!v4~!{M$span_loo!#VU~loc4UNIT!u^=mul!xl~!xl$ize_!#la$!#i'~!#i'1vz!uj<9mod_smal!#t3<4one!#~8<9land_!sI$!#dr~S9!#z~'48rt1_reg!tc=6eqb_eq!#38~oc8a!#38&!#j:~c4MM13;!s2%Kit_B;!tF'_eq!ux?!#bJ04Init6Specif7sum!#@e$!#?R79False_in!#OG<9bits_inj'!#AOA2!si<7testbit!#W7~!#W7,7tr_bits!#[q<orb!#Bx'4Bool!s'$:orb_true_r!sD68orb_pro!$&C~!$&C-9gmf_a!u>$!t?~!t?3f!vW@4and!#A[=pred!#D1D4!#U^<ones_equiv!{T=ltb_!$%b=C!z&&_!sr$!#VS$!#5$Aspec!t>=!{e$!$E~85!|L$!#JP3!#XC-1!#nl~oc4meta!#G[~lloc5guar!#F|~loc6ta_fin!t3~loc=decay_bounce!#n-~loc8upd!#n0~!#n0%;m_set!$2z%!t8~!t8+!$IU$!|<;5ldiffK:!tWx4SM095STree5stree02!|l~loc2ev00K!t1~!t1%6!t1~loc<undef_reason!#m+{!$@g8implT_!tO$!yJ<8land_0_l!#>]~!#>],;rec!{1$gai!$A#~!$A#2sc48!#`aE7!wg~!wg3?!wg&from_ev!$4_y4Exec8evt_monoI!$PLI>Riscv!sE+=machine_!$a,{!$Iv,mkR!wL~!$Te1:RSSP_GUARD!tC~!tC24RCTX!t=~!t=26RMLOCK!w{~e5munch!t0~e5wmono!#RZ~!#RZ-3>ract_span_walk!$jm~oc6!$&Y$00!#7'~!#7',=tr_!$'x,!tC~!tC-<!$hD$_tran!#Ml~!#Ml,0>!tB&!#9g&!#V?~c4MM08<!s2%Kit_A3<land31!#~G$C=!zy~!$VZ;5PHASE:ravz_block!$#v8or0!$/c~!$/c->!#dU%!wZ'!#3:}B!$^N&!z3%por!#XT~!#XT,9=disjoint_high!#R><of_na!#>8y5Cells:!uw%size!#6;~!$Gc2=r!#j2$!$G_%!#BX&5Lists4List2In!xj~eFstk!xe,_!wV'!#Cf~!#Cf1B!$b8-!#5M~!wH9I!tM0of_munch_cov!~a83and01!$d/~!$d/<:!$d/$_gr!#`n~!#`n,07tr_conc!#gy~!#gy6ivs_covered!#@Y~!#@Y5next_walk!w$~!w$/A!#<i,!$|z7!#9p+1!#QT<eqb_refl!$Y=~!$Y=3A!#:@,!u1'!#PH3!$7K75!sOK7!#f$D5!}B~!}BFct!#zd<7eqb_neq!#H\~!#H\6kip!{%$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RASlot_W9.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07. Import MM07. Import MM07.ASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.ASlot_W3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM04. Import MM04. Import MM04.ASlot_W4. Import MM04.ASlot_W5. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM06. Import MM06. Import MM06.ASlot_W6. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM05. Import MM05. Import MM05.ASlot_W7. Import MM06.ASlot_W8. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. Import MM06.F_ntf_C.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM21.RF_mm_syscalls. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RF_malloc_small. Import PM20. Import PM20.RF_ntf_A. Import PM20.RF_ntf_C. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. Import PM18. Import PM18.RMallocKit_A3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W4. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W3.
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
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g3)) (wz (sxv msk)) a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1a2e8) fc None mZ (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
  (pc = 0x1a264 \/ pc = 0x1a270) ->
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
  eapply (rimplT_evt o _ _ _ (fun ms' => exists a1x : word, ms' = MS (rt1_regs sc ra (Z_to_bv 64 (spv + -144)) gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st g3)) a1x a2 a3 a4 a5 a6 a7 a1 s3 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1a270) fc None mZ (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))).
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
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g2)) a1' a2 (wz (sxv msk)) (Z_to_bv 64 2) a5 a6 a7) F (Z_to_bv 64 0x1a23c) fc None mY (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM05 ()) [] "#3;Op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001WS11g003:S12g003XS13g004;S14g004YS15Q!s%1g005>S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005cS1>Q13Q14Q18!s\%?O1pB1!tU$@Q1=!s%5g006ES1AQ1?O1g006eS1Bp,2scp,2stf;O3g008US1Cg008oS1Dg00:RS1Ef<!sN$O2g00<7S1FQ11f;O2S1G!s[$<YS1H!sl$!sN$f<O3Q1CQ12f<g00>FS1Ig00?lS1Jf>f=O2O1O3Q11!sK$Dg00AWS1KQ1Jf@f?O2O1S1LQ!t4%0O2S1MO3Q!t/01O3S1N!uf%i202mnpB1120g00C<S1O!t#%Q1Lg00CUS1PQ11O1O3!uo$D7S1Qp,4RCa1p,2rcfAf>O4g00EgS1Rg00GIg00HBg00Il!sO&!s`$KL!s4/Lk!s4+O4S1Sf?O2S1Tg00NJQ1Sf@g00OnS1Up,3spvg00PKS1V!xg2PiS1WQ!xc%XO1S1YO1S1Z!xC%[O1S1\O2S1]p,3FRMf8O1!ty$QNQ1SfAp,2loQ1]!s:$Rn!t_&g00TfS1^!vP'lo!tQ%O3S1_p,1mfB!sW$VcS1`!xl%F!vw%Ef:f8O6g00XSS1ag00XnS1bfFfEO2Q1aQ!s:$ZeS1cg00[AS1dg00[_S1eQ1J!sM%S1fO1S1g!yE$]ES1hQ1gg00]aS1ig00^>S1j!uv$!{W&kQ1jQ!{N%lO2S1mO2!t;'Q1cQ1dQ1IQ!s{%nO2Q1hQ1nQ!sL+g00^\S1o!sH$!sY$!yk&`OS1p!s<&pQ1J!u_%!to$qO1S1rO3!sU'2g00b3S1s!sU&sQ!sI%t!sI1c\S1u!sI&u!sI&v!sI1eFS1w!sI&w!sI&x!{u'g00foS1y!vm'y!ta-zO3O2!s$1!s~$bfGfF!v,3!w3$!s>$S1{O1S1|!v6&|Q!v\:!sL$}!sL&}!sL/o!sC$!vW+!vJ${!vR1!t6$~!}k%!ua&!vB${!vJ&!sA3u!sA&u!sA5w!sA&w!sA+!s>%y!u]'y!tA+!v/3g00hRS20!}q/p,1Rp,1og00jDS21!s6%2scp,1Kp,4bailfH!t&$7p,1sp,1Qg00l2S22p,2RRfDfCg00mRS23Q1<!tN+GO2O2fBfAg00n8S24g00ohS25fFO1O1Q!sT&kO2S26f@f?f>O:p,1F!s@'j!~C'W!s%-5!s;-!s22W!{u'27O1!s/%8!s/%O1S29!s1'!s$+2S2:p,2fcQ1PQ1=O1S2;fEg011]Q1SO1S2<O7O8f0Q1bfIfH!yY8JfIO2S2!sd$>!y3%2>!yY:!sL%?!sL&?!yY12=!yY2!s7%!yY,!t6$@O1S2A!y\2!sP%sQ!sD%B!y_2!sD%u!sD&C!yb2!sD%w!sD&D!ye/!uQ$!x=+!tM$E!yh3!v06KfJO2S2FO1S2G!ub&G!v0;!sL$H!sL&H!v02F!v03F!v01!t6$I!|c4!sM%sQ!sA4u!sA&u!sA5w!sA&w!sA+!u|'!uE$!u|+J!|c3Q!|\9Q!|W:L!sv$!|W+Q!|R'HfGQ!|M1K!|M$FfEQ24Q25fJ!|C%6fDfCfB!|8'!{#&2;fIQ!zm,!wW1MfLO2O1S2J!w-&J!#59:JfNfMO2S2KO1S2L!sU&L!w]2K!w]3K!w]1!sh$M!w]5K!w]&MO1S2N!w`3K!w`&!sD$O!wc3K!wc&!sD$P!wf/!u$$!vT+!tJ$Q!wi2!u]5OfNO2S2RO1S2S!u]&S!u]2R!u]3R!u]1!sh$T!u]5R!u]&T!z<5R!uZ&T!z<5R!uW&T!z<1!tw$!uT+N!z<1!z:RP!st$!z:5LfK!z:2O!z:$JfI!z:&N!z:'!#8V$!z:4M!z:7!w/$QfP!z:%U!w+&U!#<#1JfRfQO2S2V!w53V!w51!sK$W!w55V!w5&W!w55V!w5&WO1S2X!w83V!w8&!sD$Y!w;/!t`$!v'+!tG$Z!w>0!u2+SfRO2S2[!u23[!u21!sK$\!u25[!u2&\!u25[!u2&\!yA5[!u/&\!yA1!tZ$!u++R!yA/!y?RT!sr$!y?5PfO!y?2S!y?$NfM!y?&R!y?'!#5>$!y?4Q!y?-!v_$UfTO2!v\21JfVfUO2S2]!ve1!s:$^!ve5]!ve&^!ve5]!ve&^!ve5]!ve&^O1S2_!vh/!tL$!uZ+!tD$`!vk-!tz2WfVO2S2a!tz1!s:$b!tz5a!tz&b!tz5a!tz&b!tz5a!tz&b!xa1!tI$!tw+V!xa,!x_RX!sp$!x_5TfS!x_2W!x_$RfQ!x_&V!x_'!#3c$!x_4U!x_-!vR-YfX!xe%!vO,X!#R2&!vL-1JfZfYO2S2c!vU%!sS'!s:$d!va5c!va&d!va5c!va&d!va1!t-$!uU+Y!va-!tW2[fZO2S2e!tW1!s:$f!tW5e!tW&f!tW5e!tW&f!tW1!t-$!tW+Z!tW'!x8R\!sn$!x85XfW!x82[!x8$VfU!x8&Z!x8'!~\%!x84Y!x81!v5']f\!x8%!v2,\!x84uQ1Jf^f]O2S2g!v8%!sS'!s:$h!vD5g!vD&h!vD1!sk$!u:+]!vD+!t:2_f^O2S2i!t:1!s:$j!t:5i!t:&j!t:1!sk$!t:+^!t:%!wVR`!sl$!wV5\f[!wV2_!wV$ZfY!wV&^!wV'!}S%!wV4]!wV4!up$af`!wV%!um,`!wV4wQ1Jfbfa!sP%w!sP+a!sP'!uy'!sJ$!tq+a!uy&!so2cfb!so3b!so3!sJ$!so+bO2O3!vhRd!sj$!vh5`f_!vh2c!vh$^f]!vh&b!vh'!|'%!vh4a!vh4!uM$efd!uM3d!uM3ffe!uM-eO2O3g013G!#^Z/gfdfffUfMO7!vY$hQ1dQ1yfgffO2S2k!vp&cQ1UQ2k!#RV,!#R8'!#R5%lO1S2m!s2%nO1S2oO2S2pg015ES2q!t<$O1!su$g016iS2rQ1cQ2p!sz1!s%8;!#Ry-S2s!s3/tO2!tm$!skD!s%/WQ1YO1!s$AS2uQ2k!}w0g017CS2v!v$'7O1S2wO2Q1d!vz$7cS2xQ!sF+2sO1S2yO2!tl,!#UT$S2zO1S2{O!#C<0!wB'hfgO2S2|!wB0|Q!vp%}Q!vk1Q!vf&}Q!v%'2uQ2|!#4#02v!sg$!ty'Q!tt&|Q!tl$!tW,!{]Ri!ty$!{]5efd!{]2h!{]$cfb!{]&gO!{]&af`f_!{]5f!{]-!v5'jfi!uL+!v2$1yfkfjO2S2~!v;%30!v;930!v;0~!v;5~!v;5~!v;4!tG/lfkO2S31!tG&2!tG:2!tG/31!tG431!tG431!tG1!wZRm!ti$!wZ5ifh!wZ2l!wZ$gff!wZ&k!wZ'efdfc!wZ5j!wZ-!u}'nfmO2!uz$!uw9!sL%ofnO2S33!sO&!v0-3!v053!v053!v02!t,2pf!wJ$4!t,54!t,54!t,54!t,/!w5Rq!tL$!w55mfl!w52p!w5$kfj!w5&o!w5'!|T%!w54n!w5,!uc/rfqO2S35!uc55!uc41yfsfrO2S36!ul56!ul0!s]2tfsO2S37!s]57!s],!vIRu!s|$!vI5qfp!vI2t!vI$ofn!vI&s!vI'!{C%!vI4r!#;k2!u;%vfuO2!u841yfwfvO2!u>,g018?!tH$!u&$fwfjO4g019nS38Q11Q11Q38g01:HS39Q39!vL'D!#JB-yO2S3:O1!#u0%1O2S3;!#@h+>Q39O1g01;mS3<!sy$9g01<AQ11g01<Ug01=3S3=g01=QS3>!#9f$=jS3?O4S3@g01>CQ3=Q3>g01>dQ12Q3?g01?BO6S3AQ39O4S3Bg01?`!t-$@Q!s<+Cf1g01@9S3D!t|$O1O6Q1FQ39f0O2S3EO3S3F!uN+g01A`S3Gf0!uF+yO2!uC&!#Y;%g01CES3Hf0O!ub$IQ1cQ!s5%Q1sQ3:O!#5E11u!s;$!wR%!s9%3Hf1!#Hn0zO2S3JO1S3KO3!#xP$!sb$!tC&!t|%LQ1hf0Q1jQ1XO1S3MO2O2S3NQ38!sS$2Q1Cg01E0S3Og01FXS3Pg01H@S3Q!t5$g01IiS3RQ3=Q12f4!#Dh$Ug01JFS3S!s=,f2O2!y7$JcS3T!ua$3i211hpB0121O2!#zC&21opB1122S3UO!#=m'i232g!sR%3O2i241b!s3$4O2Q!yq-Q!yl53JO1Q!yV'!w`-Q!w[0!vL$V!w^+!wJ03K!wE5J!wEC{!#Ds$!w?&!uA/!u;'!u6%!~YRzfyfx!~Y6vfu!~Y2y!~Y$tfs!~Y&x!~Y'rfqfp!~Y5w!~Y-!vi:!uR'|O2S3W!vuG!sP$X!vu91sQ3W!{A7W!vzC}O2S3YO1S3Z!w$@!y#:Y!tm+!{S$[!#3a2Q!#3\&Q3BQ3Cf2Q!~J/3E!sV,!ud2}!~8-!yX1Z!u\5Y!u\C~!yX012Q!}M1Q3OQ3PQ!}>&Q!}9+5!}9&Q!}4+5!}4'Q!}/'!}&1!|}%!v]3!zWR~f}f|!zW6zfy!zW2}!zW$xfw!zW&|!zW'vfuft!zW5{!zW,!zN9p+01@O2S3\!wP+4!wP+!xD<4!xDJ!t++]!{,=\!{,7\!xOBp+01AO2S3^O1S3_!xXU7!xX47!xXR!{~1^!v]+5!v]E5Q!#;G41O2S3`!vg21!vg/!uf$aO!#;E/!v8&!#B]$!vD&3_!vn5^!vn42!vn4B!|BY8!vh48!vhP!|:Qp+01C!t|$!v1%!|C5~f}!|C1!uR'2f|f{!|F%!sb%!|I&!#8e$!|I3!zy$!#eq7!s{+C!#XK$!xd$7O2S3b!xgC8!xg64O2S3c!xg24!xg/D!#A'2Q3Hf4!xd-4!x:4DO2S3d!|h7d!xx45!sd4EO2S3eO1S3f!x~U;!x~4;!x~Q!v`@9!v`65O2S3g!v`25!v`/E!v`75!#D`$h!vc&5O1Q3f!vO5e!vO46!vO4F!|IY<!vI4<!vIN!|GUG!tz$!v/%!|G4!|h,!|M5FO2O2!|C$!{}&!|S'E!|S'!#:a$!|S7D!|S1!xE9;!xE67!#6G-!xB$8!xB/H!xB78!{|-8!wm4HO2S3i!{|7i!xS49!sd4IO2S3jO1S3k!xYU?!xY4?!xYO!u|/9!u|/I!u|79!{@%l!v#&!w6$k!uk5j!uk4:!uk4J!{@Y@!ue4@!ueL!{>UK!tx$!v,%!{>8!{_%!{>5J!{>'E!zh&!{>'I!{>&p!#9e1!{G7H!#8t23Gf;!wj/K!wj7<!zh-<!w=4LO2S3m!zh7m!w{4=!sd4MO2S3nO1S3o!x%UC!x%4C!x%M!u[2=!zG%p!u^&=O1Q3o!uJ5n!uJ4>!uJ4N!zGYD!uD4D!uDJ!zEUO!tv$!wG%!zE8!zf%!zE5N!zE'I!yf&!zE'M!zE-!#7c-!zE7L!$3$53Hf?!y~-?!vt4O!vt$!wW3!sG-P!#@r$!wc0A!sm4QO2S3q!wfWG!wf4G!wfK!yY0q!tt4B!tt4R!yYYH!tq4H!tqH!yWUS!tt$!vo%!yW8!yx%!yW5R!yW'M!xx&!yW'Q!yW-!#5|-!yW7P!#{u7!t2+S!xx6D!w&4T!w&YK!w&4K!w&Hg01LKS3r!#WT,!#?J;JQ3Dp+01W!#Qk'i253gh1!t#$5O2S3s!snGK!#R[3!#Y&&!ul&!tZK!sj6S3t!#Yq/!tSA+01X!sg15S3u!tV'g01Lf!y}&!wd&V!xq$fIO5g01NW!su$tfEf=O4O4Q!uu,u!zzUX!vy$!t3$!zz9T!y[$!zz5W!zz'!{_%!zz,V!zz-Pp!{d+!zz8U!#X60!vU<M!vU&Z!vU+g01O1!vD1[!t;$fNf1f0O7Q!#^G2!t$9O!#Xa@2O1!#Xh%O3Q2r!|Q,!s?$!#i5$!#>b32!#7b,!}3$j!$TX0!$%'$3vO1S3wO1S3xO1S3y!#7v$1!tK,1O1Q!$b~$O!~94f1!~6+O1S3z!yR%i261g!|q$6S3!#yr'!{N'!v1JP!v1A3!v1;3!v1>3!v1-!sN$!ud%!tr3!z~U]p+01\!xm$!z~9Yp+01X!z~5\!z~'!{c%!z~,[!z~-Up!{h+!z~8Z!#`66!vt9R!vtA5!vt;5!vt5!#RZ0!vh3!tUAS!tU1!#]P26!tU%1!tU4!s?$!#]K$!xK46!xK-6!ta,!{1/2!{1'!zh'!zc%O!#JXYap+01`p+01_!xd9!y,%!xd5`!xd'[!x,&!xd'_!xd-!yI%p+01W!xd8^!#RyFU!#Ry53O2S3|!w92!sb$Gf4!w94!s?$!#[x$!xh+!#P&/!w,55!w,@!tD/:!tD%5!tD4!s?$!#Y\$!xW4:!xW-:!tP96!tP=!xUUep+01dp+01c!xU9!xv%!xU5d!xU'_!wv&!xU'c!xU-!#3A-!xU7b!#P/5<!vU%7!vU4=!vU%8!ws/!#MV/!vI59!vI=g01PaS3}!ys;[!ys1!sK&!zK,f0!z0&:O2S3~!#?L%2f5!s=&WO2S40fOO6!{$/4!s\'9!#RX$!s@,!s=%XO2S4!t50!s@'<O2S4!$@HSp+01!s'$kp+01j!xQ9hp+01g!xQ5k!xQ'fp+01e!xQ,j!xQ-!yR%!x;$!xQ8i!xQ&!wF%!~-141Q3~!u}7YO2!s0&;O2S43O3g01Q=S44!wu,9!sZ,>!#<b$f0f0f[n10112200021012600i271e!we$7!s|&ZO2Q42f0!wc%39fZ!${;&39f[f=O3!tw%39f\f>!tL%ZS45Q39f?Q39!wKUop+01np+01m!wK9!wg%!wK5n!wK'ip+01h!wK,m!wK-gp!wl+!wK8l!wK+0126Q3}Q39f]!#D?1!v9%^O2!#<%%!|S'F!#:O:G!}G%2!#4v6G!#4v,G!}S93!#4vm22p+021p+020!v~9!wB%!v~421!v~'!|5%!v~+20!v~-j!wG,!v~8o!v~&i283AI1!u?$8i293GM!s3%9i2:4Hgh'!s4$:i2;3!s3$012;!wJ5]O2S46Q46!wM/E!wM%^!wM4!wf$Hf_!wM7F!wM-F!wM9`!#5z?R8!vH%!w9$+020p+01cO4!$_%$!vd+0O!$_/&!tK'!#R[/21O2S47O1S48!t^%48!tZ+!s[/wQ!sL%9!sL&9Q1j!#ID$!sQ4u!sQ&:!sQ&:!#I{%3xO1S4;O1S4<!s\+c!$5#$SfS4=!s^&!$v/%4>Q1iQ!%$S$28O!tw$?O!#Co&!zFT3!zK,!zF9!~g%!zF52!zF'm!}g&!zF'1!zF-k!zK,!zF720!#^$5!wO13O2O1S4@!vS&@!wL:!sX-4O2S4AO1S4B!s[&B!w[@!sQ$C!sQ&CQ!wK2Q4=!sI&D!wF&DQ!w6-!tU=5O2S4EO1S4F!t&&F!tU@!sQ$G!sQ&G!tU8!sI$!$xN%4H!tU+!xcU7p+0!wg$25!xc8!y+&!xc56!xc&!#4h%!xc,5!xc-!#91-!xc74!xc7!vZ07!xc%I!v+&I!vW?!s]-8O2S4JO1S4K!s`&K!vf8!sI$!$wW%4L!vf,!t$=9O2S4MO1S4N!t$&N!t$8!sI$O!t$&O!t$&!wfU!vE$:!tG%!wf8!x/%!wf5:!wf'5!w/&!wf'9!wf,!~Q0!wf78!wf7!v,0;!wf%P!v&&P!v&7!sU-<!sU%Q!v6&Q!v6+!#8c,T!#8c$m!#8c6T!#8c,T!#8c'S4R!#8f/n!#8f:!sr0U!sr-U!sr-Sf=!t[,!s?$HfnO1O3g01UMS4T!x&$!#9&%!$Z}R!s%>W!s%:!sA>WQ4!$\o/!s$%S4U!s;5!s$SS4V!$S>-S4WQ1c!s8,!um~!um&WQ!u=iXO2S4YO2S4Zg01W9S4[!$L-$WSS4\Q1<p,2spO2S4]O2!xg%!%?Z$Q4]O3S4^eS4_Q4^g01X=S4`Q1kQ1lO2S4!$^V'kO2S4b!|-'l!{C%1dQ1m!#iO,000S4c!sK'!sY$dg01XeS4eg01YAS4f!t&%f!#j6$000i2<2HapB012<S4gQ4dQ4e!si'!t'/!sF$hp-0!#k[&2g01YeS4ig01ZES4jg01[1S4kg01[]S4l!sI%\FS4m!s1&oS4nQ!s%'g01]NS4o!vb%pO1S4qO1S4rO2S4sQ!sf$Q!sa$Q4qO2S4t!s:1nQ!sb$2S4u!s9'oO2S4vO3S4wO!#M,$]mS4xO2Q4iQ4jQ4kQ!te'^YS4y!s1%_B!uF$V!#8D%S4zQ4tO3!t<1!x,${Q4vO3O3Q4xO!s`$cS4|Q4jO1!s<$1A!s2$g01`CS4}!s^$}!t2%`aS4~Q12O1f3!s;+a?S50Q12f2O2S5!s@$!sJ%O4O4f1Q!si-!s+&!sU%3O2S52!sU/S53!s5/!sp1g01a]S54!s7$g01b;S55g01b_S56!s;'cJS57g01ciS58Q58g01dIS59g01diS5:Q!sQ&Q57Q!sG$Q!sB$eMS5;!sB7f5O6S5<g01f1S5=!se:fUS5!$UB%g@S5?Q12Q2mO2S5@g01gcS5Ag01hJS5!wj$3yO2S5C!uI$hmS5DO7O7Q1PQ58O1Q55!t47Q!tK9Q!tF$Q!tA%16O2S5Eg01iMS5F!s<'W!%PO$2S5GO4Q5D!t:F:!tQV!z=%dO2S5HQ5AQ!t<,!s^AG!sS$@!sS&!tk/!tTW!tI%E!st&S5I!sVBE!sV$C!tL+S5JO8O8O8g01j4!s`,9O2S5Kg01jVf0f2Q4[g01kHS5Lg01khS5MO2S5NQ1CQ!s9$lHf0f2O2Q5MO3dg01m4!v>%f1O3O4S5Oi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#wU$@i2A4__x!#l^$Ai2B4__x!#]5$Bi2C4__p!sP%C!#5A-Q1af3Q1cf!#=Z$S5P!#7o&f1f3!#?'%cQ1df4O2S5QQ1cf4f3!#@6/f3O2Q1cf3!#>E%!#7]-!#6d,@!s+$A!s+$B!s+$Cf0!#77&!#Kt/DO2O1S5RO2Q3HftO1Q5RQ3Hf[O1f@f5fdO7i2D7__arith!v'$Di2E7__sat12!s7$Ei2F!s7&3!s7$Fi2G7heq_spv!s7$Gi2H5ATOPR!s5$Hi2I1H!v@$If0!#@1$4S!#AR/o!#AR?!#AU,V!#AU,V!#T-8p!sr9!sm0W!sm-W!sm+!$-N1X!sK-X!t:9s!t::!#Bm+4ZQ4_Q4^Q4aQ4cQ4gQ4hQ12Q!#8S%!#8O&!#7M%1O2S5SQ!#6w%!#39;J!}n,JO8Q5KQ5O!{A%!{5%!{+%!z|%!zI%Q3LQ1cf0!#D~&5T!y{,!tC$UQ5P!#=Q/@f0Q!#XT$f6O!xh%D!xn%!xc%!xX%!xO'J2H0!t>$J!xV&1f0O2n20010!s#$12!s/&!xv,!sD-211000!s'$Q4RQ45Q!$L122>!#X`$D!wC%!#gT$11fsO2S5V!#gT'j!s\&+02?!s\+S5Wp+01U!#ga%DQ5W!sd&rO2S5XO3!t@$2!%@5$p+02@!sg$!t@%!v]+hf0!%@>%S5Yi2K3msk!tE$Kp+01^!t=$!#K|$!z',!tR&Q1h!s0$!%@~&!t=&!#M/+@O2S5Z!s;$CQ1!zH$yp+02Bp+02AO2O3i2L1z!t=$Lg01mS!sg&+02A!sg+[Q5Zp+01JO4Q4\Q1<!#N@%5Z!u+%\g01moQ5Z!z_C!#E#%jQ1;O1S5]O2Q!#Dy'!s4$!#Dy%iQ1k!s7$S5^!#4M0!#DD%!#Dl$5]!#Dl+!#Df$!#Dc/!sb012<!#6E/!#Be0Q4{Q4w!#B,%S5_!sE4!#D4'!#D%'y!s+$zQ4uO3Q4vO3S5`!#Bp'Q!#Bk5!#Au&!#B[%!s632!s623Q52O4O4O4!}nD!#<S9<!#?WG!$&d%2S5aQ5A!#>B%4XO2!#=d5!#@eTg01oYS5b!t?,3wO2S5c!t7&2oO2O3!tG$a!#@hJ!#>{@g020<S5dQ5c!swhcQ5F!#?t+!#@hC!#@;Edg020cS5eQ!#BR+kO2S5fQ1<O3!w>+!#@S$!#7/B!#>}$!#>u$!#>m?!xB$2!|&$Uf!$~B$f2!}&'f4!#?,'5!#?,&5QQ1hf4!|V$!#>c9!#>i@4W!#3Q%Hp+02GO2S5g!#S\-!#4V+!sB$hf6p!$D1&Mp+01QO8!#8o4i2M!#>e%4!s7$Mi2N!s7&5!s7$N!#99-O2!#7D%2Q5\Q5[!#7:%D!#7O%uO2S5iQ1D!#]C9g021FS5jQ10Q11g021fS5kp,1RO1Q5LQ!s@'O2S5lg023FS5mg023cS5np+02Ag024AS5oQ1>Q11Q12f0g025iS5pp+02Dg027XS5qQ5j!$>6$O2S5rQ5rg0283Q5rO1S5sg028OS5t!sI%g028o!#P5'4S5uf1O5O2Q1di2O1xi2P1a!#v^$O!#v^&P00!#?^$dO2!u0$lg029MS5vg029kS5wQ1K!#:E%Cp+02BO2S5xO1S5y!$O/'2BO2!#;@$z!uF&5lQ5yQ5t!v?+;RS5{p,2scQ!x3$2DO3f0O4!sJ+!t/-4S5|!tu2000S5}!t'+f0!t&/=;S5~!v^$>nS60Q5L!v'%?KS61Q1U!#El%+02D!t4$O2S62!#Z]%!#5:$63g02?hS64Q!#UV,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^rO1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS65Q1U!#<O+1Q!#<J$EQ5qQ5r!s%$sQ5uf2!#;k%!#;a4!#B_$66Q1Ug02APS67g02C3S68Q68g02CPS69Q1uQ62O1O1Q67O2S6:Q6!$/-$6:O4S6;O2Q63Q6;n!#Q7'000!#9v,!#;V%!#:;$4Q!#;D0112600!sa25|!s7-100g02E9S6<!#@/%!%%w'1f0O5S6=i2Q3st3i2R2m3n20!t,'12012Q12R!#vU6!#R1$!#vU4BO!#vU%=p+02<!#vU+!$y0&p!#w[1!#vU6!$y9$S6>!$4E%!#Q\$!$8h+!$<a-2Q3HfYO!$89&12f0Q5nQ!%/-&y!x+7100!#TU&!#R^%2v!#YQ&!$+`+lO1S6?O2S6@O2S6AQ!#Rq&!t@&f!sk'LS6B!sn&!sk&6BQ4[!s6,O2Q6Ag02Fg!sG+@!#RVH6?!#RN-!t\%C!#RQ%6@!#RF=6?!#RF?!sb012<Q!#[N6!#[DO!#LJ]Q!#LE%fQ14!w=$!#L?/!#\BD!#\0$5UQ1hf1!uQ$!#\,::!#\,;M!#I~53O6!ya&XO1g02GJS6DQ6?O1O2g02Gh!x<+?!x<D!vz2!#T`%!w#,!#iTEBQ12!xq$!#k#'!v79Q6Cf0!u]:!uQ/!$FT1u!$[+$2BO1O6fW!#Lr'!uZ&!#5v$BfuO2O3S6EeQ6EQ3}!}7/!$'E;!#La&Q!#Lv/lQ5mQ!#La$BQ5of!#K32Q5vQ!#K%$62O1S6F!#Jr+C!#Jr$!#Jo+6F!#Ik'Q!#Jj0E!#Jj5!#Ia%4S6G!#Jj4!so-~fwQ!#JR&Q61Q63Q64Q65Q1Uf!#8N&HQ1UQ67Q68Q6:Q6H!#8&,I!#8&%I!#8&H!sL26G!#7m0Q6=!#7CJ!#aj$!#7C4C!#7C&>p+02=!#7C+B!#7C,<p!#7H'!#7C7A!$D_-L!x2,AQ5o!xy&!x7+S6JQ5LQ4[Q5Lf0O2S6K!#p9$!xi1Q3H!%lV$!s]&f0O3!w<$!sQ1D!sQ&\!sQ3!z5Qf1!yv3!#Og$Gp+02FO2S6LO1S6M!z,,F!z,4M!z,;H!z,6!t#&4S6N!z,Bz!z,0!#QT$6L!#QE0O!zB+Q3Hf]O1!zG&P!zG-8Q!#?`%L!#?`,QQ6P!z\%QO4S6RO2Q6OQ6R!z\?G!z\%F!z\5N!z\Sg02HKS6S!$7+%2ra!z_']O2S6Tp,2gpp,2tpp!#UE'p,2t2p,2s1!{35!%0,&!#hC%!{3,E!{3-!#@5$p+02=p,2!y7$s3p,2s8p,2s9p,3s10!s+$1p,2t3p,2t4p,2t5p,2t6OK!{g6!%0j&i2S2ZRpB112Sf1!zk3C!zk&[!{u0UQ5MO3Q!#_N&!s[+!#nc$S6V!sF&CQ12f2f1O3S6W!#:j$S6X!s>&1f0O3S6Y!sd,!#qe$6Z!sd$S6[!#>O%6[!sX&3f2O3S6\!s>%g02J=!t@%f!#oa-!zN$0000i2T1m!~>$Ti2U1n!s1$US6]!u/&6X!ul$T!s+$US6^f0!ul&E!ul&]!ul%S6_!#{B%S6`!#9F%!s9$O3S6a!}1,!#`{&!#pe$4[Q1Df0!#b<%D!sM,I!sR$O2!#BZ$!#I4&!sJ1Kp+02J!sJ,!sG&f2!$l;%N!#>X,0!$lJ&!sE$!&Oq+!#:fSvQ5wf3!#37+M!#371f3!#36:O!#365N!si%4!#33@p+01B!#365!u}%!sj&2S6b!#3E0c!#3E/d!#3E'd!#3E6b!#3E,eQ6d!#3E$eO4S6fO2Q6cQ6f!#3E>N!#3E$M!#3E4!#34BQ!#3//!~|3!x|&!~|>M!~|'!yq%!~|,L!~|-Fp+02Ep+02D!~|lK!~|+V2NN!y}$Vi2W2G!s2%Wi2X3GNY!s3$Xf1!{$6L!sm$!yV%M!{%-Q3[!{&7S6g!{,+!sI$!{-,S6hg02J]S6if!wO$N!#B:$!#<t'6if4p!zD$!#<b16if!v@$Q!#<PWQ5vf1O1!{Z53bp+02SO3f7!{Z-!{3&G!{3<Sp+02RO2S6j!{31k!{30i!{3+l!{37j!{3-mQ6l!{3%mO4S6nO2Q6kQ6n!{3?S!{3%R!{3sO!w`$!{3?!uq$o!tT%M!y9$!{6,!%-',!#5R%p!|&&!{6i!%-_&i2Y2EQ!z1$Y!#;4'6if!tS$PO2S6p!#:Z%!{:%a!sI,1f0!$5$%!zd$1!#:w$!#:t&q!s;&!#7V%!s['2f1!s[&S6r!#:n&!$L4$1!#:n$!#:k'LDS6s!#:n>pB0124!s+$P!tn&6q!uA$4!s+$Pf0f7!w/$f1!ts+!s7%!#r[%1!xo$!}c6Up+02T!}c,6gQ6h!|=;!#Yz3!{`&L!{`<Xp+02WO2S6t!{`1u!{`0n!{`+v!{`7t!{`-wQ6v!{`%wO4S6xO2Q6uQ6x!{`?X!{`%WO5!{;LT!vO$!{;?!%-A&2Rp+02!%-A+2!%-A,2Pp!|//!{8iU!$n5+12V!#7<$!#75$!y8$0!xQ3!uA%O2O1S6!#u-,S!$q]$!y$+!s>'UO2S6z!#?T?Q6z!#7M-g02N?!$UN1V!t>%{Q1dO2g02N_S6|Q!#Ax%{!#Ax%}Q1OQ6}O1O2Q!sD+!sn1W!zY%!sU$~!sU$~!#@n<!z^;M!z^<Yp!y5$2S70!z^071!z^0o!z^'72!z^670!z^,73Q7!$[i$73O4S74O2Q71Q74!z^?Y!z^%X!z^N!}n%!z^?X!z^'!#9t$!z^,W!z^-Qp!zc,!z^kV!${@0!x@3X!x@,75!$Zw/pO1Q3H!$64$!$Zz5pO!$>C+p!$>C7p+01KO!$@N;!t6'qO!%?g12ZO2O1O3fY!sK1!t[%K!t[$!#dN&p+01LO!$:'$!$8n&!sr0\!{`$76!#e3&fw!%7U&rO1f0O6i2Z1E!sB$Z!$Bb&!u]/q!u]-q!u]<LO!$C,Ir!su-r!su<M!su9!v,,sO1Q76!$y3$!t+-t!t+-t!t+<P!t+9g02O?S77!t4,v!w`4_!vl%8O3f0!s6$p+01Df6O3O2i2[1P!vg$[i2\2_!$FW$\!$A#S!sJ$1000!zI1!tW1Y!y9%g02O^!s6$Q1!&$V$LQ45Q5Lg02PAS79!#EZ'g02PaS7:!y&$f2!#E_$S7;!#=c$Q!s?%[!#>d$LQ6KQ7;!#F>+!sD%^f4!#F>%!s<$f1Q79O3i2]2Ti!va$]!#@X'!sW%]f3O2S7<!#@;$!vx%5LQ5M!s_$S7=g02Q!&{a,p+02`p!#8r&_f4f3O7!u5+S1S7>Q7:!&c6$!sR+_O2S7?O1f4O2!sD$IQ!s5'!#A],5LQ!sc/!t<+O2S7@O1f5!sc,!s5&!sc&!#l{&!$D50a!sc+A!}3+!t12+02b!sQ$O2S7B!$GS$S7CQ7:f0f6!tkGbO2S7DO1f7!tk,!s5&!#CR&7E!{$'!~:$!zR+2R!#h?$!t$/7A!u^+!v}%5O2S7F!tVE!u8$G!u8%!tV'!s5&!vC13}!xj,`!sT$!yX,!v81c!uV+H!uG%S7I!#FU/!tY:cO2S7JO1f8!tY,!s5&!v1+K!v1-4f0Q5Mf2!v+0CQ5M!t9'!v_'!u2'>Q7I!sE&!u1&!sh$O3S7L!tf>dO2S7MO1f9O2S7N!ti'!s8+O!vG0!ti-g02SNQ7I!%4j$!|,'!ti%!u?&f0Q5NO1Q7Kg02SlQ7NQ7O!#PU$r!ta'N!vW0O!s4$!$nf'!wZ$!u#2eO2S7P!#qz$!sb0!u/%!s@1cf;!#4,1fO2S7QO1!$Ry$!t1-7QO1f;!s`&g02T!'+|,p+02gp+02Zf<f;f0O7i2^2T!$A&$^!#9s$!tS/!sq2V9!sq?!sk,!#6K4!#6k$212^!s+AQ1cf4Q78!$NF$5Lg02WjS7RQ7FQ7:!#_r%wO1O1S7S!|M%T!y@%7L!xB%S7U!sa%!x4$!yH+Rf0!sg,x!sg%V!|N00124!#3k$g02XH!#{~&U!t@&!#D:-WO2S7X!#>2060!sX0x!sX1YO2!s5/Z!#>J&!$OSI!sy${!sy/!#|4-!sE%|!sE2!$Om-!sH%}!sH1!#|[=!sV%~!u:1[!#|o?!t7%7[O2S7\!#|zP!$Li?2XfS7]Q!#|I%!$I_$!tb,^O3S7_Q5FQ7_!#y<A!u&$@!wy+Q60f0!sq/`Q7`!~}$!#|O$7\O1!#yj9!#|I5Q6DQ7WO1S7ag02YI!s3$!#yh'7aQ60Q7X!wD-3!#ya%6DQ7YO1S7b!#:b,RQ5M!#:D$7O2S7c!zb/!#?D%Q61f6Q7YO2S7d!{N/Q5M!#7m'!{;&!#kc161!#Wg/h!#k3%7e!xw&1h!sF&!sU+!#Wa+!sI%S7fQ7e!sF,3f!#9}0g02Y!#lp%f0!#Wf;T!s+$U!tm&7f!wA$!#kI%f0f7!zD&y!zD/!$`LE1!$WA95`!$VV3!$VT15!$VO43Q53!$V=G!$j{E!$V%&2l!z/%g!$Sag!s|%5!{,+h!{s$!t&5!$-3E!zA$7hQ7^!$--+!$SAO!wE,1c!$le$S7i!#5x%2!$Rp$hf2!$SA$!#47,!#45-!}6%!s+$!$Rh%!#Mf3gO!#MU%~O1f<f7f=O5!}`:!$+L'!s-$I!|n1d!zr&eQ7:Q7bf6O2g02ZMQ7Yf!$gMB!$Uu%!$3$U!$2u<!$vw83O6S7jO7S7k!x;J!$0'$!$[t$E!x;1!x9F!$XH'aQ3Lf!#O3%1dQ1Uf1!w{8!wu'!$o>%!#9^%3y!$o-$}O1fX!wF&!wf<!$kZV!w0EI!vN,I!$64F3LQ5U!uM/f0f;!$5x=!ys'4O6Q7Zf0O6!s7$!y|2T!y|,Ff1O6Q7:!#yQ%_Q7SO2!#@S$lg02[:!s<'f5O3!#GV+l!#7O$!#8~$!sa%`Q7VO!|w%!sJ%c!#8o,f0Q1dfJ!sg,:Q1d!#J&$!sn&!s;+7O2Q7Uf0Q79g02[]S7mf7!#G/,79!sZ09Q5LQ5Lp-0f0g02\=S7nQ4en01124!#]`%!#8&$7g02\ZS7o!#:,$6Q7nQ77Q7nf0O2S7!$x%$Ii2_3TB!v~%_!s+/i2`2IL!s2$`O!$x'$]!ta'<Q79O3!$0Q$Q79!sE'!tS-100f0!#=T%]i2a2b!#ER$a!ul&1O2Q7mf1O1O6i2b2Hi!si$bi2c1!s1%c!#jS%!#_s$!%t]$45g02]6S7q!#MX%\p+02[O2S7rQ7q!$^;<^[S7sp,1R!|M$!%k7'7tQ5mQ1e!#HD$dO2S7uQ!sO&2oQ5v!$&Y$Q1!$w?%!$Hh%Q1p!s6$5oQ5p!#cU%R!#cU;^p+02]O2S7v!#CS0w!#cU/tO!#cU&x!#cU6v!#cU,yQ7xO2O2Q7yO4S7zO2Q7wQ7z!#cU>^O3S7{!$Jh1Q1p!wI$5S7|!#a8%!$I@1P0!yC$}!v<$O1g02`?S7~p,1Rg02adS80!#b%$g02cPS81!w\$Q7qg02e7S82!v]&1!v]21!v]2S!v]<_!u4%2S83!v]084!v]0u!v]'85!v]683O1S86!v`'87Q8!#X'$87O4S88O2Q84Q88!v`?_O3S89!v`62!v`$8:!v`<S8;O2g02faS8<g02hKS8=!v4'8;O2f0O2O2i2d1r!{b$d!v4&Q!v4<]!w-$O2S8>!v41?!v40s!v4+@!v47>!yk,8AQ8@!v1%AO4S8BO2Q8?Q8B!v1;S8C!{?%3S8DO3S8E!ta&O1Q8E!vQ%\Q7}p,1KO5!#lj%!s/0!#jtI!#l}$!#jt>\O2O2S8Fp+02Wp!#id$!#jw&!%qr,!#kf&!#sK%!#jwh!%rN$S8G!$?c%T!#3X$Q7r!#3Y&8H!#7Y$!#p/:!#3v%7tf0!#4&8!~[$S8I!|O/!s:&J!|S&!zV7!{[&KO5!zW>LO2S8M!~<&Q!~7%Q!~2'Q!~,%]Q7qQ!~$'!s|&N!t[,8K!~$0T!zr67?!zc1!$>m0v!zc+!$>m67?!zc-QQ8!$>m$8QO4S8RO2Q8OQ8!$>m?`O3S8S!v>6!t$$!v;?TO2Q8<Q8=Q8NQ8T!}^'!}Y&7{O3S8!yj$]!{\%U!t?%]Q8M!{\dZ!{a%!{\>]!{\%Vp!#}i'!{\,\!{\-V!{a-!{\k[!{\&WO8S8Xf0!#AP$!s@%!$N1=L!$1J,!{F&f0Q!zC%Y!zCKf1Q!w`,!s3&!w_6Z!w_-Z!w_+Y!w_%g02hjg02jTQ12!#:k%l7g02mZS8[Q2oO1S8\O1!sD$!%TF$B0000O5S8]i2e1cn0112e!#@z&S8^!xH+8W!$KN'!#jN%d!v2>!s_-!y%T!xj5f0!xg~!xg,!uW&K!uWG!xc4f0!xXHf1!}2&1d!xQ;_!xQ-_!xQ&f0!xP%Q8]!wi1!w,oQ1dO1O1S8`!w1~!w10Lg02oGS8a!y[9\!zg3!#<L\!#<5/!uW+!#<%~bO9!#38L1d!yTA\!#3-%1d!yU-L!yU2!#@?$cp!#@?+c!#@?&1d!yVC8bO8eQ5n!tY$!#=$,8>!#FR'!#H748J!#9`?dO2g031?Q8dO1O!w8$[f1O6Q1I!s~$S8ep+02NO6!#6ZNQ8eQ8dO2S8f!vS&S8g!vVB8M!#;9&I!vV;h!vV-h!vV'8f!vV%S8i!vY>GO8e!#A>CQ5M!#A?,8gQ8i!#<-'S8j!#<:4!s}%!|&;[Q7t!#7p4!sc/9!taE79Q!tH<S8k!#RX%1!uf$!#RT$aQ1J!#AI%P!#AI6r!#AI0l!#AI/r!#AI'm!#AI6r!#AI,nQ8!%A'$8nO4S8oO2Q8lQ8o!#I-<!~V$\O3S8q!z#$!z:%aS8r!t{%!sG&!sB%4!z1=!$7@4!sw'!#@uL!#6T$p!#@u=[O!$5I%!#6b$!#@r+Z!#;1,!#4H%+02R!#4Mk!'NC&S8seQ8sei2f2MZ!xJ$fi2g3AI!#\x$gi2h3SCZ!|2$h!#V#$OQ75O1!#J%%!#Np$!#9M$!~b&O!$La0!sN/[p!$4j&Q!$bU71e!#3p$!#Jz$t!$Lx>!wg57{p+02]!{$/WO8i2i3AV!#_X$i!$-<'8H!#\g$6]Q6^f0Q1e!#K;%u!$Y5%!#Z=$Q!s6$!%IZ+!$8f/^!#3{$v!s@$!%jX'6O!$\H$8w!'/_+5Q2z!#<B$xO2S8y!#3z%Lg033Tp!#{9/^p+02QO4Q1hQ8vQ8x!#nRC!#gQ\!#kyEB!u{$!u+$z!#fd%S8{!#mhAg035D!tAYFQ5H!#gt&6S8|!#nzB!#i'-!%\uU7^!%\u08}Q8{!%Bs&!#iCM8y!#nD%!&V9%7n!#tw%8~!$9t'f2O2S90!%Z6$!yE0!s8$hf3!w/$O!%ZH@!%Z<&uQ7MO1S91Q4<O2Q91f5f;fX!#nhB!s+$IQ86p+01m!%P{+!tX%Q86!#}o$86!tZ&!#g<%!%Ch$!$6K'92!#G:=!$FR:U!#8w6A!#8w/93!#8w/w!#8w&94!#8w6A!#8w+95Q9!$7t$95O4S96O2Q93Q96!#SB>a!$FC$`O5S97!#7{K!#]3$!#7{2!~Q$98!#5:+!#7q+!&GQ,!#Eg&!#8e%!#7qh^!#Gq135hS99!#:sJS!tq%!#:sL!#<%$!#:s39!#:g%!#8X$!ut,^!ut-!uo&+02V!utl!']T$S9:g037cS9;Q1Sg039GS9<Q38!+;y%!s/o@!s%$aQ1CQ9<f:Q22g03:NS9=!vO5f9f8!vI$!vD%!vu$O2S9>p!#>N0+02kp+02jO2O2f7f6f5f4f3f2f1!vH,!sU%g03;nO2S9!$ye'UQ1Ug03=cS9@!#9e&nO1O1S9AO2Q68!s;$8O1S9B!tP+CO2S9DO2S9E!s~+?RS9FO2S9!+#%'UQ9FQ9CO2O2S9H!wqNO!wq%!sl%j!%{f8!&'?$S9IO!%86-9JO2S9K!xR'f!&5]%3Q1ag03ACS9LQ4iQ5jQ12Q1!tg$!$xj$2!#4W+kp+01_O2S9N!u:$NQ3MO2O4Q4|Q9MO1S9O!~Z%h!$F&$ag03BeS9PQ1S!s=/Q1RQ1S!~:%QQ!+?P0!#5+%_!#i<;!x?'S9R!#5;0S!#5;-p+01B!#5>'T!#5>59R!#5>,UQ9T!#5>$UO4S9VO2Q9SQ9V!#5>>kO3S9Wf0O4O!&7A%i2j2m!&@@$jO2i2k3a7!s5%kO2i2l3a6!s5%lO2i2m3a5!s5%mO2i2n3a4!s5%nO2i2o3a3!s5%oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!s5&rO2i2s3t0!s5%sO2S9Xi2t3ms!s8%tQ9<!#9Y:!#7U+f0!#5O%tQ!~a$D!'d`/p!#:S&]p!$NH&Tfvp!#BJ/Np+02FfPfufQ!#5HHp!#Y>+!#5'dp,1F!{R$fHf!%+2$f!&mg&45g03F?S9Y!&m`3p+01VO3S9ZO2Q9YQ!&n:3f!zJ$!&m}&p+01XO3!%s$%!&n$2i2u1s!s3$uf|!$6Y%3Qp+02bQ9ZO2g03G!&k$0!s?$!ui$O5O6i2v3Ho!w|%vi2w2!s2&w!%Y|%!$SY,!%kH1p!$M9$!tY&!tu$DQ3GfvO1f`O6f!$x%%_Q9<Q9X!#7u~!#7u&;Q22Q!#7p@!#7c6lp!|v$!#7c>9?Q9EQ9GQ!#6FU!#5e3S9!'Jq%!#5c$!#5X4lp!&`L$S9\Q1UQ9\!#5X&!#5P&i!#59&!#5K'!s8,!#5A9`!#5A;!uu'S9]!#5A0^!#5A2C!#5A'_!#5A6]!#5A,`Q9!'C%$9`O4S9aO2Q9^Q9a!#5A>l!$}s$!#5<$S9b!#N#%j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!#FrRW!#Fr6H!vB1!$~^0y!v?+!$~^67H!v?-eQ9!$~^$9eO4S9fO2Q9cQ9!$~^?c!xl%b!#Cw+f2!$d#$!|d~f=!|dYnp+02m!|d~!|d2!|aAnp+01bO2S9g!|a$g!|a3k!|a4k!|aCb!|a<!ur'S9h!yE1i!|a3E!yH+j!|a7h!yH-kQ9j!yH%kO4S9lO2Q9iQ9l!yH?n!|a/!|^m!z+~>!z+<:!z+?o!ud%!z+~!z+Oop+01cO2S9m!z+$m!z+3l!z+4l!z+Cc!z+<!ur'S9n!z+1o!z+3F!z++p!z+7n!z+-qQ9p!z+%qO4S9rO2Q9oQ9r!z+?oO3S9s!z/u!#7_R[!vI<gp!$]s%9!$~_09!$~_0}!vF+!$~_69!$~_,9wQ9!$~_$9wO4S9xO2Q9uQ9!$~_?g!xs%f!#7n,6!#7nm!|_1@!|_<<!|_>31p+030!|_~!|_O!t\$1eO2S9y!|_$y!|_3n!|_4n!|_Ce!y<;!ur+S9z!y<1{!|_3H!y?+|!y?7z!y?-}Q9!++Z$9}O4S9~O2Q9{Q9~!y?>31!#7ep!ysuA!ys<=f9!ys=!uS&!ys~!ysO2p+01fO2S:0Q1UQ:0!ys3o!ys4o!ysCf!ys<!ur'S:1!ys0:2!ys3I!ys':3!ys6:1!ys,:4Q:!#P,$:4O4S:5O2Q:2Q:5!ys?2!yso!#7IL9Wp+02j!#5R,:!#5Rd!zT1C!zT<?f;!zT=4p+0!+/N$!zT~!zTL4p+01hO2S:6!zT$6!zT231!zT3!s8-!zT:h!zT<!ur'S:7!zT18!zT3K!zT+9!zT77!zT-:Q:9!zT%:O4S:;O2Q:8Q:!%q3>34!zTi!yblD!yb<@f<!yb=5!uB%2S:<O2S:=f8!yh~!yhJ5p+01iO2S:>!yh$>!yh32!yh42!yhCi!yh<!ux,!$GI0:@!yh3L!yh+A!yh7!$GL,:BQ:A!yh%BO4S:CO2Q:@Q:C!yh?5!yhg!#56Ms!#H]$!#56+>!#56[!zI1F!zI<Bf>!zI=7p+036O2O2f:!zC~!zCJ7p!'4>$S:D!zC$D!zC34!zC44!zCCk!zC<!ur'S:E!zC1F!zC3N!zC+G!zC7E!zC-HQ:G!zC%HO4S:IO2Q:FQ:!%n6>37O3S:J!zF_!yTcG!yT<Cf?!yT=8!u4%2O2f;f7!yT~!yTH8p+01lO2S:K!yT$K!yT35!yT45!yTCl!yT<!ur'S:!%m'0:M!yT3O!yT+N!yT7!%m-,:OQ:N!yT%OO4S:PO2Q:MQ:P!yT?8!#4q^!#SDRg!v-<!#8s$O2S:Q!v-1R!v-3J!v-+S!v-7Q!v--TQ:S!v-%TO4S:UO2Q:RQ:U!v-?3!#:N%!#6c,B!#6cR!|+1I!|+<EfA!|+=:p+039!|+$=f9!|+~!|+H:p!'?M$S:V!|+$V!|+37!|+47!|+Cn!x|<!ur'S:W!x|1X!x|3Q!x|+Y!x|7W!x|-ZQ:Y!x|%ZO4S:[O2Q:XQ:[!x|?:!|+Y!y@ZJ!y@<FfB!y@=;!tx%2O2f>f:f6!y@~!y@F;p+01oO2S:\!y@$!#sh238!y@4!s8$S:]!yC?o!yC<!uu'S:^!yC1_!yC3R!yC+`!yC7^!yC-aQ:`!yC%aO4S:bO2Q:_Q:b!yC?;O3S:c!yFU!#6DL:!ug$6!#4J,F!#4JI!z#1L!z#<HfD!z#==p+03<!z#$@f<f8!z#~!z#F=p!'Db%:d!z#$d!z#3:!z#4:!#4AA21!y|<!ur'S:e!y|1f!y|3T!y|+g!y|7e!y|-hQ:g!y|%hO4S:iO2Q:fQ:i!y|?=!#4AP!y/QM!y/<IfE!y/=>!tg%2O2fA!#:L%!y/~!y/C>p!'GQ$S:j!y/$j!y/3;!y/4!s8$S:k!y2?2!y2<!uu'S:l!y21m!y23U!y2+n!y27l!y2-oQ:n!y2%oO4S:pO2Q:mQ:p!y2?>!y2O!#3}Mc!|K$!#3},J!#3}@!yk1O!yk<KfG!yk=@p+03?!yk$Cf?f;f7!yk~!ykD@p!'LU%:q!yk$q!yk3=!yk4=!#3tB4!yh<!ur'S:!$^00:s!yh3W!yh+t!yh7!$^3,:uQ:t!yh%uO4S:vO2Q:sQ:v!yh?@!yhI!xvHP!xv<LfH!xv=A!tV%2O2fD!#9n'!xv~!xvAAp!'Pv%:w!xv$w!xv3>!xv4!s8$S:x!xy?5!xy<!uu'S:!%J//S:z!xy3X!xy+{!xy7y!xy-|Q:!+la$:|O4S:}O2Q:zQ:}!xy?A!xyG!#OxQ23!un<?!vY$O2S:!%T=0;0!un3V!un';1!un7~!un,;2Q;!%U{$;2O4S;3O2Q;0Q;3!un??!xF&!#5U,N!#5U7!{T1R!{T<NfJ!{T=Cp+03!+S6$FfB!#IG%!{T~!{TACp!'Up$S;4Q1UQ;4!{T3@!{T4@!#5LB7!xa<!ur'S;5!xa16!xa3Z!xa+7!xa6;5!xa-8Q;!%i+$;8O4S;9O2Q;6Q;9!xa?CO3S;:!{T?!xh?S!xh<OfK!xh=D!tH%2O2fG!#;8,!xh~!xh?Dp!'Z{%;;!xh$;!xh3A!xh4!s8$S;<!xk?8!xk<!uu'S;=!xk1>!xk3[!xk+?!xk7=!xk-@Q;!'XE$;@O4S;AO2Q;>Q;A!xk?D!#5>>!#56L;:!{4%!#3<+R!#3<-!yI1U!yI<QfM!yI=Fp+03E!yI$IfE!#HJ'!yI~!yI?Fp!'^L$S;B!yI$B!yI3C!yI4C!#33B:!yF<!ur'S;C!yF1D!yF3!&Rx';E!yF7C!yF-FQ;!vm$Q;FO4S;GO2Q;DQ;G!yF?F!yF9!xT6V!xT<RfN!xT=G!t4%2O2fJ!#8c-!xT~!xT>Gp!'bk$S;H!xT$H!xT3D!xT4!s8$S;I!xW?;!xW<!uu'S;J!xW1K!xW3^!xW+L!xW7J!xW-MQ;L!xW%MO4S;NO2Q;KQ;N!xW?GO3S;O!xZ5!~rNO!uB%!~r,V!~r%!y;-X!y;<TfP!y;=Ip+03H!y;$LfH!#GP+!y;~!y;>Ip+02=O2S;P!y;$P!y;3F!y;4F!~iC=!y8<!ur'S;!#mS0;!#mS3`!y8+!#mS6;!#mS,;TQ;!#mS$;TO4S;UO2Q;RQ;!#mS?I!~i1!xC,Y!xC<UfQ!xC=!uT%!xC$M!#80-!xCu1!xCFJp!'Io$S;V!xC$!#lr3G!%$o$!xC-!s8+!$ig$!w[$W!xM9>!xM<!u|'S;X!xM1Y!xM3a!xM+Z!xM7X!xM-[Q;!,$h$;[O4S;\O2Q;YQ;\!xM?JO3f1!xM'!#LXR?!uV<K!t&%2S;!$]|0;!$]|3b!uV+!$]|6;!$]|,;`Q;!$]|$;`O4S;aO2Q;^Q;!$]|>3K!x5%J!#4N,Z!&?d&9<f[!{'<WfS!{'=L!t%%2O2fOfK!#FZ+!{'u3!{''45Q9<!t|<XfT!t|=M!u%$!t|$P!#6H-!t|u!'}%$Q9<!}&?Np!'AD%;b!}&$b!}&3Kf5O3S;c!},0!s;$!},,5O2S;d!},9!&ao;!tI$3MO2S;!#ih0;!#ih3e!zU+!#ih6;!#ih,;hQ;!#ih$;hO4S;iO2Q;fQ;!#ih?NO3f5!},%S;j!}0UC!uY<O!t,%2S;k!uY1l!uY3f!uY+!%>Z6;k!uY-nQ;!%>Z$;nO4S;oO2Q;lQ;o!uY?!x;&NO5S;p!}3+1!+@`&pB012t!y>?Mp!'YJ$S;q!y>$!#b}3Jf4!#7B1!s8+!y;%4O2S;r!y;9A!v`<!|='S;s!v`1t!v`3!&h/';u!v`7s!v`-vQ;u!v`%vO4S;wO2Q;tQ;w!v`?MO3f4!#7B'1aQ;cQ;!#By;!w',!#3+;ZfV!#3+<!yO'O2fRfN!#He+!#3+t6!#5&$8f0!xj<Pp!'i|$S;x!xj$x!xj3Mf7!xj2Nf8!xj/8O2S;y!xj9E!xj<Q!tK$O2S;!$W20;!$W23h!xj+!$W26;!$W2,;}Q;!$W2$;}O4S;~O2Q;{Q;!$W2?QO3f8!xj%!u\0Of9!u\/9O2S<0!u\9F!u\<R!t0%2S<1!u\0<!$Rs3!&hD'<!$Rs6<!$Rs,<4Q<!$Rs$<4O4S<5O2Q<2Q<!$Rs?RO3f9O4!#5VT!&jm;3!vD$RO2S<6!uR17!uR3j!uR+8!uR76!uR-9Q<!&FR$<9O4S<:O2Q<7Q<:!uR?!&jp$3R!%8>0!}N8^fZ!}N=!uG'O2fV!}P/!}Nu:!}N-!z-'Qf;!z-/<O2S<;!z-9I!wZ<Up+03TO2S<<!wZ1=!wZ3l!wZ+>!wZ7<!wZ-?Q<>!wZ%?O4S<@O2Q<=Q<@!wZ?UO3f<!z-$!uH+=O2S<A!uH9J!uH<V!st%2S<B!uH1C!uH3m!uH+D!uH7B!uH-EQ<D!uH%EO4S<FO2Q<CQ<F!uH?VO3f=O4!|NSK!uP<W!s|%2S<G!uP1H!uP3!&k^'<I!uP7G!uP-JQ<I!uP%JO4S<KO2Q<HQ<K!uP?W!|N%V!|NFbf^!|N=!uG'O2fZ!|P/!|Nu>!|N,1T!yh9!&h;;3Yp+03XO2S<!$F|0<!$F|220!w>+!$F|6<!$F|,<OQ<!$F|$<OO4S<PO2Q<MQ<!$F|?YO3f@O4!u#&N!u#<Z!sS%2S<!#WH0<!#WH221!u#+!#WH6<!#WH,<TQ<!#WH$<TO4S<UO2Q<RQ<!#WH?ZO3S<VQ10g03I[S<Wp!%6>-3[f0p+03Og03KO!sA%+03[p+02O!uS<[!t#%2S<!#TN0<!#TN222!uS+!#TN6<!#TN,<[Q<!#TN$<[O4S<\O2Q<YQ<!#TN;S<]g03MEQ<]O!+`G$!&dh$!+eO7p+02Q!'E|$3]!+pP,!&e@%!&h5$;!&92%!sh<S!sh&_!+f<<3c!%9:&!+e:&p!+NP$S<^p+025!+f80<^Q!+mn$!+ZK1p!#w+%<_!t,/!+Zh&!su$!u6$!+yV0+03cf6!%]k&3!-`K&f!+dM/<_!ts$!tA88O2Q3gO3Q!+dADp+02:!+dD4!ur$7!sx,9O2Q<`!+dB+!s:$f!+\q%!s5%:f7O!+dH'p+02;f8!#U%$39f!+{<$!u]4ff9!u]0!+b_+p+02<!+bb6p!#c#$!+be1!}4$FQ11f:O2S<a!vs8hf;!t<-i2x3Hg!+_Z$xi2y2Hh!s2$y!tU$1!tG8<O2S<bQ<b!tJ-!t_%!tM'9!&RI'!sB'>O!%@60G!yp+0!sH&WO1!#H;$6!s{0WO1Q!u@$!st/XO!+,N5!te$!zp,!%AC+3gO2S<dp+02L!t++<d!tS$!s4&!sQ+hO2S<e!t$&!uE'>O2S<f!vl8l!-ee$!za7DQ<eQ<c!t25iO2!t#&=O2S<!za'D!~S$D!%s#&1!zW&3k!zW2P!zW/!sx%jO2Q<f!zW'!s:&f>!tI&!s5$kf?!zW'!s7%lf@!'+C&fA!t@$!uS4ofB!zW3P!wN$!sg$m!&~s43nO!'?F&!ss340!,+[/!z/'z2g!%FU$z!sq3mO2S<hQ<hO3!&NT~!&NT58}Q7j!&SK,8|!&MYR8wf1O2Q8~!%bG8h!v4,4p+04!+bP$<i!%hf$<ip+01E!&MTB!tB$xfAf1f5O7!vP$!&yL${2H!%sU${!sI$J!&G;'!+7o&0!x:&In2002!yp%00010!|c0!zV$!y&5kf>!{W4!}$%Q<cO1f0!'F5$Q<gO2!tF&I!s+$x!s+'0!s+'yf9f1f5f6O8p+02<!&Mb'!u/W!#:^7!u99bf5!u9;3!u9,!#9$&!u>3y!u8/!zy%!s+$1O6O6Q!-s7/0!%oI+!%tK'3[!&O$$!#I<Jf2p+03\!#GAEhfd!#GA098f`f\fXfT!#g3$!#G,t!'Oi&!uw$Lg03OBS<jQ9Jf!}y$[fCfgfcf_f[fWfS!#j_$p+03Qg03QI!w^&9JQ1!-g2-!s/$!%]U1<k!#4z%!sU$9J!&Op$!s4$O2O3f!&xv$DQ1E!vL$p!%_v%<lQ!%R{53\!%R{/3OQ1E!#G&%P!#DU;\!x&&S<mO!#C?/n!#DU23O!#DU&o!#DU6m!#DU,pQ<!,QH$<pO4S<qO2Q<nQ<q!#DU<r!u6%3!uX&g03Qc!u/%!sA&!s?%4!#;-'1Ef1!sS&!uw,[O2O3ep+03Nf2f3g03SYS<sQ1S!#`28\p!'@k%<tQ1UQ<t!#`2-S<up+03YfCQ!-w'&!xR$O!t9$Hf;f7g03UHS<v!#M6$<uQ1]g03W=g03W!sY1!x\%wg03YD!|/0!wI'Yp!'3p&!#g?$p+022O8Q1!',d&<t!%rh+!ty$1jQ19O1S<xO2S<y!-6d8<y!-2g-<!$JH$!z/%2vQ<tQ<xO!-/j$O!#{c+!&^`$!v@$]p!'JD$S<z!tM0z!s_$S<{!tE:{!tE0z!tE2z!tE1!wZ%g03[>S<|!wn/f1f0O4S<}!x-9!''b$O2S<~!td$~!x-/O!+:C%!+e\-=!%uy%i2|2h!',:$|i2}2l!-'i$}f0!ut0_p!'>G%!uq/~!uq%=1!uq9=1!uq0~!uq2~!uq3!s~'!t@%ap!'?I%=2!t5&3!t5:3!t5/=2!t51!sd&!t5&!vR&!vy%!vj;d!#EW$2S=4Q1UQ=4!vj2=!%yT-|!vM0!u3'!}h$WO2S=5!tM%!->7:=4!sF&!u8-4!u824!u8Tgp!&]X%=6!t3$6!u82!'$K$!s^5!&7'&S=7!s^$7!s^'!zD+2f1O4S=8O3!tQ&=8!#3%$=9Q1cf!u_0S=:!#}2%!t74ip!&BC$S=;!t7$;!t743f2O4S=!,3X%!sh5jp!&Z`%==!sh$=!sh&S=>!sW%f1!ss,6f5O4S=?!{o%6!ts/!&#V%=@!ty+=>!s_,4f3O4S=A!tT;kp!%}p%=B!tT$B!u>45f4O4S=C!#Iy$9MQ12!sn$!%q=%Q12f0f0i2~1p!'Sb%~0!'Sb%L12!'%2$7S=D!tH3lp!'5=%=E!tH$E!tH$S=FO4Q=?!#JG'2Q=Ff5!tK@1!tF?G!tF3mp!'3}%=H!tF$H!uh47f6O4S=If!&{n+=H!#r@$C!sn,np!'3m$f8!#K{'!sA'op!'3U$f9!&j<'!s?$40p!'2-%=J!s;$!sZ%!}&&41p!'0K$!t_$f:O3S=K!'0/$!zR0L!#D=,L!sj,=J!s^%9!t]$=K!tG'!t+'2p!%Qu$!sL$!s@$cf!-M`/!sw%S=M!':/1!s`$41O2O1S=NQ12Q5!'Dk&5nf1!'-8$p+02KO1!~}%d!ze$!tI,5p+02iO2S=O!xS&P!{$212Si304MSKRpB113!uT%K!#:a+=NO2Q1hQ=N!-qt'!tP&!tv,3!t{$O2O!tb-J!tb/!wQ/4p+02hO2S=Q!wQ&!|'/=OQ=PO4S=R!y,,0f>O4S=S!uS26p!%x<%=T!uS&U!uS4Zi313l!%p+$31!t;4Q!x-$Q!zG3Q=Qf=O4!u/+=P!tx7TQ=U!s[0Tf0!s[$!ts/7p!%kn$!xk%!tm623hi!tm%!t0'=RQ=R!#R7C!tC&!+%k3!'$E,!+rZ'=V!&9O`!&y/&!&9R$<x!+Ur&7h!'#:P!sn1!w;$3S=W!sq0!'#CH!ut&!w0$f0!ta$!&z7'Uf1!x~&Xf2O!&z44A!}4/!wm&;p+02oO2fG!#SaGZf>f4!':?'Zf>f5f:!s4&S!x;$0!#3|&3!,Hk$p+01[O8f;f0O6i332H2pB213!#K1${f:!#R?<!#RIC~!#RI+9M!#:a%0Q=C!#:R$5!#:R4!sd$~Q=AO1S=Y!#R2$9MQ=C!#3q$Z!#R0&!'PM'!#=G%<Q9OO3Q7n!'<B$!s~-f!+;g+!'Lp,S=[n!+ft3!sI,!{\%!s+$!uG%\i342BC!s8$4!'My'1!sf&!'My1i352B!s2$35!sR?212IS=\!'2EQ5_!'22;!|q&2f2!+|>,!|}-!|za!'13$7O2S=]!|#$]Q!'0Q$!':G+[O1S=!-nR$!'2MfEQ5AQ=]O!'2=RA!'2=+!tj&\!tb-!'2E]2Q60f1Q!uY$!s7$!&BN%c!'2G'!,ca$!&BM8!'2B'!/Hl$4]!zf,p,2LOp,3CLO!&BTBQ!,3/0]O2eS=_O6O:g03[US=`Q1SQ!#R<'!/J$&p+03Gf;f7Q!#R/+!sB%60Q1]!s1$O2S=aQ!zPK!#8/2!#7rbE!#6l/S=b!x_+=b!#6zQf0f1O2S=c!wj%2O2S=d!#6m6!ux%!wM-!wH$!#6gAS=e!w5&]HS=f!#UG%Q!/MY$!w='+03Fg03_FS=g!sH,!w^,!#V_%aLS=!vo%aQ1cQ<z!'?s$hf0Q!#T7$3M!#Ti$S=iQ!/Nx4!#L$$j!uQ-OQ4eQ12Q=ig03ag!sW5p!'k{&!&4[$!#A8-3^!sC$!#D:%aQ7i!':b'!%cK$S=!,[A$B!'IEF!y<\!#iV8=b!&N=AhQ5dQ=W!~D'7S=l!yX,l!yXQaQ=c!+E#$=!-7l'=d!v+%=XO!#=S9f6Q=5f5!'8PC6og03chS=m!#~H0^!wb'3RO5O6O8i362HxpB0136!to$OQ7oO4g03eWS=n!yg%O2eO8O7OG!x3&!#a&&Q!t,3!s?%p+03PO5O6i373TR!tb$37i383st!s3%8!$0{L<V!{5$!#ffEefa!$/%<!$'1&O2f]fYfUfQ!$Y2$!#fzt!+@N&ei393MR5!vz$9i3:3MI!s3%:!#=I11!#=u4;2WM!sR$;!sRE<2MU!sR$<!sRCf\!#BH$!,$E-1!s~<=2m!t~%=!s~7!&jU$!sR%!s+$k!sLHl!sLHm!sLHn!sLHo!sLHp!sLCi3>4a1'!#Ku$>!szHr!sLHs!sLHtQ9<Q!&P2~!&P2-9[O3Q!&:,t!s-&tf0!'yYTV!#n?57!$>w0=!&+l/!'[y$kO2S=!&+i67!$>t,=qQ=!&+i$=qO4S=rO2Q=oQ=!&+i?bO3p+02a!$^T,!$TG,112teO6O9Q!&j],!&{^$1iO6i3?3SCYpB213?pB212i!s+$!xZ%iQ!&ft'!'Bz$5Q7qQ8>!'AM<!&p+-!'A+T89Q!'>r@=sQ!'3\L!'>^=8SQ!'<I>=t!'1['!sm&=t!'#S6=up!'#S'=u!wU%]Q=sp!'1_B!'+='T!'[<%!'HQ$8!+'_$4Q8kQ8t!#a;$JQ8Dp!#fU$Q!&qC$QQ!';l%!s=%!&qCP!sr&!tY-GO8S=veQ=v!,r~$i!&tf0!#RW'!y/%ai3@4SCNZpB013@f!'g<&12u01!v`%71112Ui3A3s!,?e$3!#J~$V!s+$W!s+$Xf8f0!%xz$O9!t#$!zB$2I!uA;!+Eh>MO!+<p5!$16$6!w[%RO3!#c\$w!sO-!~,$!$S_;!+1d%O2S=!'fr0=y!~<0!$V:'=z!~<6=x!~<-{Q=!#sF$={O4S=|O2Q=yQ=|!~<?R!~<%QO4S=!%:]2!+<}a!+G`$p,!&ve<Q!{W$!+C0'!&b|+P!uL$!&b|$!vK$!+Kw$!#@R+!#@FM!&b|6OQ2<O7S=~O8!zS%!+Oi&6p!#48$1C!xL$!ts%3S>!$#E$!#Ig$!$4d+6y!+:J-!sh&!+DP%VO2!sq%7!/v7$!+F#$!+5|?!+Bs$!&T/&R!+5m9TO2S>1!+5m@>1!+ND/!th'p!'/{&U!tk'!'TO$!s@%V!u,&S>!'vA/79!'g7&f0Q5MQ3!'tH&>!'t,+!th%W!s'$!'fK&!s>,!t#&3!tV0!sS&!'f}-Q6s!tV/Q4[!sg'O2!'X|$=!u#&!'qY$!'VP%Q4eQ7n!'VK6Q7oQ79!'VF'!'V<%!~m'0!s+'!#3?07f0!%w2%1O:!s:$IQ1OQ>0O1S>3eQ>3f5f7!$4S%3b!#LA$Hp!&x|'!#o1$`!{K+T!s<%8p+02H!#6r$aQ1b!sA$f8!#L~$!$#2+!&}$&!sA$S>4O1S>5!#kc$>5!/em9!sL%!&s%%>6!/_#0>4O!/Y40!s7%!-}i+!t6$7!+5>'!#oW$s!sM&sQ!sA4u!sA&u!sA5w!sA&w!sA+!#qm+!uc'y!tD+!$&$&!s$,!v8,Uf9!v8;!sA$S>8O1S>9!uj&9!v8;!sL$:!sL&:!v828!v838!v81!t6$;!v858!v8&;!v858!v8&;!v858!v8&;!v84!uc&y!tD+!v83!#DrM!#:<%<a!}&&f:!#P_0!#7X?!#:1$!#7X>UO!#7X%!+=A$!#7X+T!#7X,!#8G%+02L!#7XkS!$X~,!y8$Wf;!y8;Xf<O2S><O1S>=!xj&=!y8;!sL$!-$6%>>!y82<!y83<!y81!t6$?!y85!-dA%!sA4u!sA&u!sA5w!sA&w!sA+!y8-!uH$!y8+<!y86!v#8Yf=O2S>@O1S>A!uY&A!v#;!sL$B!sL&B!v#2@!v#3@!v#1!t6$C!v#5@!v#&C!v#5@!v#&C!v#5@!v#&C!v#4!uH$!v#+=O!/vkI!|7>fp+02ZO3f>!|7N!'Ga%!|7>YO2S>D!|:%!'87$!|:,X!|:-!}%&!|`$!|:kW!|:-!y&4[!07e%>E!xY&E!y#:!sU%\f@O2S>FO1S>!/}C%>G!y32!/|u2>!/|u1!sh$H!y35!/|u%!sA4u!sA&u!sA5w!sA&w!sA+!y3-!tz$!y3+@!y34!uW8]fAO2S>IO1S>!/{F%>J!uW2I!uW3I!uW1!sh$K!uW5I!uW&K!uW5I!uW&K!uW5I!uW&K!uW4!tz$!uW+AO!/x;G!{b=!#L1$B!zc%^O3fB!#PQ1f0!vO6_f!#y8$>!-,d%>!/~=1!sL%`fDO2S>M!vX3M!vX1!sK$N!vX5M!vX&N!vX5M!vX&N!vX5M!vX&N!vX4!t]$!vX+D!vX2!u//afEO2S>O!u/3!s7$r!tv3!s<$t!tq3!s<$v!tl3!s<$x!tg2!t=$Q!09Q-!x6[F!#ZM'fF!#4yM!'rH$!#4y>aO!#>2%!&|_$!#4v+`!#4v,!&|g-!#4vj_!#4v,!we'cf!+u4%!wb-!s@%dfHO2S>P!yw1!s:$Q!yw5P!yw&Q!yw5P!yw&Q!yw5P!yw&Q!yw4!tL$!yw+H!yw/!tz6efIO2S>RO1Q!06k3!s<%!06c2!s<%!06[2!s<%D!tZ2!t+$Q!06J+!yh[J!xe%fO3fJ!yhN!+Lj$!yh?e!yh'!'?`$!yh,d!yh-!zW&!'=+%!yhic!yh-!wX1gf!+s/%!yQ,!s7$!wc2!sS%hfLO2S>SO!+TJ-!s:%!01K4!sM%uQ!sA4w!sA&w!sA+!x2-!t1$!yf+LO!/ym:p+02ifMO2S>UO1Q!05M3!s<%!05E2!s<%P!tB2!sn$Q!054&!yL[N!xI%jO3fN!yLNf!y/$!yL?i!yL'd!x9&!yL'h!yL-!z;&!yr$!yLkg!yL1!w@-kfO!yL%!xt,O!yL4!$al%2lfPO2S>!03;%!sV'!s:$W!y15!03D%!sA'!wm-!sn$!y1+PO!/{%8p+02mfQO2S>XO1Q!04M3!s<%Y!t&2!sX$Q!04<$!xo[R!wl%nO3fR!xoNj!xR$!xo?m!xo'h!w\&!xo'l!xo-!y^&!y=$!xokk!xo4!w$'of!/#?%!x?,S!xo4w!sS%30!04:&!/y#+!/#W%!wJ/!sM%!xN+TO!/|B6p+031fU!su$!03b/!s?+Q2`!'Y[N!x11V!w-$32O3fV!x1N!'%S$!x1>3!-Zh&!'3a%!x1+3!'rb-!xx&!xW$!x1ko!x14!ve'3fW!w\3W!w\64fX!w\-XO!+Ma+:<Q1!|;\!'x4$36O3fZO5S>Y!w3K!&n+%!w3-98!vg$!ud&!vw'4!vw-!wf&!wE$!vwj33!$l0/Q!'QXK!u}1Y!u}%5O3fY!z/M!&wu%!uz-:=p!'%m'!uz,3!uz-m!z<,!uzl2!#me$>ZQ9;Q1S!$$MN!$#x05!uhD!&^5$p!|q6+03;!02C%!&DF&!&U/'!yA'!ue\!t3$<kO2S>[!$1w'!%i@@9DQ1UQ9DQ9BO2S>\O4S>]!$`[$>^p!&KO-!&K@;!y90!$#;$3;!%yU=!$'#=S>_!s1$!'KE>!}3,!'KE,>Zg03gR!sW0!&iz&!t_$4p!-hF&L!w~%!w<&!+i`$[p,2SCfep+01Kff!{,I!{&,!zpfp!'KP'Yf]fXfRfMp+02bO^Q9<Q>_!ziZ6!ziD!&_J$!zi:<f`!zi34!zn-!zi]!z^4S>`!za+!z7%9!%pK39!%pK=!zC0`!zC%<O3S>a!zF,S>b!zIK!#8wZ\!tH%8O3f!$&=,!'ClK!x'18!x'D!&[I$!x':>fb!x'36p!&rw'!x'o!x$2!&JX'!&JI;!vR0b!vR%>!#39P!viQ9!viD!&Xo$!vi:?!0?4%5!vi,7!vn-!vi}<!{k4<!{kK!+,N$3?!vuO!{]M>af`!{G-!';EA!wS1;!wSD!&VF$!wS:Afe!wS$7!wS,9p!#4x-!wS{!&F3'!&E|;!wG0e!wG%A!wGI!vXH<!vXD!&Sl$!vX:Bff!vX$!&J:&!#3H+!v]$!vX}?!{,4?!{,Kf!vd%B!vdG!#7\Zd!t2%@O3fd!{;-!'5-8!wX1>!wXD!&Q\$!wX:D!0C6%!&F>&!{]$!#4<-!wX{!&@#'!&?p;!v@0!+6K$3DO3S>c!wO?!vJ??!vJD!&O,$!vJ:E!0El$!&Cx'!#3-+!vO$!vJ}B!z|4B!z|Ki!vV%E!z|?!#6sMcfh!z^-!'-V/!w11A!w1D!&Je$!w1:Gf!'d}$!&A`&!&Px'!w;%!w1}!&;]'!&;N;!v}0k!v}%G!&?CKB!v6D!&H0$!v6:H!0IA%!&?B&!~=,!v;$!v6}E!zA4E!zAKl!vB%HO3S>d!&=-^>df!$KD,!&~/&!v{-D!v{D!&Ee$!v{:Jf!'[F$!&=&&!z^$!~s/!v{{G!v{4G!v{Kn!v{%J!&:q:E!v1D!&C?$!v1:Kfo!v1$!&:p&!}n,!v6$!v1h1!v17H!&:C3!s8+!&:95!v10!,__$3K!&8UY!sr0p!sr%LO3fp!z9-!&wv%!w$$G!w$D!&A/$!w$:Mfq!w$$!&6m&!z^$!~e/!w$f!&6p4!t~@J!u'%!t~9Nfr!t~$!&6o&!|c,!u'$!t~h!&6r2!y%%Lf5O3S>e!y+0L!&6B&!&685!x8&5Vp!&1r$!&4M'>f!y$]t!y$%PO3ftO5S>g!y'+!&2f8!u2%K!&263!s8+!&2+5!u/'Xp!&6V%!&0A/>eQ>f!#]3;g!#dDK!&>0$!xU:P!0TH%!&0@&!{$$!#34-!xUf!&0C0!vG%N!&/k3O!&/k&!&/a5!w`0v!w`%R!&,}9P!&,}&!&,s5!sn0w!sn%S!&+7U!sn0x!sn%TO3fx!#h{MP!uk$!w]:Tfx!w]$!&&O&!x5,!}n$!w]h!&&R6R!&&R&!&&H5!uk&!&#g$V!&$]-!&$S5!v@0{!v@%W!%~oS!tA'!|/$XO3f|!w#NT!xL$!w#:Xf|!w#$!%}$&!wW,+03N!w#i!%}'@!v@0~!v@%Z!%{G%!%y?3!v%,]!s6$O3S>hp!%yR%iJ!sT%!sO$3]!,1'$!%a-,Q>h!%a/51AO2!#tX\p!0D6$S>ip+03]O3!s7%!wdM!&#[$!wd-98!%_x-U!x00!wSfC!wS&pB012LQ<jQ<k!vt,ap!%]]$S>j!v9$!y$%!z5$W!&'>&!t`-!&:#'g03kC!#xg%<kQ!%aM,<k!%aM-<kO2O3S>k!%aP'5L!s+$!$~G+cO2S>lQ3aQ<!'}@00Q!%aj,>i!%a`&Q!,P,1!sz'!sK$!%bW%]!t#&!sv2!sk+4!$\f&aO2Q>lg03k!sY&1O6Q1EQ>j!sh&g03l?p!%`_'Q3a!s?%4O6fxf1f2Q!%`=$!#8+$YfB!%_b8:f6!%4T'>^Q1]Q<w!#s#%!%Uz'>^!%UJ->]Q=8O3Q=9Q!%TO,>]Q!%Ss,>]Q!%Rp,>]Q!%Ra,>]Q!%R,0=D!s:$!%Q'->\!%Q'0=G!sI$!%Oz-9D!%Oz,9D!%On/9D!%Ob,9D!uF$!s~':O3S>mQ!%O-7>\!%N~%>m!sc&>\Q!%NP33!|p$h!$GK$nQ!%NP<B!%NP1>\!%PY/>!%^i$Sp!%N17>!1Y^%>n!%N1;3j!t\$O2O!tC-A!%N14!ux+!wD&SO3Q!tK&!$q=$1!sC,!#xm,!%Ll/>\!sj0!sM/!%L^$!sw0!sP->]!%wEF!-um+!-~:5!/B&$3n>S>p!s1&g!tJ$BO2S>q!-}|,>rO!,NJ;!%5d[!%<9@!-}%$VO2!%Lz0!,HD94O6!/=u\<Q8{!%M}Q!s+/!%Di'!+O;45!s+1!s>+!-JJ$!s$<S>sO2S>t!t&&9A!#6R$ug03oPS>v!tE,!wq%wQ5EO3O3Q>w!%PJ1!%DWOCi3B4__p2!z&$B!yU0!|N%4Vf1!-|0&af4!%9U$!+^X%!%TG%!s%$>s!u'$S>xQ68Q9B!07:%9BO2f!05H'!%E39C!}n$Bf!%i_%!#7=%Q4Y!%EA/scf4p,2SC!%O?%!%:H<>o!$tY$!%PeH3gp!%7s%!/}^$R!%Pe&p!%P_f1!%P_0=YQ!%Ov5=[n21!%O>GS>yQ!%G^$Q!%GY$!#:3'!%GY0!#:'0!sB%=aQ>yQ!%D5$Q!%D08Bp+03FQ!%D'/!t0+!s{$!%C~-9D!%C~+>!,<T$>zQ!%C_7>zg0403p,!%C_2!%BnI!/3n9>p!s+$qQ4{!#4g%!#4d'!sX2tQ!#5$5!#5&~!#5&$b!tn$uQ!}x%>wQ7hO3O3S>{!+k=/!,[CL>{!~Q$!%D^'!#5XZ!,WFD!#7$,!%F@D!+p&'!/LDa>t!v6[t!#7=9!#71&3v!#6r4|!%Sg-!#68KQ!#5v-1UQ!#5I'1!{i%}f!%L|->}Q9B!#XH+90!%H^$!#6A&!sk$>s!/3i%f2!#6J%!ti$2!#66<f0!#5h$6f5!#5j$4!#5jA!}h&@!%`e$h!+Xl$9@!t7+eO!%Bw$!%I$-Q!%H{$>^!%H{61AO2fWO6i3C3TRNpB213!%\Y$9p!%Eh0!#4z$!%D<3p!%Eb0!sL?!%E\'1!sL:fH!%E\;0!sx8!%EV20!%D<G0!%D<G0!%D<G!sL8!%D430!%C@g!$Aq2>`O3Q!$7/L!s-&!%BCR!#U\/[!#U\$7O3f!,+o,!%@nB34!s]$2>O6i3D6ECONCn!vG$Di3E3_H!zs%E!y\Ci3F3_H4!sS$F!sSEG3_H3!sS$G!sSEH3_H!#=4$H!sSEI3_H1!sS$I!%Hr6!sS1J3_!/O>$3J!sSC!s+$\!syEK3MS!v_%K!sS?212Pi3L3GMn!~7$Li3M2NE!s2$M!xq;!%=o=79O1Q=wQ!%;?R!%9,,!%@Z9!%?S$a!tbV5w!zY&3O2S>~!#[B'2NO2!#Oo$!%?o2>~p!-^=%3O!-Ua3!&xJ;!-J&%O2S?!-EG0?!-EG0!&zz'?!-EG6?!-EG,?3Q?!#9G$?3O4S?4O2Q?1Q?!-EG?!&qX$2N!-Uar!-To%!#bi5!$\{&!0c<&!%?A%!$\{+!0c<,!-n/%p+02E!#^S]!$Wp0!0cp&!yX%!%9r/!s+$0!%L/$!%>S&!wt%!s'$I!$X6$!%=o&!%>Z,!s9%!%>R@!sK+!%>W,77!zaZ!sr'!z\'L!z\2p!%2`'!zR5!&|<;!sX'2S?!'Qw0?!'Qw/fc!zR+!'Qt6?!'Qt,?8Q?!'Qt$?8O4S?9O2Q?6Q?!'Qt>2M!zR%L!zRs!%FB'!zR<L!zR'!z6%!zR,K!zR-!-e=%+02C!zRlJ!#jW+!#b~$!y;'2O!&-9&!zg0!&VO&!%NP%P01!&^A%p+029!%f3%Xi3N2o0pB213!--s$Sp!#Pr+SQ!%D<%U!%H@%!#F='!s=%V!s=&OQ6W!&Mz&S?:!s7$YO!%FR'Z!-E#$?;!%Dq%?;!sH$\!sY'g042!%y\%!-qY93O1ypB013O!tf$O!tX&?:pB1!s;$112OQ6`!s~$aO1!#^o%5gQ!#l:M!xn,O5S?<!yJL!-jr'!#k{+p!-w{'!y6,G!y6-!-wl$p+02?!y6lF!#l:0!$a[Jp!-t@+!$hSL!{A+!|515g!|%%!/d+$!uq,F!uq-!ul&+02>!uqlE!uq$S?=!$aRP!#FS$4!~s^!#5f,O2!$L?$!|s%!~_i!#q`+p!~_,!#\F$!$_m>?>!s1$!$_m>!{E,!$_m,?=g042U!sW0!y4'!uG$Gf{f^!vG%!#<b&6p+01nf8f]f9f7!yDIp!y9+p!y#ep!$_a'!w?$5OZQ9<Q?>!xpN!$g8C!-w%=!-yt,!xp1!-vmh!xp1!-vm$S??!xsC!#5JO!/#'%!$^-P!vX%7!vXD!%[|$!vX:!%Kg$!vX3!#4<$!vb%!vXkM!|JB!uaE!$`]C!%Md+!ua7!%Dm$!ua$4!ua,I!uf-!uakN!ua@!y0P!#KF%!$[oG!vD%:!vDD!-xO<!-{B,O2!$SX$!vD%!-x8h!vD1P!vD:!uP<!$^5C!-j8+!uP7!-pf'!$^8$!uP&L!uU-!uPkQ!uP8!xfP!wM&!$YB>!v3%=!v3D!%WU<!%Na'!v3$9f5!v3'!%WAh!v31S!v32!u?3!$[OC!,a;+!u?7!,?j$!u?$!$[R$!u?$O!uD-!u?kT!u?0!xDP!ts&!$W$5!uz%@!uzD!-sN<!%E/'!uz$!+->$!uz$!-s:h!uz1!-s:%!$H`I!%U_=!,dl,S?@!$Y$/!%UKi!u/1!%UK$!#Bu=!w~8!,f7%5S?A!#C;5!$/>$>D!#LX=!s^,!vJD!,Gs'!$97,!$X}+!{k'!~1&!v3iX!$9:5p!%Kt/!tc&+02U!wh;+02OQ>!s^$!#3E-!#?41!#Bp'OGQ?@p+01cO6fA!#lp+!|d%f!#l&~!#l&~!#l&+!#LI&!#DYD!s-&!#kiPp!#^,+!#kXA5hp+01Q!$%8%!#V[/!#en9S!#enX!/SC$5lQ5zQ5}!#]f-fv!#]c55!%}g0?B!#]T/Y!#]T'C!#]T55!%}g,?DQ?C!#]T$DO4S?EO2Q?BQ?E!#]T>C!#]T$B!#]T3!/h\2!#]eB6>O8e!/\\%CfvO2!$,B'!&%{T!/NJ&@!&/F$!to$!-#T25iO5O2S?!0ou%!/\l5!#a[$!0:]&S?GO1S?H!#bc+A!#bc%!/Ut'?H!&'>5M!vD&f!/Id2!t#&4S?I!/UtAu!xc6?!'L10?J!xc,?F!x_&K!#c56!'L&,?LQ?!1y$$?LO4S?MO2Q?JQ?M!x_?B!x_%A!x_4?I!x_Q!/]N,!/],&!#c#2A!#c#&!/]2$!#Y|+@!#Y|,!#a;$p+028!/]N7?!#Px%NO8eQ1p!ux$f2!&3+<!0gZ<!#U?,!0gZ,!t#$i3P2H!&Gj$P!s+$0i3Q3EMb!s3$Qi3R4AI1R!s4$RpB013Ji3S4SCR!#u2$Sf!#v4A!s+$!#u2ET3LI!sy%T!#u2A!sy%!#:J$9!s+$:f?f1f5f7f6O9f]!'4MX10!'4M;43!1-&V!0u7-!0v=7!1$x$!yT41j!yT&!14?%!yT+1i!yT,1!&d8+a!0}]7h!#=i'1!w+'2Q3~!'642!':q$!vv'212:!v|/!xKH!&KDC!s+$!&K>7!#<N&2127i3U4H!1M~%3U!sZ$5!tN7!sZ1V3UNK!sY$Vi3W3SC!yZ%W!u0Ci3X3AI!{8%X!z\EY3GMg!sS$Y!sSEZ3H!2/o$3Z!sSE[4Hmem!sT$[!vgH3!vg?!sL+4!w5C!t@$!{w%\!vKE\2G!#A]$!sR+!&OM<]2G!$2i$]!utE^4Gpos!sT$^!~UCi3_5ECON!t'%_i3`3EFB!s3$`!u8Ea3ES!s`%a!sSEb3EL!uf%b!sSEc2E!&Sa$c!sREd3MWY!sS$d!v;Ee3RF!sS%e!sSEf3RA!sS%f!sSEg3MS!sS%g!w<BPi3h3PE!sS%hi3i3ST!s3%ii3j3FR!s3%ji3k3MI!s3%ki3l3M!s@&l!tB$!#ul%i3m2H!vK%mi3n2G!s2%ni3o2HA!s2$oi3p2T!}O%pi3q4junk!s4$qi3r2a!zw%ri3s2a6!s2$si3t2a!$2j$ti3u2a2!s2$u!tB$qi3v2t!#3\$vi3w2t!u|$3wi3x2m!tr%!'DR$Ki3y2g!sb%yi3z3st!sE%zo").
Qed.

(* [comment removed for export] *)
Definition rnclosed (stX : mstate) (P : aptr -> Prop) : Prop :=
  forall q, P q -> gmf st sc q /\ exists t, m_next (get_meta_rec stX q) = Some t /\ P t.

Lemma rm_block : forall stX g1 mX (P : aptr -> Prop) (t0 t1 a1' a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stX -> active stX sc = Some g1 -> rnclosed stX P -> P g1 ->
  rmrep stX mX -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) mX -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) mX (spv + -144) (FRM junk) -> stk (run_segments psegs rc_inp rc_sp rc_mb) mX lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mX ->
  rimplT o (ta_m sc K bail stX g1) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g1)) a1' a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1a210) fc None mX (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
     rimplT o (K st1 0) s Q (MS (RR t0' t1' a0' a1' a2' a3' a4' a5' a6' a7') F (Z_to_bv 64 0x1a328) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb)))) ->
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_A. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12. Import MM12. Import MM12.MallocHINV. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A. Import MM11.MallocKit_AB. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14. Import MM14. Import MM14.MallocKit_A2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08. Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13. Import MM13. Import MM13.MallocKit_B. Import MM14.MallocKit_B3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15. Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocNat. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocFacts_AS. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W0. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W9. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01. Import MM01.ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocTree. Import PM21. Import PM21.RF_get_meta. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RMallocKit_B. Import PM22. Import PM22.RMallocKit_B2. Import PM02. Import PM02.RMallocKit_B3. Import PM22.RMallocKit_A. Import PM03. Import PM03.RMallocKit_A2. Import PM22.RMalloc_fp. Import PM02.RAllocSlot_iface. Import PM02.RASlot_I. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W2. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS9 Require Import RASlot_W4. Import RASlot_W9. Import PM11. Import PM11.RASlot_W12. Import PM15. Import PM15.RASlot_W19. Import PM03.RASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM01. Import MM01.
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
    (MS (rag_regs (Z_to_bv 64 0x1a340) t0' t1' t2' (Z_to_bv 64 (conc st2 mm)) (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 (sc * 2)) (wz (size_class sc)) (Z_to_bv 64 RSIZE_CLASSES) t3' t4' t5' t6')
        F (Z_to_bv 64 0x1a34c) fc None m3 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Hypothesis HAG : rHAG_stmt.

Lemma rerrno_lit2 : errno_addr tp = 0x72f0c.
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
Lemma rta_fp_not_image a : 0x10000 <= a < 0x94000 -> ~ (RCTX <= a < RCTX + 928) -> ~ rta_fp st lo (bv_unsigned sp) a.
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
        F (Z_to_bv 64 0x1a328) fc None m1 (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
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
  replace (ret_pc (Z_to_bv 64 0x1a340)) with (Z_to_bv 64 0x1a340) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  pose proof MR3 as (WF3 & _). pose proof WF3 as (RS3 & WR3 & DJ3 & _).
  (* [comment removed for export] *)
  assert (OUT3 : forall a, bv_unsigned sp - 144 <= a \/ (0x10000 <= a < 0x94000 /\ ~ (RCTX <= a < RCTX + 928) /\ ~ (0x72f0c <= a < 0x72f10)) ->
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
