(* reloc-zl14c *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#%&nI47Corelib4Init9Datatypes3nat00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!u6+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!w?<6option00I!uQ=Z!sD/!sf24list00I9!x$x6C!wg$<P!wz%model4parg!t`?bool!yb~!ybA7ctx_all!tm=uni!{Q~!{QB4finvC!wsy3Lib4Step8rw_cells!u[~!u[&4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}o>Z03!wS~!wS?8lo!vF&!#4$?7Z_to_bv!u:@1K!}XA2I!xc}5Cells4cell00K!t6~!t6-5K!#9A?2!sEA!vLC1!u<~!u</1!zs=mul!x_@2!sa<2le!{7~!{7&>!{7+iface7args_okC!u%+5Lists7ListDef5skipn!u%<6to_natI!sd:6Forall!#8C>prod!#6T~!#6T&!un2;fpcall_stmtC!#;J~!#;J08fp_ca!#6`~!#6`'!#4h73sfx!#9<}2FP4frm!#;k~!#;k>3Fok!z$25Logic3and00!uoz4Spec6Prelim7zlength!~B>!z,~mmon5FmtFp7INT_MAX!v+82or!}H4!s@&eq!#GR-!#C#72!sFB!#5q=pow!z;~3Mem7mem_!#A`~ib5Frame5munch!{N~!{N?1W!uV~!uV&wmono!#B>~!#B>>hi!#B>%!u]~!u]$3stk!zQ~3Mem8bytes_a!#9]~mon<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!tC~!tC59ssp_guard!#9C~5Monad5implM!t6~!t6'mbind!#A;~!#A;2conv_in!#BW~!#BW2:dec_digits!tD~!tD3;!#52%loop!#V7~!#V7>POST!#59}6MState2MS!#7S~!#7S$mkR!#?C<b2z!sC=sub!#@E;!#_0&2!y/~mon8PropExec7seg_rom!y#~!y#?9zb_!#E{%!v0<!sF&!#;_}Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!tI~7SysStep=impl_from_evt!#Zo~Nodes4node!#L]{!t6,7at_nodeI:!t7}ITree3Exc3exc!uJ~!t9'5epost!|$<3f!sC?s!#<5{3Lib8StepFast;sf_evt_stepI!#n/9?!s<2>Riscv!sE+=machine_state!vv~!vv'4implK!#q_C1!#e$@D!#e$%_obligation_1K!#q&?5Instr5instr07!sRHmsize04K!#r&G4tree02!sSO1!#:%C1C!xEY<write_to_mem!#6R~Mem2wa!#aM<of_nat!u<K6BvBase=!xL$le_bytesK!#WG:!v;[:fetch_word!shZ8is_ecallI!z1M!#YE=prod!uD=!yP&DecodeC:d!s-$_any!#3i~!#3i&@sf_inst!#dQ$ore!}NA6bv_add!#{DH4sext!svA;bv_unsigne!s{B3Sem2w0K!x?Y>!#5]&result01I!t;D4core00K!sOJ1!wt~!wt+Asf!wl%8_direct0!tD~!tD+=sf_addr_ztobvC!}e78eq_trans!#H%~!#H%,9b_add!yv$!uw}4StepD!z]'_!#:1&!{f$!uz67f_equal!sC86eq_sym!#6G;9add_assoc!x@~!x@+6!x@$!zq~!zq,7sf_refl!wn~!wn$>!$$a&_bou!#B}~!#xm%:!t;%size!zA~!zA%!#ib%!~Y%_c!#;|<4Tru!#49~!t_&A!w2+!t`%ok!w5~!w5%5c!w0~!t5,7cell!#fA|!t7,6!x4%!{|~!{|2writ!v^~!v^&8!v^$updC4!#5?%9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkre!#7F88if!#4V%!t7Bmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#9c8iff!#9G64Znat5Nat2Z7inj!v3$!sI'5!sH$8PeanoNa!#Xf+!siB!sIA9is_nonneg!#:z;>pow_po!sN'I!#4h<0!sj<:pow!sf+!vS4:ZM!v^,!s_$!{C$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op203!spE!sIF!$#v=unit!vAH3!wL<8B!sJ&C!yu@CZ!sT$Checker_sound!sXA=!sX0C!z1<4f!xt9!vn65!vKE7!#89}3Tac5dfact!#J&;ind_rK!v6@!}_02!uoD5Psatz06!sOK2!tLN!yP7!~g,3!sD@!|4F4!zWF6!wv~3Mem3le8!t1~3Mem:!#lP$_!t8~!z;&?!#G/%tx_introK!t=~Tac4ib!#7$$!{S63and!#H?~!|{%ib!#H2~!t3%9!vs+!t7~9StoreFastF!$/T&!#Ep$_other_n!#AHA;!#Df%_rev!sQB8or!#Di$!#6RH1!ul~!ul,@!#H^'frame_n!xC~3TacB!t>2lit!#z+~!#z+=:sink!#bA%!w0~!w0+=munch!ys&n!#EJ75Fals!#oz~!$$^&6inside!t6~!t6%;wmono!#OQ~!w'2;stk!w%'!#qTM!#;3~!#\g'?!#iP,load!#hW@:bv_extract!$TC=N!#nRL!#oQ%@!#oL&_to!#nP?!#jY09bvmap_set!vI~!vI0load!#g|&!tBz!$/F3v_auipc!#sd<shiftl!x$A9bv_!#mW%!vI}4!vI$!#g16_r!tmEconca!vt~!vt1b!vt%!}FN2!y{~!y{+8sf_congT!tgN8!sRHaluop!#v^B3Sem5alu64!wN~!wN/8alu_addi!t>~!t>/6v!t<~!x9$!$=X%6w0_lit!x5N3!yv~!yv4!#o<~!#o</btg!#t+~4!y[$evt_done!#C<~!#C<=;implM_eq_m!$bh~!$bh>7pfx_sub!#CI2Peano2le00!$=F6add!#c;=6inj_le!#dH?!shA7inj_!$s}/!$iG81!vT~!vT?6S_CV_U".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".  (* [comment removed for export] *)
(* [comment removed for export] *)

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  (* [comment removed for export] *)
  Hypothesis HA : (A + zlength fmt <= 81920)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((138296 <= Fp /\ Fp + 232 <= 602648) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((602656 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  (* [comment removed for export] *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS q lo fmt AP slots).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS q lo fmt AP slots).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq q gp tp lo LO GLO QHI).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (* [comment removed for export] *)
  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
  Ltac zst := hush; seps; zstep; try (fix_litstore; mem_after_store_opt); hush.
  Ltac dest_finv H := let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in let FRhi := fresh "FRhi" in
    let ST := fresh "ST" in let BY := fresh "BY" in let VAA := fresh "VAA" in let SSP1 := fresh "SSP1" in let SSP2 := fresh "SSP2" in
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (zb_length fmt) as LT;
         lazymatch goal with _ : length (zb fmt) = length fmt, _ : length (zb fmt) = length fmt |- _ => clear LT | _ => idtac end);
    try (let LT := fresh "LU" in pose proof (u64s_length slots) as LT;
         lazymatch goal with _ : length (u64s slots) = _, _ : length (u64s slots) = _ |- _ => clear LT | _ => idtac end);
    unfold zlength in *; hush.
  Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
  Ltac mk_finv := unfold finv, W, hi_cells, got_ssp, ssp_guard, va_area;
    split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [hyp|]; split; [first [hyp | hyp_cells] |]; split; [hyp|]; split; [hyp|]; split; hyp.
  Ltac at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        (* [comment removed for export] *)
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  (* [comment removed for export] *)
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    end.
  Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
  Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
  Local Ltac mem_after_store ::= mem_after_store_fast.
  Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
  Local Ltac lia ::= lia3.
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 138288 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 602648 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | | ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call psegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [psegs psegs] in *; fold psegs in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (zb_length body) as LB; pose proof (zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinv ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinv, body_loc;
      split; [mk_finv|];
      split; [unfold lo_cells, ssp_guard; first [hyp | hyp_cells] |];
      split; [match goal with H : rw_cells _ m (q + -392)%Z _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m (q + -368)%Z _ |- _ => exact H end |];
      split; [match goal with H : SINK m _ |- _ => exact H end |];
      split; [match goal with H : rw_cells _ m AP _ |- _ => exact H end |];
      split; [lia|];
      split; [assumption|];
      split; [assumption|];
      split; [match goal with H : bytes_at _ m _ (zb _) |- _ => exact H end |];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Hypothesis HS_FMTU : S_FMTU.

  (* [comment removed for export] *)
  Lemma L_CV_U : S_CV_U.
  Proof using GLO HA HAP HS_FMTU HVA LO QHI SEP_B SEP_F SFR.
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_cvu ()) [] "#+vJp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OUg002MS11g0030S12g003NS13Q!s%1g0043S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug004XQ!tM$5DS1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5iS1B!sD'6!sa%CO1pB1!x3$D!x-$g006KS1EQ!s%$g006iS1Fg007IS1GO1Q!sA-9;S1H!s4$!u#5FQ1CO1S1IQ!s%$g009[!x_~!x_jOLS1Jg00;ZS1Kg00<:S1L!{93!u;+!u1m!u#PfDOJg00>6S1Mg00?_S1NfEg00ALS1Op,1qg00AiS1P!zb2Q1<!xg$S1QO1!s$'S1RO1S1SO2S1Tg00BGS1U!tC&!{p-:f9f8f7f6g00DGS1VQ1:g00DmS1WO2S1XQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!tc%Q!t^0<!s21!{0&YO1S1ZO1S1[!tp/\O2S1]g00EKS1^g00EkS1_g00GSS1`g00I;S1aQ!s%gg00IZS1b!tG%cO1S1dO1S1eO1S1f!t_'gO1S1h!tq,!s$7S1if4O2g00J9S1jQ1_O1O3S1k!v8+G!v88!v/%<Q!~5%lO1S1m!s|/nO2S1oQ1^Q1_Q1`!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,iO1!s$~!s$vS1p!sKE!s$QS1q!sKE!s$~!s$vS1rf4O2Q!#5I,sO4!#D8%fHfGO2!#5V%Ip,2AP!#4x$g00JYS1t!#9=$Q1Op,2VAg00LAS1ug00L^S1v!#:]%wfFO2!s$$1!t5,O4g00M<S1xQ1WfGO2g00MXS1y!#=V3!#<['1q!tP$g00OQS1z!#A]$OoS1{fHO1!#<^&O3fFO9g00POS1|g00Q0S1}Q!s%,EQ1EO2S1~!s-$!s',S20g00QP!#G?F!#G9$O7S21g00SMS22fbg00UAS23!#>H$fJO2fGO3O3g00W<S24fNO1g00X_S25p,1FfP!ul$ZZS26Q!u~%MO2Q1xfMg00[5S27Q1E!st%O2S28O2O2Q!sR+JO2S29g00\`S2:fJQ1v!#?$3!s%59!xc$2;O1S2<!x}62=!t4'29Q1xfJg00]<S2>!tK1N!tw%NQ!s?%g00^hS2?Q26g00_BS2@Q1H!sc$_\S2AO3Q2@Q1EfKQ1P!#>~$3!t4&!sO+`<S2BO3!t2,K!t2%K!t2&!tf-2:!sX%\S2C!um'!#?z$2D!s6$8O1S2!xB$!z9$f@Q!#DG~!#DGYUOJ!vN%a9S2GQ1NfV!uX$g00b`S2Hg00dG!u+3!{k$lo!su$O6S2I!tD$fV!vW$g00f@S2JQ1N!s=/!}w&V!#@O@!v_&KO1S2L!x|'MO1S2NO2S2Og00gg!vU&!vQm!vG&O>S2PO4!u:%igS2Q!u$$!ub$Q1T!s@'kLS2R!s@&1Ag00m4S2S!|1&1!sL'nbS2T!sc$!w4,!v#0g010VS2U!#Bu&!#4v%g012KS2V!#4X0S2W!#D2'VQ2V!s[+!u3,!sT0XO4!zm'!s$%g014BS2Yp,2StQ1NQ1Eg015jS2Z!s9&!#N`$17RS2[!#4,%3OUTfSfQfPfOfNfM!t0$EO1g019FS2\fMO1O:!s^%;<S2]!s^-!#4N&fnQ!#4<'VO2fSf0O7i204cnt'pB0120O5!v+$=3S2^!#5O>!#Oq~,1F!|I82APOJS2_g01>oS2`g01@TS2afk!#9m&TO2S2b!tc,!x5+B9S2cfNO1O2fjfi!sV'v!#L8&<Q15O1S2dO1S2eO1S2fO1O2S2g!sQ1!s%s2K!#6q4!#6y+!#KiB2iO1S2jO2S2kfhfgfffefdfcfbfa!uq,VS2lQ2jfSO2O2!#ON%SO2S2m!s3%!xP$O2S2n!#=T,1AfU!sV-PO2f`!s2&QO2S2o!s3&OO2S2pf_f^f]f\f[fZOOfY!vS-!#3^4!#PJ,2M!u>%q!s,%r!s,%sO1S2t!u^+2S2ufXg01C3S2vQ1;O1S2wfWg01CUS2xQ1NO1O7O7fAQ!#65$X!#8g%HQ!#5e&Y!~M%!#5`,Y!~_/YQ2OQ!#3v%Q!#3q$Y!#3q/Q!#3l$Yp,1AQ!#3g1Q2T!sT$!#3b8YQ2UQ!#38,YQ2VQ!~r5!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4k/Q!#4f/Q!#4a0WfUfTfSfRfQ!#4a&Q2\fQ!#4\%Q!#4W8r!#4W+ZO2S2yfWf0O7!#4R'ZQ2_Q2`Q2afoQ!~P5Q2cfR!yQ%zfnfmQ2gQ2kflfkfjfi!|9'!sR'!|+$WO2O2S2{!{>&WO2S2|Q!{z3Y!sL%}!sL&TO2S2~fd!s5&UO2S30Q2m!}9%f`f_f^OOf]Q2uf\Q2wf[Q!zn/0!xa/\!xa4]!w^/]!xa5]!xa7]!xa;]!xa<]!xa2]!xa9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!zKN[fYfXfWfVfU!zK/U!zKAv!zK,^O2f[!zH0^!zH,s!zH:VO1O2frfq!zE&pfofnfm!zM'!zE0[O!#6s+[O2S31!zB4]!sI-XO2fh!s2&YO2Q2|!#8T-OOfaQ2uf`Q2wf_!z93!x;,`!w8/a!x;5a!x;7a!x;;a!x;<a!x;2a!x;7!sS'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yiN_!#;>&fY!yi/Y!yiAz!yi,bO2f_!yi0b!yi,w!yi:Z!yi$vfu!yi&tfsfrfq!yq'!yi0_!yF-_O2S32!yi4a!sI-\O2fl!s2&]O2Q31!#64-OOfeQ2ufdQ2wfc!yi2!vl%d!x#5e!x#7e!x#;e!x#<e!x#2e!x#5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!y@Nc!#8`&f]!y@/]!y@A~!y@,fO2fc!y@0f!y@,{!y@:^!y@$zfy!y@&xfwfvfu!yH'!y@0c!xu-cO2S33!y@4e!sI-`O2f!t8&faO2Q32!#5/-OOfiQ2ufhQ2wfg!#4'2!wj$h!wj7i!wj;i!wj<i!wj2i!wj3!t&'j!t&;j!t&<j!t&2j!t&/!xlNg!#Hi-!xl,a!xl@p+01C!xo,jO2fg!xo0j!xo+p+01@!xr:b!xr$~f}!xr&|f{fzfy!xz'!xr0g!xO-gO2S34!xr4i!sI-dO2f!#S4%feO2Q33!#48-OOfmQ2uflQ2wfk!xr3!wY$l!wY;m!wY<m!wY2m!wY1!sd$n!sd<n!sd2n!sd,!x=Nk!#Du-!x=,e!x=DG!x=,nO2fk!x=0n!x=0D!x=:fO1O2!y1$p+01B!xC%p+01A!xs$f~f}!xQ'!xI0k!w~-kO2S35!xI4m!sI-hO2fx!s2&iO2Q34!#3A-OOfqQ2ufpQ2wfo!xI3Tfp!wG<q!wG2q!wG/!sK'r!sK2r!sK'!wjNo!#BB-!wj,i!wjDK!wj,rO2fo!wj0r!wj0H!wj:j!wj'Gp+01F!wj,E!xH$!x+,!w~1!wv0o!wS-oO2S36!wv4q!sI-lO2f|!s2&mO2Q35!~E/OOfuQ2uftQ2wfs!#=O7t!w:2u!w:'g01ED!}W'Q2@Q10g01GES37Q1C!}s/2S38Q3!#hu/39O3S3:g01GeS3;!y$+!so&!sT$Cg01IPS3<!sD,O2S3=g01K4Q1g!sK$!sa,2S3>O2S3?O3S3@p,7HS_FMTUp+01Op+01NO2!$0aC!s%1?Q1AQ!$/k%!yc&1EQ1FQ!$/\/Q!$/W%F!yc%1!$/b4!$/W%Q1JQ1K!#h3~!#h3ZEOJ!xM&FQ1TQ!$+[69f8f7!zH'7Q1Ef;O2O2f6Q!$+V'<!$+V3GQ1]Q!$%T,HQ1oQ!#sA-IfHO!#sA&J!#sA,Q!#s<2Q1uQ1wfG!#=S$!#s&0!#lx%!sp$!#rxDQ1z!w[${fI!#rn/GO9Q1|Q20Q21Q22p+02>!~Q,KO2fHO3O3Q24fOO1Q!#qT%QO2Q1D!#\Q%0O2S3A!#:b%1fFQ2SfGO1O4!$6N$i212m'pB1121Q1|!#4M&!#o0&!sd$BQ2:f0Q1vQ2;O1S3CO2O2i221cpB0122S3DfFO3!sY&FO2!s0$OfG!w[&H!~Z%!#rCF!s%+=O1S3EO1S3FO1S3G!#b#%3H!#b2'3I!#b?,3J!tD%!t?%IO2Q2DO!#rT,S!sE$fSQ!#t:2PO2S3KQ2:fPQ!#sH+3KQ1xfPQ!#sC2T!sm%T!s?+?Q2!#rh&PQ!#s4,Q!#s48PQ!#s/0!wp$xfQ!#s/1!t_+CQ!#ru%9O1S3LO2S3MO!#CUP!#]m,fP!#]gDp+02MQ!#]]>l!#9?02zfkfj!#9,$Q2o!#?T$!|6'vQ!x2%NO2S3OfffeQ2pQ2{Q!#]H$2}Q2~fdQ!#\y8!sj+1!#ek1!$7:0!#eq$!s$5S3!xJ$Q!#]f5!{a%!s+~!s+H2!}5$33pad!}6$3i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg01KKg01M<S3RQ1Ng01NdS3S!zC$g01PM!$'Z$!}:$O2S3TO1S3U!~&@u!#Ky+!#DV-oO1O:S3V!~3?1Q!#9-+xO2fu!~=,S3WfxO6g01R8Q3TQ3TQ!#vQ~!#vQ[g01S_!vP'f0O3g01T<!s7/OL!uH$?O2S3X!#Fy+N!#Fy9p!#CC$Yp+01Mp+01L!#F|+Kp+01Jp+01Ip+01Hp!#GH'p!#GB'!#G&/uO2O2S3Z!#?^%uO2S3[!#G,3w!sL%\!sL&rO2S3]p+01C!s8&sO2S3^!s3&qO2S3_p!#HL4f|OOS3`f{Q2ufzQ2wfy!#56+S3ag01TYS3b!z6%VIS3cg01WPS3dQ!zL$Q!zG&Q!z0Bv!#`?+!z0/p!#K`CR!z,,yO2fv!z,,fyO6Q3X!#}h$X3ms!#}g$XQ!uF9g01Y6S3eQ1@!#zz,!#8N,!#>u/!#zM'dO1S3f!#8h8!#8l$gg01YYS3hQ1@Q3gO2O3S3ig01ZLg01[8S3jQ3eQ1>Q2DQ3h!s/%O2O3!s<&1W!s<&1W!s<+2Q1ZO1S3k!ty$[O1S3lQ3hQ3kQ3l!t0%mO4S3n!sF$5O1S3oQ2`g01[dS3pQ1;Q!s+@g01\Q!#yO$3qg01]>S3rQ1;f|O2Q3qO4Q!s5$!zf$O2S3s!s;2LO2S3t!sx'q!s?,C!sf&S3u!sV+,2gpO2S3v!tV1!s\&Q3[!tB4JO2S3w!t,6A!t,+xO4!sX/NO2S3y!ue7!sd-D!sd+z!tJ&2kO2S3{!ta4_!sP&!t1'Q3YO2!u5:\!u54HO2S3|!sO2f~!tL+}O4!t%$2w!wl=!u,-E!s_+~!u,'gO2S40!tY4^!sP'41!wD-tpO2S4!u5:2n!sZ+3!tA,IO2S44!tZ6@!sT+5!v<-2bO2S46!u>>Q3Z!vE4KO2S47!t36B!t3+8!sV/MO2S49!t,:]!sZ+:!sX,GO2S4!sR3f}!sQ+<!wO%O4f{!#DT5!$&p/4=fzQ2wg01]`S4>fyg01^dQ1OQ1Tg01`FS4?Q1iO1S4@O2S4AO1S4Bg01`fS4CQ1g!~=&S4D!#6`,4Eg01acS4FQ1BQ1!s[$G!tu$AQ3iO2S4HO2Q2@Q4Gg01b=S4IQ1NQ2uO2Q4HO3dQ4FQ1HQ2AO2S4J!#J<$g01c?S4KQ3iO1Q2A!sM'BQ1}g01d?S4L!$C6$4MO1S4NQ3rQ4Mg01dkS4OQ!sD$Q3nQ3oO4O2S4P!tR&Ng01eKS4Q!t$%4PO3dg01f<!tb$!uK%!v7$h1S4RQ1:Q2bg01hVS4SQ3kQ1:Q3mO3O3S4TQ1gQ!v6$g01iAS4U!$12$ikS4VO2O2Q4DQ1Dg01jPS4W!u0%kXS4XQ1DO2S4YQ4OQ!s4$g01lAS4Z!|Z=!s+$4<Q4;!z@%49Q3zO4Q!#4@:!#;{$v!tU$!sW%7Q48!#3w0O!~n3~Q3{Q4:!{z+!#>\'qO1!sp%!t9<!#=k&x!#Nx%!tB%4Q!|r%!#3/D!#7D%!~o5!u?%tO2S4[!#5$+!~i+43Q3wQ!#6I%!}uA!#@0-v!tu/3tQ!#89$!#6{&41Q3|Q!#5:&O4f|Q!xz&!#k=&3oO2S4\O3f{Q2wO5f0O4O2pB012=Q4WQ3cQ4!z\$]g01ljQ1NfyQ1T!#Y3'fnO1!s3,m!s3/l!s3/k!s3/j!s3-!~J-<!#>+,3!s2v<Q2!$UM%S4^!#?&:!s$J2O1S4_!u<:!s%P3!sPK!u&i`!$Cw,3nla!wQ-!$hU%!wb3!$@I$!sc$a!w}=!#C=1!$;m-!$c@&4b!tc;c!s~-XO1S4d!t773!xI7!t=2!sA'2e!t:5S4!s;2S4f!tN%g!t==<!t'6!s2QZ!tX5!s$D!td$h!td,36!|N/i!s3,`Q1ifhO!$X@,!s$CS4iQ1i!}J'4Tfc!#:/&_O1Q3r!}g,!#8I$FQ10Q1gO2g01n`S4jQ4T!$jt:8!u9,S4kO2S4lQ4Ag020RS4mQ1;!sb$!#6e%Q1TQ3lO2S4nO2S4!$Br%Q4lO2Q!sS54U!#:b$O2S4p!#HG$2Q4og0210S4qQ2bQ3kQ3mO3g022aS4r!t-'O6g024VS4s!#jQ&VQ1:O1S4tQ4n!uA+OQ1S!s~&S4ug0253S4vQ1EQ4uQ4ng025OS4w!sS%!sP$3O4O6!t+$62S4x!s@$4kQ1SQ1i!vV$EQ4kO2O5O5O;g027]S4yQ4]O1!s5$9I!#6L'4ifcO5!#ay'!$J%$4z!#eI$!sG$?g02;8Q4!#4o$2Q!#ai$g02<dQ1NfzQ4BQ4dfQg02>YS4{g02?5!s@%!#7T-o!y]/!#7aS!#5G'!#3LM!#3:'!~C+!~;+!},+!{P/!#;m$pO2S4|!#9&9!{Z$i!{ZQ}!{Z&lO1g02@gS4~Q4dO1fd!{d8lO1O2S50!#BK$!sE&g02BNS51Q!st$O2Q50O3e!|0&4~!s^'1O2O:O7!#kq$Q4>!wc$g02D7!t@$S52O3!x%$E_Q1Nf{!wg0p!uj/!wtT!wg~!wg+3_!y39!w]%j!w]P53!w]&mO1Q4dfe!wS8m!wS%4!wS0Q51Q!se$O2Q54!wN3!$tc$2Q4{O;!#rT$Q4>f{Q4BQ52O3Q1Tg02GN!sh%Q4dO3O4!}i'?!#xc$Q52O2S55O1S56!tI&EQ56Q1wO3g02I8S57Q26Q!}^1Q1qO1S58O2S59!}]$S5:O2S5;!sR3!#:q-!#W|+S5<!~=&S5=O2S5>g02I_Q4zQ5:!sf1Ef0!#C/%5<O1S5?O2S5@!sb$g02JHQ4z!s%$Fp-0Q4z!u:$!s1%Q4zO3e!u=$JnS5A!#[m%1x!s{/!s4$Q1Eg02KSS5BQ1xf1f0O2S5CO1i2Y1y!sP$Y!sV%S5DQ59Q5@g02L1S5!#zS'!s%/O!t/0!s19O!sS&!wU$g02LW!tV+M:Q1O!tS%!#E}'Fi2Z1n!s1$ZS5!#yM$T!x:&1TO2S5GQ58Q5?g02M^S5HQ10!t`,4?!wz$!tX90!y%+f0O1!#G=&S5IQ1qQ5<!sD&5<O2O<OBQ3MQ3M!s;&3M!yI+!s=$O3eS5JO<O6S5Kf3O4Q5>Q57Q3@!sL&4?Q3=O1S5L!#yx$!s7$>O1S5!xy$NO3S5OQ5A!u4&2@Q10O1Q4?!sf%O1!s?$0g02NC!sy+f1!sI$!u4$!#tt$0!v\$3g02N`!vg&3!x41PQ3=Q5L!uS'LO2Q3?Q5NQ5E!t1%!v^/g02OC!vc&4?Q1ug02OcQ1g!u8$!wJ%wO2S5QQ3>Q5!v<'5MO2OBS5RO<S5Sf6O4Q5O!v,$:!v,-8O1S5!|b$39O1S5UO3S5V!uz@5PQ38Q5!xn'5TO2Q39Q5U!s7'UO2O<S5Wf8O4Q5Vg02PFS5X!t0&Y!#<n%5UO2S5ZQ5X!wJ&[!s?'!wS$\Q5XQ!~x%]!s?'6O2S5^!sX$!u-$_!s?'!zA$`!s?$!xN$a!s?'LO2S5bg02PkS5cQ2DQ2EO2S5dQ2:Q1WQ2DO2S5e!sU&2EO2!s?'FO2!#s|-S5f!sK'!sY$gg02QSS5hg02QoS5i!t&%f1!xY$000i2[2Ha!x_$[S5jQ5gQ5h!si'!t'/!sF$kQ!tl%!#Ib%mO1S5lO1S5mO2S5nQ!tq+5m!tq,CQ2D!s7$S5o!t|3p!t?&!tg%5m!tg,!ta'q!ta0!sh0!sF$r!ta&3!vb$s!tQ,3L!tQ+3M!tF3t!tF03L!tF5u!tF0!sh0!sF$vp-!{b%jg02RSS5wO1Q1FQ5wO1g02S?S5xQ1Ef1O2S5yg02S]S5z!$i`%2T;S5{g02T_S5|!s;'UJS5}Q1KQ1Kg02UiS5~g02VIS60Q!sL&Q!sG'Q!sB%mS61!sB:WQS62!}N%X<S63!t{$WO2S64g02X_S65g02YFS66!sL%YiS67!sL$4O2S68Q!sZ&SO2S69O3S6:O4g02ZLS6;O7g02ZlS6<!tM7f3O6O7Q2vQ1KO1Q!tr9Q!tm$Q64Q65Q!tS$Q6:!tC&3lO2S6=O3S6>O4Q6;O7O8g02[P!sp,~O2S6?g02\2f0f!#Ke$HQ2BO2S6@!#_Y&2\df0f2O2Q2BO3dg02]P!v$%f1O3O4S6Ai2\4__ffpB212\i2]8__varmap!s8$]i2^5__wit!s5$^i2_4__x1!y?$_i2`4__p!s4%`!y&&!#I3+Of0!v_&BO2f1!$/a%WQ1OQ1Of1!sB$!uc&C!yx0_!s+$`f0Q5=p,1qf>O3i2a7__arith!tY$ai2b8__sat129!s8$bi2c!s8&30!s8$ci2d!s8'1!s8$di2e!s8'2!s8$ei2f!s8'3!s8$fi2g!s8'4!s8$gi2h5cstr!sG%hi2i!s5$!sh%ii2j!s5$!t1%ji2k!s5$!tR%ki2l4cstr!s4$li2m4LZB!sB%mi2n3LU!s3%ni2o3H!s@&o!vI&4AO2S6DQ57Q6D!s:'nO2S6EQ!#@=<5D!w,$W!#9p&!{_$FQ4A!#Ah43lO1S6GO2S6HQ!#@:^!#?X'5GQ4@Q6GQ!#?HM5IQ1iQ3l!#>s&l!#?0$S6IO<S6Jf0O4Q6EQ57Q5;Q5>Q5Kf5!#>y-5OQ5S!#:i$!#<,&5VQ5Wf:O4!s0$YQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5dQ5fQ5jQ5kQ5nQ5pQ5qQ5rQ5sQ5tQ5uQ5v!u:$jQ!#5>-Q5yQ!#5&%Q5{!~B9!~Y@8g02]oS6Kg02^VS6L!s<$!~`$2DO2S6MQ12Q5l!$;z%6;!#3[K!#3U$>!#4r&wO2S6NO3S6OQ65Q!t7&MQ1:O3S6P!#3i'Q6?Q6A!z>$\!s+$]!s+$^!~K%!tf$:f0Q5o!$:c&Q6C!t+$!#8p2_f0!$AU%QHIO!|4%a!s+$b!s+$c!s+$d!s+$e!s+$!#4-$g!s+$!~>%i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$oi2p6Ha_st!|D%p!te&4A!uk&Q!#J_$6RQ!#Wh$!#X2/4@!#Y2$AQ!#Wt+4@!#5n$Sg02_9S6T!#Be&AQ4lO3S6UO1S6VQ3rQ1~Q4!#Hq&!$uy8!s85<Q17O!#]|3S6W!s3/X!$>L6<Q!#`C36YO4O2S6ZQ1BQ1~O1g02`^S6[!#]?$Q10Q2?!v0,!#I3&Q6X!x-%6Y!#3e%\!#IH%ZQ57Q6R!sY'n!vc&]!vc&^!#3x@6Q!y$$H!y$%!#3Qa4AQ6HQ6IQ1wQ1wQ5Q!#Ju'5JO<S6_f2O4Q6^!#5o%6EQ6Jf4!#3+49!#3+4<!#3+4>!#3+i!#AL&EQ1^Q5wg02a<S6`g02ahS6a!#?P$bQS6b!sJ$cO2S6cQ!s?$Q!s:&aQ1bO1O2S6d!s9'bO2S6eO3O3S6fg02c:S6g!#V]$5wO1O3S6h!#B[,cfS6iQ1EQ!#Ba$2O2f1g02dDS6!$-b$O4S6k!#4i`!#3^$!$F2E!#ia7!z}&lO2S6mQ65Q!#BX%!%7U%2S6n!#5F2!ttXnQ65g02dbS6o!s7$8!u0@<Q!$Gp&!tt/pO2S6qO3S6r!tc2g02eES6s!tQ9!#DI84O6S6t!v|G6YO2!v:$!#D1'7O8!#7JBi2q4__x!~,%q!#Bu/!}l%6l!#Bf%f2Q2lf1Q!uV%uO2Q2?f4!~u&!#C#$2!#C#-vO2!#Je0!#C/,q!#C5'1xQ6]Q6XO2!$O%,3GLOp,2LOO5!tz$!#8Xw!s+$pi2r6Hl!#8^'r!$W=&2eiQ1XO1O2g02gL!s2%6!#5u/56O2S6w!#5t$6\O2S6xeQ6TQ6xO1S6yeQ6yg02i6S6z!sV%p,1qg02jeS6{Q3rQ!#i]%S6|!s4&1PQ2<O1S6}O2S6~!yN$EO1!s-+6ZO5S70f4f3g02lKS71Q6U!$M#&EQ6w!#:O&6}O2O3S72Q26Q5h!s+&6xO2S73O2S74O2f2Q71Q72Q74Q4m!sf$Q!uR$l!#7n$75!#;E,4k!s;$O2S76Q!#m#%!#7I%f0!sA$i2s1t!yX$sS77!#;G$f2O6!#<8%76Q75!#<#&!st%3O4S78O6Q71Q5hQ73Q4{!s2&6xQ4{f0!#|m&g02lfS79!sc%AQ6wQ70O4eO7g02nKS7:!w$,!s@$g0304S7;Q1Np+01D!sE$2!$Vf$!$\]-Q1wf6f5f4fBQ!#;N$3?!#;N-!sX%!#;P'4A!#;P%Q!s?$O2S7<!#;R&g0320S7=!sb4Q3?O1S7>O2S7?!#H[$7@!{`%!sl+A!$R]$!s^-5NO2S7B!sV&CQ7AO2g032[Q7@Q7AQ!s9$!#<O@7?Q7B!#<Ga!$\4%!u@$F!$DL$VAO2Q7>Q5N!#I$Q!#^L%RO<OBQ4n!s%$!#a]$nO2O<Q5BQ7A!|v$!#?=$6^Q6_!#=;$!#=N06!#=N4;!#=N4>!#=N4@!#=NtEQ!#<;+Q!#<6$!#;}%f!s632!#<P%!}7$DO4O4!#<C`!#I+$7Q1EQ2KO2S7EQ6NO3Q65Q68!#;Wg!#<U$!%IK%2S7FQ65Q7E!#J{3!#:qO5O6!uOH!s+-7FQ69O3Q6=O3S7G!u]5!#;2F!#;&$i2t4__x!#f:$t!#;83!|X%Of2Q1wO2f0!#;B%f3!#;7$5!#8N%!#;7$3!#;7,7!#FF$S7If2!#;ACt!#;G'7C!$e_%1q!|y&3H!s+%APO6!u5$!#;E}!s+$rO4Q3=Q!$kj-!#;1,!#4<%L!#5T&7<O2eO<!$d1$Q4>!#6]%!#r}$!#6_4O4Q!#7+'E!#7+&!$xH/Q1wf7f6f5fG!~V05!~V57!~V5<!~V5?!~V5A!~Vw!s%&^Q5wQ6`!#Hd0eO2S7J!s:1dO2S7KQ6fO3O3Q!#H`0!#3H2!#H^,4O2S7Lf2!#3M&O4!#3_'!sG%5O2S7Mf3!sG,!#3_bng033C!~]'=O2S7N!#3Vg!~1%8Q7!}v'!#cE$JO2S7O!t0h!#J=-!v7$P!s}g7P!s}$oQ!#4:%q!#YW5s!v-^6n!v-%7G!s}'!#6:97O6S7Q!#5D$!#5HJ!#5@$i2u4__x4!s4$ui2v4__x5!s4$v!#5\6!s%$2@Q1Ef1f4!$nN%Of1f5O2Q!$m7&6l!s5$1xf6Q2lf5Q6pO2!#@Y,f4!z\%R!#6/%6!#6/+O2f9!#5|3!#60Bu!s+$v!#J]0p,1AO2Q5U!#Ja'Q5Tp,1Af<p,2HA!#Jo-:!v=$!#6P~B212r!#6<,1A!#vK$!#Di-1AO2!#6D4E!#6D+!%/A1g033jS7S!#6F%F!$vEDp!$W+$O!$vH1S7T!#7&$Q1w!%}o$fk!#6s/6!#6s48!#6s4=!#6s4@!#6s4B!#6st!#e#1!#W<bn!#Aa8!~%;t!#@ER6n!#@E-UQ6NO3S7V!#@H3!}|L!}Z-5CQ2?f!}M&Q6v!#?d%Wf1!#?d/!#Sy7!yA$AP!sY&XQ4nO2!#?h%AP!#?b%!#o/$!|8~!|842APQ4?Q1g!#N%4AP!|?'!$3Y&!{n$!#?],APQ7TO4Q!|3+GQ!&%e/rfs!$5w-S7Y!{o,!&-b$n!{o07!{o59!{o5>!{o5A!{o5CO!#mj~!#mj'!#9x]!#9~'!#^+$n!#V;$Z!#=6&CO2!#=F%!#\J&!s|BOQ65Q7Z!{I+!#m?E!#YP&!#VN$nO2S7[!tH$!{E$B!#H3%\!#m`'7\!z}&]Q7[!{Y&!#m_'O!#vX$!z|~!z|2Q1o!zz$r!zz2Q1o!zx7G!$;V+oQ7Y!zv/HQ1]!$=o/u!zv1^!zv,!&6\$p!zv08!zv5:!zv5?!zv5B!zv5D!zv~!zvx\!zv%_Q6=!znW_!zn]\O2S7`!zc$Q!zc'7]Q7`!zX~!zXK]Q4@!zS2]!zS7H!zS,]Q7^O4g035`S7a!zX&I!#N}'qQ70Q4fQ2Xf5fBQ6@!$Cr,!sP&!sp&!sK$O4Q!sk+J!sk16X!$Fp,!{K,bf6fD!s~5J!s~+6XQ7b!|E/KQ2O!$H7,!%vP,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$IhFS7c!#39+=f<f;fU!#39/;!#394=!#394B!#394E!#394G!#39~!#39u2N!#39$d!#rG+2MO1S7e!#;9Xd!#3I[2NO2S7fQ7e!#3I1f!#3I~!#3IH2OQ4?Q1pO1S7g!#3Q02O!#3Q6K!}_+2OQ7cO4g037R!%/+>3SFRp+01L!se&AQ52frf=Q6[!w^$w!s+$!t\$4Af0O2S7hQ3MO2i2w1z!vs$wf<Q56f>O6!s[0!u<%7h!%zN%!#ED'Fp!$cb2!&-,&O1O1S7iO2S7j!ub$!#lQ%w!|E0<O4S7k!|H3>O4S7l!|K3CO4S7m!|N3FO4S7n!|Q3HO4S7o!#MPj!#U'3!#]E0!#]:'7K!#]C&cQ!#~z%7p!#]='!#]z7fO2!sl-d!#]l5!#]n9!#j-+7LO4f1Q7D!#]Hb8!#[=,YO2S7qO!#[=I!#3P9!$D27!#Z4:6!#iHIn!#3l%7i!#3|$r!#^B+4fO2!#3B,0!#56Z7q!#j;+!$%K'7Q!s|$!#_?d7FO!#_4fF!tm$!$%U2!#7|XO!ua0S7s!tJBrQ!$%Z4!#_0P!#_$$!#T>$i2x4__p!~~%x!|~7xf0!#mS%Q26!#mV&f2!xr$!xd%!%L@'Of4!#n4$2O2f6!s@$!#_J$4!#_J$5Q2lf3!#_J2!#98%4!#nJ-t!sn%5!#5E&f5!t>%7tO2!#_[Y`!s+$x!#V?$7j!#xV&1x!#6D2!$9R-!#6r%!%VN&lo!#8L&q!#Vd$p,5SEP_F!#`1~!#`1:!#8y?1B!#8x+!#:I%O2S7u!#8]0!#8M$!#8=$!#8,$!#7u$!#7e}!#7h,7p!#7D7!#7y/!#7<N!s+$7Mf4!#n$,!#n40!#7Np6O2S7v!#7Nw7Q!#76I7FO3S7wQ65Q!#m@'!#6~`v!#6~5!#9,98O6!#7>c!#nX%!#6JJ!#5uCw!#5u7!#5sW!#mm&!#5q;!#5t%4!#5t'!#5]&2f3O2f4!#5r05!#5r+7!#5r%!#5h$2!#5h07I!#6-%Q7RQ7H!#5G;!#mvC!#5G/u!#5G,6Y!#3#$!#5,/BS!#30$!#511B!#5'~!#5':O?!#G~%!#H]%L!#dW'!%>o$Q6SQ6VQ!$9N-Q6{Q6|Q!$9'52vQ1~O1O5S7xf?f>Q!$9''!$8l15hO2S7yO2S7zO2f0!$8l&z!$8l+75Q!$8M-!$85'0O6Q!$7p-y!$7p+5hQ4{Q4{!$7q&Q!$7l0xO4eO7Q!$7g0xO4g039!$x+$!$ML+!#r~'O4!s@5APQ7X!s?7FpQ7j!s?61BQ7uO4Q1j!v>%!#Su'{!%S9$+0!$=~%2Q1wfAf@f?fa!#J`/?!#T#4A!#T#4F!#T#4I!#T#4K!#p{~!#p{g!#8I$!$G>$n!#|1O0!t<[7UO!#TjF!#qH%n!#8N,t!#qMZ1xf0Q!$F]%!#4j$f1Q6v!#4?%W!$2:$f3!#qX?!s`'!#oy%n!#3|%]Q7X!#5>&!sF'Fp!sF0j!sF21B!sE0uO2O2g03;!%p3%p!&Ze,LO!#rQ~!#rQ-g03;dQ7{Q!$Y+$3eO;Q2HQ!|F&!#4a%O!#4a&O3g03=L!&>s&p+01P!sB%f^O!&DJ-!s_&P!s_0?9!#aV%Q!&2R&!}I,CfBfAfWO;!&2u$!sf&Q!#s[,!&3'&!s@%R!#dN+DQ4FQ1Df!%,}&Df!tM'S!tM,Q3bQ1NQ3cQ!%[-Q!t~%!%z3'p!%^O'!#Xj$!%[@+!#7u$!%[CBl!%[C'p+01T!&#F$Q!%[I+!s<%!%[L&!s:$X!%GP<!%FV5p+01WO!%QO2`O2S7|!s;2fO2S7}!sf6!%Q0'7~!%JrBp+01PO2S80!sZ'81!so,dO2S82!t06!%I2&S83!%KK0hO2S84!uVB!%Uk'85Q!%X94!tf+LO2S86O2S87!%JG&3!%L7/!wy'!%L:Gp+01RO!%JF-!t]'bO2S88!tv6Y!tv+9!#;v$S8:!%XqJ!%ZN&S8;!%Lu:p!%[l%8<!sR+=!%L{2!su'cO2S8>!t66!%Wk&S8?!tp%@!%MNL!xk&!v1+S8A!t#,eO2S8B!t@6!%\L&S8C!vd/gO2S8D!tB>p!%Y#$O2S8E!sg&F!se,aO2S8G!t=6X!t=+HO4S8I!wP%p+01VQ4=p+01UQ2wf1!%UE&Q!%e#;!#S^,!s+0!sJ'2rO1S8J!$\438!&`o3S8LQ!%e4$8LO2O3S8Mg03@jQ3jQ2B!%dt%3N!%dt&vQ!si$!sO$N!%eP21vQ!tB$!%e?%3kQ7e!%e/%!#jW$S8OO5S8PQ3oQ2`!v@&!zG/!xa5!x6'!w?,JO2S8QO2Q!w{$8DQ!vg11!%J}62sO1S8R!uk,SO2S8T!w95O7S8UQ4FQ!%[p'8MO2S8V!#7x$4GQ!%[k$4=O2Q8VO3dQ!%[`&Q4KQ8M!%[[-!%[C&Q!%[>'!uq$O4O2S8W!sx&NQ4Q!s^%8WO3dg03AV!%[9-1!%U8&bQ!%[/'8OO3O3S8XQ1gQ1Ig03CJQ1:g03D3!s-&Qf0O1O4i2y2bspB012yQ8Q!}B$WQ!%[#,Q4Zg03EQ!x-$;Q8Nf0!}%7!wX/HQ8G!#3~$8DQ85O4S8Y!#7ADQ!}R-ZQ8B!x,$!}+/iO2S8[!t91;Q3{Q8F!#6,7L!#6,$S8\!tH>!#60,S!#60-8>Q8?O4S8]O4S8^O4S8_!#5fA!#:S%S8`!#5\>OO2S8a!u`+b!#5\182Q!#9^$S8c!#54PQ!#54/dQ7}Q7~O4Q!#:A'8=Q88Q89O4S8e!#M,%5p+01W!yX&4=Q4\!#OS$V!%[b$2!%[b38UO2S8fg03FAQ1Nf1!%FK-p+01I!#yd-+01H!s62G!s6+!%UJ,p+01E!s?,!%FS~!%FS%8QO1S8g!tP0D!t,,`Q1ip!%p`%!%F\KQ1pQ8QQ8XfGQ4!%FU28!&Kp$4jQ8X!$cf'!&zg7Y!#40$!&p\,S8!{b$jQ!%%L$!#vJ$m!xB$X!{,+!s@$eO2S8kO2S8!&Xb%Q8j!sS84p!#6q$2Q8lQ!%ST'8OO3Q!%SO$!sD$!#Sz';Q4tQ8k!$z60!sg%S8m!$eA%8mQ8k!$zB,7e!%S8&Q!%S3%8iQ1SQ1p!$_f%8i!%S3%:Q4yQ8fO1O;Q6[Q1;g03H5Q8Tg03Idg03JDS8nQ12Q3FO1S8oQ3eQ8o!%ZT03Q!&t0+S8pO1S8qQ3hQ8oQ8q!#9T$rO!&9x$ZO1O2S8sO2S8tQ1;Q2@Q1;f0!#8k8!s%+!',H4S8uO2S8vO3i2z1b!|9$zS8w!u<%!w5,8sQ8!&u#$8!%A]$;Q8vO2!sG0!%X?$8T!}~%S8xg03JlQ8SQ8s!wR$!ts$Q8xQ8vO3e!s5't!s5&!}z%8TQ4SQ1@!#84$LcQ1@Q8o!xJ$rQ1VQ3k!%oq$5O3O3S8yg03MKQ8TQ8r!t2/yQ8vQ1;e!#KTaRp+01Pp!#KY5!#KT1LO1O:S8z!#KW?m!#KW/U!#KW$R!&/%,8{!s?%!#KZ0S8!%x\&!#7i-!#6]48d!#7R2K!wx$!#6D&!#63$S8}!#?0$WQ!#>^$VQ2wf2!#Bq;!#B_-3!s838!'=9,S8~!yt490!#BZ%90!{#$91g03O:!&$J&vQ1lO1S92!#B>,~!#B>%8rO2S93!#B$/!ud0!#=%,8Z!up&8vO2S94!#<i%S95Q8[Q8^!%ok$8}O4S96!ur%!|73<Q!#At+O2S97!v95O7!#An/9!sN$8!#An18TO2Q98!#An291!#An@!u_$O4O2S99!#An-!s^$99!#An$OfS9:!xO$;!#:l%!v88!vD09Q88!#>P%4Q8;O4S9;!#@ZDRO2S9!#LY'9=!sF%f0O2S9>!yg$!#@g-jO2S9?!tF1`Q3{Q8=!#@g7M!w%%@O2S9A!tX>!#@j,TO2O2S9!%}r&!#?M&S9!#BB$!#@g@!#CT&40Q81!#@>2!#C-&S9D!#@>PR!ta%!&&>&Q87!#DZ$9FQ!#Cl'8b!#Bg&!t1%G!}1%XQ!yv%WQ2wf3!&CZ,!#@:$s!#4n$f0O5!#4l%8|Q!zw'!zX7!#M^9!s/5!s25!~=/R!}p/H!~'5I!s95J!~>'J!~>%Kg03QSS9Lg03R?S9M!~I-QO1!~F,!ss$!&45+!~a/!tI$!#My+1v!th$S9N!#N%%9!$9r$9OO4S9P!#3#5!~U%!x8D1!%qX:!v2+9!ug3!um'QO2S9R!|-+S!#I<'8\Q8]!zQ'!#6h+!t?6!s%/<Q2!'K_,S9T!s3+2S9U!#48DKO2S9!#O$297O2Q9!#O$39K!#48A!#O$'9!#O$/!s^$9WO3dQ!#43F!#3l-9=Q94!#3<%S9XQ!#321!wc+9>!|X%!#3@&9AQ!~>,!|J-U!|J?g03RkS9YQ9MQ8v!#Pa+9!#Pa$9ZQ9R!#D~%9Z!#D~,!#@K$vO2!yv%!#@i-u!s9&g03SSS9[Q8v!zF$!#EC%!sF'6O5!#D''UCS9\Q4VQ8nQ3k!{0&3!{$'3!{$&]O2S9^O2Q!#CH,3O!%]v%zS9_!#Be&X!sH+Q9\f0Q!s[$!sP,!#C421W!sH$O2Q9_!#C4%3O!uI/!ud%1XO2!sO&S9`Q4r!s_+!#A~&9`!t4$!#C2&9\Q1X!tK,eQ4Vg03W1O6Q!w7%4V!w7-]!w7%aQ9[Q4V!vP$]O3!t&,aQ3O!#C&eSp!#g]&!#C/2!#C&1M!#gXCn!#C#/V!#C#$S!#gX0V!#B|29b!{_1!{F4!~}&!{80S9c!{;E!#7}B!#IS,!&\5+S9dO!#4^3e!#7M&!#]<$9fQ9LQ!#7C-2L!#7C/d!#7C/!&DR+vQ3!#7C&9]O4S9g!#6}/!uK%!s2&!#<=,!#;Y1!#7'$3OO2S9h!#;d'O4S9i!v'%!#B{4!#5i+S9jO2S9k!~b7!#5l0fO2S9l!#5l2UO2Q9l!#5l3f!#5lAg!#5l'm!#5l/fO1Q9m!#5lJ!s+/8?Q8!#5G%8[Q8`!#lmFS!#[#+94Q85!#Bf0kO2!z77b!#Bc7N!#kSNUO!#\I-!#Ai&O4S9n!#BZB8!#BZ+Z!#BZ1!#[$%O4S9o!#BZP!#^%0E!#FW%p!}0,81Q9>!#\x%O!#di%YQ!yL%XQ2wf4!#BT59aQ3O!#BT,9bQ!zP'!z-7!#MA6<!}L-3!s%R<Q!#Y&+S9!'c0=S9r!s95s!~A's!~A%tg03XZ!}x6!sc$!&OQ,<Q3E!si%u!sE$qO1S9vQ3hQ9uQ9v!st%wO2S9x!~K&!v3'3Q!};7S9y!}>1tO2S9z!}>3kO2Q9z!}>4t!}>Bx!}>+{!}>0tO1Q9{!#M>$YFQ!}=5!zh/!z,/!yL3h!yL3f0!yK>Y!#W]%9kQ4SQ9u!s2$wO3O3Q3Qg03[3Q9jQ3P!vj$!%sg&3PO2O5O4g03\_!z#'yg03^H!#;0'!#;;08zQ8{!#cs$UQ2_Q9y!&[^+j!&[^09@p+0!#a3$h!&iF%86Q8vp+01ep+01dQ3Op+01bp+01aQ9RQ9EQ9<Q2nQ9BQ8!sz$_Q80Q8<p+01^p+01]p+01\p+01[p+01Z!v7$O!sm$!xu=|Q4FQ3cQ9y!wp%!s1$Q9|O3efL!u0$!tx-!to/!tl,!tZ$!tTA!tR$!tO$f3p+01Up+01!#>W+Rp!#>\:p!#Ze/9!sJ$!&^n1!&^i2p+01CQ71!&tC%!&o{&!$'J'f3O3S9}!s;$!'C5+!s;$~Q!'&J'!$Z{'S:0Q!';G'!$&V,S:1Q!'5Z'!%$d4S:2!sE0!%8I4S:!'+-,!$fs'S:!&x{&!$h-'S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2fJQ71Q9}Q:;f6!s1$~Q::f5Q71Q:0Q:9f:!s1$1Q:8f4!s1$2Q:7f@!s1$3Q:6fA!s1$4Q:5f;f!&RT'!s$'!&}L~!&}LZ3OJefIf=f>f9f?!$9:/MO4S:<!$9=2OO4S:=!$9@3!%i2~!%i2H!%te$!%%k&S:>!$9+':>!%goF3BQ1x!%t6$2S:?!$6|-!#5o$`p!&\b$!s_$!$5ZL!$5TA!'/m&Q1DQ3Ag03`Kf1Q1bQ1bf0Q7=g03bJS:@g03bd!s>%O2S:AQ1h!$Q7&!%ph$O2S:BQ1v!&dz$:CO2S:D!&&p+:@Q4?Q1xg03c;Q:AQ:B!&+e93c]!&+e,Og03d=!tG$WQ6F!s/+OBQ1hQ:C!#88%:C!%Mw$!yV-O!$?j4Q!$?j5!yPS!$?[2!#5,%!$lg'!$O<E4Q64!%>]-!u3$!$>F&!y>9Q:Df0!xhqO4O5i2{3MI!&jp${!s+$1g03d`!zO$DO2Q!}7%!}#f!vU`4!vJ,9QO2S:E!vMC!|Y$!sS$!vUs!v1~!v1O!y`$:E!y`+!%E4+!v1?OQ9Q!}b$Q3J!v9v!t1+!&@x%E!#>4&O2O1S:F!tF&e!sO,2!sL1S:G!sJ+!z9~!z9TM!v{C5g!vkw:FQ2D!vN&:G!s2&!v6l!$M[Z!$L\8:>!$MuG!$L2+S:H!#;i+H!$L;H!u'&26!#;u$f0!%>K$Q26Q:?!&Dt$!%WB0!$L&'f0Q5Up!#Fi&CO3!wtr!&1Z&p!#pR$S:IQ1x!s3$!&>X$2e!ts$!s<,!'8h$!x=q!#@aT!x:]K!%$/&=!$rv,S:J!xB,J!&%vG!x9$2:f0!';V,:?Q2:f1!s8&!#AA4]p!&sE$!x2r!wQ~!wQ~!#;b+2j!wQ0K!wQ,K!wQCS:L!|g1!ss%!|h/!s8&!wT/S:M!wW%\p!&}L$!wWr!|c/OO2!|J&O!'@M%!|Jm:LQ!u@'_p!&{E$!u@~R!u@+R!u@'fq!~f~!~f~!~f%!&5T'@!$^q'!$^s-!t&`!$oZ+!#3TRF!#3T2!&c_$!#3T4Yf}!x^sOlO9O4OBOBi2|3sfE!s=$|OBOB!s0'i2}4Heq!sW%}i2~2m!%5M$~i302STpB2130i312WM!s2$1i322MU!s2$2i333dSC!s3$3i343dH!ty$34i352HS!s2$5i364FRh!t{$36i374SSP!t4$37i384SSP!uo$38i393DIG!s3$9i3:3PAD!s3$:i3;3AP!t8%;i3<2BY!s2$<i3=3VA!wU$3=!tW'>4dHPQ!s4$>i3?9diet_hul!v<$3?!tq'@5Hl_st!s5$@i3A5Ha!s5'Ai3B5Hn!s5'Bi3C2CH!s2$Ci3D2MI!s2$Di3E2H!vl$3EOBO8!'Kj?3VQ3WO5fxQ2_Q3aO7ei3F2NX!se$F!'LMMt!'fB+!#uK,fn!#uHCP!':?+wO2ft!'L]/w!'^y/M!'>~9oO!'^y%!$_M%!'>{'!'>vAp!'>-+!&}q%t!|%$4!'>n4!'%C%!'>B$Q3]Q4|p!'dn3OOfzQ2ufyQ2wfx!#f$,7S:NeQ:Nei3G2L!zh%Gi3H3LZ!wo%HpB0138!s+$7!&[j$n200100001012!s/$00i3I1!sQ%I!s+$=!sQ=!sL-<!sLH0!sL+1!sL>6!sLH1!sLH2!sLHD!sL=i3J3FI'!v`$Ji3K2Hu!sY$Ki3L2XP!s2$Li3M2Hc!s2$Mi3N2Hw!s2$Ni3O3Hfl!s3$Oi3P3Hi4!s3$Pi3Q3FOK!s3$Qi3R3FRM!s3$Ri3S3FPC!s3$Si3T3A!sM&Ti3U2Hk!s2$U!s+$;!s+$5!s+$:!s+$9i3V3LOW!s3$Vi3W2F!uX%Wi3X2_!~$%XpB012!$&3$!%kw$!%ko$6!s+$7i3Y2p!u&%!&as$!yI$29!s+$:i3Z1!ux%Z!s7$>!s+$?!s+$@!s+$A!s+$B!s+$!#mU$!uC$2D!s+$E!s+$F!s+$G!s+$!z'$2!tu$2J!s+$!uf$2!'IV$!v4$2N!s+$Oi3[3x1!}q$3[!s9$!wG$2Qi3\3x1!vz%\!s9$R!s+$S!s+$Ti3]3x1!x`%]!s9$!v_$2V!s+$Wi3^2H!{Z%^i3_4fue!uv%_g03eA!#3[%!+sJ~!+sJ~!+sJ5OTeo").
Qed.
End PrintfCore.
