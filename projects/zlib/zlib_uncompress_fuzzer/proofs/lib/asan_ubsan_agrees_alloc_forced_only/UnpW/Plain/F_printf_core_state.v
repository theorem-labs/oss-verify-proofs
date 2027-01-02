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
Ltac2 kr_t_F_printf_core_state () := KReplay.lz_vm "#$[[I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!u|<4unit!tm~!tmA4finv!tj25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zP>Z01!s`>tC9!ucySpec6Prelim7zlength!uR82eq00!tSz6C!vw$<P!w2%model9conv_type!up~!up'4znthK!}'C1!tXz3Lib4Exec3evt!{;~!{;&4PImg5psegs!uG~6MState2MS!t3~5Frame3mkRC!#8\?7Z_to_bv!|o<3add!}R@3!sD@2!yRD2!|I~mon8PropExec7seg_rom!w;~3Mem7mem_inv!xJ~!xJ%5munch!#88~!#88=1W!uV~!uV&wmono!#3_~Step8rw_cells!vg~!vg?8hi!tN&!~j~!~j%stk!{b~3Mem8bytes_at!#;T~on<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!#6J;4list02I!yZ~Cells4cell00K!t6~!t6-1!w'~!w'59ssp_guard!w,B1!#31~!#31=9zb_!#E]7!to,3nat00C!#<a;!se%!~d~3Arr;u64s_!t9~!t9,4u64s!ue23Nat3mulK!vC@2!sEA!xR~!xR'=!#IJ%zfacts?!#IK'_range!tN~!tN8<!tN,ty!#LU8or!yq4!s@%8eq_ind_r!#CP~!#CP,6v_addi!#VZ@3Sem2w0!#F|@9bv_signedK!#Y&C1!sqAD!#Go%_obligation_1K!#P>:!ssB;bv_un!th%!#A8~StepD!t7'_!u8'add!#Lm~!#Lm$6w0_lit!x3E5alu64K!sN@5Instr5aluop01!#\cH4sext!zp~!zp/8alu!zr%!vv}8StepFast;sf_evt_step!vUHinstr08K!vUItree02!sSO!wW<!#_yA:fetch_word!#^/<bool!#cV-!sF82!tPZ8is_ec!#_W?prod!#bS<!w-6!tz>!sr$!z}CDecodeC:d!s-$_any!yk~!yk+8sf_congTK!vhY>!#e5&result01!#9@;trans!sD87f_equal!#WR;7add_0_r!#C#~!#C#=;z!#Ln$read!#N$~Mem2waC4!u|&9micromega;ZifyClasses7rew_iff!vK<6of_nat!#[?<mul!t2B5mkrel!wr9iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!#Cu'!t7C!sIA9is_nonneg!v-<>pow_po!sND3pow!#Aw74True!#i{=:pow!t'&I!v15:ZM!v<,!s_$!yl$!#ng-!#3U2list00K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#L=<!#rp$!t8J5!w+<8B!uN&!sH6!zY-CZ!sT$Checker_sound!#=2A1!sxA=!sx0C!z1<4find!#=}Y=ov_read_byte!#a@~!#a@>7fmt_rng!#F<Izext!#Jc@:bv_extract!#ki=N!#B}L6BvBase@le!vG%_to_wor!#;2~3Mem3zxb!t1~3MemAzext!vK'!uS$!vyA6!#M<~!#J\39b_add!#Ku}!#Cp/<sf_load_goal!#J^M6!sRHmsize!#x~~!u?,?sf_install!uG$I!#PyC4core00K!sOJ!#PwI9bvmap_se!x,~!x,,7sf_ref!x$O5!sRG;branch_cond05!upI6bv_ltu!#Kf~!#Kf21!|1~!|10!v,&pc!#D7<ltb!#GB76!#^n$!s_<4lan!#6S~7ZBridgeA!#[@'lit_!tC$!#JK;ltb_lt!uE89False!uH$!#c;~!#c;6land_M64_neg!#A[D6!sIE7!sIE3!x_=opp!#DrE3!#J<75!vd$!#J==!wI$ge!#9j~!#9j,5v_mul!#`+D7mul_div!#8KHulop!#8K{!u94m_mu!#5^NB!tg~!tg/7v_aui!#3@=6shiftl!~a~4StepF!#fx6_r!#jQDconca!#dj~!#dj-7b!vL%!x7N2!|3~!|32!#D4~!#D407!#gj%!u~N:!#L9~!#L9=<states0!#^H$!{L;9add_assocC3!z0%7tactics<!#`w%_help!#QpH1!#;v~!#;v%Binr64_!#;|-!tD~!tD'6zr_litK!#S+?!#[Y/2!vQD5Psatz!#;W7!sO84!#;]=3Pol!#V^E!sp&2!u>N!#ZSF6!#F:S1!#F:Leqb!#>'<!sC?6eqb_eq!#Ae73no!#eK<7eqb_neq!uLT3!#H`Ns!#F2=eb!{:~!{:'=!tU%_zero_r!#A%=eb_le!#;N~Exec6evt_eq!tUAgt!#6K~!#6K=6u8_li!tL~!tL@7S_STATE".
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


  (* [comment removed for export] *)
  Lemma L_STATE : S_STATE.
  Proof using HF.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_state ()) [] "#,=:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1S1=Q1:O2Q10Q11Q!tI%>O1S1?!sc%3LS1@!sD'!tq$AO1S1BO1pB1!ua$Cg003nS1Dp-0!s:%g0055S1EQ1Eg005Sp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg007RS1Fg0082S1Gp,2Fpp,1Bp,2B!u8/!u-m!t|Pf4OJg009nS1Hg00:IS1Ig00:eS1Jf3O2g00;CS1Kf3g00;_Q1E!sp%O2S1LO2!sG$=JS1MQ1@Q1EO1g00=dg00?YS1N!sR%f4O2!s?$AAS1OQ1Ef3O2O3!y_+AcS1Pg00CGS1Qf8g00E4S1Rg00FYS1SfPg00H>S1TQ19g00HdS1Up,1qg00IAS1V!{j2Q1;!yi&WO1!s$-2S1XO2S1Y!yE,fOfNfMQ!t$'I_S1ZQ!{3&;Q!|N%[O1S1\O1S1]!sk%^!sV%Q!sQ&!s%z!|Z&_O1S1`O1S1aO1S1bO1S1c!uK,S1d!s1,e!ue0!s$4S1f!u7%g!u7'V!t5%2S1h!s9%f6O2f1f0fJ!sI-!v&%2Q!tZ%i!sq%j!s^%k!v&-!s9&l!s9-!wL$mO2S1nfIfHfG!sB'UQ!x1$Af7O2!sP$!tV$O2fEfDfCfBfA!sP'JO2S1of?f>f=f<OOf;!t--!x`/2!vX'2!s2-;!s;-!vs,pO1S1qO1S1r!s7%s!v@'tO1S1u!vV3vO2S1wf:g00J=S1xQ1:O1S1yf9g00J_S1zQ1QO1O7O3i202a3pB1120i212a2!s2$1f3Q!~[~!~[[8OJQ!~V$LNS1{Q1Qf9O2!s8%N5S1|g00O\!u+31q!t0&2APO6S1}!tD$f9O3!s`%QUS1~Q1Q!s=2S<S20!t1$!xj%qQ!}p0!yn%2!w:%2S22g00Te!vB&!v>m!v4&O>S23O4!th%VeS24!th$!uO$Q1X!s@'XJS25!s@&1Ag00Z2S26!#5X%1!sL'[`S27!sc$!vy,!ul$Q!ug&g00]TS28g00_IS29g00_iS2:g00aQS2;!#4/'c9S2<!#6'%e0S2=Q2:O1O3S2>O4!st'Q2<Q29Q2:Q2;!uG,1Q!sT-?O4O2!s$/Q1P!wA&RQ1SfQQ!#5\/PfOfNQ1^Q1gQ1h!#5g&!}Y'8!}O$LfKQ1kQ1lQ1nfJ!~+%fF!}f,f@!}Z%OOf<!}XC!}I+s!|t-2@!s,%A!s:+2S2Bf;Q1yf:Q!|q-f4Q!zj%;!zj$Q1|Q!zB'<!w=%!z=-<!wO/<Q22Q!xf&Q!xa%<!xa0Q!x\%<p,1AQ!xW2Q27!sT$!xR9<Q28Q!wl-<!wl$!wN6!t~0=!t~4=!s{/=!t~5=!t~7=!t~;=!t~<=!t~2=!t~7!yL&=!yL&U!yL1TfSfR!yL,Q!yL1<!yL$PfO!yL,NfMfLfK!yT7OOf@Q2Bf?Q1yf>!x\00!vO/?!vO4@!uL/@!vO5@!vO7@!vO;@!vO<@!vO2@!vO9!tj0A!sg/A!tj5A!tj7A!tj;A!tj<A!tj2A!tj5!x9&A!x9&Y!x91XfWfV!x9,U!x91@!x9$TfS!x9,RfQ!#3<$!xA5OOfDQ2BfCQ1yfB!x93!v;,C!u8/D!v;5D!v;7D!v;;D!v;<D!v;2D!v;7!sS'E!tV5E!tV7E!tV;E!tV<E!tV2E!tV3!wi&E!wi&]!wi1\f[fZ!wi,Y!wi1D!wi$XfW!wi,VfU!}Y%!wq5OOfHQ2BfGQ1yfF!wi2!tl%G!v#5H!v#7H!v#;H!v#<H!v#2H!v#5!tA'I!tA7I!tA;I!tA<I!tA2I!tA1!w@&I!w@&a!w@1`f_f^!w@,]!w@1H!w@$\f[!w@,ZfY!|`%!wH5OOfLQ2BfKQ1yfJ!w@3!uj$K!uj7L!uj;L!uj<L!uj2L!uj3!t&'M!t&;M!t&<M!t&2M!t&/!vl&M!vl&e!vl1dfcfb!vl,a!vl1L!vl$`f_!vl,^f]!{c%!vt5OOfPQ2BfOQ1yfN!vl3!uS$O!uS;P!uS<P!uS2P!uS1!sd$Q!sd<Q!sd2Q!sd,!v7&Q!v7&i!v71hfgff!v7,e!v71P!v7$dfc!v7,bfa!zZ%!v?5OOfTQ2BfSQ1yfR!v737fS!u5<T!u52T!u5/!sK'U!sK2U!sK'!uX&U!uX&m!uX1lfkfj!uX,i!uX1T!uX$hfg!uX,ffe!yF%!u`5OOfXQ2BfWQ1yfV!#4q7W!tt2X!tt'g00eP!y#'Q1Mg00gQS2Cg00h0S2DQ1B!yH/2S2EQ2D!#XI-2FO3S2Gg00hP!vd+1Q1MQ2C!sQ$Bg00j;!sA,O2S2Hg00k_g00l6S2IQ!s%7g00lUS2J!#Q70O1S2K!s}$:!sx+2S2LO2S2MO3S2Ng00m4Q!#Yf'YO2S2OfXfT!#Ae%I!#WS&7O1S2PO1S2QQ2OO2Q1IQ2O!#Hx&!#Hc$`!t@%R!s,%SO!#['$o!t--ZO2fYfUO3g0111S2TQ1MQ1EfY!so$[O1S2UO3Q!s>22Q1<O1S2VO1S2W!sF5;!sF&XO1S2YO3!sC32Q1pO1S2Z!tg%[O3!#4x$g011KS2\Q1:g011iS2]g013WS2^g014<S2_Q11Q2ZO1S2`g014dS2aQ2`Q1Jg015GS2b!s4%O2O3S2cO2S2dO2Q1:!tQ$:f0Q1oO3i221bpB0122S2eQ!t?$Q1o!sM+Q2]f0Q!s`%oO3!sP%!sM'!#XE'J!sH$O2Q2eg016:S2f!sn%O2S2!#Z8'Ug016TS2h!s4$!sB$i!s_&S2jg017>S2k!st+6!tP'j!tI$e!t_+Q1o!t`,eQ!v0$93S2lO6g01:\S2mg01;DS2n!sC%<0S2o!v+$9Q2cO3S2pO3S2qg01<[S2rQ2^Q2`!sA$!tD,q!u}%eS2s!y&$>KS2tQ1Qf]Q1Sfu!~d1tfsfr!~d,q!~d1\O2S2uO2S2vfpfo!~j,nfm!#3G$fi!#6%$!~z,OOf`Q2Bf_Q1yf^!~j'Q2aQ1>!#`4,!#Q>-2Q!y}%wO1S2x!|y1yQ2bQ1>Q2y!x~%zg01@;S2{Q2n!s{$=Q2Y!sJ$=Q2Y!sJ%|!s?&1J!s?&!yc%Q2cO4S2}!tT$4O1S2~Q1Rg01@gS30Q1:Q!s+@g01AT!#\[$31Q1OQ1:faO2Q31O4!s5%Q1kO2S3!s9/frO2S33!sn'!s^'i!s^&S34!sP'!w[$O2S35!tI1!sY'm!sY+6!t<'oO2S37!sO3e!sO+8O4O4S39!s?&uO2S3!uU8!sa&Q1n!sb+;!s9'gO2S3<!t33g!sO+=O4S3>!s=&tO2S3?!u79k!sY+@!s8&!ue$A!sN3c!sN+BO4S3CO!vA$y!wc=!u4+l!s`+D!s9'^O2S3E!t13h!sO+F!wE-t!t^$G!u49!t&,H!t&&2vO2S3I!sO3d!sO+JO!xK+Q1YO2S3K!u5>f!wB,L!s['hO2S3M!sO3f!sO+N!y}+sO2S3O!t#9j!sV+P!s8&!yO$Q!sN3b!sN+RO4!yQ%SO4S3Tf`!#\23;Q!#[a/3U!~N2O7Q2fQ1@Q1?O1S3V!t1$?Q2zO2S3WO2Q1MQ3Vg01BAS3XQ1QQ2BO2Q3WO3dQ2fg01CCS3Yg01CcS3ZO2S3[!sZ$Yg01DCS3\Q2zO1Q3Z!sW%Q1@g01ECS3]g01EcS3^Q1EO2S3_O1S3`Q1OQ3_g01FOS3aQ!sD$Q2}Q2~O4O2S3b!ta&`g01FoS3c!t,&bO3dg01G`S3dQ!#p1%1IMS3eQ1DQ1R!zT=!s+%RQ!~m'3OQ3PO4S3fQ!~A,!xX&f0O2S3gQ3N!yI,f!yu$h!su1;Q3<Q3FO4S3iQ!~&,!zQ&fqO2S3jQ!z8%!|D<DQ3EQ34O4Q!{S,!#3Z'!#8M-]!#Kc%!#3O$Q!z};3Q!yM&kQ3MQ3=O4Q3?Q!}o%S3lO4faQ3Uf`Q1yf_!#DK,2i231tpB0123!#:U$f0O5Q!#:K&!z6$!yo4!#9?A!#c`+!s;/2Q!#@6%3m!#9P'3n!s,%oO!#Ce23p!#9j%3pO2O3S3qQ!#9e-!tI%2VO1S3rO1S3s!#9\&ZQ!st$2O3!sQ,2ZO1S3t!sI&3t!#:#+3uQ2~!yY49!xE->Q!#6J43I!ye&AQ3B!xU-SO4!}]6!}c+@O1S3vO1S3w!u^,xO2S3y!}p8!}h+3!yj$z!}h'Q!}c%3UO2Q3zO3dQ!}N'Q3\Q3q!}I/!}+'Q!}#+!ui$!}#%{!}#'Q3c!s^&{!su$!|u&Q!|p?!|Q137!|G'!|=,!|+/!vY+g!zf&|Q!|33!zc&y!zc6!z^'m!xp$vQ2pO3S3}Q2vg01JUS3~!t,$}!#E++2u!#v#$40O2S41Q2vQ!sK6hQ19Q2vO2!#@+$2Q41Q2r!t0$!#CX$Q2k!sq'O6g01K3Q1EQ!}Z'O1S42Q40Q2ug01KPS43Q2uO1O6O6O5g01L1f^p!#su'f\g01N4S44!sL$S45f>g01OVS46Q2N!#IT$g01P=S47Q2HO1S48g01P]S49Q1mQ47Q2LO1S4:O2S4;O3S4<g01Q:S4=Q2C!ti$MQ2CO1Q47!su%O1Q2CQ2Cg01Q_!s9%Q47f1!sI$f0O1!#Jt$2Cf1f0O3g01R<!s1$2O3i241y!wA$4i251x!s1$5S4>Q2HQ48Q2f!st$8O2Q2MQ4;g01R_!t=%!t\'!$,p$1SEQ47!s%'9g01SeQ2KQ1m!sj&1mO2S4?Q2LQ4:!s~':O2OBO<S4@f3O4Q4<Q46Q2G!u;+Q2EO1S4A!s1$FO1S4BO3S4CQ!v'?4>Q2EQ4A!t3'AO2Q2FQ4B!s7'BO2O<S4Df5O4Q4Cg01THS4E!t0&FQ1IQ1J!sM$S4GQ4E!wX&H!s?'!wa$I!s?$!tm$J!s?'AO2S4K!s?$!xH$L!s?'8O2S4Mg01TmS4N!#3?&!#}/$4O!#6d+2X!#3:%4PO2S4QQ1K!sf$OO2S4R!st'PO2!s?%g01UUS4SQ4O!s<$S4TO2!$2U$!$2o%4U!s['!si$Vg01V2S4Wg01VNS4X!s`%f1O3pB0000i262Ha!xt$6S4YQ4VQ4W!si'!t'/!sF$ZQ4NQ!u6&8O1S4[O2S4\Q!ty,[!ty'Q!tt&!sH$]!tt3^!t7&!t_&[!t_,!tY'_!tY1]!tY3`!zJ&2=g01W2S4aO1g01W^S4bQ!s3&X>S4c!zl%X\S4dQ1Ef2O2f1g01Y:S4e!yV$O4g01YXS4f!$1Q%1Z6S4gg01ZZS4h!s;'[ES4iQ1FQ1Fg01[dS4jg01\DS4kQ!sL&Q!sG'Q!sB%hS4l!sB:]LS4m!ti%^7S4n!uD$JO2S4og01^ZS4pg01_AS4q!sA$3O2S4r!ty$_dS4sO7S4tQ!t,9Q!t$$Q4rg01`DS4uQ!sk&!zA&2O4Q4sO7O7S4vQ1xQ1FO1Q4vO8g01`!uD-jO2S4wg01aMf0f2Q2f!#DV$b?S4x!#9^%!s6$_f0f2O2Q4x!#C]$cK!uF%f1O3O4S4yi274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!x{$:i2;4__x!#9$$;S4z!#45&!}W&f0!z3$f0f1O2S4{!#`S$!sA%!s8$|Q1Kf1f2O2S4}!y_0:!s+$;S4~f0Q4BfgfcO3i2<7__arith!t]$<i2=7__sat32!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A5cstr!sh%Ai2B!s5$1!s5$Bi2C!s5$0!s5$Ci2D4cstr!s4$Di2E4LZB!sB%Ei2F3LU!s3%F!u_,\!uz%\Q!$9g$eQ!#Yh$45O2O8Q!$9p$4bQ1BO1S50O1S51g01cjS52Q1Qf^Q45Q2IQ2J!#gd$OQ50Q29Q1BQ1TQ1A!#^U+\!#Zv$=!sq&3O3O2O3g01doS54!sK%p,2HFf]Q!#;J$4<Q4@f4!#8>-4CQ4Df6O4!s0$FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4QQ4UQ4YQ4ZQ4\Q4^Q4_Q4`Q4zQ!wv'hfdO!wI%<!w`%!wU%!wJ%!w?%!w6%!w,%!v|%!vt%!vl%!ve3]!ve%]!ve'!#jh$!#43$!uy+]O2S55!#5@$55!#DE,8O1O1S56O1S57!vF%\Q!#]9%!#Iw-^O2S58O2S59Q2dO2S5!$D_$!$>^$:O1S5;Q1@Q50Q5;Q!wh%af0!wg11:g01fnS5<!wf$9g01gYS5=!s1%hBS5>Q1Ag01h`S5?f0O1O4O3S5@O2S5AQ1yi2G2bsn10112500021112G00!#Ky/2h!t+$!xr1_O2S5BO2S5CO2S5DO2O2S5E!#aE&S5F!#aH258!#aH&!sB&EQ58!#=f%!ub6!s_%f0O2S5G!um-!u-$!u$65EO3i2H1z!tO$HQ2\Q51!{+?^!u%%HQ53O3S5IO2!sW$!t[0f0!t>;S5J!tA&I1o!tA$IQ!#eq&i`S5KQ5HO1S5L!xD&5;Q3gQ!v?,Q2f!t7$!w-45H!#P%$S5M!#6^$!sL+5LO2Q5MO3eQ!x_'Q!xZ$Q!xU$Q5?Q5I!xQ%g01kCS5N!tS$O6!vr&`Q59!vh,f1O6!w^&1JO2Q43Q58!sT$!#Gp159O2!#ej&5OQ2k!x9+6!x&9`Q5O!wxGM!#f@%!sh8:!shKg01m4S5P!ty%!#Jc$5Qg01mYS5R!s9$!#fF-5;g01oJS5S!t7&Q!t7'!tP$@!we$GS5TO5S5U!ts0!s5$Q5;eO3!#SQ%`!#MY6!s+/J!#WK+:Q3HO4Q!#bc43A!#MS$5VQ37Q3FO4O4S5W!#Vw%xO2S5X!sZ1!#WR$PO4S5Y!sM&wO2S5Z!t%3!#Vx5_!x6%[O2S5\!tG&]Q3O!#OO%O4S5^!#X+?@O4S5_!#X/,kQ5\Q3=!#Wo@j!t9&`Q3M!#Xp%!#P`'6Q33!#XX%S5aO4O4fcQ3yfbQ1yfa!#WEA!s%2!sA2;Q3r!#W+35b!s95c!#W?%5cO2O3S5dg021;S5eg021gS5fQ3Z!#Vy%!#Vq'1ZQ!sq$!sW$g!sD'!#WZ&3s!#W7&5S5h!#W7/!w$5!vo2!w~&B!~x/f0O2!#S:%2S5iQ5CO1S5jO2!wB-!v\+!#WT2;Q!#WD+O2S5k!v{2O7S5l!#WD/5dO2S5m!#WD2yO2Q5m!#WD25d!#WD@!uv$O4O2S5n!#WD-!s^$5nO3dg022SS5oQ1Q!tb'faQ!~4&[!~4$!}^,TQ5j!vH$eQ3]g024GS5pQ1CO2S5qQ3aQ!s4$g0250S5rg025YS5s!wy$:Q5gf0!zc7!s+/8!}m,hQ36!}m/5`!}\$!|9&t!}5&yO2S5u!sk1!}\%!|=$vQ!}y3!}R8`!#8I&w!|<&xQ3?!xM&O4S5y!}O@HO4S5z!y^,5VQ5w!#3V%!}O=3!t9&{!}O$PO4Q!#3M+L!~v,S5|!tT$5fd!w\&3y!z\'~O2S5}O3fcQ1yO5fbO4!zg&5!#\Z%5lO2S5~f0g026IS60Q5~O1O;!#>F&BQ1E!$&2%a!|5-!uf4!uU2!#;^%GO2S61!u`-!tz%fdQ5k!tb$fb!$%o-!#>_&!#7h/!}IK!uh$5BO2S62!}14S63!}4$!|m4!#e1K;!#5&?!#eR312Q1aO1S64!#4|/65!s3/6O!#5D267!s958!#5W%68O2O3S69!#ep3qO1S6:!#5R+!sl$!#eh+!#5m-!tB$!sA&2`!s8$5O1S6;Q!$#i$6;!t3%<O4S6=!#f'55W!|@,5Y!zQ,5]!|F2!yR$VQ1;Q!$'O%6>!|Q$6?O2!#:q'Q1yQ63O4S6@!#5r5!#5u$vO1S6!#q/'S6!xQ$C!#5}3!#5z/69O2S6D!#5z15kO2Q6D!#5z269!#5z@!u~$O4O2S6E!#5z-!s^$6E!#f@D5tQ!#41'!#3x-5xQ3g!#3L'!|aH!vA&!#GQ&`O2S6FO!{W$!|s0S6G!|v$6C!|v5!#f]062Q!$&N'6<O3O3S6HQ6?!#f>%6H!#EL2!|m$!x;%Q6?Q2r!si$`!sc$Q2kQ5B!sD%6!#o>'`Q!xM$!w{4!#>w<;!|j:!s>2!s;2;Q2w!y:%I!s,%!$45,S6K!|g1!s$5S6L!|y'L!{l%Mg0285S6Ng028aS6O!|`&!|{0K!#oe21`O1!sF-J!sF-1!}c&P!#>@/!u;,]!tX'Q!tc,RQ2bQ6PQ6R!tc%SO4S6T!}Q&!vw$3YQ1:g029SS6U!wi$?Q1kO3S6V!#?V5!v];2!v7>WO2S6X!ss6!}O/YO2S6Zn010!s#$20000S6[!}`BMO2S6\!}`26CO2Q6\!}`4M!}`BT!}`+]!}`0MO1Q6]!#@\$:@S6^!}bW!#5616F!{l&S6_!#9g'!#5%%!}3$f0!}2;4!wy%Q6V!#=I%6CQ2oQ6!s2%SO3O3!s?,5}O3!vs-101Q6[g02;mS6`Q6VQ6BQ6WQ6YQ2~!y>$S!#jz%!w|%a!s4'YO2O9O4Q6VQ3Y!#af$f0O2S6b!w#&!yR&_!yR$f0O3!tt$!sA-!uq+!#4-'b!~i,!s[+!#>l$d!#~gEF!#CS'5uQ5V!#NB8?!#A=$6cQ37Q3H!w%%OQ1:f|O2S6d!sW1!#Ca$L!sJ+{O2S6e!s{3!#Ch5c!#Ch$!t]%!xX2!ue+cO2S6f!xe+gO2Q3PO!$#^DkO!$#^-!uQ+O!uQ&h!t?06f!tW%@!#DM@:!sc&iQ3M!#G0$!uh%zO2S6j!sO&5`Q3h!#G:%O4O4fg!z8%f1Q6XQ!}c3ffQ1yfe!#Bq-i2J1KpB112Jf1!x{Ba!x{1S6kQ4xO3!#sz&Z!#3}0!#871!s%kf!#4s:!s$AS6l!s73!#Mx%1EQ6m!#;A%1kO2S6nO3S6odS6pQ6o!#GO%6!#m<$!#k;$2=^S6q!sZ'!vF4d!vF&S6r!y^%s!}>%t!vM$!#G'$f1Q6mf0!#Xh$3YQ!su+!z3$6mO2S6u!sV$g02>;S6v!tT$s!tT+Q6qf0!sO&w!t#/0g02>WS6xQ6r!#<i,!s%-!v%5yO2S6zg02?5Q6rO1S6{!th/6z!t7&|!x_%!#lq+!tX'1!uX%}!sF&Kf2f1!#l[&S6~!#lr$0!#nu&Q6q!sG%S70!sX$S7!%&3%Q71Q1Kf3f2!sd'g02@j!sc%f1n20!{7'1!{8$000i2K1m!ur$Ki2L1n!s1$LS72!tu&6~!{E$!{K%LS73f0Q6x!ww0f!ww&Q!v#$74Q6mf1O3S75Q1KQ!s6$O2g02AJS76!#5V%h!#5VEHQ!$A-0}O2S77Q6cO4S78!#5c55X!~S%79Q37Q5V!#5c+p+01AO2S7!t12;Q3<Q5{!sM/@O2S7;!t%3!#5i5g!#5iFgO2S7<!{6%7=!sV%LO4O4S7>!#5l@6h!#5l75Z!uZ&?!tB07<!t&%k!#5l?5u!sc&@Q3MQ5`!vy+~O2S7!$Am&6iQ6jQ36!#5j$S7BO4S7CfkQ6XfjQ1yfi!#5Y-Q!|j&xQ7=!xp$!yO$K!|l&!|d'Q1UQ7=Q4]O2S7Dg02Ai!s6$!#pt,>!#pt4@!#ptX1EQ2=Q4aO1Q!#|@%Q!#|0$!|B$EQ!#{u%Q4g!#yz8!#{\7!#zPAn!tD$QO2S7FQ4pQ4r!#zI%!#{0B!sS$!sd%S!#z~,!#z{+!t\Ug02Cf!s-%DI!tl,4OO2Q19O3S7GO2Q4pg02DlS7H!tW'!sL$!zi%IO3S7J!u9H7JQ4uQ4o!u1+O8Q4wQ4ypB2127!s+$8!s+$9!x|$:!#5T&IQ2Q!#5+$If0!ut%!#{E%g02EOQ4]O1Q1Uf1!tb&K!#te$7K!$55%!#{S-f0!}&,rO2fHO2!#vZd!#m@$KQ7D!{2$!zl0?!zl5A!zlXp-0p-0!zr8c!w_$!s+%!$'w$f!s<'7Ef1!s;'O4O4!s4/!{FD!x<@H!s+,!$&Z$2VO2S7LQ7IO3Q7GO3!x]$!yB%m!zp+!zn,!|cm!|X%7L!t1&g02ElS7M!sX7f3O6S7N!tV-!sN:4O6O8!z`Ci2M4__p!$'K$Mi2N4__p!#4z$N!wv,1KQ1UQ1Uf0!#;E$4]!#?b%!{D,1O2f2O2f4!$2b-!$'E,M!s+$Nf0g02FPS7OQ1I!{/,sO2S7P!|$$Q7Pf;fIO5!{<e!s+$J!|-&Ji2O1H!s1$O!s7%!s+-O!uh$J!#?\&kQ3ZO3Q!#C^9Q6t!sF$!#C#9u!sc&!#Bg4w!s]/0Q6zQ!#Au-|!s^%!#Aj2}!s=&I!$/C$!#Aa%7QQ1I!$/s$!sO&70!sO$S7R!#AX&RQ1If2f3!#AX,Fm!#AX>!#QI$!s+$5S7S!tY&7Q!x%$4!s+$5S7TQ75Q1IQ6mQ74O2!#Zy%hQ!#<#$Z!#<#1!#e-E!#W,0!$]Z$S7U!#EL'7V!#E]0O1S7W!#Z?%7WO2O3S7X!#d:3rO1S7Y!#Yu+!sl$2O3Q2|!$Ja$7Z!$Ja6!s+$!#BR-!#BA$!#??'37!#??%[O4O4Q7:Q!#@m&7BO4fk!#cB6!s%/tO1S7\O1S7]O1S7^O1S7_!uP+2S7`!#?`3!#Xu/7XO2S7a!#Xu2ZO2Q7a!#Xu27X!#Xu@!uy$O4O2S7b!#Xu-!s^$7b!$JqK!s+/6!#FJ'7AQ6iO4S7c!vl-@!v`$|!#F/0BO2S7!#To66h!w&%!#Cd1!#Ez5h!#EzFhO2S7e!#QR%!#Ds'S7f!#EwAc!#Ew-79!#Ef0e!sq$!#HR%!#Ef:6!#|L%7gQ3M!#HV$!#HI43h!sK&hQ6e!#Gd%O4S7iO4flQ7`fkQ1yfj!#f@;1o!$&:$7jQ1o!#f5%7j!u~,2i!$ME&!v9,J!s9'2r!sf$!$MU+!sA'6O5!$/^&2GMQ1oQ1lO2S7kQ2eQ2gQ!$jX$!sx%49Q2i!#RN&l!w+&!$l6-7k!s5%g02I:Q19g02IdS7l!s}&4S7mg02JP!t5'!$k`'7mQ2s!$'\'i!w+6!y}5!}Z'dQ!xP'7!zN$n!vl7!#4W<!#dU4!~//;Q3nO1S7!$XY47p!s95q!#4f&q!#4f$rg02L=Q7l!#4h%2!#4`-p!#gw/!sA0!$Xy316!#h:-3mO1S7sO2O3O4S7t!#5@%!up$!#4O2;Q!#4/+S7uO2S7v!z$4!#420rO2S7w!#4217`O2Q7w!#423r!#42At!#42'x!#42/rO1Q7x!#42WL!#42+;Q7hO4S7y!y3-gQ3g!y3'!#42'CO2S7z!sn1!#42$cO4S7{Q!#4O2!#457i!#45,S7|!#48;iO2S7}!#48+!#3E$S7~!#48Ai!#48/@!#480}!sq%`!#48@e!tk%80Q3M!#6_17?Q6d!#5l%O4S81O4fmQ7vflQ1yfk!#4#57m!$bX'!#3%%LiQ7vg02NXQ!$zL$12!$`~$82O1S8!zq$83!#\_02Q!%T`+S84O1S85Q2bQ83Q85!|7$86O2Q3tO2S87O2S88!um$!$zq&!{84!}X02Q!#pT+!}B-89O2S8:!$@^'8;!$@^287Q7u!vr$8;!$H9%8:!#6<-87!#5B%7v!x6%S8<g02O8S8=Q7uQ87!#4p,8<Q8:!#5`+88!s5&!#lN$7vQ2oQ1>!#5j$P!s1$83Q2`Q86Q1T!$}l'5O3O3S8>g02QWQ7vQ86!t2/>Q8:Q1:!$:^+j!xt6!{s3!#6$&S8?Q7zQ!zC'!xm;!#6$3!#5n1!#6-08!$%/,S8@!wM5A!#5i%8A!xX%Bg02SF!#v_5!sc$2O3!ui$S8C!#CE5!u7%!uP&!}i-!}@+!x-$!|{%!u[,S8Dfm!#C?6;Q7^O1S8E!t~+2S8F!{t4!#5s/8BO2S8G!#5s2vO2Q8G!#5s28B!#5s@!u[$O4O2S8H!#5s-!s^$8H!#5sWk!#5s+:Q7?O4S8I!x~,80!x~/J!#5v+DO2S8!#3Z1!#5v$iO4S8LQ!#6;2!#5v7j!#5v-8MQ3g!#4^%!#5N@7!#aY/7g!t%1!#6S&jO2S8NO2S8OO2Q5{!#5^@d!tS&PQ3M!#Ci$!yE,9Q7!#e,&O4S8QO4S8RfnQ8FfmQ1yfl!#5a5!}2$!$q;,jQ!ym$!yF4Q!$30Y!s>;!s%$2P!|a/S!s3/TO!}%4U!s95V!}<'V!}<%W!#Mg/!}=0U!#?b/!sA0T!$2s28SO1S8XQ!$2s$8X!t'%YO4S8Z!}vW!#89;;!vH1!s5%\!uR%[!ue3!uk'\O2S8]O2S8^!~s4!~p6;Q!~h1_!~hBWO2S8`!~h28FO2Q8`!~h4W!~hB!#Ni'8a!~h0WO1Q8a!~h9!zr%_!zr=!#JV$8:!$1p+8Y!#9W$bQ8]!#Ja%8b!#Ja,h!sK$:O2Q!%n+5bO1S8!%kZ-8d!#K5089Q!s9&2r!tE$`!t?$Q2k!sA+!#K5-T2S8eQ8]!%0|$8!%8m$!#>3%8]!#=P+g!#=P3\Q2i!#=#$hQ!sE8!#Ld%8g!#=o&]O2Q8hQ8=Q1JQ8\!#<C$!um2!yA$i!t%+j!u-$!t9&!#<q'j!ti$!#=}'f!s5&!w1&!uB$3S8kg02U_S8l!uU'!sg,k!s9$!#=Z,k!|21JQ!#7-'!#6u-8MQ8^!#6L%S8m!{0&QO4!xr7!#L\\12Q6IO1S8nO1S8!#Ld48!#Ld48!#Ld&8!#Ld$8rg02WNS8s!%9>51ZQ8p!#3h<!#Lg'|O4S8t!#Za;!#:r18^!#Ig&8KQ!v;2!#>75!#>:$]O1S8uO1S8v!uD+2S8w!|^4!~U1rO2S8x!~U3_O2Q8x!~U4!#M4A8!#M4'8y!~U0rO1Q8y!#>?V5V!#>?+dQ79O4S8z!vK-P!#M46EO2S8{!st1;Q3<!#=0$!#>V2!#>97k!#>9,!zh${!zh%|!#>9A?!#>9-80!#>98kO2S8}O2S8~O2Q6h!#>9?7!#`R%9!#Lq$iO4!#9l,@Q7A!#?z'S91O4foQ8wfnQ1yfm!#>66kQ8]!#Lq+Q8eQ8O!#32$9!%G`0!#4,'}Q8\O2S93O2S94!#4v'95!#4W3NQ8!#3s$96Q!sE9\!sE%7!sE$fQ1:Q97O2Q96Q8=Q8\Q8N!#4y7OO2!t%+8Q2k!t9+!#45&98Q97!#4v+92!s5&!#4v%!uX$3S99Q8l!uf'!sb,9Q97!#4q/l!wP6!z42!}Y-{Q!y+'!wF;!#4nZ2Q8nO1S9:!#4S39;!s95<!#4f%9<O2O3S9=Q!#4a:!sd$!$M@8!t:$!#4a'9>!#4a<!v-1!{N%94O2!v6=!#@05!#4Y-9?!zu4!#4Y/9=O2S9@!#4Y2wO2Q9@!#4Y29=!#4Y@!uP$O4O2S9A!#4Y-!s^$9A!#4YW`!#4Y+zQ7@!$=o-90!#4V6FO2S9B!sq1!#4V$?!v_%!s@0!#4V7l!#4V1!#3S$!#4SA9!#4S/P!#4S8lO2S9C!t'$6c!#4P@!$gW%9DQ3M!#6b17gQ7;!#6<%O4O4fpQ9?foQ1yfn!#Ci<~!}f$Q94f0O5g02X:fmQ8}fjfaffO5Q1MQ51!$kb%mQ44Q1UQ93Q1VQ2PO1S9EO2O1!$y3>fjO2Q!$xx&Q!$ui3Q9C!#5K%!wi$GQ2_Q2`!#JG+1;!s%3!$X@19HO1S9I!#Jh%9I!}H%JO2S9KO2S9!$q=,!$n%1o!$vS/!$n$:!wx/!$uf,!w{%MO2S9N!y/$!#7S'O!#7429FQ9K!xL$9Og02Z>!uj%Q9E!%Z`&!u~&1!$Q^=!s;$!#Kx;9PO2!t9'E!w/$!#y]$!#b9-mO2S9QQ9PO2S9R!#yu%!v45pQ!$vsG!v5;!t4$S!|9%S9T!$_Z'6v!y^,!#4N'U!u&$Q!xo&U!u2$S9VO2S9W!tR/!$wC$1f0!tr+!sg,!uU'nO2S9X!uU$O2!sc,S9Y!tR&Ig02ZaS9ZQ2C!tZ/9WO3!tg29RO2S9[O!$hG+!s-'9Z!z~$CQ5!&A|&9\!sc'O2S9]Q9]Q9WQ9[!#<c&\!#|e%9]O2!se$EQ1:Q42Q42Q9VQ9RQ!$F=%:!sO&42!$071DO4S9^!$0:2FO4S9_!$8'i!$7y-!$/BK!$5F&8\!z0$!s3%!z=%g02[>S9`!sQ3!wd$3!$5k'!$5:C!|''1Uf0!t6$!t-$!s5%!sr%!$4k4xO2O!%0$$!$4i`8O8Q2fQ2C!yc+2O8!#56/9M!#5/%S9a!$|B$MQ51Q9a!yr,[!zH,!}K%!%$$19S!%#k$9b!%#k-5J!|n<n!|i%O2S9c!{?'!#3w%5KQ9SO1S9d!#5I+3gQ!sN+!%#`&9T!#<u$!%#E'9dO2Q9T!%#E>9b!u9&5N!t3$O6Q9Yf0O6!$/M$Q9V!s3-!#E&19GO2!#5X%S9eQ2k!#5h'!%#+9nQ9e!#41]k!vA,f!%#N;nQ9L!t2F!sh%!#kQ$9G!#X]+9JO3S9gO3S9hQ5R!sB$`!s<$!uK+!%#M$nQ9h!$tm,O5S9iQ!tf/!s5$!%#A/n!#>:6!s+-5{!#A4'8KQ7gO4S9j!#A7,D!v809UO2S9k!#D\+!#AJ'GO2S9!#HO1!#AJ$9O4S9mQ!#Ag2!#AM7mO2S9nO2S9o!#AS-c!#M=$p!#AVA@O4S9q!#AY+9!xE19Q!#AL$i!#AL@;!#AL%rQ3M!#CX180Q7:!#C2%S9sO4S9tO4fqQ9?fpQ1yfo!#JYA!#<y12!#=69!s>'9H!#=,-u!#=@4v!s95w!#Jm&w!#@K$xQ5eQ!%#^-!#Jp/v!#JU$S9y!sD7u!#Js%9JO5S9z!#Js;!yH85iQ9MO1S9{!yE,9lQ!x4'!vX&1!#J{1!#J~$uO1S9|!uM+2S9}!w#2O7S9~!#K-0xO2S:0!#K-19?O2Q:0!#K-3x!#K-Az!#K-&:1!#K-/xO1Q:1O3dQ!%#K0o!~6'kQ9gO!%#K/9{!vH$eQ!%#;,Q5rQ!%#1'9y!%#1C6h!}],{Q80O4S:2!w;-r!|\2Q9X!#Td%!}b6HO2S:3!t41!}b%@O4S:!wm$!{|2!}b6nO2S:5O!#L4/!|i$S:6!}_BgO4S:7!}_-!#3l1X!u,%!#YWA:!}_%:8!}_$9O4!#3j+8PQ7d!#3>&:9O4S::O4O5fr!wm'?Q5}O3fq!%#Q$p!%#Q39~O2S:;f0Q60Q:;!%#L+flQ1!%#K&o!{u9!w`261!wH':3Q!v:'::O4frQ9}!tQ$fp!#Mk,!%#@0!#7g6!#7H<flO2S:<!xc+S:=!}''S:>!}--!|_4!#s8B!#4f1!#4x:d!#4:,:?!#4M3:!#}24:!#}2&:!#}2$:B!#rt/!#X4-:@O!$3s:!t:$!#rt/1dO1S:C!#O2%:C!t'%DO4S:E!#4x/!v6%!v~0!#9;<1Ufl!&Z$+O2S:F!#9J/9sO4S:GO4S:H!#555;Q!#5,/:I!#5,3!#5&/:BO2S:J!#5&2}O2Q:J!#5&2:!#}~A!um$!#5&$K!#5&-!s^$:K!#Y2J!#3~<fm!#3u,S:L!{V/!sh0!~Y13g!~I-:9O4!|$$:I!|$5!#Vm0:<!#Ay+:DO3O3S:MQ:F!#sX%:M!#Dj2!{~$!x&-Q:FQ2r!sn$`!sh$Q2k!xL0!$~S+nQ!x=$!wv4Q2!%nkW!s2&q!{g%N!{z5O!s95P!|5'P!{0%Q!|51!%nb,!sd$!#a^,!sA/N!|543!$=&$!s4,!t,%RO4S:S!#>15!#3X$!x+&!#C^DQ9n!t#-2S:T!#C`3!#5h%!|C$U!#>R8!vT'7\O1S:VO1S:WO1S:X!v>,YO2S:Z!|^BQO2S:[!|^2:IO2Q:[!|^4Q!|^BS!|^+\!|^0QO1Q:\!|^E!|0%!s2&!#<d-|!#<;+!|LD!#4K1m!#4K0]!#<6/!#;P$^!|n%Z!|nC9o!|n-R!|n%_Q:T!|n'_!|n39oO!&gD/Q:TQ2r!sn$`!sh$Q2k!x}1!|o0UfqQ!x/4!#Go<;!s872!}>4!}27!#~}/:`!s3/aO1!s$AS:b!}?'b!|8%cQ6NQ!%0<'!#:N/a!}?01ZQ1W!$G$-!tI$!sF&!%04/!uF/c!tN3dQ!%01$:d!tN%eO4S:f!}`&!vd$!%'6%U!x$$FQ1nO3S:g!%Aa+!#:--!|Q/hO2S:i!%/:1:j!|bBcO2S:k!|b3ZO2Q:k!|b4c!|bBf!|b+l!|b0cO1Q:lO3dQ!%/5=!|_<!#4I9:5!zm/!#FG3!#4F%!|>$f0!|=;!%/E&:g!#E2%:Z!%/E+:e!%/E,:Z!%/E6:jQ6`Q:gQ:YQ3xQ:h!%/@%:!%dh$EQ3xO2!s1&:h!%/=%:gQ3YQ!%/31:]!xY$!%/3>fo!#;G/!sU+!#FN$r!#p<D7!#KO+:3Q9DO!%/,67z!#Hi%m!#>]/p!#KT7KO2S:!#Fd1;Q3<Q8P!sM/JO2S:o!x?B!#Ka%q!#460!xG-79O!#pvC90O!$x967!$<z%:p!#6r2p!#6r0qO2Q7!%/6@8K!sr&rQ3MQ80!u_/IO2S:s!sR&9rQ8{Q7?O!#q>&uQ!%/9&3yQ!}b3ftQ1yfs!#Jj-i2P2K!&u'$P!%/:9fn!y&4S:!%'e$Q4?Q!#df%!%,+'nO2S:uO3S:vdS:wQ:v!$hL%:uQ!$gm+!%,#2fq!&z^,:x!vH%yf0O2S:z!%+y01!%+y7!vu$1mO2S:{!tj%!#nT$:y!tD/f0!sJ&|!%+t/Q:xg02[eS:}!s1%][S:~Q:x!#j:/I!$sK4K!${9\9Q4ag02_ES;0g02`1S;1!$xT$`ZS;2!s1%a!&#1$!v8+;3g02adS;4!sj$!#gR&S;5O3Q!s;&JO2S;6O3g02bMS;7O2S;8!t>%Q!s/9!#kg$O3!s$%S;9!#kr7!$s07g02c9S;:!$|rUrQ9`!$|:&UO2S;;!#kr&!sudWO2S;<!sulYO2S;=!$~`J!s^,[O2S;>!$|X+7O7S;?!$~j^Q4oQ4p!#oP2!y6-@O3S;A!tyH;AQ4uQ7G!$~HO!&U;'0Q!&Uk00Q!&U[00Q!&UK,0Q!&U6+S;B!%tX,Uf1!u5/CO2Q1KQ;CQ4]O!$~s3f|fR!$~hi2S;D!#3K-:x!~w%;E!#3C$72Q73f0Q1Ufs!to/FQ1!%5E$;G!tw$F!s]$Q!%5@'v!#;iEg!%5@0p+01LO2S;HQ:m!#;v79l!#8]$;I!#;v/t!#;v7OO2S;J!si1;Q3<Q:8!sM/NO2S;!$;9A!#;v&u!#;v;8!%CwE:p!#;v79B!uK&L!#;v2t!#9f-O2Q90!#;s?:!%aR%;MQ3MQ9r!u\/MO2S;N!sR&:rQ:sQ80!#;s'yQ3yfxQ1yfw!#;Z-!#8C/L!#8C4N!%+hZQ!#8F&Q;0Q;1!};$5Q;2!s/$3Q;6O3O3Q!#7X$O!sP'!s/8!#7X2P!%,]2!%,W1!s<37E!%,[0O4S;Q!%,`e!&16%qO2S;RQ;@!%,U-1!%,UL!#7XV;RQ9`Q!#9;`!sj&<!sjf!#8}H!sS&!#8r0!%/;+NO8S;S!#7>B!s+$M!%-e-f0!|Q,!#4O$!#7>'1!#7^11!#7^11!#7^-1!#7^,f3!$,[%;T!%/?4f0Q7Op+01@f;fUO4!#7Jf!s-$P!s+$O!s2-!s8+012P!#7g%:!%-K$Q!#EE::z!%-4-!#Dq1:{!sc%!#D^4:|!s]/0Q:xQ!#9+,;E!s^%7SQ7TQ;GQ1IQ1mQ;F!&/t-2^!$8s/!%'S$!s/$O2O3S;UO2S;VO!$H257YO2S;W!$7R';X!$7R&!&hr2!sf$!sP,!$7y21J!sH$O2Q;X!$2G%;WO!$Ww,2i!sG&S;Y!${{%!s6$!$G0&;Y!t+$!&hU0!tC+e!uZ$lO6!&LP&^!#[]+;U!#4M$ZQ!&h9'!s9$!t$+ZQ;W!$H2/w!#826!s+-80!#<'';NQ:r!#;v-;M!#;e/uO2S;[!#;h5PO2S;\!t'1!#;h$pO4Q!#<&2!#;[:v!#;[;!#:N$O4S;]!#;^?mO4S;^!#;a+!#=u0Q1Ufu!#;P2D!#;P@s!#;P%_Q3M!#>-$!#=y48{!sK&`Q:o!#=W%S;!%}$$zQ:ifyQ1yfx!#rVb!s%2!&$m,S;!&$g4;c!s95d!#_-%;!#]^$;e!#rV;!sd$!#_-,J!sA-!&%0%Q;UO4S;f!#i#/!wf5!wU8;WO2S;g!wD-!vM%S;hfz!ws'!$$00:WO1S;i!uC,jO2S;k!vz2!#^h1;eO2S;l!#^h2iO2Q;l!#^h2;e!#^h@;!#^h';m!#^h-!s^$;m!$L8V8P!}2,KQ;`!}20_!}20vO2S;n!}26QO2S;!#ZE1!}2%mO4Q!}L3!}2;w!}2=D!}2'p!}2@rO4S;!#wm,;MQ3gQ9r!|nAo!|I&r!|n$!#34/;LQ:n!~Y&S;s!|]${Q;kfzQ1yfy!#jd5;ZQ;W!$pz,wQ!yf$!y<4!#iYB!}>2!sD4!%?+&S;t!|s3!s$3S;u!}''u!}'%vQ6Ng02c]S;w!#|E5!sy$!$V182xO!#i3-7s!#he%!%1H$S;xO4S;y!}F&!up$!%qp&dOS;zQ19Q;[Q;WO3S;{!|t9!ue&!'TO2;|O2S;}!sZ4;Q!}H/~O2S<0!#iC1<1!}YBvO2S<2!}Y2;kO2Q<2!}Y4v!}YBy!}Y'<3!}Y0vO1Q<3!#iC;!{A5!{02;!{0/!zJ'f0!zI;!#hp&;{!#hW%;k!#hp+;x!#hp,;k!#hp6<1Q6`Q;{Q;jQ;|Q;~!#hp%;x!#he%;|!#hp';~!#hp%;{Q!#hp-!x_&n!x_$!#hp0!sA%!#3^$x!#?[%!#hc,{!#4gD9r!#4g+oQ;M!#Sk7;H!~;%<!%Aq/fyO2S<5!#4x5TO2S<6!sl1;Q3<Q;L!sM/SO2S<7!t;3!#5,8z!#5,;:pO!#SnC;I!#Sn7:n!uN&8Q;gQ:m!#58?;N!sS&9Q3M!#81$!u@+RO2S<!z0+_Q;KQ:8O!#SR&~Q!#hG&;}Q!|f3f}Q1yf|!#hG0Q2K!$M$$Q!#hG'!xY/w!xY&S<;!%pH-7Y!|9%!s1$!#fz%;WO2S<<O3S<=dS<>Q<=!#I{%<<!#ID'g02e<S<?!#hG-fzO2O2S<@f0O2S<A!#h707Y!#JD,!s_+!x{%YO2S<B!#h7-<@!#JW+<?f0!sJ&C!#h7/fzQ:}fzQ:~fz!#Ve/R!#Ve4T!#h&[!#f?NQ!#boE!&_fC!#b#QS<D!tu$BQ1HQ!&]K%!#a#5S<Ef0p+01Ff[!#a,k<F!xA-fz!wl&G!%qb7<?!%qb%<H!sF&MQ1Ef2f1O3S<I!#Rn%<J!s>&1f0O3S<K!sd,!%qn$<L!%qn$<M!$Y+%<M!sX&3f2O3S<N!%WB'eY!%WBCK!s+$LS<O!t}&<J!%qj/<Pf0f|Q7Y!tt%Q!t9&|Q7YO3S<R!#c2'p+01@!#6;D:r!#c54UO2S<SQ<4!#6H8!&N/%<T!#6H/}O2S<U!#6H5XO2S<V!sl1!#6H$!#`Z/!~C$W!t;3!#6H8~!#6H;;L!#6HD<8!#6H7;J!uN&XQ;gQ;I!#6H@!#DZ%<YQ3MQ;_!u@/VO2S<!&>&&<9Q<:Q;!$wS%O4S<[p+01CQ;}p+01BQ1yp+01A!#c$;U!#3A4W!#c$^!#3D,!#aJa!#]t$!#a4$7Y!#a44!#]qR!#mb%7YO3Q!#\t?If;f^!#\tmQ!s+$O!s2-!s8+012Q!~O';!#[W$!#9w9Q<A!#\t0!#9V0B!#\t-!#9C/C!#\t/fzQ!#4r-G!s]%!#4h2H!s=$g02f9S<\Q<I!+&$'<]Q<\Q<KO!#<c&<L!sR$S<^!#4M&^!sH$N!sY'g02fR!%dbK<_!#4F&]!%db/<`Q<Q!t#$RO1!#La$!#40$!{V'<0!{V8!$7HN2!#J=6!sG482!#I|'<!$76,S<!#W>3!s$3S<!&Y7&<!&Y7$<dQ6NQ!#M17<b!#W;;<a!#M1/1!%dV7]!tI3e!#MW%<e!tI%fO4S<g!#MW%!vc'!#I@%zQ19Q<U!%6f$<hQ!&?U5!vD':V!t,%!#M1+<jO2S<k!#M12l!#4=9!#M7/<dO2S<!&YF2<0O2Q<!&YF3<!&YFA!uT$!#M7$!&YF/!s^$<n!$7TA!s+5;!$|y+<ZQ<9!#:\-<Y!#:K/~O2S<o!#:K5YO2S<p!t'1;Q3<!#9'$!#:e2!#:>9!{_$!#:A<I!#:AE4!#:A-<TQ;gQ;M!#:0?<:!#:0%qQ3M!#<J$!#<=4;!$3@%<rQ<7!#;s'O4p+01D!#Bl$C!xq&B!#PW<!z='2^!#PI'<0!#Pb+<f!#Pb,<0!#Pb7lQ6`Q<hQ;~Q6WQ<j!#Pb%<fQ!&Bc'<j!#PZ%<hQ!#PZ4<o!{d$!#PZ;!{+$O2!sK,!#AK'!y`GM!y`,pQ<T!#A>7<6!vj&s!xt/p!%lZ%<t!yt6\O2S<!&_G6<!#AA/[O2S<v!t>3!z%<C!z%=r!z%FX!#AD7<!%97%<wQ;g!{d$!z:?S!sS&xQ3M!}0%!uC+ZO2S<!tM'<YQ<ZQ;_!z6/GQ!&BE,!#4F2p+01F!zP&E!#Po0R2K!#9s$R!#Po6!}:+oO3S<z!#Pr-1J!#Pr'1JQ2iO3S<{dS<|Q<{!#=n%2i!#=7,!#Pb/!w7&O2S<}!#J[$~!$9v1J!#Pe7tO!'<w$S=0!#Pe/}Q!#Pe0!sJ%1!#Pe/!}M%:}!s-&~!s-%!#DS-Z!#DS4\!#PnX<DQ!#NV&Nfc!#NVk=2!v2-!u6%!u`%3!v+%<OQ<P!tE%!'0?&S=4!wl%!s;'O3S=5!#LN/H!~%E<4!#LN4]O2S=6Q<s!~69V!{3%=7!~63!&\'$!~33`O2S=8!sl1!~3%q!sM/_O2S=9!t;3!~3<G!~3<<!~3Gw!~39W!uQ&:!~3$X!~3Ap!sS&;!~3$Y!uC/^O2S=!'ZS&<xQ<y!~T$!s$%S==p+01KQ6Xp+01J!}u&I!#LQ;]!z|5_!#LQ_P!#LQqo!#LIi1J!#LIBQf;ff!#LImR!s+$O!s2-!s8+012R!}I'!$%w$Q!#5Y;~!$&?1!#5:-=0!#LI/!#5#,=1!#LI/!~U%!~h-=3!tE&_Q<`Q=4Q<\Q=5!#J]-HQ!yb'<k!yb8!#pLK!#z|4!s++8!#GA'=>O1!s$AS=?!#JA%=?O2O3S=@!#pQ$g!$mm'W!#J$+!sv$!#JC817!#JC22!t,$A!#I}%=!$o5$=BO4S=!%lv&!v''!#pY&geS=DQ19Q1h!#;/$=EQ1w!#J&3;Q!#Iu,=FO2S=G!#Iu1=H!}a:!#Iu/=@O2S=I!#Iu2kO2Q=I!#Iu2=@!#Iu@=!%lg'=J!#Iu-!s^$=J!#IuS<9!#88'=<Q<x!#8'-=;!#7r2G!#7r7aO2S=!#5f1!#7r$wO4Q!#842!#7e=H!#7e<X!#7eEs!#7e-=7Q;gQ<T!#7T@y!#7T%LQ3M!#9q$!#9d4<!&P>%=MQ<v!#9?'!#Be$L!}W%K!xq&J!#Iu;!z0+!#Iu-!#sY,=B!#Iu-!#sY7=HQ6`Q=EQ<jQ1vQ=F!#Iu%=!'Qa&1v!#sY'=F!#I}%=EQ!#I}-=Ef0O3S=N!s3$N!#>S+L!yAFT!yA,KQ=7!#>F8!&R~%=O!yR3J!yR8dO2!si1!yO$=M!sJ/c!sJ3!yY>K!yY=q!yYE=:!#>@8v!uK&P!yj$w!yj@=!#LP%=Q!yj$x!u@/bO2S=!w-'=;!}%$Y!yf/OQ!#IM&1wQ!#3v2p+01N!z$&M!#IM0S2K5pB112S!#IM'=E!#GY'!s4%!#OW&f0!#GN+2f0g02hRS=S!'Sz%1ZQ1bO1O2S=T!#I9&hO2S=UO2S=Vg02hoQ1hO1S=W!#:2+V!#JI-!&Wi$M!s1%Q=UO3S=XdS=YQ=!$<^$EQ=U!#;7,SQ=Tf0O2S=Z!#J406y!#;x-SQ=T!&^_$=[!#nY7=S!#nY%=\!sF&I!&a=/=]!&Fl$!&a=+=S!#nM%=^!#nM$=_!#`~%=_Q1I!&a=1j`!#nGJ!th&=]!#nD-f0!#]l9!s%~!s%Z56O1!s$~!s$6S=`Q6y!#L0$aQ1IQ!s6$O2g02k@!#4R%P!#4REs!#L#4eO2Q=O!#4\7=8!sR-!#4Y+NO2S=b!#4\5h!#4\8!$$k/g!#4\MO!#4\0S=c!#4_,=M!#4_EP!#4_7=9!sl%;gQ=:!#4\@!#]r$Q3MQ=;!u=/f!u=+=QQ=RQ<x!#4V&S=dp+01SQ1wp+01R!#4@%!%<F'O7S=eQ1RQ1S!vR$!+-Z/!v@$!t-$!wa$!+-c'Q=bQ;WQ8]p+01b!+-R'p+01ap+01`p+01_Q=cp+01!sK$\p+01[p+01Zp+01YQ1op+01Wp+01Vp+01Up+01TOOp!t{CfQ2fQ1DQ=e!#4f%DQ=eQ=fO3ep+01I!tg%O2!%LN%S!#J<,!s22012S!#6}+!#IW&!#6}3!#IV'2f0Q=VQ!#6H0!s]$!#6';Z!#Js0!#5y0[!#o_7=\!s=%4}!#5_&gQ4{!sC'^!#oP$=h!#5P&h!&pM$!&U5-lg!#oQJ!#5P&g!#oN-Q=aQ1KQ6yQ=`O2S=i!#W6/!~5$!yj'=G!wm:!#R\1e!#R\4g!#R\[!&am3!$Za$!#Rc_!&`m%yO2!$ZL+=`!#x>4!&_K92O6!#S3AMp-0Q=if1!#Rw,!#Rq$f;!#\ph!{<'!{T?n0112201!#Ez$f0!%Yp%!sP%2O!t+%!#SVA!sj:R!sj0!#yeA!sj:Q!sj'OBi2T3sf!uS%T!s+$!$XVA!sy:P!sy,OBQ9Ng02mGS=jflQ!%`3$!%_{[!$3i~!$3i;!zX%57!&pG,!$nrF!$3n0!'c6$!#Z@-f0fwfMO!&mYkP!%YB%~O3e!y$&Ti2U3RD!t1%U!s;'!s-,!s85!s-$!&eo'!&f%8!xd:!sJ%!xd$Q5DQ=jQ5BQ!'i$0_!#4O/6!#4O48O!'i$bjffO!'i$o_O2Q1Kf_!'i$+!w5-`Q5l!w50V2RG!s2$Vi2W2R!sz%W!w0,i2X2TY!s2$Xi2Y2T!}y%Y!sv&Z!#>S$fr!+F+0q!+E\$!+F+&!&0F'!$3|$YO2O2fmfl!+E~+!+Ex7!+Qt$OOf]Q2Bf\Q1yf[!#94-ei2Z2LU!t_$Zi2[3LZ!u+%[i2\4SSP!#T^$\i2]4SSP!&nw$]!#;=$!#;;'10121!#;;,Oi2^3VAA!s3$^!sSE_2BY!s2$_!sRE`2ST!s2$`!sR+1!sR;a4FRhi!s4$a!sTEb2WM!s2$b!sREc2MU!s2$c!sREd2MI!s2$d!sR=i2e3FI'!w@$ei2f2H!#MI$fi2g2C!ug%gi2h3Hk!#@s$hi2i2F!s~%ii2j2_!&pz$ji2k2t!+,d$ki2l2!sV&li2m1Q!s1$!'0c'n2fc!s2$ni2o2F!+:<$oi2p3x3!xW%pi2q3x3!uA%qi2r3x!#5D%ri2s3x28!s3$si2t3x27!s3$ti2u3x26!s3$ui2v3x25!s3$vi2w3x!#AI%wi2x3x2!tl%xi2y3x2!z&%yi2z3x2!tP%zi2{3x2!tP%{i2|3x1!tP%|i2}3x1!tP%}i2~3x1!t%%~i303x1!t%$30i313x1!st$31i322x!tv$32i332x!tu$33i342x!tt$34i352!'{m$35g02oE!,%s;!,7b~!,7b^Oeo").
Qed.
End PrintfCore.
