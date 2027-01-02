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
Ltac2 kr_t_F_printf_core_exit () := KReplay.lz_vm "#$C{I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!tm=uni!tm~!tmB4finvC9!tJx3Lib4Step8rw_cells!u[~!u[&4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!|5>Z03!wS~!wS?8lo!vF%K!{2A2I!ww}5Cells4cell00K!t6~!t6-5!uf<3nat!#4?-!sE71!vLB1!u<~!u</1!|U~2FP4frm!#3+~!#3+>3Fok!#4o15Logic3and00!|x<2le!|w@!vQ{6C!u,$5FmtFp7INT_MAX!we~3Mem7mem_!#6K~ib5Frame5munch!xx~!xx?1W!uV~!uV&wmono!#7%~!#7%>hi!#:I%!u]~!u]$3stk!zQ~3Mem8bytes_at!|u~mon<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_sspC!#H]?7Z_to_bv!ti~!ti59ssp_guard!#C[~Exec3evt!#F3~!#F3>POST!uV~6MState2MS!~d~!~d&mkR!#;i?!#A3<!#M-&2!~<~mon8PropExec7seg_rom!xc~!xc?9zb_length!#?p72eq!#Oj=3nat00C!vi<!t#%!#75~Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!tI~8StepFast;sf_evt_stepK!#W[C1!#6G@D!#6G%_obligation_1K!#V~?5Instr5instr06!sRHmsize04!#Jk<bool0!tFB!#XF&4tree02!sSO1!~GD!sH3!{_,1!#Z+:?!s<2>!tG$!sE+:fetch_wordI!unA0!v6B2!tPZ8is_ec!#Xn?prod00I!x^M!tz>!sr$1!#]RADecodeC:d!s-$_any!|A~!|A+?sf_install_load!{zA6bv_add!#_lH4sext!svA:bv_extract!#:,=N!z$M6BvBase@le_!#E\$to!y~$K!y>Y>machine_result01!x~A3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state00!yr~!yr0load8_direct!tB~!tB+=sf_addr_ztobv!#Uy;6of_natC!#5168eq_trans!zzA;bv_unsigned!#AB~!#AB,9b_add!|e$!#H5}StepD!uP'_!#;L&!~U$!vL67f_equal!sC86eq_sym!wM<9add_assoc!y2~!y2+6!y2$1!t9~!t9+7sf_refl!uM~!uM24!#@%M5!sRG;branch_cond02!#FC;4negb!#4sH6bv_eqb!v2~!v2+8sf_cong!x[~!x[,<sf_!vK&pc!{n85proj1!#m1<eqbC4!sC&4Bool!s'$=negb_true_iff!t#83not!s}<7eqb_neq!s`89False_ind!tH6>!tH$f!sH%ff!#6E<eqb_eq!z9N8!sRHaluop01!y@~!y@4TC!#=HC5alu64!#8:~!#8:,8alu_addi!xM=add_0_r!#:c;ind_r!t}~!t}/6v!t{%!#;y?9bv_!#;w%!#E=Dn!sKFnot!w}E2w!y_~!#ZT&6ret_pc!t7~!t7&;!t7%_fold!#>D~Step@!#>;&lit_self!vf~!vf'w1_lit!#3XM4!tc~!#^l$;stk_release!#6''9micromega;ZifyClasses7rew!#60?3mul!sjB5mkre!#B-87iff!#B/64Znat5Nat2Z7inj!#8}$!t3@6mkapp2!so+5!sn$8PeanoNa!#ZT+!t7B!sIA9is_nonneg!v-<>pow_po!sND2l!#;-<3pow!#`+74True!#xw=:pow!tG&I!vM5:ZM!vX,!s_$!ys$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!$'e=unit!t~G3!w#<8B!um&!sH6!z4-CZ!sT$Checker_sou!#C3,!sX8=!sX0C!yd<4find!|^=su!#Hs~!$-<$:cells_size!xFI!#=[~4Exec8evt_done!#cw9x!$>+3!s@,!$/I~!$/I%:StdioFile!#vm$!$6q6!$/E,1!#p?~!#p?=6S_EXIT".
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
  Lemma L_EXIT : S_EXIT.
  Proof using LO.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit ()) [] "#-Abp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%pg002;Q!th$2gS1;!t_$!tW&<O1S1=Q1:O2S1>Q10Q11Q!t^%?O1S1@!sf%3LS1A!sD'5!sa%BO1pB1!us$Cp,2Stg003nS1D!tV>4LS1EQ1BO1S1FQ!s%&!s?$lp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg006kS1Gg007Kp,2Fpp,1Bp,2BS!u5-!u'm!tyPf?OJg009GS1Hg00;0S1If@g00<]S1Jp,1qg00=:S1K!zY2Q1;!xC&O1S1L!s/'MO1S1NO2S1Og00=X!t@&!v-,f=f<f;f:f9f8f7f6f5O<O4Q1HQ1IfAQ!tB%Q!t=0;!s21!zC&PO1S1QO1S1R!tK%!s=%SO2S1Tg00?XS1Ug00@8S1Vg00A`S1Wg00CHS1XQ!s%gg00CgS1Y!tM,!tS'Z!s95[!s95\f5O2g00DFS1]Q1VO1O3!v%+B!v%8!ux%;Q!}9%^O1S1_!sy/`O2S1aQ1UQ1VQ1W!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,\!|=5b!s95c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s93!s$cS1m!sKE!s$~!s$vS1nf5O2Q!#5d,p,4SINKfCfBO2!#5q%Dp,2AP!#5;$g00DfS1of6O1!s^/g00FNS1pfFO1g00H1S1qp,1FfHO2g00IlS1rg00JGS1sg00JcS1tfEO2Q1sfEg00KAS1uO2O2Q!sN$LmS1vQ1IfH!s8'NTS1wg00P;!#=i21q!#<m%2APO6S1xp,2m0fHO3!s`%R4S1yQ1I!s=/!uP&H!#8C@!#;@%zO1S1{O1S1|O1S1}O1S1~O1S20O2S21g00S[!#?@%!#?<l!#?2%O>S22O4!u@%U[S23!u-$!uh$Q1O!s@'W@S24!s@&1Ag00XhS25!#?k$O1!sL'ZVS26!sc$!#?w+!v,0g00\JS27!#:o&og00^?S28Q19g00^eS29O2!xh/S2:!#<1'HQ29!s`+!u8,!sT0;O4O2!s$/g00`\S2<Q1Ig00b@S2=p,2St!xT3!zU$!#EU~!#EU%!#CT52APfGfHOLg00d<S2>g00eaS2?ffQ!v9$Q1OO2S2@!td,fefdfcfbfaf`f_f^f]f\f[fZfYfX!sZ%fGO2fWfVfUfTfSfRfQfPfOfNfMfLOOfKQ!w;'gFS2A!zV1!s%+!s8/}!~2&2B!~I62S2CfJg00gdS2DQ1:O1S2EfIg00hFS2FQ1IO1O7O3f8Q!}/%J!}/$Q1wQ!|_'K!yA&!|Z,K!yS/KQ21Q!zj&Q!ze%K!ze0Q!z`%Kp,1AQ!z[2Q26!sT$!zV9KQ27Q!z#-KQ29Q!ya5!t~2L!t~4L!s{/L!t~5L!t~7L!t~;L!t~<L!t~2L!t~7Q!{Z$Q!{U~!{U^KfLOLQ2>Q2?fjQ!{@0ifhfgff!{H7!{@&KO2!{R'!{H3OOfOQ2CfNQ2EfMQ!z7/0!x&/N!x&4O!w#/O!x&5O!x&7O!x&;O!x&<O!x&2O!x&8!tj1P!sg/P!tj5P!tj7P!tj;P!tj<P!tj2P!tj5!yl~!yleOfP!yl+n!yl1mflfkfj!yt7!yl&OO2!#6H2!yt'OOfSQ2CfRQ2EfQ!yl3!wn,R!vk/S!wn5S!wn7S!wn;S!wn<S!wn2S!wn6!sS+T!tV5T!tV7T!tV;T!tV<T!tV2T!tV3!yD~!yDeSfT!yD+r!yD1qfpfofn!yL7!yD&SO2!#<n:OOfWQ2CfVQ2EfU!yD3!vG$V!wZ5W!wZ7W!wZ;W!wZ<W!wZ2W!wZ4!tA+X!tA7X!tA;X!tA<X!tA2X!tA1!xs~!xseWfX!xs+v!xs1uftfsfr!x{7!xs&WO2!#:I:OOf[Q2CfZQ2EfY!xs2!wE%Z!wE7[!wE;[!wE<[!wE2[!wE2!t&+\!t&;\!t&<\!t&2\!t&/!xG~!xGe[f\!xG+z!xG1yfxfwfv!xO7!xG&[O2!#8|:OOf_Q2Cf^Q2Ef]!xG3!w-$^!w-;_!w-<_!w-2_!w-0!sd%`!sd<`!sd2`!sd,!wj~!wje_f`!wj+~!wj1}f|f{fz!wr7!wj&_O2!#7J:OOfcQ2CfbQ2Efa!wj36fb!vh<c!vh2c!vh-!sK+d!sK2d!sK'!w3~!w3ecfd!w3'p+01C!w60p+01Bp+01Ap+01@f~!wG7!w?&cO2!#5n:OOfgQ2CffQ2Efe!#;A7f!v[2g!v['g00j!|A+g00l6S2Gg00lPS2Hg00loS2IQ1B!|g/2S2JQ2IQ1D!s9&2S2KO3S2Lg00mO!xP+1Q2GQ2H!sQ$Bg00o:!sA,O2S2Mg010^Q1Z!sH$!sC,2S2NO2S2OO3S2Pg0115S2Q!xR~!xRbhfiOLS2R!xR&H!xR4Gp+01Fp+01Ep+01D!xx$!xk>!xa&hO2S2S!#65:OOS2TflQ2CfkQ2Efj!xg'g012eS2UQ1?Q2A!#VS,!#t$42!#Vn0!#s/4!s%%RO1S2VO1S2W!#bE,2X!#W72S2!#q|42Zg013HS2[!t^$ZO2O3S2\g014;S2]g014gS2^g015SS2_Q2UQ1=Q!#Xj%<O1S2`O1S2aQ2[!s?&!t3$!sl$b!sT1!#`g$2c!sQ-X!sQ%!sN$1Q1QO1S2d!s@$WO1S2eQ2[Q2dQ2e!sw%fO5S2g!sv$4O1S2hQ2>g0163S2iQ1:Q!s+@g016`!#Y{%jg017MS2kQ1:fmO2Q2jO4Q!s5%|O2S2l!s8-!y/$O2S2m!su'j!sQ&u!s`&S2nO4S2o!sV&,2gpO2S2p!tS1!s\&Q2S!s]+q!t0,AO2S2r!t03q!sQ+sO4!t_/HO2S2t!ub7!sa'z!sa+u!s],CO2S2v!sQ3s!sQ+w!t2/GO2S2x!t+9w!sY+y!s8&~O2S2z!sN3o!sN&O4S2{O4S2|O4S2}Q2E!wt=!sb'{!t2+~!tc,DO2S30!sQ3t!sQ'31O4S32!wP+tpO2S33!t/9x!s\+!ul-@O2S35!sQ3p!u>,36O4S37!s?%Q2!sV$8!u>?y!t5+9!s['8Q19Q!#b@+2!~e7;!sA7;!{a%3:O1S3;O1S3<!~23!~@23=O2S3>O2S3?!th3r!th+@!xg/FO2S3A!uC9v!sY+B!s8&}O2S3C!sN3n!sN+DO4S3EO4!v[%F!#D~&!uu1!uo12BO1S3GO1S3HO1S3IO1S3JO1S3K!uP+2S3L!#6Y1O7S3Mg017oS3NQ1AQ1@O1S3O!ta$@Q2\O2S3PO2Q2GQ3Og018IS3!#:X$CO2Q3PO3dQ3Ng019KS3Rg019kS3SO2S3T!sZ$Rg01:KS3UQ2\O1Q3S!sW%Q1Ag01;KS3Vg01;kS3WQ!zg%XO1S3YQ2kQ3Xg01<WS3ZQ!sD$Q2gQ2hO4O2S3[!ta&Yg01=7S3\!t,&[O3dg01=hS3]!tt$!u]%fjg01?\S3^!ve$@g01@AS3_Q2d!s7$fO3O3S3`Q1ZQ1Fg01@lQ19g01AU!s-%B3f0O1O4i202bspB0120S3aQ3>!#5~$C3S3bQ!uC$D;S3cQ1CO2S3dQ3ZQ!s4$g01DdS3eg01EMS3fQ1=!xk$bf0!~5=!s+$3DQ3C!#6[$3AQ3BO4S3gQ!#6%;8Q19fi!#Mn$!yc$h!zd,BO2S3iQ3@!#5p0IO2S3j!t='2Q2tQ!}h%kO4S3l!#4$B!#8H$S3mQ2mQ2nO4Q!#3D'39Q2rQ!#70$S3nQ38Q2|!{>$5fmQ!wT&C!{D'hO2S3oO3flQ2EO5fkO4O2i211x!w7$1Q3bg01F=S3pQ3MO2S3qg01GDS3rQ1IfjQ1O!#r6'fgO1!s3,f!s3/e!s3/d!s3/c!s3-!}%-!#?87!s2n!s%zzO1S3sO1S3tO1S3u!#5J>!s$?S3v!sKE!s$@2O1S3w!vy:!s%P!vRL!u&ix!#xv,3nla!y6-!$<u%!yG3!#}u$!sc$y!yb=!#Ek1!s21!#:C$z!thA{!zt,b!tS/3>O1S3|!tI7!zmkQO1S3}!tm<!s$;!u,$~!u,,!vk/f`!s3,WQ1\f_!$'u/!s$BQ1jQ3>Q3`fY!#9Q$!s^$Q2kQ1VQ3|O2O2g01I8S40Q3`!$&&4~O1O1S4!s'$2O2S43Q1JQ1Og01JjS44Q1jO1S45!sm$KJS46Q1:Q3!#l`%!sR%Q2eO2S47O2S48!s?&43O2Q!sS4g01KhS49!#:$$O2S4:!#H}$2Q48g01LRS4;Q2@Q2dQ2fO3g01NCS4<!t3'O6g01P8S4=Q!$F]$!t#$O1S4>Q47!uT+JQ1N!s~&S4?g01PUS4@Q1DQ4?Q47g01Q1S4A!sS%!sP$3O4O6!t+$QTS4B!s@$42Q1N!v~$N!sa$2O2O5O5O:g01S?S4CQ3qO1O;Q!#R,%RQ3FflQ!#?N3Q!#N|X2`O1S4D!y`1S4E!ys3S4FQ!#NN$4FO2O3S4GQ2]Q2^Q!#N?+!#N/,!sg$!sM$H!sD4a!#Mu&2dQ1t!#Me%1t!sU%IO5S4JQ2hQ2>!#;H&!#Hh,37Q!#FV1!#F>&!$,=+2S4KQ3@!#=d%EO4O4S4LO4S4M!#Cn5;Q!#CF/4N!#CF44OQ3NQ!#C9'4GO2S4!#C9'Q!#C4$3LO2Q4!#C4$!#Bw%Q3UQ4G!#Br-!#BU&Q!#BP'!ub$O4O2S4Q!#BP&Q3\!s^%4Q!s^$!#BF0!#=k%3>Q!#B<'4IO3S4RO3S4SQ1ZQ3a!v++!vA$bQ!#A^,Q3eQ!#AT'4H!#AT'!#?m-!#?/%!#?m-uQ3?Q!#NJ$xQ2{!#Ga$!#?K,3LQ!#?@3!#?;'Q3pQ4OO2S4TQ!#?1&3=Q2;Q1Y!ty,4Sf2!#3e4!$2`/!|{%UQ40Q4SQ3=Q1JQ3=Q44Q1YO1!~k+4S!#3@+!~f%3>O2!y{%2!sA,3=!s9'4;Q3>Q2d!vi$Q4<!sA+6g01Tk!s5$!#5Q$D!zi&O5O:Q4CQ4T!}T1!y{$!y\4!}TC;!}T912!~%:!sJ+PO1S4VO1S4!#Y^'S4!#Y\,S4!#YV44!$LT44[!~<'[!}>%\!~<4AQ1^O1S4]!~D-Z!~D'^!sL'!#Y@,4Y!#Y@+!#Y8$4XO1S4_!~Q&4_!sb%`O5S4a!~Q1!s+/o!#HY,qQ4K!#Fl%Q2tQ2|O4Q2EQ!~=%b!#O,8;Q3JO1S4!$EJ'S4dO2S4e!~H6f!~H1\O2S4g!~H24NO2Q4g!~H4\!~HBa!~H+h!~H0\O1Q4h!~H=2@!~H-`O3O3S4i!~ER^!~EM4K!~E2S4j!~H04N!~HCfO2S4k!~H+2!#CZ-!$=c,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#B:FS4l!#5V0ifCQ!#53%i!vT$JQ21!#534i!#AM/4_O2S4mO2S4n!{e'!sS94:!}&%2Q4nQ!#A8'4`!#5H$!sq&O6Q!#A-'4>Q4m!#@~0!sg%S4oQ!#@y%oQ4mQ!#@t+4_!#@t&Q!#@o%20Q20!#6<+20!#@o&Q4CQ4k!#6<1bflQ!}P4!#6<<!#6#7!sG2!s+-3zO1S4p!#5O-q!#5b2!s$3S4r!#5r&r!#4_$sg01VVg01WB!#A16q!#gg,=Q!#6-/p!#h&/!#7^$t!uN$LO1S4uQ2[Q4tQ4u!t7%vO4S4w!#5p%!v9$3R!#X\$X4S4xg01XRQ19!#mr,!|l'3O1S4y!#KaA3G!uX'!v5${!uh,|O2S4}!se6!#6C-~O2S50n010!s#$20000S51!#6T3!#6Q0sO2S52!#6Q2eO2Q52!#6Q3s!#6QAw!#6Q&53!#6Q/sO1Q53!#]@$Y?!#5s&p!#9W8!#[2-3hQ!#Dk%O4Q3jQ3k!#9W%jO4fmf0flQ2Efk!#v/,2i221ypB0122!we%Q4y!#6$&eQ3_Q4t!s2$vO3O3!s?-oO3!vZ-101Q51g01ZlQ4yQ4dQ4|Q4~Q2h!y#$v!#J=&|O2!s1'~O2O9O4!t=$R!v?$Rf0!u}&RQ4yf0O3S54Q3RQ5!#{8~!#{8dlfm!#{8%!#><4!s+/sQ2r!#`6%jQ39O4!#`3Al!#`3'Q4KQ2n!#_{0LO2S55!t67jQ2z!#_Y$56Q2xQ2y!s^/KO2S57!sR'~Q2vQ2w!#G6$!#`WA35!s|&8Q2tQ34!#`W/mQ30Q31O4S59O4Q!#l,:!#c0%S5:!zh$B!th/JO2S5;!sR'uQ!#bh'O4O4fp!z]%f1Q4}Q!}o3foQ2Efn!#~H-i232KcpB1123f1!ym+Q2_O3g01\]S5<!s<'xg01]8S5=!#H=$!#NK-5>Q5>O2S5?O1S5@!se$S5A!s`&5?!~?$S5B!$sd$Q5BQ5A!s2%g01]UQ5?O1f0O4Q5BQ1D!s%$r!sc'=f1f0O2S5C!sl$g01^6S5DQ2GQ1Df2f1O3S5E!$th'5FQ!sC+1!|,%GO1!ss,2f1O2S5H!ta&I!ta'I!s],3f2O3S5J!sz'g01^O!tT%f1n20!vs'1!vt$000!~x%!#AV%!u6%5F!vs$2!s+$1f0Q!vA$!t{%K!t9+!s<%O3S5LO1g01_0!}z~!}zenfoOLS5M!}}Fw!|A$!{'$NQ57Q2~O4S5O!~'BnO2S5PO2S5Q!~1,yO4O4S5R!{j,NO2S5S!|J9!#3D%S5T!#3G+!s^'MO2S5U!sR&5:!#k0&S5VO4S5WO4S5X!~=Ci!t,&YQ5;Q2uO4S5Z!~@,56!#mu'5[O4S5\!~C358!~2$4O4Q55Q59!}o%S5]frQ4}fqQ2Efp!$0{1!#8[$5>O2O1O2pB2123i241H!s1$4!s7%!z=$3!}y,3SO3Q!}t+5@!{W&^!}K,!}\%_!{h'_Q5^!{W+_O!}K-_!}K4C!sc$Q5E!}+'`Q5G!sC'H!t$&a!t$'aQ5J!t$+`1!|Y?i251m!uA$5i261n!s1$6!|c'`!|]$5!s+$6Q5KQ5L!#E-%5MQ!va$50!va2!#E-9!#Dn:!#P`-:O1S5!$o?%S5!$o5,S5!$o/45e!#Dp%5!$+c$5fg01`QS5gg01a=S5h!#Dv5!sn$!#Dv+2AQ5bO1S5i!sI&5i!sD$4IO4S5j!#SE/!zh/!y|85Q!y|0S5kO4S5lO4S5mfr!#SK6!ul%IO1S5nO1S5o!uU+2S5p!zY4!#Cz/5fO2S5q!#Cz150O2Q5q!#Cz25f!#Cz@!ua$!#Cz$r!#Cz-!s^$5r!#Cz$aiS5sQ!%,`$!#D$=!s+/31Q30!}v&tQ55Q3mO4S5u!#4DAoO2O2S5v!#4A'3!}j&w!#3a+OO2S5!$-2&5ZQ5SQ!~_%yO4S5z!#xLB!#6&&{!#6&&!#3Y,8!#@,&S5|O4S5}!x[4T!tV%!#;m$~!#5K$5UQ5V!#>T%sQ5pfrQ2Efq!#FT071t!|o$7g01cVS60Q5hQ5PQ4RO3S61!s1$6Q1:Q61!#Pq'fnQ1tO2S62O2S63!sJ8!#_w%5P!#_w+63g01d>S64Q5P!#_l,!su&!#QI162fng01enS65fnO1O6O6O5!~J-mfrQ!zR4!#_hE!s52!#_h@!sG%6O1S6!s'$7!~J&68!~W-69!~j46:!s95;!~}&6;!~}$6<!#_c63O1!~{,!sl$!sR$=!#_`5!tE$!#_`/68O1S6>!#_`%6>!sb%?O5S6@!#_`5!#<?',2raO2S6AQ5WO4S6BQ2EQ5lO4S6C!#3/5;Q!~w06D!~w4S6E!~z06<O2S6F!~z3pO2Q6F!~z36<!~zA!uB$!~z$6G!~z/!s^$6G!#_I4p!#_I56?O3O3S6H!#_I&2raQ!#_E@6=!#_E'!~,/!}D85v!}:0S6IO4S6JO4O5fs!t]&5p!#_H$r!#_H$q!#_H36EO2S6K!#_H%pQ21Q4lQ1k!t{%6HfI!#jf82ra!#jb$Q40Q6!$zS/5O1S6LO2S6M!#\f,k!#\f,6H!#\f/6>O2S6NO2S6O!s?&6M!sS84:!z0%2Q6O!#\f+6?!#\f'!sD$!~C2N!#\f0!sg%S6P!#\f%6PQ6N!#\f,6>!#\f26LQ20Q1k!#AX%6L!#\f-6K!#\f,5MQ!{4$!zm4Q!#vRD!#3$-!#k|E66!~T,Q!~a/RO!~t4S!s95T!#3/&T!}w%U!#3/6!x8$V!~l-S!#32&W!#326R!#323QO1S6X!#32&X!sb%YO5S6Z!#32/!~l%!#:S45Y!#3D&3s0eO2S6[!#G4$6\Q33!#;B$6]Q38Q5kO4S6^O4S6_!#?^8;Q5nO1S6`!u}+2S6a!#3]5b!#3]0UO2S6c!#3]16DO2Q6c!#3]3U!#3]AZ!#3]'d!#3]/UO1Q6d!#3]IY!#3]$e!#3]&3s0e!#3^BW!$9r15wQ6AQ5yO4S6fQ2EQ!#3?16D!#3?BbO2S6g!#3?2j!t]&6e!#3@:!#i\$!#3A'e!#3A-6O1S6hO2S6i!#3A&5!~g,e!#3<0XO2S6jO2S6k!#3<&i!sS84:!z:%2Q6k!#3<,Y!#3<+X!#3<4j!#3<1!sg$S6l!#3<&lQ6j!#3<-X!#3<3hQ20!$&m+6h!#3</g!#3<1_frQ!zL4!#?PK!#3<I;Q17!~a,!%8J,S6nO!#3%3o!s95p!#3<&p!~%%q!#3<53:!#?E/o!#39&r!#396n!#393mO1S6s!#39&s!sb%tO5S6u!#?E86A!#E}7!#WM$O2S6!#;m$S6w!#;p+xO4S6y!{]$^O4S6z!#?h7!#310{!#315|!#310qO2S6}!#312aO2Q6}!#313q!#31Au!#31'~!#31/qO1Q6~!#31ItO3O3S70!#31+1!#31Cr!#31'!~x%!#7=5{Q6[!#Yc$71Q33Q5|O4S72Q38Q6IO4S73!#3S0a!#3SB|O2S74!#3S2i!u#&70!#3S<1!#3S,70!#3S-RO1S75O2S76!#?n,i!#?n,70!#3X0sO2S77O2S7!$7}&76!sS84:!zY%2Q78!#3X,t!#3X+s!#3X37!$7V1!sg%S79!#3X%79Q77!#3X-s!#3X275Q20Q1i!#3X%75!#3X-74!#3X1zfrQ!zs4!#?nE!#3I-!#3XC8!~v$7:O1S7;!#30,7!$S~3S7=!s95>!#3V%7!#Je$7?!#3V6;!#3V-!sl$!sR$@!#3V5!tE$!#3V/7;O1S7A!#3V%7A!sb%BO5S7C!#?i0y!{R,!#?9$!{^5!#T`&!#d'$!#m#%S7D!#XT&S7E!#XW'7FO4S7GO4S7H!#XW;!vu$3HO1S7IO1S7JO1S7!$8S-7L!#3|47M!#3|/7?O2S7N!#3|2{O2Q7N!#3|27?!#3|@!v3$O4O2S7O!#3|-!s^$7O!#3|H7B!#3|$P!#3|+2!#3|B7@!#@/7!s80YQ6v!#D,$7Q!#XI'7RO4S7SQ2EQ!#3|2{!#3|A7MO2S7T!#3|2h!u#&7P!#3|<2!#3|-P!#3|-7O1S7UO2S7V!#3|,h!#3|-P!#3|/7AO2S7WO2S7!%A~%Q7V!sS84:!{#%2Q7X!#3|+7B!#3|'!sD$!#3|1W!#3|0!sg%S7Y!#3|&YQ7W!#3|,7A!#3|3UQ20Q1h!#3|&U!#3|/T!#3|0!{R$!zs4!#@VE!#3|N!$R=&S7!$95,S7!%^]47!%UY47]!#3y&]!~i%^!#3y2!#dE'2AQ!sg$!sM$_!#3t6[!#3t3ZO1S7`!#3t&`!sb%aO5S7b!$9M;!#nn<p!$2d$!#3n&c!#ng&S7dO4S7eQ6AQ6xO4S7f!{f$GO4S7g!#@Z7!#3\0h!#3\5i!#3\0^O2S7j!#3\17LO2Q7j!#3\3^!#3\Ab!#3\'k!#3\/^O1Q7k!#3\Ia!#3\$l!#3\+3!#3\C_!#3\'!#3%$!s2&2!#8-27D!#YE&S7m!#DV'7nO4S7o!#3\/7L!#3\BiO2S7p!#3\2g!u#&7l!#3\<3!#3\-l!$Qs04DO1S7qO1S7rO2S7s!#3d,g!#3d-l!#3d0`O2S7tO2S7u!#3d&s!sS84:!zo%2Q7u!#3d,a!#3d+`!#3d4t!#3d1!sg$S7v!#3d&vQ7t!#3d-`!#3d3rQ20Q1g!#3d&r!#3d/p!#3d1gfrQ!z{4!#YRH!#M9-!#@b@2Q3t!#36+w!#3C-xO!#3V3y!s95z!#3i&z!~^%{!#@d54D!#@d/y!#3n&|!#3n6x!#3n3wO1S7}!#3n&}!sb%~O5S80!#3n/7!#I83!#Y0$!#3t:4!#3t'81!#yZ'82O4S83Q38Q7FO4S84O4S85!#Y]:7JO1S8!#]5'O2S87!#3v488!#3v0{O2S89!#3v2hO2Q89!#3v3{!#3v@!u{$O4O2S8:!#3v/{O1Q8:!#3vI~O3O3S8;!#3v+4!#3vC|!$lQ7!#rZ-!#7l$3!va$<O4S8=Q6AQ7RO4S8>Q2EQ!#3v2h!#3vA88O2S8?!#3v2f!u#&8;!#3v<4!#3v,8;!#3v,2VO1S8@O2S8A!#3n,f!#3n,8;!#3n0}O2S8BO2S8!$lR&8A!sS84:!zo%2Q8C!#3n,~!#3n+}!#3n38B!#3n1!sg$S8D!#3n%8DQ8B!#3n-}!#3n28@Q20Q1f!#3n%8@!#3n-8?!#3n0!{B$!zs4!#Z+H!#3nL!s;$3sO1S8!$]{'S8F!#3P,8GO!#3c28H!s95I!#3v%8I!~f$8J!#fJ6;Q2`O1!#3{-!sq$!sW$K!#3{5!tJ$!#3{/8FO1S8L!#3{%8L!sb%MO5S8N!#@k5!#@,$!#3{%wQ!$/8'!#3{45!#3{+O!$/T'8PO4S8QO4S8RQ2EQ!#3{$S!#@k7!#3s0T!#3s5U!#3s/8JO2S8V!#3s187O2Q8V!#3s28J!#3sAN!#3s'W!#3s-!s^$8W!#3sH8M!#3s$X!#3s+5!#3sB8K!#3s'!#3@$!wD01!#85+81!#}r'8YO4S8ZQ38Q7!w+$[!#3s/87!#3sBUO2S8\!#3s2!$7c%Q8X!#3s<5!#3s-X!#@k-}O1S8]O2S8^!#3s,e!#3s-X!#3s/8LO2S8_O2S8!$k2&8^!sS84:!zg%2Q8`!#3s+8M!#3s'!sD$!#3s1_!#3s0!sg%S8a!#3s&aQ8_!#3s,8L!#3s3]Q20Q1e!#3s&]!#3s/\!#3s1SfrQ!zs4!#ZGH!#@cN!#3k-!%{N,S8!%{H48!$3?48!$3?&8!$3?$8f!#3k62!$`$$8g!#3n/!$3E%S8h!#3n6c!#3n3bO1S8i!#3n&i!sb%jO5S8k!#3n/!~w%!s2&3!#II+!#Y|$!#3t:6!#3t+l!$Fg'8mO4S8!{x$oO4S8p!$4&=7IO1S8qO1S8r!v@+2S8s!#3~5t!#3~0fO2S8u!#3~2TO2Q8u!#3~3!$4,A!v'$!#3~$v!#3~/fO1Q8v!#3~Ij!#3~$w!#3~+6!#3~Ch!#@s1!#@Q$!wB&QQ!$A&'8O!#Dq+xO4S8yO4S8zQ2EQ!#3~2T!#3~BtO2S8{!#3~2d!u#&8w!#3~<6!#3~-w!#3~-8O1S8|O2S8}!#3~,d!#3~-w!#3~0iO2S8~O2S9!#g3&8}!sS84:!zw%2Q90!#3~,j!#3~+i!#3~4~!#3~1!sg$S91!#3~%91Q8~!#3~-i!#3~3|Q20Q1d!#3~&|!#3~/{!#3~1pfrQ!zs4!#ZIH!#@sO;Q1{O1S92!#3S'93!#3`,94O!#3s295!s956!#4-%96!~n$97!#4-6_!#3~-!sl$!sR$8!#3~5!tE$!#3~/93O1S99!#3~%99!sb%:O5S9;!$m&<!s+$!$J\%!#3r37!#3r'9<O4S9=Q2pQ7dO4S9>Q6AQ8QO4S9?!{x$oO4S9@!#@n8!#3n-9A!#3n49B!#3n/97O2S9C!#3n2sO2Q9C!#3n297!#3n@!us$O4O2S9D!#3n-!s^$9D!#3nH9:O3O3S9E!#3n+7!#3nB98!#@n+!$4z,!#@L$!#3t%m!#E-+8l!#Dj'9FO4S9GO4S9H!#3n0s!#3nA9BO2S9I!#3n2c!u#&9E!#3n<7!#3n,9E!#Z[0!%Du$S9JO2S9K!#3s,c!#3s,9E!#3s/99O2S9LO2S9M!s?&9K!sS84:!zl%2Q9M!#3s+9:!#3s'!sD$!#3s09L!#3s0!sg%S9N!#3s&NQ9L!#3s,99!#3s29JQ20Q1c!#3s%9J!#3s-9I!#3s0!{?$!zx4!#ZXH!#3p-!#@sB!#3k-O!#3E-PO!#3X3Q!s95R!#3k&R!~[%S!#3k6RO1S9T!#3P,Q!#3n&U!#3n6P!#3n3OO1S9V!#3n&V!sb%WO5S9X!#3n/!~w%!#3t5YQ6[!#3t58!#3t+Y!$Hj$82O4S9!|?$8!|#$[O4S9\!#ZX:8qO1S9]!v0+2S9^!#3s5_!#3s0SO2S9`!#3s19AO2Q9`!#3s3S!#3sAX!#3s'a!#3s/SO1Q9a!#3sIW!#3s$b!#3s+8!#3sCU!%H'=!$NE$!#7i$cQ2pQ8!s1$dQ6AQ8yO4S9eQ2EQ!#3s19A!#3sB_O2S9f!#3s2b!u#&9b!#3s<8!#3s-b!#3s07q!{3%gO2S9h!#3s,b!#3s-b!#3s0VO2S9iO2S9j!#3s&h!sS84:!zq%2Q9j!#3s,W!#3s+V!#3s4i!#3s1!sg$S9k!#3s&kQ9i!#3s-V!#3s3gQ20Q1b!#3s&g!#3s/f!#3s1\frQ!zx4!#Z]H!#3sL;Q1|!#3@+!&H&,S9!&G<3S9!$5v49o!#3s&o!~`%p!$%36}!#@`/!$5E%S9q!#3p6m!#3p3lO1S9r!#3p&!$y'$9sO5S9t!#@`5!#?z$!{_0TQ6v!#3p59!#3p+u!$J`$8PO4S9vO4S9w!{r$[O4S9x!#@]7!#3h0y!#3h5z!#3h0pO2S9{!#3h2^O2Q9{!#3h3p!#3hAt!#3h'|!#3h/pO1Q9|!#3hIs!#3h$}!#3h+9!#3hCq!#3h'!#35$!#3n5{Q6[Q!#7c'YO4S9~Q38Q9GO4S:0!#3e0^!#3eBzO2S:1!#3e2\!t|&9}!#3e<9!#3e-}!#3e012Q8!&Q_%S:2O2S:3!#3j,\O1S:4!#3@+}!#3m0rO2S:5O2S:6!s?&:3!sS84:!zn%2Q:6!#3m,s!#3m+r!#3m3:5!#3m1!sg$S:7!#3m%:7Q:5!#3m-r!#3m2:2Q20Q1\!#3m%:2!#3m-:1!#3m1xfrQ!z}4!#ZWH!#3mB4!#30-:8!#3C3:!$Zm4::!#3V%::!~F$:;!#Z@84VO1S:<!#3^-:!$ZD%S:!$Zb6!tM$!%;D0!t>$!$Zb&:!$6{$:?O5S:!$Zb0!~j%!s2&Z!#|c6Q!#3d3!%6/$!#3e%:A!$gB$8mO4S:BO4S:CO4S:D!#Z>:4zO1S:!%Ik+2S:F!#3g4:G!#3g/:;O2S:H!#3g2yO2Q:H!#3g2:;!#3g@:!$[A':I!#3g-!s^$:I!#3gH:!$[A$:J!#3g&!v4$!#3hA:=!#@R1!#@0$!#3h/YQ6vQ!#7[$SQ8xO4S:KO4S:LQ2EQ!#3h2y!#3hA:GO2S:M!#3h2[!t}':J!#3i:!%;\%!#3j&:J!#t'-WO1S:NO2S:O!#3`,[!#@L,:J!#3]/:>O2S:PO2S:Q!#3]&O!sS84:!zm%2Q:Q!#3]+:!$[G+:!$[G4:P!#3]0!sg%S:R!#3]&RQ:P!#3],:!$[G3:NQ20Q1[!#3]&N!#3]/M!#3]0!{B$!zs4!#Z6H!#@LN!%H5,:!$[#,S:TO!#3a3U!s95V!#3t&!#L-$:W!$$s6W!#3l/U!#3l&X!#3l6T!#3l2:SO1S:Y!#3l&Y!sb%ZO5S:[!#Z-;!#YY$!#3f%!$5G$!#3f41!#3f&O4S:\O4Q6AQ9vO4S:]!{m$CO4S:^!#@J7!#3a0_!#3a5`!#3a0WO2S:a!#3a1:FO2Q:a!#3a3W!#3aA[!#3a'b!#3a/WO1Q:b!#3aIZ!#3a$c!#3a,!$O;C:X!#3a'!#31$!w4&~!$5_8!#7]$UQ9FO4S:dO4!#3^/:F!#3^B`O2S:e!#3^2Z!tz':c!#3^=!$O7-:c!#@J3:!$Jx%S:fO2S:g!#3h,Z!#3h-c!#3h0YO2S:hO2S:!%E]&:g!sS84:!zi%2Q:i!#3h,Z!#3h+Y!#3h4h!#3h1!sg$S:j!#3h&jQ:h!#3h-Y!#3h3fQ2!$TS$!#3h$f!#3h/e!#3h1^frQ!zz4!#3h9!#3D-!#Yk9!s>0M!#3'-!&nC4:!&nC3S:m!#3Q&m!~A%nQ5gQ5!#s36!sd$!%#p,!sA/k!#3F21MO1S:o!#3F&!#M|$:pO4S:q!#3F/!~T%!{8&Z!#3-$!x?%p,1qO2S:rO2S:sQ:BO4O4!#?a7!%EJ+O2S:t!~v4!~s1nO2S:!#rf2:_O2Q:!#rf3:n!~sBq!~s+!#rf/!s^$:vO3dQ!%#hF!#X#$!#5d&!#>S$!#CD-~Q5~Q!~%%fsQ:tf!$}@4!$};$Q!$}6$!#3y/p!#3y$xQ:r!|A'x!|A+!{<%tO2S:yO2S:z!sL8!|I$oO2S:{O2S:|Q:z!sK64:!xW%2Q:|Q64!}4'p!}4,o!}45{!}42!%&$$:}!}4'}Q:{!}4/o!}4,!sm/y!sG$65!yK$!$~J%g01fOS:~!%LZ$fmp,2rag01h!%[~$IO2S;0O2S;1!wP$G!sN%iCS;2Q19f0g01ihS;3!&#@$jMS;4O2S;5O3g01k2S;6!$vI&3i281b!wI$8Q!t?$!zd-3!zU$;7!t3+Q!t-$Q;1Q!t&$f0!|I$!st-!so-D!%A@&!$|p$;8Q1D!sl0!t6$f0O2!ss%Q;7O2S;9!sw1i291z!s|$9!tm%!$zm'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS63N!sS0O2!t+%!t@%;9!v[$l[!sD'!#Q@&;8O2g01nI!s?,1JQ;8!zZ$Q65Q;8!sT%!uq3!sM&;0!z7$!u73e!w84!sG4;4g020:O6!#;g$!tv%4RO3S;:Q4;!s6%!%,c%!tO2;:Q;5O3S;;!v;0eO3!%W1&!%BB~!%BB[ofpOL!#6}&!#3m0:s!#3m%S;<!#3p6!#:F3!#`G07!%-T4;=!#9W%;=O2O3S;>g021c!#9;%!%qo$!#9;$7:O1S;?!#9Y-!%-n2!|Z%!%:M$3S;!#RN&!tz$!wH+!#5s3!#8M/;>O2S;A!#8M2tO2Q;A!#8M2;>!#8M@;!#P}';B!#8M-!s^$;B!#8MJ!s+0nQ2m!%8U$5UQ9<!%QT$!#8i&!sP/5{!#P]+!%8e&8O!$8|&!%PVF!%:G%;C!#^8-!so&1!%Pj&O4Q:s!sa07D!#==-fp!#8A$A!#R5$!se&l!$,T&!%8n%tf0fsQ2Efr!#:S5!|N/f0O5g022OS;DQ1Ifq!&^4&!&#j+n!%dV,fm!s3/l!s3/k!s3/j!s3+!&-^'!&+cM!&+Q'!&'U-i!sE,!&'M&!&%m-h!tM/!&4S,WQ1\ff!&%mNS;EfFf`g024<S;FQ2PQ!%OA$44Q2MO1S;Gg024cS;HQ6V!s<$NO1S;IO2S;JO3S;Kg025@S;LQ2H!#97%2HO1!sQ$GQ1DO1Q2HQ2Hg025e!t'+f1!sI$f0O1O3!sZ%!%RN$g026B!%H1$!#8E%!#Ja%S;MQ2MQ;G!#G1%;GO2Q2OQ;Jg026e!t3%!tR&!s%$g027KQ44!s%&;Hg027kQ1ZQ6V!sj&6VO2Q2NQ;I!s{'IO2OBO<S;Nf7O4Q;KQ;FQ2L!v3-JO1S;O!s1$KO1S;PO3S;QQ!uv?;MQ2JQ;O!t3'OO2Q2KQ;P!s7'PO2O<S;Rf9O4Q;Qg028NS;S!t0&TQ1sQ1t!sM$S;UQ;S!wK&V!s?'!wT$W!s?$!tm$X!s?'OO2S;Y!s?$!x;$Z!s?'GO2S;[g0293S;\Q2c!#6v&_!#6X$]O2S;^g029[S;_Q1tQ2cO2S;`!sg']O2Q!s?$g02:7S;aQ2c!s<$S;bO2!%ME$!%Mt%;c!s[&!si%dg02:TS;eg02;0S;f!s`%f!#=}$000i2:2Ha!xd$:S;gQ;dQ;e!tF'!t'/!sF$hQ!u6,8O1S;iO2S;jQ!ty,i!ty'Q!tt&!sH$k!tt3l!t7&!t_&i!t_,!tY'm!tY1k!tY3n!z:']g02;TS;oO1Q1EQ;oO1g02<@!zT%<^S;pQ1Df2O2f1g02=<!y>$O4S;qg02=ZS;r!s8$g02>8S;sg02>\S;t!s;'?GS;uQ1GQ1Gg02?fS;vg02@FS;wQ!sL&Q!sG'Q!sB%jS;x!tM%AUS;y!tu$3O2S;zg02B8S;{g02B_!zM$!sD%2!#E5'|g02CBS;}!{F$A!#P887!%ne3S;~O2O3O4g02CeS<0O7S<1Q2DQ1GO1Q!tz9Q!tu$Q;zQ!t`$DES<2!s7$|Q!tN%1NO2S<3O3O4Q<0O7O8g02Dh!sr,vO2S<4g02EJf0!&'5$3RQ2_!#<3%Rg02F<f0f2O2Q2_O3dg02Fh!t%$tf1O3O4S<5i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y@$>i2?4__x!#4g$?!y''sf0g02GGf1Q!v7$2S<6Q1sf1Q1Jf2!uN$!yg0>!s+$?f0p!'=M,LOO3S<7i2@7__arith!tO$@i2A8__sat129!s8$Ai2B!s8&30!s8$Bi2C!s8'1!s8$Ci2D!s8'!%Z6$Di2E5cstr!s5%Ei2F!s5$!sV%Fi2G!s5$!sw%Gi2H4cstr!s4$Hi2I4LZB!sB%Ii2J3LU!s3%JO8!&sn%!#<`&!%xe$4g02GdS<8Q;!#_d$2O4Q!#9{$;KQ;Nf8!#7%-;QQ;Rf:O4!s0$TQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q;^Q;cQ;gQ;hQ;jQ;lQ;mQ!}O&]Q!}G/Q!}:%1O2S<9Q!}#&!zSA!zH&z!zH'SO2S<:O3S<;g02IPS<<!sJ&!sP+<3O3Q!|G+5cO1S<=!{|%!z|$Q<4Q<5!y|%!yp%!yg%!y_%Q!#NO%DQ1Jf0!t?&>!v]$!s6$NO2Q!su%!yH%!yB%O!wt%@!xv%!xj%!x^%!xR%!xI%!x@%!x7%!x/%!x#%!wx%!tE'T!wr+Q1m!~l$<?O3!#PM%<!{B$!xH%t!xH$f0O4!#Or$f1Q1Tf0O6!sF&s!xh&TO4Q!#B\$t!s8'!#@L/h!#@L-S<@f0fb!y&0:!y&5<!y&]!y,6q!x{,s!x{8!#4rO!xy'|Q<:!#4b,!xfA!#3?/!#3+0S!#3+8Q<7!xce!}]+t!}],TQ44Q<8Q<@!}X8;!wT5=!}Xl!}N[`O2S<AO3S<BQ!}I,;!sE&9T!}6\!t#$CQ1JQ<>!sn&!}/{a!wD&:4O2S<D!}&,!y&$!wm%w!}&6a!}&-v!x5&a!}&+w!s8'!}&-nfj!}&1Ef0fd!xT0=!xT5?!}&~!}&nA!}&g`!}&~!}&+w!}&,a!}&'!#;\8>!wT5@!}&~!}&H20O2S<FO3S<G!}&-B!sE&!#Yq$!}&W!t#%H!}&$C!sn&!}&z!&:,$!wD%1n!#;3$I!}/,IQ!}/+z!}/521!}/-y!x:%21!}/+z!s8'Q4lf0fS!x?0@!x?5B!|m~!|mnF!|mf20!|m~!|m+z!|m+!#xc$<8Q4l!|m8A!wT5C!|m~!|m9;z!|T-G!#Dp+1~O1S<J!|\Uf0!|Q$HQ!sc%!|Qy!#p{&!#|f%l!|R%K!|R,K!|R,}!|R4p,1q!|S-|!#Lb%1qO4g02J7!#il~!#il`{f|!&8+F!%VA'+01PO2S<L!#ec$!s;+XO2S<M!#ep?!#e8'5S!#e8$<N!#f%'!sn+ZO2S<O!#d^&O!s?,RO2S<PQ5{!#fCG5x!t1&Q!#fC8!s|'SO2S<RQ;C!#fPE{O2S<S!#fS&!si+YO2S<T!t&'l!s?,QO2S<UQ5Y!#fm&p+01@!#fR,~Q2Ef}!$0w,<Vg02K`S<WQ!+'+%2L:S<X!s4%Q!s/~!s/8>Q1>!s/$@Q1@!sA1C!s%$!&,l$!#l,F!w^'<R!w^&Y!vF,bO2S<Z!yf2jO2S<[!yfI!s[+`O2S<\!t0&]!ys5lO2!wn'!yp-dO2S<^!su6UO2S<_!su&`!z6H!sb+aO2S<a!uK%!z@@eO2S<b!sh6VO2S<c!tL&d!z^Ep!&6^%<e!za4kO2S<f!tK'!za-cO2S<g!tK6TO2S<h!tK&i!{#/R!{#,!{K$Q2Ep+01P!#s_,2>Q2?!#xp$:r!'D|,Af@f?!#5--Q<ef>!+-9-!#5?`!+-w$f4OOf!#zl,f2Q2Ef0!#po,!'E@$!'be+0O3S<jQ!'`|0!s;$k!s;$vQ1If0O2S<l!s6$pf2O1!s0$!'uS$3O2S<mQ!'U$'0!#8M,S<nQ1r!'vn&0p!&-0$Q1rg02LTS<of0!&Bn-<p!'F_+0!'w7,Q1of1O!'w2/S<q!sR$sQ1t!xj&Q1s!s0$Q!'vc$!s$7i2K2m'pB012KO2i2L3apv!s5$LO2i2M3fc!sD%MO2i2N2F!&,~$NO2i2O2t6!s4$OO2i2P2t5!s4$PO2i2Q2t!#;T$QO2i2R2t!#oh$RO2i2S2a7!s4$SO2i2T2a!sl%TO2i2U2a!sl%UO2i2V2a!sl%VO2i2W2a!sl%WO2i2X2a!#bu$XO2i2Y2a!#c9$YO2i2Z2t!sB%ZO2i2[2t!sB%[O2i2\2t!#i}$\p+01ZQ!#6[&!#6M~!#6M~!#6M/P!}Y&rQ!#3s&!}y+iO2S<s!#6@Q_O2S<t!s{&u!#6@'!#3C+OQ<gQ!~p'!#5c8<]!#5H7<^Q!#6C$!#4uDMO2S<v!#4u&<!$m/&8lQ<ZQ<!#<>/Q!#4=0P!#4=%O!#4=Dp+01k!#4@4v!#4@~!#4@?!#41$!#3z$!#3p2!#3e$!#3R4!~S$rQ!#3=$!~o2M!~o+M!~o>!|%$K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&WO!}q+!s-$YO!}e+!s-$[p+01Y!}Q~!}Q9!}HwU!|K&wQ!#?p%!|k,hO2S<x!}HR^O2S<y!s{&z!}H,!{{+O!{{/!}H:u!}H9!~$'!}HELO2S<{!}H+!sU'8lQ<aQ<r!}H/P!}H1O!}H&N!}HIjp+01i!}K3{!}K~!}KuM!}K>L!}K+L!}K~!}Kap+01X!}C~!}C0!}:w!#QS$S<|Q!#:j%!|],gO2S<}!}:R]O2S<~!s{%=0!}:,!{m+O!{m/!}::z!}:9!}r'!}:EKO2S=1!}:+!$:;'lQ<\Q<w!}:/O!}:1N!}:&M!}:Iip+01h!vL$!}=0=1!}=~!}=uL!}=>K!}=+K!}=~!}=Y!&yj+!}9~!}0p<QQ!#:A%!|B,fO2S=2!|wR\O2S=3!|w&4!|w,!$Bg,!{R-!|w9=0!|w9!}W'!|wEJO2S=5!|w+}!|w-tQ<|!|w/N!|w1M!|w&L!|wI!|r&+0!%by$!|w,5!xr+!|~~!|~sK!|~>J!|~+J!|~~!|~Qp+01S!|ry!|inNQ!#9p%Q<b!|\R[O2S=6!|\&7!|\,}!|\-!{7,!|\:!#]U8!}<+!|\EIO2S=8!|\'=2!|\-yQ<Q!|\/M!|\1L!|\&K!|\I!|W&+0!#jO$!|\,8!#ij++01`!|_~!|_qJ!|_>I!|_+I!|_~!|_Ip+01R!|Wp!#DCu5!#NW%=9Q!#9X%Q<^!|_I<O!sa&:!|R+!{,,O!{,/!|R:7!|R9!}2'!|REHO2S=;!#:0'!#gU&8lQ<~Q<N!|R/L!|R1K!|R&J!|RI!|M&+0!%\6$!|R,;!|R0_p+01^!|U~!|UoI!|U>H!|U+H!|U~!|UAp+01Q!|Mg!|Dw!'/;%=<Q!#9@%Q<g!|DJT!sa&=!#9p+!zw+O!zw/!|D::!|D9!||'!|DEGO2S=>!|D+!#rA&8lQ=3Q=9!|D/K!|D1J!|D&I!|DI!|?&+0!%Xd$!|D,>!|D0^p+01]p+01\!|G~!|GmH!|G>G!|G+G!|G~!|G9p+01P!|?^!|6w7!{S&?!#8|&Q<Z!|6JM!sa&@!|6,!zi+O!zi/!|6:=!|69!|n'!|6EFO2S=A!|6+!#x^&8lQ=6Q=<!|6/J!|61I!|6&H!|6I!|1&+0!%U#$!|6,A!|60!|1%p+01[p+01Z!|9~!|9kG!|9>F!|9+F!|9~!|91p+01O!|1U!|$w;!{E&B!#8`&Q<a!#L7QWO2S=!'AQ%=D!|5,!zh+O!zh/!|5:@!|58!|m+!|5EEO2S=E!|5+Z!sk'lQ<OQ=?!|5/I!|51H!|5&G!|5I!|0&+01!+s2/Q=E!|50!|0-p+01Yp+01X!|8~!|8iF!|8>E!|8+E!|8~!|8%p+01N!|0L!|#v3j!{7&F!#8Q&Q<\!|#@<d!{a,!z<+O!z</!{a:D!{a9!|A'!{aEDO2S=G!{a+a!{a-TQ=B!{a/H!{a1G!{a&F!{aI!{\&+01`!{a1G!{a0!{\3p+01Wp+01V!{d~!{dgE!{d>D!{d+D!{d|!t+%!{\B!{Sv2!$,&%=HQ!#7o%Q<t!{SA`!{S,a!{S-!z-,!#pv9d!#AE8!|3'!{SECO2S=I!{S+\!{S-MQ=F!{S/G!{S1F!{S&E!{SI!{N&+01_!{S1I!{S0!{N9+01U!{Sap+01K!{V~p!{:'!{V:C!{V+C!{Vt!s|%!{N9!{Ew!$JM%=JQ!$BQ%Q<y!{EAi!{E,\!{E-!yx,!{E:`!{E9!{}'!{EEBO2S=K!{E+t!{E,=CQ=H!{E/F!{E1E!{E&D!{EI!{@&+01^!{E1K!{E0!{@9+01T!{EeJp+01I!{H~!{+&!{H:B!{H+B!{Hl!st%!{@0!#@'vA!{7&LQ!$L0%Q<~!{7A!%du+!yj,O!yj/!{7:i!{79!{o'!{7EAO2S=M!{7+y!{7,<cQ=J!{7/E!{71D!{7&C!{7I!{2&+01]!{71M!{70!{29+01S!{7eIp+01Hp+01G!{:~B!{:>A!{:+A!{:d!sl%<W!#7:x!%C6$S=NQ!$Q@%Q=3!{%Ar!{%,!y\+O!y\/!{%:Y!#H-8!{a'!{%E@O2S=O!{%+~!{%-_Q=L!{%/D!{%1C!{%&B!{%I!#ba,!{%1O!{%0!z|9+01R!{%e!z|%p!+i8'!{+|A!{+>@!{++@!{+\!sd%<W!zsf;C!$]p&Q=6!zbAw!zb,~!zb-!y=,!zb:r!#6e8!{B'!$cBA~O2S=P!#}['3!z_-hQ=!#t//C!z_1B!z_&A!z_I!#a2-!z_0P!z_0!zZ9+01Q!z_e!+pl2OO!uM2!zbV!$[0$p!#>n,!zm4@!zm:f~!zj$f~!zgTf~!#>f0!zSR5{!$Uv&Q<O!zSA|!#{_+3!zS-!y1,!zS:w!zS9!{3'!zSB}O2S=Q!zS+6!zS-!$kY&!zS'B!zS1A!zS&@!zSI!#_P-!zS0Q!zS0!zN9+01P!zSe!+x<2!zS%!uM6!zVI!sT$!zY3B!zY7!z=%!zV7}!zV%}!zVLfo!zN$!zESY!$Rs&Q<T!zEAQ!zE,6!zE-!x{,!zE:|!zE9!z}'!zEB|O2S=R!#=S'O!zE-!$sv+!zE%A!wv1@Q2Ef~!zBI!#^1-!zB0R!zB0!z=9+01O!zBe!z=-!yE%O!uJ;!zBL@!zB3A!zB8}!zB/!$iT8pO!$iT/!ze,|!ze%|!zeDf}g02NKS=S!zY&<V!wW?!#Z5-!$Vk/S!wW0!wR9+01N!wWe!,+#2!wW%!$xq>O3S=T!v:$!$n}+}O3S=U!s;$!$n}+!s;$V!s;$vQ1I!#6j$W!x#%f~!w|3@O2S=X!~3$!%$p,!$o$%=Y!x:-}!|=%Z!x=$of}!vJ+O2S=[!xM,}!xM2o!xM1S=\!xP,{!xP%{!xP&S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=e!+;v$!xY$O2Q=TeQ=SQ=UQ=ef^!s1$VQ=dfZ!s1$WQ=cfbQ=S!ux'=bfg!s@$XQ=aff!s1$YQ=`f0!s1$ZQ=_fi!s1$[Q=!su$!uQ&!%U_3!&4,4;Q!'sz&!s$5!%ce,!,yV3}!+Y0$O4fFfEO4Q=[!uI%\Q=]fhfe!#4;&!s$S!%,T~!%,T`Q<VOMeO4i2]2STpB212]!s+$4i2^4FRhi!s4$^!s@1_3PA!%1T$_!s?1`3DI!%1[$`!s?1a3LOW!s3$aOBi2b3sf!%27$bOB!s$?!sJ$3!sl%!s2'0123n0112801!+Ce$f0!%3Q%!sP%8!sd'!+7|&RQ2>Q!,6]8O7O3ei2c2LU!sb$ci2d3LZ!tG%di2e4SSP!#59$ei2f4SSP!$u4$f!%gR$!+0['10121!+:6,4i2g3VAA!s3$g!sSEh2BY!s2$h!sRC!s+$]!sL+1!sL>^!sLCi2i2WM!s2$i!sREj2MU!s2$j!sREk2MI!s2$k!sR=i2l2Hr!sL$li2m3FOK!s3$mi2n3FR!tf%ni2o3APC!s3$oi2p2HS!s2$p!s+$_!s+$`!s+$ai2q2F!tE%qi2r2_!%8z$!t1%Li2s3pad!s3$si2t4dig!,%E$ti2u4j128!s4$ui2v3ahi!s3$vi2w3alo!s3$wi2x4l10!+5v$xi2y3pl!tV%yi2z2pl!s2$zi2{2z!%gp${i2|3s2!t6%|i2}3pf!+~Q$}i2~1!ti%~i302stpB013!v`%5i312fc!s8$!z/%Ni323x!s3%32i333x!sR%33i343x29!s3$4i353x!u@%35i363x27!s3$6i373x26!s3$7i383x25!s3$8i393x!yJ%39i3:3x!|w%3:i3;3x!%oq$3;i3<3x2!tP%<i3=3x2!tP%=i3>3x1!tC%>i3?3x1!tC%?i3@3x1!tC%@i3A3x1!tC%Ai3B3x1!tC%Bi3C3x1!tC%Ci3D3x1!tC%Di3E3x1!tC%Ei3F3x1!tC%Fi3G2x!ul%Gi3H2x!tN%Hi3I2x!tM%Ii3J2x!tL%Ji3K2x!tK%Ki3L2!%de$3Lg02Nf!#7G~!#7GC!-;VbQeo").
Qed.
End PrintfCore.
