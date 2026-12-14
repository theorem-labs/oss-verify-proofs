(* reloc-zl14c 76c0e062003ac9eb3c5b05ab105b5c30 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Printf_zfacts OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_exit () := KReplay.lz_vm "#$@zI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!th=uni!th~!th=4finvC9!tEs3Lib4Step8rw_cells!uQ~in4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!{y>Z03!wD~!wD:8lo!v<%K!zqA2I!whx5Cells4cell00K!t1~!t1%5!u\<3nat!#3t-!sE71!vBB1!u7~!u7&1!|7y2FP4frm!~\~!~\;3Fok!#4B15Logic3and00!|Z<2le!|Y@!vGv6C!u$$5FmtFp7INT_MAX!wVy3Mem7mem_!#5q{5Frame5munch!xd~!xd:1W!uL~e5wmono!#6J~!#6J9hi!#9`%!uS~3stk!z3}8bytes_at!|M|<F_fmt_fp_lib2zb!wm~in9F_pop_arg7va_area!t=~in:F_syscalls7got_sspC!#GL?7Z_to_bv!td~!td09ssp_guard!#BOyExec3evt!#Du~!#Du9POST!uLy6MState2MS!~7~e3mkR!#:q?!#@+<!#K\&2!}l|8PropExec7seg_rom!xO~!xO:9zb_length!#>n72eq!#N6=3nat00C!v_<!t#%!#6VyArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!tDy8StepFast;sf_evt_stepK!#UpC1!#5m@D!#5m%_obligation_1K!#U;?5Instr5instr06!sRHmsize04!#IK<bool0!tFB!#V[&4tree02!sSO1!~-D!sH3!{P,1!#XA:?!s<2>!tG$!sE+:fetch_wordI!unA0!v6B2!tPZ8is_ec!#W0?prod00I!x^M!tz>!sr$1!#[gADecodeC:d!s-$_any!|<~Fast?sf_install_load!{uA6bv_add!#]|H4sext!svA:bv_extract!#9g=N!y{M6BvBase@le_!#Dn$to!yy$K!y9Y>machine_result01!xyA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state00!ym~!ym'load8_direct!t=~Fast=sf_addr_ztobv!#TY;6of_natC!#4z68eq_trans!zpA;bv_unsigned!#@r~!#@r$9b_add!|V$!#GLxStepD!uF'_!#;3&!~A$!vB67f_equal!sC86eq_sym!wC<9add_assoc!x{~Fast6!x{$1!t4~Fast7sf_refl!uC~!uC,4!#?YM5!sRG;branch_cond02!#Ed;4negb!#4PH6bv_eqb!v,~Fast8sf_cong!xL~!xL$<sf_!vA&pc!{U85proj1!#k$<eqbC4!sC&4Bool!s'$=negb_true_iff!t#83not!s}<7eqb_neq!s`89False_ind!tH6>!tH$f!sH%ff!#5z<eqb_eq!z/N8!sRHaluop01!y6~!y6/TC!#<nC5alu64!#7j~!#7j$8alu_addi!xC=add_0_r!#:6;ind_r!tx~!tx&6v!tv%!#;G?9bv_!#;E%!#DYDn!sKFnot!wsE2w!yPz!#YH%6ret_pc!t2~te;!t2%_fold!#=e}@!#=\&lit_self!vW~te6w1_lit!#35M4!t^y!#]Q$;stk_release!#5['9micromega;ZifyClasses7rew!#5`?3mul!sjB5mkre!#AE87iff!#AF64Znat5Nat2Z7inj!#8U$!t3@6mkapp2!so+5!sn$8PeanoNa!#YM+!t7B!sIA9is_nonneg!v-<>pow_po!sND2l!#:^<3pow!#^s74True!#vd=:pow!tG&I!vM5:ZM!vX,!s_$!yn$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!$%C=unit!t~G3!w#<8B!um&!sH6!z4-CZ!sT$Checker_sou!#Bc,!sX8=!sX0C!yd<4find!|^=su!#HAy!$'r$:cells_size!xAI!#==y4Exec8evt_done!#bk9x!$;53!s@,!$,#~in:StdioFile!#u/$!$466!$+{,1!#nr~!#nr86S_EXIT".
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
  Hypothesis SEP_F : ((138424 <= Fp /\ Fp + 232 <= 602776) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((602784 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 138416 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 602776 _ |- _ => exact H end ]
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit ()) [] "#-@~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%pg002;Q!th$2gS1;!t_$!tW&<O1S1=Q1:O2S1>Q10Q11Q!t^%?O1S1@!sf%3LS1A!sD'5!sa%BO1pB1!us$Cp,2Stg003nS1D!tV>4LS1EQ1BO1S1FQ!s%&!s?$lp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg006fS1Gg007Fp,2Fpp,1Bp,2BS!u5-!u'm!tyPf?OJg009=S1Hg00:aS1If@g00<IS1Jp,1qg00<fS1K!zY2Q1;!xC&O1S1L!s/'MO1S1NO2S1Og00=D!t@&!v-,f=f<f;f:f9f8f7f6f5O<O4Q1HQ1IfAQ!tB%Q!t=0;!s21!zC&PO1S1QO1S1R!tK%!s=%SO2S1Tg00??S1Ug00?_S1Vg00ABS1Wg00BeS1XQ!s%gg00CDS1Y!tM,!tS'Z!s95[!s95\f5O2g00CcS1]Q1VO1O3!v%+B!v%8!ux%;Q!}9%^O1S1_!sy/`O2S1aQ1UQ1VQ1W!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,\!|=5b!s95c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s93!s$cS1m!sKE!s$~!s$vS1nf5O2Q!#5d,p,4SINKfCfBO2!#5q%!#9K$!#5;$g00DCS1of6O1!s^/g00EfS1pfFO1g00GDS1qp,1FfHO2g00I:S1rg00IUS1sg00J1S1tfEO2Q1sfEg00JOS1uO2O2Q!sN$L6S1vQ1IfH!s8'MXS1wg00O:!#=i21q!#<m%2APO6S1xp,2m0fHO3!s`%PnS1yQ1I!s=/!uP&H!#8C@!#;@%zO1S1{O1S1|O1S1}O1S1~O1S20O2S21g00RP!#?@%!#?<l!#?2%O>S22O4!u@%TKS23!u-$!uh$Q1O!s@'UkS24!s@&1Ag00WNS25!#?k$O1!sL'Y7S26!sc$!#?w+!v,0g00ZfS27!#:o&og00\VS28Q19g00]<S29O2!xh/S2:!#<1'HQ29!s`+!u8,!sT0;O4O2!s$/g00^nS2<Q1Ig00`MS2=p,2St!xT3!zU$!#EU~!#EU%!#CT52APfGfHOLg00bDS2>g00cdS2?ffQ!v9$Q1OO2S2@!td,fefdfcfbfaf`f_f^f]f\f[fZfYfX!sZ%fGO2fWfVfUfTfSfRfQfPfOfNfMfLOOfKQ!w;'eDS2A!z\1!s%8;Q1|!~7+2BO1S2CO1S2DO1S2EO1S2FO1S2G!~]+2S2HfJg00ebS2IQ1:O1S2JfIg00fDS2KQ1IO1O7O3f8Q!}C%J!}C$Q1wQ!|s'K!yU&!|n,K!yg/KQ21Q!z~&Q!zy%K!zy0Q!zt%Kp,1AQ!zo2Q26!sT$!zj9KQ27Q!z;-KQ29Q!yu5!t~2L!t~4L!s{/L!t~5L!t~7L!t~;L!t~<L!t~2L!t~7Q!{n$Q!{i~!{i^KfLOLQ2>Q2?fjQ!{T0ifhfgff!{\7!{T&KO2!{f'!{\3OOfOQ2HfNQ2JfMQ!z7/0!x&/N!x&4O!w#/O!x&5O!x&7O!x&;O!x&<O!x&2O!x&8!tj1P!sg/P!tj5P!tj7P!tj;P!tj<P!tj2P!tj5!yl~!yleOfP!yl+n!yl1mflfkfj!yt7!yl&OO2!#6\2!yt'OOfSQ2HfRQ2JfQ!yl3!wn,R!vk/S!wn5S!wn7S!wn;S!wn<S!wn2S!wn6!sS+T!tV5T!tV7T!tV;T!tV<T!tV2T!tV3!yD~!yDeSfT!yD+r!yD1qfpfofn!yL7!yD&SO2!#=&:OOfWQ2HfVQ2JfU!yD3!vG$V!wZ5W!wZ7W!wZ;W!wZ<W!wZ2W!wZ4!tA+X!tA7X!tA;X!tA<X!tA2X!tA1!xs~!xseWfX!xs+v!xs1uftfsfr!x{7!xs&WO2!#:I:OOf[Q2HfZQ2JfY!xs2!wE%Z!wE7[!wE;[!wE<[!wE2[!wE2!t&+\!t&;\!t&<\!t&2\!t&/!xG~!xGe[f\!xG+z!xG1yfxfwfv!xO7!xG&[O2!#8|:OOf_Q2Hf^Q2Jf]!xG3!w-$^!w-;_!w-<_!w-2_!w-0!sd%`!sd<`!sd2`!sd,!wj~!wje_f`!wj+~!wj1}f|f{fz!wr7!wj&_O2!#7J:OOfcQ2HfbQ2Jfa!wj36fb!vh<c!vh2c!vh-!sK+d!sK2d!sK'!w3~!w3ecfd!w3'p+01C!w60p+01Bp+01Ap+01@f~!wG7!w?&cO2!#5n:OOfgQ2HffQ2Jfe!#;A7f!v[2g!v['g00gn!|A'g00ijS2Lg00jDS2Mg00jcS2NQ1B!|g/2S2OQ2NQ1D!s9&2S2PO3S2Qg00kC!xP+1Q2LQ2M!sQ$Bg00li!sA,O2S2Rg00nHQ1Z!sH$:!sC+2S2SO2S2TO3S2Ug00n_S2V!xR~!xRbhfiOLS2W!xR&H!xR4Gp+01Fp+01Ep+01D!xx$!xk>!xa&hO2S2X!#65:OOS2YflQ2HfkQ2Jfj!xg'g010JS2ZQ1?Q2A!#^H&!#Vm7!s+/;!s>1!s%/RO1S2[O1S2!#h3,S2]O!#bl22^!s95_g010mS2`!t^$_O2O3S2ag011`S2bg012LS2cg0138S2dQ2ZQ1=Q!#X~%<O1S2eO1S2fQ2`!s?&!t3$!sl$g!sT1!#`{$2h!sQ-]!sQ%!sN$1Q1QO1S2i!s@$\O1S2jQ2`Q2iQ2j!sw%kO5S2l!sv$4O1S2mQ2>g013XS2nQ1:Q!s+@g014E!#Y{%og0152S2pQ1:fmO2Q2oO4Q!s5%|O2S2q!s8-!y/$O2S2r!su'o!sQ&u!s`&S2sO4S2t!sV&,2gpO2S2u!tS1!s\&Q2X!s]+v!t0,AO2S2w!t03q!sQ+xO4!t_/HO2S2y!ub7!sa'z!sa+z!s],CO2S2{!sQ3s!sQ+|!t2/GO2S2}!t+9w!sY+~!s8&~O2S30!sN3o!sN&O4S31O4S32O4S33Q2J!wt=!sb'{!t2'3!tc-DO2S35!sQ3t!sQ+6O4S37!wP+tpO2S38!t/9x!s\+9!t/,@O2S3!sQ4p!u>-;O4S3<!s?%Q2!sV$=!u>?y!t5+>!s['8Q19Q!#bT/!~A5;!sA:4O1S3?O1S3@O1S3A!~23!~@23BO2S3CO2S3D!th3r!th+E!xg/FO2S3F!uC9v!sY+G!s8&}O2S3H!sN3n!sN+IO4S3JO4!v[%K!#D~&!uu-;Q!#dd/3L!#611O7S3Mg015TS3NQ1AQ1!up$O!t9$@Q2aO2S3PO2Q2LQ3Og015nS3QQ1IQ2HO2Q3PO3dQ3Ng0170S3Rg017PS3SO2S3T!sZ$Rg0180S3UQ2aO1Q3S!sW%Q1Ag0190S3Vg019PS3WQ!z?%XO1S3YQ2pQ3Xg01:<S3ZQ!sD$Q2lQ2mO4O2S3[!ta&Yg01:\S3\!t,&[O3dg01;MS3]!tt$!u]%fjg01=<S3^!v=$@g01=aS3_Q2i!s7$kO3O3S3`Q1ZQ1Fg01>LQ19g01?5!s-&Sf0O1O4i202bspB0120S3aQ3C!#5V$@SS3bQ!uC$A[S3cQ!~n$3dQ3ZQ!s4$g01BDS3eg01BmS3fQ1=!xC$gf0!}e=!s+$3IQ3H!#63$3FQ3GO4S3gQ!#5Y;8Q19fi!#MF$!y;$h!z<,!zn$iQ3E!#5H0IO2S3j!t='7Q2yQ!}@%kO4S3l!#3XB!#7x$S3mQ2rQ2sO4Q!~t+3>Q2wQ!#6`$S3nQ3=Q32!zn$5fmQ!wT&H!zt'mO2S3oO3flQ2JO5fkO4O2i211x!w7$1Q3bg01C]S3pQ3MO2S3qg01DdS3rQ1IfjQ1O!#qz'fgO1!s3,f!s3/e!s3/d!s3/c!s3-!|Y-!#>h7!s2n!s%zzO1S3sO1S3tO1S3u!#4z>!s$?S3v!sKE!s$@2O1S3w!vy:!s%P!vRL!u&ix!#xb,3nla!y6-!$<a%!yG3!#}a$!sc$y!yb=!#EC1!s21!#9s$z!thA{!zt,b!tS/3CO1S3|!tI7!zmkQO1S3}!tm<!s$;!u,$~!u,,!vk/f`!s3,WQ1\f_!$'a/!s$BQ1jQ3CQ3`fY!#9Q$!s^$Q2pQ1VQ3|O2O2g01FSS40Q3`!$%n4~O1O1S4!s'$2O2S43Q1JQ1Og01H@S44Q1jO1S45!sm$H`S46Q1:Q3!#l8%!sR%Q2jO2S47O2S48!s?&43O2Q!sS4g01I>S49!#:$$O2S4:!#HU$2Q48g01IhS4;Q2@Q2iQ2kO3g01KTS4<!t3'O6g01MDS4=Q!$FI$!t#$O1S4>Q47!uT+JQ1N!s~&S4?g01MaS4@Q1DQ4?Q47g01N=S4A!sS%!sP$3O4O6!t+$N`S4B!s@$42Q1N!v~$N!sa$2O2O5O5O:g01PFS4CQ3qO1O;Q!#Q]%WQ3KflQ!#?N3Q!#NTX2eO1S4D!y`1S4E!ys3S4FQ!#M~$4FO2O3S4GQ2bQ2cQ!#Mo+!#M_,!sg$!sM$H!sD4f!#MM&2iQ1t!#M=%1t!sU%IO5S4JQ2mQ2>!#;%&!#H@,3<Q!#F-1!#En&!$,%+2S4KQ3E!#=d%JO4O4S4LO4S4M!#CF5!v&$2FO1S4N!ue+2S4O!#CN44PQ3NQ!#CA'4GO2S4Q!#CA&Q!#C<$3LO2Q4QO3dQ!#C#&Q3UQ4G!#Bz-!#B]&Q!#BX'!uj$O4O2S4R!#BX&Q3\!s^%4R!s^$!#BN0!#=s%3CQ!#BD'4IO3S4SO3S4TQ1ZQ3a!v4+!vI$bQ!#Af,Q3eQ!#A\'4H!#A\'!#?u-!#?7$!#?u/zQ3DQ!#N&$}Q31!#GA$!#?S,3LQ!#?H3!#?C'Q3pQ4PO2S4UQ!#?9&3BQ2;Q1Y!ty,4Tf2!#3m4!$2T/!}'%VQ40Q4TQ3BQ1JQ3BQ44Q1YO1!~s+4T!#3H+!~n%3CO2!z'%2!sA,3B!s9'4;Q3CQ2i!vi$Q4<!sA+6g01Qm!s5$!#5Y$D!zq&O5O:Q4CQ4U!}\1!z'$!y\4!}\C;!}\912!~1:!sJ+PO1S4WO1S4X!}i,!$L;,S4!$L544!$L544\!~D'\!}F%]!~D4AQ1^O1S4^!~L-[!~L'_!sL'!#Xx,!tH$!~Q,2AQ4YO1S4`!~Y&4`!sb%aO5S4b!~Y0!s+0t!#Ha,vQ4K!#Ft%Q2yQ32O4Q2JQ!~E%c!#Ne7!~=,S4dO2S4e!~@6f!~@1]O2S4g!~@24OO2Q4g!~@4]!~@Bb!~@+h!~@0]O1Q4h!~@=2@!~@-aO3O3S4i!~=R_!~=M4K!~=2S4j!~@04O!~@CfO2S4k!~@+2!#CZ-!$=O,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#B:FS4l!#5N0ifCQ!#5'%i!vT$JQ21!#5'4i!#AM/4`O2S4mO2S4n!{]'!sS94:!|z%2Q4nQ!#A8'4a!#5@$!sq&O6Q!#A-'4>Q4m!#@~0!sg%S4oQ!#@y%oQ4mQ!#@t+4`!#@t&Q!#@o%20Q20!#64+20!#@o&Q4CQ4k!#641cflQ!}P4!#64<!#5w7!sG2!s+-3zO1S4p!#5G-q!#5Z2!s$3S4r!#5j&r!#4W$sg01SSg01T?!#A16q!#g?,=Q!#5~/p!#gZ/!#7V$t!uN$LO1S4uQ2`Q4tQ4u!t7%vO4S4w!#5h%!v9$3R!#X\$U1S4xg01UOQ19!#mJ,!|l'3O1S4y!#@{6!v+-2C!uV%!#Lw/S4{O2S4|!sb<2EO1S4}O1S4~O1S50!s^&51O2S52n010!s#$20000S53!#6d3!#6a0sO2S54!#6a2eO2Q54!#6a3s!#6aAw!#6a&55!#6a/sO1Q55!#]P$V<!#6'&p!#9_8!#[B-3hQ!#D{%O4Q3jQ3k!#9_%jO4fmf0flQ2Jfk!#uo,2i221ypB0122!wu%Q4y!#68&eQ3_Q4t!s2$vO3O3!s?-oO3!vZ-101Q53g01WdQ4yQ4dQ4{Q51Q2m!y7$v!#JM&{O!#Aa$DQ51O2O9O4!t=$R!v?$Rf0!u}&RQ4yf0O3S56Q3RQ56!#zx~!#zxclfm!#zx%!#>D4!s+/xQ2w!#`F%jQ3>O4!#`CAl!#`C'Q4KQ2s!#`30LO2S57!t67oQ30!#_i$58Q2}Q2~!s^/KO2S59!yG'4Q2{Q2|!#G>$!#`gA3:!s|&:Q2yQ39!#`g/mQ35Q36O4S5;O4Q!#km:!#c@%S5<!zh$G!th/JO2S5!s^+zQ!#bx'O4O4fp!z]%f1Q4|Q!}o3foQ2Jfn!#~0-i232KcpB1123f1!ym+Q2dO3g01YPS5>!s<'xg01YkS5?!#HE$!#N[-5@Q5@O2S5AO1S5B!se$S5C!s`&5A!~?$S5D!$s`$Q5DQ5C!s2%g01ZHQ5AO1f0O4Q5DQ1!s%%r!sc'?f1f0O2S5E!sl$g01ZiS5FQ2LQ1Df2f1O3S5G!$td'5HQ!sC+1!|,%IO1!ss,2f1O2S5J!ta&K!ta'K!s],3f2O3S5L!sz'g01[B!tT%f1n20!vs'1!vt$000!~x%!#Af%!u6%5H!vs$2!s+$1f0Q!vA$!t{%M!t9+!s<%O3S5NO1g01[c!}z~!}zenfoOLS5O!}}F|!|A$!{'$PQ59Q34O4S5Q!~'BnO2S5RO2S5S!~1,~O!sb$T!{j,NO2S5U!|J9!#3D%S5V!#3G+!s^'MO2S5W!sR&5<!#k@&S5XO4S5YO4S5Z!~=Ci!t,&[Q5=Q2zO4S5\!~@,58!#n,'5]O4S5^!~C35:!~2$9O4Q57Q5;!}o%S5_frQ4|fqQ2Jfp!$0c1!#8[%@O2O1O2pB2123i241H!s1$4!s7%!z=$3!}y,3SO3Q!}t+5B!{W&`!}K,!}\%a!{h'aQ5`!{W+\B!}K-a!}K4E!sc$Q5G!}+'bQ5I!sC'J!t$&c!t$'cQ5L!t$,d!|Y?i251m!uA$5i261n!s1$6!|c'b!|]$5!s+$6Q5MQ5N!#E>%5OQ!va$52!va2!#E>9!#D~:!s;-3?O1S5!$nm%S5!$nc,S5!$n]45g!#E$%5gO2O3S5hg01]DS5ig01^0S5j!#E-5!sn$!#E-+2AQ5dO1S5k!sI&5k!sD$4IO4S5l!#SM/!zh/!y|85S!y|0S5mO4S5nO4S5ofr!#SS6~!uE+2S5p!zI4!#Cj/5hO2S5q!#Cj152O2Q5q!#Cj25h!#Cj@5!#zA'5r!#Cj-!s^$5r!#Cj$^\S5sQ!%,L$!#Cp=!s+/36Q35!}f&tQ57Q3!uz$u!#44AoO2O2S5v!#41'39!}Z%w!#3Q+OO2S5x!w4'\Q5UQ!~O%yO4S5z!#xLB!#5r&{!#5r&!#3I,:!#?u&S5|O4S5}!xK4V!tV%!#;]$~!#5;$5WQ5X!#>D%sQ5pfrQ2Jfq!#FD071t!|_$7g01`DS60Q5jQ5RQ4SO3S61!s1$6Q1:Q61!#Pq'fnQ1tO2S62O2S63!sJ8!#_o%5R!#_o+63g01`lS64Q5R!#_d,!su&!#QI162fng01bWS65fnO1O6O6O5!~:-ofrQ!zR4!#_`E!s52!#_`@!sG%6O1S6!s'$7!~:&68!~G-69!~Z46:!s95;!~m&6;!~m$6<!#_[63O1!~k,!sl$!sR$=!#_X5!tE$!#_X/68O1S6>!#_X%6>!sb%?O5S6@!#_X5!#</',2raO2S6AQ5YO4S6BQ2JQ!~w$6C!~w6!~z%}O1S6!#mi+2S6E!#3#3S6F!#3&/6<O2S6G!#3&2pO2Q6G!#3&26<!#3&@!uJ$O4O2S6H!#3&-!s^$6H!#_Q4p!#_Q56?O3O3S6I!#_Q&2raQ!#_M@6=!#_M'!~5/!}L85v!}B0S6JO4S6KO4O5fs!t]&5p!#_P$r!#_P$q!#_P36FO2S6L!#_P%pQ21Q4lQ1k!t{%6IfI!#jf82ra!#jb$Q40Q6I!#wW-5O1S6MO2S6N!#\n,k!#\n,6I!#\n/6>O2S6OO2S6P!s?&6N!sS84:!z8%2Q6P!#\n+6?!#\n'!sD$!~K2O!#\n0!sg%S6Q!#\n%6QQ6O!#\n,6>!#\n26MQ20Q1k!#AP%6M!#\n-6L!#\n,5OQ!{<$!zm4Q!#vZD!#30-!#k|E66!~\,!%:P-6SO!~|4T!s95U!#37&U!~#%V!#376!x8$W!~t-T!#3:&X!#3:6S!#3:3RO1S6Y!#3:&Y!sb%ZO5S6[!#3:/!~t%!#:[45[!#3L&3s0eO2S6\!#G+$6]Q38!#;J$6^Q3=Q5mO4S6_O4S6`!#?V7!#3U0a!#3U5b!#3U0VO2S6c!#3U16EO2Q6c!#3U3V!#3UA[!#3U'd!#3U/VO1Q6d!#3UIZ!#3U$e!#3U&3s0e!#3VBX!$9r15wQ6AQ5yO4S6fQ2JQ!#3716E!#37BbO2S6g!#372j!t]&6e!#38:!#i\$!#39'e!#39-6O1S6hO2S6i!#39&5!~_,e!#340YO2S6jO2S6k!#34&i!sS84:!z2%2Q6k!#34,Z!#34+Y!#344j!#341!sg$S6l!#34&lQ6j!#34-Y!#343hQ20!$&m+6h!#34/g!#341`frQ!zL4!#?PK!#34I;Q17!~Y,!%86,S6nO!~y4o!s95p!#34&p!}y%q!#3453?!#?E/o!#31&r!#316n!#313mO1S6s!#31&s!sb%tO5S6u!#?E86A!#E}7!#W=$O2S6!#;e$S6w!#;h+xO4S6y!{]$_O4S6z!#?h8!vT'2DO1S6{O1S6|O1S6!$5g+2S6~!#3I470!#3I0qO2S71!#3I2aO2Q71!#3I3q!#3IAu!#3I&72!#3I/qO1Q72!#3IItO3O3S73!#3I+1!#3ICr!#3I'!#38$!#7M5{Q6\!#Yk$74Q38Q5|O4S75Q3=Q6JO4S76!#3k0a!#3kA70O2S77!#3k2i!u#&73!#3k<1!#3k,73!#3k-RO1S78O2S79!#?~,i!#?~,73!#3p0sO2S7:O2S7;!s?&79!sS84:!zq%2Q7;!#3p,t!#3p+s!#3p37:!#3p1!sg$S7<!#3p%7<Q7:!#3p-s!#3p278Q20Q1i!#3p%78!#3p-77!#3p1zfrQ!zs4!#?~E!#3a-!#3pC8O1O1S7=O1S7>!#3H,7?!#3[37@!s95A!#3n%7A!~^$7B!#3n6@!#3n-!sl$!sR$C!#3n5!tE$!#3n/7>O1S7D!#3n%7D!sb%EO5S7F!#?y0y!{R,6^Q!$WJ?!#d3$!#m/%S7G!#X\&S7H!#X_'7IO4S7!{s$K!#@/8!#3d-7L!#3d5M!#3d/7BO2S7N!#3d2~O2Q7N!#3d27B!#3d@!us$!#3d$O!#3d-!s^$7O!#3dH7E!#3d$P!#3d+2!#3dB7C!#@/7!s80[Q6v!#C}$7Q!#XI'7RO4S7SQ2JQ!#3d2~!#3dBMO2S7T!#3d2h!u#&7P!#3d<2!#3d-P!#3d-7O1S7UO2S7V!#3d,h!#3d-P!#3d/7DO2S7WO2S7!%Aj%Q7V!sS84:!zg%2Q7X!#3d+7E!#3d'!sD$!#3d1W!#3d0!sg%S7Y!#3d&YQ7W!#3d,7D!#3d3UQ20Q1h!#3d&U!#3d/T!#3d0!{:$!zs4!#@VE!#3dN!$R=&S7!$9@,S7!$9:47!%UE47]!#3a&]!~Q%^!#3a2!#d5'2AQ!sg$!sM$!$9E67[!#3\3ZO1S7!$9E&7!$9E$7aO5S7!$9E<!#n^<p!$2d$!#3V&c!#nW&S7dO4S7eQ6AQ6xO4S7f!{f$JO4S7g!#YD:6|O1S7!%V{+2S7i!#3d5j!#3d0^O2S7k!#3d17LO2Q7k!#3d3^!#3dA!$9o'7l!#3d/^O1Q7l!#3dI!$9o$7m!#3d+3!#3dC!$9l+!#31$!s2&5!#7v27G!#YE&S7n!#D^'7!wE$p!#3d/7L!#3dBjO2S7q!#3d2g!u#&7m!#3d<3!#3d-m!$Q{04DO1S7rO1S7sO2S7t!#3l,g!#3l-m!#3l0`O2S7uO2S7v!#3l&t!sS84:!zw%2Q7v!#3l,!$7B+7!$7B47u!#3l1!$7B$7w!#3l&wQ7u!#3l-!$7B37sQ20Q1g!#3l&s!#3l/q!#3l1gfrQ!z{4!#YRH!#MA-!#@R@2Q3t!#3>+x!#3K-yO!#3^3!$Zb3S7{!#3q&{!~f%|!#@T54D!#@T/z!#3v&}!#3v6y!#3v3xO1S7~!#3v&~!sb$80O5S81!#3v/7!#I$3!#Y0$!#3|:4!#3|'82!#yR'83O4S84Q3=Q7IO4S85O4S86!#@T7!#3n/87!#3n488!#3n0|O2S89!#3n2iO2Q89!#3n3|!#3n@!us$O4O2S8:!#3n/|O1Q8:!#3nH80O3O3S8;!#3n+4!#3nC}!$lQ7!#rZ-!#7l$39O4S8<O4S8=Q6AQ7RO4S8>Q2JQ!#3n2i!#3nA88O2S8?!#3n2f!u#&8;!#3n<4!#3n,8;!#3n,2[O1S8@O2S8A!#3f,f!#3f,8;!#3f0~O2S8BO2S8C!s?&8A!sS84:!zg%2Q8C!#3f+80!#3f+~!#3f38B!#3f1!sg$S8D!#3f%8DQ8B!#3f-~!#3f28@Q20Q1f!#3f%8@!#3f-8?!#3f0!{:$!zs4!#Z+H!#3fL!s;$3sO1S8!$]{'S8F!#3H,8GO!#3[28H!s95I!#3n%8I!~^%J!#fB6;Q2eO1!#3s-!sq$!sW$K!#3s5!tJ$!#3s/8FO1S8L!#3s%8L!sb%MO5S8N!#@k5!#@,$!#3s%wQ!$/$'!#3s45!#3s+O!$/D'8PO4S8QO4S8RQ2JQ!#3s$S!#ZG;;Q6{O1S8TO1S8U!v=+2S8V!#4'5W!#4'/8JO2S8X!#4'187O2Q8X!#4'28J!#4'AN!#4''Y!#4'-!s^$8Y!#4'IM!#4'$Z!#4'+5!#4'B8K!#4''!#3P$!wT0!#~&,82!#~&'8[O4S8\Q3=Q7!wG$]!#4'/87!#4'BWO2S8^!#4'2!$7c%Q8Z!#4'<5!#4'-Z!#@s-}O1S8_O2S8`!#4',e!#4'-Z!#4'/8LO2S8aO2S8b!#4'&`!sS84:!zw%2Q8b!#4',M!#4''!sD$!#4'1a!#4'0!sg%S8c!#4'&cQ8a!#4',8L!#4'3_Q20Q1e!#4'&_!#4'/^!#4'1SfrQ!zs4!#Z?H!#@kN!#3{-!%z|,S8!%zv48!$3?48!$3?&8!$3?$8h!#3{62!$`0$8i!#3~/!$3E%S8j!#3~6e!#3~3dO1S8k!#3~&k!sb%lO5S8m!#3~/!#3/$!s2&!$E~,!#Yt$!#4+:6!#4++n!$Fg'8!s6$pO4S8qO4S8r!#@s7!#3n0s!#3n5t!#3n0hO2S8u!#3n2VO2Q8u!#3n3!$4,A!us$!#3n$v!#3n/hO1Q8v!#3nIl!#3n$w!#3n+6!#3nCj!#@s1!#@Q$!w2&QQ!$@r'8O!#Di+xO4S8yO4S8zQ2JQ!#3n2V!#3nBtO2S8{!#3n2d!u#&8w!#3n<6!#3n-w!#3n-8O1S8|O2S8}!#3n,d!#3n-w!#3n0kO2S8~O2S90!#3n&}!sS84:!zg%2Q90!#3n,l!#3n+k!#3n4~!#3n1!sg$S91!#3n%91Q8~!#3n-k!#3n3|Q20Q1d!#3n&|!#3n/{!#3n1rfrQ!zs4!#ZIH!#@sO;Q1{O1S92!#3C'93!#3P,94O!#3c295!s956!#3v%96!~^$97!#3v6_!#3n-!sl$!sR$8!#3n5!tE$!#3n/93O1S99!#3n%99!sb%:O5S9;!$lz<!s+$!$JL$!#3b47!#3b'9<O4S9=Q2uQ7dO4S9>Q6AQ8QO4S9?!{x$qO4S9@!#Z[:8TO1S9!%?L+2S9B!#3v49C!#3v/97O2S9D!#3v2sO2Q9D!#3v297!#3v@!u{$O4O2S9E!#3v-!s^$9E!#3vH9:O3O3S9F!#3v+7!#3vB98!#@f+!$4z,!#@D$!#3|%n!#E6+8n!#Dr'9GO4S9HO4S9I!#3v0s!#3vA9CO2S9J!#3v2c!u#&9F!#3v<7!#3v,9F!#Z[0!%DU$S9KO2S9L!#3{,c!#3{,9F!#3{/99O2S9MO2S9N!s?&9L!sS84:!zt%2Q9N!#3{+9:!#3{'!sD$!#3{09M!#3{0!sg%S9O!#3{&OQ9M!#3{,99!#3{29KQ20Q1c!#3{%9K!#3{-9J!#3{0!{G$!zx4!#ZXH!#3x-!#@kB!#3s-P!#3M-QO!#3`3R!s95S!#3s&S!~c%T!#3s6RO1S9U!#3X,R!#3v&V!#3v6Q!#3v3PO1S9W!#3v&W!sb%XO5S9Y!#3v/!#3#$!#3|5[Q6\!#3|58!#3|+Z!$Hr$83O4S9[Q3=Q8pO4S9\O4S9]!#@c7!#3k0^!#3k5_!#3k0TO2S9`!#3k19BO2Q9`!#3k3T!#3kAY!#3k'a!#3k/TO1Q9a!#3kIX!#3k$b!#3k+8!#3kCV!%H'=!$NE$!#7i$cQ2uQ8!s1$dQ6AQ8yO4S9eQ2JQ!#3k19B!#3kB_O2S9f!#3k2b!u#&9b!#3k<8!#3k-b!#3k07r!{'%gO2S9h!#3k,b!#3k-b!#3k0WO2S9iO2S9j!#3k&h!sS84:!zi%2Q9j!#3k,X!#3k+W!#3k4i!#3k1!sg$S9k!#3k&kQ9i!#3k-W!#3k3gQ20Q1b!#3k&g!#3k/f!#3k1]frQ!zx4!#Z]H!#3k0!$sY&!~x,!&GV3S9m!#33&m!}x%n!$$;6}!#@$/l!#30&o!#3054~!#3022BO1S9p!#30&!$6;$9qO5S9r!#@$5!#?B$!{#0VQ6v!#3059!#30+s!$Ix$8PO4S9tO4S9u!{:$\O4S9v!$56=4zO1S9wO1S9!#jB+2S9y!#3@5z!#3@0nO2S9{!#3@2^O2Q9{!#3@3n!#3@Ar!#3@'|!#3@/nO1Q9|!#3@Iq!#3@$}!#3@+9!#3@Co!#3@'!~e%!#3F5{Q6\Q!#73'[O4S9~Q3=Q9HO4S:0!#3=0^!#3=BzO2S:1!#3=2\!t|&9}!#3=<9!#3=-}!#3=012Q8!&PU%S:2O2S:3!#3B,\O1S:4!~p,}!#3E0pO2S:5O2S:6!s?&:3!sS84:!z~%2Q:6!#3E,q!#3E+p!#3E3:5!#3E1!sg$S:7!#3E%:7Q:5!#3E-p!#3E2:2Q20Q1\!#3E%:2!#3E-:1!#3E1vfrQ!z}4!#YwH!#@2B4!#3@-:8!#3S3:!$ZE4::!#3f%::!~V$:;!#Y`84WO1S:<!#3n-:!$Yt%S:!$Z:6!tM$!%:l0!t>$!$Z:&:!$Z:$:?O5S:!$Z:0!~z%!s2&[!#|36S!#3t3!%5_$!#3u%:A!$fb$8!s3$BO4S:CO4S:D!#?y8!#3_-:!$Za5:!$Za0:;O2S:!$Za29yO2Q:!$Za3:;!#3_@:!$Za':!$Za/!s^$:!$ZaI:!$Za$:!$Za'!v+$!#3`A:=!#?z1!#?X$!#3`/[Q6vQ!#7c$UQ8xO4S:JO4S:KQ2JQ!#3`2y!#3`A:FO2S:!$Zc3[!t}':!$Ze;!%;+%!#3b&:!$Zg-2\O1S:MO2S:!$Zg-[!#?t,:!$Zg0:>O2S:OO2S:!$4m&:N!sS84:!ze%2Q:!$Zg,:!$Zg+:!$Zg4:!$Zg1!sg%S:!$Zg&:QQ:!$Zg-:!$Zg3:!$Zg$[!#3U&!$Zg/:!$Zg1!{:$:E!$5%Z!#LaI;Q!%GU,:!$Zg-:!$Zg4:!$Zg4:!$Zg&:!$Zg$:!$Zg64X!#3d/!$Zd&:W!#3d6!$Zd3:RO1S:X!#3d&X!sb%YO5S:Z!#YV;!#Y%$!#3^%!$4o$!#3^41!#3^&O4S:[O4Q6AQ9tO4S:\!{m$CO4S:]!#YQ:9wO1S:!%}'+2S:_!#3i5`!#3i0VO2S:a!#3i1:EO2Q:a!#3i3!$ZuA!uv$!#3i$b!#3i/VO1Q:b!#3iIY!#3i$c!#3i,!$NSC:W!#3i'!#39$!w<&~!$5/8!#7]$WQ9GO4S:dO4!#3f/:!$[:B:`O2S:e!#3f2Z!tz':c!#3f=!$NO-:c!#@J3:<!{0'fO2S:g!#3p,Z!#3p-c!#3p0XO2S:hO2S:!%E5&:g!sS84:!zq%2Q:i!#3p,Y!#3p+X!#3p4h!#3p1!sg$S:j!#3p&jQ:h!#3p-X!#3p3fQ20!x?$!#3p$f!#3p/e!#3p1]frQ!zz4!#3p9!#3L-!#Yh:!s>/M!#33-!&m_4:!#M/4:!#M/&:!#M/$:nQ5iQ5!#rS6:l!#33+!sA3k!#3N21MO1S:o!#3N&o!t'%pO4S:q!#3N/!~\%!{8&!$g$%!x?%p,1qO2S:rO2S:sQ:BO4O4!#?a7!~v1t!~v4!~s1nO2S:!#r>2:_O2Q:!#r>3:!#L?A!uC$!~s%!#r>/!s^$:vO3dQ!%#@F!#WW$!#5l&!#>[$w!~H05~Q!~%%fsQ:tf!$|p4!$|k$Q!$|f$!#3y/p!#3y$xQ:r!|A'x!|A+!{<%tO2S:yO2S:z!sL8!|I$oO2S:{O2S:|Q:z!sK64:!xW%2Q:|Q64!}4'p!}4,o!}45{!}42!%%X$:}!}4'}Q:{!}4/o!}4,!sm/y!sG$65!yK$!$}z%g01c8S:~!%L2$cVp,2rag01e?Q!$~s$2S;0O2S;1!wP$L!sN%egS;2Q19f0g01fLS;3!%~p$g1S;4O2S;5O3g01gVS;6!$uq&3i281b!wI$8Q!t?$!zd-3!zU$;7!t3+Q!t-$Q;1Q!t&$f0!|I$!st-!so-D!%@`&!$|H$;8Q1D!sl0!t6$f0O2!ss%Q;7O2S;9!sw1i291z!s|$9!tm%!$z='!sq-f0Q!s^3!uH0!s>+!s^+f0!sS63N!sS0O2!t+%!t@%;9!v[$i!$~i%1O!#Q@&;8O2g01jc!s?,1JQ;8!zZ$Q65Q;8!sT%!uq3!sM&;0!z7$!u73e!w84!sG4;4g01lOO6!#;g$!tv%4SO3S;:Q4;!s6%!%,;%!tO2;:Q;5O3S;;!v;0eO3!%Va&!%Ab~!%Ab[ofpOL!#6}&!#3m0:s!#3m%S;<!#3p6!#:F3!#_w07=!#9W3;=!#9W%;=O2O3S;>g01n!#9;&!%qG$!#9;$7=O1S;?!#9Y-!%-F2!|Z%!%9m$3S;!#RN&!tz$!wH+!#5s3!#8M/;>O2S;A!#8M2tO2Q;A!#8M2;>!#8M@;!#Q,';B!#8M-!s^$;B!#8MJ!s+0sQ2r!%8,$5WQ9<!%Pt$!#8i&!sP/5{!#Pe+!%8=&8O!$8D&!%OvF!%9w%;C!#^8-!so&2!%P2&O4Q:s!sa07G!#==-f!#[p%A!#R=$!se&n!$,+&!%8F%tf0fsQ2Jfr!#:S5!|N/f0O5g01n_S;DQ1Ifq!&]<&!&#B+n!%d-,fm!s3/l!s3/k!s3/j!s3+!&-6'!&+;M!&+%'!&',-i!sE,!&&}&!&%E-h!tM/!&4',WQ1\ff!&%ENS;EfFf`g020GS;FQ2UQ!%Na$44Q2RO1S;Gg020nS;HQ6W!s<$SO1S;IO2S;JO3S;Kg021KS;LQ2M!#97%2MO1!sQ$LQ1DO1Q2MQ2Mg0220!t'+f1!sI$f0O1O3!sZ%!%Qn$g02!s1&2!#8E%!#Ja%S;MQ2RQ;G!#G1%;GO2Q2TQ;Jg0230!t3%!tR&!s%$g023VQ44!s%&;Hg0246Q1ZQ6W!sj&6WO2Q2SQ;I!s{'IO2OBO<S;Nf7O4Q;KQ;FQ2Q!v3-OO1S;O!s1$PO1S;PO3S;QQ!uv?;MQ2OQ;O!t3'OO2Q2PQ;P!s7'PO2O<S;Rf9O4Q;Qg024YS;S!t;&TQ1sQ1t!s^$S;UQ;S!wa&V!s?'GO2S;W!s?$!tb$X!s?'PO2S;Y!s?$!w}$Z!s?'!x-$[g025>S;\Q2h!#6v&_!#6X$]O2S;^g025fS;_Q1tQ2hO2S;`!sg']O2Q!s?$g026BS;aQ2h!s<$S;bO2!%Le$!%M<%;c!s[&!si%dg026_S;eg027;S;f!s`%f!#=}$000i2:2Ha!xd$:S;gQ;dQ;e!tF'!t'/!sF$hQ!u6,8O1S;iO2S;jQ!ty,i!ty'Q!tt&!sH$k!tt3l!t7&!t_&i!t_,!tY'm!tY1k!tY3n!z:']g027_S;oO1Q1EQ;oO1g028K!zT%8iS;pQ1Df2O2f1g029G!y>$O4S;qg029eS;r!s8$g02:CS;sg02:gS;t!s;';RS;uQ1GQ1Gg02<1S;vg02<QS;wQ!sL&Q!sG'Q!sB$=5S;x!tM%=`S;y!tu$3O2S;zg02>CS;{g02>j!zM$!sD%2!#E5'|g02?MS;}!{F$A!#P88!#yl$!#=60~O2O3O4g02@0S<0O7S<1Q2IQ1GO1Q!tz9Q!tu$Q;zQ!t`$@PS<2!s7$|Q!tN%1NO2S<3O3O4Q<0O7O8g02A3!sr,vO2S<4g02AUf0!&&]$3RQ2!%5F&Rg02BGf0f2O2Q2dO3dg02C3!t%$tf1O3O4S<5i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y@$>i2?4__x!#4g$?!y''sf0g02CRf1Q!v7$2S<6Q1sf1Q1Jf2!uN$!yg0>!s+$?f0p!'<i,LOO3S<7i2@7__arith!tO$@i2A8__sat129!s8$Ai2B!s8&30!s8$Bi2C!s8'1!s8$Ci2D!s8'!%YV$Di2E5cstr!s5%Ei2F!s5$!sV%Fi2G!s5$!sw%Gi2H4cstr!s4$Hi2I4LZB!sB%Ii2J3LU!s3%JO8!&rv%!#<`&!%x=$4g02CoS<8Q;!$Jj$2O4Q!#9{$;KQ;Nf8!#7%-;QQ;Rf:O4!s0$TQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q;^Q;cQ;gQ;hQ;jQ;lQ;mQ!}O&]Q!}G/Q!}:%1O2S<9Q!}#&!zSA!zH&z!zH'SO2S<:O3S<;g02EVS<<!sJ&!sP+<3O3Q!|G+5eO1S<=!{|%!z|$Q<4Q<5!y|%!yp%!yg%!y_%Q!#NO%DQ1Jf0!t?&>!v]$!s6$NO2Q!su%!yH%!yB%O!wt%@!xv%!xj%!x^%!xR%!xI%!x@%!x7%!x/%!x#%!wx%!tE'T!wr+Q1m!~l$<?O3!#PM%<!{B$!xH%t!xH$f0O4!#Or$f1Q1Tf0O6!sF&s!xh&TO4Q!#B\$t!s8'!#@L/h!#@L-S<@f0fb!y&0:!y&5<!y&]!y,6q!x{,s!x{8!#4rO!xy'|Q<:!#4b,!xfA!#3?/!#3+0S!#3+8Q<7!xce!}]+t!}],TQ44Q<8Q<@!}X8;!wT5=!}Xl!}N[`O2S<AO3S<BQ!}I,;!sE&9U!}6\!t#$CQ1JQ<>!sn&!}/{a!wD&:4O2S<D!}&,!y&$!wm%w!}&6a!}&-v!x5&a!}&+w!s8'!}&-nfj!}&1Ef0fd!xT0=!xT5?!}&~!}&nA!}&g`!}&~!}&+w!}&,a!}&'!#;\8>!wT5@!}&~!}&H20O2S<FO3S<G!}&-B!sE&!#Yq$!}&W!t#%H!}&$C!sn&!}&z!&9]$!wD%1n!#;3$I!}/,IQ!}/+z!}/521!}/-y!x:%21!}/+z!s8'Q4lf0fS!x?0@!x?5B!|m~!|mnF!|mf20!|m~!|m+z!|m+!#xc$<8Q4l!|m8A!wT5C!|m~!|m9;z!|T-G!#Dp+1~O1S<J!|\Uf0!|Q$HQ!sc%!|Qy!#p{&!#|f%l!|R%K!|R,K!|R,}!|R4p,1q!|S-|!#Lb%1qO4g02F=!#il~!#il`{f|!&7LF!%Uq'+01PO2S<L!#ec$!s;+XO2S<M!#ep?!#e8'5U!#e8$<N!#f%'!sn+ZO2S<O!#d^&O!s?,RO2S<PQ5{!#fCG5x!t1&Q!#fC8!s|'SO2S<RQ;C!#fPE{O2S<S!#fS&!si+YO2S<T!t&'n!s?,QO2S<UQ5[!#fm&p+01@!#fR,~Q2Jf}!$0w,<Vg02GaS<WQ!+&H%2H;S<X!s4%Q!s/~!s/8>Q1>!s/$@Q1@!sA1C!s%$!&,4$!#l,F!w^'<R!w^&Y!vF,bO2S<Z!yf2jO2S<[!yfI!s[+`O2S<\!t0&]!ys5lO2!wn'!yp-dO2S<^!su6UO2S<_!su&`!z6H!sb+aO2S<a!uK%!z@@eO2S<b!sh6VO2S<c!tL&d!z^Ep!&5~%<e!za4kO2S<f!tK'!za-cO2S<g!tK6TO2S<h!tK&i!{#/R!{#,!{K$Q2Jp+01P!#s_,2>Q2?!#xp$:r!'D+,Af@f?!#5--Q<ef>!+,U-!#5?`!+-;$f4OOf!#zl,f2Q2Jf0!#po,!'DH$!'am+0O3S<jQ!'`+0!s;$k!s;$vQ1If0O2S<l!s6$pf2O1!s0$!'to$3O2S<mQ!'T0'0!#8M,S<nQ1r!'v2&0p!&,`$Q1rg02HUS<of0!&B6-<p!'Eg+0!'vS,Q1of1O!'vN/S<q!sR$sQ1t!xj&Q1s!s0$Q!'v#$!s$7i2K2m'pB012KO2i2L3apv!s5$LO2i2M3fc!sD%MO2i2N2F!&,V$NO2i2O2t6!s4$OO2i2P2t5!s4$PO2i2Q2t!#;T$QO2i2R2t!#oh$RO2i2S2a7!s4$SO2i2T2a!sl%TO2i2U2a!sl%UO2i2V2a!sl%VO2i2W2a!sl%WO2i2X2a!#bu$XO2i2Y2a!#c9$YO2i2Z2t!sB%ZO2i2[2t!sB%[O2i2\2t!#i}$\p+01ZQ!#6[&!#6M~!#6M~!#6M/P!}Y&rQ!#3s&!}y+iO2S<s!#6@Q_O2S<t!s{&u!#6@'!#3C+OQ<gQ!~p'!#5c8<]!#5H7<^Q!#6C$!#4uDMO2S<v!#4u&<[!sk'nQ<ZQ<Y!#4=-Q!#4=0P!#4=%O!#4=Dp+01k!#4@4v!#4@~!#4@?!#41$!#3z$!#3p2!#3e$!#3R4!~S$rQ!#3=$!~o2M!~o+M!~o>!|%$K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&WO!}q+!s-$YO!}e+!s-$[p+01Y!}Q~!}Q9!}Hw!#FZ&wQ!#?p%!|k,hO2S<x!}HR^O2S<y!s{&z!}H,!{{+O!{{/!}H:u!}H9!~$'!}HELO2S<{!}H+!sU'8nQ<aQ<r!}H/P!}H1O!}H&N!}HIjp+01i!}K3{!}K~!}KuM!}K>L!}K+L!}K~!}Kap+01X!}C~!}C0!}:w!#QS$S<|Q!#:j%!|],gO2S<}!}:R]O2S<~!s{%=0!}:,!{m+O!{m/!}::z!}:9!}r'!}:EKO2S=1!}:+!$:;'nQ<\Q<w!}:/O!}:1N!}:&M!}:Iip+01h!vL$!}=0=1!}=~!}=uL!}=>K!}=+K!}=~!}=Y!&yB+!}9~!}0p<QQ!#:A%!|B,fO2S=2!|wR\O2S=3!|w&4!|w,!$Bg,!{R-!|w9=0!|w9!}W'!|wEJO2S=5!|w+}!|w-tQ<|!|w/N!|w1M!|w&L!|wI!|r&+0!%bQ$!|w,5!xr+!|~~!|~sK!|~>J!|~+J!|~~!|~Qp+01S!|ry!|inNQ!#9p%Q<b!|\R[O2S=6!|\&7!|\,}!|\-!{7,!|\:!#]U8!}<+!|\EIO2S=8!|\'=2!|\-yQ<Q!|\/M!|\1L!|\&K!|\I!|W&+0!#jO$!|\,8!#ij++01`!|_~!|_qJ!|_>I!|_+I!|_~!|_Ip+01R!|Wp!#DCu5W!{o&9Q!#9X%Q<^!|_I<O!sa&:!|R+!{,,O!{,/!|R:7!|R9!}2'!|REHO2S=;!#:0'!#gU&8nQ<~Q<N!|R/L!|R1K!|R&J!|RI!|M&+0!%[f$!|R,;!|R0_p+01^!|U~!|UoI!|U>H!|U+H!|U~!|UAp+01Q!|Mg!|Dw7!{a&<Q!#9@%Q<g!|DJT!sa&=!#9p+!zw+O!zw/!|D::!|D9!||'!|DEGO2S=>!|D+!#rA&8nQ=3Q=9!|D/K!|D1J!|D&I!|DI!|?&+0!%X4$!|D,>!|D0^p+01]p+01\!|G~!|GmH!|G>G!|G+G!|G~!|G9p+01P!|?^!|6w9!{S&?!#8|&Q<Z!|6JM!sa&@!|6,!zi+O!zi/!|6:=!|69!|n'!|6EFO2S=A!|6+!#x^&8nQ=6Q=<!|6/J!|61I!|6&H!|6I!|1&+0!%TW$!|6,A!|60!|1%p+01[p+01Z!|9~!|9kG!|9>F!|9+F!|9~!|91p+01O!|1U!|$w=!{E&B!#8`&Q<a!#L7QWO2S=C!sn&D!|5,!zh+O!zh/!|5:@!|58!|m+!|5EEO2S=E!|5+Z!sk'nQ<OQ=?!|5/I!|51H!|5&G!|5I!|0&+01!+rN/Q=E!|50!|0-p+01Yp+01X!|8~!|8iF!|8>E!|8+E!|8~!|8%p+01N!|0L!|#v3j!{7&F!#8Q&Q<\!|#@<d!{a,!z<+O!z</!{a:D!{a9!|A'!{aEDO2S=G!{a+a!{a-TQ=B!{a/H!{a1G!{a&F!{aI!{\&+01`!{a1G!{a0!{\3p+01Wp+01V!{d~!{dgE!{d>D!{d+D!{d|!t+%!{\B!{Sv2!#z`%=HQ!#7o%Q<t!{SA`!{S,a!{S-!z-,!#pv9d!#AE8!|3'!{SECO2S=I!{S+\!{S-MQ=F!{S/G!{S1F!{S&E!{SI!{N&+01_!{S1I!{S0!{N9+01U!{Sap+01K!{V~p!{:'!{V:C!{V+C!{Vt!s|%!{N9!{Ew}!{E&JQ!$BQ%Q<y!{EAi!{E,\!{E-!yx,!{E:`!{E9!{}'!{EEBO2S=K!{E+t!{E,=CQ=H!{E/F!{E1E!{E&D!{EI!{@&+01^!{E1K!{E0!{@9+01T!{Ee!#Ts$!{H~!{+&!{H:B!{H+B!{Hl!st%!{@0!#@'vF!{7&LQ!$L0%Q<~!{7AY!{7,!yj+O!yj/!{7:i!{79!{o'!{7EAO2S=M!{7+y!{7,<cQ=J!{7/E!{71D!{7&C!{7I!{2&+01]!{71M!{70!{29+01S!{7eIp+01Hp+01G!{:~B!{:>A!{:+A!{:d!sl%<W!#7:x!%C6$S=NQ!$Q@%Q=3!{%Ar!{%,!y\+O!y\/!{%:Y!#H-8!{a'!{%E@O2S=O!{%+~!{%-_Q=L!{%/D!{%1C!{%&B!{%I!#ba,!{%1O!{%0!z|9+01R!{%e!z|%p!+h@'!{+|A!{+>@!{++@!{+\!sd%<W!zsf;C!$]p&Q=6!zbAw!zb,~!zb-!y=,!zb:r!#6e8!{B'!$cBA~O2S=P!#}['3!z_-hQ=!#t//C!z_1B!z_&A!z_I!#a2-!z_0P!z_0!zZ9+01Q!z_e!+ot2OO!uM2!zbV!$[0$p!#>n,!zm4@!zm:f~!zj$f~!zgTf~!#>f0!zSR5{!$Uv&Q<O!zSA|!#{_+3!zS-!y1,!zS:w!zS9!{3'!zSB}O2S=Q!zS+6!zS-!$kY&!zS'B!zS1A!zS&@!zSI!#_P-!zS0Q!zS0!zN9+01P!zSe!+wD2!zS%!uM6!zVI!sT$!zY3B!zY7!z=%!zV7}!zV%}!zVLfo!zN$!zES[!$Rs&Q<T!zEAQ!zE,6!zE-!x{,!zE:|!zE9!z}'!zEB|O2S=R!#=S'O!zE-!$sv+!zE%A!wv1@Q2Jf~!zBI!#^1-!zB0R!zB0!z=9+01O!zBe!+~[2!zB%!uJ7!zBL@!zB3A!zB8}!zB/!$iT8pO!$iT/!ze,|!ze%|!zeDf}g02JGS=S!zY&<V!wW?!#Z5-!$Vk/S!wW0!wR9+01N!wWe!,'/2!wW%!$xq>O3S=T!v:$!$n}+}O3S=U!s;$!$n}+!s;$V!s;$vQ1I!#6j$W!x#%f~!w|3@O2S=X!~3$!%$p,!$o$%=Y!x:-}!|=%Z!x=$of}!vJ+O2S=[!xM,}!xM2o!xM1S=\!xP,{!xP%{!xP&S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=e!+;>$!xY$O2Q=TeQ=SQ=UQ=ef^!s1$VQ=dfZ!s1$WQ=cfbQ=S!ux'=bfg!s@$XQ=aff!s1$YQ=`f0!s1$ZQ=_fi!s1$[Q=!su$!uQ&!%U_3!&3x-!s8'!'sR&!s$5!%ce,!,xr3}!+XX$O4fFfEO4Q=[!uI%\Q=]fhfe!#4;&!s$S!%,T~!%,T`Q<VOMeO4i2]2STpB212]!s+$4i2^4FRhi!s4$^!s@1_3PA!%1T$_!s?1`3DI!%1[$`!s?1a3LOW!s3$aOBi2b3sf!%27$bOB!s$?!sJ$3!sl%!s2'0123n0112801!+C,$f0!%3Q%!sP%8!sd'!+7D&WQ2>Q!,5e8O7O3ei2c2LU!sb$ci2d3LZ!tG%di2e4SSP!#59$ei2f4SSP!$u4$f!%gR$!+/{'10121!+9V,4i2g3VAA!s3$g!sSEh2BY!s2$h!sRC!s+$]!sL+1!sL>^!sLCi2i2WM!s2$i!sREj2MU!s2$j!sREk2MI!s2$k!sR=i2l2Hr!sL$li2m3FOK!s3$mi2n3FR!tf%ni2o3APC!s3$oi2p2HS!s2$p!s+$_!s+$`!s+$ai2q2F!tE%qi2r2_!%8z$!t1%Li2s3pad!s3$si2t4dig!,$u$ti2u4j128!s4$ui2v3ahi!s3$vi2w3alo!s3$wi2x4l10!+5>$xi2y3pl!tV%yi2z2pl!s2$zi2{2z!%gp${i2|3s2!t6%|i2}3pf!+~%$}i2~1!ti%~i302stpB013!v`%5i312fc!s8$!z/%Ni323x!s3%32i333x!sR%33i343x29!s3$4i353x!u@%35i363x27!s3$6i373x26!s3$7i383x25!s3$8i393x!yJ%39i3:3x!|w%3:i3;3x!%oq$3;i3<3x2!tP%<i3=3x2!tP%=i3>3x1!tC%>i3?3x1!tC%?i3@3x1!tC%@i3A3x1!tC%Ai3B3x1!tC%Bi3C3x1!tC%Ci3D3x1!tC%Di3E3x1!tC%Ei3F3x1!tC%Fi3G2x!ul%Gi3H2x!tN%Hi3I2x!tM%Ii3J2x!tL%Ji3K2x!tK%Ki3L2!%de$3Lg02Jb!#7G~!#7GC!-:rbQeo").
Qed.
End PrintfCore.
