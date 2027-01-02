(* reloc-zl14c 49e71e0a8275083bc99616d0035ded44 *)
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
Ltac2 kr_t_F_printf_core_exit1 () := KReplay.lz_vm "#$<uI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!th=uni!th~!th=4finvC9!tEs3Lib5Frame5munchK!wYA2!v7=prod!z9/!sF81!t-B1!uXy4Step8rw_cells!x'~in4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}Z>Z03!}5G1!zC~!zC:8lo!va%I!zGyCells4cell00K!t1~!t1%5!zK<3nat!#5Z-!sE71!{q25Logic3and00!xh<2le!xg@1!s`>t!yf=pow!s}@2!|ey3Mem7mem_inv!zK~!zK:1W!#5e~5wmono!|q~!|q;hi!#4T%!uS~3stk!y%}8bytes_at!t1u6C!vC$<F_fmt_fp_lib2zb!wm~in9F_pop_arg7va_area!t=~in:F_syscalls7got_ssp!#5a~!#5a$1C!#E+?7Z_to_bv!uo~!uo09ssp_guard!#>NyExec3evt!~>~!~>:5POST!#@uy6MState2MS!#3C~3mkRK!#IpB2!~Z|8PropExec7seg_rom!x2~!x2:9zb_length!#>B72eq!#LJ=3nat00C!v_<!t#%!#7DyArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!tDy8StepFast;sf_evt_stepK!#S3C!#5PAD!#5P%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!#M3<bool0!tFB7Prelude4tree02!sSO1!~-D!sH3!{P,1C!t7:?!s<2>!tG$!sE+:fetch_wordI!unA0!v6B2!tPZ8is_ecallI!x>M0C!vuADecodeC:d!s-$_any!{T~Fast?sf_install_load!{5A6bv_addC!y2Isext!svA:bv_extract!#KG=N!y;M6BvBase@le_!#Dt$to!y9$K!xQY>machine_result01!xYA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state00!ym~!ym'load8_direct!t=~Fast=sf_addr_ztobv!#RG;6of_natC!#4:68eq_trans!zpA;bv_unsigned!#@2~!#@2$9b_add!|V$!#FGxStepD!uF'_!#:K&!~A$!vB67f_equal!sC86eq_sym!wC<9add_assoc!x{~Fast6!x{$1!t4~Fast7sf_refl!uC~!uC,4!#>qM5!sRG;branch_cond02!#D|;4negb!#4PH6bv_eqb!v,~Fast8sf_cong!xL~!xL$<sf_!vA&pc!{U85proj!#_V<3eqbC4!sC&4Bool!s'$=negb_true_iff!t#83no!#`9<7eqb_neq!s`89False_ind!tH6>!tH$f!sH%ff!#5z<eqb_eq!z/N8!sRHaluop01!y6~!y6/TC!#<nC5alu64!#7j~!#7j$8alu_addi!xC=add_0_r!#:6;ind_r!tx~!tx&6v!tv%!#;G?9bv_!#;E%!#DYDn!sKFnot!wsE2w!#XB~te6ret_pc!t2~te;!t2%_fold!#=e}@!#=\&lit_self!vW~te6w1_lit!#35M4!t^y!#\K$;stk_release!#5['9micromega;ZifyClasses7rew!#5`?3mul!sjB5mkre!#AE87iff!#AF64Znat5Nat2Z7inj!#8U$!t3@6mkapp2!so+5!sn$8PeanoNa!#Xe+!t7B!sIA9is_nonneg!v-<>pow_po!sN'!#]R74True!#to=:pow!sf+!ul4:ZM!uw,!s_$!y5$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!$'b=unit!t~G3!w#<8B!um&!sH6!z4-CZ!sT$Checker_sou!#B&,!sX8=!sX0C!yd<4find!#3q<su!#G`y!#q\$:cells_size!xAI!$/ozExec8evt_done!#aJ9x!$%R92ex!$5P~ain:StdioFile!#sI$!vT$!tt83and!$/h~!$/h:7S_EXIT1".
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
  Lemma L_EXIT1 : S_EXIT1.
  Proof using LO.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit1 ()) [] "#,`#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;S1;Q10Q11Q15!tU%<O1pB1!u6$=g002]S1>!si>3;S1?Q1<O1S1@Q!s%$g003[p,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg005US1Ag0065p,2Fpp,1Bp,2BS!u5-!u'm!tyPf=OJg007lS1Bg009NS1Cg009nS1DQ1>Q1>O2S1Eg00:NS1F!s9%!t,&1qO4g00:nS1GQ1EO1O3S1H!tO$f>O3g00;NS1Ig00=2S1Jf?g00>ZS1Kp,1qg00?7S1L!zk5?US1M!y?&O1S1N!s/'OO1S1PO2S1Qg00@:!uD&!w2,f=f<f;f:f9f8f7f6f5O<O4Q1IQ1Jf@Q!tG%Q!tB0M!s21!|3&RO1S1SO1S1T!tK%!s=%UO2S1VQ!v@$B5S1Wg00CXS1Xg00E;S1YQ!s%gg00EZS1Z!tH,!tN'[!s95\!s95]f5O2Q1GQ1WO1O3!uw+A!uw8!un%M!v$'!uw&^O1S1_O1S1`!t%/aO2S1bQ1CQ1WQ1X!uSV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,]!|E5c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s95m!s93!s$cS1n!sKE!s$~!s$vS1o!#5q2g00F9S1pg00FTS1qg00G0S1rfAO2g00GNS1sfAg00GjS1tg00HGS1u!#6$-vQ1uQ!#Ax$wO2S1xO2O2Q!sx$HeS1yQ1JfC!s8$Q1Bg00JG!#>A21q!#<>%2APO6S1z!#<0$CO3!sm%L;S1{Q1J!s=/!#7y%C!#7y@!tq&|O1S1}O1S1~O1S20O1S21O1S22O2S23g00M]!#?p%!#?ll!#?b%O>S24O4!u@%OXS25!u-$!uh$Q1Q!s@'Q8S26!s@&1Ag00R[S27!#@C$O1!sL'TDS28!sc$!#@O+!v,0g00V3S29!#:@$g00WcS2:g00YFS2;Q19g00YlS2<O2O1!xv,S2=!#;l'CQ2<!#;#%2:!u=,!sT0>O4O2!s$/g00[^S2?Q1Jg00]=S2@!#Ep~!#Ep@fCOFg00_5S2Ag00`US2Bf_Q!uv$Q1QO2S2C!tc,f^f]f\f[fZfYfXfWfVfUfTfSfRfQ!sZ%fCO2fPfOfNfMfLfKfJfIfHfGfFfEOOp,1F!t&'u!zC1!s%8MQ1~!}G+2DO1S2EO1S2FO1S2GO1S2HO1S2I!}m+2S2J!ub%g00b5S2KQ1:O1S2LfDg00bWS2MQ1JO1O7O3f5Q!}%%E!}%'Q!|^'F!y@&!|Y,F!yR/FQ23Q!zi&Q!zd%F!zd0Q!z_%Fp,1AQ!zZ2Q28!sT$!zU9FQ29Q!yy-FQ2<Q!y[5!t~2G!t~4G!s{/G!t~5G!t~7G!t~;G!t~<G!t~2G!t~7Q!{T$Q!{O~!{OEGOFQ2AQ2BfcQ!{:0bfaf`f_!{B7!{:&GO2!{L'!{B3!{:'!z4&Q2LfHQ!yz/0!wm/I!wm4J!vj/J!wm5J!wm7J!wm;J!wm<J!wm2J!wm8!tj1K!sg/K!tj5K!tj7K!tj;K!tj<K!tj2K!tj5!yW~!yWLK!yW+g!yW1ffefdfc!y_7!yW&KO2!#6,2!y_'!yW6L!yW3!wY,M!vV/N!wY5N!wY7N!wY;N!wY<N!wY2N!wY6!sS+O!tV5O!tV7O!tV;O!tV<O!tV2O!tV3!y/~!y/LO!y/+k!y/1jfifhfg!y77!y/&OO2!#<>:!y/6P!y/3!v2$Q!wE5R!wE7R!wE;R!wE<R!wE2R!wE4!tA+S!tA7S!tA;S!tA<S!tA2S!tA1!x^~!x^LS!x^+o!x^1nfmflfk!xf7!x^&SO2!#9b:!x^6T!x^2!w0%U!w07V!w0;V!w0<V!w02V!w02!t&+W!t&;W!t&<W!t&2W!t&/!x2~!x2LW!x2+s!x21rfqfpfo!x:7!x2&WO2!#8=:!x26X!x23!vq$Y!vq;Z!vq<Z!vq2Z!vq0!sd%[!sd<[!sd2[!sd,!wU~!wUL[!wU+w!wU1vfuftfs!w]7!wU&[O2!#6c:!wU6\!wU38f]!vS<^!vS2^!vS-!sK+_!sK2_!sK'!vv~!vvL_!vv+{!vv1zfyfxfw!v~7!vv&_O2!#4{:!vv6`!#:97a!v:2b!v:'g00d!#m}%O1g00f=S2Ng00fWS2Og00g6S2PQ1<!|1/2S2QQ2PQ1>!s9&2S2RO3S2Sg00gV!x/+1Q2NQ2O!sQ$<g00i<!sA,O2S2Tg00j[Q1[!sH$:!sC+2S2UO2S2VO3S2Wg00k2S2X!x1~!x1IdOFS2YQ2Bp+01A!x40p+01@f~f}f|f{!xA5!x7&dO2S2Z!#5,:OOS2[!x=4e!x='g00l]S2\Q11Q17O1S2]Q1u!#lr,!#T`4!s+/M!s>1!s%/TO1S2^O1S2_!#_\,2!#mY,!s9'a!s95bg00m@S2cQ2]Q2bO2O3S2dg00n3S2eg00n_S2fg00oKS2gQ!u6&!t<$h!#Vy&!s4$iO1S2jQ2cQ!s?%!t;$!st$kQ2\!s;$v!sD-`!sD%!sw'SO1S2l!s@$_O1S2m!sQ$lQ2m!sj%nO5S2o!t?$4O1S2pQ2Ag00okS2qQ1:Q!s+@g010X!#We%rg011ES2sQ1:ffO2Q2rO4Q!s5%uO2S2t!s8/}O2S2u!sr'r!s<&n!s]&S2vO4S2w!s=%!yd$O2S2x!tP1!s\&Q2Z!s]+y!so&yO2S2z!t,3j!sN+{O4!tY'!zr$O2S2|!u\7!sa's!sa+}!s8&{O2S2~!sN3l!sN'30!t//@O2S31!t%9p!sY+2!s8&wO2S33!sN3h!sN&O4S3!s'$5O4S36Q2L!wk=!sb't!t2+7!s8&|O2S38!sN3m!sN+9O4S3:!wG+tpO2S3;!t+9q!s\+<!s8&xO2S3=!sN3i!u8->O4S3?!s?%Q2CO2S3@!u8?r!t2+A!s['!#`34!~,5M!sA:4O1S3BO1S3CO1S3D!}v3!~+23EO2S3FO2S3G!th3k!th+H!{E+~O2S3I!u@9o!sV+J!s8&vO2S3K!sN3g!sN+LO4S3MO4!vX%Np!#c%6MQ!#bB/3O!#6$5O7S3Pg011gS3QQ!$-B$2]O1S3RO1S3SQ2sQ3RQ2dO2S3TO2Q2NQ3Sg012AS3UQ1JQ2JO2Q3TO3dQ3Qg013CS3Vg013cS3WO2S3X!sZ$Vg014CS3YQ2dO1Q3W!sW%!tA$Dg015CS3Z!$&j$3[O1S3\!tI$[Q1FQ!s?$Q2oQ2pO4O2S3]!tW&\g015oS3^!s{&]O3dg016`S3_!tj$!u[%feg018OS3`Q19Q2Cg0194S3aQ2l!s7$nO3O3S3bQ1[Q1@g019_Q19g01:H!s-&ff0O1O4i202bspB0120S3cQ3F!#5H$;fS3d!u>%<nS3eQ1=O2S3f!u3$eQ1=g01=WS3gg01>@S3hQ2h!xG$kf0!}`=!s+$3LQ3K!#5}$3IQ3JO4S3iQ!#5N;;Q19fe!#Kv$!y?$j!yQ&zO2S3kQ3H!#5=0BO2S3l!t:':Q2|Q!}>%mO4S3n!#3PB!#7g$S3oQ2uQ2vO4Q!~o+3AQ2zQ!#6U$S3pQ3@Q35!zo$5!zl$!wS&J!zu&2pO2S3qO3!zc+O5ffO4O2i211x!w:$1Q!xM$?0S3rQ3PO2S3sg01@7S3tQ1JfeQ1Q!#o?'fcO1!s3,b!s3/a!s3/`!s3/_!s3-!|^-!#>X7!s2n!s%z|O1S3uO1S3vO1S3w!#4~>!s$?S3x!sKE!s$@2O1S3y!vy:!s%P!vRL!u&iz!#v#,3nl!yP/!$:[%!yG3!#{'$!sc${!yb=!#E31!s21!#9w$|!thA}!zt,^!tS/3FO1S3~!tI7!zmkSO1S40!tm<!s$;2O1S4!|{-]!}0/\!s3+1XQ1]f[!$$T/!s$BQ1kQ3FQ3bfU!#9J&WO1Q2sQ1WQ3~O2O2g01AfS42Q3b!$#832!tn$S43O1S44O2S45Q1KQ1Qg01CSS46Q1kO1S47!sm$D3S48Q1:Q3b!vz'KQ1QQ2mO2S49O2S4!w;'45O2Q!sS4g01DQS4!#5M$CO2S4<!#HJ$2Q4:g01E;S4=Q2CQ2lQ2nO3g01FgS4>!t3'O6g01HWS4?Q!$D@$!t#$O1S4@Q49!uT+KQ1P!s~&S4Ag01I4S4BQ1>Q4AQ49g01IPS4C!sS%!sP$3O4O6!t+$J3S4D!s@$44Q1P!v~$Q!sa$4O2O5O5O:g01KYS4EQ3sO1O;Q!#Q'%YQ!#?t%!#?U7Q2\Q!#NJU2iO1S4F!yf1S4G!yy3S4HQ!#Mt$4HO2O3S4IQ2eQ2fQ!#Me$2hQ!#MM-!sg$!sM$J!sD32j!#MH&2lQ1r!#M8%1r!sU%KO5S4LQ2pQ2A!#;5&!#HD,3?Q!#F81!#Ex&!$&L+2S4MQ3H!#=m%MO4O4S4NO4S4!$#V;MQ2HO1S4P!ug+2S4Q!#C[84RQ3QQ!#CF'4IO2S4S!#CF&Q!#CA$3OO2Q4SO3dQ!#C+&Q3YQ4I!#C#-!#Bg4!up$O!|6$!#D@&\Q3^!s^%4!#D8$!#B]0!#>'%3FQ!#BS'4KO3S4UO3S4VQ1[Q3c!v:+!vO$dQ!#Au,Q3gQ!#Ak'4J!#Ak'!#@/-!#?I$!#@//}Q3GQ30O4Q31Q34!#GT$!#?e/3OQ!#?Z7!#?U'Q3rQ4RO2S4WQ!#?K&3EQ2>Q1Z!u#,4Vf2!#4#4!$0'/!}=%XQ42Q4VQ3EQ1KQ3EQ46Q1ZO1!#3,'4V!#3Z+!#3$$3FO2!z7%2!sA,3E!s9'4=Q3FQ2l!vo$Q4>!sA+6g01M@!s5$Z!}s&!z}%O5O:Q4EQ4W!}n1!z7&!yh8!}nCM!}n912!~C:!sJ+RO1S4YO1S4!$IC'S4!$I;,S4!$I544!$@%44^!~V'^!}X%_!~V31uQ1_O1S4`!~^-]!~^'a!#Y,5!tH$!~c-uQ4[O1S4b!~k&4!#Z_$4cO5S4d!~k0!s+0w!#H|,yQ4M!#G:%Q2|Q35O4Q2LQ!~W%e!#O+9!~O,S4fO2S4g!~R:h!~R1_O2S4i!~R24QO2Q4i!~R4_!~RBd!~R+j!~R0_O1Q4j!~R=2C!~R-cO3O3S4k!~ORa!~OM4M!~O2S4l!~R24Q!~RGhO2S4m!~R+23!#C~,!$;8,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#B^FS4n!#5`0kfCQ!#5=%k!vT$KQ23!#5=4k!#Aq/4bO2S4oO2S4p!#Ov&3!sS84<!}-%2Q4pQ!#A\'4c!#5R$!sq&O6Q!#AR'4@Q4o!#AJ0!sg%S4qQ!#AE%qQ4oQ!#A@+4b!#A@&Q!#A;%22Q22!#6F+22!#A;&Q4EQ4m!#6F1!}~%!}\8!#6F<!#617!sG2!s+-3|O1S4r!#5Y-s!#5l2!s$3S4t!#5|&t!#4i$ug01Nfg01OR!#AU6s!#5W,hQ!#68/r!#gy/!#7h$!$I^$NO1S4wQ2cQ4vQ4w!t7%xO4S4y!#5z%!v?&3V!#Y3$PDS4zg01PbQ19!y`+!|t,3O1S4{!#AG6!v--2E!uX%!#MK/S4}O2S4~!sb<2GO1S50O1S51O1S52!s^&53O2S54n010!s#$20000S55!#6v7!#6s0uO2S56!#6s2gO2Q56!#6s3u!#6sAy!#6s&57!#6s/uO1Q57!#^'$QO!#6=&r!#9w8!#[u-3jQ!#EM%O4Q3lQ3m!#9w%lO4p,1Ff0!uY,f!#us,2i221ypB0122!x#%Q4{!#6N&gQ3aQ4v!s2$xO3O3!s?-qO3!vd-101Q55g01S7Q4{Q4fQ4}Q53Q2p!yC$x!#K'&}O!#B,$>Q53O2O9O4!t=$V!vE$Vf0!v'&VQ4{f0O3S58Q3VQ58!#z[~!#z[Jh!#z[%!#>G4!s+/{Q2z!#`d%lQ3AO4!#`aAh!#`a'Q4MQ2v!#`T0EO2S59!t67rQ33!#`2$5:Q31Q32!s^/DO2S5!#`?'7Q2~Q30!#GM$!#a0A3=!s|&<Q2|Q3<!#a0/oQ38Q39O4S5=O4Q!#l4:!#c^%S5>!zS$J!th/CO2S5?!sR'}Q!#cA'O4!zh%!zD%f1Q4~Q!}`3!{&,i!#}w-i232KcpB1123f1!yX+Q2gO3g01TcS5@!s<'zg01U>S5A!#HT$!#Nv-5BQ5BO2S5CO1S5D!se$S5E!s`&5C!~0$S5F!$qs$Q5FQ5E!s2%g01U[Q5CO1f0O4Q5!$mB%Q1p!sc'Af1f0O2S5G!sl$g01V<S5HQ2NQ1>f2f1O3S5I!$rw'5JQ!sC+1!{p%KO1!ss,2f1O2S5L!ta&M!ta'M!s],3f2O3S5N!sz'g01VU!tT%f1n20!vw'1!vx$000!~c%!#Ac%!u6%5J!vs$2!s+$1f0Q!vA$!t{%O!t9+!s<%O3S5PO1g01W6!}e~!}eLjOFS5Q!}hE30Q2~!zn&RQ5;Q37O4S5S!}nBjO2S5TO2S5U!}t+32O4O4S5V!{U,GO2S5W!|59!#3/%S5X!#32+!s^'FO2S5Y!sR&5>!#kL&S5ZO4S5[O4S5\!~$Ck!t,&]Q5?Q2}O4S5^!~',5:!#n6'5_O4S5`!~-35<!uK$<O4Q59Q5=!}Z%S5a!#A=$~!}D,k!$0=1!#81%BO2O1O2pB2123i241H!s1$4!s7%!z$$3!}d,3WO3Q!}_+5D!{B&b!}6,!}G%c!{S'cQ5b!{B+WU!}6-c!}64G!sc$Q5I!|o'dQ5K!sC'L!t$&e!t$'eQ5N!t$+X7!|D?i251m!uA$5i261n!s1$6!|N'd!|H$5!s+$6Q5OQ5P!#D~%5QQ!vg&54!vg6!#D~9!#Df:!s;-3BO1S5!$k_%S5!$kU,S5!$kO45i!#Dh%5iO2O3S5jg01XWS5kg01YCS5l!#Dn5!sn$!#Dn+1uQ5fO1S5!$,F$hQ5m!sD$4KO4S5n!#SG/!zt/!z085U!z00S5oO4S5pO4S5q!#SM95!uG,2S5r!zU8!#CR/5!}s$s!#CR154O2Q5s!#CR25j!#CR@!uW$!#CR$t!#CR-!s^$5t!#CR$YoS5uQ!%'[$!#CX=!s+/39Q38!}x&vQ59Q3!v$$w!#4FAkO2O2S5x!#4C+<!}l%y!#3c+HO2S5!$/X&5^Q5WQ!~a%{O4S5|!#xjB!#6+&}!#6+&!#3[,<!#?r&S5~O4S60!xQ4X!tV%f0O2S61!#5M$5YQ5Z!#>A,!x3/l!#F+071t!|q$7g01[WS62Q5lQ5TQ4UO3S63!s1$8Q1:Q63!#Pk'fjQ1rO2S64O2S65!sJ8!#_{%5T!#_{+65g01\?S66Q5T!#_p,!su&!#QC164fjg01]jS67fjO1O6O6O5!~L-q!uQ4k!#_lM!s52!#_l@!sG%6O1S68O1S69!~L&6:!~Y-6;!~l46<!s95=!#3#%6=O2O3S6>!#_g63O1!~},!sl$!sR$?!#_d5!tE$!#_d/6:O1S6@!#_d%6@!sb%AO5S6B!#_d5!#<M',2raO2S6CQ5[O4S6DQ2LQ5pO4S6E!#k1<50O1S6!#n1+2S6G!#397S6H!#3</6>O2S6I!#3<2rO2Q6I!#3<26>!#3<@!uP$O!zN$J!#3<-!s^$6J!#_]4k!#_]56AO3O3S6K!#_]&2raQ!#_Y@6?!#_Y'!~G/!}^85x!}T0S6LO4S6M!#_\15r!#_\3l!#_\36HO2S6N!#_\%kQ23Q4nQ1l!u%%6KfI!#k+82r!$@O$2Q42Q6K!#x/-5O1S6OO2S6P!#\z,l!#\z,6K!#\z/6@O2S6QO2S6R!s?&6P!sS84<!zD%2Q6R!#\z+6A!#\z'!sD$!~]2Q!#\z0!sg%S6S!#\z%6SQ6Q!#\z,6@!#\z26OQ22Q1l!#At%6O!#\z-6N!#\z,5QQ!{H&!zy8!#3TB!#3,-!#3TF2Q68!~n,!%7|-6UO!#363V!s95W!#3I&W!~9%X!#3I6!x>$Y!#3-,V!#3L&Z!#3L6U!#3L3TO1S6[!#3L&[!sb%\O5S6]!#3L/!#3-$!#:y45]!#3^&3s0eO2S6^!#G\$6_Q3;!#;h$6`Q3@Q5oO4S6aO4S6b!#?z9!#3g0c!#3g9d!#3g0XO2S6e!#3g16GO2Q6e!#3g3X!#3gA]!#3g'f!#3g/XO1Q6f!#3gI\!#3g$g!#3g&3s0e!#3hBZ!$:Y15yQ6CQ5{O4S6hQ2LQ!#3I36G!#3IFdO2S6i!#3I2k!tc&6g!#3J:!#iz$!#3K'g!#3K-6O1S6jO2S6k!#3K&7!~q,g!#3F0[O2S6lO2S6!$VS%Q6k!sS84<!z>%2Q6m!#3F,\!#3F+[!#3F4l!#3F1!sg$S6n!#3F&nQ6l!#3F-[!#3F3jQ22!$'W+6j!#3F/i!#3F1!zw%!zX8!#?tK!#3FIMQ17!~k,o!~x/pO!#333q!s95r!#3F&!$'+$6s!#3F53B!#?i/q!#3C&t!#3C6p!#3C3oO1S6u!#3C&u!sb%vO5S6w!#?i86C!#FU7!#W~$O2S6!#<'$S6y!#<-+zO4S6{!{i$aO4S6|!#@4:!vV'2FO1S6}O1S6~O1S7!$6Y+2S71!#3[872!#3[0sO2S73!#3[2cO2Q73!#3[3s!#3[Aw!#3[&74!#3[/sO1Q74!#3[IvO3O3S75!#3[+1!#3[Ct!#3['!#3J$!#7e5}Q6^!#Z[$76Q3;Q5~O4S77Q3@Q6LO4S78!#3}2c!#3}E72O2S79!#3}2j!u,&75!#3}<1!#3},75!#3}-TO1S7:O2S7;!#@J,j!#@J,75!#4&0uO2S7<O2S7=!s?&7;!sS84<!z}%2Q7=!#4&,v!#4&+u!#4&37<!#4&1!sg$S7>!#4&%7>Q7<!#4&-u!#4&27:Q22Q1j!#4&%7:!#4&-79!#4&1!{^%!{#8!#@JE!#3s-!#4&C8O1O1S7?O1S7@!#3Z,7A!#3m37B!s95C!#4$%7C!~p$7D!#4$6C!#4$-!sl$!sR$E!#4$5!tE$!#4$/7@O1S7F!#4$%7F!sb%GO5S7H!#@E0{!#H},`Q!$XP?!#e-$!#mn%S7I!#YL&S7J!#YO'7KO4S7!|#$M!#@S9!#3v0N!#3v9O!#3v/7DO2S7P!#3v171O2Q7P!#3v27D!#3v@!uy$!#3v$Q!#3v-!s^$7Q!#3vH7G!#3v$R!#3v+2!#3vB7E!#@S7!s80]Q6x!#DO$7S!#Y9'7TO4S7UQ2LQ!#3v371!#3vFOO2S7V!#3v2i!u,&7R!#3v<2!#3v-R!#3v-7O1S7WO2S7X!#3v,i!#3v-R!#3v/7FO2S7YO2S7Z!#3v&X!sS84<!zs%2Q7Z!#3v+7G!#3v'!sD$!#3v1Y!#3v0!sg%S7[!#3v&[Q7Y!#3v,7F!#3v3WQ22Q1i!#3v&W!#3v/V!#3v0!{F&!{#8!#@zE!#3vN!$SQ&S7!$:<,S7!$:647^!s95_!#3s&_!~c%`!#3s2!#e7'1uQ!sg$!sM$!$:A67]!#3n3\O1S7!$:A&7!$:A$7cO5S7!$:A<!#ol<p!$3T$!#3h&e!#oe&S7fO4S7gQ6CQ6zO4S7h!{r$LO4S7i!#Z4<!#@n$!%Tq+2S7k!#3v9l!#3v0`O2S7m!#3v2NO2Q7m!#3v3`!#3vA!$:k'7n!#3v/`O1Q7n!#3vI!$:k$7o!#3v+3!#3vC!$:h+!#3C$!s2&7!#8627I!#Z5&S7p!#E0'7qO4S7r!#3v2N!#3vFlO2S7s!#3v2h!u,&7o!#3v<3!#3v-o!$SC04FO1S7tO1S7uO2S7v!#3~,h!#3~-o!#3~0bO2S7wO2S7x!#3~&v!sS84<!{'%2Q7x!#3~,!$8>+7!$8>47w!#3~1!$8>$7y!#3~&yQ7w!#3~-!$8>37uQ22Q1h!#3~&u!#3~/s!#3~1!{V%!{/8!#ZBH!#Mw-!#@v@2Q3v!#3P+z!#3]-{O!#3p3!$\03S7}!#4'&}!~x%~!#@x54F!#@x/|!#40%80!#406{!#403zO1S8!sg%lQ8!sb&2O5S83!#40/7!#IX3!#Yx$!#46:4!#46'8!$j&+85O4S86Q3@Q7KO4S87O4S88!#@x:!#4$-89!#4$88:!#4$0~O2S8;!#4$2kO2Q8;!#4$3~!#4$@!uy$O4O2S8<!#4$/~O1Q8<!#4$H82O3O3S8=!#4$+4!#4$B80!$n$7!#sn-!#8+%<O4S8>O4S8?Q6CQ7TO4S8@Q2LQ!#4$4k!#4$E8:O2S8A!#4$2g!u,&8=!#4$<4!#4$,8=!#4$,2^O1S8BO2S8C!#3x,g!#3x,8=!#3x/8!x`$DO2S8E!s?&8C!sS84<!zs%2Q8E!#3x+82!#3x'!sD$!#3x08D!#3x0!sg%S8F!#3x%8FQ8D!#3x,81!#3x28BQ22Q1g!#3x%8B!#3x-8A!#3x0!{F&!{#8!#ZtH!#3xL!s;$3uO1S8!$_U'S8H!#3Z,8IO!#3m28J!s95K!#4$%8K!~p%L!#gD6MQ2iO1!#4,-!sq$!sW$M!#4,5!tJ$!#4,/8HO1S8N!#4,&N!sb%OO5S8P!#A75!#@Q$!#4,%yQ!$0Z'!#4,45!#4,+Q!$0v'8RO4S8SO4S8TQ2LQ!#4,$U!#[7=MQ6}O1S8VO1S8W!v?+2S8X!#4=9Y!#4=/8LO2S8Z!#4=189O2Q8Z!#4=28L!#4=AP!#4='[!#4=-!s^$8[!#4=IO!#4=$\!#4=+5!#4=CM!#4='!#3b$!wZ06!#8U+84!$#P'8]O4S8^Q3@Q7qO4S8_!#4=189!#4=FYO2S8`!#4=2f!u,&8\!#4=<5!#4=-\!#4=-0O1S8aO2S8b!#4=,f!#4=-\!#4=0NO2S8cO2S8d!#4=&b!sS84<!{'%2Q8d!#4=,O!#4=+N!#4=4c!#4=1!sg$S8e!#4=&eQ8c!#4=-N!#4=3aQ22Q1f!#4=&a!#4=/`!#4=1!{V%!{#8!#[/H!#A7N!#45-!%yN,S8!%yH48!$4w48!$4w&8!$4w$8j!#4562!$ab$8k!#48/!$4}%S8l!#486g!#483fO1S8!%;c&8!%;c$8nO5S8o!#48/!#3A$!s2&6!#J%+!#Zd$!#4>:6!#4>+p!$H>'8!|#$!s;$sO4S8t!#A?9!#4$0u!#4$9v!#4$0jO2S8w!#4$2XO2Q8w!#4$3!$5eA8!%1C'8x!#4$/jO1Q8x!#4$I!%1/$8y!#4$+6!#4$Cl!#A?1!#@u$!w8&SQ!$Bd'8Q!#E;+zO4S8{O4S8|Q2LQ!#4$4X!#4$FvO2S8}!#4$2!$FD%Q8y!#4$<6!#4$-y!#NA-8O1S8~O2S90!#4$,e!#4$-y!#4$0mO2S91O2S9!$mf&90!sS84<!zs%2Q92!#4$,n!#4$+m!#4$391!#4$1!$yu$93!#4$%93Q91!#4$-m!#4$3~Q22Q1e!#4$&~!#4$/}!#4$1!{F%!{#8!#[9H!#A?OMQ1}O1S94!#3U'95!#3b,96O!#3u297!s958!#40%98!~p$99!#406`!#4$-!sl$!sR$:!#4$5!tE$!#4$/95O1S9;!#4$%9;!sb%<O5S9=!$nf<!s+$!$LJ$!#3t47!#3t'9>O4S9?Q2xQ7fO4S9@Q6CQ8SO4S9A!|+$sO4S9B!#[K<8VO1S9C!v2+2S9D!#4089E!#40/99O2S9F!#402uO2Q9F!#40299!#40@!v%$O4O2S9G!#40-!s^$9G!#40H9<O3O3S9H!#40+7!#40B9:!#A2+!$6Z,!#@h$!#46%p!#E`+8p!#ED'9IO4S9JO4S9K!#402u!#40E9EO2S9L!#402d!u,&9H!#40<7!#40,9H!#[K0!%Fi$S9MO2S9N!#45,d!#45,9H!#45/9;O2S9OO2S9P!#45&N!sS84<!{$%2Q9P!#45+9<!#45'!sD$!#451O!#450!sg%S9Q!#45&QQ9O!#45,9;!#4529MQ22Q1!%E9$>Q9M!#45-9L!#450!{S&!{+8!#[HH!#42-!#A7B!#4,-R!#3_-SO!#3r3T!s95U!#4,&U!~u%V!#4,6TO1S9W!#3j,T!#40&X!#406S!#403RO1S9Y!#40&Y!sb%ZO5S9[!#40/!#39$!#465]Q6^!#4658!#46+\!$Jp$85O4S9]Q3@Q8!s>$^O4S9_!#A/9!#3}0`!#3}9a!#3}0VO2S9b!#3}19DO2Q9b!#3}3V!#3}A[!#3}'c!#3}/VO1Q9c!#3}IZ!#3}$d!#3}+8!#3}CX!%JJ=!$PI$!#8%$eQ2xQ8!s1$fQ6CQ8{O4S9gQ2LQ!#3}39D!#3}FaO2S9h!#3}2!u,'9d!#3}<8!#3}-d!#3}07t!{7%iO2S9j!#3},c!#3}-d!#3}0YO2S9kO2S9l!#3}&j!sS84<!zu%2Q9l!#3},Z!#3}+Y!#3}4k!#3}1!sg$S9m!#3}&mQ9k!#3}-Y!#3}3iQ22Q1c!#3}&i!#3}/h!#3}1!{K%!{+8!#[MH!#3}0!$uU&!#32+!&Ev3S9o!#3E&o!~2%p!#gg60!#@L/n!#3B&q!#3B551!#3B22DO1S9!%;y&9!$7s$9sO5S9t!#@L5!#?f$!{30XQ6x!#3B59!#3B+u!$Kv$8RO4S9vO4S9w!{F$^O4S9x!#Z]=2Q4|O1S9yO1S9!#kF+2S9{!#3R9|!#3R0pO2S9}!#3R2`O2Q9}!#3R3p!#3RAt!#3R'~!#3R/pO1Q9~!#3RIsO3O3S:0!#3R+9!#3RCq!#3R'!~w%!#3X5}Q6^Q!#7K']O4S:1Q3@Q9JO4S:2!#3O2`!#3OF|O2S:3!#3O2]!u&&:0!#3O<9!#3O,:0!#3O012Q8!&Oi%S:4O2S:5!#3T,]O1S:6!#3&':0!#3W0rO2S:7O2S:8!s?&:5!sS84<!{2%2Q:8!#3W,s!#3W+!$[s4:7!#3W1!sg$S:9!#3W%:9Q:7!#3W-r!#3W2:4Q22Q1]!#3W%:4!#3W-:3!#3W1!{`%!{18!#ZgH!#@VB43!#3R,::!#3e3:!$\[4:<!#3x%:<!~h$:=!#ZP84YO1S:>!#4$-:!$\2%S:!$\P6!tM$!#4$/43O1S:!$\P&:!$\P$:AO5S:!$\P0!#34$!s2&]!#}S6U!#4-3!%7u$!#4/%:C!$i2$8qO4S:DO4S:EO4S:F!#@E:!#3q-:!$\w9:!$\w0:=O2S:!$\w29{O2Q:!$\w3:=!#3q@:!$\w':!$\w/!s^$:!$\wI:!$\w$:!$\w'!v2$!#3rA:?!#@F1!#?|$!#3r/]Q6xQ!#7{$WQ8zO4S:LO4S:MQ2LQ!#3r4{!#3rE:HO2S:!$\y3\!u'':!$\{;!%=N%!#3t'!$\}-2_O1S:OO2S:!$\}-\!#@@,:!$\}0:@O2S:QO2S:!$6M&:P!sS84<!zq%2Q:!$\},:!$\}+:!$\}4:!$\}1!sg%S:!$\}&:SQ:!$\}-:!$\}3:!$\}$\!#3g&!$\}/:!$\}1!{F&:G!#ZN[!#M?LMQ!%J1,:!$\}-:!$\}4:!$\}4:!$\}&:!$\}$:!$\}64Z!#3v/!$\z&:Y!#3v6!$\z3:TO1S:Z!#3v&Z!sb%[O5S:\!#ZF;!#Yq$!#3p%eQ4M!#3p61!#3p&O4S:]O4Q6CQ9vO4S:^!{y$EO4S:_!#ZA<9yO1S:!&#|+2S:a!#3{9b!#3{0XO2S:c!#3{1:GO2Q:c!#3{3!$]3A!u|$!#3{$d!#3{/XO1Q:d!#3{I[!#3{$e!#3{,!$PWC:Y!#3{'!#3K$!s2&1!$6g8!#7u$YQ9IO4S:fO!%U}2:!$]PF:bO2S:g!#3x2[!u$':e!#3x=!$PS-:e!#@n3:>!{<'hO2S:i!#4&,[!#4&-e!#4&0ZO2S:jO2S:!%Gi&:i!sS84<!z}%2Q:k!#4&,[!#4&+Z!#4&4j!#4&1!sg$S:l!#4&&lQ:j!#4&-Z!#4&3hQ22!xE$!#4&$h!#4&/g!#4&1!{U%!{-8!#4&9!#3^-!#ZX:!s>/O!#3E-!&mE3S:!#Me4:!#Me&:!#Me$:pQ5kQ5!#sg6:n!#3E,!sA2m!#3`21OO1S:q!#3`&q!t'%rO4S:s!#3`/!~n%!#3`%!$iP%!xE%p,1qO2S:tO2S:uQ:D!$|e'!#@,4!#300v!#307!#3,0pO2S:!#sR2:aO2Q:!#sR3:!#LuA!uI$!#3,$!#sR/!s^$:xO3dQ!%&4F!#XG$!#6+&!#?#$y!~Z061Q!~;%!y`%!u^-!%#d/!%#_$Q!%#Z$!#49/r!#49$zQ:t!|S'z!|S+!{N%rO2S:{O2S:|!sL8!|[$!w_$}O2S:~Q:|!sK64<!xc%2Q:~Q66!}F'r!}F,q!}F5}!}F2!sg$S;0!}F&;0Q:}!}F/q!}F,!sm/{!sG$67!yW$!%$n%g01^KS;1!%Np$^ip,2rag01`RQ!%%g$2S;!t;$3!wV$N!sN%a:S;4Q19f0g01a_S;5!&&,$bDS;6O2S;7O3g01biS;8!$xS&3i281b!wI$8Q!t?$!zn-3!z_$;9!t3+Q!t-$Q;3Q!t&$f0!|U$!st-!so->!%CQ&!%#6$;:Q1>!sl0!t6$f0O2!ss%Q;9O2S;;!sw1i291z!s|$9!tm%!$|}'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS63Q!sS0O2!t+%!t@%;;!v[$dM!sD'6!vG&;:O2g01f6!s?,1KQ;:!zZ$Q67Q;:!sT%!uq3!sM&;!&Rg$!u73e!w84!sG4;6g01gbO6!#;}$!tv%4UO3S;<Q4=!s6%!%0/%!tO2;<Q;7O3S;=!v;0eO3!%YO&!%DS~!%DSBkOF!#3L&!#3X0:u!#3X%S;>!#3[<!#:=3!#`L07?!#9N3;?!#9N%;?O2O3S;@g01iF!#92&r!#92+7?O1S;A!#9P-!%0w2!|E%!%<X$3S;!#Ri&!u$&!w5+!#5d7!#8D/;@O2S;C!#8D2vO2Q;C!#8D2;@!#8D@;!#QH';D!#8D-!s^$;D!#8DJ!s+0vQ2u!%:p$5YQ9>!%S\$!#8`&!sP/5}!#Q$+!%;$&8Q!$9a&!%R^F!%<b%;E!#^e-!so&4!%Rr&O4Q:u!sa07I!#=:-fl!#82$C!#RX$!se&p!$-7&!%;1+!%Z6-m!#:J5!|E/f0O5g01j2S;FQ1Jfl!&^x&!&&K+j!%fk,fi!s3/h!s3/g!s3/f!s3+!&1?'!&/DM!&/2'!&-6-!%hB+!&--'!&+N-d!tM/!&74+!&+N$b!&+NNS;GfFf\g01kZS;HQ2WQ!%QI$46Q2TO1S;Ig01lAS;JQ6Y!s<$UO1S;KO2S;LO3S;Mg01l^S;NQ2O!#9-%2OO1!sQ$NQ1>O1Q2OQ2Og01mC!t'+f1!sI$f0O1O3!sZ%!%TV$g01m`!%JN$!#8<%!#Jj%S;OQ2TQ;!#JH$>Q;IO2Q2VQ;Lg01nC!t3%!tR&!s%$g01niQ46!s%&;Jg01oIQ1[Q6Y!sj&6YO2Q2UQ;K!s{'KO2OBO<S;Pf7O4Q;MQ;HQ2S!v3-QO1S;Q!s1$RO1S;RO3S;SQ!uv?;OQ2QQ;Q!t3'QO2Q2RQ;R!s7'RO2O<S;Tf9O4Q;Sg01olS;U!t;&VQ1qQ1r!s^$S;WQ;U!wa&X!s?'IO2S;Y!s?$!tb$Z!s?'RO2S;[!s?$!w}$\!s?'!x-$]g020QS;^Q!'3P%MQ!'BQ$S;_O2S;`Q1sQ1rQ1vO2S;a!sb'_O2!s?'tQ1v!s7$S;bO2!%OX$!%P/%;c!sV&!sd%dg0219S;eg021US;f!s`%f!#=j$000i2:2Ha!xZ$:S;gQ;dQ;e!tA'!t'/!sF$hQ!u+&wO2S;iQ!tl+1w!tl,x!ta3j!s|&!tL%1w!tL,!tF'k!tF0!sh0!sF$l!yu'Gg0229S;mO1Q1?Q;mO1g022e!z7$23CS;nQ1>f2O2f1g023a!xy$O4S;og024?S;p!s8$g024]S;qg025AS;r!s;'5lS;sQ1AQ1Ag026KS;tg026kS;uQ!sL&Q!sG'Q!sB$7OS;v!tM%8:S;w!tu$3O2S;xg028]S;yg029D!z0$!sD%2!#Dg'zg029gS;{!s>$u!#Ov8!#z6$!#<}0|O2O3O4g02:JS;}O7S;~Q2KQ1AO1Q!tz9Q!tu$Q;xQ!t`$:jS<0!s7$zQ!tN&PO2S<!'J]$;}O7O8g02;M!sr,tO2S<2g02;of0!&,7$3VQ2g!#;t%Vg02<af0f2O2Q2gO3dg02=M!t%$rf!s~$S<3i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y@$>i2?4__x!#4J$?!y''qf0g02=lf1Q!v7$2S<4Q1qf1Q1Kf2!uN$!yg0>!s+$?f0p!'<w,LOO3S<5i2@7__arith!tO$@i2A8__sat129!s8$Ai2B!s8&30!s8$Bi2C!s8'1!s8$Ci2D!s8'!%\6$Di2E5cstr!s5%Ei2F!s5$!sV%Fi2G!s5$!sw%Gi2H4cstr!s4$Hi2I4LZB!sB%Ii2J3LU!s3%JO8!&t=%!#<C&!%z]$6g02>IS<6Q;!$Kd$2O4Q!#9^$;MQ;Pf8!#6d-;SQ;Tf:O4!s0$VQ;WQ;XQ;YQ;ZQ;[Q;\Q;]Q;`Q;cQ;gQ;hQ;iQ;jQ;kQ!}O&GQ!}G/Q!}:%1O2S<7Q!}#&!zSA!zH&x!zH'UO2S<8O3S<9g02@0S<:!sJ&!sP+<1O3!sU'uQ5gO1S<;!{|%!z|$Q<2Q<3!y|%!yp%!yg%!y_%Q!#N%%>Q1Kf0!t?&<!v]$!s6$PO2Q!su%!yH%!yB%O!wt%@!xv%!xj%!x^%!xR%!xI%!x@%!x7%!x/%!x#%!wx%!tE'V!wr+Q1n!~l$<=O3!#P#%<=!to$!xH$o!xH$f0O4!#OL$f1Q1Vf0O6!sF&n!xh&VO4Q!#B?$o!s8'!#@//d!#@/-S<>f0f^!y&0:!y&5<!y&]!y,6o!x{,q!x{9!#4rN!xy'zQ<8!#4b,!xfA!#3?/!#3+0U!#3+8Q<5!xce!}]+o!}],VQ46Q<6Q<>!}X8;!wT5=!}Xl!}N[aO2S<?O3S<@Q!}I,9!sE&9W!}6\!t#$AQ1KQ<<!sn&!}/{b!wD&:6O2S<B!}&,BQ!}&+r!}&6b!}&-!#9+$Q1b!}&+r!s8'!}&-off!}&1Cf0f`!xT0=!xT5?!}&~!}&n?!}&ga!}&~!}&+r!}&,b!}&'C!}&8>!wT5@!}&~!}&H22O2S<DO3S<E!}&-@!sE&!#Y`$!}&W!t#%F!}&$A!sn&!}&z!&;}$!wD%1o!#;3$G!}/,GQ!}/+u!}/523!}/-t!x:%23!}/+u!s8'Q4nf0fS!x?0@!x?5B!|m~!|mnD!|mf22!|m~!|m+u!|m+!#xO$<6Q4n!|m8A!wT5C!|m~!|m9;x!|T-E!#Dp+21O1S<H!|\Uf0!|Q$FQ!sc%!|Qy!#pU&!#|R%m!|R%I!|R,I!|R,x!|R4p,1q!|S-w!#Lb%!'ws$2@W!#iF~!#iFGw!&9ZF!%WR'+01IO2S<J!#e1$!s;+QO2S<K!#e>?!#d^'5W!#d^$<L!#eO'!sn+SO2S<!$/,&8Q!s?,KO2S<NQ5}!#eiG5!&/N%<O!#ei8!s|'LO2S<PQ;E!#evEwO2S<Q!#ey&!si+RO2S<R!t&'p!s?,JO2S<SQ5]!#f;-!#k%6x!$0Q,<Tg02B;S<UQ!+&k%2BUS<V!s4%Q!s/~!s/8=!s%$!&/9$!#k;F!wF'!y6&S<W!v-,XO2S<X!yN2`O2S<Y!yNI!s[+VO2S<Z!t0&[!y[5bO2!wV'!yX-ZO2S<\!tr-N!sh&]!yiH!sn+WO2S<^!u>%!ys@[O2S<_!t?-P!t?&`!z+Ep!&7o%<a!z/4aO2S<b!t>'!z/-YO2S<c!t>-S!t>&d!z@Bp+01!'_Z,!xV$B!#wH$:t!'A%,>f=f<!#4F-Q<a!++/0!#4W`f4f3f2f1!'AT%!|960!#oV,!'E=$BQ!+/&&0O!'aQ2!s8'yQ1Jf0!'Sr-0!#7,0BoS<ef0!&Bx,!s$'S<fO2i2K2m'pB012KO2i2L2t6!s4$LO2i2M2t5!s4$MO2i2N2t!#8J$NO2i2O2t!#lA$OO2i2P2a7!s4$PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!sl%TO2i2U2a!#_k$UO2i2V2a!#`/$VO2i2W2t!sB%WO2i2X2t!sB%XO2i2Y2t!#fs$Yp+01SQ!#3i&!#3[~!#3[f<OQ!|}'!{Q+_O2S<g!#3=QUO2S<h!{z&i!#3='!|Z,QQ<cQ!|<'!~m9<[!~R8<\Q!#3M$!~4EFO2S<j!~4'<!$r9,<XQ<W!}aFG!}aEp+01a!}d5j!}d~!}dD<f!#zA%K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&TO!{n+!{h'!{b'!{\%p+01R!{N~!{N9!{ESLQ!#:j%!zh,^O2S<k!{ERTO2S<l!{E&m!{E,Y!{E-!yx,!{E:i!{E9!{}'!{EEEO2S<n!{E+g!{E-^Q<O!{EFF!{EI`!~f$!{H3n!{H~!{H~!{HSp+01Q!{@~!{@0!#D3Z5Y!zK&oQ!#6u%!zk,]O2S<p!{HI<M!sn&q!{;,!yn+Q!yn/!{;:m!{;9!{s'!{;EDO2S<r!{;+k!sk'pQ<ZQ<L!{;FE!{;I_!~\$!v?$!{>1r!{>~!{>~!{>K!&rS+!{:~!{1_9!zA&sQ!#6a%!{1,\O2S<t!{1JR!sn&u!{1,!yd+Q!yd/!{1:q!{19!{i'!{1ECO2S<v!{1+p!sk'pQ<hQ<o!{1FD!{1I!{+&+01\!{11v!#Vz+!{8~!{8~!{8@p+01L!{+y!z{\;!z3&w!#6I&Q<_!znJ!&ju%<x!zn,!yI+Q!yI/!zn:u!zn9!{N'!znEBO2S<y!zn+t!sk'pQ<lQ<s!znFC!znI!zi&+01[!zn1!&y5+p+01V!zq~!zq~!zq7p+01K!zip!z`\?!y}&z!#5x&Q<\!#F}QPO2S<{!sn&|!zm,!yH+Q!yH/!zm:x!zm9!{M'!zmEAO2S<}!zm+!#[D&8pQ<MQ<w!zmFB!zmI!zh&+01Z!zm1}!zm0Up+01T!zp~!zp~!zp,p+01J!zhg!z_[3!#Mn&~!#5i&Q<c!z_ROO2S=0!sn%=1!z_,!y:+Q!y:/!z_:|!z_9!{?'!z_E@O2S=!$P7'!#d>'8pQ<RQ<z!z_FA!z_I!zZ&+01Y!z_0=2!z_0Tp+01!xO$R!zb~!zb~p+01I!zZ^!zQ[2|!ya&3Q!#5M%Q<X!zQRNO2S=4!sn&5!zQ,!y++Q!y+/!zQ9=1!zQ9!{1'!#pdA~O2S=6!zN+!#i5&8pQ<KQ<~!zNF@!zNI!zI&+01X!zN16!zN0!zI%p+01Qp+01P!zQ~!zQtp+01H!zIU!#5k[1!yP&7Q!#5-%Q<^!z@RMO2S=!$^>%=9!z@,!xv+Q!xv/!z@:5!z@9!zx'!z@B}O2S=:!z@+X!sh'pQ<{Q=3!z@Bf~!z=I!z8&+01W!z=1:!z=0!z8-p+01Op+01N!z@~!z@jp+01G!z8L!z/\I!y?&;Q!#4d%Q<Z!z/@<`!yi,X!yi-!xG,!yi:9!yi9!zI'!yiB|O2S=<!yi+^!yi,=0Q=7!yiC}!yiI!yd&+01V!yi1<!yi0!yd3p+01Mp+01L!yl~!yl`f|!yaC!#;{[!$lA$S==Q!#3|%Q<h!yXA!%>N+!x6,Q!x6/!#C09`!yX9!z8'!yXB{O2S=>!yX+Z!yX-4Q=;!yXC|!yXI!yS&+01U!yX1>!yX0!yS9+01K!yXap+01A!y[sf{!yS:!yJR;E!$'7&Q<l!y9Ad!y9,Z!y9-!wo,!y9:]!y98!yq+!y9BzO2S=?!y9+h!y9-8Q==!y9C{!y9I!y4&+01T!y91?!y90!y49+01J!y9e@f~!y9ifz!y11!y$R5}!$2R&Q<M!y$AW!y$,h!y$-!w^,!y$:d!y$9!y`'!y$ByO2S=@!y$+l!y$,!$:B'!y$?z!y$I!x{&+01S!y$1@!y$0!x{9+01I!y$a!+H<%!x}^f!#m|$!xlS]!$5g&Q<R!xlAO!xl,!wJ+Q!wJ/!xl:W!xl9!yL'!xlBxO2S=A!xl+M!xl-!$A-+!xl=y!xlI!#T^,!xl1A!xl0!xg9+01H!xlb!+N$%!xlUfxg02DaS=B!x`&<T!u^?!#On-!#_F/Q!u^0!uY9+01G!u^b!+P^%!u^=!$C|,O3S=CQ!$:l0xO3S=DQ!$:o0!s;$EQ!$:r'!yI$FQ!$:u'x!$:u,S=GQ<efx!$:s,S=HO2S=IO2S=JO2S=K!'^Z$!vk$O2Q=CeQ=BQ=DQ=Kfi!s1$EQ=JfZ!s1$FQ=Ifb!s1$GQ=Hf0Q=B!+W<%x!$v?3!%TP-!s8'!'>R&!s$5!%+$,!,A>3x!'{j$O4fFfEO4Q=He!{q'!s$C!$Mo~!$MoEQ<TOGeO4i2Z2STpB212Z!s+$4i2[4FRhi!s4$[!s@1\3PA!$QT$\!s?1]3DI!$Q[$]!s?1^3LOW!s3$^OBi2_3sf!$R7$_OB!s$?!sJ$!$Sk$!'R~/n0112801!'e;$f0!$SQ%!sP%8!sd'!'Yg&Y!}<$!+XO=O7O3ei2`2LU!sh$`i2a3LZ!tM%ai2b4SSP!~C%bi2c4SSP!$@D$c!%/;$!'Ra'10121!'\#,4i2d3VAA!s3$d!sSEe2BY!s2$e!sRC!s+$Z!sL+1!sL>[!sLCi2f2WM!s2$f!sREg2MU!s2$g!sREh2MI!s2$h!sR=i2i2Hr!sL$i!s+$\!s+$]!s+$^i2j3MU!w4%ji2k2F!sw%ki2l2_!$XZ$li2m3pad!s?$mi2n4dig!+K>$ni2o4j128!s4$oi2p3ah!t5%pi2q3alo!s3$qi2r4l10!'WP$ri2s3plp!s3$si2t2pl!s2$ti2u2z!%/7$ui2v3s2!t6%vi2w3pf!+HG$wi2x1!uH%!s7%5i2y3x3!u<%yi2z3x3!vB%zi2{3x29!s3${i2|3x!tz&|i2}3x2!$H\$}i2~3x2!$H[$~i303x25pB0130i313x!xX%31i323x!|3%32i333x!%6h$33i343x2!tP$34i353x2!tP$35i363x1!tC$36i373x1!tC$37i383x1!tC$38i393x1!tC%9i3:3x1!tC%:i3;3x1!tC%;i3<3x1!tC%<i3=3x1!tC%=i3>3x1!tC%>i3?2x!ul$3?i3@2x!tN%@i3A2x!tM%Ai3B2x!tL%Bi3C2x!tK%Ci3D2!%'y$3Dg02E<!,XQ;!#6N~!#6N5!,Z`KOeo").
Qed.
End PrintfCore.
