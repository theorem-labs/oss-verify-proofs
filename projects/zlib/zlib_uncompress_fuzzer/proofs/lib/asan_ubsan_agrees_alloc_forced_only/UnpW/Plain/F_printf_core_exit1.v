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
Ltac2 kr_t_F_printf_core_exit1 () := KReplay.lz_vm "#$?gI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5PlainDF_printf_core_common7ctx_all!tm=uni!tm~!tmB4finvC9!tJx3Lib5Frame5munchK!whA2!vA=prod!zH/!sF81!t-B1!u]~4Step8rw_cells!x:~!x:&4PImg5psegsC56Stdlib6ZArith6BinInt1Z3add!}s>Z03!}NG1!zW~!zW?8lo!vk%I!z[~Cells4cell00K!t6~!t6-5!zd<3nat!#6&-!sE71!|225Logic3and00!xw<2le!xv@1!s`>t!yu=pow!s}@2!|~~3Mem7mem_inv!z_~!z_?1W!#65~!#65$wmono!}7~!}7@hi!#4|%!u]~!u]$3stk!yB~3Mem8bytes_at!t6z6C!vR$<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!#6;~!#6;,1C!#F-?7Z_to_bv!uy~!uy59ssp_guard!#?F~Exec3evt!~k~!~k?5POST!#Aw~6MState2MS!#3u~!#3u$mkRK!#K3B2!#3/~on8PropExec7seg_rom!xF~!xF?9zb_length!#??72eq!#Mo=3nat00C!vi<!t#%!#8$~Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!tI~8StepFast;sf_evt_stepK!#TgC!#6&AD!#6&%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!#NX<bool0!tFB7Prelude4tree02!sSO1!~GD!sH3!{_,1C!t7:?!s<2>!tG$!sE+:fetch_wordI!unA0!v6B2!tPZ8is_ecallI!x>M0C!vuADecodeC:d!s-$_any!{Y~!{Y+?sf_install_load!{:A6bv_addC!y7Isext!svA:bv_extract!#LX=N!y@M6BvBase@le_!#Eg$to!y>$K!xVY>machine_result01!x^A3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state00!yr~!yr0load8_direct!tB~!tB+=sf_addr_ztobv!#Sb;6of_natC!#4I68eq_trans!zzA;bv_unsigned!#@Z~!#@Z,9b_add!|e$!#G0}StepD!uP'_!#:d&!~U$!vL67f_equal!sC86eq_sym!wM<9add_assoc!y2~!y2+6!y2$1!t9~!t9+7sf_refl!uM~!uM24!#?AM5!sRG;branch_cond02!#E[;4negb!#4sH6bv_eqb!v2~!v2+8sf_cong!x[~!x[,<sf_!vK&pc!{n85proj!#a<<3eqbC4!sC&4Bool!s'$=negb_true_iff!t#83no!#aw<7eqb_neq!s`89False_ind!tH6>!tH$f!sH%ff!#6E<eqb_eq!z9N8!sRHaluop01!y@~!y@4TC!#=HC5alu64!#8:~!#8:,8alu_addi!xM=add_0_r!#:c;ind_r!t}~!t}/6v!t{%!#;y?9bv_!#;w%!#E=Dn!sKFnot!w}E2w!#YN~!#YN%6ret_pc!t7~!t7&;!t7%_fold!#>D~Step@!#>;&lit_self!vf~!vf'w1_lit!#3XM4!tc~!#]f$;stk_release!#6''9micromega;ZifyClasses7rew!#60?3mul!sjB5mkre!#B-87iff!#B/64Znat5Nat2Z7inj!#8}$!t3@6mkapp2!so+5!sn$8PeanoNa!#Yl+!t7B!sIA9is_nonneg!v-<>pow_po!sN'!#^c74True!#v}=:pow!sf+!ul4:ZM!uw,!s_$!y:$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!$-1=unit!t~G3!w#<8B!um&!sH6!z4-CZ!sT$Checker_sou!#BR,!sX8=!sX0C!yd<4find!#3q<su!#H:~!#s=$:cells_size!xFI!$2C~4Exec8evt_done!#bV9x!$'j92ex!$83~!$83&:StdioFile!#u/$!v^$!ty83and!$2<~!$2<?7S_EXIT1".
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
  Lemma L_EXIT1 : S_EXIT1.
  Proof using LO.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit1 ()) [] "#,`cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;S1;Q10Q11Q15!tU%<O1pB1!u6$=g002]S1>!si>3;S1?Q1<O1S1@Q!s%$g003[p,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOLg005ZS1Ag006:p,2Fpp,1Bp,2BS!u5-!u'm!tyPf=OJg0086S1Bg009]S1Cg00:=S1DQ1>Q1>O2S1Eg00:]S1F!s9%!t,&1qO4g00;=S1GQ1EO1O3S1H!tO$f>O3g00;]S1Ig00=FS1Jf?g00?3S1Kp,1qg00?PS1L!zk5?nS1M!y?&O1S1N!s/'OO1S1PO2S1Qg00@S!uD&!w2,f=f<f;f:f9f8f7f6f5O<O4Q1IQ1Jf@Q!tG%Q!tB0M!s21!|3&RO1S1SO1S1T!tK%!s=%UO2S1VQ!v@$BSS1Wg00D;S1Xg00EcS1YQ!s%gg00FBS1Z!tH,!tN'[!s95\!s95]f5O2Q1GQ1WO1O3!uw+A!uw8!un%M!v$'!uw&^O1S1_O1S1`!t%/aO2S1bQ1CQ1WQ1X!uSV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,]!|E5c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s95m!s93!s$cS1n!sKE!s$~!s$vS1o!#5q2g00FaS1pg00G<S1qg00GXS1rfAO2g00H6S1sfAg00HRS1tg00HoS1u!#6$-vQ1uQ!#Ax$wO2S1xO2O2Q!sx$IMS1yQ1JfC!s8$Q1Bg00K4!#>A21q!#<>%2APO6S1z!#<0$CO3!sm%LmS1{Q1J!s=/!#7y%C!#7y@!tq&|O1S1}O1S1~O1S20O1S21O1S22O2S23g00NT!#?p%!#?ll!#?b%O>S24O4!u@%PTS25!u-$!uh$Q1Q!s@'R9S26!s@&1Ag00SaS27!#@C$O1!sL'UOS28!sc$!#@O+!v,0g00WCS29!#:@$g00Y8S2:g00Z`S2;Q19g00[FS2<O2O1!xv,S2=!#;l'CQ2<!#;#%2:!u=,!sT0>O4O2!s$/g00]=S2?Q1Jg00^aS2@!#Ep~!#Ep@fCOFg00`^S2Ag00bCS2Bf_Q!uv$Q1QO2S2C!tc,f^f]f\f[fZfYfXfWfVfUfTfSfRfQ!sZ%fCO2fPfOfNfMfLfKfJfIfHfGfFfEOOp,1F!t&'u!#?83!#?>'!s2'20!}B&2D!}Y62S2E!uN%g00chS2FQ1:O1S2GfDg00dJS2HQ1JO1O7O3f5Q!|m%E!|m'Q!|J'F!y+&!|E,F!y>/FQ23Q!zU&Q!zP%F!zP0Q!zK%Fp,1AQ!zF2Q28!sT$!zA9FQ29Q!ye-FQ2<Q!yG5!t~2G!t~4G!s{/G!t~5G!t~7G!t~;G!t~<G!t~2G!t~7Q!{@$Q!{;~!{;EGOFQ2AQ2BfcQ!z~0bfaf`f_!{-7!z~&GO2!{8'!{-3!z~'!z4&Q2GfHQ!yz/0!wm/I!wm4J!vj/J!wm5J!wm7J!wm;J!wm<J!wm2J!wm8!tj1K!sg/K!tj5K!tj7K!tj;K!tj<K!tj2K!tj5!yW~!yWLK!yW+g!yW1ffefdfc!y_7!yW&KO2!#5q2!y_'!yW6L!yW3!wY,M!vV/N!wY5N!wY7N!wY;N!wY<N!wY2N!wY6!sS+O!tV5O!tV7O!tV;O!tV<O!tV2O!tV3!y/~!y/LO!y/+k!y/1jfifhfg!y77!y/&OO2!#<&:!y/6P!y/3!v2$Q!wE5R!wE7R!wE;R!wE<R!wE2R!wE4!tA+S!tA7S!tA;S!tA<S!tA2S!tA1!x^~!x^LS!x^+o!x^1nfmflfk!xf7!x^&SO2!#9b:!x^6T!x^2!w0%U!w07V!w0;V!w0<V!w02V!w02!t&+W!t&;W!t&<W!t&2W!t&/!x2~!x2LW!x2+s!x21rfqfpfo!x:7!x2&WO2!#8=:!x26X!x23!vq$Y!vq;Z!vq<Z!vq2Z!vq0!sd%[!sd<[!sd2[!sd,!wU~!wUL[!wU+w!wU1vfuftfs!w]7!wU&[O2!#6c:!wU6\!wU38f]!vS<^!vS2^!vS-!sK+_!sK2_!sK'!vv~!vvL_!vv+{!vv1zfyfxfw!v~7!vv&_O2!#4{:!vv6`!#:97a!v:2b!v:'g00f9!{c'g00h:S2Ig00hTS2Jg00i3S2KQ1<!|1/2S2LQ2KQ1>!s9&2S2MO3S2Ng00iS!x/+1Q2IQ2J!sQ$<g00k>!sA,O2S2Og00lbQ1[!sH$:!sC+2S2PO2S2QO3S2Rg00m9S2S!x1~!x1IdOFS2TQ2Bp+01A!x40p+01@f~f}f|f{!xA5!x7&dO2S2U!#5,:OOS2V!x=4e!x='g00niS2WQ11Q17O1S2XQ1u!#TF,2!#[~32!#Ta0!#p54!s%%TO1S2YO1S2!#ng,S2!#na42!#na42]g00oLS2^Q2XQ2]O2O3S2_g010?S2`g010kS2ag011WS2bQ!u6&^O1S2c!#Ve&!s4$dO1S2eQ2^Q!s?%!t;$!st$fQ2W!s;$v!sD-[!sD%!sw'SO1S2g!s@$ZO1S2h!sQ$gQ2h!sj%iO5S2j!t?$4O1S2kQ2Ag0127S2lQ1:Q!s+@g012d!#We%mg013QS2nQ1:ffO2Q2mO4Q!s5%uO2S2o!s8/}O2S2p!sr'm!s<&n!s]&S2qO4S2r!s=%!yd$O2S2s!tP1!s\&Q2U!s]+t!so&yO2S2u!t,3j!sN+vO4!tY'!zr$O2S2w!u\7!sa's!sa+x!s8&{O2S2y!sN3l!sN+z!t//@O2S2{!t%9p!sY+|!s8&wO2S2}!sN3h!sN&O4S2~O4S30O4S31Q2G!wk=!sb't!t2'32!s8&|O2S33!sN3m!sN+4O4S35!wG+tpO2S36!t+9q!s\+7!s8&xO2S38!sN3i!u8,39O4S3:!s?%Q2CO2S3;!u8?r!t2+<!s['!#_w12!~Q7M!sA7M!{R%3=O1S3>O1S3?!}v3!~+23@O2S3AO2S3B!th3k!th+C!{E+~O2S3D!u@9o!sV+E!s8&vO2S3F!sN3g!sN+GO4S3HO4!vX%Ip!#bm6!s%2MQ2DO1S3JO1S3KO1S3LO1S3MO1S3N!uO+2S3O!#6P5O7S3Pg0143S3QQ!$-V$2XO1S3RO1S3SQ2nQ3RQ2_O2S3TO2Q2IQ3Sg014MS3UQ1JQ2EO2Q3TO3dQ3Qg015OS3Vg015oS3WO2S3X!sZ$Vg016OS3YQ2_O1Q3W!sW%!tA$Dg017OS3Z!$&~$3[O1S3\!tI$[Q1FQ!s?$Q2jQ2kO4O2S3]!tW&\g018;S3^!s{&]O3dg018lS3_!tj$!u[%feg01:`S3`Q19Q2Cg01;ES3aQ2g!s7$iO3O3S3bQ1[Q1@g01<0Q19g01<Y!s-%=7f0O1O4i202bspB0120S3cQ3A!#5p$>7S3d!u>%??S3eQ1=O2S3f!u3$eQ1=g01?hS3gg01@QS3hQ2c!xo$ff0!~0=!s+$3GQ3F!#6M$3DQ3EO4S3iQ!#5v;;Q19fe!#LF$!yg$j!yy&zO2S3kQ3C!#5e0BO2S3l!t:'5Q2wQ!}f%!sc$n!#3xB!#87$S3oQ2pQ2qO4Q!#3?'3<Q2uQ!#6}$S3pQ3;Q30!{?$5!{<$!wS&E!{E&2kO2S3qO3!zc+O5ffO4O2i211x!w:$1Q!xM$AAS3rQ3PO2S3sg01BHS3tQ1JfeQ1Q!#oS'fcO1!s3,b!s3/a!s3/`!s3/_!s3-!}--!#?$7!s2n!s%z|O1S3uO1S3vO1S3w!#5N>!s$?S3x!sKE!s$@2O1S3y!vy:!s%P!vRL!u&iz!#v;,3nl!yP/!$:o%!yG3!#{?$!sc${!yb=!#E[1!s21!#:G$|!thA}!zt,^!tS/3AO1S3~!tI7!zmkSO1S40!tm<!s$;2O1S4!|{-]!}0/\!s3+1XQ1]f[!$$h/!s$BQ1kQ3AQ3bfU!#9J&WO1Q2nQ1WQ3~O2O2g01D<S42Q3b!$#L32!tn$S43O1S44O2S45Q1KQ1Qg01EnS46Q1kO1S47!sm$FNS48Q1:Q3b!vz'KQ1QQ2hO2S49O2S4!w;'45O2Q!sS4g01FlS4!#5M$CO2S4<!#Hr$2Q4:g01GVS4=Q2CQ2gQ2iO3g01IGS4>!t3'O6g01K<S4?Q!$DT$!t#$O1S4@Q49!uT+KQ1P!s~&S4Ag01KYS4BQ1>Q4AQ49g01L5S4C!sS%!sP$3O4O6!t+$LXS4D!s@$44Q1P!v~$Q!sa$4O2O5O5O:g01NCS4EQ3sO1O;Q!#QS%TQ!#@D%!#?U7Q2WQ!#NrU2dO1S4F!yf1S4G!yy3S4HQ!#ND$4HO2O3S4IQ2`Q2aQ!#N5$2cQ!#Mu-!sg$!sM$J!sD32e!#Mp&2gQ1r!#M`%1r!sU%KO5S4LQ2kQ2A!#;5&!#Hl,3:Q!#F`1!#FH&!$&`+2S4MQ3C!#=m%HO4O4S4NO4S4!$#j:!#CS/4P!#CS84QQ3QQ!#C>'4IO2S4R!#C>&Q!#C9$3OO2Q4RO3dQ!#B|&Q3YQ4I!#Bw-!#B_4!uh$O!|-$S!#B_&Q3^!s^%4S!s^$!#BU0!#={%3AQ!#BK'4KO3S4TO3S4UQ1[Q3c!v2+!vG$dQ!#Am,Q3gQ!#Ac'4J!#Ac'!#@#-!#?A$!#@#/xQ3BQ!#NT${Q2~!#Gt$!#?]/3OQ!#?R7!#?M'Q3rQ4QO2S4VQ!#?C&3@Q2>Q1Z!u#,4Uf2!#3w4!$07/!}5%WQ42Q4UQ3@Q1KQ3@Q46Q1ZO1!~}+4U!#3R+!~x%3AO2!z/%2!sA,3@!s9'4=Q3AQ2g!vo$Q4>!sA+6g01Oo!s5$Z!}k&!zu%O5O:Q4EQ4V!}f1!z/&!yh8!}fCM!}f912!~;:!sJ+RO1S4XO1S4Y!}s,!#Yq-4!#Yq44!#Yq44]!~N'!#Yl$4^!~N31uQ1_O1S4_!~V-!#YM&4`!#YM54!#YM,!#YE$4ZO1S4a!~c&4a!sb%bO5S4c!~c0!s+0r!#Ht,tQ4M!#G2%Q2wQ30O4Q2GQ!~O%d!#OL:MQ3MO1S4!$BD'S4fO2S4g!~Z:h!~Z1^O2S4i!~Z24PO2Q4i!~Z4^!~ZBc!~Z+j!~Z0^O1Q4j!~Z=2C!~Z-bO3O3S4k!~WR`!~WM4M!~W2S4l!~Z24P!~ZGhO2S4m!~Z+23!#C~,!$;L,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#B^FS4n!#5h0kfCQ!#5E%k!vT$KQ23!#5E4k!#Aq/4aO2S4oO2S4p!#Ov&3!sS84<!}6%2Q4pQ!#A\'4b!#5Z$!sq&O6Q!#AR'4@Q4o!#AJ0!sg%S4qQ!#AE%qQ4oQ!#A@+4a!#A@&Q!#A;%22Q22!#6N+22!#A;&Q4EQ4m!#6N1!~-%!}\8!#6N<!#697!sG2!s+-3|O1S4r!#5a-s!#5t2!s$3S4t!#6+&t!#4q$ug01QZg01RF!#AU6s!#5_,cQ!#6@/r!#hI/!#7p$!$Ir$NO1S4wQ2^Q4vQ4w!t7%xO4S4y!#6&%!v?&3V!#Y3$S8S4zg01SVQ19!y`+!|t,3O1S4{!#L5A3J!uZ'!v7$}!uj,~O2S50!se6!#6U,51O2S52n010!s#$20000S53!#6f7!#6c0uO2S54!#6c2gO2Q54!#6c3u!#6cAy!#6c&55!#6c/uO1Q55!#]s$TC!#6,&r!#9o8!#[e-3jQ!#E=%O4Q3lQ3m!#9o%lO4p,1Ff0!uY,f!#v3,2i221ypB0122!wo%Q4{!#6>&gQ3aQ4v!s2$xO3O3!s?-qO3!vd-101Q53g01V0Q4{Q4fQ4~Q51Q2k!y3$x!#Js&~O!#A}$>Q51O2O9O4!t=$V!vE$Vf0!v'&VQ4{f0O3S56Q3VQ56!#zs~!#zsJh!#zs%!#>?4!s+/vQ2u!#`T%lQ3<O4!#`QAh!#`Q'Q4MQ2q!#`D0EO2S57!t67mQ2}!#_z$58Q2{Q2|!s^/DO2S59!y2'2Q2yQ2z!#GE$!#`xA38!s|&:Q2wQ37!#`x/oQ33Q34O4S5;O4Q!#lL:!#cN%S5<!zS$E!th/CO2S5=!sR'xQ!#c1'O4!zh%!zD%f1Q50Q!}`3!{&,i!#~7-i232KcpB1123f1!yX+Q2bO3g01WaS5>!s<'zg01X<S5?!#HL$!#Nf-5@Q5@O2S5AO1S5B!se$S5C!s`&5A!~0$S5D!$qw$Q5DQ5C!s2%g01XYQ5AO1f0O4Q5!$mY%Q1p!sc'?f1f0O2S5E!sl$g01Y:S5FQ2IQ1>f2f1O3S5G!$r{'5HQ!sC+1!{p%IO1!ss,2f1O2S5J!ta&K!ta'K!s],3f2O3S5L!sz'g01YS!tT%f1n20!vw'1!vx$000!~c%!#AS%!u6%5H!vs$2!s+$1f0Q!vA$!t{%M!t9+!s<%O3S5NO1g01Z!$,Z~!$,ZKjOFS5O!}hFz!|+$!zn$PQ59Q32O4S5Q!}nBjO2S5RO2S5S!}t,|O!|&$T!{U,GO2S5U!|59!#3/%S5V!#32+!s^'FO2S5W!sR&5<!#k<&S5XO4S5YO4S5Z!~$Ck!t,&[Q5=Q2xO4S5\!~',58!#m~'5]O4S5^!~-35:!}u$7O4Q57Q5;!}Z%S5_!}]$5!}D-k!$0U1!#81%@O2O1O2pB2123i241H!s1$4!s7%!z$$3!}d,3WO3Q!}_+5B!{B&`!}6,!}G%a!{S'aQ5`!{B+ZS!}6-a!}64E!sc$Q5G!|o'bQ5I!sC'J!t$&c!t$'cQ5L!t$+[5!|D?i251m!uA$5i261n!s1$6!|N'b!|H$5!s+$6Q5MQ5N!#Dn%5OQ!vg'2!vg6!#Dn9!#DV:!#PX-=O1S5!$l1%S5!$l#,S5!$ky45g!#DX%5gO2O3S5hg01[US5ig01\AS5j!#D^5!sn$!#D^+1uQ5dO1S5k!sI&5k!sD$4KO4S5l!#S?/!zt/!z085S!z00S5!{%$nO4S5o!#{k=MQ3LO1S5pO1S5q!uW+2S5r!ze8!#Cb/5hO2S5s!#Cb152O2Q5s!#Cb25h!#Cb@!ug$!#Cb$t!#Cb-!s^$5t!#Cb$\mS5uQ!%'o$!#Ch=!s+/34Q33!~0&vQ57Q3oO4S5w!#4VAkO2O2S5x!#4S'37!}|%y!#3s+HO2S5z!wJ'\Q5UQ!~q%{O4S5|!#xjB!#6<&}!#6<&!#3k,:!#@&&S5~O4S60!xa4V!tV%f0O2S61!#5]$5WQ5X!#>Q,!x3/l!#F<071t!}%$7g01^ZS62Q5jQ5RQ4TO3S63!s1$8Q1:Q63!#Pk'fjQ1rO2S64O2S65!sJ8!#`'%5R!#`'+65g01_BS66Q5R!#_x,!su&!#QC164fjg01a2S67fjO1O6O6O5!~\-o!uQ4k!#_tM!s52!#_t@!sG%6O1S68O1S69!~\&6:!~i-6;!~|46<!s95=!#37%6=O2O3S6>!#_o63O1!#35+!sl$!sR$?!#_l5!tE$!#_l/6:O1S6@!#_l%6@!sb%AO5S6B!#_l5!#<]',2raO2S6CQ5YO4S6DQ2GQ5nO4S6E!#k19!#31/6F!#317S6G!#34/6>O2S6H!#342rO2Q6H!#3426>!#34@!uH$O!zF$I!#34-!s^$6I!#_U4k!#_U56AO3O3S6J!#_U&2raQ!#_Q@6?!#_Q'!~?/!}V85x!}L0S6KO4S6L!#_T15r!#_T3l!#_T36GO2S6M!#_T%kQ23Q4nQ1l!u%%6JfI!#k+82ra!#k$$Q42Q6J!#x#-5O1S6NO2S6O!#\r,l!#\r,6J!#\r/6@O2S6PO2S6!$rH%Q6O!sS84<!z<%2Q6Q!#\r+6A!#\r'!sD$!~U2P!#\r0!sg%S6R!#\r%6RQ6P!#\r,6@!#\r26NQ22Q1l!#A|%6N!#\r-6M!#\r,5OQ!{@&!zy8!#3LB2!#3:0!#lBE68!~f,S!~s/TO!#3-3U!s95V!#3A&V!~1%W!#3A6!x>$X!~~-U!#3D&Y!#3D6T!#3D3SO1S6Z!#3D&Z!sb%[O5S6\!#3D/!~~%!#:q45[!#3V&3s0eO2S6]!#Gd$6^Q36!#;`$6_Q3;Q5mO4S6`O4S6a!#lI<5pO1S6b!v#+2S6c!#3o9d!#3o0WO2S6e!#3o16FO2Q6e!#3o3W!#3oA\!#3o'f!#3o/WO1Q6f!#3oI[!#3o$g!#3o&3s0e!#3pBY!$:Y15yQ6CQ5{O4S6hQ2GQ!#3Q36F!#3QFdO2S6i!#3Q2k!tc&6g!#3R:!#iz$!#3S'g!#3S-6O1S6jO2S6k!#3S&7!~y,g!#3N0ZO2S6lO2S6!$V{%Q6k!sS84<!zF%2Q6m!#3N,[!#3N+Z!#3N4l!#3N1!sg$S6n!#3N&nQ6l!#3N-Z!#3N3jQ22!$'W+6j!#3N/i!#3N1!{#%!zX8!#?tK!#3NIMQ17!~s,o!#3$-pO!#3;3q!s95r!#3N&!$'+$6s!#3N53=!#?i/q!#3K&t!#3K6p!#3K3oO1S6u!#3K&u!sb%vO5S6w!#?i86C!#FU7!#X6$O2S6!#<3$S6y!#<6+zO4S6{!{i$`O4S6|!#@49!#3C0}!#3C9~!#3C0sO2S70!#3C2cO2Q70!#3C3s!#3CAw!#3C&71!#3C/sO1Q71!#3CIvO3O3S72!#3C+1!#3CCt!#3C'!#32$!#7U5}Q6]!#ZS$73Q36Q5~O4S74Q3;Q6KO4S75!#3e2c!#3eF~O2S76!#3e2j!u,&72!#3e<1!#3e,72!#3e-TO1S77O2S78!#@:,j!#@:,72!#3j0uO2S79O2S7!$8y&78!sS84<!ze%2Q7:!#3j,v!#3j+u!#3j37!$8R1!sg%S7;!#3j%7;Q79!#3j-u!#3j277Q22Q1j!#3j%77!#3j-76!#3j1!{F%!{#8!#@:E!#3[-!#3jC8O1O1S7<O1S7=!#3B,7>!#3U37!$U?3S7!#KC$XQ7!#KC$7A!#3h6>!#3h-!sl$!sR$B!#3h5!tE$!#3h/7=O1S7C!#3h%7C!sb%DO5S7E!#@50{!#Hm,_Q!$X`?!#d~$!#mf%S7F!#YD&S7G!#YG'7HO4S7IO4S7J!#YG=!vw$3KO1S7!s'$LO1S7M!vB+2S7N!#4687O!#46/7AO2S7P!#462}O2Q7P!#4627A!#46@!v9$!#46$Q!#46-!s^$7Q!#46H7D!#46$R!#46+2!#46B7B!#@S7!s80[Q6x!#DW$7S!#Y9'7TO4S7UQ2GQ!#464}!#46E7OO2S7V!#462i!u,&7R!#46<2!#46-R!#46-7O1S7WO2S7X!#46,i!#46-R!#46/7CO2S7YO2S7Z!#46&X!sS84<!{3%2Q7Z!#46+7D!#46'!sD$!#461Y!#460!sg%S7[!#46&[Q7Y!#46,7C!#463WQ22Q1i!#46&W!#46/V!#460!{^&!{#8!#@zE!#46N!$SQ&S7!$:1,S7!%SM47^!s95_!#43&_!~{%`!#432!#eG'1uQ!sg$!sM$a!#4-6]!#4-3\O1S7b!#4-&b!sb%cO5S7d!$:I;!#o|<p!$3T$!#4$&e!#ou&S7fO4S7gQ6CQ6zO4S7h!{r$IO4S7i!#@~9!#3n0j!#3n9k!#3n0`O2S7l!#3n17NO2Q7l!#3n3`!#3nAd!#3n'm!#3n/`O1Q7m!#3nIc!#3n$n!#3n+3!#3nCa!#3n'!#3;$!s2&!#|Z37F!#Z5&S7o!#E$'7pO4S7q!#3n17N!#3nFkO2S7r!#3n2h!u,&7n!#3n<3!#3n-n!$S;04FO1S7sO1S7tO2S7u!#3v,h!#3v-n!#3v0bO2S7vO2S7w!#3v&u!sS84<!z{%2Q7w!#3v,c!#3v+b!#3v4v!#3v1!sg$S7x!#3v&xQ7v!#3v-b!#3v3tQ22Q1h!#3v&t!#3v/r!#3v1!{N%!{/8!#ZBH!#Mo-!#A-@2Q3v!#3H+y!#3U-zO!#3h3{!s95|!#3{&|!~p%}!#A054F!#A0/{!#4$&~!#4$6z!#4$3yO1S80!#4$%80!sb$81O5S82!#4$/7!#Ih3!#Yx$!#4-:4!#4-'83!#zz'84O4S85Q3;Q7HO4S86O4S87!#ZM<7LO1S8!#^#'O2S89!#4088:!#400}O2S8;!#402jO2Q8;!#403}!#40@!v%$O4O2S8<!#40/}O1Q8<!#40H81O3O3S8=!#40+4!#40C~!$n$7!#sn-!#8+$37O4S8>O4S8?Q6CQ7TO4S8@Q2GQ!#404j!#40E8:O2S8A!#402g!u,&8=!#40<4!#40,8=!#40,2YO1S8BO2S8C!#4$,g!#4$,8=!#4$/80O2S8DO2S8!$n0&8C!sS84<!z{%2Q8E!#4$+81!#4$'!sD$!#4$08D!#4$0!sg%S8F!#4$%8FQ8D!#4$,80!#4$28BQ22Q1g!#4$%8B!#4$-8A!#4$0!{N&!{#8!#ZtH!#4$L!s;$3uO1S8!$_U'S8H!#3b,8IO!#3u28J!s95K!#40%8K!~x%L!#gL6MQ2dO1!#45-!sq$!sW$M!#455!tJ$!#45/8HO1S8N!#45&N!sb%OO5S8P!#A75!#@Q$!#45%yQ!$0j'!#4545!#45+Q!$1-'8RO4S8SO4S8TQ2GQ!#45$U!#A79!#4,0V!#4,9W!#4,/8LO2S8X!#4,189O2Q8X!#4,28L!#4,AP!#4,'Y!#4,-!s^$8Y!#4,IO!#4,$Z!#4,+5!#4,B8M!#4,'!#3R$!wJ03!#8M+83!$#@'8[O4S8\Q3;Q7pO4S8]!#4,189!#4,FWO2S8^!#4,2f!u,&8Z!#4,<5!#4,-Z!#4,-0O1S8_O2S8`!#4,,f!#4,-Z!#4,0NO2S8aO2S8!$lv&8`!sS84<!zs%2Q8b!#4,,O!#4,+N!#4,4a!#4,1!sg$S8c!#4,&cQ8a!#4,-N!#4,3_Q22Q1f!#4,&_!#4,/^!#4,1!{F%!{#8!#[7H!#A/N!#3}-!%yx,S8!%yr48!$4w48!$4w&8!$4w$8h!#3}62!$aZ$8i!#4$/!$4}%S8j!#4$6e!#4$3dO1S8k!#4$&k!sb%lO5S8m!#4$/!#31$!s2&5!#Iy+!#Zl$!#4-:6!#4-+n!$H>'8oO4S8!|+$qO4S8r!#[A=MQ7KO1S8sO1S8t!vB+2S8u!#489v!#480hO2S8w!#482VO2Q8w!#483!$5eA!v1$!#48$x!#48/hO1Q8x!#48Il!#48$y!#48+6!#48Cj!#A?1!#@u$!wH&SQ!$Bt'8Q!#EC+zO4S8{O4S8|Q2GQ!#484V!#48FvO2S8}!#482!$FT%Q8y!#48<6!#48-y!#NI-8O1S8~O2S90!#48,e!#48-y!#480kO2S91O2S9!#h5&90!sS84<!{'%2Q92!#48,l!#48+k!#48391!#481!$9^$93!#48%93Q91!#48-k!#483~Q22Q1e!#48&~!#48/}!#481!{V%!{#8!#[9H!#A?OMQ1}O1S94!#3e'95!#3r,96O!#4,297!s958!#4@%98O2O3S99!#4@6`!#48-!sl$!sR$:!#485!tE$!#48/95O1S9;!#48%9;!sb%<O5S9=!$nn<!s+$!$LZ$!#4+47!#4+'9>O4S9?Q2sQ7fO4S9@Q6CQ8SO4S9A!|+$qO4S9B!#A::!#4$-9C!#4$89D!#4$/99O2S9E!#4$2uO2Q9E!#4$299!#4$@!uy$O4O2S9F!#4$-!s^$9F!#4$H9<O3O3S9G!#4$+7!#4$B9:!#A:+!$6Z,!#@p$!#4-%o!#EX+8n!#E<'9HO4S9IO4S9J!#4$2u!#4$E9DO2S9K!#4$2d!u,&9G!#4$<7!#4$,9G!#[K0!%G1$S9LO2S9M!#4,,d!#4,,9G!#4,/9;O2S9NO2S9O!#4,&M!sS84<!zx%2Q9O!#4,+9<!#4,'!sD$!#4,1N!#4,0!sg%S9P!#4,&PQ9N!#4,,9;!#4,29LQ22Q1!%E1$>Q9L!#4,-9K!#4,0!{K&!{+8!#[HH!#4&-!#A?B!#3}-Q!#3W-RO!#3j3S!s95T!#3}&T!~m%U!#3}6TO1S9V!#3b,S!#4$&W!#4$6R!#4$3QO1S9X!#4$&X!sb%YO5S9Z!#4$/!#31$!#4-5[Q6]!#4-58!#4-+[!$Jh$84O4S9!|K$8pO4S9]O4S9^!#[H<8sO1S9_!v2+2S9`!#4,9a!#4,0UO2S9b!#4,19CO2Q9b!#4,3U!#4,AZ!#4,'c!#4,/UO1Q9c!#4,IY!#4,$d!#4,+8!#4,CW!%JJ=!$PI$!#8%$eQ2sQ8!s1$fQ6CQ8{O4S9gQ2GQ!#4,39C!#4,FaO2S9h!#4,2!u,'9d!#4,<8!#4,-d!#4,07s!{?%iO2S9j!#4,,c!#4,-d!#4,0XO2S9kO2S9l!#4,&j!sS84<!z}%2Q9l!#4,,Y!#4,+X!#4,4k!#4,1!sg$S9m!#4,&mQ9k!#4,-X!#4,3iQ22Q1c!#4,&i!#4,/h!#4,1!{S%!{+8!#[MH!#4,LMQ1~!#3R+!&FJ,S9!$7P,!s9'!$7V49q!#4,&q!~r%r!#hO60!#A+/!$6}%S9s!#4&6o!#4&3nO1S9t!#4&&!${%$9uO5S9v!#A+5!#@F$!{k0VQ6x!#4&59!#4&+w!$L^$8RO4S9xO4S9y!{~$]O4S9z!#A%9!#3z0{!#3z9|!#3z0rO2S9}!#3z2`O2Q9}!#3z3r!#3zAv!#3z'~!#3z/rO1Q9~!#3zIuO3O3S:0!#3z+9!#3zCs!#3z'!#3G$!#4$5}Q6]Q!#7{'[O4S:1Q3;Q9IO4S:2!#3w2`!#3wF|O2S:3!#3w2]!u&&:0!#3w<9!#3w,:0!#3w012Q8!&Ps%S:4O2S:5!#3|,]O1S:6!#3R':0!#4#0tO2S:7O2S:8!s?&:5!sS84<!zz%2Q:8!#4#,u!#4#+t!#4#3:7!#4#1!sg$S:9!#4#%:9Q:7!#4#-t!#4#2:4Q22Q1]!#4#%:4!#4#-:3!#4#1!{P%!{18!#[GH!#4#B43!#3B,::!#3U3:!$]'4:<!#3h%:<!~X$:=!#[084XO1S:!$7K/:!$\Z%S:!$\x6!tM$!%=f03O1S:!$\x&:!$8[$:AO5S:!$\x0!~|%!s2&\!#~'6S!#3v3!%8E$!#3w%:C!$ij$8oO4S:DO4S:EO4S:F!#[-<4|O1S:!%LI+2S:H!#3y8:I!#3y/:=O2S:J!#3y2{O2Q:J!#3y2:=!#3y@:!$]W':K!#3y-!s^$:K!#3yH:!$]W$:L!#3y&!v:$!#3zA:?!#@v1!#@T$!#3z/[Q6xQ!#7s$UQ8zO4S:MO4S:NQ2GQ!#3z4{!#3zE:IO2S:O!#3z2\!u'':L!#3{:!%=~%!#3|'L!#h8-ZO1S:PO2S:Q!#3r,\!#@p,:L!#3o/:@O2S:RO2S:S!#3o&Q!sS84<!zy%2Q:S!#3o+:!$]]+:!$]]4:R!#3o0!sg%S:T!#3o&TQ:R!#3o,:!$]]3:PQ22Q1\!#3o&P!#3o/O!#3o0!{N&!{#8!#Z~H!#@pN!%Ji,:!$]=,S:VO!#3s3W!s95X!#4-&!#Ld$:Y!#@p6Y!#3~/W!#3~&Z!#3~6V!#3~2:UO1S:[!#3~&[!sb%\O5S:]!#Zv;!#ZI$!#3x%!$7#$!#3x41!#3x&O4S:^O4Q6CQ9xO4S:_!{y$EO4S:`!#@n9!#3s0a!#3s9b!#3s0YO2S:c!#3s1:HO2Q:c!#3s3Y!#3sA]!#3s'd!#3s/YO1Q:d!#3sI\!#3s$e!#3s,!$Q?C:Z!#3s'!#3C$!s2&1!$7?8!#7u$WQ9HO4S:fO!%VU2:H!#3pFbO2S:g!#3p2[!u$':e!#3p=!$Q;-:e!#@n3:!$Lv%S:hO2S:i!#3z,[!#3z-e!#3z0[O2S:jO2S:!%H9&:i!sS84<!zu%2Q:k!#3z,\!#3z+[!#3z4j!#3z1!sg$S:l!#3z&lQ:j!#3z-[!#3z3hQ2!$V]$!#3z$h!#3z/g!#3z1!{M%!{-8!#3z9!#3V-!#Z[9!s>0O!#3=-!&n%3S:!&mA3S:o!#3c&o!~S%pQ5iQ5!#tG6!sd$!%&d,!sA/m!#3X21OO1S:q!#3X&!#NZ$:rO4S:s!#3X/!~f%!#3X%!}7$1!%nn'1qO2S:tO2S:uQ:D!$}5'!#@,4!%G~+O2S:v!#307!#3,0pO2S:!#sz2:aO2Q:!#sz3:p!#3,As!#3,'!#sz/!s^$:xO3dQ!%&\F!#Xo$!#5|&!#>w$y!~Z061Q!~;%!y`%!u^-!%$4/!%$/$Q!%$&$!#49/r!#49$zQ:t!|S'z!|S+!{N%rO2S:{O2S:|!sL8!|[$!w_$}O2S:~Q:|!sK64<!xc%2Q:~Q66!}F'r!}F,q!}F5}!}F2!sg$S;0!}F&;0Q:}!}F/q!}F,!sm/{!sG$67!yW$!%%>%g01aSS;1!%O@$b1p,2rag01c_Q!%&7$2S;!t;$3!wV$I!sN%dGS;4Q19f0g01dlS;5!&&U$eQS;6O2S;7O3g01f6S;8!$y'&3i281b!wI$8Q!t?$!zn-3!z_$;9!t3+Q!t-$Q;3Q!t&$f0!|U$!st-!so->!%D1&!%#^$;:Q1>!sl0!t6$f0O2!ss%Q;9O2S;;!sw1i291z!s|$9!tm%!$}U'!sq-f0Q!s^3!uH0!s>+!s^+f0!sS63Q!sS0O2!t+%!t@%;;!v[$g_!sD'6!vG&;:O2g01iM!s?,1KQ;:!zZ$Q67Q;:!sT%!uq3!sM&;!&S_$!u73e!w84!sG4;6g01k>O6!#;}$!tv%4TO3S;<Q4=!s6%!%0W%!tO2;<Q;7O3S;=!v;0eO3!%Yw&!%E3~!%E3BkO!&7A&!#3X1:u!#3X%S;>!#3[<!#:=3!#`t07!%1,4;?!#9N%;?O2O3S;@g01lg!#92&r!#92+7<O1S;A!#9P-!%1G2!|E%!%=8$3S;!#Ri&!u$&!w5+!#5d7!#8D/;@O2S;C!#8D2vO2Q;C!#8D2;@!#8D@;!#Q@';D!#8D-!s^$;D!#8DJ!s+0qQ2p!%;@$5WQ9>!%T<$!#8`&!sP/5}!#Px+!%;P&8Q!$:A&!%S>F!%=2%;E!#^e-!so&3!%SR&O4Q:u!sa07F!#=:-fl!#82$C!#RP$!se&n!$-_&!%;Y+!%Zn-m!#:J5!|E/f0O5g01mSS;FQ1Jfl!&_p&!&&s+j!%g;,fi!s3/h!s3/g!s3/f!s3+!&1g'!&/lM!&/Z'!&-^-!%hj+!&-V'!&+v-d!tM/!&7\+!&+v$b!&+vNS;GfFf\g01o@S;HQ2RQ!%R%$46Q2OO1S;Ig01ogS;JQ6X!s<$PO1S;KO2S;LO3S;Mg020DS;NQ2J!#9-%2JO1!sQ$IQ1>O1Q2JQ2Jg020i!t'+f1!sI$f0O1O3!sZ%!%U6$g021F!%K-$!#8<%!#Jj%S;OQ2OQ;!#JH$>Q;IO2Q2QQ;Lg021i!t3%!tR&!s%$g022OQ46!s%&;Jg022oQ1[Q6X!sj&6XO2Q2PQ;K!s{'KO2OBO<S;Pf7O4Q;MQ;HQ2N!v3-LO1S;Q!s1$MO1S;RO3S;SQ!uv?;OQ2LQ;Q!t3'QO2Q2MQ;R!s7'RO2O<S;Tf9O4Q;Sg023RS;U!t0&VQ1qQ1r!sM$S;WQ;U!wK&X!s?'!wT$Y!s?$!tm$Z!s?'QO2S;[!s?$!x;$\!s?'IO2S;]g0247S;^Q!'44%MQ!'C5$S;_O2S;`Q1sQ1rQ1vO2S;a!sb'_O2!s?'tQ1v!s7$S;bO2!%P8$!%Pg%;c!sV&!sd%dg024_S;eg025;S;f!s`%f!#=j$000i2:2Ha!xZ$:S;gQ;dQ;e!tA'!t'/!sF$hQ!u+&wO2S;iQ!tl+1w!tl,x!ta3j!s|&!tL%1w!tL,!tF'k!tF0!sh0!sF$l!yu'Gg025_S;mO1Q1?Q;mO1g026K!z7%6iS;nQ1>f2O2f1g027G!xy$O4S;og027eS;p!s8$g028CS;qg028gS;r!s;'9RS;sQ1AQ1Ag02:1S;tg02:QS;uQ!sL&Q!sG'Q!sB$;5S;v!tM%;`S;w!tu$3O2S;xg02<CS;yg02<j!z0$!sD%2!#Dg'zg02=MS;{!s>$u!#Ov87!%q#3S;|O2O3O4g02>0S;}O7S;~Q2FQ1AO1Q!tz9Q!tu$Q;xQ!t`$>PS<0!s7$zQ!tN&PO2S<!'KA$;}O7O8g02?3!sr,tO2S<2g02?Uf0!&,g$3VQ2!$%#&Vg02@Gf0f2O2Q2bO3dg02A3!t%$rf!s~$S<3i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!y@$>i2?4__x!#4J$?!y''qf0g02ARf1Q!v7$2S<4Q1qf1Q1Kf2!uN$!yg0>!s+$?f0p!'=[,LOO3S<5i2@7__arith!tO$@i2A8__sat129!s8$Ai2B!s8&30!s8$Bi2C!s8'1!s8$Ci2D!s8'!%\n$Di2E5cstr!s5%Ei2F!s5$!sV%Fi2G!s5$!sw%Gi2H4cstr!s4$Hi2I4LZB!sB%Ii2J3LU!s3%JO8!&u5%!#<C&!%{,$6g02AoS<6Q;!#_Z$2O4Q!#9^$;MQ;Pf8!#6d-;SQ;Tf:O4!s0$VQ;WQ;XQ;YQ;ZQ;[Q;\Q;]Q;`Q;cQ;gQ;hQ;iQ;jQ;kQ!}O&GQ!}G/Q!}:%1O2S<7Q!}#&!zSA!zH&x!zH'UO2S<8O3S<9g02C[S<:!sJ&!sP+<1O3!sU'uQ5eO1S<;!{|%!z|$Q<2Q<3!y|%!yp%!yg%!y_%Q!#N%%>Q1Kf0!t?&<!v]$!s6$PO2Q!su%!yH%!yB%O!wt%@!xv%!xj%!x^%!xR%!xI%!x@%!x7%!x/%!x#%!wx%!tE'V!wr+Q1n!~l$<=O3!#P#%<=!to$!xH$o!xH$f0O4!#OL$f1Q1Vf0O6!sF&n!xh&VO4Q!#B?$o!s8'!#@//d!#@/-S<>f0f^!y&0:!y&5<!y&]!y,6o!x{,q!x{9!#4rN!xy'zQ<8!#4b,!xfA!#3?/!#3+0U!#3+8Q<5!xce!}]+o!}],VQ46Q<6Q<>!}X8;!wT5=!}Xl!}N[aO2S<?O3S<@Q!}I,9!sE&9V!}6\!t#$AQ1KQ<<!sn&!}/{b!wD&:6O2S<B!}&,BQ!}&+r!}&6b!}&-!#9+$Q1b!}&+r!s8'!}&-off!}&1Cf0f`!xT0=!xT5?!}&~!}&n?!}&ga!}&~!}&+r!}&,b!}&'C!}&8>!wT5@!}&~!}&H22O2S<DO3S<E!}&-@!sE&!#Y`$!}&W!t#%F!}&$A!sn&!}&z!&<M$!wD%1o!#;3$G!}/,GQ!}/+u!}/523!}/-t!x:%23!}/+u!s8'Q4nf0fS!x?0@!x?5B!|m~!|mnD!|mf22!|m~!|m+u!|m+!#xO$<6Q4n!|m8A!wT5C!|m~!|m9;x!|T-E!#Dp+21O1S<H!|\Uf0!|Q$FQ!sc%!|Qy!#pU&!#|R%m!|R%I!|R,I!|R,x!|R4p,1q!|S-w!#Lb%!'xW$2DB!#iF~!#iFGw!&::F!%Wz'+01IO2S<J!#e1$!s;+QO2S<K!#e>?!#d^'5U!#d^$<L!#eO'!sn+SO2S<!$-}&8Q!s?,KO2S<NQ5}!#eiG5z!t1&O!#ei8!s|'LO2S<PQ;E!#evEwO2S<Q!#ey&!si+RO2S<R!t&'n!s?,JO2S<SQ5[!#f;-!#k%6x!$0Q,<Tg02EkS<UQ!+'O%2FES<V!s4%Q!s/~!s/8=!s%$!&/q$!#k;F!wF'!y6&S<W!v-,XO2S<X!yN2`O2S<Y!yNI!s[+VO2S<Z!t0&[!y[5bO2!wV'!yX-ZO2S<\!tr-N!sh&]!yiH!sn+WO2S<^!u>%!ys@[O2S<_!t?-P!t?&`!z+Ep!&8O%<a!z/4aO2S<b!t>'!z/-YO2S<c!t>-!&9U$S<d!z@Bp+01!'`R,!xV$B!#wH$:t!'Ay,>f=f<!#4F-Q<a!++k0!#4W`f4f3f2f1!'BL%!|960!#oV,!'F5$BQ!+/f&0O!'bI2!s8'yQ1Jf0!'Tj-0!#7,0F_S<ef0!&CX,!s$'S<fO2i2K2m'pB012KO2i2L2t6!s4$LO2i2M2t5!s4$MO2i2N2t!#8J$NO2i2O2t!#lA$OO2i2P2a7!s4$PO2i2Q2a!sl%QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!sl%TO2i2U2a!#_k$UO2i2V2a!#`/$VO2i2W2t!sB%WO2i2X2t!sB%XO2i2Y2t!#fs$Yp+01SQ!#3i&!#3[~!#3[f<OQ!|}'!{Q+_O2S<g!#3=QUO2S<h!{z&i!#3='!|Z,QQ<cQ!|<'!~m9<[!~R8<\Q!#3M$!~4EFO2S<j!~4'<Y!sk'nQ<XQ<W!}aFG!}aEp+01a!}d5j!}d~!}dD<f!#zA%K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&TO!{n+!{h'!{b'!{\%p+01R!{N~!{N9!{ESLQ!#:j%!zh,^O2S<k!{ERTO2S<l!{E&m!{E,Y!{E-!yx,!{E:i!{E9!{}'!{EEEO2S<n!{E+g!{E-^Q<O!{EFF!{EI`!~f$!{H3n!{H~!{H~!{HSp+01Q!{@~!{@0!#D3Z5W!zK&oQ!#6u%!zk,]O2S<p!{HI<M!sn&q!{;,!yn+Q!yn/!{;:m!{;9!{s'!{;EDO2S<r!{;+k!sk'nQ<ZQ<L!{;FE!{;I_!~\$!v?$!{>1r!{>~!{>~!{>K!&r{+!{:~!{1_7!zA&sQ!#6a%!{1,\O2S<t!{1JR!sn&u!{1,!yd+Q!yd/!{1:q!{19!{i'!{1ECO2S<v!{1+!'Y&&8nQ<hQ<o!{1FD!{1I!{+&+01\!{11v!#Vz+!{8~!{8~!{8@p+01L!{+y!z{\9!z3&w!#6I&Q<_!znJK!sa&x!zn,!yI+Q!yI/!zn:u!zn9!{N'!znEBO2S<y!zn+t!sk'nQ<lQ<s!znFC!znI!zi&+01[!zn1!&y]+p+01V!zq~!zq~!zq7p+01K!zip!z`\=!y}&z!#5x&Q<\!#F}QPO2S<{!sn&|!zm,!yH+Q!yH/!zm:x!zm9!{M'!zmEAO2S<}!zm+!#[D&8nQ<MQ<w!zmFB!zmI!zh&+01Z!zm1}!zm0Up+01T!zp~!zp~!zp,p+01J!zhg!z_[3!#Mn&~!#5i&Q<c!z_ROO2S=0!sn%=1!z_,!y:+Q!y:/!z_:|!z_9!{?'!z_E@O2S=!$P7'!#d>'8nQ<RQ<z!z_FA!z_I!zZ&+01Y!z_0=2!z_0Tp+01!xO$R!zb~!zb~p+01I!zZ^!zQ[2w!ya&3Q!#5M%Q<X!zQRNO2S=4!sn&5!zQ,!y++Q!y+/!zQ9=1!zQ9!{1'!#pdA~O2S=6!zN+!#i5&8nQ<KQ<~!zNF@!zNI!zI&+01X!zN16!zN0!zI%p+01Qp+01P!zQ~!zQtp+01H!zIU!z@\!#<\%=7Q!#5-%Q<^!z@RMO2S=!'2V%=9!z@,!xv+Q!xv/!z@:5!z@9!zx'!z@B}O2S=:!z@+X!sh'nQ<{Q=3!z@Bf~!z=I!z8&+01W!z=1:!z=0!z8-p+01Op+01N!z@~!z@jp+01G!z8L!#<t[D!y?&;Q!#4d%Q<Z!z/@<`!yi,X!yi-!xG,!yi:9!yi9!zI'!yiB|O2S=<!yi+^!yi,=0Q=7!yiC}!yiI!yd&+01V!yi1<!yi0!yd3p+01Mp+01L!yl~!yl`f|!yaC!#4a[!$lA$S==Q!#3|%Q<h!yXA]!yX,!x6+Q!x6/!#C09`!yX9!z8'!yXB{O2S=>!yX+Z!yX-4Q=;!yXC|!yXI!yS&+01U!yX1>!yX0!yS9+01K!yXap+01A!y[sf{!yS:!yJR;E!$'7&Q<l!y9Ad!y9,Z!y9-!wo,!y9:]!y98!yq+!y9BzO2S=?!y9+h!y9-8Q==!y9C{!y9I!y4&+01T!y91?!y90!y49+01J!y9e@f~!y9ifz!y11!y$R5}!$2R&Q<M!y$AW!y$,h!y$-!w^,!y$:d!y$9!y`'!y$ByO2S=@!y$+l!y$,!$:B'!y$?z!y$I!x{&+01S!y$1@!y$0!x{9+01I!y$a!+I4%!x}^f!#m|$!xlS[!$5g&Q<R!xlAO!xl,!wJ+Q!wJ/!xl:W!xl9!yL'!xlBxO2S=A!xl+M!xl-!$A-+!xl=y!xlI!#T^,!xl1A!xl0!xg9+01H!xlb!+Nx%!xlUfxg02HVS=B!x`&<T!u^?!#On-!#_F/Q!u^0!uY9+01G!u^b!+QV%!u^=!$C|,O3S=CQ!$:l0xO3S=DQ!$:o0!s;$EQ!$:r'!yI$FQ!$:u'x!$:u,S=GQ<efx!$:s,S=HO2S=IO2S=JO2S=K!'_:$!vk$O2Q=CeQ=BQ=DQ=Kfi!s1$EQ=JfZ!s1$FQ=Ifb!s1$GQ=Hf0Q=B!+X4%x!$v?3!%T]4MQ!'>z&!s$5!%+$,!,Az3x!'|B$O4fFfEO4Q=He!{q'!s$C!$Mo~!$MoEQ<TOGeO4i2Z2STpB212Z!s+$4i2[4FRhi!s4$[!s@1\3PA!$QT$\!s?1]3DI!$Q[$]!s?1^3LOW!s3$^OBi2_3sf!$R7$_OB!s$?!sJ$!$Sk$!'S^/n0112801!'es$f0!$SQ%!sP%8!sd'!'ZG&!}<%!+YG=O7O3ei2`2LU!sh$`i2a3LZ!tM%ai2b4SSP!~C%bi2c4SSP!$@D$c!%/;$!'SA'10121!'\_,4i2d3VAA!s3$d!sSEe2BY!s2$e!sRC!s+$Z!sL+1!sL>[!sLCi2f2WM!s2$f!sREg2MU!s2$g!sREh2MI!s2$h!sR=i2i2Hr!sL$i!s+$\!s+$]!s+$^i2j3MU!w4%ji2k2F!sw%ki2l2_!$XZ$li2m3pad!s?$mi2n4dig!+Kf$ni2o4j128!s4$oi2p3ah!t5%pi2q3alo!s3$qi2r4l10!'X0$ri2s3plp!s3$si2t2pl!s2$ti2u2z!%/7$ui2v3s2!t6%vi2w3pf!+Ho$wi2x1!uH%!s7%5i2y3x3!u<%yi2z3x3!vB%zi2{3x29!s3${i2|3x!tz&|i2}3x2!$H\$}i2~3x2!$H[$~i303x25pB0130i313x!xX%31i323x!|3%32i333x!%6h$33i343x2!tP$34i353x2!tP$35i363x1!tC$36i373x1!tC$37i383x1!tC$38i393x1!tC%9i3:3x1!tC%:i3;3x1!tC%;i3<3x1!tC%<i3=3x1!tC%=i3>3x1!tC%>i3?2x!ul$3?i3@2x!tN%@i3A2x!tM%Ai3B2x!tL%Bi3C2x!tK%Ci3D2!%'y$3Dg02I1!,Y5;!#6N~!#6N5!,[DKOeo").
Qed.
End PrintfCore.
