(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_exit1 () := KReplay.lz_vm "#$GoI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common7ctx_all!tm=uni!tm~!tmB4finvC9!tJx3Lib5Frame5munchK!whA2!vA=prod!zH/!sF81!t-B1!u]~4Step8rw_cells!x:~!x:&4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3add!}s>Z03!}NG1!zW~!zW?8lo!vk%I!z[~Cells4cell00K!t6~!t6-5!zd<3nat!#6&-!sE71!|225Logic3and00!xw<2le!xv@1!s`>t!yu=pow!s}@2!|~~3Mem7mem_inv!z_~!z_?1W!#65~!#65$wmono!}7~!}7@hi!#4|%!u]~!u]$3stk!yB~3Mem8bytes_at!t6z6C!vR$<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!#6;~!#6;,1C!#F-?7Z_to_bv!uy~!uy59ssp_guard!yrz4LibA5ExecF4evtF!~n~!~n?5POST!#Az~6MState2MS!#3x~!#3x$mkRK!#K6B2!#32~on8PropExec7seg_rom!xF~!xF?9zb_length!#?B72eq!#Mr=3nat00C!vi<!t#%!#8'~Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!yg,5Lists7ListDef6Forall!yf|!~~-6acc_in!t7~A5StepF=rng_acc_litZ'!#DR<subK!yl;1!#OV<bool!#OV>!sF$1C4!tE&9micromega;ZifyClasses7rew_iff!tl<6of_na!#F`=mul!t2B5mkrelC!uY77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!z>+!t7C!sIA9is_nonneg!v-<>pow_po!sN'!#3574True!#KR=:pow!sf+!ul4:ZM!uw,!s_$!z|$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#Z^=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#9=@!#65,!sG90!#8M~!#8M$<sf_evtF_stepK!#gjC!#I,AD!#I,%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!sRA7Prelude4tree02!sSO1!#E#C1C!su:?!s<2>!t,$!sE+:fetch_word!#;YA2!t0Z8is_ecallI!w<M0C!v;ADecodeC:d!s-$_any!#Bz}8!zU$ast?sf_install_load!z8A6bv_addC!xUIsext!svA:bv_extract!#^Y=N!xxM6BvBase@le_!#Wh$to!xv&!xVX>machine_result01!x^A3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#5J{!yr4load8_direct!tB~!tB+=sf_addr_ztobv!#E?78eq_trans!zZA;bv_unsigned!#R8~!#R8,9b_add!|E$!vI}4StepD!uP'_!#9B&!~5$!#He6f_equa!#I&86eq!#I%6!#F<'9add_assoc!xj~!xj+6!xj$1!t9~!t9+7sf_refl!#>y~!#>y$Aeff_fp!|W$_intro!#3aD3eff!#we{!tj-;sf_acc_convK!#LL<1!sB83and01!ym85proj!#pt<3leb!#Q[<leb_le!z-~!z-24!#BXM5!sRG;branch_cond02!#[r;4negb!#94H6bv_eqb!v2~!v2+8sf_cong!}<~!}<,<sf_!vK&pc!yE=eqb!#Jb'4Bool!s'$=negb_true!#VQ$!za7no!#X<<7eqb_neq!s`89False_i!#LX,!tH,>!tH$f!sH%!#Yf>eqb_eq!yvN8!sRHaluop01!x}~!x}4TC!#4cC5alu64!#<X~!#<X,8alu_addi!xM=add_0_r!#?%;ind_r!t}~!t}/6v!t{%!#@??9bv_!#@=%!#I;Dn!sKFnot!w}E2w!#oJ~!#oJ%6ret_pc!t7~!t7&;!t7%_fold!#Bb~Step@!#BY&lit_self!vf~!vf'w1_lit!#3XM4!tc~!#sb$;stk_releas!#=L~!#{]$:cells_size!#`9H!#A|~!#nC%9evtF_done!#li9x!$4592ex!$@V~!$@V&:StdioFile!#}R$!$<a~!$<a,!$Cd8S_EXIT1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".  (* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS RB SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt : region).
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
  Hypothesis HA : (A + zlength fmt <= 839680)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((864864 <= Fp /\ Fp + 232 <= 891768) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6802816 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt 68781 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.

  (* [comment removed for export] *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation appW_W := (F_printf_core_common.appW_W Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B).
  Local Notation ashsafe_W := (F_printf_core_common.ashsafe_W Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP KH).
  Local Notation env_now := (F_printf_core_common.env_now Fp B BS q m0 lo AP VA LO GLO SEP_F SEP_B HAP KH ENV0).
  Local Notation rc_now := (F_printf_core_common.rc_now Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B).
  Local Notation arg_ok_s_W := (F_printf_core_common.arg_ok_s_W Fp B BS RNG q lo fmt AP slots).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  (* [comment removed for export] *)
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS RB RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RC_B).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS RB RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RC_B).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS RB HSTRN RNG q gp tp m0 lo AP VA LO GLO QHI SEP_F SEP_B HAP KH RBI RG_stk RG_img ENV0 RC_B).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS RB SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS RB SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS RB SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (* [comment removed for export] *)
  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.
  (* [comment removed for export] *)
  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Ltac body_reg_stk := exists rstk; split; [ exact RC_stk | split; [ inreg_side | exact RR_stk ] ].
  Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.
  (* [comment removed for export] *)
  Ltac memset_pad PADa :=
    eapply (memset_callZ RNG (r_lo rstk) (r_hi rstk) (r_rlo rstk) (r_rhi rstk));
    [ exact PADa | match goal with H : mem_inv _ _ |- _ => exact H end | lia | lia | lia | lia
    | match goal with H : stk _ _ _ _ |- _ => exact H end | lia | exact KH
    | eapply env_now; [ hypMU | hypWM ]
    | apply rclean_shclean; eapply rc_now; [ exact RC_stk | hypMU | hypWM ]
    | lia | lia | lia | lia | exact RG_img | rng_side | rng_side | exact RR_stk ].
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
  Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
  Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
  Ltac fix_u8 i := cbv beta; rewrite (u8_lit (znth fmt i)) by (apply fmt_rng; unfold zlength in *; lia).
  Ltac rd_fmt idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof (fmt_rng idx ltac:(unfold zlength in *; lia)) as RG;
        (* [comment removed for export] *)
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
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
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 860272 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6802808 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | |
      | hypMU | hypWM
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Tactic Notation "out_call" constr(r) := out_call_with r.
  Tactic Notation "out_call" := out_call_with rfmt.
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [bsegs bsegs] in *; fold bsegs in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    let rb := fresh "rb" in let RCb := fresh "RCb" in let IRb := fresh "IRb" in let RRb := fresh "RRb" in let RGb := fresh "RGb" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & (rb & RCb & IRb & RRb) & RGb & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & PFlo & PFhi & Hi4 & Hfl & HnI & Hnp & Hplp);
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
      split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [first [assumption | reflexivity | lia | zl] |];
      split; [match goal with H : rclean m0 ?r, H2 : inreg ?r _ _, H3 : rrng _ ?r |- _ => exists r; split; [exact H| split; [exact H2| exact H3]] end |];
      split; [assumption|];
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.


  (* [comment removed for export] *)
  Lemma L_EXIT1 : S_EXIT1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit1 ()) [] "#/thp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;S1;Q10Q11Q15!tU%<O1pB1!u6$=g002]S1>!si>3;S1?Q1<O1S1@Q!s%$g003[p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg005ZS1Ag006:p,2Fpp,1Bp,2BS!u5-!u'm!tyPf=OJg0086S1Bg009]S1Cg00:=S1DQ1>Q1>O2S1Eg00:]S1F!s9%!t,&1qO4g00;=S1GQ1EO1O3S1H!tO$f>O3g00;]S1Ig00=FS1Jf?g00?3S1Kp,1qg00?PS1L!{+5?nS1M!yX&O1S1N!s/'OO1S1PO2S1Qg00@S!uD&!w2,f=f<f;f:f9f8f7f6f5O<O4Q1IQ1Jf@Q!tG%Q!tB0M!s21!|L&RO1S1SO1S1T!tK'U!s,%VO2S1WQ!vC$BSS1Xg00D;S1Yg00EcS1ZQ!s%gg00FBS1[!tK%!s$,S1\!s95]!s95^f5O2Q1GQ1XO1O3!uz+A!uz8!uq%M!v''!uz&_O1S1`O1S1a!t%/bO2S1cQ1CQ1XQ1Y!uSV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,^!|E5d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s95m!s95n!s93!s$cS1o!sKE!s$~!s$vS1p!#5q2g00FaS1qg00G<S1rg00GXS1sfAO2g00H6S1tfAg00HRS1ug00HoS1v!#6$-wQ1vQ!#B<$xO2S1yO2O2Q!sx$IMS1zQ1JfC!s8$Q1Bg00K4!#>D21q!#<A%2APO6S1{!#<3$CO3!sm%LmS1|Q1J!s=/!#7y%C!#7y@!tq&}O1S1~O1S20O1S21O1S22O1S23O2S24g00NT!#?s%!#?ol!#?e%O>S25O4!u@%PTS26!u-$!uh$Q1Q!s@'R9S27!s@&1Ag00SaS28!#@F$O1!sL'UOS29!sc$!#@R+!v,0g00WCS2:!#:@$g00Y8S2;g00Z`S2<Q19g00[FS2=O2O1!xv,S2>!#;l'CQ2=!#;#%2;!u=,!sT0?O4O2!s$/g00]=S2@!wl$3RNGg00^dS2A!#Ey~!#Ey@fCOFg00`aS2Bg00bFS2Cf_Q!u|$Q1QO2S2D!tc,f^f]f\f[fZfYfXfWfVfUfTfSfRfQ!sZ%fCO2fPfOfNfMfLfKfJfIfHfGfFfEOOp,1F!t&'v!#B=3M!s+1!s%%U!}O-2E!s,%FO1S2G!}j-2S2H!uY%g00ckS2IQ1:O1S2JfDg00dMS2KQ1JO1O7O4f5Q!|~%E!|~'Q!|['F!y=&!|V,F!yO/FQ24Q!zf&Q!za%F!za0Q!z\%Fp,1AQ!zW2Q29!sT$!zR9FQ2:Q!yv-FQ2=Q!yX5!t~2G!t~4G!s{/G!t~5G!t~7G!t~;G!t~<G!t~2G!t~7Q!{Q-Q!{L~!{LEGOFQ2BQ2CfcQ!{70bfaf`f_!{?7!{7&GO2!{I'!{?3!{7'!z:&Q2JfHQ!z$/0!ws/I!ws4J!vp/J!ws5J!ws7J!ws;J!ws<J!ws2J!ws8!tj1K!sg/K!tj5K!tj7K!tj;K!tj<K!tj2K!tj5!y]~!y]RK!y]+g!y]1ffefdfc!ye7!y]&KO2!#602!ye'!y]6L!y]3!w_,M!v\/N!w_5N!w_7N!w_;N!w_<N!w_2N!w_6!sS+O!tV5O!tV7O!tV;O!tV<O!tV2O!tV3!y5~!y5RO!y5+k!y51jfifhfg!y=7!y5&OO2!#<G:!y56P!y53!v8$Q!wK5R!wK7R!wK;R!wK<R!wK2R!wK4!tA+S!tA7S!tA;S!tA<S!tA2S!tA1!xd~!xdRS!xd+o!xd1nfmflfk!xl7!xd&SO2!#9t:!xd6T!xd2!w6%U!w67V!w6;V!w6<V!w62V!w62!t&+W!t&;W!t&<W!t&2W!t&/!x8~!x8RW!x8+s!x81rfqfpfo!x@7!x8&WO2!#8O:!x86X!x83!vw$Y!vw;Z!vw<Z!vw2Z!vw0!sd%[!sd<[!sd2[!sd,!w[~!w[R[!w[+w!w[1vfuftfs!wc7!w[&[O2!#6u:!w[6\!w[39f]!vY<^!vY2^!vY-!sK+_!sK2_!sK'!v|~!v|R_!v|+{!v|1zfyfxfw!w+7!v|&_O2!#55:!v|6`!#:Q7a!v@2b!v@'g00f<!{o'g00h=S2Lg00hWS2Mg00i6S2NQ1<!|=/2S2OQ2NQ1>!s9&2S2PO3S2Qg00iV!x5+1Q2LQ2M!sQ$<g00k!xP,!sk$Rg00leQ1\!sH$:!sC+2S2SO2S2TO3S2Ug00m<S2VQ1DQ1:Q2MO2S2Wg00m]S2X!xJ%O1Q1F!sD%!#RU&!#Z#122!#R1$YO1S2ZO2S2[O2S2\Q1\O4S2]Q1GQ2WO1S2^g00oFS2_!#u:&2log0116S2`!#[d'O2S2aQ2[Q1\Q1vQ15O1S2bp,6RG_stkg011SS2cQ1>Q2bO2S2dQ2cg011mS2eg012MS2fO2S2gg012mS2hQ2UQ2LQ1>g013TS2iQ2RO1S2jg0144S2kQ2bQ2iQ2SO1S2lO2S2mO3S2ng014QS2oQ2M!t=$LQ2MO1!sQ$LQ1>O1!v3$Mg0156!s9%Q2if1!sI$f0O1O3!sZ%f1f0O3g015S!s1$2O3i201ypB0120i211x!s1$1S2pQ2RQ2jQ!uW&jO2Q2TQ2mg0166!t=%!t\&!s%$g016\!t_$!s%%kg017<!xf$bQ2dQ2SQ2l!ss'lO2OBO<S2qf0O4Q2nQ2hQ2Q!u0+Q2OO1S2r!s1$PO1S2sO3S2tQ!ux@pQ2OQ2r!t3'rO2Q2PQ2s!s7'sO2O<S2uf2O4Q2tg017_S2v!t0&wQ1rQ1s!sM$S2xQ2v!wM&y!s?'!wV$z!s?$!tm${!s?'rO2S2|!s?$!x=$}!s?'jO2S2~g018DS30Q!#c?%MQ!#r@$S31O2S32Q1tQ1sQ1wO2S33!sb&31O!s?+uQ1w!s7$S34O2!#}v$!#}|%35!sV&!sd%6g018lS37g019HS38!s`%f1O3pB0000i222Ha!xR$2S39Q36Q37!tA'!t'/!sF$:Q!u+&xO2S3;Q!tl+1x!tl,y!ta3<!s|&!tL%1x!tL,!tF'=!tF0!sh0!sF$!yj&Q1Gg019lS3?O1Q1?Q3?O1g01:X!z/%;6S3@Q1>f2O2f1g01;T!xy$O4S3Ag01<2S3B!s8$g01<PS3Cg01=4S3D!s;'=_S3EQ1AQ1Ag01>>S3Fg01>^S3GQ!sL&Q!sG'Q!sB$?BS3H!tM%?mS3I!tu$3O2S3Jg01@PS3Kg01A7S3!{2$!sG&!#i2%2S3Mg01AZS3N!s>$v!#gi0!#{i4_O1S3OO1S3PO1S3QO!#j~23RO2!#jt$1B=S3SO7S3TQ2IQ1A!uX$B]S3U!uB7Q!uY9Q!uT$Q3JQ!u?$CAS3V!s7$MQ!u&%2ZO2O3S3WO4Q3SO7!snB!sc%W!sc'bO2S3XO3Q3K!sB'JQ!vI&MQ3JO3O3S3Y!t&&O7O8g01Cd!t0,FO2S3Zg01DFf0f2Q2g!~j$eg01E8f0f2O2Q2fO3dg01Ed!w'$sf1O3O4S3[i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zu$6i274__x2!s4$7!z`'rf0Q2`f1Q!wO$2S3\Q1qQ1rf1Q1Kf2!vM$S3]O2!{S$KQ3]!u{$Q1Kf1Q2`f2f1!s^%^O2!{m06!s+$7f0!#nl-LOO3S3_i287__arith!tx$8i298__sat129!s8$9i2:!s8&30!s8$:i2;!s8'1!s8$;i2<!s8'2!s8$<i2=5cstr!s5%=i2>!s5$!sV%>i2?!s5$!sw%?i2@4cstr!s4$@i2A4LZB!sB%Ai2B3LU!s3%BO:g01FCQ2WQ!#=c+O2S3`O6g01FdS3a!sC1Q1!sT%]Q2^O3O3g01GES3b!#Co~!#CoMeOFQ2Cp+01B!#Co/p+01Ap+01@f~f}f|f{!#D%2!#Cu%eO2S3c!#Ly:!#Cx5f!#Cx&g01I4S3dQ11Q17O1S3e!#9K&M!#3S<!#lv-!#3k4!s%%TO1S3fO1S3!#|L,S3!#|F43!#|F43jg01IWS3kQ3eQ3j!#3%$lg01JJS3mg01K6S3nQ2fQ!u1&_O1S3oQ1vQ!#55$pQ3kQ!s7&iO1!sg%qQ3d!s;$w!sD-h!sD%!so'SO1S3r!s@$gO1S3s!sQ$rQ3s!sj%tO5S3u!vB$4O1S3vQ2Bg01KbS3wQ1:Q!s+@g01LO!#oe$3xg01M<S3yQ1:fgO2Q3xO4Q!s5%vO2S3z!s8/~O2S3{!sr'x!s<&o!s]&S3|!sP'!yT$O2S3}!tM1!sY&Q3c!t91zO2S3~!t#3k!t#'40O4!t%++01BO2S41!uV7!sa't!sa+2!s8&|O2S43!sN3m!sN+!t/0AO2S45!t%9q!sY+6!s8&xO2S47!sN3i!sN+8O4S49O4S4:O4Q2J!we=!sb'u!sb+;!s8&}O2S4<!sN3n!sN+=O4S4>!wD+tpO2S4?!t+9r!s\+@!s8&yO2S4A!sN3j!sN+BO4S4C!v@'Q2DO2S4D!u8?s!sb+E!s['!#w|1!#wj-!~/>!s%/SO1S4FO1S4G!}d3!s$7S4HO2S4IO2S4J!to3l!to+K!xh/@O2S4L!uJ9p!sY+M!s8&wO2S4N!sN3h!sN+OO4!s$%p!#zv6!uW$2GO1S4P!u++2S4Q!#5y5O7S4RQ2cQ!$F\$3eO1S4!v-$TQ3yQ4SQ3lO2S4UO2Q2LQ4Tg01M^S4VQ1JQ2HO2Q4UO3dQ2c!#?>$N`S4WO2S4X!#?Q'O@S4YQ3lO1Q4W!sR&1;Q1Dg01P@S4Z!$Bf$4[O1S4\!tD$[Q1FQ!s?$Q3uQ3vO4O2S4]!tR&\g01PlS4^!s{&]!#@P$Q]S4_!te$!uQ%ffg01SQS4`Q19Q2Dg01T6S4aQ3rQ19Q3tO3O3S4bQ1\Q1@g01TaQ19g01UJ!s-&hf0O1O4i2C2bspB012CS4cQ4I!#5D$VhS4d!u>%X0S4eQ1=O2S4f!u3$eQ1=g01XYS4gg01YBS4hQ3o!x?$qf0!}b=!s+$4OQ4N!#4x$4LQ4MO4Q!#5J:!#;k$fO2!#5Q0{O2S4iQ4K!#590CO2S4j!t4'>Q41Q4CO4O4S4k!#3IB!#7Z$S4lQ3{Q3|O4S4mQ!~k+4EQ3~Q40O4S4nO4S4oQ4DQ4:!zg$5!zg$!wP&H!zp&3vO2S4pO3!zV+O5S4qfgO4O!#Dh$1Q4dg01Z2S4rQ4RO2S4sg01[9S4tQ1JffQ1Q!$/3'fd!#AB$!s3%c!s3/b!s3/a!s3/`!s3-!|W-!#39:!s2k!s%z}O1S4uO1S4vO1S4w!#4t>!s$?S4x!sKE!s$@2O1S4y!vy:!s%P!vRL!u&iz!$5s,3nl!yC/!$RR%!yG3!$:w$!sc${!yb=!#Du1!s25M!#BR$4|O1S4!x7$~!tx@50!{+,_!tc/4IO1S5!{=8!z}d4GO1S52!tg<!s$7!t{$3!t{,^!}6/]!s3+1YQ1^f\!$@N/!s$BQ1lQ4IQ4bfV!#9K&XO1Q3yQ1XQ51O2O2g01\mS54Q4bQ2[Q1KQ1QQ2iQ1lO1S55!sG$^_S56Q1:!sJ$!#d[%Q1QQ3sO2S57O2S58Q2\Q!sK4g01_=S59!#9V$O2S5:!#Gq$2Q58g01_gS5;Q2DQ3rQ3tO3g01aXS5<!t''O6g01cMS5=Q!$\$$!t#$O1S5>Q57!#f1'KQ1P!s~&S5?g01cjS5@Q1>Q5?Q57g01dFS5A!sS%!sP$3O4O6O6S5Bg01diS5C!sC$2ZQ1PQ1!#b9'ZO2O5O5O:g01fTS5DQ4sO1O;g01h@S5E!#Ps/9Q4b!#;>$j4S5FQ4qO1i2D1vpB012Dg01j\S5G!#Q%%4bQ2\Q1\Q5Bf0O6!s_%lJS5H!sU%S5IO6Q2V!#R%2!#i'&4I!#hW$5JQ2^Q!#hJ&!#[K9!s%/8O1O1S5KO1S5L!z@%S5M!zM,S5N!slF!s%%!#3c,!{ZGS5OQ4H!#fE$!#ip$imgQ2dQ2gg01lfS5PQ1rQ5NQ4HO2S5Q!#X5%4H!#[2$5RQ1KQ5NQ5OO2S5SO2S5Tg01mAS5U!#B,'m\S5V!sk'Q2fO3S5WQ5Q!#X]$Q5QQ5W!s2%g01n9S5X!sS,gQ5WdO4Q!su'Q5VQ5RQ5S!sp+YQ5T!sp'TQ5Y!s2'X!sN,gQ5YdO4O4O:Q3`O6Q!#W79!x%$!}]$!#W2~!#W2OfOF!#@<&!#@|,!#@8$!#B]/2Q4JQ44O4Q45Q49!#H;,!#Gl-g!#EA&Q3dQ!#VZR3P!yT3Z!yg5[Q!#U|$5[O2O3S5\Q3mQ!#Ur'3oQ!#Ub-!sg$!sM$]!sD33p!#U]&3!#i5$k!s/%!sU%^O5S5_Q3vQ2B!v>K!#Ox%!$J^&2S5`!vO9!#9t4!#K\/5a!vn6O7S5bQ2cQ!#KL'5\O2S5c!#KL&Q!#KG$4QO2Q5cO3dQ!#K7&Q4YQ5\!#K2-!#Jr4!ub$O4O2S5d!#Jr&Q4^!s^%5d!su$!#Jh/g!#F9%4IQ!#J^'5^O3S5eO3S5fQ1\Q4c!v++!vA$dQ!#J$,Q4gQ!#Iv'5]!#IvD8Q47!#Iv%5Q46O4S5g!#IyAg!#Iy'S5hQ43!wU$!#Ir-DO2S5i!t0'mQ4jQ4nO4S5jO4S5!#IuB!#KV%S5l!#KY&S5!#Iu-2Q!#K5%S5!s{$!yK5;!|c$=O4!#K<+!#J914QQ!#J-25pfh!#J-/Q4rQ5bO2S5qQ!#I|$gQ4HQ2?Q1[!wH,5ff4!#>R4!$RP/!#<>$rQ54Q5fQ4H!#71&iQ1[O1O2!#>-%5f!#>S+!#>%$4IO2!|J%2!sA,4H!s9'5;Q4IQ3r!y8$Q5<!sA+6S5sg01nY!s8$[!#<t%!};%O5O:Q5DQ5qO1O;Q!#<j35f!tZ$FQ5pO!#k&$DQ!#<['5f!#;v$Q5sf0O6Q!#<JA!u&%2!{f$t!#<U%u!#<U-!$7?$2aQ24!#:l-stk!#:l$Q!#}4%nQ2q!#xo$!#z3'tQ2uf4O4!s0$wQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q32Q35Q39Q3:Q3;Q3<Q3=Q!#tv,Q!#tq-Q3AQ!#tG%Q3C!#pL8!#qz'Q!#qu[Q!#qp23O2S5vO3S5w!#po%S5x!#qvF5wQ!#qk'!#qR-Q3ZQ3[!#p\$!#pP$!#pG$!#p?$!#p7/!#o~3!t[$yO2S5z!#>r%5y!#p%$!#oq:Q3_!#oT$!#oH$!#o<$!#o0$!#n|$!#ns$!#nj$!#na$!#nY$!#nQ$!#nJ&!#=w@u!#=w~!#=wWgOFS5!#gp&!#5%-!#4=75`!#4=1S5|!#:T%!#:5-h!#=}JM!#=}5!#>=/2!sY:RO1S5}O1S5!#OZ'S60!#>G,6!#>X1O1S6!#Eh3S63!#>m%63O2O3S64!#>m21vQ1`O1S65!#>u+!so$!sU$6!#mY5!tH$!#>z,vQ60O1S67!#?&%67!sb%8O5S69!#?&/!s+/!#:\-5hQ!#>k%O4Q5iQ5j!#i5$5|O4S6:!#cZ:!vL$2FO1S6;O1S6<!un,=O2S6>!wx6O7S6?!#?//64O2S6@!#?/15aO2Q6@!#?/264!#?/@!ug$O!sx$A!#?/-!s^$6A!#?/4h!#^B&D!#?/+68O3O3S6B!#?+P66!#?+DBQ4A!#?+%1Q4@O4S6C!#?+Ah!#?++6DQ4<!|0$!#?+-EO2S6E!x9'm!x/$nO4S6F!#nCC!#@a%S6G!#@d&!#>~,;!#@A,!}a3lQ5`Q3|O4!#@B&O4S6H!#>{15a!#>{36Ifi!#>{36?O2S6J!#>{%hQ24!#[$,!#>\'!s:-4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#YZFS6K!#B1/6BfFQ!#Af$6B!vT$!$_D$!#Af16B!#Y;/67O2S6LO2S6MQ5t!sK65:!#3K$2Q6MQ!#X~'68!#As$!si&O6Q!#Xt'5>Q6L!#Xl0!sg%S6NQ!#Xg$6NQ6LQ!#Xb+67!#Xb'6OQ!#X]&3Q23!#Bg+23!#X]&Q5DQ6J!#Bg86B!tQ$FQ6I!#Bg46BQ5tQ1\Q6O!#Bg+!#;c-5{Q!#57%!#4]7!#9W<!#9B7!sG2!s+-4~O1S6!#Pp,S6!$4}3!s$3S6R!#95&R!#7z$Sg020Dg0210!#P}5!sx$!#8h&oQ!#9I/P!$#^/5}O1S6T!uN$NO1S6UQ3kQ6TQ6U!t7%VO4S6W!#93%!#8P&eQ1:g021bS6Xg022@Q19!zL+!}`,3O1S6Y!#ck6!vU+MQ2EO1S6ZO1S6[!ub%!%32'S6]O2S6^!sh6!#9Y-_O2S6`n010!s#$20000S6!#>d6O7!#9g0SO2S6b!#9g16>O2Q6b!#9g3S!#9gAW!#9g'c!#9g/SO1Q6cO3dg022mQ!#91%r!#<{8!#8S-6D!#A=&O4Q6EQ!#7m&6H!#A@$f0!uY,i!$Ly,!#6R$0!wm%Q6Y!#7'%6>Q4aQ6T!s2$VO3O3!s?-pO3!v_-101Q6ag024ZQ6YQ6=Q6]Q6_Q3v!y1$!#fQ$>Q6]O2!s1'_O2O9O4Q5HQ6YQ2e!#ym$f0!v%%2eQ6Yf0O3S6d!s3$d!$Qe~!$QePk!$Qe$!#;c;!#;-$4Q43!#=F$6EQ4;!#xDCk!#xD+5`Q46!#=@0HO2S6e!t<7xQ3~!#<y%fQ4jQ4E!s^/GO2S6g!sR&5!#x<'!t'$!#=wAi!s|&hQ5iQ42!#=w-6G!#V6'6i!#=z4!sj,!#@@$S6j!uJ$@!th/FO2S6k!vL'l!#@,+!#\\+eQ1:f1Q6^Q!}d3!{-,l!$U%-i2E2KcpB112Ef1!y^+Q2fO3!#dW+6Xg026KS6l!#U[$!#^8-6mQ6mO2S6nO1S6o!#dx$6p!s`'n!~/$S6q!#dz%6qQ6p!#ex&26hQ6nO1f0O4Q6q!#Rb&q!sc'l!$PI$S6r!sl$g027IS6sQ2LQ1>f2f1O3S6t!%Jg'6uQ!sC+1!{q%vO!uK+l!$A8$S6w!ta&x!ta'x!s],3f2O3S6y!sz'g027b!tT%f1n20!vr'1!vs$!$K/&!s+%1!u6&6u!vn$!#QH$1f0Q!vA$!t{%z!t9+!s<%O3S6{O1g028C!}f~!}fRmOFS6|!}iE3|!|,$!}i$gQ5l!}iD!y?$}O2S6~!}o,E!}o1JO2S70!|,:!#3#$S71!#3&+!s^'IO2S72!|~'j!#aq'73O4O4S7!}uD<!t&&5Q6kQ4lO4S76!}x-f!#Je'77O4S78!}{36!#O@$2O4Q6eQ6i!}O%S79!#A%$^!}9,n!$c:2!#8/$mO2O1O!$G8$Ei2F1H!s1$F!s7%!yz$E!}Y,4W!}Y0o!{<%7:!}0,!}A$7;!{M&7;Q7:!{<+8b!}0,7;!}04r!~`%6t!|i&7<Q6v!sC'w!t$&=!t$'=Q6y!t$+9D!|>?i2G1m!uA$Gi2H1n!s1$H!tN&7<!|B$G!s+$HQ6zQ6{!#Dp/6|Q!vm'`!vm6!#Dp9!#DX:!s;-4|O1S7>!#@~%7?!#DG,7@O!#DZ27A!#DZ%7AO2O3S7Bg029dS7Cg02:PS7D!#D`5!sn$!#D`+1vQ7>O1S7E!sI&7E!sD$5^O4S7F!#VJ/!zz/!z686~!z64!#VG:MQ6;O1S7!$=C+2S7H!zZ8!#CP/7BO2S7I!#CP2`O2Q7I!#CP27B!#CP@!uV$O4O2S7J!#CP-!s^$7J!#CP$;<S7KQ!%[J$!#CV=!s+/4MQ4L!#4?%eQ6G!#4?CnO2O2S7L!#4<+2!}k%M!#3_+KO2S7!$?6&76Q70Q!~`%OO4S7P!$8GB!#5w$S7Q!#5z&S7R!#3],h!#?i&S7SO4S7T!xM37!#l-$:f0O2S7U!#5L$72Q!#5-$!xW&!x0/o!#F#-i2I1t!|s$Ig02<iS7VQ7DQ6}Q5eO3S7W!s1$6!t7$W!#QM'fmQ1sO2S7XO2S7Y!sJ8!#l~%6}!#l~+7Yg02=QS7ZQ6}!#ls,!su&!#Q}17Xfmg02?AS7[fmO1O6O6O5Q5H!#l+C!$kU,5O1S7\O2S7]O2S7^!#l@$7_!#l@77]!#l@D9!#l@4;!#l@~!#l@~!#l@+7\!#4W$`O!$_2L7`!#l:s!wp%a!$]:'7a!#l7~!#l7H!yB$!#l7~!#l7Tn!$'0'!#3e-!~y87L!~o2S7b!~r?!#l4E!s52!#l4@!sG%6O1S7c!#;f+!%X},S7!%Xw47!%Xw47g!#<A&g!zh%h!#l+63O1!#<?,f!#l%%7i!#l%5!tE$!#l%/7dO1S7j!#l%%7!$\%$7kO5S7l!#l%5!#8Q',2raO2S7mQ7O!#Ok$!w%+!#Y+4!#<F0n!#7<7S7o!#<I0hO2S7p!#<I17HO2Q7p!#<I3h!#<IAl!#<I'q!#<I/hO1Q7q!#k\4o!#k\57kO3O3S7r!#k\&2raQ!#kX@7i!#kXD6Q45!#<X$72Q6j!#=4Co!#=4$s!#=4+;!{I%t!#=4+LO2S7u!wz'RQ7NQ!#<7$v!#T_D!#>5$S7w!#>l&S7x!#=1+71!#Tv&S7y!#Tb475Q7sQ4lO4!#>P+zO4S7{!#ka17H!#ka37|fp!#ka37oO2S7}!#ka%oQ24Q6KQ1m!wD%7rfM!$'Z82ra!$'V$Q54Q7rQ7]!#hk,m!#hk,7r!#hk/7jO2S7~O2S80Q7^!sK65:!|5%2Q80!#hk+7k!#hk'!sD$!#=l1~!#hk0!sg%S81!#hk%81Q7~!#hk,7j!#hk'82!#hk&7\Q23Q1m!#M0%7\!#hk-7}!#hk87r!tQ$FQ7|!#hk47rQ7^Q1\Q82!$+TL!#?N,6O1S83O2S84O2S85!#?N$86!#?N78!$+hE:!#?N4<!#?N~!#?N~!#?N+8!#|j$87!#?NM87!#?Ns!wp%8!#?N'88!#?N~!#?NH!yB$!#?N~!#?NTo!#?N'!#5%%tQ7mQ7vO4S89Q2JQ7{!#?2&!#:h,p!#?2J2!#>x0!$+@E!#?&,8:!#>\,8;O!#>o28<!s95=!#?&%8=!zD%>!#?&22b!#>_+!sg$!sM$?!#>}5!t@$!#>}/8:O1S8@!#>}%8@!sb%AO5S8B!#>}/!vY%!#9h47w!#?7&3s0eO2S8C!#QY$4?Q!#9W&7z!#Tj>!s%'6ZO1S8DO1S8EO1S8F!u{+2S8G!wp6O7S8H!#?Z/8>O2S8!#T}27nO2Q8!#T}38>!#?Z@!uw$O4O2S8!#T}/!s^$8J!#?Z4p!#?Z58AO3O3S8K!#?Z&3s0eQ!#?[@8?!#?[D@Q41!#?[%0Q6f!#?[Cp!#:N$!#Ui,lO4O4S8MQ7m!x9'xQ7u!w{$O4S8N!#?NB!#A'$S8O!#A-&S8P!#?N,5!#cS&S8Q!#?N5QQ8L!#e3$!#@j&8RO!$D'27n!#?K38Sfq!#?K38HO2S8T!#?K%p!#?K&l!w5&8KfN!#?L8!$&%$!#?M&8KQ8!$%:&55!#?H'8K!#?H/8@O2S8UO2S8VQ85!sK65:!|X%2Q8V!#?H+8A!#?H'!sD$!#?H08U!#?H0!sg%S8W!#?H&WQ8U!#?H,8@!#?H+X!#?H&8!$%5$!$Zl&8!$%5/8T!#?H88K!tQ$FQ8S!#?H48KQ85Q1\Q8X!#?HWTO1S8YO2S8ZO2S8[!#?H%\!#?H8Z!#?HD;!#?H4=!#?H~!#?H~!#?H,Y!#6w$]!#?HN]!#?Ht!wp$^!#?H+^!#?H~!#?HI\!#?H~!#?HWp!#?H'!#5|:8OQ8C!#Os$4?Q!#5W&8RO4S8_!#;Q%!#:r-q!#WpS!#?dIMQ17!#?1+`!#?>-aO!#?Q3b!s95c!#?d&c!z`%d!#Wh54|O!#Wh,!sl$!sR$e!#?i6a!#?i3`O1S8f!#?i&f!sb%gO5S8h!#Wh5!#:P-!#9B%!#?i,1eO2S8i!#?i$!#:l'Q2JQ!w>+!#X,4!#?Q0j!w]6O7S8k!#?Q0dO2S8l!#?Q18GO2Q8l!#?Q3d!#?QAh!#?Q'm!#?Q/dO1Q8m!#?Q4q!#?Q6g!#?Q$n!#?Q+1!#?QCe!#?QDEQ4j!#?Q%NQ6h!#?QCq!#:W$o!#?Q'5!#?Q%p!x#,8P!#X:+MO2S8q!|3$!#X'D!#A'$S8r!|n$f!$,d-7Q!#{%'8sO4S8t!#?[3wQ8o!y12S8u!#?[18G!#?[4vfr!#?[4kO2S8w!#?[%q!#?[&k!w?&8nfO!#?[:1!#?[-nQ8Z!#X&,k!#X&,8n!#?`0fO2S8xO2S8yQ8[!sK65:!|O%2Q8y!#?`,g!#?`+f!#?`4x!#?`1!sg$S8z!#?`&zQ8x!#?`-f!#?`+{!#?`'YQ23Q1k!#?`&Y!#?`/w!#?`9nQ!#?`%v!#?`5nQ8[Q1\Q8{!#?`W7O1S8|O2S8}O2S8~!#?`$90!#?`8}!#?`D<!#?`4>!#?`~!#?`~!#?`,|O2O3S91!#?`M91!#?`t|O2S92!#?`'92!#?`~!#?`H!yB$!#?`~!#?`Tq!#X&1!#6R-!s8&OQ8i!#?`$!#6S'S93Q2JQ8u!#?`&!#;%,r!#XFM!#?Q-!#?`0!$|=$S94!#?#395!s956!#?:%96!z:%7!#?:6}!#?:-!sl$!sR$8!#?:5!tE$!#?:/5LO1S99!#?:%99!sb%:O5S9;!#?:/!v8%!vY&tQ!%DX?!xG%!$XY&9<!#9C4!$,w>8EO1S9=!u~+2S9>!wM6O7S9!$]5097O2S9!$]528jO2Q9!$]5397!#?P@!uu$O4O2S9!$]5/!s^$9!$]55r!#?P59:O3O3S9!$]5'3s2!#?PB98!#?PD2Q5!$D\$!vp$1O4S9!$]2BrO2O2S9D!#?S'6GO4O4!{|4r!{|$f!$;a-NO2S9EQ8sO4S9FO4S9G!#?dB!#A>$S9HQ8C!#AA$!#?d+w!$/0'9IO4S9J!yc38OQ9D!}P2!#?a2j!#?a39Kfs!#?a39?O2S9L!#?a%r!#?a&j!wP&9BfP!#?a:2!#?a,9BQ8}!#?a,j!#?a,9!$ZR099O2S9MO2S9NQ8~!sK65:!|v%2Q9N!#?a+9:!#?a'!sD$!#?a09M!#?a0!sg%S9O!#?a%9OQ9M!#?a,99!#?a'9P!#?a'|Q23Q1!%p9&8|!#?a-9L!#?a89!$ZR&9K!#?a49BQ8~Q1\Q9P!#?aV3QO1S9QO2S9RO2S9S!#?a%T!#?a79R!#?aD=!#?a4?!#?a~!#?a~!#?a+9Q!#7=$U!#?aNU!#?as!wp%V!#?a+V!#?a~!#?aIT!#?a~!#?aWr!#?a'!#5~-!#5=49<!#5=4S9W!#;a%!#;:-s!#XCM!#?a<!sS32Q!%Kk&S9X!#?\-Y!#?o4!%5u49!%5u&9!%5u$9!%5u3!$Eq'1vQ9!%5u&9]!#?}6Y!#?}29XO1S9^!#?}&^!sb%_O5S9`!$u~;!#;J<!xW%!#?w'a!#;F09!$`E%!wB+!#XG4!#?u0b!wa6O7S9c!#?u0\O2S9d!#?u19>O2Q9d!#?u3!%65A!um$!#?u$e!#?u/\O1Q9e!#?u4s!#?u6_!#?u$!%62'3s3!#?uC!%6/E;Q6E!#?>$8qQ75O4S9!%6/B!%Gx$9h!#?u+j!#?u69HQ8i!#YB%!#?u&OO2S9iQ!#>{$j!#XXC!#A`%S9kQ8C!#Ac%l!#?u+8O!$1t'9m!#q549<Q9h!#AF$!#A9'nO4S9o!#?x19>!#?x4pft!#?x4cO2S9!%6=&s!#?x&i!wS&9ffQ!#?x:3!#?x-fQ9R!#?x,i!#?x-f!#?x0^O2S9rO2S9sQ9S!sK65:!|q%2Q9s!#?x,_!#?x+^!#?x4r!#?x1!sg$S9t!#?x&tQ9r!#?x-^!#?x+u!#?x&9QQ23Q1i!#?x%9Q!#?x/!%7599!%75&9!%7559fQ9SQ1\Q9u!#?xWfO1S9vO2S9wO2S9x!#?x%y!#?x8w!#?xD>!#?x4@!#?x~!#?x~!#?x,v!#78$z!#?xNz!#?xt!wp${!#?x+{!#?x~!#?xIy!#?x~!#?xWs!#X[1!#51%!#7J,!#;Y%!#7&'9jO4S9|Q2JQ9o!#?x&!#;=,t!$1{P!#q:-!$1{B4v!#?J+}!#?W-!%_y3S:0!s95!#XZ$eQ:!#?V$:2!#Y%53PO!#Y%,!sl$!sR$3!#@&6~!#@&3}O1S:4!#@&%:4!sb%5O5S:6!#Y%0|!#:92!#9o-!#:?'!#@0'4!#@0':7!#:3&!#:0$9nO!$26@MQ8DO1S:8O1S:9!v-+2S::!w{6O7S:;!#@:/:2O2S:<!#@:2bO2Q:<!#@:2:2!#@:@!u}$O4O2S:=!#@:-!s^$:=!#@:4t!#@:5:5O3O3S:>!#@:+4!#@:B:3!#@:DlQ6k!#?[$9EQ7Q!#q[-!{k&fO4O4S:?!#?r3kQ8i!#?#$:@!#?u+PO2S:AQ9m!s]%B!#?uA!#A`%S:CQ8C!#Ac$:D!#?u,r!$2C':E!#?u7!#A|-tO2O2!#AU$!#AH&:F!#X{39b!#@%3:Gfu!#@%3:;O2S:H!#@%%t!#@%&h!wB&:>fR!#@%:4!#@%,:>Q9w!#@%,h!#@%,:>!#@%/:!y;$IO2S:JQ9x!sK65:!|p%2Q:J!#@%+:5!#@%'!sD$!#@%0:I!#@%0!sg%S:K!#@%%:KQ:I!#@%,:4!#@%':L!#@%'vQ23Q1h!#@%&v!#@%-:H!#@%8:!tQ%FQ:G!#@%4:>Q9xQ1\Q:L!#@%V21O1S:MO2S:NO2S:O!#@%$:P!#@%7:N!#@%D?!#@%4A!#@%~!#@%~!#@%+:M!#77$Q!#@%M:Q!#@%s!wp%R!#@%':R!#@%~!#@%H!yB$!#@%~!#@%Tt!#@%'!#684!#5n-:7!#5n&!#5k$:FO4S:S!#;[%!#;+-u!$2@P!#@%L!s;$4uO1S:T!#?V+!',A-:VO!#?v3W!s95X!#@1&X!zh%Y!$c26MQ3OO1!#@6/W!#@6&Z!#@65!tJ$!#@6/:UO1S:[!#@6&!#ZE$:\O5S:]!#Y:5!#;7-:@Q:A!#:X2!#@6'5!#@6+^!#@6+!#T7$!wY+!#Y:4!#?~0_!wx6O7S:`!#?~0YO2S:a!#?~1::O2Q:a!#?~3Y!#?~A]!#?~'b!#?~/YO1Q:b!#?~4u!#?~6\!#?~$c!#?~+5!#?~CZ!#?~C5lQ6g!#?~%iQ7w!#?~5h!#?G$d!#?~2:CQ8i!#?0%e!#?~+QO2S:fQ:EO!$2LD!#AI%S:gQ8C!#AL$!}000!#AL'h!#?xAuO2O2!#A[%iQ!#AN,j!#?{1::!#?{4kfv!#?{4`O2S:l!#?{%u!#?{&g!w?&:cfS!#?{:5!#?{-cQ:N!#?{,g!#?{-c!#?{0[O2S:mO2S:nQ:O!sK65:!|]%2Q:n!#?{,\!#?{+[!#?{4m!#?{1!sg$S:o!#?{&oQ:m!#?{-[!#?{+p!#?{&:MQ23Q1g!#?{%:M!#?{/l!#?{9cQ!#?{%k!#?{5cQ:OQ1\Q:p!$2[W8O1S:qO2S:rO2S:s!#?{%t!#?{8r!#?{D@!#?{4B!#?{~!#?{~!#?{,q!#6|$u!#?{Nu!#?{t!wp$v!#?{+v!#?{~!#?{It!#?{~!#?{Wu!#X~1!#6r-:eQ:f!s2'^!#?{+O4S:wQ2JQ:j!#?{&!#;%,v!$2[P!#X~N!#?s-!&<4,S:yO!#?`3z!s95{!#?s&{!z`%|!#?s62!%i0$:!$31/!st$!sZ$~!#?v6y!#?v3xO1S;0!#?v%;0!sb$;1O5S;2!#?v/!vf%!s2&!#9g,!#9G$!#:Y1!#?|'6!#?|';3!#?|-!$31>:8O1S;!$6J+2S;5!w{6O7S;6!#?~0|O2S;7!#?~2_O2Q;7!#?~3|!#?~@!uu$O4O2S;8!#?~/|O1Q;8!#?~4v!#?~5;1O3O3S;9!#?~+6!#?~C~!#?~C6GQ6e!vu&:Q:AQ8O!#@%471O4S;;!#qu4:gQ8i!#Y\%!#?~&RO2S;<!|P-!#?C';=O4S;>!#@:B!#A]$S;?Q8C!#A`$!#@:/N!#A`&;@!#@:Av!#@:$5O4S;AQ!#Ab'!#@72_!#@73;Bfw!#@73;6O2S;C!#@7%v!#@7&f!wP&;9fT!#@7:6!#@7,;9Q:r!#@7,f!#@7,;9!#@7/;0O2S;DO2S;EQ:s!sK65:!|v%2Q;E!#@7+;1!#@7'!sD$!#@70;D!#@70!sg%S;F!#@7%;FQ;D!#@7,;0!#@7';G!#@7'qQ23Q1f!#@7&q!#@7-;C!#@78;9!tQ$FQ;B!#@74;9Q:sQ1\Q;G!#@7W!~Q$4!#gw%S;HO2S;IO2S;J!#@A$;K!#@A7;I!#@ADA!#@A4C!#@A~!#@A~!#@A+;H!#7G$L!#@AM;L!#@As!wp%M!#@A';M!#@A~!#@AH!yB$!#@A~!#@ATv!#@A'!#6?-!#5Y-!#59$!s2&3!#@G/;N!#;k%!#;D-w!$3;P!#Y>OMQ1~O1S;O!#?n';!%p>-;!&~=4;R!s95S!#@I%;S!zh%T!#@I6a!#@A-!sl$!sR$U!#@A5;Q!#@A2;PO1S;V!#@A&V!sb%WO5S;X!$3M;!w%&:!#@;,!#@5,7!#@5+!|0$}Q!#<#&;=!#TV$!wT+!#Y94!#@90Z!ws6O7S;[!#@9/;TO2S;\!#@91;5O2Q;\!#@92;T!#@9AX!#@9']!#@9-!s^$;]!#@94w!#@96W!#@9$^!#@9+7!#@9B;U!#@9DjQ7!vy'_Q:fQ8r!#@955O4S;`!#@94;?Q8!#Yo&!#@9&SO2S;a!sG&:^!#?B-b!#YJD!#Am&cQ8C!#Am$!#@6/!$N7%;d!#rDCw!#@6$QO4Q!#Ao';3!#Ao-eO4S;f!#@G1;5!#@G4gfx!#@G4[O2S;h!#@G%w!#@G&!#4?%Q;^fU!#@G:7!#@G-^Q;I!#@G,e!#@G-^!#@G0VO2S;iO2S;jQ;J!sK65:!||%2Q;j!#@G,W!#@G+V!#@G4i!#@G1!sg$S;k!#@G&kQ;i!#@G-V!#@G+l!#@G&;HQ23Q1e!#@G%;H!#@G/h!#@G9^Q!#@G%g!#@G5^Q;JQ1\Q;l!#@GY!'4|$S;mO2S;nO2S;o!#@B%p!#@B8n!#@BDB!#@B4D!#@B~!#@B~!#@B,m!#7H$q!#@BNq!#@Bt!wp$r!#@B+r!#@B~!#@BIp!#@B~!#@BWw!$3]7!#56%_Q:fQ!#;i'!#7W%;bO4S;sQ2JQ;f!#@B&!#;M,x!$3]P!#@?-!#Y]B!#@:-t!#?l-uO!#@#3v!s95w!#@:&w!z`%x!#@:6TO1S;y!#?w,v!#@=&z!#@=6u!#@=3tO1S;{!#@=&!#Zp$;|O5S;}!#@=/!va%!w<6cQ8C!#:a+!#@C'8!#@C+~!#:f$!#:U&;eO!%>pB6[O1S<0O1S<!v1,2S<2!w~6O7S<3!#@M0xO2S<4!#@M2ZO2Q<4!#@M3x!#@MA}!#@M&<5!#@M/xO1Q<5!#@M4x!#@M6|O3O3S<6!#@M+8!#@MCz!#@MDfQ70!#r`$;<!{`+!#>O%!#@J$!$U9$<7!#@J3cQ8i!#Z8%!#@J&TO2S<8!sG&:^!#?V'<9!sk%:!#@MA!#B%&<;Q8C!#B%$!#@M-!$Ng&<<!#@MCx!#@M$wO4Q!#B'';3!#B',<=!#Yk3;Z!#@J3<>fy!#@J3<3O2S<?!#@J%x!#@J&d!w[&<6!&sd6!#@J$8!#@J,<6Q;n!#@J,d!#@J,<6!#@J0{O2S<@O2S<AQ;o!sK65:!}1%2Q<A!#@J,|!#@J+{!#@J3<@!#@J1!sg$S<B!#@J%<BQ<@!#@J-{!#@J'<C!#@J'mQ23Q1d!#@J&m!#@J-<?!#@J8<!u6$5FQ<>!#@J4<6Q;oQ1\Q<C!#Yk\:!#Yk&<DO2S<EO2S<F!#@O$<G!#@O7<E!#@ODC!#@O4E!#@O~!#@O~!#@O+<DO2O3S<H!#@OM<H!#@Os!wp%I!#@O'<I!#@O~!#@OH!yB$!#@O~!#@OTx!#@O'!#6M:!#6<$!#;{&!#6'&<=O4S<J!#;~%!#;O-y!$4'P!#@OLMQ2!$L['S<K!#@%,<LO!#@<2<M!s95N!#@O%<N!z`%O!%#16FO!#Yc,!sl$!sR$P!#@L5!tE$!#@L/<KO1S<Q!#@L%<!$nr$<RO5S<S!#Yc5!#;M:!#:`'!#@L'9!#@L'<TO4Q<8Q!#;K$Q2JQ!wL+!#Yc4!#@<0U!wk6O7S<V!#@</<OO2S<W!#@<1<2O2Q<W!#@<2<O!#@<@!um$!#@<$X!#@<-!s^$<X!#@<4y!#@<5<R!#@<$Y!#@<+9!#@<B<P!#@<DhQ7!'@3%;a!#@<8w!#=s$Z!wm3<;Q8i!#Z;%!#@<&UO2S<[!sG&:^!#?E+\O!$4+D!#Am%S<]!|{/!sr&7!$Nf&O4S<^!#@9Ay!#<d$_!#B&$!#Au';3!#Au+`!sp%a!#@?1<2!#@?4bfz!#@?4VO2S<c!#@?%y!#@?&^!w^&<YfW!#@?:9!#@?-YQ<E!#@?,^O1S<d!#@B+Y!#@B/<QO2S<eO2S<fQ<F!sK65:!}#%2Q<f!#@B+<R!#@B'!sD$!#@B1e!#@B0!sg%S<g!#@B&gQ<e!#@B,<Q!#@B+h!#@B&<DQ23Q1^!#@B%<D!#@B/c!#@B9YQ!#@B%b!#@B5YQ<FQ1\Q<h!$f@WgO1S<iO2S<jO2S<k!#@8%l!#@88j!#@8DD!#@84F!#@8~!#@8~!#@8,i!#7F$m!#@8Nm!#@8t!wp$n!#@8+n!#@8~!#@8Il!#@8~!#@8Wy!#Ya1!#7<:!#;g$[Q!#6v$S<oQ2JQ<a!#@8&!#;K,z!$4@P!#@8B2!$~s,S<p!#?f4q!s95r!#?y&r!zI%s!$4%85}O1S<t!#@%/q!#@%&u!#@%6p!#@%22YO1S<v!#@%&!$n{$<wO5S<x!#@%/!vO%!s2&!#9d6<_!#:V+!#@/%!&nO$!#@0&y!#@0%`O!$4&A!#YH$!$78+2S<{!we6O7S<|!#@20sO2S<}!#@22UO2Q<}!#@23s!#@2Ax!#@2'~!#@2/sO1Q<~!#@24z!#@26wO3O3S=0!#@2&!v1$Q!#@3Au!#@3C71Q7u!#@3$<8Q;YO4S=1!#@628OO!$~w5<]!{u+!#@3'VO2S=!&TQ&:^!#??,=3O4S=!#@6C!'6D%=5!#@68i!#Aj&=6!#@6AzO2O2S=7!#A|$!#Ao';3!#Ao'=8O!$494<U!#@33=9f{!#@34|O2S=:!#@3%z!#@3&]!w_'=0fX!#@48!{2%!#@5'=0Q<j!#@5,]!#YN,=0!#@20vO2S=;O2S=<Q<k!sK65:!}0%2Q=<!#@2,w!#@2+v!#@23=;!#@21!sg$S==!#@2%==Q=;!#@2-v!#@2'=>!#@2'iQ23Q1]!#@2&i!#@2-=:!#@28=0!tQ$FQ=9!#@24=0Q<kQ1\Q=>!#YN\<tO1S=?O1O1S=@O2S=AO2S=B!#@?$=C!#@?7=A!#@?DE!#@?4G!#@?~!#@?~!#@?+=!&%i$=D!#@?M=D!#@?s!wp%E!#@?'=E!#@?~!#@?H!yB$!#@?~!#@?TzOFS=!#@B&!#6X-!#5r7=7Q!#<#$[Q=8O4S=GO4S=!&u\%Q!#;^-{!$4DP!#YWN!'7f,=I!#@6,=JO!#@I2=K!s95L!#@\%=L!zf%M!#@\55~!#@T-!sl$!sR$N!#@T5!tE$!#@T/=IO1S=O!#@T%=O!sb%PO5S=Q!$4<;!#;w4!#:n'!#@N+1!#@N&O4S=R!#<<$!#;Z$SQ2JQ=HO4S=T!#Y^:!#@R-=U!wr6O7S=!#Y^0=MO2S=!#Y^3{O2Q=!#Y^3=M!#@R@!ut$O4O2S=!#Y^/!s^$=!#Y^5{!#@R5=P!#@R$Y!#@R,!%r4C=N!#@RD5Q8q!#@R%[!#@R%Z!#@R3r!#@R6=5!#@R4WO2S=!#Y_,!#?[,\!#Y_D!#B'$S=!#Y_8!$OD%O4S=!#Y_B!#p-%yO4Q!#B0';3!#B0-_!#@L4{!#@L4`f|!#@L3=VO2S=a!#@L%{!#@L&\!wY'=YfY!#@L;!%rO-=YQ=A!#@L,\!#@L-!#YX0=OO2S=bO2S=cQ=B!sK65:!}$%2Q=c!#@L+=P!#@L'!sD$!#@L1b!#@L0!sg%S=d!#@L&dQ=b!#@L,=O!#@L+e!#@L&=@Q23Q1\!#@L%=@!#@L/a!#@L9!#YX&=`!#@L5YQ=BQ1\Q=e!'5@8=FQ!~L&!~,8!#6y9M!#6|02!#6d8!s2,O!#6<-!&Z14=!,4&4=h!#6b&h!#5R$iQ7CQ!&oU'!#6</g!#6<,!sA2f!#6W21OO1S=!&Z9&=!&Z9$=kO4S=!&Z90!#5e$!s2&6!{x/p,1qO2S=mO2S=nQ=G!#Oc=!'4n+O2S=o!#6/7!#6+0iO2S=!&Z@2=UO2Q=!&Z@3=i!#6+A!&Z@'=!&Z@/!s^$=qO3dQ!&o^F!#4s$!#8{'\O4S=r!v<-^Q7UQ!~d%!y`%!u^-|!u^,!~Z&IQ!&m/$!#78/!&[L$=sQ=m!}G's!#Gr1sO2S=tO2S=u!sL8!}O$jO2S=vO2S=wQ=u!sK65:!xc%2Q=wQ7Z!~:'!&Vg+=!&Vg4=v!~:2!&Vg$=x!~:'xQ=v!~:/!&Vg'!sm1t!sG$7[!yW$!&nC+g02?bS=y!'<6$@@p,2rag02AnQ!&o?$2S=zO2S={!zA$L!sN%BVS=|Q19f0g02C;S=}Q19g02C`S=~O2S>0O3g02DES>1!&ZX&3i2J1b!wL$JQ=!{8,!zq$!+NK$>2!t3+Q!t-$Q={Q!t&$!+Xi$Q!st-!so->!'0}&!&cH$>3Q!+W7$!sl+!#9B$0O2!ss%Q>2O2S>4!sw1i2K1z!s|$K!tm%!s@$!t_2f0Q!s^3!uH0!s>+!s^+f0!sS62c!sS0O2!t+%!t@%>4!v[$En!sD'!$+b&>3O2g02G\!s?,1KQ>3!z]$Q7[Q>3!sT%!uq3!sM&=z!z:$!u73e!w83!sG5=~g02IMO6!#<Q$!tv%5eO3S>5Q5!&`'$!yF&3!tO2>5Q>0O3S>6!v;0e!#Jc~!#JcR{!#c|'!#3a1=n!#3a%S>7!#3d<!#:F3!#|c05!#I;4>8!#9W%>8O2O3S>9g02K!'YQ's!#9;+5KO1S>:!#9Y-!&m72!|K%!'&2$3S>!%{U&!u$&!w;+!#5m7!#8M/>9O2S>!%H'2=oO2Q>!%H'3>9!#8M@>!%z6'>!%H'/!s^$>=!#8MJ!s+/7QQ9!%`N%=2!#yB'!#8i&!#9'/!#_|5XO2S>>!sG&:^!#E\+!#FMC!#G~%S>?!#FM8f!#G~&=n!sa0!#FJ1|!#FJ,!#_p,!#H$'!#:a&!'Gt-}!#:`5!|X/f0!#7l&KbS>@Q1Jf|!#Zb$!+:S-zO!'U3+f!'W^-fx!s3/w!s3/v!s3+!+6a'!+4fM!+4T'!+3H-u!sE+!+3@'!+1j-!+5L-fs!s3+!+1j$r!+1jNS>AfVfl!#]C/G!#]C4I!#]C~!#]C@!#]+S1PO2S>BO3!#\L&!#\JR!#\G'1P!#\/~8!,'?%!zD'KQ1QQ2ig02MOS>CQ>A!#Ef$O4!wd0H!wd5J!wd]!wa3@Q1>f1O2S>D!wk,!#`dD3J!wC'VO2S>EO3S>Fg02O;S>G!sJ'!sP'>BO3!sU'vQ7?O1S>HO2!ww+!wuA!#@@&>Q1Kf0!t?&I!v]$!s6$PO2Q!su%!wy%!+bd$O1!wxe!tE'W!wr+Q1o!#Bl$JO3!#B>%>J!to$6Q1Jp+01@!xK$f0O4!#Af$f1Q1Wf0O6!xk&~!xk&WO4Q>@!s[0!t7$!~6-t!~6/S>Kf0fn!y00J!y05L!}n~!}nm>E!}cgV!}c~!}c'!wd/KQ1WQ2iQ>CQ>K!}a8K!wW5M!}al!}W[bO2S>LO3S>MQ!}R+>F!$`=&y!}?\!t#$NQ1KQ>I!sn&!}8{c!wD&<dO2S>O!}3,OQ!}3/C!}36c!}3,p+01B!x;&c!}6/!,[v&!,n9-pfv!}61Pf0fp!x]0M!x]5O!}6~!}6nL!}6gb!}6~!}6/C!}6,c!}6'P!}68N!wW5P!}6~!}6B5vO3S>Q!}'-!#@@&!#K{$!}'W23O2S>R!}'$N!sn&!}'z!'tP$!w9%1p!#;=$S!}0,S!}00F!}0524!}01E!#|/%4!}0/!,^E%24Q6Kf0fc!x=0P!x=5R!|n~!|nA5x!|9S5z!|'~!|''!,a~&!#k$&>CQ6!#:;8Q!vl5S!|'~!|':J!{u-Q!#DC+22O1S>T!{}Uf0!{r$RQ!sc%!{ry!#bB&!#o'%n!{s%U!{s,U!{s0I!{s4p,1q!{t1H!#Y^%!--f$2O!#[6~!#[6M!ti$!'pzF<]!#V=+YO2S>V!#V|$!s;+aO2S>W!#W1?!#VD'=[!#VD%X!#WB4cO2S>Y!#VQ&^!s?,[O2S>ZQ=]!#WOG>>!t1&[!#WO7!s|+\O2S>\Q>?!#W\D!vJ%2S>]!#Wb&!sl+bO2S>^!s\&;3!s?,ZO2S>_Q=5!#W|-!#\w5!y]$!#}R,>`g02QNS>aQ!-:-%2QhS>b!s4%Q!s/~!s/8=!s%$qQ2L!#]4G!wL,!y<%S>c!v1,hO2S>d!yT120O2S>e!yTI!sp+fO2S>f!t0&g!ya422O!$>x,!s\+jO2S>h!tr-Z!sh&i!yoH!sn+gO2S>!&r[%!yy@kO2S>k!t?-\!t?&l!z2IWO2S>m!z2321O2S>!sb'!z2/iO2S>o!t>-_!t>&p!zCF!,Vp,Q2BQ2C!#iG$=m!#4I+f>f=f<!#4O-Q>m!-;10!#4``f4f3f2f1!,32%!#f550!#aB,!,Ss$BQ!->+&0O!,pM2!s8'zQ1Jf0O!,bb,0!#7<0RBS>qf0!#5t'O!,i8'S>rO2i2L2m'pB012LO2i2M2t!#>C$MO2i2N2t!#:K$NO2i2O2t!#8\$OO2i2P2t!#oV$PO2i2Q2a7!s4$QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!sl%TO2i2U2a!sl%UO2i2V2a!#d5$VO2i2W2a!$#[$WO2i2X2t!sB%XO2i2Y2t!sB%YO2i2Z2t!'yt$Zp+01cQ!#3i&!#3[~!#3[f>[Q!|}'!{Q+oO2S>s!#3=QeO2S>t!{z&u!#3='!|Z+:^Q>oQ!|<'!~m9>g!~R8>hQ!#3M$!~4EVO2S>v!~4'>!+,N&;3Q>dQ>c!}aFW!}aEp+021!}d5v!}d~!}dD>r!#l,%L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&UO!{n+!{h'!{b'!{\%p+01b!{N~!{N9!{ESXQ!#:j%!zh,nO2S>w!{ERdO2S>x!{E&y!{E,e!{E-!yx,!{E:u!{E9!{}'!{EEUO2S>z!{E+s!{E-jQ>[!{EFV!{EI0!~f$!{H3z!{H~!{H~!{HSp+01a!{@~!{@0!#D3Z=!$_N%>{Q!#6u%!zk,mO2S>|!{HI>Y!sn&}!{;,!yn':^!yn/!{;:y!{;9!{s'!{;ETO2S>~!{;+w!sO&;3Q>fQ>X!{;FU!{;H1o!~\$!v?$!{>1~!{>~!{>~!{>K!#BX'!{:~!{1_<!#Qo%?0Q!#6a%!{1,lO2S?1!{1J^!sn&2!{1,!yd':^!yd/!{1:}!{19!{i'!{1ESO2S?3!{1+|!sO&;3Q>tQ>{!{1FT!{1I!{+&+0!'V0&!{1&?3!$3;+!{8~!{8~!{8@p+01\!{+y!z{\8!z3&4!#6I&Q>k!znJW!sa&!$R=+!yI+:^!yI/!zn9?2!zn9!{N'!znERO2S?6!zn'?!,UL&;3Q>xQ?0!znFS!znI!zi&+0!'EC$!zn,6!#^s/f!zq~!zq~!zq7p+01[!zip!z`[;a!y}&7!#5x&Q>h!#F}Q`O2S?!{P'9!zm+!yH+:^!yH/!zm:!$s48!{M+!zmEQO2S?:!#6]'!#[D&;3Q>YQ?4!zmFR!zmI!zh&+0!'4O$!zm,:!zm0ep+01d!zp~!zp~!zp,p+01Z!zhg!z_\!+Np%?;!#5i&Q>o!z_R_O2S?!sn'=!#6N+!y:':^!y:/!z_:9!z_9!{?'!z_EPO2S?>!z_+!#d>&;3Q>^Q?7!z_FQ!z_I!zZ&+0!&{6$!z_,>!z_0dp+01cp+01b!zb~!zb~p+01Y!zZ^!zQ[:!#iw%??Q!#5M%Q>d!zQR^O2S?@!sn&A!zQ,!y+':^!y+/!zQ:=!zQ9!{1'!zQEOO2S?B!zQ+!#i8&;3Q>WQ?;!zQFP!zQI!zL&+0!&i^$!zQ,B!zQ0!zL%p+01ap+01`!zT~!zTtp+01X!zLU!zC\!+gk%?CQ!#51%Q>j!zCR]O2S?!'K2$S?E!zC,!xv':^!xv/!zC:A!zC9!z{'!zCENO2S?F!zC+d!sO&;3Q?8Q??!zCFO!zCI!z>&+0!&W~$!zC,F!zC0!z>-p+01_p+01^!zF~!zFjp+01W!z>L!z5[9!'7N%?GQ!#4m%Q>f!z5@>l!yo,d!yo,!xJ-!yo:E!yo9!zO'!yoEMO2S?H!yo+j!yo-<Q?C!yoFN!yoI!yj&+0!&E^$!yo,H!yo0!yj3p+01]p+01\!yr~!yr`!vd$!yjC!ya\!&}:%?IQ!#43%Q>t!yaAi!ya,j!ya-!x<,!#ZZ9l!ya8!zA+!yaELO2S?J!ya+!&=x,?@Q?G!yaFM!yaI!y\&+0!$3J$!ya,J!ya0!y\9+01[!yaap+01Q!yds!v_$!y\:!#qiR?!$'R&Q>x!yBAp!yB,!&\8,!wu-!yB:i!yB9!yz'!yBEKO2S?K!yB+t!yB-DQ?I!yBFL!yBI!y=&+0!%wp$!yB,K!yB0!y=9+01Z!yBePp+01O!yEi!vZ$!y=1!y4R=]!$2y&Q>Y!y4Ac!y4,t!y4-!wg,!y4:p!y49!yl'!y4EJO2S?L!y4+x!y4,!$:r'!y4BK!y4I!y/&+01c!y41L!y40!y/9+01Y!y4e!~X$!xF$M!y7_!vU$!y/$!x~S5!$6H&Q>^!x~A[!x~,x!x~,!wY-!x~:c!x~9!y^'!x~EIO2S?M!x~+Y!x~-!$Ap+!x~@J!x~I!#UE,!x~1M!x~0!xy9+01X!x~e!xy%p+01Lp+01K!y%U!vP$Q5P!xp&>`!uh?!#P\-!#wy/]!uh0!uc9+01W!uhe!uc-p!~[$O!x7>!$D|,O3S?NQ!$;l/!sH$O3S?OQ!$;r/!s>+PQ!$;x&p!yn'QQ!$;~&p!$Lc'!$<%$S?RQ>q!s<&!$<&'S?SO2S?TO2S?UO2S?VO2Q2c!w1%O2Q?NeQ5PQ?OQ?Vfy!s1$PQ?Ufj!s1$QQ?Tfr!s1$RQ?Sf0Q5P!-f{$!uT%!&:S2!%#U1!sA1=?!%#^2!s$1!$w2,!/Q^2!t<%4HQ2?O4fVfUO4Q?Se!|Y'!s$C!$OD~!$ODHQ>`OGeO5i2[2STpB212!$Sm$Fi2\4FRhi!s4$\!s@1]3PAD!s3$]!s?1^3DIG!s3$^!s?1_3LOW!s3$_ODi2`3sfE!s5$`ODODi2a3sf!$Sl$aOD!s-~!s-,!tM%!,4{/n0112J01!,G6$f0!$V2%!sP%JOD!sx;!,;p~!,;pPd!-q?&p+01A!-TQ3!-TL;f!+kl%fdO2!-zD:!#3W%!-TK-e!#3M,4ei2b2LU!v1$bi2c3LZB!s3$ci2d4SSP!#6W$di2e4SSP!$EK$e!,7C$!,7A'10121!,@Y,Fi2f3VAA!s3$f!sSEg2BY!s2$g!sRC!s+$[!sL+1!sL>\!sLCi2h2WM!s2$h!sREi2MU!s2$i!sREj2MI!s2$j!sR=i2k2Hr!sL$k!s+$]!s+$^!s+$_i2l3MU!w4%li2m2F!sw%mi2n2_!,=i$ni2o3pad!s?$oi2p4dig!-GK$pi2q4j128!s4$qi2r3ahi!s3$ri2s3alo!s3$si2t4l10!,<0$ti2u3plp!s3$ui2v2pl!s2$vi2w2z!-kN$wi2x3s2!t6%xi2y3pf!-q<$yi2z1!uH%!%>h$Gi2{3x3!u<%{i2|3x3!vB%|i2}3x29!s3$}i2~3x!tz&~i303x27pB0130i313x!$em$31i323x!$at$32i333x24!s3$3i343x23!s3$4i353x2!zu$35i363x2!tP$36i373x!,H6$37i383x1!tC$38i393x1!tC%9i3:3x1!tC%:i3;3x1!tC%;i3<3x1!tC%<i3=3x1!tC%=i3>3x1!tC%>i3?3x1!tC%?i3@3x1!tC%@i3A2x!ul$3Ai3B2x!tN%Bi3C2x!tM%Ci3D2x!tL%Di3E2x!tK%Ei3F2!-f[$3Fg02T9!/lZ3!/o&~!/o&~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
