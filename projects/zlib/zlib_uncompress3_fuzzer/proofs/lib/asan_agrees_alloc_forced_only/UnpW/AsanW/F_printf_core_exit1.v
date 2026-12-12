(* reloc-zl14c e5ddd3afec323a4d9df237e2441d98bd *)
(* [comment removed for export] *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_exit1 () := KReplay.lz_vm "#$DiI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common7ctx_all!th=uni!th~!th=4finvC9!tEs3Lib5Frame5munchK!wYA2!v7=prod!z9/!sF81!t-B1!uXy4Step8rw_cells!x'~nW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!}Z>Z03!}5G1!zC~!zC:8lo!va%I!zGyCells4cell00K!t1~!t1%5!zK<3nat!#5Z-!sE71!{q25Logic3and00!xh<2le!xg@1!s`>t!yf=pow!s}@2!|ey3Mem7mem_inv!zK~!zK:1W!#5e~5wmono!|q~!|q;hi!#4T%!uS~3stk!y%}8bytes_at!t1u6C!vC$<F_fmt_fp_lib2zb!wm~nW9F_pop_arg7va_area!t=~nW:F_syscalls7got_ssp!#5a~!#5a$1C!#E+?7Z_to_bv!uo~!uo09ssp_guard!yYu4LibA5ExecF4evtF!~A~!~A:5POST!#@xy6MState2MS!#3F~3mkRK!#IsB2!~]|8PropExec7seg_rom!x2~!x2:9zb_length!#>E72eq!#LM=3nat00C!v_<!t#%!#7GyArr;u64s_!t4~!t4$4u64s!u[23Nat3mul!yS,5Lists7ListDef6Forall!yRw!~V-6acc_in!t2{StepF=rng_acc_litZ'!#CA<subK!yX;1!#N+<bool!#N+>!sF$1C4!tE&9micromega;ZifyClasses7rew_iff!tl<6of_na!#EO=mul!t2B5mkrelC!uY77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!z4+!t7C!sIA9is_nonneg!v-<>pow_po!sN'!~y84True!#JA=:pow!sf+!ul4:ZM!uw,!s_$!zw$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#Y4=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#93@!#65,!sG90!#8H~F<sf_evtF_stepK!#f+C!#HIAD!#HI%_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr06!sRHmsize04!sRA7Prelude4tree02!sSO1!#D\C1C!su:?!s<2>!t,$!sE+:fetch_word!#;TA2!t0Z8is_ecallI!w<M0C!v;ADecodeC:d!s-$_any!#Bfx8!zP$ast?sf_install_load!z3A6bv_addC!xPIsext!svA:bv_extract!#]>=N!xsM6BvBase@le_!#Vk$to!xq&!xQX>machine_result01!xYA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#5@v!ym4load8_direct!t=~Fast=sf_addr_ztobv!#E'78eq_trans!zPA;bv_unsigned!#Q^~!#Q^$9b_add!|6$!v?x4StepD!uF'_!#9%&!}y$!#HG6f_equa!#Hd86eq!#Hc6!#Ev'9add_assoc!x[~Fast6!x[$1!t4~Fast7sf_refl!#>Q~FAeff_fp!|9$_intro!#3>D3eff!#ufv!te-;sf_acc_convK!#Kr<1!sB83and01!yY85proj!#o1<3leb!#Q%<leb_le!yr~!yr,4!#A~M5!sRG;branch_cond02!#[#;4negb!#8_H6bv_eqb!v,~Fast8sf_cong!|{~!|{$<sf_!vA&pc!y6=eqb!#Iy'4Bool!s'$=negb_true!#Uh$!zR7no!#WS<7eqb_neq!s`89False_i!#Ko,!tH,>!tH$f!sH%!#X}>eqb_eq!ylN8!sRHaluop01!xs~!xs/TC!#4JC5alu64!#;~~!#;~$8alu_addi!xC=add_0_r!#>J;ind_r!tx~!tx&6v!tv%!#?[?9bv_!#?Y%!#HMDn!sKFnot!wsE2w!#n&~te6ret_pc!t2~te;!t2%_fold!#Ay}@!#Ap&lit_self!vW~te6w1_lit!#35M4!t^y!#r3$;stk_releas!#<my!#yh$:cells_size!#^{H!#A;{ExecF9evtF_done!#kN9x!$1a92ex!$=_~anW:StdioFile!#{X$!$9t~!$9t$!$@c8S_EXIT1".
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
  Hypothesis HA : (A + zlength fmt <= 835584)%Z.          (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis SEP_F : ((860216 <= Fp /\ Fp + 232 <= 887160) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6798208 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 855624 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6798200 _ |- _ => exact H end ]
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
    let st' := fresh "st" in intros [] st'; post_call asegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [asegs asegs] in *; fold asegs in *.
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
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit1 ()) [] "#/typ%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg002;S1;Q10Q11Q15!tU%<O1pB1!u6$=g002]S1>!si>3;S1?Q1<O1S1@Q!s%$g003[p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg005US1Ag0065p,2Fpp,1Bp,2BS!u5-!u'm!tyPf=OJg007lS1Bg009NS1Cg009nS1DQ1>Q1>O2S1Eg00:NS1F!s9%!t,&1qO4g00:nS1GQ1EO1O3S1H!tO$f>O3g00;NS1Ig00=2S1Jf?g00>ZS1Kp,1qg00?7S1L!{+5?US1M!yX&O1S1N!s/'OO1S1PO2S1Qg00@:!uD&!w2,f=f<f;f:f9f8f7f6f5O<O4Q1IQ1Jf@Q!tG%Q!tB0M!s21!|L&RO1S1SO1S1T!tK%!s=%UO2S1VQ!v@$B5S1Wg00CXS1Xg00E;S1YQ!s%gg00EZS1Z!tH,!tN'[!s95\!s95]f5O2Q1GQ1WO1O3!uw+A!uw8!un%M!v$'!uw&^O1S1_O1S1`!t%/aO2S1bQ1CQ1WQ1X!uSV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,]!|E5c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s95m!s93!s$cS1n!sKE!s$~!s$vS1o!#5q2g00F9S1pg00FTS1qg00G0S1rfAO2g00GNS1sfAg00GjS1tg00HGS1u!#6$-vQ1uQ!#B9$wO2S1xO2O2Q!sx$HeS1yQ1JfC!s8$Q1Bg00JG!#>A21q!#<>%2APO6S1z!#<0$CO3!sm%L;S1{Q1J!s=/!#7y%C!#7y@!tq&|O1S1}O1S1~O1S20O1S21O1S22O2S23g00M]!#?p%!#?ll!#?b%O>S24O4!u@%OXS25!u-$!uh$Q1Q!s@'Q8S26!s@&1Ag00R[S27!#@C$O1!sL'TDS28!sc$!#@O+!v,0g00V3S29!#:@$g00WcS2:g00YFS2;Q19g00YlS2<O2O1!xv,S2=!#;l'CQ2<!#;#%2:!u=,!sT0>O4O2!s$/g00[^S2?!wl$3RNGg00]@S2@!#Ev~!#Ev@fCOFg00_8S2Ag00`XS2Bf_Q!u|$Q1QO2S2C!tc,f^f]f\f[fZfYfXfWfVfUfTfSfRfQ!sZ%fCO2fPfOfNfMfLfKfJfIfHfGfFfEOOp,1F!t&'u!#?A6M!s;=TO1S2D!}_02E!s3/F!s3+2S2G!uh%g00b8S2HQ1:O1S2IfDg00bZS2JQ1JO1O7O4f5Q!}5%E!}5'Q!|j'F!yL&!|e,F!y^/FQ23Q!zu&Q!zp%F!zp0Q!zk%Fp,1AQ!zf2Q28!sT$!za9FQ29Q!z,-FQ2<Q!yg5!t~2G!t~4G!s{/G!t~5G!t~7G!t~;G!t~<G!t~2G!t~7Q!{`-Q!{[~!{[EGOFQ2AQ2BfcQ!{F0bfaf`f_!{N7!{F&GO2!{X'!{N3!{F'!z:&Q2IfHQ!z$/0!ws/I!ws4J!vp/J!ws5J!ws7J!ws;J!ws<J!ws2J!ws8!tj1K!sg/K!tj5K!tj7K!tj;K!tj<K!tj2K!tj5!y]~!y]RK!y]+g!y]1ffefdfc!ye7!y]&KO2!#6?2!ye'!y]6L!y]3!w_,M!v\/N!w_5N!w_7N!w_;N!w_<N!w_2N!w_6!sS+O!tV5O!tV7O!tV;O!tV<O!tV2O!tV3!y5~!y5RO!y5+k!y51jfifhfg!y=7!y5&OO2!#<V:!y56P!y53!v8$Q!wK5R!wK7R!wK;R!wK<R!wK2R!wK4!tA+S!tA7S!tA;S!tA<S!tA2S!tA1!xd~!xdRS!xd+o!xd1nfmflfk!xl7!xd&SO2!#9t:!xd6T!xd2!w6%U!w67V!w6;V!w6<V!w62V!w62!t&+W!t&;W!t&<W!t&2W!t&/!x8~!x8RW!x8+s!x81rfqfpfo!x@7!x8&WO2!#8O:!x86X!x83!vw$Y!vw;Z!vw<Z!vw2Z!vw0!sd%[!sd<[!sd2[!sd,!w[~!w[R[!w[+w!w[1vfuftfs!wc7!w[&[O2!#6u:!w[6\!w[38f]!vY<^!vY2^!vY-!sK+_!sK2_!sK'!v|~!v|R_!v|+{!v|1zfyfxfw!w+7!v|&_O2!#55:!v|6`!#:Q7a!v@2b!v@'g00dD!{o'g00f@S2Kg00fZS2Lg00g9S2MQ1<!|=/2S2NQ2MQ1>!s9&2S2OO3S2Pg00gY!x5+1Q2KQ2L!sQ$<g00i?!sA,O2S2Qg00j^Q1[!sH$:!sC+2S2RO2S2SO3S2Tg00k5S2UQ1DQ1:Q2LO2S2Vg00kVS2W!xJ%O1Q1F!sD%!#Rd&!#Z612!#R&%XO1S2YO2S2ZO2S2[Q1[O4S2\Q1GQ2VO1S2]g00m:S2^!#uF&2log00neS2_!#[s'O2S2`Q2ZQ1[Q1uQ15O1S2ap,6RG_stkg00oBS2bQ1>Q2aO2S2cQ2bg00o\S2dg010<S2eO2S2fg010\S2gQ2TQ2KQ1>g011CS2hQ2QO1S2ig011cS2jQ2aQ2hQ2RO1S2kO2S2lO3S2mg012@S2nQ2L!t=$KQ2LO1!sQ$KQ1>O1!v3$Lg012e!s9%Q2hf1!sI$f0O1O3!sZ%f1f0O3g013B!s1$2O3i201ypB0120i211x!s1$1S2oQ2QQ2iQ!uW&iO2Q2SQ2lg013e!t=%!t\&!s%$g014K!t_$!s%%jg014k!xf$aQ2cQ2RQ2k!ss'kO2OBO<S2pf0O4Q2mQ2gQ2P!u0+Q2NO1S2q!s1$OO1S2rO3S2sQ!ux@oQ2NQ2q!t3'qO2Q2OQ2r!s7'rO2O<S2tf2O4Q2sg015NS2u!t;&vQ1qQ1r!s^$S2wQ2u!wc&x!s?'iO2S2y!s?$!tb$z!s?'rO2S2{!s?$!x#$|!s?'!x0$}g0163S2~Q!#cN%MQ!#rO$S30O2S31Q1sQ1rQ1vO2S32!sb&30O2!s?'tQ1v!s7$S33O2!#~&$!#~0%34!sV&!sd%5g016[S36g0177S37!s`%f1O3pB0000i222Ha!xR$2S38Q35Q36!tA'!t'/!sF$9Q!u+&wO2S3:Q!tl+1w!tl,x!ta3;!s|&!tL%1w!tL,!tF'<!tF0!sh0!sF$=!ym'Gg017[S3>O1Q1?Q3>O1g018G!z/%8eS3?Q1>f2O2f1g019C!xy$O4S3@g019aS3A!s8$g01:?S3Bg01:cS3C!s;';NS3DQ1AQ1Ag01;mS3Eg01<MS3FQ!sL&Q!sG'Q!sB$=1S3!tM&=\S3H!tu$3O2S3Ig01>?S3Jg01>fS3!{2$!sG&!#iA%2S3Lg01?IS3M!s>$u!#gx0!#`I'!s2+^O1S3NO1S3OO1S3P!#`P-!yZ%QO2!#k'$1?lS3RO7S3SQ2HQ1A!uX$@LS3T!uB7Q!uY9Q!uT$Q3IQ!u?$A0S3U!s7$LQ!u&%2YO2O3S3VO4Q3RO7!snB!sc%V!sc'aO2S3WO3Q3J!sB'IQ!vI&LQ3IO3O3S3X!t&&O7O8g01AS!t0,EO2S3Yg01B5f0f2Q2f!~j$dg01Bgf0f2O2Q2eO3dg01CS!w'$rf1O3O4S3Zi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zu$6i274__x2!s4$7!z`'qf0Q2_f1Q!wO$2S3[Q1pQ1qf1Q1Kf2!vM$S3\O!|H%KQ3\!u{$Q1Kf1Q2_f2f1!s^%]O2!{m06!s+$7f0!#n{-LOO3S3^i287__arith!tx$8i298__sat129!s8$9i2:!s8&30!s8$:i2;!s8'1!s8$;i2<!s8'2!s8$<i2=5cstr!s5%=i2>!s5$!sV%>i2?!s5$!sw%?i2@4cstr!s4$@i2A4LZB!sB%Ai2B3LU!s3%BO:g01D2Q2VQ!#=c+O2S3_O6g01DSS3`!sC1Q1C!s7$\Q2]O3O3g01E4S3a!#Co~!#CoMeOFQ2Bp+01B!#Co/p+01Ap+01@f~f}f|f{!#D%2!#Cu%eO2S3b!#Ly:!#Cx5f!#Cx&g01F^S3cQ11Q17O1S3d!#9K&M!#3S<!s++M!#3k62Q2DO1S3!#|f,S3!#|`43!#|`43hg01GAS3iQ3dQ3h!~y%jg01H4S3kg01H`S3lQ2eQ!u%&^O1S3mQ1uQ!#5,$nQ3iQ!s7&gO1!sg%oQ3c!s;$v!sD-f!sD%!so'SO1S3p!s@$eO1S3q!sQ$pQ3q!sj%rO5S3s!v:$4O1S3tQ2Ag01ILS3uQ1:Q!s+@g01J9!#o]$3vg01JfS3wQ1:fgO2Q3vO4Q!s5%vO2S3x!s8/~O2S3y!sr'v!s<&o!s]&S3z!sP'!yL$O2S3{!tM1!sY&Q3b!t91zO2S3|!t#3k!t#+}O4!t%++01BO2S3~!uV7!sa't!sa'40!s8&|O2S41!sN3m!sN+2!t//AO2S43!t%9q!sY+!u4'xO2S45!sN3i!sN+6O4S47O4S48O4Q2I!we=!sb'u!sb+9!s8&}O2S4!sN4n!sN+;O4S4<!wD+tpO2S4=!t+9r!s\+>!s8&yO2S4?!sN3j!sN+@O4S4A!v@'Q2CO2S4B!u8?s!sb+C!s['!#x'C!s/2M!sJ4SO1S4DO1S4E!}d3!s$7S4FO2S4GO2S4H!to3l!to+I!xh/@O2S4J!uJ9p!sY+K!s8&wO2S4L!sN3h!sN+MO4!s$%p!#z}6MQ!#z8/4N!#5i5O7S4OQ2bQ!$FX$3dO1S4PO1S4QQ3wQ4PQ3jO2S4RO2Q2KQ4Qg01KHS4SQ1JQ2GO2Q4RO3dQ2b!#?-$LJS4TO2S4U!#?A'LjS4VQ3jO1Q4T!sR&1;Q1Dg01MjS4W!$Bb$4XO1S4Y!tD$XQ1FQ!s?$Q3sQ3tO4O2S4Z!tR&Yg01NVS4[!s{&Z!#@@$OGS4\!te$!uQ%ffg01Q6S4]Q19Q2Cg01Q[S4^Q3pQ19Q3rO3O3S4_Q1[Q1@g01RFQ19g01Ro!s-%SMf0O1O4i2C2bspB012CS4`Q4G!#5<$TMS4a!u>%UUS4bQ1=O2S4c!u3$bQ1=g01V>S4dg01VgS4eQ3m!x7$of0!}Z=!s+$4MQ4L!#4p$4JQ4KO4Q!#5B:!#;[$fO2!#5I0{O2S4fQ4I!#510!|h$g!t4'<Q3~Q4AO4O4S4h!#3AB!#7R$S4iQ3yQ3zO4S4jQ!~c+4CQ3|Q3}O4S4kO4S4lQ4BQ48!z_$5!z_$!wP&G!zh&3tO2S4mO3!zV+O5S4nfgO4O!#DX$1Q4ag01WWS4oQ4OO2S4pg01X^S4qQ1JffQ1Q!$/2'fd!#A2$!s3%c!s3/b!s3/a!s3/`!s3-!|O-!#>27!s2n!s%z|O1S4rO1S4sO1S4t!#4l>!s$?S4u!sKE!s$@2O1S4v!vy:!s%P!vRL!u&iw!$5r,3nl!yC/!$RN%!yG3!$:v$!sc$x!yb=!#De1!s25M!#BJ$4yO1S4zO1S4{!txA|!{+,_!tc/4GO1S4}!tY7!z}d4EO1S4~!tg<!s$72O1S50!t{,^!}6/]!s3+1XQ1]f\!$@M/!s$BQ1kQ4GQ4_fV!#9K&WO1Q3wQ1WQ4}O2O2g01ZMS51Q4_Q2ZQ1KQ1QQ2hQ1kO1S5!sG%\:S53Q1:!sJ$!#dK%Q1QQ3qO2S54O2S55Q2[Q!sK4g01\XS56!#9V$O2S57!#Gi$2Q55g01]BS58Q2CQ3pQ3rO3g01^nS59!t''O6g01`^S5:Q!$[|$!t#$O1S5;Q54!#ey'KQ1P!s~&S5<g01a;S5=Q1>Q5<Q54g01aWS5>!sS%!sP$3O4O6O6S5?g01b:S5@!sC$2YQ1PQ1!#b%'YO2O5O5O:g01c`S5AQ4pO1O;g01eGS5B!#Pc/9Q4_!#;>$g6S5CQ4nO1i2D1vpB012Dg01g^S5D!#Pq%4_Q2[Q1[Q5?f0O6!s_%iGS5E!sU%S5FO6Q2U!#Qq2!#hs&4G!#hG$5GQ2]Q!#h:&!#[;9!s%/8O1O1S5HO1S5I!z@%S5J!zM,S5K!slF!s%+!#3c'!{ZFS5LQ4F!#f5$!#i`$imgQ2cQ2fg01icS5MQ1qQ5KQ4FO2S5N!#W}%4F!#Zz$5OQ1KQ5KQ5LO2S5PO2S5Qg01j>S5R!#B,'jYS5S!sk'Q2eO3S5TQ5N!#XM$Q5NQ5T!s2%g01k6S5U!sS,fQ5TdO4Q!su'Q5SQ5OQ5P!sp+VQ5Q!sp'QQ5V!s2'U!sN,fQ5VdO4O4O:Q3_O6Q!#W#9!x%$!}]$!#Vz~!#VzOfOF!#@<&!#@|,!#@8$!#B]/0Q4HQ42O4Q43Q47!#H3,!#Gl-g!#EA&Q3cQ!#VJR3O!yT3W!yg5XQ!#Ut$5XO2O3S5YQ3kQ!#Uj'3mQ!#UZ-!sg$!sM$Z!sD33n!#UU&3pQ1r!#UE%1r!sU%[O5S5\Q3tQ2A!v>K!#Op%!$J]&2S5]!vO9!#NV5!v612EO1S5^O1S5_O1S5`O1S5aO1S5b!v%+2S5c!w>6O7S5dQ2bQ!#Kt'5YO2S5e!#Kt&Q!#Ko$4NO2Q5eO3dQ!#K_&Q4VQ5Y!#KZ-!#KB4!v2$O4O2S5f!#KB&Q4[!s^%5f!su$!#K8/g!#Fa%4GQ!#K-'5[O3S5gO3S5hQ1[Q4`!vT+!vi$aQ!#JP,Q4dQ!#JF'5Z!#JFD6Q45!#JF%3Q44O4S5i!#JIAg!#JI'S5jQ41!w}$!#JB-DO2S5k!t0'jQ4gQ4kO4S5lO4S5m!#JEA!#K~%S5n!#L%&S5o!#JE,0Q!#K]%S5pO4S5q!ys49!}3$;O4!#Kd+!#Ja14NQ!#JV25rfh!#JV/Q4oQ5dO2S5sQ!#JL$gQ4FQ2>Q1Z!wH,5hf4!#>z4!$Rw/!#<f$tQ51Q5hQ4F!#7Y&hQ1ZO1O2!#>V%5h!#>{+!#>Q$4GO2!|r%2!sA,4F!s9'58Q4GQ3p!y8$Q59!sA+6S5ug01kV!s8$Z!#=D%!}c%O5O:Q5AQ5sO1O;Q!#=:35h!tZ$CQ5rO!#kB$DQ!#=''5h!#<F$Q5uf0O6Q!#<rA!u&%23O2S5v!#<}%w!#<}-!$7W$2`Q23!#;<-stk!#;<$Q!#}L%mQ2p!#y/$!#zK'sQ2tf4O4!s0$vQ2wQ2xQ2yQ2zQ2{Q2|Q2}Q31Q34Q38Q39Q3:Q3;Q3<Q!#u6,Q!#u1-Q3@Q!#t_%Q3B!#pd8!#r:'Q!#r5[Q!#r02!y3$xO3S5y!#q/%S5z!#r6F5yQ!#r''!#qj-Q3YQ3Z!#pt$!#ph$!#p_$!#pW$!#pO/!#p>3!t[${O2S5!#|5$KQ5{!#pA$!#p1:Q3^!#ol$!#o`$!#oT$!#oH$!#o<$!#o3$!#o&$!#ny$!#nq$!#ni$!#nb&!#>G@w!#>G~!#>GWgOFS5}!#3w%!#5%-!#4=75]!#4=1S5~!#:|%!#:5-h!#>MJM!#>M51!#>e-2!sY:RO1S60O1S6!#>b+62!#>o,63O!#?&264!s955!#?=%65O2O3S66!#?=21uQ1_O1S67!#?E+!so$!sU$8!#my5!tH$!#?J,uQ62O1S69!#?R%69!sb%:O5S6;!#?R/!s+/!#:\-5jQ!#?;%O4Q5kQ5l!#iU$5~O4S6<!#cz9!#>t+S6=O2S6>!wh6O7S6?!#>w/66O2S6@!#>w15cO2Q6@!#>w266!#>w@!uW$O4O2S6A!#>w-!s^$6A!#>w4h!#^Z&C!#>w+6:O3O3S6B!#>tP68!#>tD@Q4?!#ac%~Q4>O4S6C!#>tAh!#>t+6DQ4:!{x$!#>t-EO2S6E!x%'o!ww$pO4S6F!#nSC!#@Q%S6G!#@T&!#>n,9!#@1,!}Q3iQ5]Q3zO4!#@2&O4S6H!#>k15c!#>k36Ifi!#>k36?O2S6J!#>k%hQ23!#[@,!#>L'!s:-4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#YrFS6K!#Ay/6BfFQ!#AV$6B!vT$!$_L$!#AV16B!#YS/69O2S6LO2S6MQ5v!sK657!#3;$2Q6MQ!#Y>'6:!#Ac$!si&O6Q!#Y4'5;Q6L!#Y+0!sg%S6NQ!#Y#$6NQ6LQ!#Xz+69!#Xz'6OQ!#Xu&2Q22!#BW+22!#Xu&Q5AQ6J!#BW86B!tQ$CQ6I!#BW46BQ5vQ1[Q6O!#BW+!#;S-5}Q!#5#%!#4]7!#9G<!#927!sG2!s+-4{O1S6!$4x,S6Q!#8m2!s$3S6R!#8}&R!#7j$Sg01m<g01mh!#Q=5!sx$!#8X&mQ!#99/P!$#n/!#:i$T!uN$NO1S6UQ3iQ6TQ6U!t7%VO4S6W!#8{%!#8@&d!#\;$nZS6Xg01o8Q19!zL+!}`,3O1S6Y!#Q56!vF-5^!uZ'!%3T,S6[O2S6\!sb95aO1S6!%&>'S6^O2S6_n010!s#$20000S6`!#9l7!#9i0SO2S6a!#9i16>O2Q6a!#9i3S!#9iAW!#9i'b!#9i/SO1Q6b!#uy$oeQ!#93%o!#<m8!#8U-6D!#A/&O4Q6EQ!#7o&6H!#A2$f0!uY,i!$M',!#6T$0!wo%Q6Y!#7,%6>Q4^Q6T!s2$VO3O3!s?-mO3!v_-101Q6`g021MQ6YQ6=Q6[Q6^Q3t!y3$!#fk$>Q6[O2!s1'^O2O9O4Q5EQ6YQ2!#z/%f0!v%%2dQ6Yf0O3S6c!s3$c!$Qo~!$QoPk!$Qo$!#;e;!#;0$2Q41!#=H$6EQ49!#x^Ck!#x^+5]Q44!#=B0HO2S6d!t<7vQ3|!#<{%eQ4gQ4C!s^/GO2S6f!sR&5n!#xV&!t'$!#=yAf!s|&gQ5kQ40!#=y-6G!#V$'6h!#=|4!sj,!#@B$S6i!uJ$>!th/FO2S6j!vL'i!#@/+!#\v+dQ1:f1Q6\Q!}d3!{-,l!$U3-i2E2KcpB112Ef1!y^+Q2eO3!#dq+6Xg0239S6k!#UM$!#^R-6lQ6lO2S6mO1S6n!#e:$6o!s`'m!~/$S6p!#e<%6pQ6o!#f:&23VQ6mO1f0O4Q6p!#RT&p!sc'k!$PS$S6q!sl$g0247S6rQ2KQ1>f2f1O3S6s!%J}'6tQ!sC+1!{q%uO!uK+k!$AB$S6v!ta&w!ta'w!s],3f2O3S6x!sz'g024P!tT%f1n20!vr'1!vs$!$K9&!s+%1!u6&6t!vn$!#Q:$1f0Q!vA$!t{%y!t9+!s<%O3S6zO1g0251!}f~!}fRmOFS6{!}iE3z!|,$!}i$fQ5n!}iDmO2S6|O2S6}!}o,C!}o1JO2S6!$9P9!#3#%S70!#3&+!s^'IO2S7!$9T&6i!#ac'72O!s,$3!}uC:!t&&4Q6jQ4iO4S75!}x-e!#Jg'76O4S77!}{36g!uE$!{2$dQ6h!}O%S78!#A'$\!}9,n!$cD2!#8/$lO2O1O!$GB$Ei2F1H!s1$F!s7%!yz$E!}Y,4T!}Y0n!{<%79!}0,!}A$7:!{M&7:Q79!{<+5P!}0,7:!}04q!~`%6s!|i&7;Q6u!sC'v!t$&<!t$'<Q6x!t$+62!|>?i2G1m!uA$Gi2H1n!s1$!$Q{$>Q7;!|B$G!s+$HQ6yQ6z!#Dr/6{Q!vm'_!vm6!#Dr9!#DZ:!s;-4yO1S7=!#@~%7>!#A`,7?O!#D\27@!#D\%7@O2O3S7Ag026RS7Bg027>S7C!#Db5!sn$!#Db+1uQ7=O1S7D!sI&7D!sD$5[O4S7E!#V</!zz/!z686}!z64!#V99!#C\+O2S7F!zR8!#CH/7AO2S7G!#CH2_O2Q7G!#CH27A!#CH@!uN$O4O2S7H!#CH-!s^$7HO3dg027jS7IQ!%[X$!#CN=!s+/4KQ4J!#47%dQ6G!#47CnO2O2S7J!#44+0!}c%K!#3W+KO2S7!$?@&75Q6~Q!~X%MO4S7N!$8YB!#5o$S7O!#5r&S7P!#3U,g!#?a&S7QO4S7R!xE37!$G]&0O2S7S!#5D$71Q!#4~$!xO&!x0/o!#Ew-i2I1t!|k$Ig029RS7TQ7CQ6|Q5gO3S7U!s1$3!t7$U!#QG'fmQ1rO2S7VO2S7W!sJ8!#lh%6|!#lh+7Wg02::S7XQ6|!#l],!su&!#Qw17Vfmg02;eS7YfmO1O6O6O5Q5E!#knC!$kW,5O1S7ZO2S7[O2S7\!#l&$7]!#l&77[!#l&D9!#l&4;!#l&~!#l&~!#l&+7Z!#4O$^O!$_4L7^!#k|s!wp%_!$]<'7_!#ky~!#kyH!yB$!#ky~!#kyTn!$'B'!#3e-!~y87J!~o2S7`!~r?!#kvE!s52!#kv@!sG%6O1S7a!#;^+b!#;k-!%YC47!%YC47e!#<9&e!zh%f!#kn63O1!#<7,d!#kk%7g!#kk5!tE$!#kk/7bO1S7h!#kk%7!$\3$7iO5S7j!#kk5!#8Q',2raO2S7kQ7M!#Oc$!w%+!#Y+5!#Y/$`O1S7lO1S7!%Z'+2S7n!#7L7S7o!#<Y0fO2S7p!#<Y17FO2Q7p!#<Y3f!#<YAj!#<Y'q!#<Y/fO1Q7q!#kf4o!#kf57iO3O3S7r!#kf&2raQ!#kb@7g!#kbD4Q43!#<h$71Q6i!#=DCo!#=D$s!#=D+9!{Y%t!#=D+LO2S7u!x2'PQ7LQ!#<G$v!#TgD!#>E$S7w!#>|&S7x!#=A+70!#T~&S7y!#Tj474Q7sQ4iO4!#>`+zO4S7{!#kk17F!#kk37|fp!#kk37oO2S7}!#kk%oQ23Q6KQ1l!wD%7rfM!$'T82ra!$'P$Q51Q7rQ7[!#hu,l!#hu,7r!#hu/7hO2S7~O2S80Q7\!sK657!|E%2Q80!#hu+7i!#hu'!sD$!#=|1~!#hu0!sg%S81!#hu%81Q7~!#hu,7h!#hu'82!#hu&7ZQ22Q1l!#M8%7Z!#hu-7}!#hu87r!tQ$CQ7|!#hu47rQ7\Q1[Q82!$+NL!#?^,6O1S83O2S84O2S85!#?^$86!#?^784!#?^D:!#?^4<!#?^~!#?^~!#?^+83O2O3S87!#?^M87!#?^s!wp%8!#?^'88!#?^~!#?^H!yB$!#?^~!#?^To!#?^'!#5%%tQ7kQ7vO4S89Q2IQ7{!#?B&!#:h,p!#?BJ!#>s-!#?BF2Q!#?:,8:!#>l,8;O!#?#28<!s95=!#?:%8=!zD%>!#?:22a!#>o+!sg$!sM$?!#?55!t@$!#?5/8:O1S8!#UX$pQ8!#UX$8AO5S8B!#?5/!vY%!#9h47w!#?G&3s0eO2S8C!#Qi$4=Q!#9W&7z!#Tr=!#?B/8D!wX6O7S8E!#?B/8>O2S8F!#?B2nO2Q8F!#?B28>!#?B@!u_$O4O2S8G!#?B-!s^$8G!#?B4p!#?B58AO3O3S8H!#?B&3s0!#qr'!#?C98?!#?CD>Q3~!#Ua%~Q6e!#?CCp!#:6$I!#?C+iO4O4S8JQ7!$Ch&7xQ7u!wc$O4S8K!#?6B!#@k$S8L!#@n&S8M!#?6,!#oG'S8N!#?65OQ8I!#d{$!#@R&8OO!$Ce27n!#?338Pfq!#?338EO2S8Q!#?3%p!#?3&k!w5&8HfN!#?48!$%s$!#?5&8HQ84!#?5%52!#?0'8H!#?0/8@O2S8RO2S8SQ85!sK657!|@%2Q8S!#?0+8A!#?0'!sD$!#?008R!#?00!sg%S8T!#?0&TQ8R!#?0,8@!#?0+U!#?0&83Q22!$Zv+83!#?0-8Q!#?088H!tQ$CQ8P!#?048HQ85Q1[Q8U!#?0WTO1S8VO2S8WO2S8X!#?0%Y!#?08W!#?0D;!#?04=!#?0~!#?0~!#?0,V!#6_$Z!#?0NZ!#?0t!wp$[!#?0+[!#?0~!#?0IY!#?0~!#?0Wp!#?0'!#5|:8LQ8C!#O[$4=Q!#5W&8OO4S8\!#;9%!#:r-q!#WhS!#?LIMQ17!#>q+!&2',S8^O!#?93_!s95`!#?L&`!z`%a!#W`54yO!#W`,!sl$!sR$b!#?Q6^!#?Q3]O1S8c!#?Q&c!sb%dO5S8e!#W`5!#:P-!#9B%!#?Q,1eO2S8f!#?Q$!#:l'Q2IQ!w>+!#W}5MQ7lO1S8!%6Z+2S8h!we6O7S8i!#?Y0aO2S8j!#?Y18DO2Q8j!#?Y3a!#?YAe!#?Y'k!#?Y/aO1Q8k!#?Y4q!#?Y6d!#?Y$l!#?Y+1!#?YCb!#?YDCQ4g!#Wv%LQ6g!#?YC!$nf$8m!#?Y'5n!#?@$n!x/,8M!#X&+MO2S8o!|;$!%4+D!#A3$S8p!|v$e!$,\-7O!#zy'8qO4S8r!#?c3wQ8m!y92S8s!#?c18D!#?c4tfr!#?c4iO2S8u!#?c%q!#?c&j!w?&8lfO!#?c:1!#?c-lQ8W!#Wr,j!#Wr,8l!#?h0cO2S8vO2S8wQ8X!sK657!|W%2Q8w!#?h,d!#?h+c!#?h4v!#?h1!sg$S8x!#?h&xQ8v!#?h-c!#?h+y!#?h'VQ22Q1j!#?h&V!#?h/u!#?h9lQ!#?h%t!#?h5lQ8XQ1[Q8y!#?hW7O1S8zO2S8{O2S8|!#?h%}!#?h8{!#?hD<!#?h4>!#?h~!#?h~!#?h,z!#6v$~!#?hN~!#?htzO2S90!#?h'90!#?h~!#?hI}!#?h~!#?hWq!#Wr1!#6R-!s8&LQ8f!#?h$!#6S'S91Q2IQ8s!#?h&!#;%,r!#X6M!#?Y-!#?h0!$|O$S92!#?/39!$]#494!#?B%94!z:$95!#?B6z!#?B-9!$\K%S96!#?B5!tE$!#?B/5IO1S9!$K?$pQ97!sb%8O5S99!#?B/!v8%!vY&rQ!%Db?!xG%!$XS&9:!#9C4!#W{;!#?H/9;!wE6O7S9<!#?H/95O2S9=!#?H2hO2Q9=!#?H295!#?H@!um$O4O2S9>!#?H-!s^$9>!#?H4r!#?H598O3O3S9?!#?H+2!#?HB96!#?HD0Q5k!#?H%uQ70O4S9@!#?KArO2O2S9A!#?K'6GO4O4!{t4p!{t$e!$;Q-NO2S9BQ8qO4S9CO4S9D!#XAB!#A6$S9EQ8C!#A9$!#?\+w!$/$'9FO4S9G!y[38LQ9A!}H2!#?Y2h!#?Y39Hfs!#?Y39<O2S9I!#?Y%r!#?Y&i!wP&9?fP!#?Y:2!#?Y,9?Q8{!#?Y,i!#?Y,9?!#?Y/97O2S9JO2S9KQ8|!sK657!|n%2Q9K!#?Y+98!#?Y'!sD$!#?Y09J!#?Y0!sg%S9L!#?Y%9LQ9J!#?Y,97!#?Y'9M!#?Y'zQ22Q1!%p3&8z!#?Y-9I!#?Y89?!tQ$CQ9H!#?Y49?Q8|Q1[Q9M!#?YV3PO1S9!yu$OO2S9P!#?Y$9Q!#?Y79O!#?YD=!#?Y4?!#?Y~!#?Y~!#?Y+9N!#75$R!#?YM9R!#?Ys!wp%S!#?Y+S!#?Y~!#?YH!yB$!#?Y~!#?YTr!#?Y'!#5~-!#5=49:!#5=4S9T!#;Y%!#;:-s!#XCM!#?Y<!sS32Q!%Ku&S9U!#?T-V!#?g4!%6#49!%6#&9!%6#$9!%6#3!$Ea'1uQ9!%6#&9Z!#?u6V!#?u29UO1S9[!#?u&[!sb%\O5S9]!$u`;!#;J<!xW%!#?o'^!#;F09C!#SM$!wB+!#XG5!#C>'_O1S9!s'$`O1S9!#tH'O2S9b!wy6O7S9c!#@50YO2S9d!#@519;O2Q9d!#@53!%6/A!v,$!#@5$e!#@5/YO1Q9e!#@54s!#@56\!#@5$f!#@5+3!#@5C!%6%E9Q6E!#?V$8oQ7!{E$g!#@5As!#:v$h!#@5+i!#@569EQ8f!#YR%!#@5&OO2S9iQ!#?;$j!#XhC!#Ax%S9kQ8C!#A{%l!#@5+8L!$1t'9m!#qM49:Q9h!#A^$!#AQ'nO4S9o!#@819;!#@84pft!#@84cO2S9q!#@8%s!#@8&h!wS&9ffQ!#@8:3!#@8-fQ9O!#@8,h!#@8-f!#@80[O2S9rO2S9sQ9P!sK657!}1%2Q9s!#@8,\!#@8+[!#@84r!#@81!sg$S9t!#@8&tQ9r!#@8-[!#@8+u!#@8&9NQ22Q1h!#@8%9N!#@8/q!#@89fQ!#@8%p!#@85fQ9PQ1[Q9u!#@8V2DO1S9vO2S9wO2S9x!#@8%y!#@88w!#@8D>!#@84@!#@8~!#@8~!#@8,v!#7P$z!#@8Nz!#@8t!wp${!#@8+!%7:~!%7:I!yB$!#@8~!#@8Ts!#Xk1!#51%!#7J,!#;q%!#7&'9jO4S9|Q2IQ9o!#@8&!#;=,t!$1{P!#qR-!$1{B4s!#?b+}!#?o-!%U~3S:0!s95!#Xj$dQ:!#?n$:2!#Y953OO!#Y9,!sl$!sR$3!#@B6~!#@B3}O1S:!#ZI$pQ:!#ZI$:5O5S:6!#Y90|!#:92!#9o-!#:?'!#@H'4!#@H':7!#:3&!#:0$9n!#Y9=!#@&/:8!wk6O7S:9!#@&/:2O2S::!#@&2bO2Q::!#@&2:2!#@&@!um$O4O2S:;!#@&-!s^$:;!#@&4t!#@&5:5O3O3S:<!#@&+4!#@&B:3!#@&DiQ6j!#?K$9BQ7O!#q[-!{[&eO4O4S:=!#?b3kQ8f!#>o$:>!#?e+PO2S:?Q9m!s]%@!#?eA!#AP%S:AQ8C!#AS$:B!#?e,p!$2K':C!#?e7!#Al-tO2O2!#AE$!#A8&:D!#Y'39b!#?q3:Efu!#?q3:9O2S:F!#?q%t!#?q&g!wB&:<fR!#?q:4!#?q,:<Q9w!#?q,g!#?q,:<!#?q/:!y;$GO2S:HQ9x!sK657!|`%2Q:H!#?q+:5!#?q'!sD$!#?q0:G!#?q0!sg%S:I!#?q%:IQ:G!#?q,:4!#?q':J!#?q'vQ22Q1g!#?q&v!#?q-:F!#?q8:<!tQ$CQ:E!#?q4:<Q9xQ1[Q:J!#?qW0O1S:KO2S:LO2S:M!#?q$:N!#?q7:L!#?qD?!#?q4A!#?q~!#?q~!#?q+:K!#7#$O!#?qM:O!#?qs!wp%P!#?q':P!#?q~!#?qH!yB$!#?q~!#?qTt!#?q'!#684!#5n-:7!#5n&!#5k$:DO4S:Q!#;K%!#;+-u!$2HP!#?qL!s;$4rO1S:R!#?F+S!#?S-TO!#?f3U!s95V!#?y&!$:2$:W!$c26MQ3NO1!#?~/U!#?~&X!#?~5!tJ$!#?~/:SO1S:Y!#?~&!&L?$:ZO5S:[!#YB5!#;7-:>Q:?!#:X2!#?~'5!#?~+\!#?~+!#T#$!wY+!#YB5MQ9`O1S:!$y2-:^!x$6O7S:_!#@-0WO2S:`!#@-1:8O2Q:`!#@-3W!#@-A[!#@-'a!#@-/WO1Q:a!#@-4u!#@-6Z!#@-$b!#@-+5!#@-CX!#@-C5nQ6!%7g$Q9iQ7w!#@-5g!#?O$c!#@-2:AQ8f!#?8%d!#@-+QO2S:eQ:CO!$2TD!#AQ%S:fQ8C!#AT$!}8/!$Lx%O4S:g!#@$AuO2O2!#Ac%hQ!#AV,i!#@'1:8!#@'4jfv!#@'4_O2S:k!#@'%u!#@'&f!w?&:bfS!#@':5!#@'-bQ:L!#@',f!#@'-b!#@'0YO2S:lO2S:mQ:M!sK657!|e%2Q:m!#@',Z!#@'+Y!#@'4l!#@'1!sg$S:n!#@'&nQ:l!#@'-Y!#@'+o!#@'&:KQ22Q1f!#@'%:K!#@'/k!#@'9bQ!#@'%j!#@'5bQ:MQ1[Q:o!$2cW8O1S:pO2S:qO2S:r!#@'%s!#@'8q!#@'D@!#@'4B!#@'~!#@'~!#@',p!#7+$t!#@'Nt!#@'t!wp$u!#@'+u!#@'~!#@'Is!#@'~!#@'Wu!#Xv1!#6r-:dQ:e!s2'\!#@'+O4S:vQ2IQ:i!#@'&!#;%,v!$2cP!#XvN!#?{-w!#?U-xO!#?h3y!s95z!#?{&!$:E$:{!#?{62!%hz$:|!#?~/y!#?~&}!#?~6x!#?~3wO1S:~!#?~&~!sb$;0O5S;1!#?~/!vf%!s2&!#9g,!#9G$!#:Y1!#@+'6!#@+';2!#@+-!#X~;!#?v/;3!ws6O7S;4!#?v0{O2S;5!#?v2^O2Q;5!#?v3{!#?v@!um$O4O2S;6!#?v/{O1Q;6!#?v4v!#?v5;0O3O3S;7!#?v+6!#?vC}!#?vC6GQ6d!vm&8Q:?Q8L!#?y470O4S;9!#qe4:fQ8f!#Y\%!#?v&RO2S;!sG+\!#?;,;;O4S;<!#@2B!%R>%;=Q8C!#AX$!#JD/L!#AX&;>!#@2Av!#@2$!sR$?Q!#AZ'!#@/2^!#@/3;@fw!#@/3;!x/$A!#@/%v!#@/&!#47%Q;7fT!#@/:6!#@/,;7Q:q!#@/,e!#@/,;7!#@/0~O2S;BO2S;CQ:r!sK657!|n%2Q;C!#@/+;0!#@/+~!#@/3;B!#@/1!sg$S;D!#@/%;DQ;B!#@/-~!#@/';E!#@/'pQ22Q1e!#@/&p!#@/-;A!#@/8;7!tQ$CQ;@!#@/4;7Q:rQ1[Q;E!#@/W!~L$4z!#5E%;FO2S;GO2S;H!#@9$;I!#@97;G!#@9DA!#@94C!#@9~!#@9~!#@9+;F!#7?$J!#@9M;J!#@9s!wp%K!#@9';K!#@9~!#@9H!yB$!#@9~!#@9Tv!#@9'!#6?-!#5Y-!#59$!s2&2!#@?/;L!#;c%!#;D-w!$3CP!#Y>OMQ1}O1S;M!#?f';N!#?s,;!&BO1O1S;!&~R4;Q!#@A%;Q!zh%R!#@A6`!#@9-;!%o|%S;S!#@95!tE$!#@9/;NO1S;T!#@9%;T!sb%UO5S;V!$3U;!w%&8!#@3,!#@,,7!#@,+W!#<8$!#<#&;;!#TN$!wT+!#Y95!#Y<$_O1S;XO1S;Y!v-+2S;Z!x'6O7S;[!#@I/;RO2S;\!#@I1;3O2Q;\!#@I2;R!#@IAV!#@I']!#@I-!s^$;]!#@I4w!#@I6U!#@I$^!#@I+7!#@IB;S!#@IDiQ7!%`7%;_Q:eQ8p!#@I5!{f$`!#@I4;=Q8f!#Yw%!#@I&SO2S;a!sG&:\!#?R-b!#YRD!#A}&cQ8C!#A}$!#@F/!$NO%;d!#rTCw!#@F$OO4Q!#B#';2!#B#-eO4S;f!#@W1;3!#@W4gfx!#@W4[O2S;h!#@W%w!#@W&d!w^&;^fU!#@W:7!#@W-^Q;G!#@W,d!#@W-^!#@W/;TO2S;iO2S;jQ;H!sK657!}4%2Q;j!#@W,U!#@W'!sD$!#@W1i!#@W0!sg%S;k!#@W&kQ;i!#@W,;T!#@W+l!#@W&;FQ22Q1!&oq$!#;[%!#@W+h!#@W9^Q!#@W%g!#@W5^Q;HQ1[Q;l!#@WY!'56$S;mO2S;nO2S;o!#@R%p!#@R8n!#@RDB!#@R4D!#@R~!#@R~!#@R,m!#7X$q!#@RNq!#@Rt!wp$r!#@R+r!#@R~!#@RIp!#@R~!#@RWw!$3]7!#56%_Q:eQ!#;y'!#7W%;bO4S;sQ2IQ;f!#@R&!#;M,x!$3]P!#@O-!#YeB!#@J-!&qt,S;!&oB3S;v!s95w!#@J&w!z`%x!#@J6TO1S;y!#@/,v!#@M&z!#@M6u!#@M3tO1S;{!#@M&{!sb%|O5S;}!#@M/!va%!w<6cQ8C!#:a+!#@S'8!#@S+~!#:f$!#:U&;e!#Y`=!#@=/<0!wn6O7S<1!#@=0xO2S<2!#@=2ZO2Q<2!#@=3x!#@=A}!#@=&<3!#@=/xO1Q<3!#@=4x!#@=6|O3O3S<4!#@=+8!#@=Cz!#@=DeQ6!%>p%;:!{P+!#>?%!#@:$OO4O4S<5!#@:3cQ8f!#Z8%!#@:&TO2S<6!sG&:\!#?F'<7!sk%8!#@=A!#Aq&<9Q8C!#Aq$!#@=-!$NW&<:!#@=C!+3M$7wO4Q!#As';2!#As,<;!#Yk3;Z!#@:3<<fy!#@:3<!y`$=!#@:%x!#@:&c!w[&<4!&sv62!{&'!#@:'<4Q;n!#@:,c!#@:,<4!#@:0{O2S<>O2S<?Q;o!sK657!|y%2Q<?!#@:,|!#@:+{!#@:3<>!#@:1!sg$S<@!#@:%<@Q<>!#@:-{!#@:'<A!#@:'mQ22Q1c!#@:&m!#@:-<=!#@:8<4!tQ$CQ<<!#@:4<4Q;oQ1[Q<A!#Yk\:|!#5K%<BO2S<CO2S<D!#@?$<E!#@?7<C!#@?DC!#@?4E!#@?~!#@?~!#@?+<BO2O3S<F!#@?M<F!#@?s!wp%G!#@?'<G!#@?~!#@?H!yB$!#@?~!#@?Tx!#@?'!#6M:!#6<$!#;k&!#6'&<;O4S<!&B{%Q!#;O-y!$4'P!#@?LMQ1!$L^'S<I!#?q,<JO!#@+2<K!s95L!#@?%<L!z`%M!%#16DO!#Yc,!sl$!sR$N!#@<5!tE$!#@</<IO1S<O!#@<%<O!sb%PO5S<Q!#Yc5!#;M:!#:`'!#@<'9!#@<'<RO4Q<6Q!#;K$Q2IQ!wL+!#Yc5MQ;XO1S<!$7I+2S<T!ws6O7S<U!#@D/<MO2S<V!#@D1<0O2Q<V!#@D2<M!#@D@!uu$!#@D$W!#@D-!s^$<W!#@D4y!#@D5<P!#@D$X!#@D+9!#@DB<N!#@DDgQ7!'@M%;a!#@D8w!#={$Y!wu3<9Q8f!#Z3%!#@D&UO2S<Z!sG&:\!#?M+[O!$4+E!%?Z%<\!}'/!sr&7!$Nn&O4S<]!#@AAy!#<l$^!#B2$!#A}';2!#A}+_!sp%`!#@G1<0!#@G4afz!#@G4!u`$b!#@G%y!#@G&]!w^&<XfW!#@G:9!#@G-XQ<C!#@G,]O1S<c!#@J+X!#@J/<OO2S<dO2S<eQ<D!sK657!}/%2Q<e!#@J+<P!#@J'!sD$!#@J1d!#@J0!sg%S<f!#@J&fQ<d!#@J,<O!#@J+g!#@J&<BQ22Q1]!#@J%<B!#@J/b!#@J9XQ!#@J%a!#@J5XQ<DQ1[Q<g!%#JWeO1S<hO2S<iO2S<j!#@@%k!#@@8i!#@@DD!#@@4F!#@@~!#@@~!#@@,!&$W$<l!#@@Nl!#@@t!wp$m!#@@+m!#@@~!#@@Ik!#@@~!#@@Wy!#YY1!#7<:!#;o$ZQ!#6v$S<nQ2IQ<!&,N&!#;K-z!$4@P!#@@B2X!#?[-o!#?n4p!s95q!#@%&!'cZ$<r!$4%860O1S<s!#@1/p!#@1&t!#@16o!#@122XO1S<u!#@1&u!sb%vO5S<w!#@1/!vO%!s2&!#9d6<^!#:V+!#@7%!&nQ$!#@8&x!#@8%_O!$4&>!#@&0y!w]6O7S<z!#@&0rO2S<{!#@&2TO2Q<{!#@&3r!#@&Aw!#@&'|!#@&/rO1Q<|!#@&4z!#@&6v!#@&$}!#@&&!v%$Q!#@'At!#@'C70Q7u!#@'$<6Q;WO4S<~!#@-28LO!$~g5<\!{m+!#@''VO2S=!tB':\!#?7,=1O4S=2!#YIB!'6-%=3!#@-8i!#Ab&=!#YIBzO2O2S=5!#At$!#Ag';2!#Ag'=6O!$494<T!#@'3=7f{!#@'4zO2S=8!#@'%z!#@'&\!w_'<}fX!#@+8!{&%!#@,+}Q<i!#@,,\!#YN-}!#@&0uO2S=9O2S=:Q<j!sK657!}$%2Q=:!#@&,v!#@&+u!#@&3=9!#@&1!sg$S=;!#@&%=!sI$!#@&,u!#@&'=<!#@&'hQ22Q1\!#@&&h!#@&-=8!#@&9}!tQ$CQ=7!#@&5}Q<jQ1[Q=<!#YN\<sO1O1S==O1S=>O2S=?O2S=@!#@7$=A!#@77=?!#@7DE!#@74G!#@7~!#@7~!#@7+=>O2O3S=B!#@7M=B!#@7s!wp%C!#@7'=C!#@7~!#@7H!yB$!#@7~!#@7TzOFS=D!#5-%!#6X-!#5r7=5Q!#;w$ZQ=6O4S=EO4S=F!#@=&!#;^,{!$4DP!#YWN!'7P,=G!#@-,=HO!#@A2=I!s95J!#@T%=J!zf%K!#@T56!$fO/!sl$!sR$L!#@L5!tE$!#@L/=GO1S=M!#@L%=M!sb%NO5S=O!$4<;!#;w4!#:n'!#@F+1!#@F&O4S=P!#<<$!#;Z$QQ2IQ=FO4S=R!$4C<6ZO1S=!#@Z-=T!wz6O7S=!#Y^0=KO2S=!#Y^3yO2Q=!#Y^3=K!#@Z@!u|$O4O2S=!#Y^/!s^$=!#Y^5{!#@Z5=NO3O3S=X!#@Z,!%r<C=L!#@ZD4Q8o!#@Z%Z!#@Z$=Y!#@Z3p!#@Z6=3!#@Z4WO2S=!#Y_,!#?c,[!#Y_C!#B3%S=!#Y_8!$OL%O4S=!#Y_B!#p6%xO4Q!#B8';2!#B8-^!#@T4y!#@T4_f|!#@T3=UO2S=`!#@T%{!#@T&[!wY'=XfY!#@T;!%rW-=XQ=?!#@T,[!#@T,=!#YX0=MO2S=aO2S=bQ=@!sK657!}0%2Q=b!#@T+=N!#@T'!sD$!#@T1a!#@T0!sg%S=c!#@T&cQ=a!#@T,=M!#@T+d!#@T&=>Q22Q1[!#@T%=>!#@T/`!#@T8=!#YX&=_!#@T4=XQ=@Q1[Q=d!'5B8=DQ!~T&!~,8!#7%9!#6]-!$&[9!s>0!$Cs,S=!,4C4=!+6a4=g!#6j&g!#5Z$hQ7BQ!&oU'!#6D/!+5f,!sA3e!#6_21OO1S=i!#6_&i!t'%jO4S=k!#6_/!#5m$!s2&4!{x/p,1qO2S=lO2S=mQ=E!#Oc=!#6/0n!#6/7!#6+0hO2S=o!#6+1=TO2Q=o!#6+3h!#6+Ak!#6+'p!#6+/hO1Q=pO3dQ!&ofF!#4s$!#9''[O4S=q!v<-]Q7SQ!~d%!y`%!u^-|!u^,!~Z&IQ!&m7$!#78/j!#78$rQ=l!}G'r!#Gz1rO2S=sO2S=t!sL8!}O$iO2S=uO2S=vQ=t!sK657!xc%2Q=vQ7X!~:'j!~:,i!~:5u!~:2!sg$S=w!~:'wQ=u!~:/i!~:'!sm1s!sG$7Y!yW$!&nK+g02<FS=xQ1:g02<dp,2rag02>MQ!&oG$2S=yO2S=z!zA$K!sN%?5S={Q19f0g02?ZS=|Q19g02@?S=}O2S=~O3g02@dS>0!&ZP&3i2J1b!wL$JQ!t?$!zq-!+NU$>1!t3+Q!t-$Q=zQ!t&$!+Xs$Q!st-!so->!'0}&!&cP$>2Q!+WA$!sl+!#9B$0O2!ss%Q>!t;$3!sw1i2K1z!s|$K!tm%!s@$!t_2f0Q!s^3!uH0!s>+!s^+f0!sS62b!sS0O2!t+%!t@%>3!v[$BH!sD'6!vG&>2O2g02D1!s?,1KQ>!&tN$Q7YQ>2!sT%!uq3!sM&=y!z:$!u73e!w83!sG5=}g02E]O6!#<Q$!tv%5gO3S>4Q58!s6%!&ug%!tO2>4Q=~O3S>5!v;0e!#Jk~!#JkR{!#c|'!#3a1=m!#3a%S>6!#3d<!#:F3!#|k05!#IV4>!%zo$dQ>!%zo$>8g02GA!#9;&r!#9;+5HO1S>9!#9Y-!&m?21!'Yf&5[O3S>:!#9@%!u$&!w;+!#5m7!#8M/>8O2S>;!#8M2nO2Q>;!#8M2>8!#8M@!tV$O4O2S><!#8M-!s^$><!#8MJ!s+/7OQ9B!#Fa$=0!#yB'!#8i&!#9'/!#`+5XO2S>!#E\'\!#E\+!#FMC!#G~%S>>!#FM8e!#G~&=m!sa0!#FJ1|!#FJ,!#_x,!#H$'!#:a&!'Gt-}!#:`5!|X/f0!#7l&GmS>?Q1Jf|!#Zj$!+:m-zO!'U5+f!'W`-fx!s3/w!s3/v!s3+!+6{'!+5$M!+4n'!+3b-u!sE,!+3Z&!+2+-!+5f-fs!s3+!+2+$r!+2+NS>@fVfl!#]K/G!#]K4I!#]K~!#]K@!#]4S1PO2S>AO3!#\T&!#\RR!#\O'1P!#\7~8!,'I%!zD'KQ1QQ2hg02IUS>BQ>@!#Ef$O4!wd0H!wd5J!wd]!wa3?Q1>f1O2S>C!wk,!#`lD3I!wC'UO2S>DO3S>Eg02K<S>F!sJ'!sP'>AO3!sU'uQ7>O1S>GO2!ww+!wuA!#@@&>Q1Kf0!t?&H!v]$!s6$PO2Q!su%!wy%!+bn$O1!wxe!tE'V!wr+Q1n!#Bl$IO3!#B>%>I!to$5Q1Jp+01@!xK$f0O4!#Af$f1Q1Vf0O6!xk&~!xk&VO4Q>?!s[0!t7$!~6-t!~6/S>Jf0fn!y00J!y05L!}n~!}nm>D!}cgU!}c~!}c'!wd/KQ1VQ2hQ>BQ>J!}a8K!wW5M!}al!}W[aO2S>KO3S>LQ!}R+>E!$`5&y!}?\!t#$MQ1KQ>H!sn&!}8{b!wD&<cO2S>N!}3,NQ!}3/C!}36b!}3,p+01B!x;&b!}6/!,\7&!,nR-ofv!}61Of0fp!x]0M!x]5O!}6~!}6nK!}6ga!}6~!}6/C!}6,b!}6'O!}68N!wW5P!}6~!}6B5xO3S>P!}'-!#@@&!#K{$!}'W22O2S>Q!}'$M!sn&!}'z!'tR$!w9%1o!#;=$R!}0,R!}00F!}0523!}01E!#|7%3!}0/!,^O%23Q6Kf0fc!x=0P!x=5R!|n~!|nA5z!|9S5|!|'~!|''!,b0&!#k$&>BQ6K!|'8Q!vl5S!|'~!|':I!{u-P!#DC+21O1S>S!{}Uf0!{r$QQ!sc%!{ry!#bB&!#o'%m!{s%T!{s,T!{s0I!{s4p,1q!{t1H!#Y^%!--|$2Kc!#[6~!#[6L!ti$!'pzF<\!#V=+YO2S>U!#V|$!s;+aO2S>V!#W1?!#VD'=Z!#VD%W!#WB4cO2S>X!#VQ&!tD-[O2S>YQ=\!#WOG>=!t1&Z!#WO7!s|+\O2S>[Q>>!#W\D!vJ%2S>\!#Wb&!sl+bO2S>!#~,&;2!s?,ZO2S>^Q=3!#W|-!#\w5!y]$!#}R,>_g02MJS>`Q!-:D%2MdS>a!s4%Q!s/~!s/8=!s%$pQ2K!#]4G!wL,!y<%S>b!v1,hO2S>c!yT120O2S>d!yTI!sp+fO2S>e!t0&f!ya422O2!x`'!y^-jO2S>g!tr-Y!sh&h!yoH!sn+gO2S>i!u>%!yy@kO2S>j!t?-[!t?&k!z2IWO2S>l!z2321O2S>!sb'!z2/iO2S>n!t>-^!t>&o!zCF!,Vz,Q2AQ2B!#iG$=l!#4I+f>f=f<!#4O-Q>l!-;G0!#4``f4f3f2f1!,3<%!#f550!#aB,!,S}$BQ!->B&0O!,pW2!s8'yQ1Jf0O!,bl,0!#7<0N>S>pf0!#5t'O!,iB'S>qO2i2L2m'pB012LO2i2M2t!#>C$MO2i2N2t!#:K$NO2i2O2t!#8\$OO2i2P2t!#oV$PO2i2Q2a7!s4$QO2i2R2a!sl%RO2i2S2a!sl%SO2i2T2a!sl%TO2i2U2a!sl%UO2i2V2a!#d5$VO2i2W2a!$#[$WO2i2X2t!sB%XO2i2Y2t!sB%YO2i2Z2t!'yt$Zp+01cQ!#3i&!#3[~!#3[f>ZQ!|}'!{Q+oO2S>r!#3=QeO2S>!'Up$S>t!#3='!|Z+:\Q>nQ!|<'!~m9>f!~R8>gQ!#3M$!~4EVO2S>u!~4'>!+,N&;2Q>cQ>b!}aFW!}aEp+021!}d5u!}d~!}dD>q!#l,%L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&UO!{n+!{h'!{b'!{\%p+01b!{N~!{N9!{ESWQ!#:j%!zh,nO2S>v!{ERdO2S>w!{E&x!{E,d!{E-!yx,!{E:t!{E9!{}'!{EEUO2S>y!{E+r!{E-iQ>Z!{EFV!{EI0!~f$!{H3y!{H~!{H~!{HSp+01a!{@~!{@0!#D3Z=0!zK&zQ!#6u%!zk,mO2S>{!{HI>X!sn&|!{;,!yn':\!yn/!{;:x!{;9!{s'!{;ETO2S>}!{;+v!sO&;2Q>eQ>W!{;FU!{;H1o!~\$!v?$!{>1}!{>~!{>~!{>K!#BX'!{:~!{1_<!#Qo&~Q!#6a%!{1,lO2S?0!{1J]!sn%?1!{1,!yd':\!yd/!{1:|!{19!{i'!{1ESO2S?!$&c'>!$LJ&;2Q>sQ>z!{1FT!{1I!{+&+01l!{10?2!$3;+!{8~!{8~!{8@p+01\!{+y!z{\6!z3&3!#6I&Q>j!znJV!sa&4!zn,!yI':\!yI/!zn9?1!zn9!{N'!znERO2S?5!zn'?!$Qw,>wQ>~!znFS!znI!zi&+0!'^0&!zn'5!#^s/f!zq~!zq~!zq7p+01[!zip!z`[;a!y}&6!#5x&Q>g!#F}Q`O2S?7!sn&8!zm+?!$sS,!yH-!zm:!#Zp8!{M+!zmEQO2S?9!#6]'!#[D&;2Q>XQ?!#aDFR!zmI!zh&+0!'M:$!zm,9!zm0ep+01d!zp~!zp~!zp,p+01Z!zhg!z_\:!yo&:!#5i&Q>n!z_R_O2S?;!sn&<!#6N+!y:':\!y:/!z_:8!z_9!{?'!z_EPO2S?=!z_+!#d>&;2Q>]Q?6!z_FQ!z_I!zZ&+0!'<@$!z_,=!z_0dp+01cp+01b!zb~!zb~p+01Y!zZ^!zQ[:!#iw%?>Q!#5M%Q>c!zQR^O2S?!+a>%?@!zQ,!y+':\!y+/!zQ:<!zQ9!{1'!zQEOO2S?A!zQ+!#i8&;2Q>VQ?:!zQFP!zQI!zL&+0!'&Y$!zQ,A!zQ0!zL%p+01ap+01`!zT~!zTtp+01X!zLU!zC\!yS'BQ!#51%Q>i!zCR]O2S?C!sn&D!zC,!xv':\!xv/!zC:@!zC9!z{'!zCENO2S?E!zC+c!sO&;2Q?7Q?>!zCFO!zCI!z>&+0!&q'$!zC,E!zC0!z>-p+01_p+01^!zF~!zFjp+01W!z>L!z5[9!#l~$S?FQ!#4m%Q>e!z5@>k!yo,c!yo,!xJ-!yo:D!yo9!zO'!yoEMO2S?G!yo+i!yo-;Q?B!yoFN!yoI!yj&+0!&^o$!yo,G!yo0!yj3p+01]p+01\!yr~!yr`!vd$!yjC!ya\!$^L$S?HQ!#43%Q>s!yaAh!ya,i!ya-!x<,!#ZZ9k!ya8!zA+!yaELO2S?I!ya+!&>$,??Q?F!yaFM!yaI!y\&+0!$3J$!ya,I!ya0!y\9+01[!yaap+01Q!yds!v_$!y\:!#qiR>!$'R&Q>w!yBAo!yB,!&\8,!wu-!yB:h!yB9!yz'!yBEKO2S?J!yB+s!yB-CQ?H!yBFL!yBI!y=&+0!&94$!yB,J!yB0!y=9+01Z!yBePp+01O!yEi!vZ$!y=1!y4R=\!$2y&Q>X!y4Ab!y4,s!y4-!wg,!y4:o!y49!yl'!y4EJO2S?K!y4+w!y4,!$:r'!y4BK!y4I!y/&+0!%~-$!y4,K!y40!y/9+01Y!y4e!~X$!xF$M!y7_!vU$!y/$!x~S3!$6H&Q>]!x~AZ!x~,w!x~,!wY-!x~:b!x~9!y^'!x~EIO2S?L!x~+X!x~-!$Ap+!x~@J!x~I!#UE,!x~1L!x~0!xy9+01X!x~e!xy%p+01Lp+01K!y%U!vP$Q5M!xp&>_!uh?!#P\-!#wy/\!uh0!uc9+01W!uhe!uc-p!~[$O!x7>!$D|,O3S?MQ!$;l/!sH$O3S?NQ!$;r/!s>+OQ!$;x&p!yn'PQ!$;~&p!$Lc'!$<%$S?QQ>p!s<&!$<&'S?RO2S?SO2S?TO2S?UO2Q2b!w1%O2Q?MeQ5MQ?NQ?Ufy!s1$OQ?Tfj!s1$PQ?Sfr!s1$QQ?Rf0Q5M!-g,$!uT%!%y51!s/6!%#d&==!%#[2!s$/!$w,,!/Qr2!t7%4FQ2>O4fVfUO4Q?Re!|T'!s$C!$O?~!$O?HQ>_OGeO5i2[2STpB212[!s+$Fi2\4FRhi!s4$\!s@1]3PAD!s3$]!s?1^3DIG!s3$^!s?1_3LOW!s3$_ODi2`3sfE!s5$`ODODi2a3sf!$Sg$aOD!s-~!s-,!tM%!,4v/n0112J01!,G1$f0!$V,%!sP%JOD!sx;!,;k~!,;kPd!-qD&p+01A!-TV3!-TQ;f!%;~%fdO2!-zI:!#3R%!-TP-e!#3H,4ei2b2LU!v1$bi2c3LZB!s3$ci2d4SSP!#6R$di2e4SSP!$EF$e!,7>$!,7<'10121!,@T,Fi2f3VAA!s3$f!sSEg2BY!s2$g!sRC!s+$[!sL+1!sL>\!sLCi2h2WM!s2$h!sREi2MU!s2$i!sREj2MI!s2$j!sR=i2k2Hr!sL$k!s+$]!s+$^!s+$_i2l3MU!w4%li2m2F!sw%mi2n2_!,=d$ni2o3pad!s?$oi2p4dig!-G`$pi2q4j128!s4$qi2r3ahi!s3$ri2s3alo!s3$si2t4l10!,<'$ti2u3plp!s3$ui2v2pl!s2$vi2w2z!-kS$wi2x3s2!t6%xi2y3pf!-qA$yi2z1!uH%!%>c$Gi2{3x3!u<%{i2|3x3!vB%|i2}3x29!s3$}i2~3x!tz&~i303x27pB0130i313x!$eh$31i323x!$ao$32i333x24!s3$3i343x23!s3$4i353x2!zu$35i363x2!tP$36i373x!,H1$37i383x1!tC$38i393x1!tC%9i3:3x1!tC%:i3;3x1!tC%;i3<3x1!tC%<i3=3x1!tC%=i3>3x1!tC%>i3?3x1!tC%?i3@3x1!tC%@i3A2x!ul$3Ai3B2x!tN%Bi3C2x!tM%Ci3D2x!tL%Di3E2x!tK%Ei3F2!-f`$3Fg02P0!/lk3!/o;~!/o;~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
