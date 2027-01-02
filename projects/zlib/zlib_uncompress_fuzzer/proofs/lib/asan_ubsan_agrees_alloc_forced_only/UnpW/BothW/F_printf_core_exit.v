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
Ltac2 kr_t_F_printf_core_exit () := KReplay.lz_vm "#$L'I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common7ctx_all!tm=uni!tm~!tmB4finvC9!tJx3Lib4Step8rw_cells!u[~!u[&4BImg5bsegsC56Stdlib6ZArith6BinInt1Z3add!|5>Z03!wS~!wS?8lo!vF%K!{2A2I!ww}5Cells4cell00K!t6~!t6-5!uf<3nat!#4?-!sE71!vLB1!u<~!u</1!|U~2FP4frm!#3+~!#3+>3Fok!#4o15Logic3and00!|x<2le!|w@!vQ{6C!u,$5FmtFp7INT_MAX!we~3Mem7mem_!#6K~ib5Frame5munch!xx~!xx?1W!uV~!uV&wmono!#7%~!#7%>hi!#:I%!u]~!u]$3stk!zQ~3Mem8bytes_at!|u~mon<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_sspC!#H]?7Z_to_bv!ti~!ti59ssp_guard!xbz4LibA5ExecF4evtF!#F6~!#F6>POST!|M~6MState2MS!~g~!~g&mkR!#;l?!#A6<!#M1&2!~?~mon8PropExec7seg_rom!xc~!xc?9zb_length!#?s72eq!#Om=3nat00C!vi<!t#%!#78~Arr;u64s_!t9~!t9,4u64s!ue23Nat3mul!yg,5Lists7ListDef6Forall02!#Qd<prod00!#3c~!#3c$6acc_inK!tWA1!tW~A5StepF=rng_acc_litZ'!#Pc<subK!zT;!#X'<4bool!#ZT-!sF81C4!tE&9micromega;ZifyClasses7rew_iff!tl<6of_nat!u4=mul!t2B5mkrelC!uY77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!z~+!t7C!sIA9is_nonneg!v-<>pow_po!sND2l!vr>pow!#4V74True!#ML=:pow!tG&I!vM5:ZM!vX,!s_$!{]$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#X:=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#:^@!#6n,!sG90!#9-~!#9-$<sf_evtF_stepK!#l#C1!#Jk@D!#Jk%_obligation_1K!#kJ?5Instr5instr06!sRHmsize04K!#lJG4tree02!sSO1!#FHC1!#mn:?!s<2>!t,$!sE+:fetch_word!#<:A2!t0Z8is_ecallI!w<M0!#p4ADecodeC:d!s-$_any!#DC}8!zU$ast?sf_install_load!z8A6bv_add!#rNH4sext!svA:bv_extract!#Ld=N!xxM6BvBase@le_!#X>$to!xv&!xVX>machine_result01!x^A3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#5J{!yr4load8_direct!tB~!tB+=sf_addr_ztobv!#Ex78eq_trans!zZA;bv_unsigned!#SY~!#SY,9b_add!|E$!vI}4StepD!uP'_!#9B&!~5$!#IF6f_equa!#Ic86eq!#Ib6!#F<'9add_assoc!xj~!xj+6!xj$1!t9~!t9+7sf_refl!#>y~!#>y$Aeff_fp!|W$_intro!#3aD3eff!#Rm~!#Rm&;sf_acc_convK!#LL<1!sB83and01!ym85proj1!#Mc<leb!#R<<leb_le!z-~!z-24!#BXM5!sRG;branch_cond02!#];;4negb!#94H6bv_eqb!v2~!v2+8sf_cong!}<~!}<,<sf_!vK&pc!yE=eqb!#Jb'4Bool!s'$=negb_true!#W2$!za7no!#U%<7eqb_neq!s`89False_i!#LX,!tH,>!tH$f!sH%!#ZG>eqb_eq!yvN8!sRHaluop01!x}~!x}4TC!#4cC5alu64!#<X~!#<X,8alu_addi!xM=add_0_r!#?%;ind_r!t}~!t}/6v!t{%!#@??9bv_!#@=%!#I;Dn!sKFnot!w}E2w!y_~!#q1&6ret_pc!t7~!t7&;!t7%_fold!#Bb~Step@!#BY&lit_self!vf~!vf'w1_lit!#3XM4!tc~!#uI$;stk_releas!#=L~!$6\$:cells_size!#`9H!#A|~!#oD%9evtF_done!#mJ9x!#mJ3!s@,!$7l~!$7l%:StdioFile!$#8$!$B\~!$B\,!#xD76S_EXIT".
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
  Lemma L_EXIT : S_EXIT.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit ()) [] "#0\rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%pg002;Q!th$2gS1;!t_$!tW&<O1S1=Q1:O2S1>Q10Q11Q!t^%?O1S1@!sf%3LS1A!sD'5!sa%BO1pB1!us$Cp,2Stg003nS1D!tV>4LS1EQ1BO1S1FQ!s%&!s?$lp,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg006kS1Gg007Kp,2Fpp,1Bp,2BS!u5-!u'm!tyPf?OJg009GS1Hg00;0S1If@g00<]S1Jp,1qg00=:S1K!zr2Q1;!x\&O1S1L!s/'MO1S1NO2S1Og00=X!t@&!v-,f=f<f;f:f9f8f7f6f5O<O4Q1HQ1IfAQ!tB%Q!t=0;!s21!z\&PO1S1QO1S1R!tK'S!s,%TO2S1Ug00?XS1Vg00@8S1Wg00A`S1Xg00CHS1YQ!s%gg00CgS1Z!tP%!s$,S1[!s95\!s95]f5O2g00DFS1^Q1WO1O3!v++B!v+8!u{%;Q!}U%_O1S1`!sy/aO2S1bQ1VQ1WQ1X!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,]!|=5c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s95m!s93!s$cS1n!sKE!s$~!s$vS1of5O2Q!#5d,p,4SINKfCfBO2!#5q%Dp,2AP!#5;$g00DfS1pf6O1!s^/g00FNS1qfFO1g00H1S1rp,1FfHO2g00IlS1sg00JGS1tg00JcS1ufEO2Q1tfEg00KAS1vO2O2Q!sN$LmS1wQ1IfH!s8'NTS1xg00P;!#=l21q!#<p%2APO6S1yp,2m0fHO3!s`%R4S1zQ1I!s=/!uP&H!#8C@!#;C%{O1S1|O1S1}O1S1~O1S20O1S21O2S22g00S[!#?C%!#??l!#?5%O>S23O4!u@%U[S24!u-$!uh$Q1O!s@'W@S25!s@&1Ag00XhS26!#?n$O1!sL'ZVS27!sc$!#?z+!v,0g00\JS28!#:o&pg00^?S29Q19g00^eS2:O2!xh/S2;!#<1'HQ2:!s`+!u8,!sT0<O4O2!s$/g00`\S2=!wg$3RNGg00bCS2>p,2St!xZ3!z[$!#E^~!#E^%!#C]52APfGfHOLg00d?S2?g00edS2@ffQ!v?$Q1OO2S2A!td,fefdfcfbfaf`f_f^f]f\f[fZfYfX!sZ%fGO2fWfVfUfTfSfRfQfPfOfNfMfLOOfKQ!wA'gIS2B!#C&3;!s+1!s%%S!~?-2C!s,%DO1S2E!~Z-2S2FfJg00ggS2GQ1:O1S2HfIg00hIS2IQ1IO1O7O4f8Q!}@%J!}@$Q1xQ!|p'K!yR&!|k,K!yd/KQ22Q!z{&Q!zv%K!zv0Q!zq%Kp,1AQ!zl2Q27!sT$!zg9KQ28Q!z8-KQ2:Q!yr5!t~2L!t~4L!s{/L!t~5L!t~7L!t~;L!t~<L!t~2L!t~7Q!{k-Q!{f~!{f^KfLOLQ2?Q2@fjQ!{Q0ifhfgff!{Y7!{Q&KO2!{c'!{Y3OOfOQ2FfNQ2HfMQ!z=/0!x0/N!x04O!w,/O!x05O!x07O!x0;O!x0<O!x02O!x08!tj1P!sg/P!tj5P!tj7P!tj;P!tj<P!tj2P!tj5!yr~!yrkOfP!yr+n!yr1mflfkfj!yz7!yr&OO2!#6_2!yz'OOfSQ2FfRQ2HfQ!yr3!wt,R!vq/S!wt5S!wt7S!wt;S!wt<S!wt2S!wt6!sS+T!tV5T!tV7T!tV;T!tV<T!tV2T!tV3!yJ~!yJkSfT!yJ+r!yJ1qfpfofn!yR7!yJ&SO2!#=3:OOfWQ2FfVQ2HfU!yJ3!vM$V!w`5W!w`7W!w`;W!w`<W!w`2W!w`4!tA+X!tA7X!tA;X!tA<X!tA2X!tA1!xy~!xykWfX!xy+v!xy1uftfsfr!y%7!xy&WO2!#:[:OOf[Q2FfZQ2HfY!xy2!wK%Z!wK7[!wK;[!wK<[!wK2[!wK2!t&+\!t&;\!t&<\!t&2\!t&/!xM~!xMk[f\!xM+z!xM1yfxfwfv!xU7!xM&[O2!#96:OOf_Q2Ff^Q2Hf]!xM3!w4$^!w4;_!w4<_!w42_!w40!sd%`!sd<`!sd2`!sd,!wp~!wpk_f`!wp+~!wp1}f|f{fz!wx7!wp&_O2!#7\:OOfcQ2FfbQ2Hfa!wp37fb!vn<c!vn2c!vn-!sK+d!sK2d!sK'!w9~!w9kcfd!w9'p+01C!w<0p+01Bp+01Ap+01@f~!wM7!wE&cO2!#6$:OOfgQ2FffQ2Hfe!#;Y7f!va2g!va'g00j8!|M'g00l9S2Jg00lSS2Kg00m2S2LQ1B!|s/2S2MQ2LQ1D!s9&2S2NO3S2Og00mR!xV+1Q2JQ2K!sQ$Bg00o=!sA,O2S2Pg010aQ1[!sH$:!sC+2S2QO2S2RO3S2Sg0118S2Tg011YS2UQ1:Q2KO2S2Vg0129S2W!xp%O1g013bS2X!sI%!#UQ&!#\5120!#S~$YO1S2ZO2S2[O2S2\Q1[O4S2]Q1^Q2VO1S2^g014BS2_!#vp&2log0162S2`!#]r'O2S2aQ2[!u=$BQ15O1S2bp,6RG_stkg016OS2cQ1DQ2bO2S2dQ2cg016iS2eg017IS2fO2S2gg017iS2hQ2SQ2JQ1Dg018PS2iQ2PO1S2jg0190S2kQ2bQ2iQ2QO1S2lO2S2mO3S2ng019MS2oQ2K!t=$JQ2KO1!sQ$JQ1DO1!v3$Kg01:2!s9%Q2if1!sI$f0O1O3!sZ%f1f0O3g01:O!s1$2O3i201ypB0120i211x!s1$1S2pQ2PQ2jQ!uW&jO2Q2RQ2mg01;2!t=%!t\&!s%$g01;X!t_$!s%%kg01<8!vY$bQ2dQ2QQ2l!ss'lO2OBO<S2qf0O4Q2nQ2hQ2O!u0+Q2MO1S2r!s1$NO1S2sO3S2tQ!ux@pQ2MQ2r!t3'rO2Q2NQ2s!s7'sO2O<S2uf2O4Q2tg01<[S2v!t0&wQ1tQ1u!sM$S2xQ2v!wM&y!s?'!wV$z!s?$!tm${!s?'rO2S2|!s?$!x=$}!s?'jO2S2~g01=@S30Q!#\:%!#cg$31!s6$;Q!#u2$S32O2S33g01=hS34Q1uQ31O2S35!st&32O2Q!s?$g01>DS36Q31!s<$S37O2!$#s$!$#y%38!s['!si$9g01>aS3:g01?=S3;!s`%f1O3pB0000i222Ha!xi$2S3<Q39Q3:!si'!t'/!sF$=Q30Q!u6&8O1S3>O2S3?Q!ty,>!ty'Q!tt&!sH$@!tt3A!t7&!t_&>!t_,!tY'B!tY1@!tY3C!z?'^g01?aS3DO1Q1EQ3DO1g01@M!zY%@kS3EQ1Df2O2f1g01AI!yK$O4S3Fg01AgS3G!s8$g01BES3Hg01BiS3I!s;'CTS3JQ1GQ1Gg01D3S3Kg01DSS3LQ!sL&Q!sG'Q!sB$E7S3!tM&EbS3N!tu$3O2S3Og01FES3Pg01FlS3QQ1DQ!sG&!y6&2S3Rg01GOS3S!z{$B!#jI0!#~u4<O1S3TO1S3UO1S3VO!#n523WO2!#mK$1H2S3XO7S3YQ2GQ1!#6^$HRS3Z!uB7Q!uY9Q!uT$Q3OQ!u?$I6S3[!s7$RQ!u&&ZO2O3S3\O4Q3XO7!snB!sc%\!sc'bO2S3]O3Q3P!sB'OQ!vI&RQ3OO3O3S3^!t&&O7O8g01IY!t0,KO2S3_g01J;f0f2Q2gQ2JQ2eg01Jmf0f2O2Q2fO3dg01KY!wC$uf1O3O4S3`i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zu$6i274__x2!s4$7!z`'tf0Q2`f1Q!wO$2S3aQ1sQ1tf1Q1Jf2!vM$S3bO2!{S$JQ3b!u{$Q1Jf1Q2`f2f1!s^%cO2!{m06!s+$7f0!#qL-LOO3S3di287__arith!tx$8i298__sat129!s8$9i2:!s8&30!s8$:i2;!s8'1!s8$;i2<!s8'2!s8$<i2=5cstr!s5%=i2>!s5$!sV%>i2?!s5$!sw%?i2@4cstr!s4$@i2A4LZB!sB%Ai2B3LU!s3%BO:g01L8Q2VQ!#>:+O2S3eO6g01LYS3f!sC1Q1V!s7$]Q2^O3O3g01M:S3g!#Dl~!#DlfifjOL!#Di%I!#Di3Hp+01Gp+01Fp+01Ep+01Dp+01C!#E/;!#D{%iO2S3h!#N]:OOfmQ2FflQ2Hfk!#D~&g01NiS3iQ1?!#:2&;!#3u<!#o_-!#454!s%%RO1S3jO1S3!#~v,S3!#~p43!#~p3S3ng01OLS3oQ1?Q3n!#3K$pg01P?S3qg01PkS3rQ2fQ3iQ1=Q2BQ!#5O$sQ3o!s7'mO1!s_%t!sL&31!sD-l!sD%!sA$1Q1QO1S3u!s@$kO1S3vQ3oQ3uQ3v!sj%wO5S3x!v:$4O1S3yQ2?g01QWS3zQ1:Q!s+@g01RD!#rJ$3{g01S1S3|Q1:fnO2Q3{O4Q!s5%}O2S3}!s8-!xm$O2S3~!su'{!sQ&v!s`&S40!sS+,2gpO2S41!tP1!sY&Q3h!t<0!y]$O2S42!t&3r!t&+3O4!sU/IO2S44!u\7!sa'{!sa+5!s],DO2S46!sQ3t!sQ+7!t2/HO2S48!t+9x!sY+9!sW,@O2S4!sQ4p!sQ+;O4S4<O4S4=O4Q2H!wq=!sb'|!sb+>!t5,EO2S4?!sQ3u!sQ+@O4S4A!wP+t!wP$B!t/9y!s\+C!t/,AO2S4D!sQ3q!sQ+EO4S4F!vI'Q2!sV$G!u>?z!sb+H!s['9Q19!#?00;!s%-!~9;!s%/QO1S4IO1S4J!}n3!s$7S4KO2S4LO2S4M!to3s!to+N!xq/GO2S4O!uJ9w!sY+P!s8&~O2S4Q!sN3o!sN+RO4!s$%fm!uv92EO1S4!#}T+2S4T!#5u1O7S4UQ2cQ1AQ1@O1S4V!t6$@Q3!xV$WO2Q2JQ4Vg01SSS4XQ1IQ2FO2Q4WO3dQ2c!#?\$TUS4YO2S4Z!#?o'U5S4[Q3pO1Q4Y!sR&1AQ2Ug01V5S4\Q!|N%]O1S4^Q3|Q4]Q2XQ!s?$Q3xQ3yO4O2S4_!tR&^g01VaS4`!s{&_!#@n$WRS4a!te$!uI%fkg01YFS4b!v1$Ag01YkS4cQ3uQ19Q3wO3O3S4dQ1[Q1Fg01ZVQ19g01[?!s-&]f0O1O4i2C2bspB012CS4eQ4L!#5H$\]S4f!u>%]eS4gQ1CO2S4h!u3$gQ1Cg01^NS4ig01_7S4jQ1=!x1$tf0!}Z=!s+$4RQ4Q!#4y$4OQ4PO4Q!#5K:!#;Y$jO2!#5R3!t\$kQ4N!#5:0JO2S4l!t7'AQ44Q4FO4O4S4m!#3DB!#7a$S4nQ3~Q40O4S4oQ!~c+4HQ42Q43O4S4pO4S4qQ4GQ4=!z\$5fnQ!wQ&F!ze&3yO2S4rO3fmQ2HO5S4sflO4O!#E'$1Q4fg01_gS4tQ4UO2S4ug01`nS4vQ1IfkQ1O!$23'fh!#A]$!s3%g!s3/f!s3/e!s3/d!s3-!|H-!#3$:!s2k!s%z{O1S4wO1S4xO1S4y!#4c>!s$?S4z!sKE!s$@2O1S4{!vy:!s%P!vRL!u&i|!$8s,3nla!y6-!$Tu%!yG3!$=r$!sc$}!yb=!#Dn1!s25;!#BS$4~O1S50O1S5!txA52!{+,c!tc/4LO1S53!tY7!z}d4JO1S54!tg<!s$7!t{$5!t{,b!}6/!v~-XQ1]f`!$Cx/!s$BQ1kQ4LQ4dfZ!#:V&WO1Q3|Q1WQ53O2O2g01bbS56Q4dQ2[Q1JQ1OQ2iQ1kO1S57!sG$dTS58Q1:!sJ$!#eH%Q1OQ3vO2S59O2S5:Q2\Q!sK4g01e2S5;!#9S$O2S5<!#Gr$2Q5:g01e\S5=Q2AQ3uQ3wO3g01gMS5>!t''O6g01iBS5?Q!$^N$!t#$O1S5@Q5!#fv+JQ1N!s~&S5Ag01i_S5BQ1DQ5AQ59g01j;S5C!sS%!sP$3O4O6O6S5Dg01j^S5E!sC$2ZQ1NQ1k!#a`&ZO2O5O5O:g01lIS5FQ4uO1O;g01n5S5G!#Q6/9Q4d!#;;$oiS5HQ4sO1i2D1vpB012Dg020QS5!#QD&4dQ2\Q1[Q5Df0O6!s_$22?S5J!sU%S5KO6Q2T!#RD1!#ip'4L!#iD$5LQ2^Q!#i7&!#[f9!s%/8O1O1S5MO1S5N!z@%S5O!zM,S5P!slF!s%%!#3c,!{ZGS5QQ4K!#g2$!#j]$imgQ2dQ2gg022[S5RQ1tQ5PQ4KO2S5S!#XP%4K!#[M$5TQ1JQ5PQ5QO2S5UO2S5Vg0236S5W!#B&&23QS5X!sk'Q2fO3S5YQ5S!#Xx$Q5SQ5Y!s2%g023nS5Z!sS,gQ5YdO4Q!su'Q5XQ5TQ5U!sp+[Q5V!sp'VQ5[!s2'Z!sN,gQ5[dO4O4O:Q3eO6Q!#WR9!x%$!}]$!#WM~!#WMhjfkOL!#@Q&!#A9,!#@M$!#Bu/5Q4MQ47O4Q48Q4<!#HE%nQ4TfmQ2Hfl!#ES&Q!#VhU3U!yi3!$aa45]Q!#V2$5]O2O3S5^Q3qQ!#V$-!#Ux-!sg$!sM$_!sD33s!#Us&3uQ1u!#Uc%1u!sU%`O5S5aQ3yQ2?!v8K!#E7$!$Ms'2S5b!vI7!#:/4!#K`/5c!vh2O7S5dQ2cQ!#KX'5^O2S5e!#KX&Q!#KS$4TO2Q5eO3dQ!#KC&Q4[Q5^!#K>-!#J~4!u\$O4O2S5f!#J~&Q4`!s^%5f!su$!#Jt/l!#FD%4LQ!#Jj'5`O3S5gO3S5hQ1[Q4!$S,+!v;$fQ!#J4,Q4iQ!#J&'5_!#J&D;Q4:!#J&%8Q49O4S5i!#J,Ak!#J,'S5jQ46!wO$!#I{-KO2S5k!t0'oQ4lQ4pO4S5lO4S5!#I~B!#Kb%S5n!#Ke&S5!#I~-5Q!#K>%S5!s{$!yE5>!|W$@O4!#KE+O4O5fo!v|'TQ4rO3fn!#J7$5rfm!#J7/Q4tQ5dO2S5sQ!#J,$lQ4KQ2<Q1Z!wB,5hf4!#>[4!$UY/!#<G$tQ56Q5hQ4K!#7:&iQ1ZO1O2!#>7%5h!#>\+!#>2$4LO2!|>%2!sA,4K!s9'5=Q4LQ3u!y2$Q5>!sA+6S5ug024N!s8$!#@J$D!}/&O5O:Q5FQ5sO1O;Q!#<s35h!tZ$HQ5rO!#kN$DQ!#<d'5h!#<#$Q5uf0O6Q!#<SA!}>&!uu$v!#<^%w!#<^-!$92$2aQ22!#:u-stk!#:u$Q!#~&%nQ2q!#ye$!#{%'tQ2uf4O4!s0$wQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q33Q38Q3<Q3=Q3?Q3AQ3BQ!#uB,Q!#u=-Q3FQ!#tk%Q3H!#pp8!#rF'Q!#rA[Q!#r<21O2S5xO3S5y!#q;%S5z!#rBF5yQ!#r7'!#qv-Q3_Q3`!#q$$!#pt$!#pk$!#pc$!#p[/!#pJ3!t[${O2S5|!#>{%5{!#pM$!#p=:Q3d!#ox$!#ol$!#o`$!#oT$!#oH$!#o?$!#o6$!#o,$!#n}$!#nu$!#nn&!#>$@w!#>$~!#>$pkflOLS5}!#44%!#5>-!#4R75b!#4R1S5~O4foQ5cfnQ2Hfm!#>-J;!#>-5!#>F/2!sY:PO1S60O1S6!#>C+62!#>P,63O!#>c26!#F-3S65!#>v%65O2O3S66!#>v22BQ1_O1S67!#>~+!so$!sU$8!#mx5!tH$!#?'+2BQ62O1S69!#?3%69!sb%:O5S6;!#?3/!s+/!#:k-5jQ!#>t%O4Q5kQ5l!#iH$5~O4S6<fo!#cg6!vJ$2DO1S6=O1S6>!ul,?O2S6@!wr2O7S6A!#?8/66O2S6B!#?815cO2Q6B!#?8266!#?8@!ua$O4O2S6C!#?8-!s^$6C!#?84m!#^V&A!#?8+6:O3O3S6D!#?5P68!#?5DEQ4D!#?5%4Q4CO4S6E!#?5Al!#?5+6FQ4?!{|$!#?5-LO2S6!|M'5o!x%$pO4S6H!#nPC!#@j%S6I!#@m&!#?/,>!#@J,!}U3n!yA$0O4!#@K&O4S6JO4O5fp!vp&5c!#?+$o!#?+$6Kfn!#?+36AO2S6L!#?+%mQ2!#YQ+!#>e,!s:-4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#YlFS6M!#B:/6DfFQ!#Ao$6D!vT$JQ22!#Ao36D!#YM/69O2S6NO2S6OQ5v!sK65<!#3?$2Q6OQ!#Y8'6:!#A|$!si&O6Q!#Y-'5@Q6N!#X~0!sg%S6PQ!#Xy$6PQ6NQ!#Xt+69!#Xt'6QQ!#Xo&1Q21!#Bp+21!#Xo&Q5FQ6L!#Bp86!tQ%HQ6K!#Bp46DQ5vQ1[Q6Q!#Bp+!#;l-5}Q6<foQ!#4Q3!#9E<!#907!sG2!s+-51O1S6R!#8X-S!#8k2!s$3S6T!#8{&T!#7h$Ug0269g026e!#Pt5!sx$!$#P&=Q!#97/R!$#k/!#:g$V!uN$LO1S6WQ3oQ6VQ6W!t7%XO4S6Y!#8y%!#8>$e!#\,$7WS6Zg0285Q19!#=m,!}X'3O1S6[!#cu6!vS+;Q2CO1S6\O1S6]!u`%^!uk,_O2S6`!sh6!#9G-aO2S6bn010!s#$20000S6!#>L2O7!#9U0UO2S6d!#9U16@O2Q6d!#9U3U!#9UAY!#9U'e!#9U/UO1Q6eO3dg028bQ!#8w%t!#<c8!#8A-6F!#@w&O4Q6GQ!#7[&6JO4fpf0foQ2Hfn!$Mp,!#6@$0!wc%Q6[!#6m%6@Q4cQ6V!s2$XO3O3!s?-rO3!vU-101Q6cg02:OQ6[Q6?Q6_Q6aQ3y!x}$X!};&6_O2!s1'aO2O9O4Q5JQ6[Q2e!#yj$f0!u{%2eQ6[f0O3S6f!s3$f!$R}~!$R}iofp!$R}$!#;f;!#;1$7Q46!#=I$6GQ4>!#x\Co!#x\+5bQ49!#=C0OO2S6g!t<7{Q4!#=}&hQ4lQ4H!s^/NO2S6i!sR&5!#xQ'!t'$!#=zAk!s|&jQ5kQ45!#=z-6I!#VB'6k!#=}4!sj,!#@C$S6l!uJ$C!th/MO2S6m!vL'n!#@0+O4O4fs!zf%f1Q6`Q!}s3frQ2Hfq!$V5-i2E2KcpB112Ef1!ys+Q2fO3!#dl+6Zg02<@S6n!#Ug$!#^8-6oQ6oO2S6pO1S6q!#e5$6r!s`'p!~>$S6s!#e7%6sQ6r!#f5'<]Q6pO1f0O4Q6s!#Rn&s!sc'n!$QK$S6t!sl$g02=>S6uQ2JQ1Df2f1O3S6v!%MO'6wQ!sC+1!|-%xO!uK+n!$Ah$S6y!ta&z!ta'z!s],3f2O3S6{!sz'g02=W!tT%f1n20!vn'1!vo$!$K_&!s+%1!u6&6w!vn$!#QT$1f0Q!vA$!t{%|!t9+!s<%O3S6}O1g02>8!}{~!}{kqfrOLS6~!}~F0Q3~!}~&iQ5n!}~DqO2S70O2S71!~+,H!~+1QO2S72!|B:!#3<$S73!#3?'!s^+PO2S7!$:I&6l!#b:'75O4O4S76!~2C?!t&&7Q6mQ4nO4S78!~5-h!#J}'7!s}$:!~836!#OR$5O4Q6gQ6k!}d%S7;fuQ6`ftQ2Hfs!$d|2!#8Y$oO2O1O!$G}$Ei2F1H!s1$F!s7%!z7$E!}n,4Y!}n0q!{Q%7<!}E,!}V$7=!{b&7=Q7<!{Q+>W!}E,7=!}E4t!~u%6v!|~&7>Q6x!sC'y!t$&?!t$'?Q6{!t$+?9!|S?i2G1m!uA$Gi2H1n!s1$H!tN&7>!|W$G!s+$HQ6|Q6}!#E0/6~Q!vg%b!vg2!#E09!#Dp:!s;-4~O1S7@!#A@%7A!#D_,7BO!#Dr27C!#Dr%7CO2O3S7Dg02?YS7Eg02@ES7F!#Dx5!sn$!#Dx+2BQ7@O1S7G!sI&7G!sD$5`O4S7H!#VP/!zn/!z&871!z&4fu!#VM6;Q6=O1S7I!uD+2S7J!zN4!#Ch/7DO2S7K!#Ch2bO2Q7K!#Ch27D!#Ch@!uP$O4O2S7L!#Ch-!s^$7L!#Ch$A1S7MQ!%^6$!#Cn=!s+/4PQ4O!#4,%gQ6I!#4,CrO2O2S7N!#4&+!~z&O!#3M+RO2S7P!w?'8Q72Q!~N%QO4S7R!$8_B!#5e$S7S!#5h&S7T!#3K,j!#?l&S7UO4S7V!xG373!tY%f0O2S7W!#5:$74Q!#4t$O4fvQ7JfuQ2Hft!#F?-i2I1t!|a$Ig02B^S7XQ7FQ70Q5gO3S7Y!s1$8!t1$Y!#QS'fqQ1uO2S7ZO2S7[!sJ8!#m5%70!#m5+7[g02CFS7\Q70!#m&,!su&!#R'17Zfqg02E6S7]fqO1O6O6O5Q5J!#l;C!$lZ,5O1S7^O2S7_O2S7`!#lO$7a!#lO77_!#lOD9!#lO4;!#lO~!#lO~!#lO+7^!#4K$bO!$_eL7b!#lIs!wp%c!$]m'7c!#lF~!#lFH!yB$!#lF~!#lFmrfs!$'H'!#3z-!#3677N!#3+1S7d!#3/8!#lCE!s52!#lC@!sG%6O1S7!%\K'S7!%\C,S7!%\=47!%\=47i!#<J&i!z}%j!#l;63O!#kr,!sl$!sR$k!#l85!tE$!#l8/7fO1S7l!#l8%7l!sb%mO5S7n!#l85!#8`',2raO2S7oQ7Q!#O}$!v{&!#YM4!#<O0p!#7K3S7q!#<R0jO2S7r!#<R17JO2Q7r!#<R3j!#<RAn!#<R's!#<R/jO1Q7s!#kk4t!#kk57mO3O3S7t!#kk&2raQ!#kg@7k!#kgD9Q48!#<a$74Q6l!#==Cs!#==$u!#==+>!{=%v!#==+SO2S7w!wt'TQ7PQ!#<@$x!#TkD!#>r$S7y!#>u&S7z!#=:+73!#U&&S7{!#Tn477Q7uQ4nO4!#>Y+|O4S7}O4O5fw!vu&7J!#kp$v!#kp$7~fu!#kp37qO2S80!#kp%tQ22Q6MQ1l!w>%7tfM!$'r82ra!$'n$Q56Q7tQ7_!#hz,l!#hz,7t!#hz/7lO2S81O2S82Q7`!sK65<!|%%2Q82!#hz+7m!#hz'!sD$!#=u081!#hz0!sg%S83!#hz%83Q81!#hz,7l!#hz'84!#hz&7^Q21Q1!$~k&7^!#hz-80!#hz87t!tQ$HQ7~!#hz47tQ7`Q1[Q84!$+lL!#?W,6O1S85O2S86O2S87!#?W$88!#?W786!#?WD:!#?W4<!#?W~!#?W~!#?W+8!#|m$89!#?WM89!#?Ws!wp%:!#?W'8:!#?W~!#?WH!yB$!#?W~!#?Wmsft!#?W'!#5>%vQ7oQ7xO4S8;Q2HQ7}O4fwQ7pfvQ2Hfu!#?;J2!#?%0!$+XE!#?3,8<!#>e,8=O!#>x28>!s95?!#?3%8?!zY%@!#?33b!#>h+!sg$!sM$A!#?-5!t@$!#?-/8<O1S8B!#?-%8B!sb%CO5S8D!#?-/!vS%!#9w47y!#?@&3s0eO2S8E!#Qq%BQ!#9f&7|O4!w3$!#T|5!s%'6\O1S8FO1S8GO1S8H!uy+2S8I!wj2O7S8J!#?c/8@O2S8!#U727pO2Q8!#U738@!#?c@!uq$O4O2S8!#U7/!s^$8L!#?c4u!#?c58CO3O3S8M!#?c&3s0eQ!#?d@8A!#?dDCQ44!#?d%2Q6h!#?dCt!#:]$!#U{,nO4O4S8OQ7o!x3'zQ7w!wu$O4S8P!#?WB!#A4$S8Q!#A7&S8R!#?W,7!#cS&S8S!#?W5SQ8N!#e3$!#@s&8TO!$DL$x!#?T&p!#?T$w!#?T$8Ufv!#?T38JO2S8V!#?T%u!#?T&k!w/&8MfN!#?U8!$&A$!#?V&8MQ86!#?V%57!#?Q'8M!#?Q/8BO2S8WO2S8XQ87!sK65<!|L%2Q8X!#?Q+8C!#?Q'!sD$!#?Q1W!#?Q0!sg%S8Y!#?Q&YQ8W!#?Q,8B!#?Q+Z!#?Q&85Q21!$[>+85!#?Q/V!#?Q88M!tQ$HQ8U!#?Q48MQ87Q1[Q8Z!#?QWRO1S8[O2S8\O2S8]!#?Q%^!#?Q8\!#?QD;!#?Q4=!#?Q~!#?Q~!#?Q,[!#6k$_!#?QN_!#?Qt!wp$`!#?Q+`!#?Q~!#?QI^!#?Q~!#?Qptfu!#?Q'!#69:8QQ8E!#P9%BQ!#5l&8TO4S8aO4fxQ8IfwQ2Hfv!#X&S!#?mI;Q17!#?:+b!#?G-!&6,48!&6,48e!#?m&e!zu%f!#Wz54~O!#?T-d!#?r&g!#?r6c!#?r3bO1S8h!#?r&h!sb%iO5S8j!#Wz5!#:_-!#9Q%!#?r,1eO2S8k!#?r$!#:{'Q2HQ!w8&!#X?4!#?Z0l!wW2O7S8m!#?Z0fO2S8n!#?Z18IO2Q8n!#?Z3f!#?ZAj!#?Z'o!#?Z/fO1Q8o!#?Z4v!#?Z6i!#?Z$p!#?Z+1!#?ZCg!#?ZDHQ4l!#?Z%PQ6j!#?ZCu!#:f$q!#?Z'5!#?Z%r!wy,8R!#XL+TO2S8s!|#$!#X=D!#A4$S8t!|b$h!$-&-7S!#{2'8uO4S8v!#?d3yQ8q!y'2S8wO4O5fy!vp&8I!#?d$x!#?d%xfw!#?d4mO2S8y!#?d%v!#?d&j!w9&8pfO!#?d:1!#?d-pQ8\!#X<,j!#X<,8p!#?i0hO2S8zO2S8{Q8]!sK65<!|C%2Q8{!#?i,i!#?i+h!#?i4z!#?i1!sg$S8|!#?i&|Q8z!#?i-h!#?i+}!#?i'[Q21Q1!%Xv&8[!#?i/y!#?i9pQ!#?i%x!#?i5pQ8]Q1[Q8}!#?iW7O1S8~O2S90O2S91!#?i$92!#?i790!#?iD<!#?i4>!#?i~!#?i~!#?i,~O2O3S93!#?iM93!#?it!wp$4!#?i'94!#?i~!#?iH!yB$!#?i~!#?imufv!#X<1!#6g-!s8&QQ8k!#?i$!#6h'S95Q2HQ8wO4fyQ8lfxQ2Hfw!#XXM!#?Z-!#?i0!$},$S96!#?0397!s958!#?C%98!zO%9!#?C550!#?C-!sl$!sR$:!#?C5!tE$!#?C/5NO1S9;!#?C%9;!sb%<O5S9=!#?C/!v2%!vS&vQ!%E7?!xB%!$Y1&9>!#9R4!vx$!#XE5;Q8GO1S9?!u|+2S9@!wG2O7S9!$]_099O2S9!$]_28lO2Q9!$]_399!#?Y@!uo$O4O2S9!$]_/!s^$9!$]_5w!#?Y59<O3O3S9!$]_'3s2!#?YB9:!#?YD5Q5!$E'$!vj$3O4S9!$]\B!%/k$9F!#?\'6IO4O4!{p4t!{p$h!$;s-UO2S9GQ8uO4S9HO4S9I!#?mB!#AG$S9JQ8E!#AJ%!#?m'y!$/T'9KO4S9L!y]38QQ9F!}D2O4O5fz!#?j&l!#?j$y!#?j$9Mfx!#?j39AO2S9N!#?j%w!#?j&i!wJ&9DfP!#?j:2!#?j,9DQ90!#?j,i!#?j,9!$Z|09;O2S9OO2S9PQ91!sK65<!|j%2Q9P!#?j+9<!#?j'!sD$!#?j09O!#?j0!sg%S9Q!#?j%9QQ9O!#?j,9;!#?j'9R!#?j'~Q21Q1i!#?j&~!#?j-9N!#?j89!$Z|&9M!#?j49DQ91Q1[Q9R!#?jV3VO1S9SO2S9TO2S9U!#?j%V!#?j8T!#?jD=!#?j4?!#?j~!#?j~!#?j+9S!#71$W!#?jNW!#?js!wp%X!#?j+X!#?j~!#?jIV!#?j~!#?jpvfw!#?j'!#6;-!#5R49>!#5R4S9YO4fzQ9@fyQ2Hfx!#XUM!#?j<!sS32Q!%Ld&S9!&qB,S9!&q<49!%6Y49!%6Y&9!%6Y$9!%6Y3!$FF'2BQ9!%6Y&9_!#@-6[!#@-29ZO1S9`!#@-&`!sb%aO5S9b!$vY;!#;Y<!xR%!#@$'c!#;U09!$a8%!w<&!#XY4!#?~0d!w[2O7S9e!#?~0^O2S9f!#?~19@O2Q9f!#?~3!%6qA!ug$!#?~$g!#?~/^O1Q9g!#?~4x!#?~6a!#?~$!%6n'3s3!#?~C!%6kE>Q6G!#?G$8sQ77O4S9!%6kBw!#:m$j!#?~+l!#?~69JQ8k!#?0$!#?~'VO2S9kQ!#?+$l!#XjC!#Ai%S9mQ8E!#Al%n!#?~+8Q!$2@'9o!#qP49>Q9j!#AO$!#AB'pO4S9qO4O5f{!w+&9!$fk$fz!#@%%rfy!#@%4eO2S9!%6y&x!#@%&h!wM&9hfQ!#@%:3!#@%-hQ9T!#@%,h!#@%-h!#@%0`O2S9tO2S9uQ9U!sK65<!|e%2Q9u!#@%,a!#@%+`!#@%4t!#@%1!sg$S9v!#@%&vQ9t!#@%-`!#@%+w!#@%&9SQ21Q1h!#@%%9S!#@%/!%7q99!%7q&9!%7q59hQ9UQ1[Q9w!#@%WjO1S9xO2S9yO2S9z!#@%%{!#@%8y!#@%D>!#@%4@!#@%~!#@%~!#@%,x!#7+$|!#@%N|!#@%t!wp$}!#@%+}!#@%~!#@%I{!#@%~!#@%pwfx!#Xm1!#5F%!#7_,!#;h%!#7?'9lO4S9~Q2HQ9qO4f{Q9dfzQ2Hfy!$2GP!#qU-!$2GB4x!#?S':0!#?`,:!#?q1O1S:2!s953!#@-%:3!zu$:4!#Y;53UO!#?m,!sl$!sR$5!#@35!tE$!#@3/:0O1S:6!#@3%:6!sb%7O5S:8!#Y;0~!#:H2!#9~-!#:N'!#@9'4!#@9':9!#:B&!#:?$9pO4!wF$!#Y;5!#Y>$FO1S::O1S:;!v++2S:<!wu2O7S:=!#@C/:4O2S:>!#@C2dO2Q:>!#@C2:4!#@C@!uw$O!sx$?!#@C-!s^$:?!#@C4y!#@C5:7O3O3S:@!#@C+4!#@CB:5!#@CDnQ6m!#?d$9GQ7S!#qv-!{_&hO4O4S:A!#?{3mQ8k!#?0$:B!#?~+WO2S:CQ9o!s]%D!#?~A!#Ai%S:EQ8E!#Al$:F!#?~,t!$2g':G!#?~7!#B,-xO2O2!#A^$!#AQ&:H!#Y5%|!#@2&d!#@2${!#@2$:Ifz!#@23:=O2S:J!#@2%y!#@2&g!w<&:@fR!#@2:4!#@2,:@Q9y!#@2,g!#@2,:@!#@2/:6O2S:KO2S:LQ9z!sK65<!|d%2Q:L!#@2+:7!#@2'!sD$!#@20:K!#@20!sg%S:M!#@2%:MQ:K!#@2,:6!#@2':N!#@2'xQ21Q1g!#@2&x!#@2-:J!#@28:@!tQ$HQ:I!#@24:@Q9zQ1[Q:N!#qyW~O1S:OO2S:PO2S:Q!#@2$:R!#@27:P!#@2D?!#@24A!#@2~!#@2~!#@2+:O!#7'$S!#@2M:S!#@2s!wp%T!#@2':T!#@2~!#@2H!yB$!#@2~!#@2mxfy!#@2'!#6M4!#6'-:9!#6'&!#6$$:HO4S:UO4f|Q:<f{Q2Hfz!$2dP!#@2L!s;$4wO1S:!&M3'S:W!#?l-XO!#@#3Y!s95Z!#@:&!&LN$:[!$ch6;Q3TO1!#@?/Y!#@?&\!#@?6X!#@?3WO1S:]!#@?&!#ZW$:^O5S:_!#YL5!#;F-:BQ:C!#:g2!#@?'5!#@?+`!#@?+!#TO$!wS&!#YL4!#@/0a!wr2O7S:b!#@/0[O2S:c!#@/1:<O2Q:c!#@/3[!#@/A_!#@/'d!#@//[O1Q:d!#@/4z!#@/6!|^$S:e!#@/+5!#@/C\!#@/C5nQ6i!#@/%kQ7y!#@/5j!#?P$f!#@/2:EQ8k!#?9%g!#@/+XO2S:hQ:GO!$2pD!#AR%S:iQ8E!#AU%!||/2!#AU'j!#@%AyO2O2!#Ad%kQ!#AW,lO4O5f}!vp&:<!#@+$|!#@+%mf{!#@+4bO2S:n!#@+%z!#@+&f!w9&:efS!#@+:5!#@+-eQ:P!#@+,f!#@+-e!#@+0]O2S:oO2S:pQ:Q!sK65<!|Q%2Q:p!#@+,^!#@++]!#@+4o!#@+1!sg$S:q!#@+&qQ:o!#@+-]!#@++r!#@+&:OQ21Q1f!#@+%:O!#@+/n!#@+9!zW$5HQ:m!#@+5eQ:QQ1[Q:r!#@+W8O1S:sO2S:tO2S:u!#@+%v!#@+8t!#@+D@!#@+4B!#@+~!#@+~!#@+,s!#6p$w!#@+Nw!#@+t!wp$x!#@++x!#@+~!#@+Iv!#@+~!#@+pyfz!#Y81!#7/-:gQ:h!s2'`!#@++O4S:yQ2HQ:lO4f}Q:af|Q2Hf{!$3#P!#Y8N!#?|-!&=H,S:{O!#?i3|!s95}!#?|&}!zu%~!#?|62!%i~$;!$3U/!st$2O3S;1!#@#6{!#@#3zO1S;2!#@#%;2!sb%3O5S;4!#@#/!v`%!s2&!#9v,!#9V$!#:h1!#@,'6!#@,';5!#@,-!wN$!#Y@5;Q::O1S;!$6l+2S;7!wu2O7S;8!#@/0~O2S;9!#@/2aO2Q;9!#@/3~!#@/@!uo$O4O2S;:!#@//~O1Q;:!#@/4{!#@/5;!%bj$;;!#@/+6!#@/B;1!#@/C6IQ6g!vo&<Q:CQ8Q!#@2473O4S;=!#r84:iQ8k!#??$!#@/'YO2S;>!|D-!#?L';?O4S;@!#@CB!#Af$S;AQ8E!#Ai%!#@C-P!#Ai&;B!#@CAz!#@C$7O4S;CQ!#Ak'O4O5f~!#@@&a!#@@$}!#@@$;Df|!#@@3;8O2S;E!#@@%{!#@@&!wJ';;fT!#@@:6!#@@,;;Q:t!#@@,e!#@@,;;!#@@/;2O2S;FO2S;GQ:u!sK65<!|j%2Q;G!#@@+;3!#@@'!sD$!#@@0;F!#@@0!sg%S;H!#@@%;HQ;F!#@@,;2!#@@';I!#@@'sQ21Q1e!#@@&s!#@@-;E!#@@8;;!tQ$HQ;D!#@@4;;Q:uQ1[Q;I!#@@W!~G$5!#g}%S;JO2S;KO2S;!&AC%;M!#@J7;K!#@JDA!#@J4C!#@J~!#@J~!#@J+;J!#7;$N!#@JM;N!#@Js!wp%O!#@J';O!#@J~!#@JH!yB$!#@J~!#@Jmzf{!#@J'!#6T-!#5n-!#5N$!s2&5!#@P/;PO4f~Q;7f}Q2Hf|!$3_P!#YPO;Q1|O1S;Q!#?w';!%qO-;!%qO3S;T!s95U!#@R%;U!z}%V!#@R6`!#@J-!sl$!sR$W!#@J5;S!#@J2;RO1S;X!#@J&X!sb%YO5S;Z!$3q;!v{&<!#@D,!#@>,7!#@>+[!#<G$!#<6&;?!#Tn$!wN&!#YK4!#@B0\!wm2O7S;]!#@B/;VO2S;^!#@B1;7O2Q;^!#@B2;V!#@BAZ!#@B'_!#@B-!s^$;_!#@B4|!#@B6Y!#@B$`!#@B+7!#@BCW!#@BDlQ7!$cr%;aQ:hQ8t!#@B57O4S;b!#@B4;AQ8!#Z%%!#@B'ZO2S;c!sG&:`!#?K-d!#Y\D!#Av&eQ8E!#Av%!#@?-!$Nd%;f!#r_C{!#@?$SO4Q!#Ax';5!#Ax-gO4S;hO4O5p+01@!w:&;7!#@S$~!#@S%if}!#@S4]O2S;j!#@S%|!#@S&d!w[&;`fU!#@S:7!#@S-`Q;K!#@S,d!#@S-`!#@S0XO2S;kO2S;lQ;L!sK65<!|s%2Q;l!#@S,Y!#@S+X!#@S4k!#@S1!sg$S;m!#@S&mQ;k!#@S-X!#@S+n!#@S&;JQ21Q1!&p`$!#;W%!#@S+j!#@S9`Q!#@S%i!#@S5`Q;LQ1[Q;n!#@SY!'6S$S;oO2S;pO2S;q!#@N%r!#@N8p!#@NDB!#@N4D!#@N~!#@N~!#@N,o!#7?$s!#@NNs!#@Nt!wp$t!#@N+t!#@N~!#@NIr!#@N~!#@Np{f|!$4+7!#5N%aQ:hQ!#;{'!#7o%;dO4S;uQ2HQ;hO4!#5[$;\f~Q2Hf}!$4/P!#@N-!#YuB!#@I-v!#?{-wO!#@63x!s95y!#@I&y!zx%z!#@I6RO1S;{!#@-,x!#@L&|!#@L6w!#@L3vO1S;}!#@L&!#[0$;~O5S<0!#@L/!v^%!w96eQ8E!#:v+!#@R'8!#@R'<1!#:{$!#:j&;gO4!wL'!#Ys5!s%$6]O1S<2O1S<!&H?+2S<4!w{2O7S<5!#@_0zO2S<6!#@_2\O2Q<6!#@_3z!#@_@!uz$O4O2S<7!#@_/zO1Q<7!#@_4}!#@_6~O3O3S!'Q1$!{q%8!#@_C|!#@_DhQ7!&-4%;>!{Z+!#>a%!#@\$!$Uc$<9!#@\3eQ8k!#?[$!#@\'[O2S<!sG':`!#?h'<;!sk%<!#@_A!#B;&<=Q8E!#B;%!#@_,!$OE&<>!#@_C|!#@_$yO4Q!#B=';5!#B=,<?!#Z-$p+01A!#@\&\Q4rO3!yl&HO5S<@f~!#@_3<5O2S<A!#@_%}!#@_&c!w[&<8fV!#@_:8!#@_,<8Q;p!#@_,c!#@_,<8!#@_0}O2S<BO2S<CQ;q!sK65<!}-%2Q<C!#@_,~!#@_+}!#@_3<B!#@_1!sg$S<D!#@_%<DQ<B!#@_-}!#@_'<E!#@_'oQ21Q1c!#@_&o!#@_-<A!#@_8<!u6$5HQ<@!#@_4<8Q;qQ1[Q<E!#Z4\;!#Z4&<FO2S<GO2S<H!#@d$<I!#@d7<G!#@dDC!#@d4E!#@d~!#@d~!#@d+<FO2O3S<J!#@dM<J!#@ds!wp%K!#@d'<K!#@d~!#@dH!yB$!#@d~!#@dm|f}!#@d'!#6h:!#6W$!#<;&!#6F&<?O4S<L!#<>$AQ<!#<F&Hf~!$4dP!#@gL;Q1}!#@4'<M!#@A,<NO!#@T2<O!s95P!#@g%<P!z{%Q!%@J6!u/$!#@F&!sl$!sR$R!#@d5!tE$!#@d/<MO1S<S!#@d%<!$oz$<TO5S<U!#Z25!#;h:!#:{'!#@d'9!#@d+VO4Q<:Q!#;f$Q2HQ!wL,!#Z54!#@T0W!wk5O7S<X!#@W/<QO2S<Y!#@W1<4O2Q<Y!#@W2<Q!#@WAU!#@W'Z!#@W-!s^$<Z!#@W4~!#@W5<T!#@W$[!#@W+9!#@WB<R!#@WDjQ7P!#@W%c!#@W8y!#>6$\!wm3<=Q8k!#?S$!#@W'\O2S<]!sG&:`!#?`+^O!$4kD!#B0%S<_!|{/!sr&9!$OV&O4S<`!#@TA!#=#%a!#BE$!#B8';5!#B8+b!sp%c!#@Z&B!w:&<4!#@Z'A!#@Z%d!yH$!#@]4XO2S<e!#@]%~!#@]&]!wa&<[fW!#@]:9!#@]-[Q<G!#@],]O1S<f!#@`+[!#@`/<SO2S<gO2S<hQ<H!sK65<!}&%2Q<h!#@`+<T!#@`'!sD$!#@`1g!#@`0!sg%S<i!#@`&iQ<g!#@`,<S!#@`+j!#@`&<FQ21Q1]!#@`%<F!#@`/e!#@`9[Q!#@`%d!#@`5[Q<HQ1[Q<j!$gBWkO1S<kO2S<lO2S<m!#@V%n!#@V8l!#@VDD!#@V4F!#@V~!#@V~!#@V,k!#7I$o!#@VNo!#@Vt!wp$p!#@V+p!#@V~!#@VIn!#@V~!#@Vp}f~!#Z<1!#7Z:!#<,$]Q!#7<$S<qQ2HQ<c!#<0$BQ!#;i$AQ2H!#;q%!$59N!#@YB2!$MX,S<r!#@/4s!s95t!#@B&t!zg%u!$4z860O1S<v!#@J/s!#@J&w!#@J6r!#@J22YO1S<x!#@J&!$pC$<yO5S<z!#@J/!vR%!s2&!#:,6<a!#:w+!#@P%!&pJ$!#;'&{!#@Q%b!#x+$!wA%!#Z15;Q!#Z%$!$82+2S<}!wh8O7S<~!#@V0uO2S=0!#@V2WO2Q=0!#@V3u!#@VAz!#@V&=1!#@V/uO1Q=1!#@V3p!#oW,!#@Y/yO3O3S=2!#@Y&!v7$Q!#@ZAw!#@ZC73Q7w!#@Z$<:Q;[O4S=3!#@]28QO!%$?5<_!{~+!#@Z']O2S=!&V4&:`!#?f,=5O4S=!&V4B!#B6%S=7!#@]8k!#B9&=8!#@]A~O2O2S=9!#BK$!#B>';5!#B>'=:!y\%!#@Z$C!#@Z&W!#@Z'B!#@Z$=;!yO$!#@Z4~O2S=<!#@Z$!yj&!#@]$\!we'=2fX!#@^8!{>%!#@_'=2Q<l!#@_,\!#Z>,=2!#@\0xO2S==O2S=>Q<m!sK65<!}<%2Q=>!#@\,y!#@\+x!#@\3==!#@\1!sg$S=?!#@\%=?Q==!#@\-x!#@\'=@!#@\'kQ21Q1\!#@\&k!#@\-=<!#@\8=2!tQ$HQ=;!#@\4=2Q<mQ1[Q=@!#Z>\<vO1S=AO1O1S=BO2S=CO2S=D!#@i$=E!#@i7=C!#@iDE!#@i4G!#@i~!#@i~!#@i+=!&'L$=F!#@iM=F!#@is!wp%G!#@i'=G!#@i~!#@iH!yB$!#@i~!#@im~!#N@$LS=!#6p&!#6|-!#6>7=9Q!#<Q$]Q=:O4S=IO4S=J!#<W$CQ!#<0$B!#<0%A!$5aP!#ZMN!':&,=K!#@c,=LO!#@v2=M!s95N!#A1%=N!{/%O!#A156!$g~/!sl$!sR$P!#A%5!tE$!#A%/=KO1S=Q!#A%%=Q!sb%RO5S=S!$5Y;!#<F4!#;='!#@{+1!#@{&O4S=T!#<c$!#<%$UQ2HQ=JO4S=V!wV%!#ZT5!#A#-=W!wu8O7S=!#ZW0=OO2S=!#ZW3}O2Q=!#ZW3=O!#A#@!uw$!#A#$!#ZW/!s^$=Z!#A#7A!#A#5=R!#A#$[!#A#,!%t;C=P!#A#D7Q8s!#A#%]!#A#%\!#A#3t!#A#6=7!#A#4^O2S=!#Z[,!#@0,^!#Z[D!#BX$S=!#Z[8!$Pv%O4S=!#Z[A!~I%2O2!}v%!#B`';5!#B`-a!#@|+D!#@|&}!#@|'C!#@|%b!yL$!#@|3=XO2S=c!#@|+A!#@|&[!wb'=[fY!#@|;!%te-=[Q=C!#@|,[!#@|-!#ZZ0=QO2S=dO2S=eQ=D!sK65<!}7%2Q=e!#@|+=R!#@|'!sD$!#@|1d!#@|0!sg%S=f!#@|&fQ=d!#@|,=Q!#@|+g!#@|&=BQ21Q1[!#@|%=B!#@|/c!#@|9!#ZZ&=b!#@|5[Q=DQ1[Q=g!'7w8=HQ!~['!~<:!#739;!#7602!#6v8!s2,!#jC-=!&\P4=!,9g4=j!#6t&j!#5d$kQ7EQ!&q}+!#6N-i!#6N+!sA3h!#6i21MO1S=!&\X&=!&\X$=mO4S=!&\X0!#5w$!s2&8!|+0,1qO2S=oO2S=pQ=I!#PJ&!#6A42Q!'7Y+O2S=q!#6A9!#6>0kO2S=!&\h2=WO2Q=!&\h3=k!#6>A!&\h'=!&\h/!s^$=sO3dQ!&r7F!#5&$!#98'^O4S=t!v?-`Q7WQ!~p%!~n%!ua%C!ua&B!ua,!~f&IQ!&oi$!#7J/!&]w$=uQ=o!}P'u!#HS1uO2S=vO2S=w!sL8!}X$lO2S=xO2S=yQ=w!sK65<!xi%2Q=yQ7\!~C'!&Y@+=!&Y@4=x!~C2!&Y@$=z!~C'zQ=x!~C/!&Y@'!sm1v!sG$7]!y]$!&p}+g02EWS={!'>~$F5p,2rag02G!v<$5`O2S=|O2S=}!zG$J!sN%HKS=~Q19f0g02I0S>0Q19g02IUS>1O2S>2O3g02J:S>3!&]1&3i2J1b!wL$JQ!t?$!zv-!+Q`$>4!t3+Q!t-$Q=}Q!t&$!+\P$Q!st-!so-D!'3b&!&em$>5Q!+Zv$!sl+!#SR$0O2!ss%Q>4O2S>6!sw1i2K1z!s|$K!tm%!s@$!t_2f0Q!s^3!uH0!s>+!s^+f0!sS62c!sS0O2!t+%!t@%>6!v[$Kc!sD'6!vG&>5O2g02MQ!s?,1JQ>5!z]$Q7]Q>5!sT%!uq3!sM&=!$1Y$!u73e!w84!sG4>1g02OBO6!#<_$!tv%5gO3S>7Q5=!s6%!&xA%!tO2>7Q>2O3S>8!v;0e!#KD~!#KDjp+01@p+01A!#e5'!#4,1=p!#4,%S>9!#40?!#:p3!#~=05!#Iw4>:!#:%%>:O!v_$;g02P!&o?&!'t;$!#9e$5MO1S><!#:',2!&p$21!'\t&5`O3S>!%~'&!u''!w`+!#6<9!#8w/>;O2S>!%JP2=qO2Q>!%JP3>;!#8w@>!%|m'>!%JP/!s^$>?!#8wJ!s+/7SQ9!%b|%=4!#zw'!#9;&!#9U/!#a25_O2S>@!sG&:`!#F=+!#G-C!#H_%S>A!#G-8h!#H_&=p!sa0!#G'4A!#G',!#a%,!#Hd'!#;6&Ef0!x-%!ww%C!#;55!},/f0!#8A&QWS>B!#G$%B!#[s$!+=}-~O!'XK+f}!s3/|!s3/{!s3/z!s3+!+:3'!+88M!+7~'!+6r-!'\@+!+6j'!+5<-x!tM/w!s3,XQ1]fv!+5<NS>CfVfp!#^T/G!#^T4I!#^T~!#^T@!#^=S1NO2S>DO!&:3&!#][S!#]X'1N!#]@~8!,0S$!zG/JQ1OQ2ig02SDS>EQ>C!#FF$O4!wg0H!wg5J!wg]!wd3EQ1Df1O2S>!wn-!#axD3O!wF'TO2S>GO3S>Hg02U0S>I!sJ'!sP'>DO3!'vB&BQ7AO1S>JO2!wz+!wxA!#@s&DQ1Jf0!t?&K!v]$!s6$NO2Q!su%!w|%!+fT$O1!w{e!tE'U!wr+Q1n!#CG$LO3!#Bq%>L!to$!xK'E!xK$f0O4!#BA$f1Q1Uf0O6!sI,D!xn&UO4Q!#4L'E!s;'!~<0x!~</S>Mf0fr!y30J!y35L!}t~!}tm>G!}igT!}i~!}i/E!}i,UQ2iQ>EQ>M!}d8K!wW5M!}dl!}Z[aO2S>NO3S>OQ!}U+>H!$bY&{!}B\!t#$PQ1JQ>K!sn&!};{b!wD&<fO2S>Q!}6,QQ!}6/H!}66b!}61!#s<%1b!}6/!,bI&!,u;-ofz!}61Rf0ft!x]0M!x]5O!}6~!}6nN!}6ga!}6~!}6/H!}6,b!}6'R!}68N!wW5P!}6~!}6B5xO3S>S!}'-!}J'!#L5$!}'W21O2S>T!}'$P!sn&!}'z!'wn$!w9%1o!#;@$U!}0,U!}00K!}0522!}01J!#}F%2!}0/K!s;'Q6Mf0fc!x=0P!x=5R!|n~!|nA5z!|9S5|!|'~!|''K!|'+!#kg$>EQ6!#:;8Q!vl5S!|'~!|':!#9z-S!#DF+20O1S>V!{}Uf0!{r$TQ!sc%!{ry!#bx&!#oj%m!{s%W!{s,W!{s0N!{s4p,1q!{t1M!#Z$%1qO4g02UWQ!#[l~!#[lhL!u/$!'tUF<_!#Vj+`O2S>X!#WQ$!s;+hO2S>Y!#W^?!#Vq'=]!#Vq%Z!#Wo4jO2S>[!#V~&`!s?,bO2S>\Q=_!#W|G>@!t1&]!#W|7!s|+cO2S>^Q>A!#X1HLO2S>_!#X4&!sl+iO2S>`!s\&;!+~;,aO2S>aQ=7!#XN-P!#]O0O!#XV%N!#~c,>bg02WCS>cQ!-@J%2W]S>d!s4%Q!s/~!s/8>Q1>!s/$@Q1@!sA1C!s%$sQ2J!#]|G!wg,^!wg&e!vL+22O2S>f!yo12:O2S>g!yoI!s[+0O2S>h!t0&i!y|42<O!'pd&!yy-24O2S>j!su51eO2S>!&B>%>l!z?H!s{+1O2S>!&'H%!zI?25O2S>n!tL6fO2S>o!tL&p!zgI^O2S>q!zg32;O2S>r!s\&!zg-23O2S>s!tK6dO2S>t!tK&u!{,/b!{,1a!{,&`!#eV-?Q2@!#k,$=o!#57+fAf@f?!#5=-Q>qf>!-C>-!#5N`!-C|$f4OOf!#m%,f2Q2Hf0!#bM,!,Ye$!,wP+0O3S>v!s;$!,pq+!s;$w!s;$wQ1If!yr$x!s6$qf2O1!s0$!-2U$!vd$yQ!,i_'0!#8b,S>zQ1s!#8D%!#d0$_O!-2E$2X7S>{f0!#7G'O2S>|!s~$H!sm'!-49&Q1pf1O!-44/S>}!$<l$Q1u!xj&Q1t!s0$Q!-3e$!s$7i2L2m'pB012LO2i2M3ap!+ky$MO2i2N3fc!sD%NO2i2O2F!'jq$OO2i2P2t!#AS$PO2i2Q2t!#=[$QO2i2R2t!#;l$RO2i2S2t!#sD$SO2i2T2a7!s4$TO2i2U2a!sl%UO2i2V2a!sl%VO2i2W2a!sl%WO2i2X2a!sl%XO2i2Y2a!#gN$YO2i2Z2a!$'R$ZO2i2[2t!sB%[O2i2\2t!sB%\O2i2]2t!+$G$]p+01jQ!#6[&!#6M~!#6M~!#6M/\!}Y&~Q!#3s&!~:+9O2S?0!#6@P1oO2S?!+$$$S?2!#6@'!#3C':`Q>sQ!~p'!#5c8>i!#5H7>jQ!#6C$!#4uD]O2S?3!#4u&>!+4G&;5Q>fQ>e!#4=-a!#4=0`!#4=%_!#4=Dp+02;!#4@3?3!#4@~!#4@?!#41$!#3z$!#3p2!#3e$!#3R4!~S$sQ!#3=$!~o2]!~o+]!~o>!|%$L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&XO!}q+!s-$ZO!}e+!s-$\p+01i!}Q~!}Q9!}Hwa!|K&4Q!#?p%!}H,8O2S?5!}HRnO2S?!+1k%?!$@\+!{{+:`!{{/!}H9?2!}H9!~$'!}HE\O2S?8!}H'?!$C8&;5Q>mQ>~!}H/`!}H1_!}H&^!}HI!#4i$!}K38!}K~!}Ku]!}K>\!}K+\!}K~!}Kap+01h!}C~!}C0!}:w!#Q\$S?9Q!#:j%!}:,7O2S?:!}:RmO2S?;!s{&<!}:+!{m+:`!{m/!}::!$dM8!}r+!}:E[O2S?=!}:+5!sO&;5Q>hQ?4!}:/_!}:1^!}:&]!}:I9p+028!vL$!}=1=!}=~!}=u\!}=>[!}=+[!}=~!}=Y!#J-'!}9~!}0q>]Q!#:A%!|w,6O2S?>!|wRlO2S?!+Dt%?@!|w,5!|w-!{R,!|w:<!|w9!}W'!|wEZO2S?A!|w+:!|w,?1Q?9!|w/^!|w1]!|w&\!|wI!|r&+026!|w1A!xr+!|~~!|~s[!|~>Z!|~+Z!|~~!|~Qp+01c!|ry!|inZQ!#9p%Q>n!|\RkO2S?B!|\&C!|\,:!|\,!{7-!|\:@!|\9!}<'!|\EYO2S?D!|\+!%lm,?6Q>]!|\/]!|\1\!|\&[!|\I!|W&+025!|\1D!#iy++020!|_~!|_qZ!|_>Y!|_+Y!|_~!|_Ip!#aM$!|Wn!#DCu=!%[B%?EQ!#9X%Q>j!|_I>[!sa&F!|R,!&7n,!{,-!|R:C!|R8!}2+!|REXO2S?G!#X_'!#gU&;5Q?;Q>Z!|R/\!|R1[!|R&Z!|RI!|M&+024!|R1G!|R/1op+01n!|U~!|UoY!|U>X!|U+X!|U~!|UAp!#]]$!|Me!|Dv<!#wZ%?HQ!#9@%Q>s!|DJ`!sa&I!#W[+!zw':`!zw/!|D:F!|D9!||'!|DEWO2S?J!|D+!#rA&;5Q??Q?E!|D/[!|D1Z!|D&Y!|DI!|?&+023!|D1J!|D0np+01mp+01l!|G~!|GmX!|G>W!|G+W!|G~!|G9p!#\T$!|?\!|6w:!{S&K!#8|&Q>f!|6JY!sa&L!|6,!zi':`!zi/!|6:I!|69!|n'!|6EVO2S?M!|6+!#x^&;5Q?BQ?H!|6/Z!|61Y!|6&X!|6I!|1&+022!|61M!|60!|1%p+01kp+01j!|9~!|9kW!|9>V!|9+V!|9~!|91p!#[K$!|1S!|$v;c!{E&N!#8`&Q>m!#L7QgO2S?!+Q&%?P!|5,!zh':`!zh/!|5:L!|59!|m'!|5EUO2S?Q!|5+f!sO&;5Q>[Q?K!|5/Y!|51X!|5&W!|5I!|0&+021!|51Q!|50!|0-p+01ip+01h!|8~!|8iV!|8>U!|8+U!|8~!|8%p!#Z\$!|0J!|#w>!{7&R!#8Q&Q>h!|#@>p!{a,f!{a,!z<-!{a:P!{a9!|A'!{aETO2S?S!{a+m!{a-`Q?N!{a/X!{a1W!{a&V!{aI!{\&+020!{a1S!{a0!{\3p+01gp+0!&v'$!{d~!{dcU!{d>T!{d+T!{d|!t+%!{\B!{Sv:!$<D%?TQ!#7o%Q?1!{SAl!{S,m!{S-!z-,!$,T9p!#]G8!|3'!{SESO2S?U!{S+!&U|,>YQ?R!{S/W!{S1V!{S&U!{SI!{N&+01o!{S1U!{S0!{N9+0!$I]c+01[!{V~!{:+!{V:S!{V+S!{Vt!s|%!{N9!{EwC!{E&VQ!$BQ%Q?6!{EAu!{E,!&vH,!yx-!{E:l!{E9!{}'!{EERO2S?W!#ef'1!{E,?OQ?T!{E/V!{E1U!{E&T!{EI!{@&+01n!{E1W!{E0!{@9+0!&T0$!{EaZp+01Y!{H~!{+&!{H:R!{H+R!{Hl!st%!{@0!{7v9!$K}%?XQ!$L0%Q?;!{7Ae!#dK+1!{7,!yj-!{7:u!{79!{o'!{7EQO2S?Y!{7+6!{7,>oQ?V!{7/U!{71T!{7&S!{7H!{2'+01m!{71Y!{70!{29+0!&B`$!{7aYp+01Xp+01W!{:~R!{:>Q!{:+Q!{:d!sl%>c!{%y!'V@%?ZQ!$Q@%Q??!{%A~!{%,6!{%,!y\-!{%:e!#H-8!{a'!{%EPO2S?[!{%+;!{%-kQ?X!{%/T!{%1S!{%&R!{%I!#ba,!{%1[!{%0!z|9+01b!{%e!z|%p+01Vp+01U!{+|Q!{+>P!{++P!{+\!sd%>c!zsf>A!$]p&Q?B!zb@?4!zb,;!zb-!y=,!zb:~!#6e8!{B'!zbEOO2S?\!zb+?!zb-tQ?!#t2/S!zb1R!zb&Q!zbI!#a5-!zb0\!zb0!z]9+01a!zbe!z]-p+01TOO!uM2!zeV!$[3$p!#>q,!zp4P!zp>O!zp+O!zpT!s\%!#>r/!z_R=_!$V&&Q>[!z_A9!z_,?!z_-!y:,!#WK9!$cn8!{?+!z_ENO2S?]!z_+B!z_-!$kq&!z_'R!z_1Q!z_&P!z_I!#__-!z_0]!z_0!zZ9+01`!z_e!zZ-p!yh$O!uM:!zbI!sT$!ze3R!ze;O!ze>N!ze+N!zeLp+01@!z]$!zTS7!$S6&Q>`!#=q@]!zT,B!zT-!y/,!zT:9!zT9!{4'!zTEMO2S?^!#VL'[!zT-!$tE+!zT%Q!x,1P!zT&O!zTI!#^R-!zT0^!zT0!zO9+01_!zTe!zO-p!yW$O!uM:!zTMP!zT3Q!zT;N!zT/!$ix7p+01AO!$i{/!zz0M!zz+M!zzD!t@$Q5R!zi&>b!wa?!#Z`-!wa/>_!wa0!w\9+01^!wae!w\-p!vd$!#@M&!wa/!$yJ5O3S?_!vD$!$oV'!sH$O3S?`!s>$!$oY'!s>+!&'\$w!%%<&O2S?b!x@,O!x@3PO2S?c!~U$!%%p0!$oh%?d!xY,!sC%!|e'e!x_${!sX&!vh&O2S?f!xr+!st'!xu2@!xu1S?g!xx0L!xx+L!xx&S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?pO2Q2c!y'%O2Q?_eQ5RQ?`Q?pfn!s1$aQ?ofj!s1$bQ?nfrQ5R!v;-?mfw!sC$cQ?lfv!s1$dQ?kf0!s1$eQ?jfy!s1$fQ?i!sb$!u`+Q!&sm2!%^~1!sA1=A!%_/2!s$1!%VO,!07j2!t<%4KQ2<O4fVfUO4Q?f!ua%gQ?hfxf!$xE'!s$S!%-x~!%-xfQ>bOMeO5i2^2STpB212^!s+$Fi2_4FRhi!s4$_!s@1`3PAD!s3$`!s?1a3DIG!s3$a!s?1b3LOW!s3$bODi2c3sfE!s5$cODODi2d3sf!%3f$dOD!s-~!s-,!tM%!,o{/n0112J01!-&`$f0!%6+%!sP%JOD!sx;!,w,~!,w,ihfi!/V%-H!/8>3!/89P!+em&fhO2!/_m:OOflQ2FfkQ2Hfj!#7,,4ei2e2LU!v[$ei2f3LZB!s3$fi2g4SSP!#:7$gi2h4SSP!$z_$h!,rm$!,rk'10121!,|@,Fi2i3VAA!s3$i!sSEj2BY!s2$j!sRC!s+$^!sL+1!sL>_!sLCi2k2WM!s2$k!sREl2MU!s2$l!sREm2MI!s2$m!sR=i2n2Hr!sL$ni2o3FOK!s3$oi2p3FR!tf%pi2q3APC!s3$qi2r2HS!s2$!s_%`!s+$!/Nh$bi2s2F!tE%si2t2_!,ya$!%%_$Mi2u3pad!s3$ui2v4dig!/'p$vi2w4j128!s4$wi2x3ahi!s3$xi2y3alo!s3$yi2z4l10!,x-$zi2{3plp!s3${i2|2pl!s2$|i2}2z!tb%}i2~3s2!t6%~i303pfxpB0130i311!u;$31i322s!tu$3!z'%Gi332fc!s8$!%&H$Oi343x3!z<$34i353x3!w4$35i363x29!s3$6i373x!u@%37i383x27!s3$8i393x!%G'$39i3:3x!%C2$3:i3;3x24!s3$;i3<3x2!tC$3<i3=3x2!tb$3=i3>3x2!tP%>i3?3x!-+g$3?i3@3x1!tC%@i3A3x1!tC%Ai3B3x1!tC%Bi3C3x1!tC%Ci3D3x1!tC%Di3E3x1!tC%Ei3F3x1!tC%Fi3G3x1!tC%Gi3H3x1!tC%Hi3I2x!ul%Ii3J2x!tN%Ji3K2x!tM%Ki3L2x!tL%Li3M2x!tK%Mi3N2!/Kd$3Ng02Yn!#5|72RB!#6%'3!0VG~!0VGzUeo").
Qed.
End PrintfCore.
End CANSEC1.
