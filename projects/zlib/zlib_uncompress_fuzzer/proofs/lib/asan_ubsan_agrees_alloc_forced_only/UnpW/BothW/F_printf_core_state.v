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
Ltac2 kr_t_F_printf_core_state () := KReplay.lz_vm "#$bvI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common7ctx_all!u|<4unit!tm~!tmA4finv!tj25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zP>Z01!s`>tC9!ucySpec6Prelim7zlength!uR82eq00!tSz6C!vw$<P!w2%model9conv_type!up~!up'4znthK!}'C1!tX{LibA5ExecF4evtF!{>~!{>&4BImg5bsegs!uJz3Lib6MState2MS!t3~5Frame3mkRC!#8_?7Z_to_bv!|r<3add!}U@3!sD@2!yUD2!|L~mon8PropExec7seg_rom!w;~3Mem7mem_inv!xJ~!xJ%5munch!#8;~!#8;=1W!uV~!uV&wmono!t5~4Step8rw_cells!vg~!vg?8hi!tN&!~j~!~j%stk!{b~3Mem8bytes_at!#;W~on<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_ssp!#6J;4list02I!yZ~Cells4cell00K!t6~!t6-1!w'~!w'59ssp_guard!w,B1!#31~!#31=9zb_!#E`7!to,3nat00C!#<a;!se%!~d~3Arr;u64s_!t9~!t9,4u64s!ue23Nat3mulK!vC@2!sEA!xR~!xR'=!#IM%zfacts?!#IN'_range!tN~!tN8<!tN,ty!#LX8or!yq4!s@%8eq_ind_r!#CP~!#CP,6v_addi!#V]@3Sem2w0!#F|@9bv_signedK!#Y,C1!sqAD!#Go%_obligation_1K!#PA:!ssB;bv_un!th%!#A8~StepD!t7'_!u8'add!#Lm~!#Lm$6w0_lit!x3E5alu64K!sN@5Instr5aluop01!#\fH4sext!zp~!zp/8alu!zr%!t>y!#S1$StepF<sf_evtF_step!vTHinstr08K!vTItree02!sSO!wV<!#_{A:fetch_word!#^1<bool!#cX-!sF82!tPZ8is_ec!#_Y?prod!#bU<!w-6!tz>!sr$!z|CDecodeC:d!s-$_any!}b~8!yi$ast8sf_congTK!vhY>!#e7&result0!#5p84Tru!yF$!#9[9trans!sD87f_equal!#Wm;7add_0_r!#CB~!#CB=;z!#M1$read!#NC~Mem2waC4!u|&9micromega;ZifyClasses7rew_iff!vK<6of_nat!#[Z<mul!t2B5mkrel!wr9iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!#D8'!t7C!sIA9is_nonneg!v-<>pow_po!sND3powI!{_=!#jA<:pow!t'&I!v15:ZM!v<,!s_$!yl$!#o,-!#3q2list00K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#LX<!#s6$!t8J5!w+<8B!uN&!sH6!zY-CZ!sT$Checker_sound!#=NA1!sxA=!sx0C!z1<4find!#>AY=ov_read_byte!#a[~!#a[>7fmt_rng!#FWIzext!#J~@:bv_extract!#l+=N!#CAL6BvBase@le!vG%_to_wor!#;2~3Mem3zxb!t1~3MemAzext!vK'!uS$!vyA6!#MW~!#Jw39b_add!#L8}!#D4/<sf_load_goa!#YV,5Lists7ListDef6Forall!#r6{!#xe,6acc_in!#Mk~!#Mk$=rng_acc_litZ'!#6rD3!v;C!$-I,!sG90!#NyM6!sRHmsize!#}C{!y>0?sf_install!yF$I!#U;C4core!ukC!sO,!#U9I9bvmap_se!|+~!|+,7sf_refl!zM~!zM&Aeff_fp!}B%intro!vWE3eff!$'1~!tj';sf!|8$conv!{&N5!sRG;branch_cond05!xrI6bv_ltu!#S'~!#S'21!#72~!#72-!v,&pc!#K8<ltb!#NC76!#f2$!s_<4lan!#=T~7ZBridgeA!#b\'lit_!tC$!#QL;ltb_lt!uE89False!uH$!#jW~!#jW6land_M64_neg!#8hD6!sIE7!x<=opp!#KPE3!#Pr75!vA$!#Ps=!v~$ge!#@H~!#@H,5v_mul!#f}D7mul_di!#3RHmulop!#5<{!u94m_mul!#5;MB!tg~!tg/7v_aui!~u>6shiftl!~>~4StepF!#mq6_r!#qJDconca!#kc~!#kc-7b!vL%!x7N2!|3~!|32!#Jj~!#Jj07!#nc%!u~N:!#Ro~!#Ro=<states0!#d~$!{L;9add_assocC3!z0%7tactics<!#gU%_help!#XNH1!#<5;sym!#;o~!#;o%Binr64_!#;u-!tD~!tD'6zr_litK!#Y~?!#bS/2!vmD5Psatz!#;P7!sO84!#;y=3Pol!#]XE!sp&2!u>N!#aMF6!#F3S1!#F3Leqb!#>G<!sC?6eqb_eq!zn83no!#lE<7eqb_neq!uLT3!#HYNs!#F'=eb!{:~!{:'=!tU%_zero_r!#AE=eb_le!#MH~!#Wl$7evtF_eq!tXAgt!#6j~!#6j=6u8_li!tL~!tL@7S_STATE".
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
  Lemma L_STATE : S_STATE.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_state ()) [] "#,]+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1S1=Q1:O2Q10Q11Q!tI%>O1S1?!sc%3LS1@!sD'!tq$AO1S1BO1pB1!ua$Cg003nS1Dp-0!s:%g0055S1EQ1Eg005Sp,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007RS1Fg0082S1Gp,2Fpp,1Bp,2BS!u8-!u-m!t|Pf4OJg009nS1Hg00:IS1Ig00:eS1Jf3O2g00;CS1Kf3g00;_Q1E!sp%O2S1LO2!sG$=JS1MQ1@Q1EO1g00=dg00?YS1N!sR%f4O2!s?$AAS1OQ1Ef3O2O3!yx+AcS1Pg00CJS1Q!xW%f8g00E7S1Rg00F\S1SfPg00HAS1TQ19g00HgS1Up,1qg00IDS1V!|12Q1;!z0&WO1!s$-2S1XO2S1Y!yK,fOfNfMQ!t$'IbS1ZQ!{R&;Q!|m%[!{Z%\!sh%]!sS%Q!sN&!s%z!|v&^O1S1_O1S1`O1S1aO1S1b!uH,S1c!uW0!s$<S1d!u4%e!u4'V!t2%2S1f!s9%f6O2f1f0fJ!sI-!u|%2Q!tW%g!sq%h!s^%i!v#-!s9&j!s9-!wF$kO2S1lfIfHfG!sB'UQ!x'$Af7O2!sP$!tV$O2fEfDfCfBfA!sP'JO2S1mf?f>f=f<OOf;!t--!x]2!s/+;!s81!s25!vy&nO1S1oO1S1p!vB'q!vM,r!s/'s!ve1!{c$uf:g00J@S1vQ1:O1S1wf9g00JbS1xQ1QO1O7O4i202a3pB1120i212a2!s2$1f3Q!~j~!~j[8OJQ!~e$LQS1yQ1Qf9O2!s8%N8S1zg00O_!u+31q!t0&2APO6S1{!tD$f9O3!s`%QXS1|Q1Q!s=2S?S1}!t1$!xy%qQ!}y0!y}&~!w:$2S20g00Th!vB&!v>m!v4&O>S21O4!th%VhS22!th$!uO$Q1X!s@'XMS23!s@&1Ag00Z5S24!#5g%!sf+[cS25!sc$!vy,!ul$Q!ug&g00]WS26g00_LS27g00_lS28g00aTS29!#48'c<S2:!#6:%e3S2;Q28O1O3S2<O4!st'Q2:Q27Q28Q29!uG,1Q!sT-=O4O2!s$/Q1PQ!#6i'9Q1RQ1SfQQ!#5k/PfOfNQ1]Q1eQ1f!#5v&!}n'8!}d$LfKQ1iQ1jQ1lfJ!~A%fF!}{,f@!}o%OOf<!}mC2Q1rO1S2>O1S2?!xm$2@O1S2A!}2+2S2Bf;Q1wf:Q!|s-f4Q!zl%;!zl$Q1zQ!zD'<!w?&!z?,<!wQ/<Q20Q!xh&Q!xc%<!xc0Q!x^%<p,1AQ!xY2Q25!sT$!xT9<Q26Q!wn-<!wn$!wP6!t~0=!t~4=!s{/=!t~5=!t~7=!t~;=!t~<=!t~2=!t~7!yN0=!yN&U!yN1TfSfR!yN,Q!yN1<!yN$PfO!yN,NfMfLfK!yV7OOf@Q2Bf?Q1wf>!xb00!vU/?!vU4@!uR/@!vU5@!vU7@!vU;@!vU<@!vU2@!vU9!tj0A!sg/A!tj5A!tj7A!tj;A!tj<A!tj2A!tj5!x?0A!x?&Y!x?1XfWfV!x?,U!x?1@!x?$TfS!x?,RfQ!#3D$!xG5OOfDQ2BfCQ1wfB!x?3!vA,C!u>/D!vA5D!vA7D!vA;D!vA<D!vA2D!vA7!sS'E!tV5E!tV7E!tV;E!tV<E!tV2E!tV3!wo0E!wo&]!wo1\f[fZ!wo,Y!wo1D!wo$XfW!wo,VfU!}e%!ww5OOfHQ2BfGQ1wfF!wo3!tr$G!v,5H!v,7H!v,;H!v,<H!v,2H!v,5!tA'I!tA7I!tA;I!tA<I!tA2I!tA1!wF0I!wF&a!wF1`f_f^!wF,]!wF1H!wF$\f[!wF,ZfY!|l%!wN5OOfLQ2BfKQ1wfJ!wF2!up%K!up7L!up;L!up<L!up2L!up3!t&'M!t&;M!t&<M!t&2M!t&/!vr0M!vr&e!vr1dfcfb!vr,a!vr1L!vr$`f_!vr,^f]!{o%!vz5OOfPQ2BfOQ1wfN!vr3!uY$O!uY;P!uY<P!uY2P!uY1!sd$Q!sd<Q!sd2Q!sd,!v=0Q!v=&i!v=1hfgff!v=,e!v=1P!v=$dfc!v=,bfa!zf%!vE5OOfTQ2BfSQ1wfR!v=35fS!u;<T!u;2T!u;/!sK'U!sK2U!sK'!u^0U!u^&m!u^1lfkfj!u^,i!u^1T!u^$hfg!u^,ffe!yR%!uf5OOfXQ2BfWQ1wfV!#517W!tz2X!tz'g00eS!y3'Q1Mg00gTS2Cg00h3S2DQ1B!yT/2S2EQ2D!#Y+-2FO3S2Gg00hS!vj+1Q1MQ2C!sQ$Bg00j>!sA,O2S2Hg00kbg00l9S2IQ!s%7g00lXS2J!#Qa-!#Gk$K!s}$:!sx+2S2LO2S2MO3S2Ng00m7Q!#ZI'YO2S2OfXfT!xO&I!#X3&7O1S2PO1S2QQ2OO2Q1IQ2O!#IF&!#I=$_!t@%R!s,%SO!#[f$o!t--ZO2fYfUO3g0114S2TQ1MQ1EfY!so$[O1S2UO3Q!s>22Q1<O1S2VO1S2W!sF5;!sF&XO1S2YO3!sC3oO1S2ZO1S2[O3!#5,$g011NS2\Q1:g011lS2]g013ZS2^g014?S2_Q11!sa&`g014gS2aQ2`Q1Jg015JS2b!s4%O2O3S2cO2S2dO2Q1:!tL$:f0Q1mO3i221bpB0122S2eQ!t?$Q1m!sM+Q2]f0Q!s`%mO3!sP%!sM'!#X{'J!sH$O2Q2eg016=S2f!sn%O2S2g!sO+g016WS2h!s4$!sB$i!s_&S2jg017AS2k!st+6!tP'j!tI$e!t_+Q1m!t`,eQ!v0$96S2lO6g01:_S2mg01;GS2n!sC%<3S2o!v+$9Q2cO3S2pO3S2qg01<^S2rQ2^Q2`!sA$!tD,q!u}%eS2s!x}$>NS2t!~h,]Q1Sfu!~e1tfsfr!~e,q!~e1\O2S2uO2S2vfpfo!~k,nfm!#3H$fi!#60$!~{,OOf`Q2Bf_Q1wf^!~k'Q2aQ1>!#`m,!#Qb0!y~%wO1S2x!|z1yQ2bQ1>Q2y!y+%zg01@=S2{Q2n!s{$=Q2Y!sJ$=Q2Y!sJ%|!s?&1J!s?&!yi%Q2cO4S2}!tT$4O1S2~Q1Rg01@iS30Q1:Q!s+@g01AV!#]0$31Q1OQ1:faO2Q31O4!s5%Q1iO2S3!s9/frO2S33!sn'!s^'i!s^&S34!sP'!w[$O2S35!tI1!sY'm!sY+6!t<'mO2S37!sO3e!sO+8O4O4S39!s?&uO2S3!uU8!sa&Q1l!sb+;!s9'eO2S3<!t33g!sO+=O4S3>!s=&tO2S3?!u79k!sY+@!s8&!ue$A!sN3c!sN+BO4S3CO!vA$w!wc=!u4+j!s`+D!s9']O2S3E!t13h!sO+F!wE-t!t^$G!u49!v8,H!t&&2vO2S3I!sO3d!sO+JO!xK+Q1YO2S3K!u5>fn!s_+L!s['fO2S3M!sO3f!sO+N!y}+sO2S3O!t#9!v5,P!s8&oO2S3Q!sN3b!sN+RO4!yQ%SO4S3Tf`!#\Y3;Q!#\4/3U!~N2O7Q2fQ1@Q1?O1S3V!t1$?Q2zO2S3WO2Q1MQ3Vg01BCS3XQ1QQ2BO2Q3WO3dQ2fg01CES3Yg01CeS3ZO2S3[!sZ$Yg01DES3\Q2zO1Q3Z!sW%Q1@g01EES3]g01EeS3^Q1EO2S3_O1S3`Q1OQ3_g01FQS3aQ!sD$Q2}Q2~O4O2S3b!ta&`g01G1S3c!t,&bO3dg01GbS3dQ!#pm%1IOS3eQ1DQ1R!zT=!s+%RQ!~m'3OQ3PO4S3fQ!~A,!xX&f0O2S3gQ3N!yI,f!yu$h!su1;Q3<Q3FO4S3iQ!~&,!zQ&fqO2S3jQ!z8%!|D<DQ3EQ34O4Q!{S,!#3Z'!#8M-]!#Kv%!#3O$Q!z};3Q!yM&kQ3MQ3=O4Q3?Q!}o%S3lO4faQ3Uf`Q1wf_!#DL,2i231tpB0123!#:[$f0O5g01JWS3mQ!#:Y0!zD$!y}4!#9MA!#nu/!s;+pO1S3n!#9W%3oO1S3p!s2%qO!#Cr23r!#9v%3rO2O3S3sQ!#9q-!tG%2VO1S3tO1S3u!#9h&ZQ!st$2O3!sQ-!t:$v!sI&3v!#:3+3wQ2~!ye49!xQ->Q!#6V43I!yq&AQ3B!xa-SO4!}i6!}l%@O1S3!#<R'S3yO2S3z!}t8!}l+3sO2S3{!}l'Q!}g%3UO2Q3{O3dQ!}R'Q3\Q3s!}M/!}0'Q!}'+!ua$!}'%|!}''Q3c!s^&|!su$!|y&Q!|t?!|U137!|K'!|A,!|0/!vQ+g!zj&}Q!|73!zg&z!zg6!zb'm!xh$vQ2pO3S3~Q2vg01K3S4!t,%~!#E6+2u!#vg$41O2S42Q2vQ!sK6hQ19Q2vO2!#@0$2Q42Q2r!t0$!#Cb$Q2k!sq'O6g01KQS43Q1EQ!}a'O1S44Q41Q2ug01KnS45Q2uO1O6O6O5Q3mg01LOf^p!#tT'f\g01NRS46!sO$S47f>g01P4S48Q2N!#I_$g01P[S49Q2HO1S4:g01Q;S4;Q1kQ49Q2LO1S4<O2S4=O3S4>g01QXS4?Q2C!tl$MQ2CO1Q49!su%O1Q2CQ2Cg01R=!s9%Q49f1!sI$f0O1!#K#$2Cf1f0O3g01RZ!s1$2O3i241y!wG$4i251x!s1$5S4@Q2HQ4:Q2f!st$:O2Q2MQ4=g01S=!t=%!t\'!$-w$1ScQ49!s%';g01TCQ2KQ1k!sj&1kO2S4AQ2LQ4<!s~'<O2OBO<S4Bf3O4Q4>Q48Q2G!u;+Q2EO1S4C!s1$FO1S4DO3S4EQ!v'?4@Q2EQ4C!t3'CO2Q2FQ4D!s7'DO2O<S4Ff5O4Q4Eg01TfS4G!t0&!#PS$J!sM$S4IQ4G!wX&J!s?'!wa$K!s?$!tm$L!s?'CO2S4M!s?$!xH$N!s?':O2S4Og01UKS4P!#3=&!#}l$4Q!#6`+2X!#3@%4RO2S4SQ1K!sf$QO2S4T!st'RO2!s?%g01V3S4UQ4Q!s<$S4VO2!$3\$!$3v%4W!s['!si$Xg01VPS4Yg01VlS4Z!s`%f1O3pB0000i262Ha!xt$6S4[Q4XQ4Y!si'!t'/!sF$\Q4PQ!u6&8O1S4]O2S4^Q!ty,]!ty'Q!tt&!sH$_!tt3`!t7&!t_&]!t_,!tY'a!tY1_!tY3b!zJ&2;g01WPS4cO1g01X<S4dQ!s3'\S4e!zl%Y:S4fQ1Ef2O2S4gf1g01YXS4h!yY$O4g01Z6S4i!$2B%1ZTS4jg01[8S4k!s;'[cS4lQ1FQ1Fg01\BS4mg01\bS4nQ!sL&Q!sG'Q!sB$]FS4o!sB;jS4p!tl%^US4q!uG$JO2S4rg01_8S4sg01__S4t!sA$3O2S4u!ty$`BS4vO7S4wQ!t,9Q!t$$Q4ug01`bS4xQ!sk&!zD&2S4yO4Q4vO7O7S4zQ1vQ1FO1Q4zO8g01aI!s|,mO2S4{g01akf0f2Q2f!#Df$b]S4|O2S4}!#Dy'c=f0f2O2Q4|!#Cp$ci!uL%f1O3O4S4~i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y+$:i2;4__x!#97$;S50!#4>&!}y&f0!z<$f0f1O2S51!#`m%!sA$!s8$!sD$1!xr$53O2S54!yk-:!s+$;S55f0Q4DfgfcO3i2<7__arith!t`$<i2=7__sat32!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A5cstr!sh%Ai2B!s5$1!s5$Bi2C!s5$0!s5$Ci2D4cstr!s4$Di2E4LZB!sB%Ei2F3LU!s3%F!ub,\!u}%\Q!$:a$eQ!#Z+$47O2O8Q!$:j$4dQ1BO1S56O1S57g01dHS58Q1Qf^Q47Q2IQ2J!#h/$OQ56Q27Q1BQ1TQ1A!#^l+\!#[:$;!sq&9O3O2O3g01eMS5:!sK%p,2HFf]Q!#;V$4>Q4Bf4!#8J-4EQ4Ff6O4!s0$HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4SQ4WQ4[Q4\Q4^Q4`Q4aQ4bQ50Q!wv'hfdO!wI%<!w`%!wU%!wJ%!w?%!w6%!w,%!v|%!vt%!vl%!ve3!#4z$f]!ve'O4!sB+!uy,]O2S5;!#5L$5;!#DO,8O1O1S5<O1S5=!vF%\Q!#]U%!#J5-^O2S5>O2S5?Q2dO2S5@Q!#_c%@!#Xn$5AQ1@Q56Q5AQ!wh%af0!wg11:g01gLS5B!wf$9g01h7S5C!s1&`S5DQ1Ag01i>S5Ef0O1O4O3S5FO2S5GQ1wi2G2bsn10112500021112G00!#L7/2h!t+$!xr1_O!#z%'S5H!#aX&S5I!#a[25>!#a[&!sB&EQ5>!#=i%!uY6!s_%f0O2S5J!ud-!t}$!tw65HO3i2H1z!tO$HQ2\Q57!z{?^!u%%KQ59O3S5LO2!sW$!t[0f0!t>;S5M!tA&I1o!tA$!ug&g01j>S5NQ5KO1S5!v]%!s{$3gQ!v?,Q2f!t7$!v}45K!vk'P!#IG$!sL+5OO2Q5PO3eQ!xV'Q!xQ$Q!xL$Q5EQ5L!xH%g01kaS5Q!tS$O6!vr&`Q5?!vh,f1O6!w^&1JO2Q45Q5>!sT$!#Gy15?O2!#e}&5RQ2k!x9+6!x&9`Q5R!wxGP!#fS%!sh8@!shKg01mRS5S!ty%!#Jl$5Tg01n7S5U!s9$!#fY-5Ag01ohS5V!t7&T!t7'!tP$F!we$GS5WO5S5X!ts0!s5$Q5AeO3g021YS5YQ3]!~3$CO2S5Zg022:S5[!#Sn$O1Q3a!sD%!~Q1_O2S5\O2!uX,S5]Q2;Q5ZO1S5^g023cS5_!$O{&1AQ4DQ5\!tw+1!$E$$p,6RG_fmt!#HA&!$E?&S5`Q4}!#6q/6!#6q48!#6qX!#Iz&Q2;Q4cO1Q!#BO%Q4eQ1EQ4gf1Q!#BJ$3O2O4Q!#B3%Q4j!#@88!#Ar7!#@fArQ4sQ!#@Q'!sSByQ!#A6+;!v@+a!#A6'!#A3+!tYWuQ4sg025SS5b!s7'yO3S5c!tlH!s[%5cQ!#D/%!x1,dO3Q4sQ!s|+5aO3!u&+O8Q4{Q4~pB2127!s+$8!s+$9!#Aa$!#AY$i2J4__x!#3y$J!x$,5!#:h%f1Q1U!#AG&eO2Q1I!~p$e!tV,!sG%!#tC%!#Ad4!s+$J!#<o$j!{C$fO4!#<sdO:g0266Q5ZQ!|\,O2S5fO6g026WS5g!sC1Q27!s7$]Q5^O3O3!#^//a!#XA6!s+/8!#b7+hQ36O4Q!#mO43j!#X;$5hQ37Q3!#fR$5i!#ac%yO2S5j!sZ1!#b>$@O4S5k!sM&xO2S5l!t%3!#ad5`O2S5mO2S5nO2S5o!tJ&pQ3?Q3=!#gx%5q!#bs?HO4S5rQ!#kK43A!su&sQ5oQ3F!#bo@3!sS&tQ3MQ3P!#e%'wO2S5u!sO'LQ3O!#[|%S5vO4O4fdQ3zfcQ1wfb!#bAA!s%2!sA2;Q3t!#b&35w!s95x!#b=%5xO2O3S5yg0278S5zg027dS5{Q3Z!#aw%!#ao'1ZQ!sq$!sW$!#uB&!#bX'3u!#b5&5S5}!#b5/!wC5!w2/5s!xD'B!#=u-f0!|V%!#AZ$~!#?z2`O2S60O2S61O1S62O2!wd-!vt+1!#mU3!#bb+O2S63!w;2O7S64!#bb/5yO2S65!#bb2zO2Q65!#bb25y!#bb@5!#lg'66!#bb-!s^$66O3dg028PS67Q1Q!tb'fbQ!#=I%n!#=I$68!#<v+WQ62!vu$eQ3]g02:DS69Q1CO2S6:Q3aQ!s4$g02:mS6;g02;VS6<!x<$:Q5|f0!{07!s+/N!~N+5uQ3L!~N/5t!~=$P!{/$6=!{R&zO2S6>!sk1!~=%HO4S6?Q!~Z3!~38a!#Ca%6@!|a%6AQ3:!xP&O4S6B!~,@6O4S6C!yy-hQ6@!#47%!}t=O!t9&D!}t$@O4Q!#4-+k!#3T+S6E!s,%FO5fe!wb&3z!zz'~O2S6GO3S6HfdQ1wO5fcO4!{0&5!#h%%6!xr$If1g02<FS6JQ6IO1O;g02>2S6K!#7U-1AQ68Q1Bg02?fS6LQ6;Q!x1-!#F`'f0O3S6MQ!tf&!tM+O1i2K1v!tN$Kg02@NS6N!t+%Q68!yl$!yd&!#gP$68!#KP,m!#Y_$6OO2S6PQ5n!sK6!#Fz%n!#gu+6PQ5U!t$$!#gu+!sq&O6Q!#gp'44Q6OQ5mQ45Q5m!#gc$f0O6Q1BQ3m!u#%S6QO6!#Ls%6!#Wm$!$8s,b!#3k+!y%5!xp2!#J9%!uE$R!x{-!x=%feQ63!vP$fc!$8X-!#M:&!#;j5!#5,J!vF$!#4Z$S!#4U3S6TO4fdQ!#493!#siK;!#8f?!#t21!s%%`O1S6U!#8`/6V!s3/!$jH0!s9$X!s95!$-~$>Q6!$-~$6Z!#tR51nO1S6[O1S6\!#9>+!st$!#tR+!#9Y-!tJ$!sA&2`!s8$VO1S6]Q!$6e$6]!t;%^O4S6_!#tm55i!#3i+5k!}z,5p!#3o1!yf$VQ1;Q!$:F%6`!#3z$aO2!#>x'Q1wQ6TO4S6b!#9F5!w6-2?O1S6cO1S6dO1S6e!vF,fO2S6g!#9a3!#9^/6ZO2S6h!#9^163O2Q6h!#9^26Z!#9^@!v6$!#9^$i!#9^-!s^$6i!#uBD6=Q!#7j'!#7Y-6AQ3g!#7,'!}#H!vQ&!#=N&aO2S6jO2O2!}92S6k!}<%g!}<5!#u_06SQ!$9Z'6^O3O3S6lQ6a!#4I&l!#4I2!},$!xK%Q6aQ2r!si$`!sc$Q2kQ60!sD%!#th$!~J2!xf$!x+4!#B|<;!}3:!s>2!s;2;Q2w!yC%m!s,%n!|w/o!}01!s$5S6p!}B'p!|,%qg02B<S6rg02BhS6s!|y&!}<0o!#~h3_O1!sF-n!sF-1Q!}|%t!#B,/!u;,\!t`3uQ2bQ6tQ6u!t`%vO4S6!$#V&!vt$3YQ1:g02CZS6x!wo$aQ1iO3S6y!#C@51!#5T:;Q1qO!v9>zO2S6{!sx6!}Z/|O2S6}n010!s#$20000S6~!}kBqO2S70!}k3gO2Q70!}k4q!}kB!$$/'71!}k0qO1Q71!#DK$DGS72!}mW!#5Q2j!{w&S73!#:2'!#5D%!}>$f0!}=;4!w~%Q6y!#A2%6gQ2oQ6t!s2$vO3O3!s?,6GO3!vs-101Q6~g02F4S74Q6yQ6fQ6zQ6|Q2~!yC$v!#Z@%!w|$75!s4'|O2O9O4Q3mQ6yQ3Y!#pj$f0O2S76!w&&!yZ%73!yZ$f0O3!tw$!sA-!ut+!#4<'c!~w,!s[+!#?F-e!$6%E4!#GH'6>Q5h!#Rp8:!#E2$77Q37Q36!w2%OQ1:f}O2S78!sW1!#GV$k!sJ+|O2S79!s{3!#G]5d!#G]$!t]%!xa2!uk+dO2S7:!xn+;O2Q3@O!$6xC5s!$6x/!uQ+?!uQ&<!t?07:!tW%H!#HB@h!sc&=Q3M!#J}$!uh%{O2S7!{1'5tQ5u!#K/%O4O4fh!zA%f1Q6{Q!}l3fgQ1wff!#CK-i2L1KpB112Lf1!y%Bb!y%1S7?Q4|O3!#ao,!#7g-!#8B1!s%kd!#4~<!s$?S7@!s73A!#3Q$1EQ7A!#;U%1iO2S7BO3S7CdS7DQ7C!#H/%7B!uZ$!#zB$2GeS7E!sZ'!vF4e!vF&S7F!y^%G!}D%H!vM$!#G]$f1Q7A!#IH$!w:$!su+!z3$7AO2S7I!sV$g02HBS7J!tT$G!tT+Q7Ef0!sO&K!t#/0g02H^S7LQ7F!#<t,!s%-!v%5MO2S7Ng02I<Q7FO1S7O!th/7N!t7&P!x_%!#{x+!tX'1!uX%Q!sF&Kf2f1!#`y&S7R!#{y$!#8\&!sX$!sG$S7S!sX$S7T!sR%Q7TQ1Kf3f!#a_'g02K1!sc%f1n20!{7'1!{8$000i2M1!#M$$Mi2N1n!s1$NS7U!tu&7R!{E$M!s+$NS7Vf0Q7L!ww0g!ww&Q!v#%WQ7Af1O3S7XQ1KQ!s6$O2g02KQS7Y!#5\/i!#5\E6Q!$PN0~O2S7ZQ77O4S7[!#5i55!#a[%7\Q37Q5h!#5i+p+01BO2S7]!sZ1;Q3<Q6D!sM/!wv$^!t%3!#5o5h!#5oFhO2S7_!{<&!~a%3kO4O4S7a!#5r@7<!#5r75l!uZ&b!#5r0_!t&$5s!#5r?6>!sc&cQ3MQ5t!un/@O2S7d!sR&7=Q7>Q3L!#5s$S7eO4S7fflQ6{fkQ1wfj!#5b-Q!|s&LQ7`!xy$!yX$K!|u&!|m'Q1UQ7`Q4_O2S7gg02L0!s6$!#p6,?!#p64A!#p6[!#p03fQ1E!|K%h!#o~wq!tD$QO2S7iQ4sQ4u!#p1Hu!sS$!sd%S!#ql$!$29$7j!#p+^g02Mm!s-%NP!to,4QO2Q19O3S7kO2!#oK/!sG%!zj%lO3S7m!u7H7mQ4xQ4r!#p-K!#5[&IQ2Q!#53$If0!ur%2S7n!sB%g02O3Q4_O!#p5$!te&oO2Q1KQ7o!#[^%!#o{-f0!}-,sO2fIO2!#ose2O6!t@$g!{3$!zm0@!zm5B!zmXp-0p-0Q!#w}<!$;0$f!s6+!s<27hO4f1!s7'!~a$!{GC!#umE!y,%t!y&$[O2S7pQ7lO3Q7kO3!x`$!yE$7A!zq+!zl,!|dm!|Y%7p!t1&g02OPS7q!sX7f3O6S7r!tV-!sN:4O6O8!zcCi2O4__p!$:\$Oi2P4__p!#4{$P!wv,1KQ1UQ1Uf!#UF$Q4_!#?l%!{G,1O2f2O2f4!$A|-!#wm,O!s+$Pf0g02P4S7sQ1I!{/,tO2S7t!|'$Q7tf;fJO5!{<e!s+$L!|-&Li2Q1H!s1$Q!s7%!s+-Q!uh$L!#?f&?Q3ZO3Q!#Ch9Q7H!sF$!#C19I!sc&!#Bq4K!s]/0Q7NQ!#B#-P!s^%!#At2Q!s=&I!#|3$!#Ak&uQ1I!$?+$!sO'S!sO$S7v!#Ab&vQ1If2f3!#Ab,PQ!#Ab>!#Q\$!s+$5S7w!tY&7u!x%$4!s+$5S7xQ7XQ1IQ7AQ7WO2!#[</iQ!#<-$}!#<-1!#ejE!#[#0!$m+$S7y!#E\+z!#Em0O1S7{!#ZZ%7{O2O3S7|!#dv56[O1S7}O1S7~!#Z@+!st$2O3Q2|!$Z/$80!$Z/6!#>e$!#Bd,!#BS$!#?Q'37!#?Q$8!#4=$7]Q!#A#&7eO4fl!#c~6;Q6dO1S82!u@+2S83!#?W3!#X~/7|O2S84!#X~2}O2Q84!#X~27|!#X~@!ua$O4O2S85!#X~-!s^$85!$Z/K!s+/L!#FD'7dQ7=O4S86!vT-c!vH$}!#F%0CO2S87!sn1;Q3<!#DC$!#FC2!#Et7i!#EtFiO2S88!#QR%!#Dm'S89!#EqA7!#Eq-7\!t-088!sq%h!#E`?7!#E`%8:Q3M!#HP$!#HC45u!sK&;Q79!#G^%O4S8<O4fmQ83flQ1wfk!#fT;1m!#z|$8=Q1m!#fI%8=!u~,2i!#sd&!v9,J!s9'2r!sf$!#st+!sA'!#fQ&!$>n$2Q1Q1mQ1jO2S8>Q2eQ2gQ!$y{$!s{%4;Q2i!#RQ&j!w/&!${Y-8>!s5%g02R^Q19g02SHS8?!s}&4S8@g02T4!t5'!${''8@Q2s!$0;1j!w56!z-5!}K&87Q!xY'8<O4S8A!vu7!#4P<!#hH4!#n~03pO1S8B!#4L38C!s95D!#4_%8DO2O3S8Eg02UaQ8?!#4a%!$zx'1ZQ!sf$!#h3+!sA0B!#hN36!#hN-3nO1S8FO2O3O4S8G!#51%!up$!#4@2;Q!#48+S8HO2S8I!z14!#4;/8EO2S8J!#4;183O2Q8J!#4;28E!#4;AG!#4;'K!#4;-!s^$8K!#4;Wk!#4;+^Q8;O4S8L!y3,8:Q3g!y3'!#4;'DO2S8M!sn1!#4;$7O4S8NQ!#4X2!#4>7j!#4>,S8O!#4A;!|V$P!#4A,h!~R%Q!#4AA=!#4A/c!#4A0P!sq%t!#4A@9!tk&RQ3M!#6h17bQ78!#5u%O4S8SO4fnQ8IfmQ1wfl!#4058@!$q{%!#32-VMQ8Ig02X<Q!%1x%2!$p@$8TO1S8UQ2aQ8U!#na3!|s/c!zL%V!|L1WO1S8XQ2bQ8UQ8X!|Q%YO2Q3vO2S8ZO2S8[!v/$!%2\&!{R41!#ou:!s5$8T!t7%!#qI1!tR/]O2S8^!$PR'8_!$PR28ZQ8H!wP$8_Q!$W|$8^!#6{-8Z!#5~%8I!xl%S8`g02X\S8aQ8HQ8Z!#5T-`Q8^!#6D,[!s5&!#m>$8IQ2oQ1>!#6N$ZSQ1>Q8UQ2`Q8YQ1T!%5s'5O3O3S8bg02[;Q8IQ8Y!t2/bQ8^Q1:e!#6d1k!yX6!|W3!#6d&S8cQ8MQ!{#'!yQ;!#6d3!wU;!s/$8!$&+,S8!#fY3S8e!#6M&e!xz%fg02\j!#wW5!sc$2O3!uo$S8g!#Cr5!u7%!s2&!~M-!}|+!x4$!}_%!u[,S8hfn!#Cl6!#Co$cO1S8iO1S8j!u-+2S8k!|`4!#6_0fO2S8l!#6_2IO2Q8l!#6_3f!#6_Ag!#6_'m!#6_/fO1Q8m!#6_V5s!#6_+]Q7bO4S8n!y--R!y-/o!#6b+EO2S8p!sw1!#6b$=O4S8qQ!#7#2!#6b7k!#6b/rQ3g!#5J%!#6:@8;!#6:-8:!t%1!#7?&kO2S8sO2S8tO2Q6D!#6J@8!tS&uQ3M!#D^$!yM+7\Q7Z!yE+S8vO4S8wfoQ8kfnQ1wfm!#6M6bQ8^!#6M'!}A0!y~$!yO4Q!$4ZY!s>8;!s%02ZO1S8!%<K08y!s3/!#NO48{!s95|!}Z'|!}Z%}!#Nb/!}[0{!#@d/!sA0z!$4J28yO1S8~Q!$4J$8~!t'$90O4S91!~<W!}y6!#4J1!s2'8\O1S92!u`3!uf&93O2S94O2S95!#343!#315;Q!~y096!~yB}O2S97!~y3kO2Q97!~y4}!~yA!vH$!~y$98!~y0}O1Q98!~y9!{'$96!{'=!#K\$8^!$32+90O3O3S99Q94!#Kg%9!#up,!#;T%^O2!%t/%3o!vi%:!#K|08]Q!s9&2r!t-$`!t$$Q2k!sA+!#K|1]VS9;Q94!%A0$9<Q!#>Z,94!#=['9=!#=[293Q2iO2O2S9>Q!sE8!#MV%9=!#=z%94O2Q9>Q8aQ1JQ93!#<N$!uY1!y,%?!t%+@Q2k!t9+!#<|&9@!ti$!#>0&9<!s5&!vu%!uB%3S9Ag02_CS9B!uU'!sg,A!s9$!#=e3!$U%08oQ!#71'!#6x-8rQ95!#6O%S9C!zz&vO4!xd7!#MK\12Q6mO1S9DO1S9E!|U5F!s95G!#3P%9G!~K%Hg02a2S9I!%IP51ZQ!si$!#3U8!t?$!#[D$O4S9J!#[A;!#:u195!#Pc'pQ!v;2!#3G78iO1S9KO!~?-L!|H4!~?09HO2S9M!~?296O2Q9M!~?39H!~?BJ!~?+N!~?/!s^$9N!#>:Wh!#>:'87Q7\O4S9O!vC-u!#Ms6FO2S9P!st1;Q3<!#='$!#>Q2!#>47l!#>4,Q95!#=1%S9!#MHBb!#>4/R!#>48lO2S9RO2S9SO2Q7<!#>4@Z!#>4$9TQ3M!#NQ$!|L+7cQ7d!#?u'S9UO4fpQ9LfoQ1wfn!#6+5!}d$!#MX/Q9;Q8t!#33%VQ!#L=4UQ9RQ!#9^$WO2S9X!#4w+Y!#KT3sQ9?!#3t$ZQ!sE93!sE%[!sE$!#4z$[O2Q9ZQ8aQ93Q8s!#4z68tO2!t%+\Q2k!t9+!#46'\Q9[!#4w,V!s5&!#8n%!uX$3S9]Q9B!uf'!sb,]Q9[!#4r5m!wY6!z=2!}Z,9PQ!y5'!wO;!#4oZ2Q!#4g$^!#4T4_!s95`!#4g&`!#4g$aQ!#4b;_!$N];!t:$!#4b+b!#4b;!v-2!{W%9XO2!v6=!#?{4!#4b0c!z~4!#4b0aO2S9d!#4b2LO2Q9d!#4b3a!#4bAb!#4b'e!#4b/aO1Q9e!#4bWt!#4b+MQ7c!$>h-9T!#4_6GO2S9f!sq1!#Kp$b!v_%!s@0!#4_7m!#4_1!#3\$!#4\A\!#4\/u!#4\8mO2S9g!t'$77!#4Y@d!#4Y%hQ3M!#6k18:Q7^!#6E%O4O4fqQ9cfpQ1wfo!#C\;9S!}l$Q9X!#4a%g02a^fnQ9RfkfbfgO5Q1MQ57!${k%nQ46Q1UQ9WQ1VQ2PO1S9iO2O1!%13>fkO2Q!%0x&Q!%,i3Q9g!#5T%jO2S9kQ2_Q2`!#J8+1;!s%3!$Yh19lO1S9m!#JY%9m!}K%nO2S9oO2S9p!w:$!$~26p!%-S/!$~1:!w{/!%,f,!w~%q!y,%!#7Y+r!#E33jQ9o!#E3$rg02cbS9s!uj%Q9i!%jw&!u~&!#Y?2!#O+12Q92O1S9!$nY3!u~%uO2!t?'i!w2$!#zR$!#c/-!v4$vQ9uO2S9!#x`$!v77qQ!%/#G!v8;!t4$xO2S9y!#9G$z!#{m&Q7J!yd,!#4W'U!u,$v!xu$!u2$S9{O2S9|!tR/!%/O$7f0!tr+!sd,!uU'!x^$}!uU$O2S9~!%$},:0!tR&Ig02dES:1Q2C!tZ/9|O3!tg29wO2S:!zt$!$fX%!s-':1!{+$CQ57!#}X%:!sc+O2S:4Q:4Q9|Q:2!#<r%:3!#}]%:4O2!se$!$f8&44Q9{Q9wQ!$G?%:!sO&44!$1/1EO4S:5!$122GO4S:6!$8|i!$8r-!$0:K!$6A&9!~?%!s3&!z@$g02dbS:7!sQ4!$Wq$:8!$6i'!$68C!|4'1Uf0!y?,!s5&!su$!$5f4yO2S:9O!%@4$!$5g`8O8Q2fQ2C!yi+2O8!#5B/9q!#5;%S::!%4W$MQ57Q::!yk+:!%0M,!}T%!%8=19x!%8$$:;!%8$-5M!|w<o!#4+%2S:<!{E'!#4-%5NQ9xO1S:=!#5U+3gQ!sN+!%7u&9z!#=+$!%7Z':=O2Q9z!%7Z>:;!u9&5Q!t3$O6Q:0f0O6!$0K$Q9{!s3-!#E?19kO2!#5g%S:>Q2k!#5w'!%7A9oQ:>!#4:]l!vA,?!%7c;oQ9p!t2F!sh%!#kr$9k!#X_,nO3S:@O3S:AQ5U!sB$`!s<$!uK+!%7b$oQ:A!$yj,O5S:BQ!tf/!s5$!%7V$Q5Y!%,F1!%7A'!y_/S:CQ5^Q!%6y&Q1!$jr4!s%'5<!#9&3:DO1S:E!s\?!s%0!#:+0!#b,0!s$;S:FQ9w!%8X8imgQ!%8H$!#50$!#4xw!$=-8!$E>`!#4w%:EO2S:GQ4sQ!#4{,!#69D:8Q!%6+0:G!sx'!#}}%!$E+M!$Dk&Q:E!$Dd$9uO2S:HO!%5t&:H!w<'!#>`$:!t5&!$Dy4:9fO!$Dog:Q5fO6Q!%5J9!zr$!%5J3p!#Ft6!s+-7<!#In'9PQ8RO4S:I!$Rp57^!#GM$:J!#I?1Q9}!#EA$:KO2S:L!#MZ+!#JH'IO2S:!#~v7cO4S:N!sP,HO2S:!%vp8!t?+p,!#7K$S:PO2S:Q!#J^-!%%:$:R!#oMA:O4S:S!#Jd+9!$rn09}O2O2Q8;!#JW@]!v0&!#X2$\O4Q!#L}'8uQ87!#K@%S:UO4S:VO4fsQ9cfrQ1wfq!#SdA!~{2!#k&4!s>19l!~y/!${g4:!${g4:!${g&:!${g$:ZQ5zQ!%5r-!#S{-:!${Z%S:[!sD7!${]&9nO5S:\!#S~;!yq/!y`+5~!#<D%]!yR,:MQ!x4'!vX&1!#T-1!vC12>!uK%^O1S:_O1S:`!ub+2S:a!w<2O7S:b!#TN/:ZO2S:c!#TN2cO2Q:c!#TN2:!${%A!ux$O4O2S:d!#TN-!s^$:dO3dQ!%5\0q!#;G%:LQ!#;9$e!%5\-:]!v`$eQ!%5L,!%07/:[!%5BC77!~F,fQ8uO4S:!%rL,:T!~53!#Cw'pO2S:!#P]$!{}%!~<2JO2S:!%|A6!|u%iQ:!#zPF!t4$!$|i%!~+&!}6%S:k!~+BRO4S:l!~+,!#4Q1:!#U]%b!~+@8!$E<%:m!~+$cO4Q!#47'9TQ8M!#3c'nO4S:oO4S:pO5ft!#@I&cQ6GO3S:qfs!%5o$r!%5o3:bO2S:rf1Q6JQ:rO1O;Q!%5e3:eQ1BQ!%5`1:[Q6MQ!t?&!t1+O!$Pa$KQ!%5I':eQ!#N_+!#sM%:!&GU+Q:K!#Oq$:sO2S:tQ9~!sK6!#E&$:L!#J,%O2Q:tQ5UQ:L!#B`&Q2k!sq'!%5I1:s!#8a%!#r`$!sf%S:ug02eI!|%$uQ:sQ9s!#9,$Q9iO3O4!%5r'!%5f+fn!s{$!$fg,q!#3Y9!{+16R!#3I'hQ!yQ':oO4ftQ:a!vW$fr!#ZZ,!%5Z6!#;z6!#4h7!vQ$fnO2S:v!|$+S:w!#4m&S:x!#4p,!#443!$$$B!#8P1!s84!$7b&S:y!#8,4!$#`4:!$O1&:!$O1$:!$O10!#dw-:zO!$AN:!t:$!$#M/1cO1S:}!#[r%:}!t'%~O4S;!$OW0!v+%!vt0!#<s<1Ufn!&wb+O2S;1!#=&/:UO4S;2O4S;3!#8m5;Q!#8P/;4!#8P3!#8M0|O2S;!%G02:aO2Q;!%G03:!$OcA;!$Oc';!%G0/!s^$;6!#euJ!#7F<!#QZ$!z-';7!{R/!sh0!#5l03g!#5\,:nO4!{|$;4!{|5!#cX0:v!#NU+:~O3O3S;8Q;!#3g&;!%Ae3!{t$!x&-Q;1Q2r!sn$`!sh$Q2k!xL0!%4K5pQ!xF$!x#4Q2!&3dU!s2'6!'$o$;9!|'4;:!s95;!|>&;;!{9$;<!|>1!&3],!sd$!#nR,!sA/9!|>43!$Jf$!s4,!t,%=O4S;>!#Ar5!#3W$!s2&NQ!#GGBQ:P!t#-2S;?!#GI3!yA%!|L%@!#B;8;Q:_O1S;!&?8'S;BO2S;C!|WA;<O2S;D!|W2;4O2Q;D!|W3;<!|WB>!|W+E!|W/!s^$;E!|WE!|%%!vX&!#?p-}!#?G+!|ED!#4D1o!#4D0F!#?B/:nO4S;G!|g%C!|gDQ!|g,;=!|g%HQ;?!|g'H!|g4QO!'+w/Q;?!|g$QQ2`!sh$Q2k!xm1!|h9@fsQ!x84!#KQ<;!s872!}74!}':1a!|e1I!s3/JO1!s$AS;K!}='K!|6%LQ6rQ!%>2'!#:U-!st$!}=,1ZQ1W!$Tb-!tI$!sF&!%>&/!t|/b!tN3MQ!%>&$;M!tN%NO4S;O!}^&!vi$!%9&%x!x6$1Q1lO3S;P!%S>+!#:5-!|_/QO2S;R!%=-1;S!|pBLO2S;T!|p3CO2Q;T!|p4L!|pBO!|p+U!|p0LO1Q;UO3dQ!%=%=!|m<!#4G:j!z{/!#Ia3!#4D%!|L$f0!|K;!%=9&;P!#HI%;C!%=9+;N!%=9,;C!%=96;SQ74Q;PQ;BQ3yQ;Q!%=4%;N!#mD%3yO!#mx$EQ;Q!%=1+;PQ3YQ!%=#1;F!x\$!%=#>fq!#;Q/!sU+!#FZ-t!#}7D7b!#O#':hQ:JO!%<y68p!#L4$;V!#>m/r!#Nw7MO2S;W!si1;Q3<Q9T!sM/!z,$X!xHB!#O+%s!#4M0!#9n-cO!#}qC9hO!%-#68M!uK&Y!#712r!#710ZO2Q8:O!#OM>9P!sr&[Q3MQ8u!u_/KO2S;\!sR&:TQ9fQ7\O!#~9&wQ!%=,&3zQ!}k3fvQ1wfu!#Jv-i2R2K!':f$R!%=-9fp!y04S;]!%7#$4AQ!#qU%k!$fq&lO2S;^O3S;_dS;`Q;!$Xf$EQ;!~%$!t0%!%:s3fs!'@P,;a!vH%bf0O2S;c!%:m01k!%:m6!vu$1kO2S;d!tj%!#{I$;b!tD/f0!sJ&e!%:h/Q;ag02eeS;f!s1%g[S;gQ;a!#w+/K!%%54M!%0|\7Q4cg02iES;hg02j1S;i!%-<$jZS;j!s1%k!&D5$!v8,kg02kdS;l!sj$!#t>&S;mO3Q!s;&JO2S;nO3g02lMS;oO2S;p!t>%Q!s/9!#j_$O3!s$%S;q!#jjLg02m9S;r!#jdUuQ:7!%1}&UO2S;s!#jd&!sudWO2S;t!sulYO2S;!%4KK!s^,[O2S;v!#l?+7O7S;w!#n:`r!%405!y6-xO3S;!&#QH;yQ4xQ7k!#n/O!&rJ'0Q!&rz00Q!&rj00Q!&rZ,0Q!&rJ+S;z!&9P,Uf1!u5/{O2Q1KQ;{Q4_O!#nb3f~fT!#nag!tU$|!#3K-;a!~w&}!#3C%UQ7Vf0Q1Ufu!to/~Q1kf1O3S<0!tw$~!s]$Q!%C41x!#;oD8R!%C40p+01NO2S<1Q;V!#;|7:!#9W%<2!#;|/v!#;|7QO2S<3!si1;Q3<Q:m!sM/PO2S<4!t83!#;|8w!#;|;9T!#;|D;Y!#;|7:!%rP%<5!#;|2v!#9l-O2Q9!$|O@:!%Q}%<6Q3MQ:!#>Z/OO2S<!$[-&;[Q;\Q8u!#;y'{Q3zfzQ1wfy!#;`-!#8I/N!#8I4PO!%:XYQ!#8L&Q;hQ;i!}A$mQ;j!s/$kQ;nO3O3Q;oO2S<8!sP&!s/9!#7^1<9!%;M2!s+47h!%;=-!s2GS<:!%;be!&4?%6O2S<;Q;x!%;W-1k!%;WK!#7pV<;Q:7Q!#9S`!sj&t!sjf!#9=H!sS&!#920!%==+rO8S<<!&5mGO!%<g-f0!|c,!#4g$!#7V'1!#7v11!#7v11!#7v-1!#7v,f!$:=%S<=!%=A4f0Q7sp+01Bf;fW!&6'g!#8N$R!s+$Q!s2-!s8+012R!#8#%;]!%;9$!#E]:;c!%<6-!#E11;d!sc%!#Dv4;e!s]/0Q;aQ!#9D,;}!s^&wQ7xQ<0Q1IQ1kQ;~!&M+-2^!$F'/7!$i5&7!$i5$<>O2S<?O!'-@0TQ19!sH$S<@!$De'<A!$De&!'-F2!sf$!sP,!$E421J!sH$O2Q<A!$?Q%<@O!$e<,2i!sG&S<B!%2/%<!$U,-<B!t+$!'-%0!tC+e!uZ$lO6!&ir&!$g,,<>!#4_$CQ!',e'!s9$!t$+CQ<@!$UK5y!#8J6!s+-8u!#<C'<7Q;[!#<6-<!&tV/fwO2S<D!#<$5RO2S<E!t'1;Q3<!#:`$!#<B2!#;s:x!#;s<!$rg&<F!#;v?VO4S<G!#;y+!#>50Q1Ufw!#;h1:J!#;h?;\!#;h%HQ3M!#>F$!#>949f!sK&IQ;X!#=o%S<!t#$f|Q;Rf{Q1wfz!#rzb!s%17}!#]_,<KO!#_B2<L!s95M!#_U%<!#^,$<N!#s+;!sd$!#_U,J!sA-K!sA&<>O4S<O!#iL/!wf5!wU8<@O2S<P!wD-!vM%S<Qf|!ws'!#`Q3:^O1S<RO1S<S!uK,TO2S<U!w&2!#_?1<NO2S<V!#_?2RO2Q<V!#_?2<N!#_?@<!#_?'<W!#_?-!s^$<W!$YYV9T!}:,4Q<I!}:0H!}:0xO2S<X!}:6SO2S<Y!t'1!}:%VO4Q!}T3!}:;y!}:<!wr%O4S<Z!}:@[O4S<[!xc-6Q3gQ:T!|vAX!|Q&\Q3M!#3<1<5Q;W!~a&S<]!|e$}Q<Uf|Q1wf{!#kI5<CQ<@!$~G6yQ!yw$!yE4!#j>B!}O2!sD4!%M?&S<!$cY3!s$3S<_!}<'_!}<%`Q6rg02m]S<a!#}+5<^!}A0!}\/2xO!#ik-8F!#iE%!%?b$S<bO4S<c!}W&!up$!&$I&nOS<dQ19Q<DQ<@O3S<e!},:2Q!'r\1<fO2S<g!sU4;Q!}L/hO2S<i!#iv1<j!}]B`O2S<k!}]2<UO2Q<k!}]4`!}]Bc!}]+l!}]0`O1Q<l!#iv;!{E5!{42<P!{4-!zN'f0!zM;!#iK&<!$L9&<U!#iK+<b!#iK,<U!#iK6<jQ74Q<eQ<TQ<fQ<h!#iK%<b!#i@%<f!#iK'<h!#iK+<eQ!#iK-!x]&X!x]$!#iK0!sA%!#3e$z!#?p%!#i>3}!#4tD:!#4t,YQ<!&S'8<1!~H&m!#5,/{O2S<n!#5,5VO2S<o!sl1;Q3<Q<5!sM/UO2S<!$u`A!#5:&|!#5:;;YO!#TCC<2!#TC7;W!uN&qQ<PQ;V!#5E?<!$9I%<rQ3M!#8>$!u@+TO2S<s!sR&<HQ<4Q:m!te%O4p+01AQ!#h}&<gQ!|r3p+01@Q1wf~!#i$0S2K!$ZP$S!#i$'!xe/y!xe&S<t!%~u-7~!|H%!s1$!#g[%!#=R$uO3S<vdS<wQ<v!#JD%<u!#Ie'g02o<S<x!#i$-f|!#G>$yf0O2S<z!%|_1~!#Je,!s_+!y%$!#I4${!#hp-<y!#Jx+<xf0!sJ&|!#hp/f|Q;ff|Q;gf|!#W@/T!#W@4V!#hc[!#fxNQ!#cPE!&}HC!#b`QS<}!tu$zQ1HQ!&{#%!#a`5S<~f!yT$Hf]!#afk=!xA/f|!wl%=1!&$77<x!&$7%=!&~\$!z6%f2f1O3S=!#S7&=4!s>&1f0O3S=5!sd,!&$C$=6!&$C$=!$gP%Q=7!sX&3f2O3S=8!%ee'oY!%eeCM!s+$NS=9!t}&=4!&$?/=:f0f~Q7~!tt%;!t9&~Q7~O3S=<!#ck1p+01B!#6GD;[!#cn4WO2S==Q<m!#6T8E!#3W$=>!#5J-p!%|a%=?!#6W5ZO2S=@!so1!#6W$\!sM/YO2S=A!t>3!#6W7p!&$h$!#6Z9<5!#6ZEq!#6Z7<!&b?%=BQ<PQ<2!#6Z@Y!sS&CQ3MQ<H!uC/XO2S=D!sR&<rQ<sQ<I!#6Z&S=Ep+01EQ<gp+01DQ1wp+01C!#cg;W!#3M4Y!#cg^!#3P,!#awa!#^I$!%v:%~!#aa4!#^FR!#nO%7~O3Q!#]I?Kf;f`!#]ImS!s+$Q!s2-!s8+012S!~['t!#\+$!#:'9Q<z!#]I0!#9b0{!#]I-!#9O/|!#]I/f|Q!#4~,=!#ES$!#4t2=2!s=$g0309S=FQ=3!+Hx'=GQ=FQ=5O!#<o&=6!sR$S=H!#4Y&H!sH$8!sY'g030R!%s9K=I!#4R&G!%s9/=JQ=;!t#$<O1!#L}-!#4<$!{\+i!{\8!$8IN2!sD4!#MF&!$|2-S=!#WT3!s$3S=L!#M;%=LO2O3S=MQ6rQ!#M67=K!#WQ;!tD$!$7{<!s%%!&O#2=N!#M\%=N!tI%OO4S=P!#M\%!vL'!#IJ%dQ19Q=?!%DD$=QQ!&N-5!#M1$RO1S=R!t3,SO2S=T!#M61=U!#4#9!#M</=MO2S=!#Ws2<iO2Q=!#Ws3=M!#M<@!uO$O4O2S=!#Ws/!s^$=W!$84A!s+5<I!#:Y'=DQ<r!#:L-=C!#:;2AO2S=!#Ws6[O2S=!#Ws6<qO4Q!#:U2!#:-=B!#:-<2!#:-Em!#:--=>Q<PQ<6!#9u@s!#9u%ZQ3M!#<:$!#<,4<4!sK&[Q<p!#;`'!#IU$F!#Be$E!xt&D!#P_<!z;'2^!#PQ+i!#Pj+=O!#Pj-i!#Pj6=UQ74Q=QQ<hQ6zQ=S!#Pj%=OQ!&Q:'=S!#Pb+=QQ!#Pb4=X!{e$!#Pb;!{2$O2!sK,!#AG1F!ylF!&BE+=YQ=>!#A:8!&{I%=\!y}3DO2S=]!y}6^O2S=!%xa1!y}$=[!sM/]O2S=_!t>3!z2<E!z2=\!z2E=B!#A:8!$=V%=`!zC$q!zC@==!sS&a!zC$r!uC/\O2S=b!sR&=C!}]$H!z?/IQ!&Pt,!#4R2p+01H!zY&G!#Pq0T2K!#9i$T!#Pq6!}C+mO3S=c!#Pt-1J!#Pt'1JQ2iO3S=ddS=eQ=d!#=d%2i!#=,,!#Pd/!w7&O2S=f!#J]$g!$:Y1J!#Pg6!x}$1JO2S=h!#Pg-=fQ!#Pg0!sJ%i!#Pg/!}V%;f!s-&g!s-%!#DI-\!#DI4^!#PpX<}Q!#NX&Pfe!#NXlj!v2-!u6%!u`%k!v+%=9Q=:!tE%G!'Mu%S=l!wl%!s;'O3S=m!#LP5J!~/Fm!#LP4_O2S=nQ=\!~<8=!&{X%=o!~<3!%rM%!~92bO2S=!%id6=Z!sM/aO2S=q!t;3!~9<I!~9<=[!~9F`!~98=!'0;%=rQ<P!~^$!~9?!#LM&sQ3MQ=C!uC/`O2S=t!sR&=aQ=b!~Z$!s$%S=up+01MQ6{p+01L!}{&K!#LM;_!{&5a!#LM^!$09,!#LMhr!#LEi1J!#LEBSf;fh!#LEmT!s+$Q!s2-!s8+01!$+m$3YQ=!$&H$Q!#5_:=g!$&h1!#5@-=h!#LE-!#5,-=i!#LE/!~[%!~n-=k!tE&IQ=JQ=lQ=FQ=m!#JY4JQ!yh'=T!yh8!#pdK!#{M4!s++8!#GY+vO1!s$AS=w!#JT&w!#I1$xQ6rg031!$nl'W!#JV,v!#JV;17!#JV3~O1S=y!#J8&!+-[$=zO4S={!#J8&!v'&!#pq%31eS=|Q19Q1f!#;;%}Q1u!#J=3;Q!#J5-~O2S>0!#J51>1!}g:!#J50xO2S>2!#J51=TO2Q>2!#J53x!#J5A{!#J5&>3!#J5/xO1Q>3!#J5Tr!#CG+tQ=a!#J5/s!#7x2I!#7x7cO2S>!$&[1!#7x$`O4Q=!#lkH!zw$!#7k<B!#7kE!%U|/=oQ<PQ=>!#7Z@b!#7Z$>5Q3M!#9w$!#9j4=D!sK&6Q=_!#9E'!#Bq$N!}]%M!xq&L!#J2;!z0+!#J2,=T!#J2,z!#J2,=T!#J26>1Q74Q=}Q=SQ1tQ=~!#J2&z!#C5&t!#sv'=~!#J:,}Q!#J:-=}f0O3S>7Q3YQ>7!#>b2N!yJE=>!yJ+>4Q=o!#>U8!%93%>8!y[3L!y[8fO2!si1!yX$>6!sJ/e!sJ3!yb>M!yb=Z!ybFr!#>O8_!uK&9!ys$`!ysAn!sS&:!ys$a!u@/dO2S>;!vn's!}2$C!yo/QQ!#Ib&1uQ!#4#2p+01P!z1&O!#Ib0U2K5pB112U!#Ib'=!$O+&J!s4&!#Or&f0!#Gc+2f0g032RS><!'qv%1Z!$lt$2S>=!#IN&fO2S>>O2S>?g032oQ1fO1S>@!#:A'>!&tK/!&fL$!#tT$MQ>>O3S>AdS>BQ>!$=>$EQ>>!#;F+><Q>=f0O2S>C!#t21M!#</,!sM$!&mK$>D!#np7><!#np%>E!sF&I!&p%/>F!&UN$!&p%+><!#nd%>G!#nd$>!#a1&>HQ1I!&p%034`!#n^J!th&>F!#n[-f0!#^09!s%~!s%B:DO1!s$~1O1S>IQ7Mf1O3S>JQ1IQ!s6$O2g035@!#40/R!#40E\!#Kl4gO2Q>8!#4:8p!sR-!#47+PO2S>K!#4:5j!#4:8!$$f/i!#4:M!$xP1S>L!#4=,>6!#4=D>9!#4=8q!sl%<PQ=r!#4:?>!#]n$Q3MQ=s!u=/h!u=+>:Q>;Q=a!#44&S>Mp+01UQ1up+01T!#3v%S!#3v+S>NQ1RQ1S!vR$!+L>/!v@$!t-$!wa$!+LG'Q>KQ<@Q94p+01d!+L6'p+01cp+01bp+01aQ>Lp+01_p+01^p+01]p+01\p+01[Q1mp+01Yp+01Xp+01Wp+01VOOp!t{COQ2fQ1DQ>!%~2%!s1$Q>OO3ep+01!tg&O2O!#Ke$U!#J%,!s22012U!#6[+!#ID&!#6[3!#IC'2f0Q>?Q!#5~0!s]$!#5a;C!#p#1!#5W/D!#oH7>E!s=%5!#}%&>PQ5!#8S&>G!#o9$>Q!#5-&Q!&~o$!&cM,36j!#o:J!#5-&P!#o7-Q>JQ1KQ7MQ>IO2S>R!#W%5!~;$!yp'>0!ws:!#RO1g!#RO4i!#RO[!&p33!$Z{$!#RV_!#ww%MO2!$Zh+>I!#x,4!&mi92O6!#R~AOp-0Q>Rf1!#Rj,!#Rd$f;!#\ih!{B'!{Z?n0112201!#Eg$f0!%g8%!sP%2O!sx%!#SIA!sj:T!sj0!#yTA!sj:S!sj'ODi2V3sf!uS%V!s+$!$XrA!sy:R!sy,ODQ9yg037JS>Sfn!z_0F!z_5HO!$3~~!$3~s!zr%5=!'#$,!$ohF!$4'0!+$|$!#ZM-f0fy!%^Hi2O6!$@F/pQ:bO4eODi2W3sf!se%W!s+$Vi2X3RD!tD%X!yj&V!s-,!s85!s-$!&tb'!&tt8!y9:!sJ%!y9$!%jO%61O2Q>SQ60Q!+/10!'--07!yK59O!+/1bkfgO!+/1o`O!xK$`!+/1+!wP4aQ64!wP$!sb$!wI+Y2RG!s2$Yi2Z2R!sD%Z!wD,i2[2TY!s2$[i2\2T!|{%\!t&0Z!#?H$fr!+d]0q!+d5$!+d]&!&Iv'!$D6$YO2O2fmfl!+dW+!+dQ7!+pN$OOf]Q2Bf\Q1wf[!#9{-ei2]2L!#55$]i2^3LZ!vP%^i2_4SSP!#U:$_i2`4SSP!%TI$!#J:%!#<0'10121!#<0,Qi2a3VAA!s3$a!sSEb2BY!s2$b!sREc2ST!s2$c!sR+1!sR;d4FRhi!s4$d!sTEe2W!#LA$e!sREf2M!#9#$f!sREg2MI!s2$g!sR=i2h3FI'!w@$hi2i2HK!sY$ii2j2C!ug%ji2k3Hk!#Ah$ki2l2F!s~%li2m2_!'$/$mi2n2t!+L3$ni2o2!sV&oi2p1!~D%p!s+$Mi2q2fc!s2$qi2r2F!+Xm$ri2s3x3!xW%si2t3x3!uA%ti2u3x!#5q%ui2v3x28!s3$vi2w3x27!s3$wi2x3x26!s3$xi2y3x25!s3$yi2z3x!#B>%zi2{3x2!tl%{i2|3x2!z&%|i2}3x2!tP%}i2~3x2!tP%~i303x1!tP$30i313x1!tP$31i323x1!t%$32i333x1!t%$33i343x1!st$34i352x!tv$35i362x!tu$36i372x!tt$37i382!+B3$38g039H!,Hy3!,W8~!,W8~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
