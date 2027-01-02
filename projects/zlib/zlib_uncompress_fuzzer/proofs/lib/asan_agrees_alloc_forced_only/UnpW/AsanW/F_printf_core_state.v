(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import Printf_zfacts F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_state () := KReplay.lz_vm "#$^JI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common7ctx_all!uv<4unit!tg~!tg;4finv!td25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zD>Z01!s`>tC9!u]sSpec6Prelim7zlength!uL82eq00!tMt6C!vk$<P!v~%model9conv_type!ud~im4znthK!|eC1!tRuLibA5ExecF4evtF!zx~W4AImg5asegs!u>t3Lib6MState2MS!t,x5Frame3mkRC!#8%?7Z_to_bv!|H<3add!}'@3!sD@2!y=D2!|${8PropExec7seg_rom!w/x3Mem7mem_inv!x8~5munch!#7Q~!#7Q71W!uJ~5wmono!t/x4Step8rw_cells!vU~!vU98hi!tH&!~:~stk!{8|8bytes_at!#:U{F_fmt_fp_lib2zb!wi~W9F_pop_arg7va_area!t<~W:F_syscalls7got_ssp!#5Z;4list02I!y<xCells4cell00K!t0~!t0$1!vq~!vq/9ssp_guard!vsB1!~S~!~S99zb_!#D47!ti,3nat00C!#;Y;!se%!~4yArr;u64s_!t3~3Arr4u64s!uY23Nat3mulK!v7@2!sEA!x@~nW=!#Gm%zfacts?!#Gn'_range!tH~!tH2<!tH,ty!#Jl8or!yY4!s@%8eq_ind_r!#B0~pExec6v_addi!#TY@3Sem2w0!#EV@9bv_signedK!#W%C1!sqAD!#FI%_obligation_1K!#NO:!ssB;bv_un!th%!#@0|D!t1'_!u2'add!#K5~6w0_lit!x#E5alu64K!sN@5Instr5aluop01!#ZVH4sext!z^~!z^%8alu!z`%!t8s!#Q9$StepF<sf_evtF_step!vHHinstr08K!vHItree02!sSO!wJ<!#]_A:fetch_word!#[s<bool!#a<-!sF82!tPZ8is_ec!#]C?prod!#`9<!w-6!tz>!sr$!zpCDecodeC:d!s-$_any!}Px8!yc$ast8sf_congTK!vbY>!#bm&result0!#5R84Tru!y@$!#979trans!sD87f_equal!#V%;7add_0_r!#BX~!#BX7;z!#Ku$read!#M%{2waC4!up&9micromega;ZifyClasses7rew_iff!v?<6of_nat!#Yb<mul!t2B5mkrel!wf9iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!#CT'!t7C!sIA9is_nonneg!v-<>pow_po!sND3powI!{S=!#gw<:pow!t'&I!v15:ZM!v<,!s_$!yf$!#lW-!#3_2list00K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#Kt<!#pf$!t8J5!w+<8B!uN&!sH6!zY-CZ!sT$Checker_sound!#=<A1!sxA=!sx0C!z1<4find!#>/Y=ov_read_byte!#`/~!#`/87fmt_rng!#F3Izext!#JN@:bv_extract!#j-=N!#C%L6BvBase@le!vA%_to_wor!#:~|3zxb!t'|Azext!v?'!uG$!vmA6!#Lyy!#JG29b_add!#KZw!#Cb/<sf_load_goa!#XT,5Lists7ListDef6Forall!#oxu!#v7,6acc_in!#M/~=rng_acc_litZ'!#6HD3!v/C!$'I,!sG90!#N=M6!sRHmsize!#zau!y+0?sf_install!y4$I!#TEC4core!ueC!sO,!#TCI9bvmap_se!{l~Fast7sf_refl!z;~FAeff_fp!||%intro!vKE3eff!$$={!td$;sf!{x$conv!zjN5!sRG;branch_cond05!x`I6bv_ltu!#R/~!#R/+1!#6Z~!#6Z$!uy&pc!#JB<ltb!#MM76!#dd$!s_<4lan!#<dx7ZBridgeA!#a<'lit_!t=$!#PP;ltb_lt!u?89False!uB$!#h}~!#h}0land_M64_neg!#88D6!sIE7!x0=opp!#JNE3!#Op75!v;$!#Oq=!vx$ge!#?X~pExec5v_mul!#eWD7mul_di!#34Hmulop!#4pu!u34m_mul!#4oMB!ta~!ta%7v_aui!~W>6shiftl!}xx4StepF!#l36_r!#o^Dconca!#j'~!#j'$7b!v@%!w}N2!{m~!{m+!#IV~!#IV&7!#lw%!urN:!#QC~!#QC7<states0!#cF$!{-;9add_assocC3!yp%7tactics<!#eo%_help!#VtH1!#;Q;sym!#;3~eBinr64_!#;9-!t>~ge6zr_litK!#X@?!#`m/2!vaD5Psatz!#:l7!sO84!#;==3Pol!#[rE!sp&2!u>N!#_gF6!#E7S1!#E7Leqb!#=c<!sC?6eqb_eq!zb83no!#j_<7eqb_neq!uLT3!#G]Ns!#E;=eb!{4~ge=!tO%_zero_r!#@[=eb_le!#L@yExecF7evtF_eq!tRAgt!#6L~!#6L76u8_li!tF~!tF:7S_STATE".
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
  Hypothesis SEP_F : ((859352 <= Fp /\ Fp + 232 <= 886264) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6797312 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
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
        [ match goal with H : rw_cells _ _ 854760 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6797304 _ |- _ => exact H end ]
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
  Lemma L_STATE : S_STATE.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_state ()) [] "#,]>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1S1=Q1:O2Q10Q11Q!tI%>O1S1?!sc%3LS1@!sD'!tq$AO1S1BO1pB1!ua$Cg003nS1Dp-0!s:%g0055S1EQ1Eg005Sp,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007LS1Fg007lS1Gp,2Fpp,1Bp,2BS!u8-!u-m!t|Pf4OJg009bS1Hg00:=S1Ig00:YS1Jf3O2g00;7S1Kf3g00;SQ1E!sp%O2S1LO2!sG$=8S1MQ1@Q1EO1g00=Rg00?AS1N!sR%f4O2!s?$@cS1OQ1Ef3O2O3!yx+AES1Pg00BfS1Q!xW%f8g00DMS1Rg00ElS1SfPg00GKS1TQ19g00H1S1Up,1qg00HNS1V!|12Q1;!z0&WO1!s$-2S1XO2S1Y!yK,fOfNfMQ!t$+lS1ZQ!{R&;Q!|m%[!{Z%\!sh%]!sS%Q!sN&!s%z!|v&^O1S1_O1S1`O1S1aO1S1b!uH,S1c!uW0!s$<S1d!u4%e!u4'V!t2%2S1f!s9%f6O2f1f0fJ!sI-!u|%2Q!tW%g!sq%h!s^%i!v#-!s9&j!s9-!wF$kO2S1lfIfHfG!sB'UQ!x'$Af7O2!sP$!tV$O2fEfDfCfBfA!sP'JO2S1mf?f>f=f<OOf;!t--2!tl-!s%;;!sG4!vy,nO1S1o!s2%pO1S1qO1S1r!vb?sO2S1tf:g00IJS1uQ1:O1S1vf9g00IlS1wQ1QO1O7O4i202a3pB1120i212a2!s2$1f3Q!~g~!~g[8OJQ!~b$KUS1xQ1Qf9O2!s8%M6S1yg00NW!u+31q!t0&2APO6S1z!tD$f9O3!s`%PJS1{Q1Q!s=2QkS1|!t1$!xv%qQ!}v0!yz&}!w:$2S1~g00SN!vB&!v>m!v4&O>S20O4!th%UHS21!th$!uO$Q1X!s@'VgS22!s@&1Ag00XIS23!#5d%1!sL'Z1S24!sc$!vy,!ul$Q!ug&g00[_S25g00]NS26g00]nS27g00_PS28!#45'a2S29!#67%bcS2:Q27O1O3S2;O4!st'Q29Q26Q27Q28!uG,1Q!sT-<O4O2!s$/Q1PQ!#6f'9Q1RQ1SfQQ!#5h/PfOfNQ1]Q1eQ1f!#5s&!}k'8!}a$LfKQ1iQ1jQ1lfJ!~>%fF!}x,f@!}l%OOf<!}jC!#5P12Q1q!},02=O1S2>O1S2?O1S2@!sD-2S2Af;Q1vf:Q!}4-f4Q!{,%;!{,$Q1yQ!z]'<!wX&!zX,<!wj/<Q1~Q!y%&Q!x|%<!x|0Q!xw%<p,1AQ!xr2Q24!sT$!xm9<Q25Q!x/-<!x/$!wi6!t~0=!t~4=!s{/=!t~5=!t~7=!t~;=!t~<=!t~2=!t~7!yg0=!yg&U!yg1TfSfR!yg,Q!yg1<!yg$PfO!yg,NfMfLfK!yo7OOf@Q2Af?Q1vf>!xb00!vU/?!vU4@!uR/@!vU5@!vU7@!vU;@!vU<@!vU2@!vU9!tj0A!sg/A!tj5A!tj7A!tj;A!tj<A!tj2A!tj5!x?0A!x?&Y!x?1XfWfV!x?,U!x?1@!x?$TfS!x?,RfQ!#3]$!xG5OOfDQ2AfCQ1vfB!x?3!vA,C!u>/D!vA5D!vA7D!vA;D!vA<D!vA2D!vA7!sS'E!tV5E!tV7E!tV;E!tV<E!tV2E!tV3!wo0E!wo&]!wo1\f[fZ!wo,Y!wo1D!wo$XfW!wo,VfU!}e%!ww5OOfHQ2AfGQ1vfF!wo3!tr$G!v,5H!v,7H!v,;H!v,<H!v,2H!v,5!tA'I!tA7I!tA;I!tA<I!tA2I!tA1!wF0I!wF&a!wF1`f_f^!wF,]!wF1H!wF$\f[!wF,ZfY!|l%!wN5OOfLQ2AfKQ1vfJ!wF2!up%K!up7L!up;L!up<L!up2L!up3!t&'M!t&;M!t&<M!t&2M!t&/!vr0M!vr&e!vr1dfcfb!vr,a!vr1L!vr$`f_!vr,^f]!{o%!vz5OOfPQ2AfOQ1vfN!vr3!uY$O!uY;P!uY<P!uY2P!uY1!sd$Q!sd<Q!sd2Q!sd,!v=0Q!v=&i!v=1hfgff!v=,e!v=1P!v=$dfc!v=,bfa!zf%!vE5OOfTQ2AfSQ1vfR!v=34fS!u;<T!u;2T!u;/!sK'U!sK2U!sK'!u^0U!u^&m!u^1lfkfj!u^,i!u^1T!u^$hfg!u^,ffe!yR%!uf5OOfXQ2AfWQ1vfV!#517W!tz2X!tz'g00cC!y3'Q1Mg00e>S2Bg00e]S2CQ1B!yT/2S2DQ2C!#YB-2EO3S2Fg00f=!vj+1Q1MQ2B!sQ$Bg00gb!sA,O2S2Gg00i@g00iWS2HQ!s%7g00j6S2IO!#Q~22J!s}$:!sx+2S2KO2S2LO3S2Mg00jUQ!#Z_'YO2S2NfXfT!xO&I!#XI&7O1S2OO1S2PQ2NO2Q1IQ2N!#I_&!#IA$_!t@%Q!s,%RO!#[|$lO!t-,ZO2fYfUO3g00nFS2SQ1MQ1EfY!so$[O1S2TO3Q!s>22Q1<O1S2UO1S2V!sF5;!sF&WO1S2XO3!sC3oO1S2YO1S2ZO3!#5,$g00n`S2[!#]/$o>S2\g010fS2]g011KS2^Q11!sa&_g0123S2`Q2_Q1Jg012VS2a!s4%O2O3S2bO2S2cO2Q1:!tL$:f0Q1mO3i221bpB0122S2dQ!t?$Q1m!sM+Q2\f0Q!s`%mO3!sP%!sM'!#Y9'J!sH$O2Q2dg013IS2e!sn%O2S2f!sO+g013cS2g!s4$!sB$h!s_&S2ig014MS2j!st+6!tP'i!tI$e!t_+Q1m!t`,eQ!v0$6<S2kO6g017_S2lg018GS2m!sC%93S2n!v+$9Q2bO3S2oO3S2pg019^S2qQ2]Q2_!sA$!tD,p!u}%eS2rO3g01;HS2s!~h,]Q1Sfu!~e1tfsfr!~e,q!~e1\O2S2!|r$ufpfo!~k,nfm!#3H$fi!#60$!~{,OOf`Q2Af_Q1vf^!~k'Q2`Q1>!#a',!#R%0!y~%vO1S2w!|z1xQ2aQ1>Q2x!y+%yg01=1S2zQ2m!s{$=Q2X!sJ$=Q2X!sJ%{!s?&1J!s?&!yi%Q2bO4S2|!tT$4O1S2}Q1Rg01=]S2~!v`$!s+?g01>J!#]I$30Q1OQ1:faO2Q30O4!s5%Q1iO2S31!s9-frO2S32!sn&!s^+i!s^&S33!sP'!w[$O2S34!tI0!sY+m!sY+5!t<'mO2S36!sO3e!sO+7O4O4S38!s?&uO2S39!uU6!sa'Q1l!sb+:!s9'eO2S3;!t33g!sO+<O4S3=!s=&tO2S3>!u79k!sY+?!s8&!ue$@!sN3c!sN+AO4S3BO4O4Q1v!wc<!u4,j!s`+C!s9']O2S3D!t13h!sO+E!wE-t!t^$F!u49!v8,G!t&&2!vn$H!sO3d!sO+I!u0%!tW%YO2S3J!u5>fn!s_+K!s['fO2S3L!sO3f!sO+M!y}+sO2S3N!t#9!v5,O!s8&oO2S3P!sN3b!sN+QO4!yQ%RO4S3Sf`!#\r3!}r$2@O1S3T!}e+2S3U!~V2O7Q2eQ1@Q1?O1S3V!t9$?Q2yO2S3WO2Q1MQ3Vg01?7S3XQ1QQ2AO2Q3WO3dQ2eg01@9S3Yg01@YS3ZO2S3[!sZ$Yg01A9S3\Q2yO1Q3Z!sW%Q1@g01B9S3]g01BYS3^Q1EO2S3_O1S3`Q1OQ3_g01CES3aQ!sD$Q2|Q2}O4O2S3b!ta&`g01CeS3c!t,&bO3dg01DVS3dQ!#q3%1F=S3eQ1DQ1R!z\<!w&&QQ!~u'3NQ3OO4S3fQ!~I+!x`'f0O2S3gQ3M!yQ,fvO2S3h!su1:Q3;Q3EO4S3iQ!~2+!zY'fqO2S3jQ!z@%!|L;3CQ3DQ33O4Q!{[+!#3b+!#8U-]!#K~%!#3W$Q!{,;3P!yU&kQ3LQ3<O4Q3>Q!}w%S3lO4faQ3Uf`Q1vf_!#DT,2i231tpB0123!#:c$f0O5g01GES3mQ!#:a0!zL$!y}4!#9UA1;!s+4p!#9Y'3n!s,%oO!#Co23p!#9s%3pO2O3S3qQ!#9n-!t<%2UO1S3rO1S3s!#9e&ZQ!st$2O3!sQ-oO1S3t!sI&3t!#:0+3uQ2}!yZ338!xF-=Q!#6S43H!yf&@Q3A!xV,3RO4!}f6;Q!}^,S3!yi$w!}a8!}Y+3!y[$x!}Y'Q!}T%3UO2Q3xO3dQ!}?'Q3\Q3q!}:/!|u'Q!|p+!uY$!|p%y!|p'Q3c!s^&y!su$!|f&Q!|a>!|B236!|8'!|-+!{u/!vI,g!zW&zQ!{|2!zT'w!zT6!zO'l!x`$uQ2oO3S3{Q2ug01GaS3|!t,${!#E'+2t!#vr$3}O2S3~Q2uQ!sK6gQ19Q2uO2!#?}$2Q3~Q2q!t0$!#CW$Q2j!sq'O6g01H?S40Q1EQ!}N'O1S41Q3}Q2tg01H\S42Q2tO1O6O6O5Q3mg01I=f^p!#tb'f\g01K:S43!sO$S44f>g01LVS45Q2M!#IT$g01M=S46Q2GO1S47g01M]S48Q1kQ46Q2KO1S49O2S4:O3S4;g01N:S4<Q2B!tl$MQ2BO1Q4!#Ef$EO1Q2BQ2Bg01N_!s9%Q46f1!sI$f0O1!#Jt$2Bf1f0O3g01O<!s1$2O3i241y!wG$4i251x!s1$5S4=Q2GQ4!#9J$EQ47O2Q2LQ4:g01O_!t=%!t\'!$/&$1PEQ46!s%'8g01PeQ2JQ1k!sj&1kO2S4>Q2KQ49!s~'9O2OBO<S4?f3O4Q4;Q45Q2F!u;+Q2DO1S4@!s1$EO1S4AO3S4BQ!v'?4=Q2DQ4@!t3'@O2Q2EQ4A!s7'AO2O<S4Cf5O4Q4Bg01QHS4D!t0&EQ1IQ1J!sM$S4FQ4D!wX&G!s?'!wa$H!s?$!tm$I!s?'@O2S4J!s?$!xH$K!s?'7O2S4Lg01QmS4M!#35&!#}w$4N!#6M+2!$+6%S4OO2S4PQ1K!sf$NO2S4Q!st'OO2!s?%g01RUS4RQ4N!s<$S4SO2!$3g$!$4%%4T!s['!si$Ug01S2S4Vg01SNS4W!s`%f1O3pB0000i262Ha!xt$6S4XQ4UQ4V!si'!t'/!sF$YQ4MQ!u6&8O1S4ZO2S4[Q!ty,Z!ty'Q!tt&!sH$\!tt3]!t7&!t_&Z!t_,!tY'^!tY1\!tY3_!zJ&2:g01T2S4`O1g01T^S4aQ!s3&U>S4b!zl%U\S4cQ1Ef2O2S4df1g01V:S4e!yY$O4g01VXS4f!$2M%1W6S4gg01WZS4h!s;'XES4iQ1FQ1Fg01XdS4jg01YDS4kQ!sL&Q!sG'Q!sB%hS4l!sB:ZLS4m!tl%[7S4n!uG$JO2S4og01[ZS4pg01\AS4q!sA$3O2S4r!ty$\dS4sO7S4tQ!t,9Q!t$$Q4rg01]DS4uQ!sk&!zD&2S4vO4Q4sO7O7S4wQ1uQ1FO1Q4wO8g01]!uG-jO2S4xg01^Mf0f2Q2e!#DS$_?S4yO2S4z!#Df'__f0f2O2Q4y!#C]$`K!uL%f1O3O4S4{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y+$:i2;4__x!#97$;S4|!#4>&!#[C$Jf0!z<$f0f!uX$}!#`b%!sA$!s8$~Q1Kf1!xr$50O2S51!yk-:!s+$;S52f0Q4AfgfcO3i2<7__arith!t`$<i2=7__sat32!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A5cstr!sh%Ai2B!s5$1!s5$Bi2C!s5$0!s5$Ci2D4cstr!s4$Di2E4LZB!sB%Ei2F3LU!s3%F!ub,\!u}%\Q!$:l$eQ!#Yy$44O2O8Q!$:u$4aQ1BO1S53O1S54g01`jS55Q1Qf^Q44Q2HQ2I!#g|$OQ53Q26Q1BQ1TQ1A!#^a+\!#[/$:!sq&6O3O2O3g01aoS57!sK%p,2HFf]Q!#;V$4;Q4?f4!#8J-4BQ4Cf6O4!s0$EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4PQ4TQ4XQ4YQ4[Q4]Q4^Q4_Q4|Q!wv'hfdO!wI%<!w`%!wU%!wJ%!w?%!w6%!w,%!v|%!vt%!vl%!ve3]!ve%]!ve'O4!sB+!uy,]O2S58!#5L$58!#DG,8O1O1S59O1S5:!vF%[Q1!#]J$!#Iz-^O2S5;O2S5<Q2cO2S5=Q!#_X%@!#Xc$5>Q1@Q53Q5>Q!wh%af0!wg11:g01chS5?!wf$9g01dSS5@!s1%e<S5AQ1Ag01eZS5Bf0O1O4O3S5CO2S5DQ1vi2G2bsn10112500021112G00!#K|/2g!t+$!xr1_O!#yv'S5E!#aM&S5F!#aP25;!#aP&!sB&EQ5;!#=i%!uY6!s_%f!}]$G!ud-!t}$!tw65EO3i2H1z!tO$HQ2[Q5!z{@^!u%%HQ56O3S5IO2!sW$!t[0f0!t>;S5J!tA&I1o!tA$I!ug%g01fZS5KQ5HO1S5L!x;&5>Q3gQ!v?,Q2e!t7$!v}45H!vk'M!#IG$!sL+5LO2Q5MO3eQ!xV'Q!xQ$Q!xL$Q5BQ5!vB$!}9$h7S5N!tS$O6!vr&`Q5<!vh,f1O6!w^&1JO2Q42Q5;!sT$!#Gy15<O2!#er&5OQ2j!x9+6!x&9`Q5O!wxGM!#fH%!sh8=!shKg01ibS5P!ty%!#Jl$5Qg01jGS5R!s9$!#fN-5>g01l2S5S!t7&Q!t7'!tP$C!we$GS5TO5S5U!ts0!s5$Q5>e!w#$m]S5VQ3]!~3$BO2S5Wg01n>S5X!#S[$O1Q3a!sD%!~Q1_O2S5YO2!uX,S5ZQ2:Q5WO1S5[g01oaS5\!$P-&1AQ4AQ5Y!tw+1!$E3$p,6RG_fmt!#HA&!$EJ&S5]Q4z!#6q/6!#6q48!#6qX!#Iz&Q2:Q4`O1Q!#BO%Q4bQ1EQ4df1Q!#BJ$3O2O4Q!#B3%Q4g!#@88!#Ar7!#@fAoQ4pQ!#@Q'!sSBvQ!#A6+;!v@+^!#A6'!#A3+!tYWrQ4pg021KS5_!s7'vO3S5`!tlH!s[%5`Q!#D/%!x1,aO3Q4pQ!s|+5^O3!u&+O8Q4xQ4{pB2127!s+$8!s+$9!#Aa$!#AY$i2J4__x!#3y$J!x$,51!#:h$f1Q1U!#AG&bO2Q1I!~p$b!tV,!sG%!#t8%!#Ad4!s+$J!#<o$j!{C$fO4!#<sdO:g021nQ5WQ!|\,O2S5cO6g022OS5d!sC1Q26!s7$ZQ5[O3O3!#]t/a!#XA5!#Wq/7!#a|+hQ35O4Q!#mD43j!#X;$5eQ36Q33O4O4S5f!#aP%yO2S5g!sZ1!#b'$?O4S5h!sM&xO2S5i!t%3!#aQ5`O2S5jO2S5kO2S5l!tJ&mQ3>Q3<!#gm%5n!#b`?GO4S5oQ!#k@43@!su&pQ5lQ3E!#b\@!#i3%5qQ3LQ3O!#dn'wO2S5r!sO'KQ3N!#[|%S5sO4O4fdQ3wfcQ1vfb!#b-A!s%2!sA2;Q3!$Qu3S5t!s95u!#b5%5uO2O3S5vg0230S5wg023\S5xQ3Z!#ao%!#ag'1ZQ!sq$!sW$y!sD'!#bP&3s!#b,&5S5z!#b,/!wC5!w2/5p!xD'B!#=u-f0!|V%!#AZ${!#?z2!xd$|O2S5}O1S5~O2!wd-!vt+1!#mJ4!#mM$?O1S60O1S6!v5,2S62!wK2O7S63!#br/5vO2S64!#br2wO2Q64!#br25v!#br@!vF$O4O2S65!#br-!s^$65O3dg024HS66Q1Q!tb'fbQ!#=Y%k!#=Y$67!#=-+TQ5!y{%eQ3]g0266S68Q1CO2S69Q3aQ!s4$g026_S6:g027HS6;!xL$:Q5yf0!{@6!{L0M!~^+5rQ3K!~^/5q!~M$O!{?$6<!{b&zO2S6=!sk1!~M%GO4S6>Q!~j3!~C8a!#Cq%6?!|q%6@Q39!x`&O4S6A!~=@5O4S6B!z1-eQ6?!#4G%!~+=N!t9&C!~+$?O4Q!#4>'3k!#3d+S6D!s,%EO5fe!wb&3w!{2'}O2S6FO3S6GfdQ1vO5fcO4!{@&5!#h9%63O2S6Hf1g0288S6IQ6HO1O;g029^S6J!#7e-1AQ67Q1Bg02;LS6KQ6:Q!x1-!#Fp'f0O3S6LQ!tf&!tM+O1i2K1v!tN$Kg02<4S6M!t+%Q67!yl$!yd&!#g`$67!#K`,j!#Yo$6NO2S6OQ5k!sK6!#G2%k!#h,+6OQ5R!t$$!#h,+!sq&O6Q!#h$'41Q6NQ5jQ42Q5j!#gs$f0O6Q1BQ3m!u#%S6PO6!#M'&!#W}$!$8x,b!#3{+!y%5!xp2!#JI%GO2S6Q!x{-!x=%feQ62!vP$fc!$8]-!#MJ&!#;z5!#5=J!vF$5|O2S6R!#4e3S6SO4fdQ!#493!#sfK!#8y7;Q!#t/5!s%+`O1S6T!#8p/6U!s3/V!sB/!s9%W!s95!$/'$>Q6!$/'$6Y!#tZ51nO1S6ZO1S6[!#9N+!st$!#tZ+!#9i-!tJ$!sA&2_!s8$UO1S6\Q!$6j$6\!t;%]O4S6^!#tu55f!#3i+5h!}z,5m!#3o1!yf$VQ1;Q!$:K%6_!#3z$`O2!#?0'Q1vQ6SO4S6a!#9V5;Q!#9F+S6bO2S6c!#9I3!#9F/6YO2S6d!#9F16!|D$d!#9F26Y!#9F@!uv$!#9F$e!#9F-!s^$6e!#u:D6<Q!#7R'!#7A-6@Q3g!#6m'!|gH!v9&!#=F&aO2S6f!~l$!|y1S6g!||%c!||5!#uW06RQ!$9G'6]O3O3S6hQ6`!#41&h!#412!|m$!x3%Q6`Q2q!si$_!sc$Q2jQ5|!sD%!#t`$!~22!xN$!x+4!#Bt<;!|s:!s>2!s;2;Q2v!yC%i!s,%j!|_/k!|p1!s$5S6l!}&'l!{m%mg02=\S6ng02>HS6o!|a&!||0k!#~X3_O1!sF-j!sF-1Q!}d%p!{M0!u;,\!t`3qQ2aQ6pQ6q!t`%rO4S6s!}O&!vt$3YQ1:g02?:S6t!wo$`Q1iO3S6u!#C86!#4[1!#5H-!$qb>6vO2S6w!sx9!#D&$x!sS,yO2S6zn010!s#$20000S6{!}sBmO2S6|!}s3cO2Q6|!}s4m!}sBs!}s+}!}s0mO1Q6}!#D;$?gS6~!}uW!#5A16f!|#&S70!#9z'!#54%!}F$f0!}E;4!x-%Q6u!#@z%6cQ2nQ6p!s2$rO3O3!s?,6FO3!vs-101Q6{g02ANS71Q6uQ6bQ6vQ6yQ2}!yK$r!#Z@%!x+$72!s4'yO2O9O4Q3mQ6uQ3Y!#pj$f0O2S73!w&&!yb%70!yb$f0O3!tw$!sA-!ut+!#4D'c!#3#+!s[+!#?6-e!$5nE3!#G8'6=Q5e!#Rp89!#Dz$74Q36Q35O!$5r+}O2S75!sW1!#GF$k!sJ+|O2S76!s{3!#GM5d!#GM$!t]%!xa2!uk+dO2S77!xn+8O2Q3?O!$6eC5p!$6e-!uQ,>!uQ&9!t?077!tW%G!#H2@h!sc&:Q3L!#Jm$!uh%{O2S7!$C9&5qQ5r!#Jw%O4O4fh!zA%f1Q6wQ!}l3fgQ1vff!#C;-i2L1KpB112Lf1!y%Bb!y%1S7<Q4yO3!#ao,!#7o-!#8J1!s%kd!#5-<!s$?S7=!s73>!#3Q$1EQ7>!#;]%1iO2S7?O3S7@dS7AQ7@!#Gw%7?!uZ$!#zB$2C9S7B!sZ'!vF4e!vF&S7C!y^%D!}D%E!vM$!#GM$f1Q7>!#I8$!w:$!su+!z3$7>O2S7F!sV$g02CVS7G!tT$D!tT+Q7Bf0!sO&H!t#/0g02D2S7IQ7C!#<|,!s%-!v%5JO2S7Kg02DPQ7CO1S7L!th/7K!t7&M!x_%!#{x+!tX'1!uX%N!sF&Kf2f1!#`y&S7O!#{y$0!#7b%!sX$!sG$S7P!sX$S7Q!sR%Q7QQ1Kf3f!#a_'g02F?!sc%f1n20!{7'1!{8$000i2M1!#Lp$Mi2N1n!s1$NS7R!tu&7O!{E$M!s+$NS7Sf0Q7I!ww0g!ww&Q!v#%TQ7>f1O3S7UQ1KQ!s6$O2g02F_S7V!#5\/i!#5\E5Q!$PC0~O2S7WQ74O4S7X!#5i55!$:p%7YQ36Q5e!#5i+p+01BO2S7Z!sZ1:Q3;Q6C!sM/AO2S7[!t%3!#5o5h!#5oFhO2S7\!{<&]!sV%kO!u8$^!#5r@79!#5r75i!uZ&_!#5r0!#~L$5p!#5r?6=!sc&`Q3LQ5q!un/@O2S7!#Q-&7:Q7;Q3K!#5s$S7bO4S7cflQ6wfkQ1vfj!#5b-Q!|s&IQ7]!xy$!yX$K!|u&!|m'Q1UQ7]Q4\O2S7dg02G>!s6$!#p6,?!#p64A!#p6[!#p03cQ1E!|K%e!#o~wn!tD$PO2S7fQ4pQ4r!#p1Hr!sS$!sd%R!#ql$!$29$7g!#p+^g02I5!s-&X!to,4NO2Q19O3S7hO2!#oK/!sG%!zj%iO3S7j!u7H7jQ4uQ4o!#p-K!#5[&IQ2P!#53$If0!ur%2S7k!sB%g02J;Q4\O!#p5$!te&lO2Q1KQ7l!#[N%!#o{-f0!}-,sO2fIO2!#ose2O6!t@$d!{3$!zm0@!zm5B!zmXp-0p-0Q!#w}<!$;0$f!s6+!s<27eO4f1!s7'!~a$!{GC!#umE!y,%q!y&$ZO2S7mQ7iO3Q7hO3!x`$!yE$7>!zq+!zl,!|dm!|Y%7m!t1&g02JXS7n!sX7f3O6S7o!tV-!sN:4O6O8!zcCi2O4__p!$:\$Oi2P4__p!#4{$P!wv,1KQ1UQ1Uf0!#;O$4\!#?l%!{G,1O2f2O2f4!$A|-!#wm,!#<U$Pf0g02K<S7pQ1I!{/,tO2S7q!|'$Q7qf;fJO5!{<e!s+$L!|-&Li2Q1H!s1$Q!s7%!s+-Q!uh$L!#?f&<Q3ZO3Q!#Ch9Q7E!sF$!#C19F!sc&!#Bq4H!s]/0Q7KQ!#B#-M!s^%!#At2N!s=&I!#|3$!#Ak&rQ1I!$?+$!sO'P!sO$S7s!#Ab&sQ1If2f3!#Ab,KY!#Ab>!#Q\$!s+$5S7t!tY&7r!x%$4!s+$5S7uQ7UQ1IQ7>Q7TO2!#[D/iQ!#<-$z!#<-1!#eZE!#[/0!$ly$S7v!#E\+!$m3/!s9%!$m7&7!$m7$7y!#df56ZO1S7zO1S7{!#ZH+!st$2O3Q2{!$Z#$7|!#d05!#>e%!#Bd,!#BS$!#?Q'36!#?Q%}O4O4Q7ZQ!#A#&7bO4fl!#cn6!#Y2'O2S7~!#?O3!#Xv/7yO2S80!#Xv2zO2Q80!#Xv27y!#Xv@7!$cq'81!#Xv-!s^$81!$Z#J!#BL/K!#F<'7aQ7:O4S82!vL-`!v@$z!#Ey0CO2S83!sn1:Q3;!#D;$!#F;2!#El7i!#ElFiO2S84!#QJ%!#De'S85!#EiA4!#Ei-7Y!t-08!%,_$!#HD%!#EX:7;!y,%86Q3L!#HH$!#H;45r!sK&7Q76!#GV%O4S88O4fmQ7~flQ1vfk!#fT;1m!#zd$89Q1m!#fI%8!#Q#,2h!#sL&!v9,J!s9'2q!sf$!#s\+!sA'!#fQ&!$>f$2L!t'$1jO2S8:Q2dQ2fQ!$yh$!s{%48Q2h!#RI&j!w/&!${F-8:!s5%g02M`Q19g02NJS8;!s}&4S8<g02O6!t5'!$zp'8<Q2r!$031j!w56!z-5!}C&83Q!xY'88O4S8=!vu7!#4H<!#hH4!#d{03nO1S8>!#4D38?!s95@!#4W%8@O2O3S8Ag02P]Q8;!#4Y%!$ze'1ZQ!sf$!#h3+!sA0>!#hN36!#hN-1pO1S8BO2O3O4S8C!#5%%!up$!#482!u@-2>O1S8DO1S8EO1S8F!u/,GO2S8H!zI4!#4S/8AO2S8I!#4S17~O2Q8I!#4S28A!#4S@!u'$!#4S$J!#4S-!s^$8J!#4SWk!#4S+[Q87O4S8K!yK,86Q3g!yK'!#4S'DO2S8L!sn1!#4S$!}[$MQ!#4p2!#4V7j!#4V,S8N!#4Y;!|n$O!#4Y,e!~j%P!#4YA:!#4Y/`!#4Y0O!sq%q!#4Y@!#:`%8QQ3L!#7$17_Q75!#65%O4S8RO4fnQ8HfmQ1vfl!#4H58<!$qx%!#3J-QIQ8Hg02S2Q!%1}%2!$pH$8SO1S8TQ2`Q8T!}9'!#>U7c!zL%U!|d1VO1S8WQ2aQ8TQ8W!|i%XO2Q3tO2S8YO2S8Z!v/$!%2a&!{j=1!#bl:[!~+3!s$1S8[O2S8\!$Pd'8]!$Pd28YQ8G!wR$8]Q!$X6$8\!#7=-8Y!#6@%8!$Mo&8^g02SRS8_Q8GQ8Y!#5n-^Q8\!#6^,Z!s5&!#mP$8HQ2nQ1>!#6h$UCQ1>Q8TQ2_Q8XQ1T!%5z'5O3O3S8`g02UkQ8HQ8X!t2/`Q8\Q1:e!#6~1k!yZ6!|Y3!#6~&S8aQ8LQ!{%'!yS;!#6~3!xq5!xw-8!$&-,S8b!wS5c!#6g&c!x|%dg02WT!#wq5!sc$2O3!uo$S8e!#D+5!u7%!s2&!~O-!}~+!x4$!}a%!u[,S8ffn!#C~5!#6T+O2S8g!|R4!#6Q0dO2S8h!#6Q18HO2Q8h!#6Q3d!#6QAe!#6Q'i!#6Q/dO1Q8i!#6QV5p!#6Q+ZQ7_O4S8j!xv-Q!xv/k!#6T+EO2S8l!sq0!#6T%:O4S8mQ!#6q2!#6T7k!#6T/nQ3g!#5<%!#6+@87!#6+-86!t%1!#71&kO2S8oO2S8pO2Q6C!#6<@5!tS&qQ3L!#Dh$!y=+7YQ7W!y5+S8rO4S8sfoQ8gfnQ1vfm!#6?6`Q8\!#6?'!}10!yn$!yO4Q!$4LY!s>@!#7?$!$F<'S8u!|r/vO!},4!#NZ48!#NZ&8!#NZ$8!#NZ0!}A0w!#@d/!sA0v!$4228uO1S8zQ!$42$8z!t'%{O4S8|!}zW!#8a5!#401!s2-!v1%S8}!ue3!uk'~O2S90O2S91!~w4!~t6!~w%EO1S92!sm+2S93!~|ByO2S9!$G128gO2Q9!$G138!#O|A8!#O|'9!$G1/!s^$95!~|9!{-$93!{-=!#Ki$8\!$3?+8{O3O3S96Q90!#Kt%9!$`V38\O2!xC%!#;e-[!s9'2q!sy$_!ss$Q2j!sA+!#K|1X@S97Q90!%@u$98Q!#>B,90!#=A'99!#=A3~Q2hO2O2S9:Q!sE8!#MV%9!$~n$:Q90O2Q9:Q8_Q1JQ8~!#<4$!uL1!y$%;!t%+<!u1$!t9&!#<b&9<!ti$!#=n&98!s5&!vh%!uB%3S9=g02YgS9>!uU'!sg,=!s9$!#=K3!#6m08kQ!#7#'!#6n-8nQ91!#6E%S9?!zu&rO4!xW7!#MK\12Q6iO1S9@O1S9A!|P49B!s95C!#3P%9C!~K$9Dg02[PS9E!%I=51ZQ!si$!#3U8!t?$!#[<$O4S9F!#[9;!#:k191!#Pc'lQ!v;2!#>$4!~&1G!|34!~&09DO2S9H!~&293O2Q9H!~&39D!~&A!uH$!~&%I!~&/!s^$9I!#>$We!#>$'83Q7YO4S9J!v;-q!#MS6FO2S9K!sn0!#=}$87!vb%!s@0!#=z7l!#=z,Q91!#<w%S9L!#M$A_!#=z/Q!#=z8lO2S9MO2S9NO2Q79!#=z@W!#=z$9OQ3L!#N1$!|D+7`Q7a!#?c'S9PO4fpQ9GfoQ1vfn!#5o5!}\$!#M8/Q97Q8p!#3'%QQ!#Ku4UQ9MQ!#9Q$RO2S9S!#4o+T!#4P3oQ9;!#3l$UQ!sE88~!sE%V!sE$!#4r$VO2Q9UQ8_Q8~Q8o!#4r68pO2!t%+WQ2j!t9+!#4-'WQ9V!#4o,Q!s5&!#8Y%!uX$3S9XQ9>!uf'!sb,XQ9V!#4j5m!wY6!z=2!}R,9KQ!y5'!wO;!#4gZ2Q!#4_$Y!#4L4Z!s95[!#4_&[!#4_$\Q!#4Z;Z!$N=;!t:$!#4Z+]!#4Z;!v-2!{W%9SO2!v6=!#?n5!#?q$DO1S9^O1S9_O!#4r,`!{64!#4r0\O2S9a!#4r2GO2Q9a!#4r3\!#4rA]!#4r'b!#4r/\O1Q9b!#4rWq!#4r+LQ7`!$>h-9O!#4o6GO2S9c!sk0!#Kn%_!vo%!s@0!#4o7m!#4o1!#3l$!#4lAY!#4l/q!#4l8mO2S9d!t'$74!#4i@a!#4i%eQ3L!#6{186Q7[!#6U%O4O4fqQ9`fpQ1vfo!#CW;9N!}|$Q9S!#4q%g02\<fnQ9MfkfbfgO5Q1MQ54!${k%nQ43Q1UQ9RQ1VQ2OO1S9fO2O1!%13>fkO2Q!%0x&Q!%,i3Q9d!#5d%gO2S9hQ2^Q2_!#J@+1!#Z_1;Q!$YX19iO1S9j!#Ja%9j!}[%kO2S9lO2S9!%g5&!$~24p!%-S/!$~1:!w{/!%,f,!w~%n!y,%!#7i+o!#7J29gQ9l!#E;$og02^:S9p!uj%Q9f!%jl&!u~&!#Y,22!uq12Q8}O1S9q!#4R2!u~%rO2!t?'f!w2$!#zR$!#bw-nO2S9sQ9rO2S9!#x`$!v77qQ!%/#G!v8;!t4$uO2S9v!#9W$w!#{m&Q7G!yd,!#4g'U!u,$s!xu$!u2$S9xO2S9y!tR/!%/O$4f0!tr+!sd,!uU'oO2S9z!uU$O2S9{!%$},9|!tR&Ig02^]S9}Q2B!tZ/9yO3!tg29tO2S9~O3!$fH'!s-'9}!{+$BQ5!$%W%S:!tf'pO2S:1Q:1Q9yQ9~!#=&%:!$%y%Q:1O2!se$!$f$&41Q9xQ9!%&0':!sO&41!$1/1EO4S:2!$122GO4S:3!$8|i!$8r-!$0:K!$6A&8~!z3$!s3%!z@%g02_:S:4!sQ3!wg$3S:5!$6i'!$68C!|4'1Uf0!y?,!s5%!su%!$5f4yO2S:6O!%@4$!$5g`8O8Q2eQ2B!yi+2O8!#5B/9n!#5;%S:7!%4W$MQ54Q:7!yx,~!zN,!}T%!%8=19u!%8$$:8!%8$-5J!|w<o!#4+%2S:9!{E'!#4-%5KQ9uO1S::!#5U+3gQ!sN+!%7u&9w!#=+$!%7Z'::O2Q9w!%7Z>:8!u9&5N!t3$O6Q9|f0O6!$0K$Q9x!s3-!#EO19hO2!#5g%S:;Q2j!#5w'!%7A9oQ:;!#4:]l!vA,<!%7c;oQ9m!t2F!sh%!#k`$9h!#XZ+9kO3S:=O3S:>Q5R!sB$_!s<$!uK+!%7b$oQ:>!$yZ,O5S:?Q!tf/!s5$!%7V$Q5V!%,F1!%7A'!y_/S:@Q5[Q!%6y&Q!#ot5!s%'59!#9&3:AO1S:B!s\?!s%3!#:>-;Q2Y!#:&6!s$5S:CQ9t!%8]8imgQ!%8M$!#55$!#4}w!$=38!$EC`!#4|%:BO2S:DQ4pQ!#5$,!#6>D:5Q!%610:D!sx'CO2!%69MQ1EQ!$Dp&Q:B!$Di$9rO2S:EO!%5y&:!%7Q,!s6$B!t5%!$D~4:6fO!$Dtg:Q5cO6Q!%5O9!zw$!%5O3p!#Fy5!s+/79!#Is'9KQ8QO4S:F!$Ru57[!#GR$:G!#ID1Q9z!#EF$:HO2S:I!#Mo+!#JM'IO2S:!#HR0!#JM%`O4S:K!sP,!si$!#oJFoO2S:MO2S:N!#Jc-:O4O4S:O!#oPA6O4S:P!#Ji+9!$r{09!#d}$8!%qJ@7Z!v0&!#~Y$YO4Q!#M&'8qQ83!#KE%S:RO4S:SO4fsQ9`frQ1vfq!#SyA!~}2!#k74!s>19i!~y/T!#344U!s95V!#T5%:V!#>{$WQ5wQ!%5w-!#T8-!sg$!sM$X!sD7T!#T;%9kO5S:Y!#T;;!yq/!y`+5{!#<I%Z!yR,:JQ!x4'!vX&1!#TC1;Q!#T3/:[!vw2O7S:\!#T6/:WO2S:]!#T62`O2Q:]!#T62:W!#T6@!u[$O4O2S:^!#T6-!s^$:^O3dQ!%540q!#;/%:IQ!#:y$_!%54-:Z!yl$eQ!%4|,!%/g/:X!%4rC74!~%,cQ8qO4S:`!w6-!#`|1!#I^,pO2S:a!#^:%!}w6JO2S:b!{g1!#c7$!|X$cQ!~<3!}j8!t4$!#TG$!}g'!|q%S:e!}gBQO4S:f!}g,!#441:a!u,%_!}g@83!}g&g!}g$`O4Q!#3r'9OQ8L!#3F'hO4S:iO4S:jO5ft!#@1&`Q6FO3S:kfs!%5G$r!%5G3:\O2S:lf1Q6IQ:lO1O;Q!%5=3:_Q1BQ!%581:XQ6LQ!t?&!t1+O!$PI$KQ!%4y':_Q!#NG+!#s0%:_!xC,:H!#OY$:mO2S:nQ9{!sK6!#Dj$:I!#Im%O2Q:nQ5RQ:I!#BH&Q2j!sq'!%4y1:m!#8D%!#rP$!sf%S:og02_a!|%$oQ:mQ9p!#8h$Q9fO3O4!%5J'!%5>+f!%L^$!$fO,q!#3<9!{+16Q!#3+'bQ!yQ':iO4ftQ:[!vW$fr!#ZB,!%526!#;]6!#4K7!vQ$fnO2S:p!|$+S:q!#4P&S:r!#4S,!#443!$#fB!#831!s84!$7:&S:s!#7h4!%F~4:!%F~&:!%F~$:v!$#=/!#do-:tO!$A>:!t:$!$#=/1cO1S:w!#[Z%:w!t'%xO4S:y!#8;/!v+%!vt0!#<V<1Ufn!&wU+O2S:z!#<e/!#<#${O4S:|!#8P5!#8S$^O1S:!$#X+2S:~!#8X3!#8U0vO2S;!$O[2:[O2Q;!$O[3:!%FhA!uu$O4O2S;!$O[/!s^$;!$O[K!#7N<!#QJ$!z6';2!{Z/!sh0!#5t03g!#5d,:hO4!|+%~!|+5!#cH0:p!#NE+:xO3O3S;3Q:z!#3J%;3!#3J3pO2!x2/Q:zQ2q!sn$_!sh$Q2j!xT0!%4C5pQ!xN$!x#4Q2!&3AR!s>-6Z!{x$;4!|34;5!s956!|F&;6!{A$;7!|F1!&3E,!sd$!#nR,!sA/4!|F43!$J^$!s4,!t,%8O4S;9!#A]5!#3_$!s2&KQ!#G2BQ:M!t#-2S;:!#G43!#5u%{O4S;;!#A~7!|L,S;<O2S;=!|OA;7O2S;>!|O3~O2Q;>!|O3;7!|OA!u|$!|O%?!|O/!s^$;?!|OE!{y%!vP&!#?p,3z!#?G+!|=D!#4D1o!#4D/;@!#?B/:hO4S;A!|_$;=!|_DN!|_,;8!|_%BQ;:!|_'B!|_4NO!'+j/Q;:!|_$NQ2_!sh$Q2j!xe1!|`8!xZ$!x84!#K4<;!s872!}/4!|{:1a!|]1C!s3/DO1!s$AS;E!}5'E!|-%FQ6nQ!%=z'!#:U-!st$!$TR0W!$TR-!tI$!sF&!%=r/!t|/!$FX1S;GQ!%=r$;G!tN%HO4S;I!}V&!vi$!%8j%t!wi$zQ1lO3S;J!%Rn+1!#[87;Q2=O1S;KO1S;LO1S;MO1S;N!tH,OO2S;P!%=61;Q!}8BFO2S;R!}82;=O2Q;R!}84F!}8BI!}8+S!}80FO1Q;SO3dQ!%=1=!}5;!#4_;d!{C/!#J%3!}`%!|l%f0!|k;!%=A&;J!#Hi%;=!%=A+;H!%=A,;=!%=A6;QQ71Q;JQ;<Q3vQ;O!%=<%;H!#mL%3vO!%=9&;O!%=9+;JQ3YQ!%=/1;@!x|$!%=/>fq!#;i/!sU+!#Fz-t!#}?D7_!#OG':bQ:GO!%=%68!%gO%;T!#?,/r!#O?7MO2S;U!si1:Q3;Q9O!sM/LO2S;V!xHB!#OL%s!#4m0!#:--`O!#}yC9eO!%-/68L!uK&W!#7Q2r!#7Q0XO2Q86O!#Om>9K!sr&YQ3LQ8!%->/KO2S;!$Z>&:QQ9cQ7YO!#~A&wQ!%=5&3wQ!}k3fvQ1vfu!#K>-i2R2K!':|$R!%=69fp!y04S;[!%7/$4>Q!#q]%k!$g%&lO2S;\O3S;]dS;^Q;!$X\$EQ;\Q!$u_+!%:{2fs!'@c,;!%AU$;`f0O2S;a!%:u01k!%:u6!vu$1kO2S;b!tj%!#{Q$;`!tD/f0!sJ&c!%:p/Q;_g02`=S;d!s1%amS;eQ;_!#w4/K!%%=4M!%1+\6Q4`g02cQS;fg02d=S;g!%-D$dfS;h!s1%eO!u4$!v8,ig02f0S;j!sj$!#tF&S;kO3Q!s;&IO2S;lO3g02fYS;mO2S;n!t>%Q!s/9!#jb$O3!s$%S;o!#jmLg02gES;p!#jgUrQ:4!%2,&TO2S;q!#jg&!sudVO2S;r!sulXO2S;s!%4SJ!s^,ZO2S;t!#lB+7O7S;u!#n=`o!%485!y6-vO3S;w!tyH;wQ4uQ7h!#n2O!&rG'0Q!&rw00Q!&rg00Q!&rW,0Q!&rG+S;x!&9X,Uf1!u5/yO2Q1KQ;yQ4\O!#ne3f~fT!#ndg!tU$z!#3K-;_!~w&{!#3C%RQ7Sf0Q1Ufu!to/|Q1kf1O3S;}!tw$|!s]$Q!%C<1x!#;oD8Q!%C<0p+01NO2S;~Q;T!#;|7:J!#8c$<!#:u/fv!#;|7QO2S<1!si1:Q3;Q:g!sM/PO2S<2!t83!#;|8w!#;|;9O!#;|D;W!#;|7:!#;|%<3!#;|2v!#9l-O2Q9!$|_@:b!so&4Q3LQ:Q!u\/OO2S<!%U>&;YQ;ZQ8q!#;y'{Q3wfzQ1vfy!#;`-!#8I/N!#8I4PO!%:`YQ!#8L&Q;fQ;g!}A$kQ;h!s/$iQ;lO3O3Q;mO2S<6!sP&!s/9!#7^1<7!%;U2!s+47e!%;E-!s2GS<8!%;je!&4G%6O2S<9Q;v!%;_-1k!%;_K!#7pV<9Q:4Q!#9S`!sj&r!sjf!#9=H!sS&!#920!%=E+oO8S<:!&5uGO!%<o-f0!|c,!#4g$!#7V'1!#7v11!#7v11!#7v-1!#7v,f3!$:m%<;!%=I4f0Q7pp+01Bf;fW!&63g!#8N$R!s+$Q!s2-!s8+012R!#8#%;[!%;A$!#E]:;a!%<>-!#E11;b!sc%!#Dv4;c!s]/0Q;_Q!#9D,;{!s^&tQ7uQ;}Q1IQ1kQ;|!&M4-2]!$F3/!%9O$!s/$O2O3S<<O2S<=O!'-=0TQ19!sH$S<>!$Dm'<?!$Dm&!'-C2!sf$!sP,!$E<21J!sH$O2Q<?!$?Y%<>O!$eL,2h!sG&S<@!%2?%!s6$!$Ta&<@!t+$!',~0!tC+e!uZ$kO6!&iz&]!#\T+<<!#4_$AQ!',b'!s9$!t$+AQ<>!$Uc5y!#8J5!s+/8!$OM+<5Q;Y!#<6-<!%85/fwO2S<B!#<$5RO2S<C!#9U0:Q3;!#:`$!#<B2!#;s:x!#;s<!$rm&<D!#;v?TO4S<E!#;y+<!t93fw!#;h1:!%fo@;!$+;%<FQ3L!#>F$!#>949c!sK&GQ;V!#=o%S<HO4O4f|Q;Pf{Q1vfz!#sBb!s%17z!#^#,<IO!#_b2<J!s95K!#_u%<K!|?%L!#sL;!sd$!#_u,J!sA-!$Bt$3Q<<O4S<M!#id/!wf5!wU8<>O2S<N!wD-!vM%S<Of|!ws'!#iA,!#_@,<PO2S<Q!vr2!#_/1<LO2S<!#_/3PO2Q<!#_/3<L!#_/@!uY$O4O2S<!#_//!s^$<S!$YQV9O!}&,2Q<!#[8/<F!}&0xO2S<T!}&6SO2S<!#[&6;TO4Q!}D3!}&;y!}&<!wb%O4S<V!}&@YO4S<W!xS-4Q3gQ:Q!|fAV!|A&XQ3L!#3+1<3Q;U!~Q&S<Y!|U$}Q<Qf|Q1vf{!#kY5<AQ<>!$~=6yQ!yg$!yE4!#jNB!}?2!sD4!%M7&S<!$cN3!s$3S<!$c^&<!$c^$<\Q6ng02giS<]!#}<5<!$cc<2!$~1,6pQ8B!#iU%!%?b$S<^O4S<_!}G&!up$!&$I&h[S<`Q19Q<BQ<>O3S<a!|u6!uY+;K!u;3bO2S<c!sZ4!}T%MO1S<!%rb'S<eO2S<f!#is1<g!}jB\O2S<!%132<QO2Q<!%133<!$d=A!u|$!}j%!%13/!s^$<i!#is;!{R5!{A2<N!{A-!z['f0!zZ;!#iH&<a!#i/%<Q!#iH+<^!#iH,<Q!#iH6<gQ71Q<aQ<PQ<bQ<e!#iH%<^!#i=%<b!#iH'<e!#iH+<aQ!#iH-!xj&T!xj$!#iH0!sA%!#3r$z!#?m%!#i;3}!#5%D:!#TJ+<UQ<4!#T=7;~!~U&j!#5:/{O2S<k!#5:5VO2S<!%4g6<3!sM/UO2S<m!t;3!#5G8|!#5G;;WO!#T@C<0!#T@7;U!uN&nQ<NQ;T!#5R?<!%4l%<oQ3L!#8K$!u@+TO2S<!$43&<FQ<2Q:g!te%O4p+01AQ!#hz&<cQ!|r3p+01@Q1vf~!#h}0S2K!$ZU$S!#h}'!xe/y!xe&S<q!%~z-7{!|H%!s1$!#gX%!#=O$rO3S<sdS<tQ<s!#JA%<r!#Ib'g02iHS<u!#h}-f|!#G;$vf0O2S<w!%|d1{!#Jb,!s_+!y%%!y3$x!#hm-<v!#Ju+<uf0!sJ&y!#hm/f|Q;df|Q;ef|!#W=/T!#W=4V!#h`[!#fuNQ!#cME!&}MC!#b]QS<z!tu$xQ1HQ!&{+%!#a]5S<{f!yT$Hf]!#ack<|!xA-f|!wl&}!&$<7<u!&$<%<~!sF&MQ1Ef2f1O3S=!'+L&=1!s>&1f0O3S=2!sd,!&$H$=3!&$H$=!$gU%Q=4!sX&3f2O3S=5!%ej'ie!%ejCM!s+$NS=6!t}&=1!&$D/=7f0f~Q7{!tt%!&|/$E!s8$O3S=9!#ch1p+01B!#6GD;Y!#ck4WO2S=:Q<j!#6T7<C!#3W$=;!#5J-p!%|f%=<!#6W5ZO2S=!&WL6<X!sM/YO2S=!'P'8!#6W2p!&$m$!#6Z9<3!#6ZEn!#6Z7<!v'%S=?Q<NQ<0!#6Z@!#7/%=@Q3LQ<F!uC/XO2S=A!sR&<oQ<pQ<!#Fb%O4S=Bp+01EQ<cp+01DQ1vp+01C!#cd;W!#3M4Y!#cd^!#3P,!#ata!#^F$!%v?%{!#a^4!#^CR!#nL%7{O3Q!#]F?Kf;f`!#]FmS!s+$Q!s2-!s8+01!#_K$3YQ<q!#\%$!#:'9Q<w!#]F0!#9b0x!#]F-!#9O/y!#]F/f|Q!#4~-}!s]%!#4t2~!s=$g02jES=CQ=0!+I0'=DQ=CQ=2O!#<o&=3!sR$S=E!#4Y&E!sH$5!sY'g02j^!%s>K=F!#4R&D!%s>/=GQ=8!t#$9O1!#M2-!#4<$!{\+f!{\8!$8fN2!sD4!#Jr&!$|7-S=H!#Jy0!s$5S=I!#MH%=IO2O3S=JQ6nQ!#MC7!st$!#WN8!tD$!$8@<!s%%!&O42=K!#Mi%=!#Xq$=LO4S=!#X2&!vL'!#IJ%`Q19Q=<!%DQ$=NQ!&N;5;Q!#M-,=OO2S=!$7{2=Q!#3w9!#M4/=JO2S=!#Wx2<fO2Q=!#Wx3=J!#M4@=!#Wx'=!#Wx/!s^$=!$8%B!s+5<G!#:Q'=AQ<o!#:D-=@!#:32AO2S=!#Wx6[O2S=!#Wx6<nO4Q!#:M2!#9~=B!#9~<0!#9~Ej!#9~-=;Q<NQ<4!#9m@p!#9m%VQ3L!#<2$!#;}4<!%Y1%=WQ<m!#;X'!#IM$F!#B]$E!xt&D!#PW<!z3'2]!#PI+f!#Pb+=L!#Pb-f!#Pb6=QQ71Q=NQ<eQ6vQ=!$;+&=LQ!&Q7'=!$:|,=NQ!#PZ4=T!{]$!#PZ;!{2$O2!sK,!#A?1F!ylF!$c>+=UQ=;!#A28!$:u%=X!y}3DO2S=Y!y}6^O2S=!&BJ6=W!sM/]O2S=!&BJA!z2-E!z2=X!z2E=?!#A28m!uT&\!zC$n!zC@=:!sS&]!zC$o!uC/\O2S=^!sR&=@!}]$F!z?/IQ!&Pq,!#4R2p+01H!zY&G!#Pi0T2K!#9a$T!#Pi6!}C+mO3S=_!#Pl-1J!#Pl'1JQ2hO3S=`dS=aQ=`!#=\%2h!#<},!#P\/!w7&O2S=bf0O2S=c!$:N1J!#P_6!x}$1JO2S=d!#P_-=bQ!#P_0!sJ%e!#P_/!}V%;d!s-&e!s-%!#DA-\!#DA4^!#PhX<zQ!#NP&Pfe!#NPk=f!v2-!u6%!u`%g!v+%=6Q=7!tE%G!'Mr%S=h!wl%!s;'O3S=i!#LH5J!~/Fj!#LH4_O2S=jQ=X!~<8=!&J2%=k!~<3HO!$186bO2S=!#[v6=V!sM/aO2S=!#[vHp!$zF$!~9:=!#[yE=\!~98=!&\6%=nQ<N!~^$!~9?!#LE&oQ3LQ=@!uC/`O2S=!#[y&=]Q=^!~Z$!s$%S=qp+01MQ6wp+01L!}{&K!#LE;_!{&5a!#LE^!$0-,!#LEho!#L=i1J!#L=BSf;fh!#L=mT!s+$Q!s2-!s8+012T!#J6&_!#Jy$!#5_:=c!$&]1!#5@-=d!#L=-!#5,-=e!#L=/!~[%!~n-=g!tE&FQ=GQ=hQ=CQ=i!#JQ4JQ!yh'=P!yh8!#piK!#{B4!s++8!#GY+!&oX=!sI's!#JL&s!#I%$t!#pn$k?!#JN&V!#JN,r!#JN;17!#JN3}O1S=u!#J0&!$pI$=vO4S=w!#J0&!v'&!#pv&l1S=xQ19Q1f!#;;%yQ1t!#J53!ul';L!uA1zO2S={!#J?2|!}q:!#J?0tO2S=}!#J?1=PO2Q=}!#J?3t!#J?Aw!#J?'~!#J?/tO1Q=~!#J?To!#CQ+pQ=]!#J?/o!#8&2I!#8&7cO2S>!%$z0!#8&%\O4Q=!%cdA!#7u,J!#7u<!&m,E!#:H$!#J<'kQ<NQ=;!#7d@^!#7d$>1Q3L!#:%$!#9t4=A!sK&2Q=[!#9O'!#B{$N!}g%M!xq&L!#J<;!z:+!#J<,=P!#J<,v!#J<,=P!#J<7|Q71Q=yQ=OQ1sQ=z!#J<&v!#C?&s!#sx'=z!#JD,yQ!#JD-=yf0O3S>3Q3YQ>!#Iu3N!yJE=;!yJ+>0Q=k!#>_8!$0n%>4!y[3L!y[8fO!$141!yX$>2!sJ/eO!$HkH!wY$!yb=V!ybF!#cx8=!%;Z%>5!ys$\!ysA!'J[%>6!ys$]!u@/dO2S>7!vn'o!}2$@!yo/QQ!#Il&1tQ!#4#2p+01P!z1&O!#Il0U2K5pB112U!#Il'=y!#Gx'!s4%!#O|&f0!#Gm+2f0g02l^S>8!'q}%1Z!$m;$2S>9!#IX&fO2S>:O2S>;g02m;Q1fO1S><!#:K'>;!#tV/!#Jh+7JQ>:O3S>=dS>>Q>=!#</%>:!#;P+>8Q>!'a4$>?!#t41!#<9-!sM$!&mR$>@!#nr7>8!#nr%>A!sF&I!&p0/>B!&UU$!&p0+>8!#nf%>C!#nf$>D!#a3%>DQ1I!&p01nf!#n`J!th&>B!#n]-f0!#^29!s%~!s%B:AO1!s$~1O1S>EQ7!#L#$>FQ1IQ!s6$O2g02oF!#40/R!#40EX!#Kv4gO2Q>4!#4:8l!sR-!#47+PO2S>G!#4:5j!#4:81!sJ/i!#4:MQ!#4:0S>H!#4=,>2!#4=D>5!#4=8!#W'$Q<NQ=!#W$@>0!sP%3LQ=!#V}/h!u=+>6Q>7Q=]!#44&S>Ip+01UQ1tp+01T!#3v%S!#3v+S>JQ1RQ1S!vR$!+L:/!v@$!t-$!wa$!+LC'Q>GQ<>Q90p+01d!+L2'p+01cp+01bp+01aQ>Hp+01_p+01^p+01]p+01\p+01[Q1mp+01Yp+01Xp+01Wp+01VOOp!t{CKQ2eQ1DQ>!#4D&DQ>JQ>KO3ep+01K!tg%O2O!#Ko$U!#J3,!s22012U!#6[+!#IN&!#6[3!#IM'2f0Q>;Q!#5~0!s]$!#5a;?!#p%1!#5W/@!#oJ7>A!s=%5!#}'&>LQ4}!sC'C!#o;$>M!#5-&M!&~v$!&cT,30j!#o<J!#5-&L!#o9-Q>FQ1KQ7JQ>EO2S>N!#W35!~;$!yp'={!ws:!#RY1g!#RY4i!#RY[!&p:3!$Zz$!#R`_!#wy%JO2!$Zg+>E!#x/4!&mp92O6!#S0AOp-0Q>Nf!+$K-!#Rn$f;!#\sh!{B'!{Z?n0112201!#Eg$f0!%g?%!sP%2O!sx%!#SSA!sj:T!sj0!#yVA!sj:S!sj'ODi2V3sf!uS%V!s+$!$XqA!sy:R!sy,ODQ9vg031JS>Ofn!z_0F!z_5HO!$4$~!$4$s!zr%5:!'#/,!$ogF!$4,0!+%'$!#ZW-f0fy!%^Ji2O6!$@H/pQ:\O4eODi2W3sf!se%W!s+$Vi2X3RD!tD%X!yj&V!s-,!s85!s-$!&ti'!&t{8!y9:!sJ%!y9$!%jV%5}O2Q>OQ5|Q!+/80`!yK07!yK59O!+/8bkfgO!+/8o`O2Q1Kf`!+/8+!wP4aQ63!wP$!sb$!wI+Y2RG!s2$Yi2Z2R!sD%Z!wD,i2[2TY!s2$[i2\2T!|{%\!t&0Z!#?H$fr!+dY0q!+d1$!+dY&!&J$'!$D8$YO2O2fmfl!+dS+!+dM7!+pJ$OOf]Q2Af\Q1vf[!#9{-ei2]2L!#55$]i2^3LZ!vP%^i2_4SSP!#U:$_i2`4SSP!%Th$`!#<2$!#<0'10121!#<0,Qi2a3VAA!s3$a!sSEb2BY!s2$b!sREc2ST!s2$c!sR+1!sR;d4FRhi!s4$d!sTEe2W!#LA$e!sREf2M!#9#$f!sREg2MI!s2$g!sR=i2h3FI'!w@$hi2i2HK!sY$ii2j2C!ug%ji2k3Hk!#Ah$ki2l2F!s~%li2m2_!'$6$mi2n2t!+L:$ni2o2!sV&oi2p1!~D%p!s+$Mi2q2fc!s2$qi2r2F!+Xa$ri2s3x3!xW%si2t3x3!uA%ti2u3x!#5q%ui2v3x28!s3$vi2w3x27!s3$wi2x3x26!s3$xi2y3x25!s3$yi2z3x!#B>%zi2{3x2!tl%{i2|3x2!z&%|i2}3x2!tP%}i2~3x2!tP%~i303x1!tP$30i313x1!tP$31i323x1!t%$32i333x1!t%$33i343x1!st$34i352x!tv$35i362x!tu$36i372x!tt$37i382!+B:$38g033B!,I63!,WJ~!,WJ~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
