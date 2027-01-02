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
Ltac2 kr_t_F_printf_core_flags () := KReplay.lz_vm "#$sBI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z!sD/!tU24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothWDF_printf_core_common7ctx_all!tm=uni!tm~!tmB4finvC56Stdlib6ZArith6BinInt1Z2le!zU>Z01!sD@2!s~<3addC9!ugySpec6Prelim7zlength!wB25Logic2eq00C!}N@;bv_unsigned!sj83and00!v]>t!xe=prod00!u|z6C!xL$<P!x_%model;parse_flags!z+~!z+?3sfx!y'=lorK!vMA1C!wL8notK!~\A1!z+~!z+'4znth!x>~!x>38flag_bi!ur=!#7#&2!ut{LibA5ExecF4evtF!yl~!yl&4BImg5bsegs!uJz3Lib6MState2MS!t3~5Frame3mkR!#43@7Z_to_bv!#6i?3!z6~mon8PropExec7seg_rom!}{<6to_nat!~C=sub!#5j;3nat!#A?-!#7T1!~\3!s_,7nat_indK!t$@!#3D86eq_ind!#>]~!#>]>sfx_nilC4!vO&9micromega;ZifyClasses7rew_iff!w>=of!w>$!~i<!#;P$!w^=max!tRB5mkrel!vb87iff_sy!y,44Znat5Nat2Z7inj!u8$!t3Dapp!sK68ZifyInst@!u`%_!z#%_eq!tC>9is_nonneg!uo<8max_spec!#>c8or!#=v=>pow_po!t2D3pow!t,84True!t/>:pow!t'&!#;#A2I!vQ5:ZM!w%,!t#$!{>$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#ET-!~M72!u]N1!sR66VarMap1t03!sD@2!sD@1I!sD?!wQ75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!t<<4kind!u|8!t\36!sJF5!sJF4K!uLL1!xw>5PExpr!sI8!st13Op2!tg8!sp24!sIE2!sIE3!}e=unit!t~K!sMJ3!w6F3!y1<8B!sJ&!sH6!|>-CZ!sT$Checker_sound!#LL<bool!#=a3!sF31!t@A=!t@0!sR6!|V&4find!#:68f_equa!#:S89False_ind!#98=8inj_succ!#D8}3Mem7mem_inv!#EG~Frame5munch!#@|~!#@|=1W!uV~!uV&wmono!t5~4Step8rw_cell!#SO~!#SO>8hi!tN&!#Kg~rame3stk!{b~3Mem8bytes_at!#SC~on<F_fmt_fp_lib2zb!x%~!x%&9F_pop_arg7va_area!tB~!tB&:F_syscalls7got_sspI!y:~Cells4cell00K!t6~!t6-1!vc~!vc59ssp_guar!#P0~!#P0>9zb_!#N{%!}=~Arr;u64s!t9~!t9-4u64s!#='13Nat3mul!#]B~5StepF<sf_evtF_stepK!#qPC1!#Z>@D!#Z>%_obligation_1K!#ps?5Instr5instr08!sRHaluop0!s~B!#qs&4tree02!sSO1!#a{C1C!#q|X:fetch_word!#D=A2!t0Z8is_ecallI!w<M0!#u]ADecodeC:d!s-$_any!{y~8!zU$ast8sf_congTK!v$Y>!#v0&result!wz=!u\%3Sem5alu64!#xcH4sext!#Gr78eq_trans!#bf~!#bf,8alu_addi!#Co~StepD!#r^&_!~E'add!#ZN;7add_0_rK!#[3<1!#9=~!#9==;z!#BD$read!#CV~Mem2wa!#bF=u!#crB6mkapp!#y3+5!sh$8PeanoNa!#8v+!#bJA!t7$!$#^Xov!vE$_!vP$!#g?~!#g?>fmt_rng!|}<ind_r!|}~!|}/6!{]$i!#;O@9bv_!|:%!#3TIzext!syA:bv_extract!#oe=N!#::L6BvBase@le!xK%_to_wor!{x~!{x$3zxb!t1~3MemAzext!vK'!uS$!vyA6!#4y%!yW~!yW-9b_addsext!#<5~!#<5&<sf_load_goal!yO,5Lists7ListDef6Forall!#{c~!#{c&6acc_in!#FX~!#FX$=rng_acc_litZ'!upC!$6x,!sG90!#FEM6!sRHmsize!$&l{!xs0?sf_install!x{$I!#AAC4core!ukC!sO,1!#5=H9bvmap_se!{a~!{a,7sf_ref!#M\~!#M\%Aeff_fp!|w%intro!vWE3eff!$0Z|!tj,;sf!{m$co!#e${!#5824v_or!xP~7ZBridgeBinr64!$9M'_lit!tD~!tD'6zr_lit!#o_D7!#R+M9!#@L~!#@L-alu_or!#4{M:!sRN5!sRG;branch_cond06!$'+;4negb!#3]H6bv_ltu!#3Z~!#3Z&!#QL&1!#=R~!#=R-!vK&pc!$>&=tb!sC<4land!{{~!{{'A!};/_!tC$!#H{65proj!#uA+4Bool!s'$=negb_true!$1Q@ltb_ge!#KN~!#KN$=!$>\%zfacts>!$>]&_rangeC5!#HN'!#HF%6IntDef!$H\%!up76eq_sym!$-y75False00!vQ=2!uh~!uh87sp_test!#r2~!#r2>sfx_cons!un~!un8E!$IO,!tO$_none!#G=~!#G=$7evtF_eqC3!#Ko$7tactics<!#}L%_helpI!#PZHtree!$Rc~!$Rc&!vX1;lor_bound17!$8p<lor!xQ$!~a6>!~a$f!$#o$!~bCl!zX~!zX@;land_M64_i!#P?~!#P?-6v_sllw!#Qz@8bv_swrap!vV=shiftl!sF=modulo!#dUH32!#@kM3!szFlow32!vo~!vo0w!vo$!#@gM=!th~!th/5v_and!vyN:!tg~!tg/7alu!tiK!#Cg/2!#CILeqb!y?E2w!$Ci<3eqb!#@z~!#@z%;zr_!~d$lit!#f>59SatDivModCZ_mod!$EK%!$FWB7eqb_neq!#7^~!#7^69flag_som!#B4~!#B475flagw!#=x~!#=xH!ur$!#kN@;!$PB%_rev!wg~!wg>none!$@%E!#<i<6eqb_!yu~!yu+!#;}76u8!|=$!#mW~!#mW=S_FLAGS".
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
  Lemma L_FLAGS : S_FLAGS.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_flags ()) [] "#/yep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%[g002;Q!tS$2gS1;!tJ$!tB&<O1S1=Q1:O2S1>Q10Q11Q!tI%?O1S1@!sf%3LS1A!sD'!tq$BO1S1CO1pB1!ua$Dg003nS1Ep-0!s:%g0055S1FQ!s%,:Q1Fg005SS1GQ1FO1g0063p,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg0082S1Hg008RS1Ip,2Fpp,1Bp,2BS!u8-!u-m!t|Pf9OJg00:NS1!s-$jS1Kf8O2S1LQ!s8$;HS1M!x~$f8O2!s:&fS1Nf:f9O2g00<CQ!vI%mtO2S1O!s;$=nS1P!x=%>HS1QQ19f7O2f8O3g00?2S1RQ1JQ1Kf:!sV$?MS1Sf:Q1MQ!{m4!s%48!z[%TO1!s$5S1UO2O2S1VQ1VQ1Pg00?iS1W!yw$!yl%O2S1Xg00@IS1Yg00B@S1Z!u7%Q1Nf>f=O2!tc$D;S1[f<f;!s6'XS1\!so-f9f8O4!uH$E8S1]Q1P!sA,g00EQS1^!tA%3O1!{L-!s%%!ux%NfEfDO2f4O2Q1Sf4Q1OO2S1_O2!su/@Q!tq'f5O2S1`O3!sE$Ff5g00F1S1a!sE&6O2O3S1b!sE$A!|U'GYS1cf6!s2$IMS1d!te&S1e!tW'KfD!tQ%DQ!vb%g00IoS1fg00KVS1g!}:%fKg00MCS1hg00NhS1ifbg00PMS1jQ19Q1Np,1qg00Q3S1k!x&4;!#3#%lO1S1m!x$-2S1nO2S1o!~+,Q!sx&MQ!#4D%2!s/-!s28;Q!#5}$pO1S1qO1S1r!y;7!y?%sO2S1tfaf`!t7-r!tY%u!tJ1!s%z!#6d%vO1S1w!te'xO1S1y!u,;!s$9S1z!u-%{f_!u0%!}{%|Q!w[-Af9!|%%}f7f6f5!uY-3!sd%~!s9-7O1S20O2S21f[fZfYfXfWfV!t+&EO2S22fUfTfSfRfQfPfOOOfN!sg-!wa5!s+2!x6;!v4%23O1S24O1S25!ug626!s,%7!s:/8O2S29fMQ1dQ1:O1S2:fLg00QQS2;Q1gO1O7O4!#9v$!s+;i202a5pB1120i212a4!s2$1i222a3!s2$2i232c'!s2$3i242k!s2%4g00S@S2<g00S`S2=Q1OQ1NfAf@O2O2!}3$T=S2>g00T\S2?Q2>f0!~G%2>f0Q2<Q!s[+BfA!s[%O3g00U6Q2>!#;q0!s%+J!x1'f6O2S2@!#3]%Lf7O2Q1O!#3O%FQ!#7+$5O2f6O3S2A!~W$LQ1Sf8!~P&S2BQ2B!sU$XQ1YQ!#5m-P!#5]$Q1[!#8H$S2CO2Q!#5f0KfJO4O3!#5@;VfA!#5@&!#561QQ!#5%$bQ!#4?-U!#4?$U!tm&Q1fQ!#45'\Q1hQ1ifsQ!#390tfrfqQ1uQ1{fpQ1|Q!{U,~Q21flfkfjfifhfg!{2&VO2fffefdfcfbfaf`OOf_Q29f^Q2:f]Q!yQL!yK%!yE%!y?%!y9%!y3%!xT&>!xT0R!#9c$O1O3!uT0T!uT&k!uT4jfi!uT&hf:f9f;!~A+!~D'SO2f>O2O2f8!uj&!uP+!~|+=O2f^f]f\!~:'OOfW!}s4!}O-26O1S2DO1S2E!}%/FO2S2GfVQ2:fU!vI/i253Hkk!ur$5i262HK!s2$6i272PF!s2$7i282Hb!s2$8i293Hfl!s3$9i2:3Hw!vX%:i2;3Hp!sq%;i2<2H!s2%<i2=3x1!}c%=i2>3x1!w9%>i2?3x1!wL%?i2@2!sr&@i2A1!t?%Ai2B2!t>&Bi2C1!s{%CS2Hi2D2kkpB012D!}'9!|t+K!|t,2AQ!|N>O!|N&!|E6JfI!|E@UfAO2S2I!|H8P!|H8T!|H%T!|H7[!yr&r!yr4qfp!yr&o!|H6!|F+ff!y\&UO2!|F/f_OOf^Q29f]Q2:f\!|Hqg00UWS2J!|N0Q!|N,g00V6S2K!v8'!wD0Rf>O2S2LO2!sE,!wl&f0Q1[!#C|$S2M!wc4NfMO4S2NO3i2E1l!y'$Ef2Q!#C`%g00VR!t6&2Lg00XQS2O!u$%Q!t{'g00Y8S2Pg00YXS2Q!#GW-2RO1S2SQ2LO2S2TO1S2U!#Cc&Q1Kg00Z8S2VQ1KQ2TO2O3S2Wg00ZUS2X!#8b&PQ2>O1Q2P!s]%O1!tK$>g00[:!sp&2Pf1!sI$f0!#3s$PQ2>f1f0!vW$[W!s1$2O3i2F1y!u[$Fi2G1x!s1$GS2YQ2J!tR$?!tf%O2S2ZQ2U!t&$VQ1Kf0O2!sS'[!wg$Ff0!s7%Q2SO1S2\!uZ&]!vT$\:S2^!sd$!#:v&2<!sZ0PQ2[g00\_S2_Q2TQ2]!tK&2]!#:q'!s=$O3eO<O<f0O4Q!v:$]LS2`Q!vw%a!{w%Q2SO2S2bQ2`Q2QQ1:!#Lo&O2S2cO1S2d!sO'PQ!s7%eO2S2fg00^1S2g!sA$=Q2SQ2IO2S2hO2g00^SS2i!}+$S!sG$h!th,V!s7'S2jQ2hO3O2!}U&2h!v^$!sO'jQ1KO3!~z%V!t5,1NfVfB!{C$2!#M_$^mS2k!#7D&!#A[%l!#Ex0<O1S2!#G|%S2nO2S2o!tj'lO2S2p!u\'nO2!s?%g00_US2qQ2l!s<$S2rO2!}R/S2s!s['!si$tg00`2S2ug00`NS2v!s`%f1O3pB0000i2H2Ha!x5$HS2wQ2tQ2u!si'!t'/!sF$xQ2kQ!u>&8O1S2yO2S2zQ!ty,y!ty'Q!tt&!sH${!tt3|!t7&!t_&y!t_,!tY'}!tY1{!tY3~p-0Q!#8=+Fg00a2S30g00aRS31g00b>S32g00bjS33!sI%cSS34!x8$JO2S35Q!s?'d<S36!s1&e!sx$k!#H8&37Q!sZ$g00eFS38Q38Q2J!w|$39O2S3:O3S3;Q!sf$Q!sT'!sL+2S3<O3O3!}r$eeS3=O2Q1^Q31!~:%G!s0$g00fQS3>!t6%foS3?Q1Ff2O2S3@f1Q!s@'gMS3!#P7$f3!s;%!s+'!sV$4O2S3Bf4Q!sK&O4S3C!s5/O4O4g00gkS3D!#5j&hIS3Eg00hmS3F!s;'iXS3GQ1HQ1Hg00j7S3!s-$WS3IQ!sL&Q!sG'Q!sB$k;S3J!sB;_S3K!sB:lCS3L!uT%lnS3MQ!#4b&3Ng00mQS3Og00n8S3!#WK%n[S3Q!sL$3O2S3Rg00o>S3S!u}$!s?%2!x'+T!s9';!s9+UO3S3VO3S3W!v'$oaS3XO7Q!tp9Q!tk$!sl-p!sl%Yg010AS3ZQ3WO4Q3XO7O7Q!ux9!t%BWg010hS3[Q3N!sq&g011OS3\!s]7f6O6S3]!t>$1dQ1HO1Q3E!tFVNQ3ZQ3Y!tA&!sr,!s[@RQ3[Q3V!ui'8O8g0123!sY,HO2S3^g012Uf0f2Q2?g013GS3_g013gS3`O2S3aQ1PQ!s9$4Gf0f2O2Q3`O3dg015!#B<$Kf1O3O4S3bi2I4__ffpB212Ii2J8__varmap!s8$Ji2K5__wit!s5$Ki2L4__x1pB012Li2M4__x!#;6$Mi2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__p!s^%P!#3f1Q!#92/=f0Q1Nf1!}W%cO2S3d!#8t&f3Q3d!#99,3d!{5$f4!#8l$!#>j%f4O3Q1Jf2Q1Nf3!}o%e!#5}0pB112L!s+$M!s+$N!s+$O!s+$Pf0!t=&5Q1KO3S3ff5fHf\Q2Sf6f9O7i2Q7__arith!v6$Qi2R7__sat33!s7$Ri2S!s7&4!s7$Si2T!s7&5!s7$Ti2U!s7&6!s7$Ui2V3z32!s3$Vi2W3H!s3&Wi2X5cstr0!s5$Xi2Y4cstr!s4$Yi2Z4Hkk!sB%ZQ1JQ1OQ2LO2eO3O6!#Ce'!#C/&Q1[f=f<!vO%!#Ch/MfL!#`T$15RS3g!s]$!#DR&XQ!#aq/!sZ+0f0i2[1pi2\1zn200112[00012012\12Ei2]1e!xd$]S3h!t@1Q2M!td'O4Q2Nf0!t~&!t3'!sB%fMO3Q!t^&F!tY6Ff0f1!tJ7!tE'i!tE21[f?f>O2S3j!tN-!v'1OfNO4f1!t_&FQ3jfO!#Ee+[f@f?O2fP!s9&!u#2PO3Q!#HO-^!vS0Q!#dP00Q!#dKF^fJ!#V197!#Lg7]O2Q1Sf]!#Lg6d!#Lg%{!#Lg3zfy!#Lg%x!#Lg5tfsfrfqfpfo!#Lg%^O2fnfm!#VK+OOfgQ29ffQ2:fe!#Lgl!#NuRfBfAfC!#Ui3ZO2fFO2O2f@!#O352!#O+7G!#O+8126i2^2NE!s2$^i2_2s!#55$_!xO1!xm,!xUF]fI!xU9!sl,!x[6\!x[%\!x[7c!vM&z!vM4yfx!vM&w!x[6!xY+fn!x[&]O2!xY/fgOOffQ29feQ2:fd!x[kg015oS3k!u<0Z!u<&q!u<4!zK$!u<$nfAf@fB!xc4YO2fE!xc$?!uR&!xa+fe!uR&DO2S3l!xk/f^OOf]Q2Gf\Q2:f[!uU/f1Q2?!w`3O2O1!#Oa%6!s+$^fQf0fGf6O8i2`1H!s;$`i2a2_!s2%af0O1pB212`!s0,!s+$7!sF$5!ss-!s8%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$CQ2>Q2HQ!#<m+!#Zl6M!#ZlJQ!#Zl<LfK!#Zl?W!#d3;R!{K8V!{K%V!{K7]!y5&t!y54sfr!y5&q!{K6!{5-!xw&WO2!y/%!xz'OOf`Q29f_Q2:f^!#ZipQ38f?O1!#Zh/S!#d8,!#Y7'38f@!sN+!#Rs$T!#:`$mO2S3nO1S3o!#:=+NQ2P!sW$!#o:'!#SY%3nO2O3S3pQ!#Y'?Y!t?'!ss$f0!sn,!yZ$GS3q!t0&O1Q2^!#Y\$!xW&38Q2PQ2PQ3qg016NS3rf@!t^'!#W_%!sa%2O<Q3oQ!#Xt$2\Q!uB%s!sy%!#X_AQ2_Q3nQ3s!sy&3s!#D-'!s=$!#XZ-3pQ2`fAO1!#X$'fA!v2%aQ2bQ2dQ2fQ!#X$-1NfX!#Vq$S3tO2!#Eu/!s7$1!#X%,3tO2S3uQ3t!#En-t!#X%-3u!#X%;YfC!#X%'Q2oQ2sQ2wQ2xQ2zQ2|Q2}Q2~p-0!#GW21FQ30Q31Q32!#Sm$!#Rw+39O1S3vO2S3w!sB':Q!#S-$Q!#S#8!#RK0!s+%!#Rg%5!#Ra/5O2S3xf5!#RR-f2!s4,!#SS&Q!#SN9B!sa/!sm1O4Q!#S<%!#N-;!#R{7!#O|XNQ3OQ3!wc%UQ!#R=%RQ3TO3S3yO3!#Nu&!#P397O6!#QF=!sZ98O6S3z!#RgG!#n&$<O1S3{O1S3|O2S3}Q3Z!#Qz+S3~!#QZg[!#QZ6!srW!va%YQ!#Vb%!#|:'40O3!u0$}!#RiPy!wh$U!ue'41O8O8O8Q3^Q3b!#Qc$!#QW$!#QN$!~z$L!s+$M!s+$N!s+$Oi2b4__x!#<8$b!s+$Pi2c4__p!#4z$c!|l9!#QH12Q1Nf0f!uG$!}e$f5!~J$f!#J=%f4!#P7$4!~C%!#:O$4!~_+1Nf5!v2/4f6O3Q1SQ3e!|b$45!#969!#QX:!#qp$P!s+$cf0Q1J!#3Y+_fIO2O2S46!#42,f5Q46O3f5Q2PfKO1Q2SfIf_f6f9f:O:!#Q{$!#Qp$!#Qe$!#QZ$!#QO$!#QH$!#QA&d5cstr!#@<$d!s+$X!s+$Y!s+$Z!uM$m!$14$47eQ47fMQ!$7W~!$7WYWOJQ1Rg0172S48Q1gfX!xA$g018YS49g01:@!u+31q!t0&2APO6S4:!tD$fXO3!s`%<9S4;Q1g!s=2=`S4<!t1$!$25%Q!$202vO1S4=!#i#%4>!y=%?g01?I!vJ&!vFm!v<&O>S4@O4!tp%AIS4A!tp$!uW$Q1n!s@'BnS4B!s@&1Ag01DVS4C!#qm%1!sL'FDS4D!sc$!w%,!ut$Q!uo&g01H8S4EQ30g01ImS4Fg01KUS4G!#BX$g01M=S4HO2!#Gy$4!$6V$4IO4!sj'Q4HQ30Q4FQ4G!u=,!sT0JO4!#<>$!s$'!#DU/X!#DU%o!#DU3nfm!#DU%lf=f<f>!#Jd3WO2!$,`$f;!#Dk%h!#DW+!#Dk%@O2!#J]+f]f\OOf[Q2GfZQ2:fY!#Ja/NQ!z4%Z!#>s$49Q!yd'[!vW&!y_,[!vi/[Q4?Q!x$&Q!w{%[!w{0Q!wv%[p,1AQ!wq2Q4D!sT$!wl9[Q4EQ!w8-[Q4HQ!vr7!t~0\!t~4\!s{/\!t~5\!t~7\!t~;\!t~<\!t~2\!t~7!$/TT!#PV9[!#PV3!$/j-3l!$/c6G!$/c5f0!v\/^!v\4_!uY/_!v\5_!v\7_!v\;_!v\<_!v\2_!v\9!tj0`!sg/`!tj5`!tj7`!tj;`!tj<`!tj2`!tj5!xF0`!xF&w!xF4vfu!xF&tfEfDfF!xF4_O2!#;y$fC!xF&pfo!#]m&!~8&HO2!#V4-fdOOfcQ2GfbQ2:fa!xM3!vO,b!uL/c!vO5c!vO7c!vO;c!vO<c!vO2c!vO7!sS'd!tV5d!tV7d!tV;d!tV<d!tV2d!tV3!#bhTfIfHfJ!w}4cO2fM!w}$G!#b~;L!#b~8G!#b~5f0!u$&f!v;5g!v;7g!v;;g!v;<g!v;2g!v;5!tA'h!tA7h!tA;h!tA<h!tA2h!tA1!wT0h!wT%p+01@!wW4~f}!wW&|fMfL!$Ey+!wW+gO2fQ!wW$K!wW&xfwfvfuftfs!wW&PO2!#b6+fmflOOfkQ2GfjQ2:fi!wW3!v%$j!v%7k!v%;k!v%<k!v%2k!v%3!t&'l!t&;l!t&<l!t&2l!t&/!w'0l!w',D!w'3p+01Cp+01B!w1%p+01AfQfPfR!w44kO2fU!w4$O!w4&|f{fzfyfxfw!w4&TO2!wF'!w<%OOfoQ2GfnQ2:fm!w43!us$n!us;o!us<o!us2o!us1!sd$p!sd<p!sd2p!sd,!vW0p!vW,H!vW7Gp+01F!vW,EfUfT!$N#&!vW-oO2fY!vW$S!vW%!w+$!{[$f~f}f|f{!v]&XO2!vo'!ve%OOfsQ2GfrQ2:fq!v]3Dfr!u[<s!u[2s!u[/!sK't!sK2t!sK'!u~0t!u~,L!u~7Kp+01J!u~,IfYfXfZ!u~4sO2f]!u~$W!u~,E!zV$!zF,!v:,!v2&\O2!vD'!v:%OOfwQ2GfvQ2:fu!#6P7v!uN2w!uN'g01O4!z#'!#cq%2QQ1C!z>/2S4KQ2RO3S4Lg01Q5!v~+!sY0g01R`!sA,O2S4Mg01TDQ!$2u$!s%,vO1S4NO1S4OO1S4P!#N2$QQ2cO2S4!t7$Sg01T[S4T!w=,y!w:&Q!w:7Pp+01O!w:,Nf^f]!$JC&!w:-xO2fbO2S4UO2S4Vf\!w@,J!wr$p+01Hp!{4+!wY$!w@&aO2S4W!wf<f~f}OOS4Xf|Q2Gf{Q2:fz!wU'g01VJS4YQ1?!$;/,!$V442!sA,4>!$Ke,4Z!s3,!s9'[g01VmS4\Q1?Q4[O2O3S4]g01W`S4^g01XLS4_Q4YQ1=Q1MQ24O1S4`Q4\!s7&!s{$2O3!sI,4=O1S4a!sI&4a!sz%b!sG$1!sg&cQ1KQ4\Q!s/$!sG%dO4S4e!uO$!sI$fQ1hg01Y8S4gQ1:Q!s+@g01Ye!$X4$4hg01ZRS4iQ1:f}O2Q4hO4Q!s5%\!s50!x^$O2S4j!sr'h!s?,E!sQ&S4k!sV+,2gpO2S4l!tP1!s\-I!s\+m!tA&^O2!sN6B!sN+nO4!t^/QO2S4o!u^7!sd&Q21!sb+p!s9&1{O2S4q!t66D!sR+r!t4'Q1tO2S4s!u:<G!sZ+t!u:&_O2S4u!sQ6@!sQ+v!#f~%2!wp>!u8'1~!s]+w!s9'uO2S4x!sP34W!sP&!wI-t!wI$y!u5<H!t'+z!sl'VO2S4{!sR6A!sR+|!t2,Q1oO2S4}!u9>p+01J!sb+~!s;,NO2S50!sT6C!sT'51!x]/PO2S52!t2<F!s\+3Q!u74f!ve+5!wB$O4O4f!$ck'!$bS02EO1S5!$ar+2S56!#3e1O7Q2?Q1AQ1@O1S57!t3$@Q4]O2S58O2Q1PQ57g01[4S59Q1gQ2GO2Q58O3dQ2?!$9b$\6S5:O2S5;Q!$9u&\VS5<Q4]O1Q5:!sR&1AQ1Wg01]VS5=Q1FO2S5>O1S5?Q4iQ5>Q1\Q!s?$Q4eQ4fO4O2S5@!tR&?g01^BS5A!s{&@!$:t$_3S5B!x,$:g01``S5CQ1EQ1h!zO=!s+$5!~{']!vm&Q52Q53O4Q!~F,~Q4uQ51!}a1RO2S5D!sx1pQ4qQ!#38$!|o+!zE&f`O2Q!y~%!|6<wQ!{j5!#9/$bO2!{q-!{d+!#3l&0O2S5EQ!#3T&!zzCK!yP+FQ4jQ!~{%!#3|'t!tH/!#;?,yO2fc!#H6%!~O'O4f}Q56f|Q2:f{!#>x,2i2e1tpB012eg01ahS5GQ4_Q4Vg01bPS5HQ4cQ19Q4dO3S5IO3S5J!sD%c;S5K!wa$!#P?,4U!$F3$5LO2S5MQ4VQ!sK51Q!sx$VO2!#9N$2Q5Mg01cYS5NQ4VQ4c!t=$g01eIS5O!s{'O6Q3gQ1F!uk+O1S5PQ5LQ4Ug01g>S5QQ4UO1O6O6O5g01g_S5Rg01h;fzp!#hp'Q1NfxfbO2S5Sg01j>S5T!v[&Q5SO2O1S5Uf;Q2OQ4S!#yw&PQ4MO1S5Vg01k`S5W!}r$5O1S5XQ2eO2S5YO3S5Z!#~,B4MQ5V!#|9%5VO2Q4RQ5Yg01l=!#}s%!$jT,g01lc!#}{%2PQ5Wg01mCQ4QQ5X!sj'XO2Q2cQ2e!#~1&eO2OBO<S5[f0O4Q5Z!u@$L!u@-KO1S5\Q2SO3S5]!u$DKQ5\!t<'\O2Q2RQ2S!t<'SO2O<S5^f2O4Q5]!$&#/f!$&#1zfdO2S5_O2S5`O1S5aO!$&#0f!$&#55`O2O3S5b!$&#EfO1Q!$%g$fO!$%g@Q3rff!tA'!$%b'f!$%b%5a!$%b+!t}%c!$%bK5`Q5c!vM'cO!#tG&!s=$!$%b&VO4Q5bQ2`fg!$%b-g!$%b4`!wt&!$[2&5\O2S5e!s?$!zO$f!s?'VO2S5g!$&<1p+01AfjO2S5hO2S5i!$&B1!s7$!$&B-5iO2S5jQ5i!$&B,5i!$&B-5!$[E;p+01BfkO2S5!s'$lO2S5mQ!$&N<Q!#xT'!$&B2:!s/'<Q35!$&/5S5n!$&22@f1!$%s%3O2S5oO4S5p!$$yB41!#|{_40Q3[Q3T!#}og!#~c$R!#|w&5q!su,J!su\y!ti'41!$Q^$!#}pNS5r!wi,1SQ42f2O2S5!$_E$!$wi%2O!#|u&!sB$t!yK&1KQ3eO2Q45!$O63!#|b7S5uf0Q2Sfqp+01Hfbfjf~O6!#{vNf5cstr!$O=$fi2g!s5$!$NW$g!#|3:i2h4LZB!$NR$hi2i3LU!s3%i!u?,5SO2Q1SQ5SQ1OO2O!#6k%:Q5UO2O8!|#$AQ1GQ1CO1S5vO1S5wg01mfS5xQ1gfzQ5U!$^J'4Q4iQ5vQ30Q1!$Fw$BQ!%/3&!#9x$!$kr$!sr$y!|x$3g01nkS5z!sL%p,2HFQ1NfyfcO2S5{!#:K%5ZQ5[f1!#8D-5]Q5^f3!#7C4g!#7C1{feO2S5|O2S5}O1S5~!#7C1g!#7C6}O2O3S60!#7CEg!#7C'g!#7CEg!tA'!#7C'g!#7C&~!#7C,|O2S61!#7CL}Q6!sy'61!#5%+}Q61!#7C&WO4Q60Q2`fh!#7C-h!#7C35dQ5eQ5fQ!#6u'5l!#6^2l!t2,mQ5l!#6S-l!#6S/m!#6S>CflO2S62O2S63O2S6!$f<$!#6S95rQ!|Z'rp+01Ifcfk!#Oo$!|]N!|T%!|KA!|C%!|<4{!|<&{!|<'!#c`$!sD%!{P,{O2S65!sR%6!$1+$TO1S66!u|%!{8-2!{854!{85h!{82|ffO2S67O2S68O1S69!{82h!{8668!{8%:!{8Fh!{8+h!{8Fh!tA'!{8+h!{8&69!{8,!t}%;!{8L68Q6;!{8';!yf+!s=$!{8'XO4Q6:Q2`fi!{8/i!{8F63!{82!s7$!t2&4Q63!{8-63!{8/64!{8?DfmO2S6!$]s%!#>_E!#>8%!#>3'!#=q-!$;5EyQ3UO3S6=Q3Z!$?+,V!$?#,!#;[K6!#Ho+!ye,!#;a%6?!$HU$3cO2O3!#;+56@f0fsp+01Jp,1AO!#:L$!}Hz!tk'!#P%%zO2fdO2!#L['_!#9P$20jS6A!sQ%!s?%|!w[%1PQ5wQ!#:`$~Q5Tf0O1!#:dH67O!v+$BQ5yO3S6CO2S6DO!$h?$\f2!tc-{O2feO2S6E!$b3&!tB+}Q5TQ6E!tCK5|!#P[$!#;y%Q6AQ1:g021H!#S'3|O2!~{%FO2S6Gg0236!#Q-%2S6HO2S6IQ1!%#p$A!#c9$6JQ1AQ5vQ6J!tm%p+01@f0!tj1!t?$3^S6K!ti$9g024IS6L!s1%52S6MQ1Bg025PS6Nf0O1O4O3S6OO2S6PQ2:i2j2bsn10112G00021112j00!#UD0Q!t+$!uu11Nf}fgO!$#k'O2S6Q!w9&AS6R!v-%!v%,6FQ6H!vP$!sB&FQ6!{:'!uc9!#X4%0O2S6S!un-!u/$!u%6!tM+\Q6AQ5wQ6DQ5w!t-2f0!sf@i2k1o!sk$k!x?+6PQ6BO1S6T!wj&6JQ5E!t=,AQ2?Q6J!vQ66!%$,%S6U!#4W$!sL+6TO2Q6UO3eQ!x&'Q!w}$Q!wx$Q6NQ6C!wt%g0283!tP$O6!|++6G!v/,!{/%!w$$1KO2Q5QQ6F!sT$!#XR16GO2!wK&S6VQ5O!w[+6!wL8f~Q6V!w?G!u>$!sh;I!shKg029dS6W!ty%Q5IO3S6Xg02:IS6YQ6G!#ZI&!t}'g02<:!t4&X!t4'!tM$O!w_$jS6ZO5S6[!tp0!s5$Q6Je!vy$=kQ1WQ1:Q2>O2S6\g02>LS6]!#r{$O1Q1\!sD%!~34}O2fgO2S6^O2!uY,S6_Q1^Q6\O1S6`g02@5!sq%p,1AQ2SQ6^!tx+!#>K%p,6RG_fmt!#<F%!#>b+3a!#?~/5!#?~47!#?~4k!#?~0!#3>$iO2S6aO2S6bO1S6c!#@%1k!#@%6b!#@%$d!#@%Ek!#@%'k!#@%Ek!tA'!#@%'k!#@%&c!#@%,!t}$e!#@%LbQ6!#]+&6e!#>W+bQ6e!#@%&[O4Q6dQ2`fl!#@%-l!#@%E!vn/FfoO2S6fO2S6g!#@@2gO!#X206!y;$hQ6g!#@K-g!#@K/h!#@K>GfpO2S6!x1$jO2S6kQ!#@QGFQ!#W\4!s+%B!$Z:15oO4S6l!$Y_C!#A0?VQ3O!$WO&4O2S6m!#WMf!#XA%U!#XAm!#Y54!#X>VRQ3[Q6=!#CV'!#DDD6=Q40O3S6n!tU$!#DD&6m!#DD'!#Y%T!s+$O!xc01SQ3cf3O2S6o!#Y/-!z;$JQ1Kf!zE+f3Q1N!$Vj&6p!sG&NQ6p!~l-1Nf3f6!#:g$!$W4L!#Ow$vp+01Mp,1Afgfop+01DO7!uB$!#EYwO:g02AeQ6\Q!#7h+O2O6g02BF!s=1Q30!s7$_Q6`O3O3Q!$+B,!#?e$!#p=5!s+/r!#pu%b!#s%&!#pX'UO2S6qQ5FO4S6rQ!#~Y5j!#px$6s!sj&dO2S6tQ4z!#sT0WO2S6u!sd1!#sT$~!#sT/!#r&3M!#r&&6v!t0&eO2S6wQ53O4O4S6x!#suUgO2S6y!#sx6!sT'50!tD&z!#s49~O2fhO2S6{O2S6|O2S6}Q4t!tb%~!#tR;5!uD&70!uY,TO2S71Q4mO4S72!s>,VO2S73!v8<L!v8'74Q6}Q4k!#t_$S75O4p+01CQ56p+01BQ2!#~L$!#tm&Q!$038!$0,3!sA0;Q!$ZZ&O1S76!s1,!%_<,!s9'8Q!$0@$7!#Ui$79g02Bgg02CSQ5:!$0=,mO1S7:!$0=+!ss$!sY$;Q4bQ4dO5S7<Q4f!#{-8!zP/!z?'!#LM&!#F7%f0!~K%012A!#In5~!x2$7=O2S7>O2S7?O1S7@O2!{#'6uQ!yx'!vv,1!$#j1;Q!$#b/7A!w=8O7S7BQ2?Q!$#c'79O2S7C!#<'$57Q!$#^$56O2Q7CO3dQ!$#N&Q5<Q79!$#I-!$#14!vF$O4O2S7D!sx&?Q5A!s^%7DO3dg02D?Q1g!t_'!tl%!#E|%|!#E|$7E!#CZ'6ZQ7@Q1:Q5CQ1Wg02F3S7FQ1!t+$\Q!s1$g02F\S7Gg02GES7H!x6$:Q7;f0!{f7!s+/k!~,&c!#3{&73Q7!z~$I!xD,70Q6w!|$$!#3S-XO2S7J!su1pQ4!#4V$!#3S+!}r'ffO2!}Q'7K!#35U!y:$L!#355!z3,!~|1p!$2[$fi!#MK%7M!yf$S7NO4S7O!$$P<o!~0&PQ6!#5q$S7QQ!#66'6vQ7M!#5O%O4S7RO4S7SO5p+01D!x7&5!#MB&4fO2S7TO3S7U!zu%2:!sQ%BO4!${+&!xJ$EQ7BO2S7Vf1g02H5Q7VO1O;g02Ia!#9]-1BQ7EQ1Cg02KUQ7GQ!x^-!#Ob'f0O3Q!tc,!tJ/O1i2l1v!tH$lg02L=!t%%Q7EQ6|!#Ld+K!sy$E!#Sw,{!$%S$7WO2S7X!zk$!sK4!#P#%|O!$%S'7XQ6YQ6|!#N'&Q5O!sq'!$%I-5PQ7WQ6{Q5QQ6{!$%<$!#Q?$CQ5R!t|%O6!#U?%7!#I1$f!#<O/A!#4M8!{/2!y@%6SO2S7Y!{:'7JQ!zQ'7R!#3f$DQ!#3G$C!#3G%B!%&o0012\!#=xF!#5s8!vL$!#5A$Z!#5<3S7[!#5?0!#4x9Q!$BDD;!#9R6!#9O7!s%+x!#99-\!s,%]!s6'^O!#9\3_!s95`!#9o&!$%1$7aQ4^Q!$C#'!$BT'1MQ!sd$!$Bw+!#9{/^!sA,4c!s8$\O1S7b!$Bq%7!#P\$7cO4S7d!#:;/!v^%!w:&!#>C,72Q!#=_'74!#3:27>Q1k!%vD$7e!#36$fO2!#=g'!#9l:!vr'2DO1S7gO1S7h!v'+2S7i!x&8!$:f$!#9y+aO2S7j!#9y17AO2Q7j!#9y3a!#9yAd!#9y'k!#9y/aO1Q7k!su$!$9z%Q!$9u=!|F8!ut&!#dV'!u-$l!~F$!|Y1S7m!wK,!#6j-!#6H15E!#6H'!}-+i!}-;!#6,$eQ!$7K$7ZQ!$7F'7cO3O3S7nQ7f!#4D&n!#4D2!|z$!xJ%!sM$NQ7Z!ya$c!#4D$7>!sD%6O5Q5R!#`='MkfeQ6yO2S7oQ!#e'%:f0!t+'[!%wM%fO2S7pfh!yQ%q!#`Z'6AQ1Ff!#5=$P!vb-[Q7p!#AN$Q!sT+!$3n$:!t%3eO2S7r!#dK$S7sO2!#6e&!tc$tg02OWS7ufgg02QMS7vfg!#[-/6O4S7w!#[128O4S7x!#[42l!#[4$5iO1S7y!#Zu1l!#Zu/5jO3S7z!#ZmEl!#Zm'lO!#ZmDl!t9'!#Zm'l!#Zm%7y!#|&,hO2S7{!#ZmK5iQ7{!sy&7{!#Xy'!s=$!#Zm&\O4S7|Q7zQ2`fm!#Zp-m!~+%}!#svBjO2S7~!#Z_0j!#Z6+kQ6j!#ZT-j!#ZT/k!#ZT'S80!#ZW5HfqO2S81!sH%!#t#C!#sy1!$2{$1O2S83!#Z8C!#Wh85q!#WkDO!%0h&UO2!#W,'S84!#XlB!t&Hg02S7!s4$!t2$2lO2Q19O3S85!#XA,!#X=@!tk$!%C2&0O2Q1Sf0!&&-&86!sB,!vI$7Q1Sf1Q2{!#WU/12Lf0fvfmO!$0n$!#V|x2!#jh&!#3</rQ7t!#3=$sO3S88eQ88e!sL&7o!s<$eQ5Gg02SZS89!#4k$3S8:g02TF!#4z%!s~+8:Q7sQ1:e!#WX4A!#7Y&!#7qH!#<>2l!#6j%S8;O2!#V#&8<!#87C!#@f<!#@W=!s222Q!&3J-S8=!#@438>!s95?!#@G%8?O2O3S8@g02V4S8AQ89!#S6,5O1S8B!#@9+!sq$!$\M/1;Q23O1S8CO1S8D!sQ-=!sQ0!sl+8BO2O3O4S8E!#@Y0m!#M=M7q!#M3/7N!$M|$!w9/!#S:4!#@<+S8FO2S8G!#<l9!#@?/8@O2S8H!#@?2iO2Q8H!#@?28@!#@?@!uj$O4O2S8I!#@?-!s^$8I!#@?J!s+/53Q6t!#R/$6uQ6vO!$S/,7P!#@[85hO2S8J!#@[$~O!#RJ/YO2S8K!t71pQ4qQ74!#RJ/!#_f&gO2S8L!#IO%O4S8M!x6H5E!#R;3!#BY2!#R;-AO2fjO2!#B]'S8!xa&!t76hQ5D!#R5$8OQ73!#TS$!#Tm'!#_G48J!}u+P!#Tg+8Q!yb'EQ!y@%D!y@&C!#C-889ffQ7LO3Q7qf0!#B7+!#AH&!#O%0B!xH,!vPJ!u+0[f0!#UC&!vf-!v3'!u2I!#OB9!#5b6!teMg!#DE$!}U>S8R!t`%!}6:!#ad<!#Ob4;!#5h6;Q!&HK+S8S!#5S2!s$3S8T!#5c&!&-B$8Ug02V`S8Vg02WL!#O35!s{$!#5]0lO1S8W!#5:&W!sD+1Q!#5p$XQ1MQ3|O1S8YQ4\Q8XQ8Y!t=%ZO4S8[!#5c%!v;'3_!#Ha$X>S8\g02X\S8]Q19Q8;Q21O3O1S8^Q29!#Nd6;Q7gO1S8!#Qg'S8`O2S8an010!s#$20000S8b!#5WGUO2S8c!#5W18GO2Q8c!#5W3U!#5WA[!#5W'd!#5W/UO1Q8d!#ak$YIS8eQ!#5Y4!|7Yh!|7If0!~BAF!wY%Q8^!#^7%8GQ5HQ8X!s2$ZO3O3!s?,7TO3!w3-101Q8bg02[6S8fQ8^Q8FQ28Q8`Q4f!xy$Z!#Ix&8O2S8g!s4&8`O2O9O4Q5RQ8^Q3_Q2?Q3_f0O2S8h!w<&8\Q!y0&P!y0&f0O3!t|$!sF1!#6U+!#R3'2!#P5+!sa-!#4Y1!#9{E4mQ8L!#9{$!#9?'ZO2S8iQ70!#:0-!wk+71!#7I%j!#Sv9<O2S8k!ti$6v!#:A0\O2S8!sx2pQ4qQ6s!#:A-8O!#:A%jO2Q5FO!$fhWQ1[fkfl!yX4!uE2!tj+S!#p3&8m!#:l<DO2fm!sy&7!te%!#:i:6q!su&nQ8KQ6z!u~/[O2S8!$gM&!#>&2NQ8k!#:v'p!#>#'!{V'H!{5%f1Q29Q!~x3p+01G!{p&F!#9$-i2m1!&Fi$mf1!yvE5k!yv3S8qQ3`O3!{U'0!#Oy'20!#UA%21O2S8rO3S8sdS8tQ8s!#d:%8!$WJ$!tD&g02\gS8u!s]&!tL5!#PX$EfnO!{M'S8v!v-%wf0O2O1S8x!t\$!#;O$f1Q20!$@%&!uO&!t+'!v`$2!s[&y!u9&K!tc$w!tc/Q8uf0!sO+z!t+/0g02]DS8{Q8v!#:|,!s%~Q1zO1!s$eS8|O2S8}g02]bS8~Q8vO1S9!vG38}!un'91!un$g02_WS92!sL1{!#400f!wa&Q8|!w$&S93O1S94!w'%!sb&!s_5i!s_65Q5:O3!#Qq$!s`&93!s:$S9!t{-95O1S97!wc&1000g02`2S98Q9!#5Z$4Q96Q!$+B%R!tR+!&Dv$S99!sy$Q1J!&/7$!si%S9:Q1J!%]#$!sX,2f1O2S9;!tS&<!tj&9<Q1Jf2f3!sd'g02`S!t-%!&%n%!}E%1!}F$00!#[&$F!#[0%!th%9:!}@$!&P}$Gf0!vA381!vA/S9=Q20f1O3S9>Q1JQ20Q9=O2Q1c!|A3Ifr!|5$9?O1S9@!&eA&!}j$!%gk%!u~$A!}q$!sC&!sm5JfsO2S9BO2S9C!#9Q&!$KD$!s]?LfuO2S9DO2S9E!s]'!sW+f!$fE$FO1O3i2n1!%~%$nf1!s~DMfvO2S9FO2S9GO1Q4iQ1F!u?%HO3Q3k!se/!sC%!x9$!t<'g02a3!s{3Nfw!vI%I!tK29IO!tx-S9JQ5K!sF,d!ts4g02c2p+01OfxO2!|U%K!tU&!t/$Lg02cQS9M!sl+9K!so'f0!&/>,!t229L!#4Y%!tJ3A!s--p-0f0g02cmS9NQ2u!$DV$k00021!z>-]Q5R!tb&3O2f0O6Q9NQ3kQ9Nf0O2i2o2H!$e%$oi2p3Heq!s3$p!sc$`Q1]Q9JO1e!#aK'20Q9IO2Q1SQ9IQ2yO2O2g02dJS9OQ1S!{73!w9%!v?$S9PO2S9Q!#7}$9R!~d/S!t+,!sa2PfyO2S9TO2S9!&_f$Q9U!tF&!#3<&!tg+Q!sG&Q!sG&!t_,9U!tE&V!tE,!}}+deS9WQ9QfD!v@$4Q9S!#hp/GO4S9X!#hp2IO4S9Y!#hp2}!$D~4Rf{O2S9ZO2S9[O1S9\!#i/1}O!$D~49[O2S9]O3S9^!#i:E}!#i:'}O!#i:D}!tD'!#i:'}!#i:%9\!#i:+!u$%_!#i:K9[Q9_!sy&9!&#r&F!s=%!#i:&mO4S9`Q9^Q2`f~!#i:-~O1O2S9a!$E/MXp!%7n$S9bO2S9cO2S9d!#iT/9!$x2+!vu&!sK$eQ9c!#i_,9c!#i_-9e!#i_+9f!#i_5Yp+01CO2S9gO2S9hO2S9iQ1!%yo>Q!#ih6!$E:-!#6$'!s</83f1!%xd0!s2'!s41!$E``!$EZ$qO2S9j!#j?+!}N%k!$Dwf9kQ3[Q9j!sr4!%x083O6S9l!$C_I!&FB'S!#CJ%S9m!~l%f1O2f3!$B[9Pf0Q9N!#4[8_p!%?+$S9n!#<{-f?fFO!&Ds$!#jnw!s+$`i2q1!t#%q!#Q{%n!#Eb&O1!#;s@KftO2S9oO2S9p!#:h-!#>C,!s;+!t&&!#9'-112\00!&5X'n!s+$!#<P/9@!s{/!&c`59BO!&cW:sfrO2S9qO!&4N1p!%Hn'O4S9r!#HI%EfgQ3!xG$9C!&5?-Q9B!#6$+O2O3S9sg02f]S9t!tR+!#7b/AO4S9u!#7b2CO4S9v!#7b2w!#7b-!#@\$wO1S9x!#7V1w!#7V6w!t]%y!#7SEw!#7S'w!#7SEw!tA'!#7S'w!#7S&x!#7S,!t}$z!#7SLwQ9z!#7S&z!#5S+wQ9z!#7S&gO4S9{Q9yQ2`fx!#7S-x!#7S$|!#7SA!#:c$}!#790[!t;,]Q9[!#7--[!#7-/]!#7-,~!#7-5Sf|O2S:0O2S:1O2S:!#yj?!$vw+p+!%O]%Yfsf{p+01P!$vz~!$vz+!|,%S!{'$!$vz%!&P%/9sQ1[frfq!#@J$!|53!%VS$O4!}3&!sY$!|3&p!|31o!|3/S:3O3S:4Q!}3%X!t>%f0!t/5!%S3$O4S:5!}>&[!sM3Q9qQ:4O4S:6g02h]S:7Q9pQ:3Q9qf1O4!uE+:6Q9r!&P?+!sd&!&Q131[ftfsO2!u?'E!u?1D!~L2:8O4Q:5!&QX2:8!u0%!&QV,!&P|6uftO2S:9!t;'G!t;1F!t;1O4!v@5!%VR$!&QH/:9!s?$!#3%+[fvfuO2!#9<$!&QN/!tE&Q!tE1P!tE1!s^'!$rS%[fxfwO2S::!s5$!#`u0R!#`uE!#]+&73!#]+$:;!#_I%tO!$T82gO2S:<!#^`5!%Hf&S:=!#aP7!sO+aO2S:>!sR&?!#a]8!}s%Qfz!z[%@!{S$!sq+8i!sd&AO4S:B!tm/iO2S:C!tJ1!$U6$!sc+l!sc&DO4S:E!$UJ>_!uI+F!v-&w!tU/7J!sD&G!#bbM7Y!#bL%S:H!#bO>`!tJ+I!#bO<QO2fzO2S:J!v?2K!sb&KO4S:LO!%K2EbO2S:M!s]&N!s>,fO2S:O!t%-!$J9%:PO4S:Q!sO,hO2S:R!t-<^!uF+S!uF3:@!#N6$:T!u<16u!sX&U!#ch-UQ2!|\$T!#cO%S!#uQ4S:V!|%%p+01KQ:Vg02jcS:W!|#0Q!|#E8n!xf&s!{n':OQ:D!{F/!we29UO2S:XO2Q:K!y&$!v13!zK$:P!#iG-!v0'fvO2Q!uc'S:Y!#iJR!ud$O2S:Z!#iI'S:[!y{,!{+'!y`7PO2fyO2S:\O2S:]O2S:^Q:GO4S:_O4S:`!yX3!}p'p+01!x'$aQ:AO4Q!~z+:=!v71VO2S:bO2Q:;!th%cO4S:dO4S:e!x>&9!x>&!s{$R!$WV,:f!%kO+h!%g;6g!zi$!%g;+eQ:X!u]+p,1AQ9TO2S:gO2S:hfvQ:bfs!%g7+ap+01`p!#IO&^p+01]p+01\Q:Zp+01[p+01!s0$Yp!#Pc&Wp+01Vp+01UOOp!u8Cig02lMS:jQ1D!#uT%!un:O6!zW,!xs5!x?8:!}3$k!ww&lO4S:mQ4}Q!w&%nO4S:o!t:;!#}5&!s-'!tp&DQ1E!#d0%:p!t|9O5!s>$!t$4!$Sz$R!uy%:jQ6JQ1DQ:p!su'q!su6O4!sr6!#6Q$2:!tb$@Q6JQ:q!sk'r!sk1O3!sf1!#;j$S!ta%:j!zF$@Q:r!se's!se-O2!sb-O2Q29Q29!s[$>!v{$s!s['t!s[%O1!sV%!#>,$T!tA%!sU&>Q:t!sU'u!zs$hQ:eQ:oQ2?!sD$u!#]#&!wy$vQ:jg02lj!%,y$:wQ1>!xi/O3S:xQ:xQ:dQ:nQ2?Q!sI$!t0'yQ:xO2Q:jQ:wQ:w!s`'`Q4}O!$ON&!xx$O3Q:c!s%$!wU$!sT$!sk'z!s]+!#6{':mO2!~O$}!t&&6JQ:z!sW'!%ch%O1S:|Q:|Q:`Q:m!tj&:{!uV&:|O2S:}!tj4[Q4yO3S:~Q:~Q:_Q:l!s`$zQ:~!u@6FQ:^!u@,FQ:kO3Q:G!s%$!u@%!u4+FO2S;0Q;0Q:^Q:k!s|${Q;0!s|%1:!%+X'O1S;1Q;1Q:]Q:h!w^$:Q6J!u-&;1O2S;!sZ%!$Z5&5PQ:\Q:!#}U&1:!sR&5PO2S;3Q!#a-$!#`v$!#]O/!#]@=9dQ9fQ!#[Z?Q6>Q6@!$$O$Ip+01_!%9#~!%9#,!uc$O3S;4eQ;4e!$v@%!xO&GO2!s7,6JQ4}O2S;5!sG,c!sG/1>!|d&!s5&:Q29O2S;6!s6&@!~G%2!su+2:O2S;7!sE&Dp!%f@$!s5'!#6P'2S;8!%N6%EQ:fQ:iO3eflQ9TQ9U!#8-&!w^{!#S;$1!%?z@!%VmD!${jVy!%U&6!%@IM;9!u4,5s!#Q,%3cQ3cO2Q6o!$IW0!%@F/;:!#Rw'!zK%fy!#^%~Q6A!#M&2U!#M&0T!#O^1;;!#\E/!#NO+Kf0!#[y&Q9M!sK+;;p+01Jf0O4!#]4,TO2Q!#[n+T!yZ|!#Vi0!vp'p!&#O&V!#Vl~!#Vl,!'G[$!vk$!#Vl,!#[9%UO2f6!$%F%!#Pj$86i2r2F!yj%rS;<g02mWS;=fxfw!|~~!|x4!$ToD!$Sv,84!|2CS;!#jk$6Q1RQ!$RP&!$Ro%;?!{z/S;!#78%Hf~!$RY~!vk|;>Q!u9'Gf}!$Tl~!#Nn$Kf1O6O:O7Q::!#Xa$[fwfxO2g02oSS;A!s4%O6i2s3E!&}-%si2t3E!y~&t!&vz>2127i2u2NF!s2$u!s+$m!sJ-m!s+4`!s|$mQ!$'T%q!$'}$!$3X;x!$,T%!$2j7y!sc%!$2R5z!s]/0Q8}Q!$0%,9!$AD$Q!$/l'94!$,S%!s4%5!$-C,!s:'3!s:$S;B!s7'7!$/=,g0305S;C!$-h+;B!#88&!$-h&99!$0J%S!$->$!#CV%;D!{U$!'_|&3_Q9;!t9&!#Ix%Q;EQ1Sf3!$/<+g030W!$-V>i2v1m!us$vi2w1!#n_$!v=%FQ;D!|Z$v!s+$wQ9>Q1SQ9=!$8E$9!#}$-?!$2&1!#}^,C!#4h%C!#~#:?!sG&?!sG&S;F!t$-C!#Vr$;G!$/l$;H!#~,,Q9WQ9?f>!#~$%;F!xN&;HQ1FQ9m!xz+;Gg0317Q;GQ!#mV$!#mF$!#j-/!#iw=9}Q9~Q:!&sWI!#5XS!#?GV!#w-$!%nB'Q9l!#x#E!&pkO4O6!$dqL66!$dq,!#Ap`N!%=y/!t,%7e!#>x$I!%>rG;IQ3OQ!$e>/!#yvIB012cS;J!x<-!ze&!|P%!{?$f!}P$1!uj%2!#=:+1Nf!$@5%;K!{9%;K!$ed2!#zX1!s+$cS;L!&n-$!%eK-9gO2S;M!so&M!'Py$;Mf?fNO!'@<$!$fHz6!t@$G!}~%!$sa%33:Q!'q9+NQ9p!u`&NO2S;OO2S;!$fz$!$sx-g034hS;QQ1?g035OS;R!#D9&g035oS;S!sr$E!sr&T!$?g$!~a$UO2S;V!$tI0Q;N!wY$!$h4,!t'$Q!s~,Q;!#~z&!s$%Q!sj+!$t_0!s^6Q;N!s_-S;WO!$tk&!uV%XQ7uQ;NQ7v!sP$!#z5,B!%Pk4D!%Pk4x!#z//FO2S;YO1S;Z!#z/1x!#z/5;!$Vi$;[!#z/ExO!#z/&x!#z/Ex!tA'!#z/'x!#z/%;Z!#z/,!t}$\!#z/K;YQ;!&,`&;\!#xT'!s=$!#z/&hO4Q;[Q2`fy!#z+-yO!%P_D:1!%PH1:1!t2+:2Q:1!#y~,:1!#y~-:2!%P=>Tf}O2S;]O2S;^O2S;_Q!#C#>JQ!}o7!sq%Zp!$P6$S;`O2S;a!}~&a!}~&af@fO!}~~!$qH6!{Z8X!$07$;b!|>'W!%[5%!s]6!$Nf$~O2Q!sU8;P!s5&5HQ1?!~^%6OS;cg0377S;dg037cS;eQ1~O1S;fQ;eQ;OO1O3O3S;gg038KQ1~!|~$!u2+;gQ;W!$rT8M!#eG/!s+5!$SY&fo!#m+'MQ:G!#m+/D!#is0E!uL$8nO4O4S;!#o},dO2S;i!t31!#m9$UO4S;j!#m<,A!tD&rO2Q8mO!$W][sftO!$W]8:P!#m7<LO2fu!s^&8jO!$WB5:=Q:>Q:;!#w5-cO2S;k!sG'K!t,0;TO2S;lO2Q8O!#oZ%;m!#JR$PQ8ap+01O!#hv%N!$g'>;!s21!%7F976O1S;n!$Q{3;o!s95p!$fw%;p!#5u$qg03:9Q;d!$tc&!$t~,!sf$!$fr06O1!sF-n!sF'bO4S;r!%I{5;hQ!xq+!x`7Q;V!xa2!vF,!wp&!$t},!$f]+O2S;s!ve8!$fI1;qO2S;!';4%!$fI+aO2Q;t!$fI2;q!$fI@!uY$O4O2S;uO!$fI,!s^$;u!$tzV!$`@'p!}#';kQ:K!}#0!#st1G!zg$:;O4S;vO4S;wQ:a!t%1!|u%GO4S;x!w;-PQ5E!{H$S;y!|q[t!|9+!|q4D!|q=MO2fvO2S;zO2S;{!#37,|!|z4SQ:M!#3&%}!yT,!yH+!#B/+G!#A;%~!}p%!y[&S<0!yX%QQ!y9%P!y9&O!$ts6!#6v%Q;cQ;dQ!#6_%l!#6_$Q;V!$u+-:g03:eQ;V!&V~$<1Q!#CD2Q8{Q8{!#9+8~!#C0+<!#O\%1s!s5%3!#C:18{Q;U!#Nz$<4!#CE28{f0!s`&Q!s`+!#C008{Q<4!t++5!#Bs+VO2S<6Q8~Q;UO1!#;218{Q<6!t$+5!#:r2!sE&!#:o$!#6d&!sM/<1!s5&5Gg03<RS<7!vJ&3S<8g03=>!vZ'!tH+<8Q<5!#:H8N!y'0!{J/!{92!y+/<!uh$9!#7n'S<:!{L%!y&D!%,nB;!#733!s543{!#6e'<;!#6x3<<!s95=!#73%<=O2O3S<>Q8AQ<7!#6n,wO1S<?!#6q+!sl$!%,9,!#7T,!tB$!#7T0<O1S<@!sI&<@!$7<$S<A!%ZL;!s+/!#4H&Q<3!#4I5;vO4Q:aQ<:O4S<B!w&'S<C!w,%!#7c2!s%$27O1S<D!uy+2S<E!}X:!#7k/<>O2S<F!#7k1;sO2Q<F!#7k2<>!#7k@!uu$O4O2S<G!#7k-!s^$<G!#7kWm!%'c&Q;i!$+Z$!#7d+!$2209I!#7d$UO4S<H!$0D$!sw0!#7a$K!$/k/!#6W0!#3e61NQ9I!#5e$<I!#3p,!$5S$!#6j%<K!#8AXufv!#8A:=!#8A<NO2fwO2S<LO2!$/A+<M!#8>3F!yn$GO4S<N!~D,!~83!vV%!~5%O!$5F%RQ!yV%Q!yV&P!#806GQ<7Q<9Q1tO3Q<3!#7x&!#3u3!zx'!zQ:!#3#<!%'31!s8/!{_+m!~O%O!~b5P!s95Q!~u'Q!~u%R!%S%;!sd$!~R,!&o=-!t:$!%S%/!yB$!&nq%!#sd'3S<SO4S<T!~r0!~/%!s2%!#=8-!#=#@;z!t#-2S<U!#=+,O4S<V!~y9;Q!~q,S<WO2S<X!~tHRO2S<Y!~t2<EO2Q<Y!~t4R!~tBT!~t+Z!~t0RO1Q<Z!~tZ!v?/!#>Z$<J!#>:0[!#6Z'!#3?+!~v'<KO4S<\!wQ,!|K/!|:%!#CN$!{t+X!{tF4_Q;{!%R{+<SO3O3S<]Q<U!%R{%<]!~--!#>x${O2!xJ/!sR$NQ;{Q4c!sh$Q5O!xm16!|t;!xs&!xQ:!%4xB!|k2!#=>1;Q!%\|'<!%\|3!s$3S<_!|v'_!{o%`Q8Vg03>m!|]&!#<g/^!#<L0K!sA&!%\X$Q4YQ!%4^$!~Z3!+Th/S<a!%4w%<!&yK$<bO4S<c!}2&!v:'!%0D%\g03?_S<d!wm$3!wZ'KO2S<eO3O1S<fQ2GQ29!%4S1<g!|MH`O2S<h!|M3XO2Q<h!|M4`!|MBc!|M+i!|M0`O1Q<iO3dQ!%4N7!{DA!#8X71NQ<L!zK/!#8e4!#xQ$!{n=!%4G'\Q!v|'g03@LO3O1!%4@%<X!%4Y+<b!%4Y,<X!%4Y6<gQ8fQ<fQ<WQ2FQ28!%4T%<b!#a\&FO2Q8g!%4I&<fQ3_Q!%4?-!tW&[Q!xJ%!%4?3!sF%!#3Q-!#>F69V!#>;'!#3n-!s{/!$RbT!$RQ&!tLD:!#h],<j!#5?0k!#\?'<Q!$Re&:BO4Q!$QI'!$Q#-!$H^1<j!#?&$!$P\N!#@S1xfy!#@S3!$Oe0:Q!$KX+!$NH5J!z22!$N92!%2{'!}H5p+!$NR9i2x2K!'p`$x!%2|-!x[JR!x[?S<l!%1'%ZQ!#jK%K!#7u%<eO2S<mO3S<ndS<oQ<n!#Q1%<mQ1!%36-3A1S<p!%36/!t^=!$lz-9!%d}&!tq1S<q!tt$S<!%&N$<s!%3]%<t!%3]01K!%3]0!tS+!y_$1K!s[%u!%3]-<s!u2/Q<pf0!sO+v!%3]/Q<rQ7uQ<rg03ANQ!tb$!#n]/I!#n]4K!#n]3p+01!'t}%;^O1S<w!#nU0!sF'!yM+Q;_O3S<x!#nPD!sa'3q!sn,!#nVB!sM$!tE-!#n\&!se'2O<Q<w!#n_+;]O2S<y!#n_L^Q<y!s|&<yO!#n_'^Q<y!#n_&oO4Q<xQ2`p+01!'tY-!s6&O!&@FH;`O2S<z!#np1<!$k,+!#nF$<zO2S<{Q<z!#n{,<z!#n{-<{!#n{>[p!'5=$S<!&R|$!#nx<g03C=Q!$uC4!u_$JO2S<}O2S<~!#NA$=!#vN$!ut&=!s1,!s<-!|>2!su%bp!#h]$S=1!|M1!#{T-!${P4!$sf%!$%j'!$#&\!%es$sO2S=2!#~wG=2!#~w1!#~s:!#~3,sO2!xA$s!#~%%f!%/g$!#r3;i2y!+>a%!$5'$y!s+$!#rDZ3O2S=3!#3b1<r!#31&=!%<4%!%<s-<p!#5LI:0!#5L7!ui&KO2S=5O1S=6!%=@-!t+L;]!t+D7!%=e4=!%=y$S=8!uG,=7O1S=9!$6H-98Q=5!$5v%=8!~i&!$5v'<p!%=`%=:!$73%!+8&$Ff2f1O3S=;!,'c'=<!sC,1f0O3S==O1!sn,!%=v$=>!td&!$?$%Q=?!s],3f2O3S=@!sz'g03Cn!%>%Q=<!%>%4!w&F!}>%Uf!#gz$!w3:S=A!+J[%S=B!u,+Q!s<$O3S=CO!%#G6V!#70$2O2S=DO1S=E!$~X+!%>VAW!#6>$2S=FO2S=GO1S=H!%>\;;MO1S=I!#Ct6[!#CtEF!#CtI1NQ;a!vA1S=!#R=/O!$p012!yX$!%dX'hQ:O!$i=$=LO!$o~?j!$j@&=M!tk0;a!t3%!sW';k!sM&NO!%R]-2!ti$!#_O6!tX,a!s`&!$hM/!sE,R!sE&Q!tN0=!#_F$:?!#En[p!$LD&CO!#_I8!tQ,C!tQ&R!#Eq2!#_Z+Z!$v6$DO2S=!&{r$:!v$&!$oJB!#Hm&S=T!s;,oO2S=U!v}-!$sc%=V!v{/!~,$W!t}4<!sR&X!t}3=S!#Gp2I!#Gp-^Q2!zi$]!#GW%!+EH4!%F97;aO1S=YQ9HO3g03DO!|R,<|O2S=Zf1fA!$R0$R!}g%g03FIS=[Q=ZO1f1O3Q;?!#?-%!~-%[!}>3\p!'Ei$S=\O2S=]O1f2O3Q1RQ5tQ1Sf2!+=+5!uJ%!},EN!},M!td2]p!'Kz$S=^O2S=_!}J3`!#NH/=a!}M43O2S=bQ=R!}<Am!y:+c!{l1_O2S=dO2Q=L!}-15O2S=e!sw1!}-$=Q!|u/!z2'!sv'`O2S=fO2Q=V!y-%S=g!|jZE!wx+h!|mA!u\+l!u\+i!|w=]!|w%!w;$jO2S=kO2S=lQ=PO4S=m!}$GnO2S=n!t9&oQ=OQ=X!vZ/4O2S=p!v@'M!|T4j!|T/S=qO2Q!#5M$S=r!|Z'a!|Z&`!|Z&_!|Z/!+Z}&!{N6^p!'PU$S=sO2S=tO1!+\;$!&%3&!'$#$f5!{U'!%:'6<}O!%:'9p!'[n'O2S=uO!%0z5!|w$[O4S=v!%:1'}!$^'%<~!$^'/<}!#3U/3S=w!$]<+<}!#O>/W!#O>4Y!#O>7N!$>x-=1O2S=xO1S=y!#OI4N!$>{5=xO2S=zO3S={!#OTHN!#OT-N!#OTH!tP/!#OT-N!#OT%=!&5#,!u:%|!#OTK=xQ=|!s|&=|O!#Mf&!s=$!#OT&}O4Q={!#OT%O!#OT1O!#OTK!z1%hp!$iE%2S=}!#O`1!s7$!#O`-=}O2S=~Q=}!#O`,=}!#O`-=~!#O`>ip!$jz$S>0O!#O`@!$bl1Yp+01op!{$'Rp+01f!$bo~!$bo+!|_%S!{W$!%:]6=w!|j&!'eU$!uN%!|g3!$}D$!%:c6!~a2ap!%%i%>1O2S>2!}&0>1!#4'/>3O3Q!~#%!%:}=!$~t$O4!%:z-YQ>3Q1[Q=uf!'%L$>4g03H?Q>2Q>3!s=$f6O5!u]+>4Q=v!+Oy$!~3+Y!~35[!~38PO!%Ur3dp!']I%>5O2S>6O1S>7!~B5P!~B6>!,GA$>8!~?IP!~?/P!~?IP!tM-!~?/!#xD$<Q>7!~?,!u7%9!~?L>6Q>9!s|&>9!|E+!s=$!~?&p+01@O4Q>8!~B&Q!~B2Q!~BRjp!$uG%2S>:!~B2!s7$!~B/>:O2S>;Q>:!~B->:!~B/>;!~B?kp!&iT$O2S><O2S>=!~E?!vK%1!'5cf!s/%UQ40!'Ms$ZQ6n!#YC'!$t=J!t_-!zJ'42!$X?$!zH+S>>O2Q1NQ6?!}F-!'5p5!#ow$[p+021p!'5p~!'5p5p!%;H%>?!w^&!#qs/!sN%Q>?p!&ie%!u>-!#fV%!sp0cO2S>@!sp&M!v%/A!#7m$!#HH1e!#HHD!#Mg1!#HHH!|}%B!#H91>C!#R]?:!#Qb-=K!#Ec'!#HA3=p!s`-!tf&>B!sx$=c!#H10<O!'j[1!#R60=U!#E8$>D!#R67=O!t76C!t7%T!#HJ%>E!#HJYL!wj$O!#R6A=b!tQ5!xa0dO2S>Fp!#7O$!ti%iO4S>G!#H4==e!wA29O2Q=oO4S>H!s;,;O2S>I!sb4W!vQ&JQ7YQ=M!#QS-h!#Gw%g!#Gw%f!#QS0!'75&1F!uy/KO2S>K!z[A!w'5!%FB$!u\1>HQ!t~+>!'7&1NQ>F!{~&N!{~/L!vS'!u?S!sp%>AQ>Kf!#r[&!#QGHc!xg&S>!s'$N!|43OO2S>!$N_&>NO2!u:-@!sb+Q!s>+!}I%>O!#sI$>R!#u?&!#>D-ZO4S>S!#>G2\O4S>T!#>J5Q!#>J4ep!'{T%>UO2S>VO1S>W!#>J4Q!#>J6VO2S>XO3S>Y!#>MHQ!#>M-Q!#>MHQ!tP-!#>M-Q!#>M&W!#>M,!u:$Z!#>MLVQ>!&5h&>Z!#<P+VQ>Z!#>M,AO4S>[Q>Y!#>P%R!#>P1R!z2%\!#>SA!#<~$]!#>?0<!tD,=Q><!#>4-<!#>4/=!#>4'S>^!#>75lp!&|H$!sH%!$b/?1!$sCW!'1yER!%k43!s[F!$q8&40O3S>`!#pb&!&VqF!'/`+!#si&!}W&1Nf!zn-S>a!%460!#>X$!~J$U!%':~Q!}R%!}B%!yX3!yF>>]Q>^Q!x3E!#CAC!%9&D!#CcER!s/'T!#Cc%S>b!'7X/S>c!%9&N!u1,!'fu%Nf1Q>>O!&-e,!#CS6!#QB%\p+022p+01M!%8}~!#:o%>R!ty$PQ1Ff0f!%'F+4!$&w%>PO2Q8~Q>OO1O6Q;=p!#;F'!xk~!%1&-[!sy%!{+~!{+~!u?/Zp+01Q!%3F~O4!uA~!uA'fHfB!#3Z~!#3Z~!#3Z%!%~r8@!%~<8!#P+G!+rh&>b!#OyM!t]'!#Op-!#?i'1Nf0Q>aO2S>d!#Oc0!#8'+22!wO~!#OY,>M!tg0p+01cQ>AO2S>e!#O7->!+rg,!uP'!,/|/!#:e$[!#Gm%!#OT$O2!,mK&!#\I2!%\N$!#\I'!'^C$p+01dQ>L!&65$!tx$`!vg'!,0U2p!%^<$!s-$R!#QV-!,|7+2!'sC%!%F~/c!,0r6p!%l:$Q!%Xr$g!#jC%p+01Jf9f8!,0I%!#F;-d!#]Y4f!#]Y7[!#F54op!&ay%>fO2S>gO1S>h!#F54[!#F56g!#]Y$i!#F2H[!#F2-[!#F2H[!tM-!#F2-[!#F2&h!#F2,!u7$j!#F2LgQ>j!#F2&!&u^+!s=$!#F2,KO4Q>i!~y&\!#F/1\O!#]YO25p!%n{$O2S>k!#]Y2kO!#]Y1kO2S>lQ>k!#FK-k!#FK/l!#]Y=26p!%nm$O!#hrA1F!s%-!#4b1!'RHE!$8>8>c!#5%AUQ3OQ!'RW'S>m!%9>by!'R\0>m!%T0P!s+$!'P,1!w9%d!+&#$S!&Iv$!wQ+!'PH$!%B^$4O2!#BQ<!s+$!'OL%Hp+01fp+02<fC!%+~~f3f2f1f0O:i2z3H!%I$%zi2{2H!ub%{i2|3Hc'!s3$|i2}3H!%I[%}i2~3Hk!s@%~!s+$!|M%!sE%!$Q}$!#6'$4g03JE!~W%p!$UF$!#3g&>eO2S>nO1S>!,;]+!#r='!{K'nO2S>pO3!#3KA!t&&!sd,?!st0O2Q>oQ>p!~ZKnQ>n!~Z'nO2O<O<!#>NZ!#hw4k!s-&U!#8Y-O2S>q!~Q3q!~Q3qO2S>rQ>q!~Q/q!~Q0r!#i+>l!s-&V!tI1!~^&!tx4mp!'S@$O2S>s!tk3s!tk3sO2S>tQ>s!tk/s!tk0t!tk?np!'H%$!#4>A!%Bj$!,2n51!,<_94OO2S>u!s:'!,hu04NO2S>vO3!+9v,5!,h~$S>w!+9r$!s|3!sh'>u!s]+>v!sC';!sf$S>x!+:Z+!sf2!sR,w!+;%/!u39PO2Q>w!+;M3!s$%Q!,>\=!s+%!#Dw$f6!'/j%6O2O4f6!&Dg,2!,>M4BO4!,>f56!s65x!#a%$!,>Tq!,<oG25O2S>yQ3Z!,>b&!s=%3O2S>zQ!,j+-4=O2S>{!&FK&wO2S>|O3S>}O3S>~!$J;,!#9MU>~Q3!,i-,!%MS:9O6!,>JG!vHQ!t:9:!%NgCT!vU,!vJ+>{!s/'|!#V}%O3S?0!v<a?0!v<2!teFN!%Ne+!vND!+A`-!#_5U>`Q3ZQ>y!#_53!srW}Q3OQ>z!#`%O3R!ui$!'je&!%q5$!'i,V!s+$bi304__x6pB013!#:t$!%Qz%i314__p3!s@$1!#6A>2i!,Aj-5!,B8$3eO2S?!%Gm-?!%Gm$!$&7$!s[&9!s[&2Q2=f3Q1Nf4Q44O2O2S?2!sb/2!#8c,f!%HP$S?!#8e$5t!#8z%1Nf3!#:D+f8O3Q1SQ1Nf7f8O2f6!sf+5f6O!&O12!s+5!#BR7!s+$bpB1!vL$!%T/+!s8$1f0!#;1%!#G[-4!#:K%^!#<033f!sU7!sR$!sH%f5p!$:\%24Q2Sf7!#@-%`O1f6f8f=f!#AY$O>!xZ$!#C}$!#Cw4yi323z!,o&$32i333H!s3&!#|f$!#ZS[O?!#Ro%Kp!#{u%;A!s5/O6Q1NQ>Q!w\-!#RY'!s+$!%fT&343Hb'!z%$4i353Hfw!s3$5!$S+$!$S&'101!&bm+!%f^'ni362!se&6!&R8>9bO2S?4O!&R+-!,bq0p+01Z!$F\ES!#}:L;M!#sv1?5!#}+6=UQ!$Nk$!#|l&!#~F1;M!sR$!$Lo%!$Kg2!$E\$V!$E\/!$Kp0?5!sf%!$Kc%!#|2Y!'YT$O!#|28!$P\1!#{|/Y!#Vp$CO2S?!%^4$!$Pt$!#{y2=MQ=nQ=NO4Q!$S`'=L!s~3?6!|[1Q:F!#yD-]!#yD%\!#yD%!,fe/Q9O!#37%8{Q=[Q;MO1!$\b'3S?7!yT/=Y!yA,!$\u+!sD+I!y_-!sz0a!sz/!$[<'K0S?8Q;Mf?!%h>%?7!#Yn/Q!#Yn4S!#Yn7H!#Yn-=\O2S?9O1S?:!#Y_4H!#Y_5?9O2O3S?;!#Y_HHO!#Y_,H!#Y_HH!tM-!#Mq-H!#Y_%?:!$CS,!u7$<!#Y_K?9Q?<!s|&?!#wM+!s=$!$CS&wO4Q?;!#N/%I!#Y\1I!#Y\E=x!#L,1!s7$!t8%=zQ=x!$C1-x!#Kz-=z!#Kz8>!}x%!#Kn?Q!#Kb>;Q3<!,`}V1Q3CO4f4!s=24Q3@O4!s?9!s625o!#I-I~!#AHAg03Lj!sa:O6!#B,e!+-w5]!#AW]!--S3!#?$$3!xP$Q43Q9N!~u'SQ3ef2O2S?=f7!#?8Q!&gg+!$Qs->0!,S=$s!#6:$Sp+01iQ2Sf?fCp+01DO8!u9$!#[5w!s+$nO!&fX11!&fX&1!&fX2!s+$x!s+$`!s2-x!s>1012xQ!$jZ%l!$kA$!$}F:<t!%||0!$|1/<u!%||-!${q-<v!%||0<rQ!$p,,=4!%||1=6!%||-=7!%||4=!%}8$S?>!s7'9!$nT-;C!$n#+?!#4g&1!$n#&=:!$p%$=;!sU%S??Q==!sC'>!t$&@!sr&?@Q=@!#8|'MN!$m:C!'tH$!%|[&??!yc$!%|[&=BQ=C!u`&!#:8'=D!#:8-Q!#:k-H!#;1?E!sD,S?A!sz1G!#;44Q?8Q=Df<!$5,1M!#;$4O!#;$7D!#;$$9cO1S?B!#:u4D!#:u/9eO3S?C!#:mHD!#:m-D!#:mHD!tE-!#:m-D!#:m&B!%oQ,bO2S?D!#:mK9cQ?D!#:m&D!#9='!s=$!#:m&sO4Q?C!#:m%E!#:m1E!#mKK=sO2S?E!#:x1!s7$!tC%!#>^%EO2S?FQ?E!#NB-E!#;'-?F!#;'89nO2S?GO2S?HQ1!#m9H!#;-'>x!#:{G!#:E;!#\v2!sE02Q5o!#;3$!s7%!#:nG!#T9E!,qs'?I!#:^_!#\o-8CO2Q>{O3!+Bu,<!&%V'!t5+?I!+?WdP!zR$!~l%?=Q?3!#:SF!#}`$Op+01eQ2S!#:W3U!#:W'f?p!+gt~!$+k%?A!$f27=FO!$f2=A!th%2S?JO!#}[5Sp+01RO4S?K!$f2't!$\K%=!&lZ0=!&lZ1S?L!$f2+=F!#5X/N!#5X4P!#5X7E!#5X%hO1S?M!#5X4E!#5X0iO3S?N!#5XHE!#5X-E!#5XHE!tE-!#5X-E!#5X&M!#5X,gO2S?O!#5XLhQ?O!#5X&!-qI+!s=$!#5X&tO4Q?N!#5X%F!#5X1F!#5XE?G!#5M2G!#4|+HQ?G!#5B-G!#5B/H!#5B8<}!#IGA!$eC1!ty$f!z9+Ip+01]!$eC~!$eC+!{p%S!zh$!$eC6?L!{{&@!%+Y%!{u4Rp+01Q!$e@6?4!&N+0b!{s/S?PO3S?QQ!|s%!$d~=Tp!&`W$S?R!$e%-!&vt/?JQ?QO4S?SQ:7Q?4Q?PQ?J!&xx/?SQ?K!&xxFp!%$9&A!&x~';M!u@1g!~53TO4Q?R!&x~2?!u1&!&x~@p!&~f&BO2S?U!tA'a!tA0;`!tA1!&y+6U!vL$!&y+/?!s:$!-j8,!t<$!,P`$!#J[$V!sB&!v-'!#4u$]!#4u0\!tK1!s^'!$UX-!'0'%2S?V!s;$!#^y0_!$]5E!$~WM=t!#^y2W!#^y7pQ=M!#^y/o!t20=!'xQ$=XO!$\Y/6!$\Y7!$~t$!#_''!${{0?W!sp%P!#_'8!&wN-!%#;1!#^K/^!wZ%HO2S?X!sx%L!#^K6>DQ=b!%#C$!%#]'!%#C11NQ?X!#^K1!%#M&!#^K$b!&jB%a!#^K%`!$Xi4S?Y!&u\+XQ?YQ!&uW1!%'w,!%$ITp!+F>%?!&ss,?[Q4yQ=mO4S?\Q4}Q=rO4S?]O4S?^!t|&9p!$~%8S?!y}$1ip+025!&rB524p+023!&rB'22Q=d!vN+p,1AQ=^O2S?`O2S?aQ=fQ=qQ=a!&rD+np!$$Z&lp!$kA&jp+01iQ?Zp!$x,&!&sQ$p!$Yb&dp!$[r&b!&rD$!u:@bQ!&r?-!uk:O6!w???!&r?,!zg+?aO2S?c!%'A$?dO4S?e!w#,fO4S?g!t:;!%bT&!s-'!tp%!&r3$!tp5!&r3$!st5!&r3$_!uh%!&kB%q!si6!&r#$!sf2!&r#1!&qs$!s_,O3!sZ1!#4S$`!tI%!&l'$!&qg$!sY&O2!sV-O!&qg0!&q[$?^O1!sJ%O!&x/+a!sI'!&qO&?^Q?gQ:v!&n5%!&q1'!w[$O3S?hQ?hQ?]Q?fQ2?Q:yQ?h!&nc4!{Q$!&nc'!w^$O3Q=rQ=r!&nc2?\!#4L'?eO!&pq0:{Q!&p]$?\Q?eQ!&pI4?!&pI%?iQ?iQ=mQ?d!td$zQ?i!td5=iQ=l!td+=iQ?cO3Q=PQ=P!td3=iO2S?jQ?jQ=lQ?c!s|${Q?j!&pI-!&pA$=kQ?aQ!&p,4=jQ?`Q;!${:0TO4S?k!#G>2VO4S?l!#GA5K!#GA$?GO1S?m!#GA4K!#GA/?HO3S?n!#GAHK!#GA-K!#GAHK!tE-!#GA-K!#GA&m!#GA,nO2S?o!#GAK?GQ?o!#GA&o!#Ei+GQ?o!#GA&zO4S?pQ?n!#GD%L!#GD1LO1O2S?q!$cLBVO2S?r!$6r0V!tA+>XQ>V!$6g-V!#GJ->X!#GJ'S?s!$6j5fp+01P!#=^&tQ!#G\=!&t{,Vp+01l!$x2~!$x2,!zY$O3S?ueQ?u!&t{0=P!&tZ'!&tp,=r!&tp4aO2O8Q!&te0`!s:%!&tZ/_!s:%!&tJ+?_Q?bO3efyQ=^Q=_!#:6+!|%%!{q%!xW3!xE>?rQ?sQ!w2A;9Q!&qe,!w5&!'?<$!w6~!&qh3=_!#E`0^!#HH2v!#Tv/!#G3+X!&qh8?vp+01W!&qh0=^!&qh-=^!vv~!#O`1!vv-p!#Y/&c!#O`~!#O`,^!#O`%^!&qn5=_!&qn,?VQ;<!$co%!,tR%!z7~!$aV,U!sy%!$Zp~!u?~!u?-Tp!${e$!u?}!#II$X!&p7'?Vf1O6Q=h!$0H%!%IV&O!-gF$s!s+$!&o|C!s+$!&ov$!#qxGn0112A01!%x<$!sz+xi372b0pB2137ODODODi383sfE!s9$8OD!s-%!sS$mi392Hc!s8$9!s8%!tI-!&qA;!tI:m!tC'Q7pf`O6!t9'ODQ1QQ1BQ7?O2g03MnQ7>Q!,R:07=Q!+T_$!+TO$!+QJ/!+Q;=7~Q80Q8!#[FIfwp+01Nfhfp!wn$!~[~!~[-7=!~[%7=!,M5+!$6U$!#Tf0@Q7BO4eODi3:3sfA!v[$:!s+$8i3;2R!vm%;!t-$`i3<2RG!s8$<!s>%OD!--K/yQ1hQ!-$B8O7O4ei3=2L!uY$3=i3>3LZB!s3$>i3?4SSP2pB013?i3@4SSP1!s4$@!$7q>0!td$A3VAA!sS$A!sSEB2BY!sR$B!sREC2ST!sR$C!sR+1!sR;D4FRhi!sT$D!sTEE2WM!sR$E!sREF2MU!sR$F!sREG2MI!sR$G!sR=i3H3FI'!w@$Hi3I3Hlt!s3$!s`$!-snxi3J2IH!th$J!s8$Df1fBfAf@f?fWfVfU!$gy+f4f2f0OC!z3$!$]/$D!tb-^p!thFi3K2Hp!t>$Ki3L2F!v4%L!st$!/A|$_!s+$rp!u$:!s+$[i3M1Q!sa$!#pY$vi3N2fc!s8$Ni3O2Ft!s2$Oi3P3x3!zq%Pi3Q3x!$G=$3Qi3R3x!tr%3Ri3S3x!u,%3Si3T3x!u@%3Ti3U3x!uY%3Ui3V3x!wP%3Vi3W3x!$]|$3Wi3X3x!$^7$3Xi3Y3x!$^J$3Yi3Z3x!$^]$3Zi3[3x1!tC%[i3\3x1!tC%\!u=$!wz0i3]3x1!s_%]i3^2x!ta%^i3_2!$IY%_i3`2!/7O$3`g03Ol!-`Q3!/sU~!/sU~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
