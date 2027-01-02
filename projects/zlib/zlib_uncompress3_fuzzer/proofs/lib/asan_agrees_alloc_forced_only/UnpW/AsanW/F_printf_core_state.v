(* reloc-zl14c ef4be557dfaffa1a9160f5592b4d9af7 *)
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
Ltac2 kr_t_F_printf_core_state () := KReplay.lz_vm "#$_4I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!tA:?!s<2>!tQ$!sE+=machine_state00I!v@=Z00C:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common7ctx_all!uw<4unit!th~!th<4finv!te25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!zF>Z01!s`>tC9!u^tSpec6Prelim7zlength!uM82eq00!tNu6C!vm$<P!w$%model9conv_type!uf~lim4znthK!|jC1!tSvLibA5ExecF4evtF!z}~nW4AImg5asegs!u@u3Lib6MState2MS!t-y5Frame3mkRC!#82?7Z_to_bv!|O<3add!}2@3!sD@2!yAD2!|-|8PropExec7seg_rom!w1y3Mem7mem_inv!x;~e5munch!#7\~!#7\81W!uL~e5wmono!t0y4Step8rw_cells!vX~!vX:8hi!tI&!~B~3stk!{?}8bytes_at!#:d|F_fmt_fp_lib2zb!wm~nW9F_pop_arg7va_area!t=~nW:F_syscalls7got_ssp!#5f;4list02I!yAyCells4cell00K!t1~!t1%1!vt~!vt09ssp_guard!vvB1!~\~!~\:9zb_!#DJ7!tj,3nat00C!#;i;!se%!~<zArr;u64s_!t4~!t4$4u64s!u[23Nat3mulK!v9@2!sEA!xC~anW=!#H,%zfacts?!#H-'_range!tI~!tI3<!tI,ty!#K-8or!y]4!s@%8eq_ind_r!#BD~!#BD$6v_addi!#Tw@3Sem2w0!#Ek@9bv_signedK!#WGC1!sqAD!#F^%_obligation_1K!#Nj:!ssB;bv_un!th%!#@@}D!t2'_!u3'add!#KM~e6w0_lit!x%E5alu64K!sN@5Instr5aluop01!#ZvH4sext!za~!za&8alu!zc%!t9t!#QU$StepF<sf_evtF_step!vJHinstr08K!vJItree02!sSO!wL<!#^%A:fetch_word!#\<<bool!#a^-!sF82!tPZ8is_ec!#]d?prod!#`[<!w-6!tz>!sr$!zrCDecodeC:d!s-$_any!}Sy8!yd$ast8sf_congTK!vcY>!#c8&result0!#5W84Tru!yA$!#9=9trans!sD87f_equal!#VC;7add_0_r!#Bc~!#Bc8;z!#L/$read!#M<|2waC4!ur&9micromega;ZifyClasses7rew_iff!vA<6of_nat!#Y~<mul!t2B5mkrel!wh9iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!#C^'!t7C!sIA9is_nonneg!v-<>pow_po!sND3powI!{U=!#hB<:pow!t'&I!v15:ZM!v<,!s_$!yg$!#l|-!#3b2list00K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#K~<!#q2$!t8J5!w+<8B!uN&!sH6!zY-CZ!sT$Checker_sound!#=?A1!sxA=!sx0C!z1<4find!#>2Y=ov_read_byte!#`E~!#`E97fmt_rng!#F9Izext!#JV@:bv_extract!#jK=N!#C,L6BvBase@le!vB%_to_wor!#;$}3zxb!t+}Azext!vA'!uI$!voA6!#M&z!#JO29b_add!#Kcx!#Ci/<sf_load_goa!#Xc,5Lists7ListDef6Forall!#pAv!#v\,6acc_in!#M9~F=rng_acc_litZ'!#6OD3!v1C!$'u,!sG90!#NGM6!sRHmsize!#{0v!y/0?sf_install!y7$I!#TRC4core!ufC!sO,!#TPI9bvmap_se!{p~!{p$7sf_refl!z>~pFAeff_fp!}%%intro!vME3eff!$$g|!te$;sf!{|$conv!znN5!sRG;branch_cond05!xcI6bv_ltu!#R=~!#R=,1!#6b~!#6b%!u{&pc!#JO<ltb!#MZ76!#dy$!s_<4lan!#<py7ZBridgeA!#aP'lit_!t>$!#P^;ltb_lt!u@89False!uC$!#i<~!#i<1land_M64_neg!#8@D6!sIE7!x2=opp!#J]E3!#P#75!v<$!#P$=!vy$ge!#?d~!#?d$5v_mul!#elD7mul_di!#39Hmulop!#4vv!u44m_mul!#4uMB!tb~!tb&7v_aui!~\>6shiftl!}}y4StepF!#lL6_r!#oxDconca!#jC~!#jC%7b!vB%!x$N2!{r~!{r,!#Ih~!#Ih'7!#m9%!utN:!#QY~!#QY8<states0!#c^$!{3;9add_assocC3!yt%7tactics<!#f0%_help!#W3H1!#;[;sym!#;=~geBinr64_!#;C-!t?~dge6zr_litK!#XY?!#a-/2!vcD5Psatz!#:v7!sO84!#;G=3Pol!#\3E!sp&2!u>N!#`$F6!#EES1!#EELeqb!#=m<!sC?6eqb_eq!zd83no!#jx<7eqb_neq!uLT3!#GkNs!#EG=eb!{5~dge=!tP%_zero_r!#@f=eb_le!#LPzExecF7evtF_eq!tSAgt!#6Q~!#6Q86u8_li!tG~!tG;7S_STATE".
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
  Lemma L_STATE : S_STATE.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_state ()) [] "#,]-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%^g002;Q!tV$2gS1;!tM$!tE&<O1S1=Q1:O2Q10Q11Q!tI%>O1S1?!sc%3LS1@!sD'!tq$AO1S1BO1pB1!ua$Cg003nS1Dp-0!s:%g0055S1EQ1Eg005Sp,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg007MS1Fg007mS1Gp,2Fpp,1Bp,2BS!u8-!u-m!t|Pf4OJg009dS1Hg00:?S1Ig00:[S1Jf3O2g00;9S1Kf3g00;UQ1E!sp%O2S1LO2!sG$=;S1MQ1@Q1EO1g00=Ug00?ES1N!sR%f4O2!s?$@hS1OQ1Ef3O2O3!yx+AJS1Pg00BlS1Q!xW%f8g00DTS1Rg00F4S1SfPg00GTS1TQ19g00H:S1Up,1qg00HWS1V!|12Q1;!z0&WO1!s$-2S1XO2S1Y!yK,fOfNfMQ!t$'I5S1ZQ!{R&;Q!|m%[!{Z%\!sh%]!sS%Q!sN&!s%z!|v&^O1S1_O1S1`O1S1aO1S1b!uH,S1c!uW0!s$<S1d!u4%e!u4'V!t2%2S1f!s9%f6O2f1f0fJ!sI-!u|%2Q!tW%g!sq%h!s^%i!v#-!s9&j!s9-!wF$kO2S1lfIfHfG!sB'UQ!x'$Af7O2!sP$!tV$O2fEfDfCfBfA!sP'JO2S1mf?f>f=f<OOf;!t--2!tl-2!vU'!s//!s22!s8+!vy&nO1S1o!s2%p!s,%q!vK'r!s,%sO1S1t!vh3uO2S1vf:g00ISS1wQ1:O1S1xf9g00J5S1yQ1QO1O7O4i202a3pB1120i212a2!s2$1f3Q!~m~!~m[8OJQ!~h$K_S1zQ1Qf9O2!s8%MAS1{g00Nc!u+31q!t0&2APO6S1|!tD$f9O3!s`%PWS1}Q1Q!s=2R9S1~!t1$!x|%qQ!}|0!z$%20!w:$2S21g00S]!vB&!v>m!v4&O>S22O4!th%UXS23!th$!uO$Q1X!s@'W8S24!s@&1Ag00X[S25!#5j%1!sL'ZDS26!sc$!vy,!ul$Q!ug&g00\3S27g00]cS28g00^CS29g00_fS2:!#4;'aIS2;!#6=%c;S2<Q29O1O3S2=O4!st'Q2;Q28Q29Q2:!uG,1Q!sT->O4O2!s$/Q1PQ!#6l'9Q1RQ1SfQQ!#5n/PfOfNQ1]Q1eQ1f!#5y&!}q'8!}g$LfKQ1iQ1jQ1lfJ!~D%fF!}~,f@!}r%OOf<!}pC!s5%r!|u+2?O1S2@!}1-2S2Af;Q1xf:Q!|r-f4Q!zk%;!zk$Q1{Q!zC'<!w>&!z>,<!wP/<Q21Q!xg&Q!xb%<!xb0Q!x]%<p,1AQ!xX2Q26!sT$!xS9<Q27Q!wm-<!wm$!wO6!t~0=!t~4=!s{/=!t~5=!t~7=!t~;=!t~<=!t~2=!t~7!yM0=!yM&U!yM1TfSfR!yM,Q!yM1<!yM$PfO!yM,NfMfLfK!yU7OOf@Q2Af?Q1xf>!xb00!vU/?!vU4@!uR/@!vU5@!vU7@!vU;@!vU<@!vU2@!vU9!tj0A!sg/A!tj5A!tj7A!tj;A!tj<A!tj2A!tj5!x?0A!x?&Y!x?1XfWfV!x?,U!x?1@!x?$TfS!x?,RfQ!#3C$!xG5OOfDQ2AfCQ1xfB!x?3!vA,C!u>/D!vA5D!vA7D!vA;D!vA<D!vA2D!vA7!sS'E!tV5E!tV7E!tV;E!tV<E!tV2E!tV3!wo0E!wo&]!wo1\f[fZ!wo,Y!wo1D!wo$XfW!wo,VfU!}e%!ww5OOfHQ2AfGQ1xfF!wo3!tr$G!v,5H!v,7H!v,;H!v,<H!v,2H!v,5!tA'I!tA7I!tA;I!tA<I!tA2I!tA1!wF0I!wF&a!wF1`f_f^!wF,]!wF1H!wF$\f[!wF,ZfY!|l%!wN5OOfLQ2AfKQ1xfJ!wF2!up%K!up7L!up;L!up<L!up2L!up3!t&'M!t&;M!t&<M!t&2M!t&/!vr0M!vr&e!vr1dfcfb!vr,a!vr1L!vr$`f_!vr,^f]!{o%!vz5OOfPQ2AfOQ1xfN!vr3!uY$O!uY;P!uY<P!uY2P!uY1!sd$Q!sd<Q!sd2Q!sd,!v=0Q!v=&i!v=1hfgff!v=,e!v=1P!v=$dfc!v=,bfa!zf%!vE5OOfTQ2AfSQ1xfR!v=36fS!u;<T!u;2T!u;/!sK'U!sK2U!sK'!u^0U!u^&m!u^1lfkfj!u^,i!u^1T!u^$hfg!u^,ffe!yR%!uf5OOfXQ2AfWQ1xfV!#517W!tz2X!tz'g00c[!y3'Q1Mg00eWS2Bg00f6S2CQ1B!yT/2S2DQ2C!#Y--2EO3S2Fg00fV!vj+1Q1MQ2B!sQ$Bg00h<!sA,O2S2Gg00i[g00j2S2HQ!s%7g00jQS2I!#Qb0O1S2J!s}$:!sx+2S2KO2S2LO3S2Mg00k0Q!#ZK'YO2S2NfXfT!xO&I!#X5&7O1S2OO1S2PQ2NO2Q1IQ2N!#IE&!#I3$_O1S2QO1S2R!tJ%SO!#[k$lk!t1,ZO2fYfUO3g00ncS2TQ1MQ1EfY!sr$[O1S2UO3Q!s>22Q1<O1S2VO1S2W!sF5;!sF&XO1S2YO3!sC3oO1S2ZO1S2[O3!#50$g00o=S2\!#\v$o[S2]g011DS2^g011iS2_Q11!sa&`g012QS2aQ2`Q1Jg0134S2b!s4%O2O3S2cO2S2dO2Q1:!tL$:f0Q1mO3i221bpB0122S2eQ!t?$Q1m!sM+Q2]f0Q!s`%mO3!sP%!sM'!#Y$'J!sH$O2Q2eg013gS2f!sn%O2S2g!sO+g014AS2h!s4$!sB$i!s_&S2jg014kS2k!st+6!tP'j!tI$e!t_+Q1m!t`,eQ!v0$6[S2lO6g018?S2mg018gS2n!sC%9SS2o!v+$9Q2cO3S2pO3S2qg01:>S2rQ2^Q2`!sA$!tD,q!u}%eS2sO3g01;iS2t!~k,]Q1Sfu!~h1tfsfr!~h,q!~h1\O2S2uO2S2vfpfo!~n,nfm!#3K$fi!#63$!~~,OOf`Q2Af_Q1xf^!~n'Q2aQ1>!#`r,!#Qj0!y~%wO1S2x!|}1yQ2bQ1>Q2y!y+%zg01=SS2{Q2n!s{$=Q2Y!sJ$=Q2Y!sJ%|!s?&1J!s?&!yi%Q2cO4S2}!tT$4O1S2~Q1Rg01>?S30Q1:Q!s+@g01>l!#]2$31Q1OQ1:faO2Q31O4!s5%Q1iO2S3!s9/frO2S33!sn'!s^'i!s^&S34!sP'!w[$O2S35!tI1!sY'm!sY+6!t<'mO2S37!sO3e!sO+8O4O4S39!s?&uO2S3!uU8!sa&Q1l!sb+;!s9'eO2S3<!t33g!sO+=O4S3>!s=&tO2S3?!u79k!sY+@!s8&!ue$A!sN3c!sN+BO4S3CO!vA$x!wc=!u4+j!s`+D!s9']O2S3E!t13h!sO+F!wE-t!t^$G!u49!v8,H!t&&2vO2S3I!sO3d!sO+JO!xK+Q1YO2S3K!u5>fn!s_+L!s['fO2S3M!sO3f!sO+N!y}+sO2S3O!t#9!v5,P!s8&oO2S3Q!sN3b!sN+RO4!yQ%SO4S3Tf`!#\[3!}r$2@O1S3U!#\?,3V!~V2O7Q2fQ1@Q1?O1S3W!t9$?Q2zO2S3XO2Q1MQ3Wg01?YS3YQ1QQ2AO2Q3XO3dQ2fg01@[S3Zg01A;S3[O2S3\!sZ$!s9$[S3]Q2zO1Q3[!sW%Q1@g01B[S3^g01C;S3_Q1EO2S3`O1S3aQ1OQ3`g01CgS3bQ!sD$Q2}Q2~O4O2S3c!ta&ag01DGS3d!t,&cO3dg01E8S3eQ!#pz%1F`S3fQ1DQ1R!z\=!s+%RQ!~u'3OQ3PO4S3gQ!~I,!x`&f0O2S3hQ3N!yQ,f!y}$i!su1;Q3<Q3FO4S3jQ!~2,!zY&fqO2S3kQ!z@%!|L<DQ3EQ34O4Q!{[,!#3b'!#8U-]!#L%%!#3W$Q!{,;3Q!yU&lQ3MQ3=O4Q3?Q!}w%S3mO4faQ3Vf`Q1xf_!#DW,2i231tpB0123!#:c$f0O5g01GhS3nQ!#:a0!zL$!y}4!#9UA1;!s+4p!#9Y'3!#nr$3pO!#Cr23q!#9s%3qO2O3S3rQ!#9n-!t<%2VO1S3sO1S3t!#9e&ZQ!st$2O3!sQ-oO1S3u!sI&3u!#:0+3vQ2~!yZ49!xF->Q!#6S43I!yf&AQ3B!xV-SO4!}f6;Q!}^,S3wO2S3x!}a8!}Y+3rO2S3y!}Y'Q!}T%3VO2Q3yO3dQ!}?'Q3]Q3r!}:/!|u'Q!|p+!uY$!|p%z!|p'Q3d!s^&z!su$!|f&Q!|a?!|B137!|8'!|-,!{u/!vI+h!zW&{Q!{|3!zT&x!zT6!zO'm!x`$vQ2pO3S3|Q2vg01HDS3}!t,$|!#E'+2u!#va$3~O2S40Q2vQ!sK6hQ19Q2vO2!#?}$2Q40Q2r!t0$!#CW$Q2k!sq'O6g01HbS41Q1EQ!}N'O1S42Q3~Q2ug01I?S43Q2uO1O6O6O5Q3ng01I`f^p!#tK'f\g01K^S44!sO$S45f>g01M;S46Q2M!#IT$g01MbS47Q2GO1S48g01NBS49Q1kQ47Q2KO1S4:O2S4;O3S4<g01N_S4=Q2B!tl$MQ2BO1Q47!su%O1Q2BQ2Bg01OD!s9%Q47f1!sI$f0O1!#Jt$2Bf1f0O3g01Oa!s1$2O3i241y!wG$4i251x!s1$5S4>Q2GQ48Q2f!st$8O2Q2LQ4;g01PD!t=%!t\'!$-q$1PjQ47!s%'9g01QJQ2JQ1k!sj&1kO2S4?Q2KQ4:!s~':O2OBO<S4@f3O4Q4<Q46Q2F!u;+Q2DO1S4A!s1$EO1S4BO3S4CQ!v'?4>Q2DQ4A!t3'AO2Q2EQ4B!s7'BO2O<S4Df5O4Q4Cg01QmS4E!t;&FQ1IQ1J!s^$S4GQ4E!wn&H!s?'8O2S4I!s?$!tb$J!s?'BO2S4K!s?$!x2$L!s?'!x;$Mg01RRS4!#Q3'!#}f$4O!#6M+2X!#3@%4PO2S4QQ1K!sf$OO2S4R!st'PO2!s?%g01S:S4SQ4O!s<$S4TO2!$3V$!$3p%4U!s['!si$Vg01SWS4Wg01T3S4X!s`%f1O3pB0000i262Ha!xt$6S4YQ4VQ4W!si'!t'/!sF$ZQ4NQ!u6&8O1S4[O2S4\Q!ty,[!ty'Q!tt&!sH$]!tt3^!t7&!t_&[!t_,!tY'_!tY1]!tY3`!zJ&2<g01TWS4aO1g01UCS4bQ!s3'cS4c!zl%VAS4dQ1Ef2O2S4ef1g01V_S4f!yY$O4g01W=S4g!$2<%1W[S4hg01X?S4i!s;'XjS4jQ1FQ1Fg01YIS4kg01YiS4lQ!sL&Q!sG'Q!sB$ZMS4m!sB:[1S4n!tl%[\S4o!uG$JO2S4pg01\?S4qg01\fS4r!sA$3O2S4s!ty$]IS4tO7S4uQ!t,9Q!t$$Q4sg01]iS4vQ!sk&!zD&2S4wO4Q4tO7O7S4xQ1wQ1FO1Q4xO8g01^P!s|,!}~$yg01_2f0f2Q2f!#DS$_dS4zO2S4{!#Df'`Df0f2O2Q4z!#C]$a0!uL%f1O3O4S4|i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!y+$:i2;4__x!#97$;S4}!#4>&!}`&f0!z<$f0f!uX$~!#`e%!sA$1O2S50Q1Kf1!xr$5!s7$!yk/:!s+$;S53f0Q4BfgfcO3i2<7__arith!t`$<i2=7__sat32!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@i2A5cstr!sh%Ai2B!s5$1!s5$Bi2C!s5$0!s5$Ci2D4cstr!s4$Di2E4LZB!sB%Ei2F3LU!s3%F!ub,\!u}%\Q!$:[$eQ!#Yy$45O2O8Q!$:d$4bQ1BO1S54O1S55g01aOS56Q1Qf^Q45Q2HQ2I!#h#$OQ54Q28Q1BQ1TQ1A!#^a+\!#[/$<!sq&7O3O2O3g01bTS58!sK%p,2HFf]Q!#;V$4<Q4@f4!#8J-4CQ4Df6O4!s0$FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4QQ4UQ4YQ4ZQ4\Q4^Q4_Q4`Q4}Q!wv'hfdO!wI%<!w`%!wU%!wJ%!w?%!w6%!w,%!v|%!vt%!vl%!ve3]!ve%]!ve'O4!sB+!uy,]O2S59!#5L$5!#DG-8O1O1S5:O1S5;!vF%\Q!#]J%!#Iz-^O2S5<O2S5=Q2dO2S5>Q!#_X%@!#Xc$5?Q1@Q54Q5?Q!wh%af0!wg11:g01dNS5@!wf$9g01e9S5!s1'bS5BQ1Ag01f@S5Cf0O1O4O3S5DO2S5EQ1xi2G2bsn10112500021112G00!#K|/2h!t+$!xr1_O!#yy'S5F!#aM&S5G!#aP25<!#aP&!sB&EQ5<!#=i%!uY6!s_%f0O2S5H!ud-!t}$!tw65FO3i2H1z!tO$HQ2\Q55!z{?^!u%%IQ57O3S5JO2!sW$!t[0f0!t>;S5K!tA&I1o!tA$I!ug%g01g@S5LQ5IO1S5M!x;&5?Q3hQ!v?,Q2f!t7$!v}45I!vk'N!#IG$!sL+5MO2Q5NO3eQ!xV'Q!xQ$Q!xL$Q5CQ5J!xH%g01h^S5O!tS$O6!vr&`Q5=!vh,f1O6!w^&1JO2Q43Q5<!sT$!#Gy15=O2!#er&5PQ2k!x9+6!x&9`Q5P!wxGN!#fH%!sh8>!shKg01jJS5Q!ty%!#Jl$5Rg01joS5S!s9$!#fN-5?g01l[S5T!t7&R!t7'!tP$D!we$GS5UO5S5V!ts0!s5$Q5?e!w#$nGS5WQ3^!~3$BO2S5Xg01nhS5Y!#S[$O1Q3b!sD%!~Q1_O2S5ZO2!uX,S5[Q2<Q5XO1S5\g020LS5]!$Ou&1AQ4BQ5Z!tw+1!$Dz$p,6RG_fmt!#HA&!$E9&S5^Q4{!#6q/6!#6q48!#6qX!#Iz&Q2<Q4aO1Q!#BO%Q4cQ1EQ4ef1Q!#BJ$3O2O4Q!#B3%Q4h!#@88!#Ar7!#@fApQ4qQ!#@Q'!sSBwQ!#A6+;!v@+_!#A6'!#A3+!tYWsQ4qg0227S5`!s7'wO3S5a!tlH!s[%5aQ!#D/%!x1,bO3Q4qQ!s|+5_O3!u&+O8Q4yQ4|pB2127!s+$8!s+$9!#Aa$!#AY$i2J4__x!#3y$J!x$,5!#AO%f1Q1U!#AG&cO2Q1I!~p$c!tV,!sG%!#t8%!#Ad4!s+$J!#<o$j!{C$fO4!#<sdO:g022ZQ5XQ!|\,O2S5dO6g023;S5e!sC1Q28!s7$[Q5\O3O3!#]t/a!#XA6!s+/8!#a|+iQ36O4Q!#mD43k!#X;$5fQ37Q3!#fG$5g!#aP%yO2S5h!sZ1!#b'$@O4S5i!sM&xO2S5j!t%3!#aQ5`O2S5kO2S5lO2S5m!tJ&nQ3?Q3=!#gm%5o!#b`?HO4S5pQ!#k@43A!su&qQ5mQ3F!#b\@3!sS&rQ3MQ3P!#dn'wO2S5s!sO'LQ3O!#[|%S5tO4O4fdQ3xfcQ1xfb!#b-A!s%2!sA2;Q3s!#az35u!s95v!#b5%5vO2O3S5wg023\S5xg024HS5yQ3[!#ao%!#ag'1ZQ!sq$!sW$z!sD'!#bP&3t!#b,&5S5{!#b,/!wC5!w2/5q!xD'B!#=u-f0!|V%!#AZ$|!#?z2!xd$}O2S5~O1S60O2!wd-!vt+1!#mJ4!#mM$?O1S61O1S62!v5+2S63!wK2O7S64!#br/5wO2S65!#br2xO2Q65!#br25w!#br@!vF$O4O2S66!#br-!s^$66O3dg0254S67Q1Q!tb'fbQ!#=Y%l!#=Y$68!#=-+UQ6!w,%fQ3^g026cS69Q1CO2S6:Q3bQ!s4$g027LS6;g0285S6<!xL$:Q5zf0!{@7!s+/N!~^+5sQ3L!~^/5r!~M$P!{?$6=!{b&zO2S6>!sk1!~M%HO4S6?Q!~j3!~C8a!#Cq%6@!|q%6AQ3:!x`&O4S6B!~=@6O4S6C!z1-fQ6@!#4G%!~+=O!t9&D!~+$@O4Q!#4>+l!#3d+S6E!s,%FO5fe!wb&3x!{2'~O2S6GO3S6HfdQ1xO5fcO4!{@&5!#h9%6!xr$If1g028eS6JQ6IO1O;g02:LS6K!#7e-1AQ68Q1Bg02<;S6LQ6;Q!x1-!#Fp'f0O3S6MQ!tf&!tM+O1i2K1v!tN$Kg02<cS6N!t+%Q68!yl$!yd&!#g`$68!#K`,k!#Yo$6OO2S6PQ5l!sK6!#G2%l!#h,+6PQ5S!t$$!#h,+!sq&O6Q!#h$'42Q6OQ5kQ43Q5k!#gs$f0O6Q1BQ3n!u#%S6QO6!#M'&!#W}$!$8{,b!#3{+!y%5!xp2!#JI%HO2S6R!x{-!x=%feQ63!vP$fc!$8`-!#MJ&!#;z5!#5=J!vF$5}O2S6S!#4e3S6TO4fdQ!#493!#sfK!#8y7!$d9-2!sJ4`O1S6U!#8p/6V!s3/!$jR0!s9$X!s95!$/'$>Q6!$/'$6Z!#tZ51nO1S6[O1S6\!#9N+!st$!#tZ+!#9i-!tJ$!sA&2`!s8$VO1S6]Q!$6j$6]!t;%^O4S6_!#tu55g!#3i+5i!}z,5n!#3o1!yf$VQ1;Q!$:K%6`!#3z$aO2!#?0'Q1xQ6TO4S6b!#9V5;Q!#9F+S6cO2S6d!#9I3!#9F/6ZO2S6e!#9F163O2Q6e!#9F26Z!#9F@!uv$!#9F$f!#9F-!s^$6f!#u:D6=Q!#7R'!#7A-6AQ3h!#6m'!|gH!v9&!#=F&aO2S6g!~l$!|y1S6h!||%d!||5!#uW06SQ!$9G'6^O3O3S6iQ6a!#41&i!#412!|m$!x3%Q6aQ2r!si$`!sc$Q2kQ5}!sD%!#t`$!~22!xN$!x+4!#Bt<;!|s:!s>2!s;2;Q2w!yC%j!s,%k!|_/l!|p1!s$5S6m!}&'m!{m%ng02>LS6og02?8S6p!|a&!||0l!#~X3_O1!sF-k!sF-1Q!}d%q!{M0!u;,\!t`3rQ2bQ6qQ6r!t`%sO4S6t!}O&!vt$3ZQ1:g02?jS6u!wo$aQ1iO3S6v!#C86!#507!s5%qO!v9>wO2S6x!sx9!#D&$y!sS,zO2S6{n010!s#$20000S6|!}sBnO2S6}!}s3dO2Q6}!}s4n!}sBt!}s+~!}s0nO1Q6~!#D;$@WS70!}uW!#5A16g!|#&S71!#9z'!#54%!}F$f0!}E;4!x-%Q6v!#@z%6dQ2oQ6q!s2$sO3O3!s?,6GO3!vs-101Q6|g02B?S72Q6vQ6cQ6wQ6zQ2~!yK$s!#Z@%!x+$73!s4'zO2O9O4Q3nQ6vQ3Z!#pj$f0O2S74!w&&!yb%71!yb$f0O3!tw$!sA-!ut+!#4D'c!#3#+!s[+!#?6-e!$5nE4!#G8'6>Q5f!#Rp8:!#Dz$75Q37Q36!w2%OQ1:f}O2S76!sW1!#GF$l!sJ+|O2S77!s{3!#GM5d!#GM$!t]%!xa2!uk+dO2S78!xn+9O2Q3@O!$6eC5q!$6e/!uQ+?!uQ&:!t?078!tW%H!#H2@i!sc&;Q3M!#Jm$!uh%{O2S7!$C9&5rQ5s!#Jw%O4O4fh!zA%f1Q6xQ!}l3fgQ1xff!#C;-i2L1KpB112Lf1!y%Bb!y%1S7=Q4zO3!#ao,!#4;:!s%nd!#5-<!s$?S7>!s73?!#3Q$1EQ7?!#;]%1iO2S7@O3S7AdS7BQ7A!#Gw%7@!uZ$!#zB$2CkS7C!sZ'!vF4e!vF&S7D!y^%E!}D%F!vM$!#GM$f1Q7?!#I8$!w:$!su+!z3$7?O2S7G!sV$g02DHS7H!tT$E!tT+Q7Cf0!sO&I!t#/0g02DdS7JQ7D!#<|,!s%-!v%5KO2S7Lg02EBQ7DO1S7M!th/7L!t7&N!x_%!#{x+!tX'1!uX%O!sF&Kf2f1!#`y&S7P!#{y$0!#7b%!sX$!sG$S7Q!sX$S7R!sR%Q7RQ1Kf3f!#a_'g02G2!sc%f1n20!{7'1!{8$000i2M1m!ur$Mi2N1!#L{$NS7S!tu&7P!{E$M!s+$NS7Tf0Q7J!ww0g!ww&Q!v#%UQ7?f1O3S7VQ1KQ!s6$O2g02GRS7W!#5\/i!#5\E6Q!$PC0~O2S7XQ75O4S7Y!#5i55!$:p%7ZQ37Q5f!#5i+p+01BO2S7[!sZ1;Q3<Q6D!sM/AO2S7\!t%3!#5o5h!#5oFhO2S7]!{<&^!sV%lO4O4S7_!#5r@7:!#5r75j!uZ&`!#5r0]!t&$5q!#5r?6>!sc&aQ3MQ5r!un/@O2S7b!sR&7;Q7<Q3L!#5s$S7cO4S7dflQ6xfkQ1xfj!#5b-Q!|s&JQ7^!xy$!yX$K!|u&!|m'Q1UQ7^Q4]O2S7eg02H1!s6$!#p6,?!#p64A!#p6[!#p03dQ1E!|K%f!#o~wo!tD$PO2S7gQ4qQ4s!#p1Hs!sS$!sd%S!#ql$!$29$7h!#p+^g02Ii!s-%JL!to,4OO2Q19O3S7iO2!#oK/!sG%!zj%jO3S7k!u7H7kQ4vQ4p!#p-K!#5[&IQ2P!#53$If0!ur%2S7l!sB%g02JoQ4]O!#p5$!te&mO2Q1KQ7m!#[N%!#o{-f!$h1,sO2fIO2!#ose2O6!t@$e!{3$!zm0@!zm5B!zmXp-0p-0Q!#w}<!$;0$f!s6+!s<27fO4f1!s7'!~a$!{GC!#umE!y,%r!y&$[O2S7nQ7jO3Q7iO3!x`$!yE$7?!zq+!zl,!|dm!|Y%7n!t1&g02KLS7o!sX7f3O6S7p!tV-!sN:4O6O8!zcCi2O4__p!$:\$Oi2P4__p!#4{$P!wv,1KQ1UQ1Uf0!#;O$4]!#?l%!{G,1O2f2O2f4!$A|-!#wm,O!s+$Pf0g02L0S7qQ1I!{/,tO2S7r!|'$Q7rf;fJO5!{<e!s+$L!|-&Li2Q1H!s1$Q!s7%!s+-Q!uh$L!#?f&=Q3[O3Q!#Ch9Q7F!sF$!#C19G!sc&!#Bq4I!s]/0Q7LQ!#B#-N!s^%!#At2O!s=&I!#|3$!#Ak&sQ1I!$?+$!sO'Q!sO$S7t!#Ab&tQ1If2f3!#Ab,LM!#Ab>!#Q\$!s+$5S7u!tY&7s!x%$4!s+$5S7vQ7VQ1IQ7?Q7UO2!#[D/iQ!#<-${!#<-1!#eZE!#WS0!$ly$S7w!#E\+!$m3/!s9%!$m7&7!$m7$7z!#df56[O1S7{O1S7|!#ZH+!st$2O3Q2|!$Z#$7}!$Z#6!#>e$!#Bd,!#BS$!#?Q'37!#?Q%~O4O4Q7[Q!#A#&7cO4fl!#cn6!#Y2'O2S80!#?O3!#Xv/7zO2S81!#Xv2{O2Q81!#Xv27z!#Xv@7!$cq'82!#Xv-!s^$82!$Z#K!s+/L!#F<'7bQ7;O4S83!vL-a!v@${!#Ey0CO2S84!sn1;Q3<!#D;$!#F;2!#El7i!#ElFiO2S85!#QJ%!#De'S86!#EiA5!#Ei-7Z!t-085!sq%f!#EX?7<!y,%87Q3M!#HH$!#H;45s!sK&8Q77!#GV%O4S89O4fmQ80flQ1xfk!#fT;1m!#zd$8:Q1m!#fI%8!u~-2i!#sL&!v9,J!s9'2r!sf$!#s\+!sA'!#fQ&!$>f$2LmQ1mQ1jO2S8;Q2eQ2gQ!$yh$!s{%49Q2i!#RI&j!w/&!${F-8;!s5%g02NUQ19g02O?S8<!s}&4S8=g02Ok!t5'!$zp'8=Q2s!$031j!w56!z-5!}C&84Q!xY'89O4S8>!vu7!#4H<!#hH42!#W`/3oO1S8?!#4D38@!s95A!#4W%8AO2O3S8Bg02QSQ8<!#4Y%!$ze'1ZQ!sf$!#h3+!sA0?!#hN36!#hN-1pO1S8CO2O3O4S8D!#5%%!up$!#482!s%2sO1S8EO1S8FO1S8GO1S8H!u7,IO2S8J!zQ4!#4[/8BO2S8K!#4[180O2Q8K!#4[28B!#4[@!u3$!#4[$L!#4[-!s^$8L!#4[Wl!#4[+\Q88O4S8M!yS,87Q3h!yS'!#4['DO2S8N!sn1!#4[$5O4S8OQ!#4x2!#4^7j!#4^,S8P!#4a;!|v$Q!#4a,f!~r%R!#4aA;!#4a/a!#4a0Q!sq%r!#4a@!#:h%8SQ3M!#7017`Q76!#6=%O4S8TO4fnQ8JfmQ1xfl!#4P58=!$r$%!#3R-R?Q8Jg02SiQ!%2,%2!$pP$8UO1S8VQ2aQ8V!}A'!#>]7c!zL%!#|D/S8XO1S8!|5$8VQ8!#|2$8ZO2Q3uO2S8[O2S8!$OO$!%2i&!{rA!#c-38!#}y%S8]O1S8^O1!s$5S8_O2S8`!$Pm'8a!$Pm28[Q8I!wS$8aQ!$X?$8`!#7F-8[!#6I%8J!xo%S8bg02TIS8cQ8IQ8[!#5w-bQ8`!#6g,\!s5&!#mY$8JQ2oQ1>!#6q$V;Q1>Q8VQ2`Q8ZQ1T!%6''5O3O3S8dg02VcQ8JQ8Z!t2/dQ8`Q1:e!#7/1k!y[6!|Z3!#7/&S8eQ8NQ!{&'!yT;!#7/3!xr5!w^-8!$%|,S8f!wS5g!#6p&g!x}%hg02XM!#wz5!sc$2O3!uo$S8i!#D55!u7%!s2&!~P-!~#+!x4$!}b%!u[,S8jfn!#D/5!#6U+O2S8k!|S4!#6R0hO2S8l!#6R2JO2Q8l!#6R3h!#6RAi!#6R'm!#6R/hO1Q8m!#6RV5q!#6R+[Q7`O4S8n!xv-S!xv/o!#6U+EO2S8p!sw1!#6U$;O4S8qQ!#6r2!#6U7k!#6U/rQ3h!#5=%!#6,@88!#6,-87!t%1!#72&kO2S8sO2S8tO2Q6D!#6=@6!tS&uQ3M!#Dq$!y=+7ZQ7X!y5+S8vO4S8wfoQ8kfnQ1xfm!#6@6dQ8`!#6@'!}10!yn$!yO4Q!$4UY!s>D2Q2Q!|l3!#NJ,S8y!sD1O1S8z!s95{!}G'{!}G%|!#Nj/!}H0z!#@t/!sA0y!$4B28xO1S8}Q!$4B$8}!t'%~O4S90!~%W!#8i5!#4712Q!#8O991O2S92O2S93!~l4!~i6!~l%GO1S94!sm+2S95!~qB|O2S96!~q3kO2Q96!~q4|!~qA!vC$!~q$97!~q0|O1Q97!~q9!z{$95!z{=!#Kg$8`!$3=+8~O3O3S98Q92!#Kr%9!$@H3!#;S$!%t%,7{!vy'9O1S9:!#L<08_Q!s9&2r!t;$`!t5$Q2k!sA+!#L<1Y9S9;Q92!%A5$9<Q!#>R,92!#=P'9=!#=P291Q2iO!xI$>Q!sE8!#Mn%9=!#=o%9!s4$>Q8cQ1JQ91!#<C$!uf1!yB%?!t%+@Q2k!t9+!#<q&9@!ti$!#=}&9<!s5&!w&%!uB%3S9Ag02ZaS9B!uU'!sg,A!s9$!#=Z3l!|#1oQ!#76'!#6}-8rQ93!#6T%S9C!{7&vO4!xq7!#Mc\12Q6jO1S9DO1S9E!|j5F!s95G!#3X%9G!~S$9Hg02\KS9I!%IU51ZQ!si$!#3]8!t?$!#[T$O4S9J!#[Q;!#:z193!#P{'pQ!v;2!#>74!~D1K!|M4!~D09HO2S9L!~D295O2Q9L!~D39H!~DBJ!~D+M!~D/!s^$9M!#>7Wf!#>7'84Q7ZO4S9N!v;-u!#Mc6FO2S9!%E@1;Q3<!#=$$!#>N2!#>17l!#>1,Q93!#=-%S9P!#M8A`!#>1/S!#>18lO2S9QO2S9RO2Q7:!#>1@X!#>1$9!#MH$;O4!|D,7aQ7b!#?r'S9TO4fpQ9KfoQ1xfn!#615!}\$!#MH/Q9;Q8t!#3'%UQ!#L,4UQ9QQ!#9k$VO2S9W!#4o+X!#KA3sQ9?!#3l$YQ!sE91!sE%Z!sE$!#4r$ZO2Q9YQ8cQ91Q8s!#4r68tO2!t%+[Q2k!t9+!#4-'[Q9Z!#4o,U!s5&!#8s%!uX$3S9\Q9B!uf'!sb,\Q9Z!#4j5m!wY6!z=2!}R,9OQ!y5'!wO;!#4gZ2Q!#4_$]!#4L4!#>b3S9_!#4_&_!#4_$`Q!#4Z;^!$NU;!t:$!#4Z+a!#4Z;!v-2!{W%9WO2!v6=!#@05!#@3$FO1S9bO1S9!&:B+2S9d!{64!#4r0`O2S9!$My29KO2Q9!$My39`!#4rAa!#4r'!$My/!s^$9f!#4rWr!#4r+NQ7a!$?$-9S!#4o6GO2S9g!sq1!#K}$`!vo%!s@0!#4o7m!#4o1!#3l$!#4lAZ!#4l/u!#4l8mO2S9h!t'$75!#4i@b!#4i%iQ3M!#6{187Q7\!#6U%O4O4fqQ9dfpQ1xfo!#Cq;9R!}|$Q9W!#4q%g02]7fnQ9QfkfbfgO!%$E$5!$|'%nQ44Q1UQ9VQ1VQ2OO1S9jO2O1!%1K>fkO2Q!%18&Q!%-%3Q9h!#5d%kO2S9lQ2_Q2`!#JH+1;!s%3!$Yp19mO1S9n!#Ji%9n!}[%oO2S9pO2S9q!w:$!$~J6p!%-k/!$~I:!w{/!%,~,!w~%r!y,%!#7i+s!#E;3kQ9p!#E;$sg02_6S9t!uj%Q9j!%k+&!u~&!#Y<22!uq12Q8]O1S9!$n^3!u~%vO2!t?'j!w2$!#zj$!#c/-nO2S9wQ9vO2S9x!#{&%!v75qQ!%/?G!v8;!t4$yO2S9z!#9W${!#|,&Q7H!yd,!#4g'U!u,$w!xu$!u2$S9|O2S9}!tR/!zH&f0!tr+!sd,!uU'!xc$~!uU$O2S:!xL-S:!%CN$12Ig02_YS:2Q2B!tZ/9}O3!tg29xO2S:3O3!$f`'!s-':2!{+$BQ55!#}p%:4!sc'O2S:5Q:5Q9}Q:!$G-$:Q:!$&?%Q:5O2!se$!$f@&42Q9|Q9xQ!$GW%:!sO&42!$1G1EO4S:6!$1J2GO4S:7!$9<i!$92-!$0RK!$6Y&9!#:~$!s3&!z@$g02`6S:8!sQ4!$vD$:9!$7%'!$6PC!|4'1Uf0!y?,!s5&!su$!$5~4yO2S::O!%@L$!$6#`8O8Q2fQ2B!yi+2O8!#5B/9r!#5;%S:;!%4o$MQ55Q:;!yk+:!y^+O4!}T%!%8U19y!%8@$:<!%8@-5K!|w<o!#4+%2S:=!{E'!#4-%5LQ9yO1S:>!#5U+3hQ!sN+!%85&9{!#=+$!%7r':>O2Q9{!%7r>:<!u9&5O!t3$O6Q:1f0O6!$0c$Q9|!s3-!#EO19lO2!#5g%S:?Q2k!#5w'!%7Y9oQ:?!#4:]l!vA,@!%7{;oQ9q!t2F!sh%!#ko$9l!#Xt+9oO3S:AO3S:BQ5S!sB$`!s<$!uK+!%7z$oQ:B!$yr,O5S:CQ!tf/!s5$!%7n$Q5W!%,^1!%7Y'!y_/S:DQ5\Q!%79&Q!#p+=5:!#9&3:EO1S:F!s\?!s%3!#:>-;Q2Z!#:&6!s$5S:GQ9x!%8u8imgQ!%8e$!#55$!#4}w!$=K8!$E[`!#4|%:FO2S:HQ4qQ!#5$,!#6>D:9Q!%6I0:H!sx'GO2!%6QMQ1EQ!$E0&Q:F!$E%$9vO2S:IO!%69&:I!w<'!#>e$:F!t5%!$E>4::fO!$E4g:Q5dO6Q!%5g9!zw$!%5g3p!#Fy6!s+-7:!#Is'9OQ8SO4S:J!$S557\!#GR$:!#6<01UQ9~!#EF$:LO2S:M!#Mo+!#JM'IO2S:!#~{7aO4S:O!sP,HO2S:P!tJ3!#J]5oO2S:QO2S:R!#Jc-;O4O4S:S!#o_A7O4S:T!#Ji+9i!t209~O2O2Q8!%qb@7[!v0&UQ3M!#Kb$!#M&'8uQ84!#KE%S:VO4S:WO4fsQ9dfrQ1xfq!#SyA!~}2!#Sy1;!s>39m!~y/!${a4:Y!s95Z!#T5%:Z!#>{$[Q5xQ!%67-!#T8-!sg$!sM$\!sD7!$|,&9oO5S:]!#T;;!yq/!y`+5|!#<I%^!yR,:NQ!x4'!vX&1!#TC1;Q!#T3/:_!vw2O7S:`!#T6/:[O2S:a!#T62dO2Q:a!#T62:[!#T6@!u[$O4O2S:b!#T6-!s^$:bO3dQ!%5L0q!#;/%:MQ!#:y$c!%5L-:^!vC$fQ!%5<,!%0#/:\!%52C75!~%,gQ8uO4S:d!w6-U!}p3!#C_'pO2S:e!#^:%!}w6JO2S:f!tA1!#c7$!|X$gQ:!#zEF!t4$!#TG$!}g'!|q%S:i!}gBSO4S:j!}g,!#441:e!u,%`!}g@84!}g&k!}g$aO4Q!#3r'9SQ8N!#3F'lO4S:mO4S:nO5ft!#@1&!$sU$S:ofs!%5_$r!%5_3:`O2S:pf1Q6JQ:pO1O;Q!%5U3:cQ1BQ!%5P1:\Q6MQ!t?&!t1+O!$Pa$KQ!%59':cQ!#NG+!#sJ%:c!xC,:L!#OY$:qO2S:rQ:0!sK6!#Dj$:M!#Im%O2Q:rQ5SQ:M!#BH&Q2k!sq'!%591:q!#8D%!#rP$!sf%S:sg02`]!|%$sQ:qQ9t!#8h$Q9jO3O4!%5b'!%5V+fn!s{$!$fg,q!#3<9!{+16R!#3+'fQ!yQ':mO4ftQ:_!vW$fr!#ZB,!%5J6!#;]6!#4K7!vQ$fnO2S:t!|$+S:u!#4P&S:v!#4S,!#443!$#uB!#831!s84!$7J&S:w!#7h4!$O14:!$O1&:!$O1$:!$O10!#do-:xO!$AV:!t:$!$#E/1cO1S:{!#[Z%:!$$J$:|O4S:!$OW0!v+%!vt0!#<V<1Ufn!&w\+O2S:~!#<e/:VO4S;0O4S;1!#8P5!#8S$bO1S;!%G'-;3!#8X3!#8U0zO2S;4!#8U1:_O2Q;4!#8U3!$OsA:!$Os';5!#8U/zO1Q;5!#eeJ!#7N<!#QJ$!z6';6!{Z/!sh0!#5t03h!#5d,:lO4!|+$;3!|+5!#cH0:t!#NE+:|O3O3S;7Q:~!#3J%;7!#3J3t!$$;%!x2&Q:~Q2r!sn$`!sh$Q2k!xT0!%4[5pQ!xN$!x#4Q2!&3YR!s>-6!'$q$;8!|34;9!s95:!|F&;:!{A$;;!|F1!&3],!sd$!#nR,!sA/8!|F43!$Jv$!s4,!t,%<O4S;=!#A]5!#3_$!s2&OQ!#G2BQ:Q!t#-2S;>!#G43!yA%!|T%?!#A~7!|L,S;@O2S;A!|OA;;O2S;B!|O2;3O2Q;B!|O3;;!|OA!u|$!|O%C!|O/!s^$;C!|OE!{y%!vP&!#?p-{!#?G+!|=D!#4D1o!#4D/;D!#?B/:lO4S;E!|_%A!|_DR!|_,;<!|_%FQ;>!|_'F!|_4RO!'+q/Q;>!|_$RQ2`!sh$Q2k!xe1!|`9?fsQ!x84!#K4<;!s872!}/4!|{:1a!|]1G!s3/HO1!s$AS;I!}5'I!|-%JQ6oQ!%>:'!#:U-!st$!}5,1ZQ1W!$Tj-!tI$!sF&!%>2/!t|/b!tN3KQ!%>2$;K!tN%LO4S;M!}V&!vi$!%9&%u!wi$~Q1lO3S;N!%S-+1!#[84;Q8EO1S;OO1S;PO1S;!$>?'S;RO2S;S!%=F1;T!}0BJO2S;U!}03AO2Q;U!}04J!}0BM!}0+V!}00JO1Q;VO3dQ!%=A=!},<!#4W:h!{;/!#Iy3!#4T%!|d$f0!|c;!%=Q&;N!#Ha%;A!%=Q+;L!%=Q,;A!%=Q6;TQ72Q;NQ;@Q3wQ;R!%=L%;L!#mD%3wO2!s1&;R!%=I+;NQ3ZQ!%=?1;D!xt$!%=?>fq!#;a/!sU+!#Fr-t!#}7D7`!#O?':fQ:KO!%=968p!#LL$;W!#>}/r!#O77MO2S;X!si1;Q3<Q9S!sM/LO2S;Y!xHB!#OD%s!#4e0!#9~-aO!#}qC9iO!%-?68N!uK&Z!#7I2r!#7I0[O2Q87O!#Oe>9!%^N%;\Q3MQ8u!u_/KO2S;]!sR&:UQ9gQ7ZO!#~9&wQ!%=E&3xQ!}k3fvQ1xfu!#K6-i2R2K!':u$R!%=F9fp!y04S;^!%7?$4?Q!#qU%k!$g9&lO2S;_O3S;`dS;aQ;`!$vN%;!~%$!t0%!%;33fs!'@b,;b!vH%cf0O2S;d!%;,01k!%;,6!vu$1kO2S;e!tj%!#{I$;c!tD/f0!sJ&f!%;$/Q;bg02a9S;g!s1%bjS;hQ;b!#w+/K!%%M4M!%1<\8Q4ag02dOS;ig02e;S;j!%-T$edS;k!s1%f!v{%!v8,lg02fnS;m!sj$!#t>&S;nO3Q!s;&IO2S;oO3g02gWS;pO2S;q!t>%Q!s/9!#jZ$O3!s$%S;r!#jeLg02hCS;s!#j_UsQ:8!%2=&UO2S;t!#j_&!sudWO2S;u!sulYO2S;v!%4cJ!s^,[O2S;!&?y+O7O7S;x!#n5`p!%4H5!y6-yO3S;z!tyH;zQ4vQ7i!#n&O!&rW'0Q!&s/00Q!&rw00Q!&rg,0Q!&rW+S;{!&9h,Uf1!u5/|O2Q1KQ;|Q4]O!#n]3f~fT!#n\g!tU$}!#3K-;b!~w&~!#3C%SQ7Tf0Q1Ufu!to-<0Q1kf1O3S<1Q1KQ!s6$O2Q!%CL1x!#;oD8S!%CL0p+01NO2S<2Q;W!#;|7:!#9W%<3!#;|/v!#;|7QO2S<!$|`6:k!sM/PO2S<!t84!#;|8w!#;|;9S!#;|D;Z!#;|7:P!uK&!&b%2fv!#9l-O2Q9i!#;y?:f!so&7Q3MQ:U!u\/OO2S<8!sR&;\Q;]Q8u!#;y'{Q3xfzQ1xfy!#;`-!#8I/N!#8I4PO!%:pYQ!#8L&Q;iQ;j!}A$nQ;k!s/$lQ;oO3O3Q;pO2S<9!sP&!s/9!#7^1<:!%;e2!s+47f!%;U-!s2GS<;!%;ze!&4W%6O2S<<Q;y!%;o-1k!%;oK!#7pV<<Q:8Q!#9S`!sj&u!sjf!#9=H!sS&!#920!%=U+pO8S<=!&6,GO!%=#-f0!|c,!#4g$!#7V'1!#7v11!#7v11!#7v-1!#7v,f3!$:e%<>!%=Y4f0Q7qp+01Bf;fW!&6Cg!#8N$R!s+$Q!s2-!s8+012R!#8#%;^!%;Q$!#E]:;d!%<N-!#E11;e!sc%!#Dv4;f!s]/0Q;bQ!#9D,;~!s^&uQ7vQ<1Q1IQ1kQ<0!&MD-2^!$F'/!%9_$!s/$O2O3S<?O2S<@O!'-M0TQ19!sH$S<A!$De'<B!$De&!'-S2!sf$!sP,!$E421J!sH$O2Q<!&b3$:Q<AO!$eD,2i!sG&S<C!%2O%!s6$!$TY&<C!t+$!'-60!tC+e!uZ$lO6!&j2&^!#\L+<?!#4_$DQ!',r'!s9$!t$+DQ<A!$U[5y!#8J6!s+-8u!#<C'<8Q;\!#<6-<!$rS/fwO2S<E!#<$5RO2S<F!t'1;Q3<!#:`$<!%+&A!#;s&x!#;s<i!#9n$S<G!#;v?WO4S<H!#;y+!#>50Q1Ufw!#;h1:K!#;h?;]!#;h%IQ3M!#>F$!#>949g!sK&JQ;Y!#=o%S<!t#$f|Q;Sf{Q1xfz!#s:b!s%$99O1O1S<LO!#_K2<M!s95N!#_^%<N!|0%O!#s5;!sd$!#_^,J!sA-L!sA&<?O4S<P!#iM/!wW5!wF8<AO2S<Q!w5-!v>%S<Rf!&qp'!#i&-!#_1+<SO2S<T!vc2!#^x1<OO2S<!#^x3SO2Q<!#^x3<O!#^x@!uY$O4O2S<!#^x/!s^$<V!$Y:V9!#F8+<5Q<J!|s0I!|s0xO2S<W!|s6!u~$!#Zs6;WO4Q!}53!|s;y!|s<!wb%O4S<Y!|s@\O4S<Z!xS-7Q3hQ:U!|WAY!|2&[Q3M!~u2<6Q;X!~B&S<\!|F$}Q<Tf|Q1xf{!#kB5<DQ<A!$~56yQ!yg$!yE4!#j7B!}02!sD4!%M8&S<!$cJ3!s$3S<^!}+'^!}+%_Q6og02hgS<`!#|}5<]!}10!}L/2!#}[,6qQ8C!#i>%!%?c$S<aO4S<b!}G&!up$!&$J&iYS<cQ19Q<EQ<AO3S<!&2+6!s+,!'rQ2<eO2S<f!sZ4!}T%PO1S<g!sS,hO2S<i!#id1<j!}jB_O2S<k!}j2<TO2Q<k!}j4_!}jBb!}j+l!}j0_O1Q<l!#id;!{R5!{A2<Q!{A-!z['f0!zZ;!#i9&<d!#hx%<T!#i9+<a!#i9,<T!#i96<jQ72Q<dQ<SQ<eQ<h!#i9%<!%:i$EQ<e!#i9'<h!#i9+<dQ!#i9-!xj&W!xj$!#i90!sA%!#3r$z!#?^%!#i+3}!#5%D:U!#5%+XQ<7!#T-7<!sH%S<m!#5:/{O2S<n!#5:5VO2S<o!sl1;Q3<Q<6!sM/UO2S<!$u^A!#5G&|!#5G;;!#g%%!#5D><3!#T17;!$u+%<qQ<QQ;W!#5R?<8!sS&rQ3M!#8K$!u@+TO2S<!&SA&<IQ<5Q:k!te%O4p+01AQ!#hk&<fQ!|r3p+01@Q1xf~!#hn0S2K!$Z>$S!#hn'!xe/y!xe&S<t!%~{-7!vI$!%|{$|!#gI%!#=O$uO3S<vdS<wQ<v!#J2%<u!#IS'g02jFS<x!#hn-f|!#G+$yf0O2S<z!%|e1|!#JS,!s_+!y%%|O2S<{!#h^-<y!#Jf+<xf0!sJ&|!#h^/f|Q;gf|Q;hf|!#W-/T!#W-4V!#hQ[!#ffNQ!#c>E!&}NC!#bNQS<}!tu${Q1HQ!&{,%!#aN5S<~f!yT$Hf]!#aTk=!xA/f|!wl%=1!&$=7<x!&$=%=!&~b$!z6%f2f1O3S=!#R}&=4!s>&1f0O3S=5!sd,!&$I$=6!&$I$=7!$fE%=!'2+%f3f2O3S=8!%ek'jc!%ekCM!s+$NS=9!t}&=4!&$E/=:f0f~Q7|!tt%;!t9&~Q7|O3S=<!#cY1p+01B!#6GD;\!#c\4WO2S==Q<m!#6T8F!#3W$=>!#5J-p!%|g%=?!#6W5ZO2S=@!so1!#6W$[!sM/YO2S=A!t>3!#6W7p!&$n$!#6Z9<6!#6ZE!&6p8<!$HV%=BQ<QQ<3!#6Z@!#7/%=CQ3MQ<I!uC/XO2S=D!sR&<rQ<sQ<!'?@%O4S=Ep+01EQ<fp+01DQ1xp+01C!#cU;W!#3M4Y!#cU^!#3P,!#aea!#^7$!%v@%|!#aO4!#^4R!#n=%7|O3Q!#]7?Kf;f`!#]7mS!s+$Q!s2-!s8+012S!~['t!#[r$!#:'9Q<z!#]70!#9b0{!#]7-!#9O/|!#]7/f|Q!#4~,=!#ES$!#4t2=2!s=$g02kCS=FQ=3!+Hx'=GQ=FQ=5O!#<o&=6!sR$S=H!#4Y&H!sH$8!sY'g02k\!%s?K=I!#4R&G!%s?/=JQ=;!t#$<O1!#M2-!#4<$!{\+i!{\8!$8ON2!sD4!#Jl&!${x-S=K!#Jy0!s$5S=L!#MH%=LO2O3S=MQ6oQ!#MC7!st$!#WN89u!#MC/1!$k&7!&O52=N!#Mi%=!#Xq$=OO4S=!#X2&!vL'!#IJ%cQ19Q=?!%D:$=QQ!&N<5;Q!#M-,=RO2S=!$7l2=T!#3w9!#M4/=MO2S=!#Wx2<iO2Q=!#Wx3=M!#M4@=!#Wx'=!#Wx/!s^$=!$7rB!s+5<J!#:Q'=DQ<r!#:D-=C!#:32AO2S=!#Wx6[O2S=!#Wx6<qO4Q!#:M2!#9~=B!#9~<3!#9~Em!#9~-=>Q<QQ<!$33@<!%s\%=YQ3M!#<2$!#;}4<5!sK&ZQ<p!#;X'!#IM$F!#B]$E!xt&D!#PW<!z3'2^!#PI+i!#Pb+=O!#Pb-i!#Pb6=TQ72Q=QQ<hQ6wQ=!$:u&=OQ!&Q8'=!$:m,=QQ!#PZ4=W!{]$!#PZ;!{2$O2!sK,!#A?1F!ylF7!yl,XQ=>!#A28o!vs&[!y}3DO2S=\!y}6^O2S=]!so1!y}$=Z!sM/]O2S=^!t>3!z2<E!z2=[!z2E=B!#A28!$=<%=_!zC$!&Ax@==!sS&`!zC$!&Ax/\O2S=!&l$&=C!}]$I!z?/IQ!&Pr,!#4R2p+01H!zY&G!#Pi0T2K!#9a$T!#Pi6!}C+mO3S=b!#Pl-1J!#Pl'1JQ2iO3S=cdS=dQ=c!#=\%2i!#<},!#P\/!w7&O2S=e!#JU$f!$:?1J!#P_6!x}$1JO2S=g!#P_-=eQ!#P_0!sJ%h!#P_/!}V%;g!s-&h!s-%!#DA-\!#DA4^!#PhX<}Q!#NP&Pfe!#NPli!v2-!u6%!u`%j!v+%=9Q=:!tE%G!'Ms%S=k!wl%!s;'O3S=l!#LH5J!~/Fm!#LH4_O2S=mQ=[!~<8=!&{F%=n!~<3HO!$1%6bO2S=!#[v6=Y!sM/aO2S=!#[vHp!$z/$!~9:=!#[yE=_!~98=!'09%=qQ<Q!~^$!~9?!#LE&rQ3MQ=C!uC/`O2S=!#[y&=`Q=a!~Z$!s$%S=tp+01MQ6!x^$L!}{&K!#LE;_!{&5a!#LE^!$/w,!#LEhp!#L=i1J!#L=BSf;fh!#L=mT!s+$Q!s2-!s8+01!$+S$3ZQ=b!#Jy$!#5_:=f!$&N1!#5@-=g!#L=-!#5,-=h!#L=/!~[%!~n-=j!tE&IQ=JQ=kQ=FQ=l!#JQ4JQ!yh'=S!yh8!#piK!#{34!s++!$e['S=!%GS7!s$/S=!'7C&=!%?}$=w!#pn$l=!#JN&W!#JN,u!#JN;17!#JN220O1S=x!#J0&x!t,%yO4S=z!#J0&!v'&!#pv&loS={Q19Q1f!#;;%|Q1!&rE7!#pH$O!uA1}O2S=~!#J?1>0!}q:!#J?0wO2S>!&?[2=SO2Q>!&?[3=!'6hA!uV$O4O2S>2!#J?/wO1Q>2!#J?T!%UJ+=sQ=`!#J?/r!#8&2I!#8&7cO2S>3!t'1!#8&$_O4Q!#8D2!#7u=J!#7u<B!#7uE[!#J</nQ<QQ=>!#7d@a!#7d$>4Q3M!#:%$!#9t4=D!sK&5Q=^!#9O'!#B{$N!}g%M!xq&L!#J<;!z:+!#J<,=S!#J<,y!#J<,=S!#J<6>0Q72Q=|Q=RQ1uQ=}!#J<&y!#C?&u!#sx'=}!#JD,|Q!#JD-=|f0O3S>6Q3ZQ>6!#>l2N!yJE=>!yJ+>3Q=n!#>_8!$0_%>7!y[3L!y[8fO2!si1!yX$>5!sJ/e!sJ3!yb>M!yb=Y!ybF!#cx8=^!uK&8!ys$_!ysA!'I8%>9!ys$`!u@/dO2S>!vn+r!}2$C!yo/QQ!#Il&1vQ!#4#2p+01P!z1&O!#Il0U2K5pB112U!#Il'=|!#Gx'!s4%!#O|&f0!#Gm+2f0g02m\S>;!'q~%1Z!$l|$2S><!#IX&fO2S>=O2S>>g02n!s8$1S>?!#:K'>>!#tV/K!#tV+KQ>=O3S>@dS>AQ>@!#</%>=!#;P+>;Q><f0O2S>B!#t41K!#<9,!sM$!&mS$>C!#nr7>;!#nr%>D!sF&I!&p1/>E!&UV$!&p1+>;!#nf%>!&s=$S>G!#a3%>GQ1I!&p11oe!#n`J!th&>E!#n]-f0!#^29!s%~!s%B:EO1!s$~1O1S>HQ7Kf1O3S>IQ1IQ!s6$O2g030E!#40/R!#40E[!#Kv4gO2Q>!$$k8=o!sR-!#47+PO2S>J!#4:5j!#4:8!sJ0i!#4:MQ!#4:0S>K!#4=,>5!#4=D>8!#4=8!#W'$Q<QQ=!#W$@>!'U$$Q3MQ=!#V}/h!u=+>9Q>:Q=`!#44&S>Lp+01UQ1vp+01T!#3v%S!#3v+S>!+]q%!vR$!+L;/!v@$!t-$!wa$!+LD'Q>JQ<AQ92p+01d!+L3'p+01cp+01bp+01aQ>Kp+01_p+01^p+01]p+01\p+01[Q1mp+01Yp+01Xp+01Wp+01VOOp!t{CNQ2fQ1DQ>!%~2%!s1$Q>NO3ep+01K!tg%O2O!#Ko$U!#J3,!s22012U!#6[+!#IN&!#6[3!#IM'2f0Q>>Q!#5~0!s]$!#5a;B!#p%1!#5W/C!#oJ7>D!s=%5!#o@&>OQ4~!sC'!&e:$S>P!#5-&P!&~w$!&cU,31j!#o<J!#5-&O!#o9-Q>IQ1KQ7KQ>HO2S>Q!#W35!~;$!yp'=~!ws:!#RY1g!#RY4i!#RY[!&p;3!$Zk$!#R`_!#wy%KO2!$ZX+>H!#x/4!&mq92O6!#S0AOp-0Q>Qf1!#Rt,!#Rn$f;!#\sh!{B'!{Z?n0112201!#Eg$f0!%g$%!sP%2O!sx%!#SSA!sj:T!sj0!#yVA!sj:S!sj'ODi2V3sf!uS%V!s+$!$XbA!sy:R!sy,ODQ9zg032JS>Rfn!z_0F!z_5HO!$4$~!$4$s!zr%5;!'#0,!$oXF!$4,0!+%+$!#ZW-f0fy!%^3i2O!#Kr/fpQ:`O4eODi2W3sf!se%W!s+$Vi2X3RD!tD%X!yj&V!s-,!s85!s-$!&tj'!&t|8!y9:!sJ%!y9$!%j?%5~O2Q>RQ5}Q!+/90`!yK07!yK59O!+/9bkfgO!+/9o`O2Q1Kf`!+/9+!wP4aQ64!wP$!sb$!wI+Y2RG!s2$Yi2Z2R!sD%Z!wD,i2[2TY!s2$[i2\2T!|{%\!t&0Z!#?H$fr!+dZ0q!+d2$!+dZ&!&J''!$D8$YO2O2fmfl!+dT+!+dN7!+pN$OOf]Q2Af\Q1xf[!#9{-ei2]2L!#55$]i2^3LZ!vP%^i2_4SSP!#U:$_i2`4SSP!%TQ$`!#<2$!#<0'10121!#<0,Qi2a3VAA!s3$a!sSEb2BY!s2$b!sREc2ST!s2$c!sR+1!sR;d4FRhi!s4$d!sTEe2W!#LA$e!sREf2M!#9#$f!sREg2MI!s2$g!sR=i2h3FI'!w@$hi2i2HK!sY$ii2j2C!ug%ji2k3Hk!#Ah$ki2l2F!s~%li2m2_!'$7$mi2n2t!+L;$ni2o2!sV&oi2p1!~D%p!s+$Mi2q2fc!s2$qi2r2F!+Xb$ri2s3x3!xW%si2t3x3!uA%ti2u3x!#5q%ui2v3x28!s3$vi2w3x27!s3$wi2x3x26!s3$xi2y3x25!s3$yi2z3x!#B>%zi2{3x2!tl%{i2|3x2!z&%|i2}3x2!tP%}i2~3x2!tP%~i303x1!tP$30i313x1!tP$31i323x1!t%$32i333x1!t%$33i343x1!st$34i352x!tv$35i362x!tu$36i372x!tt$37i382!+B;$38g034C!,Hx3!,W:~!,W:~OSeo").
Qed.
End PrintfCore.
End CANSEC1.
