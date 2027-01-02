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
Ltac2 kr_t_F_printf_core_exit () := KReplay.lz_vm "#$H5I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW5AsanWDF_printf_core_common7ctx_all!tg=uni!tg~!tg<4finvC9!tDr3Lib4Step8rw_cells!uO~W4AImg5asegsC56Stdlib6ZArith6BinInt1Z3add!{u>Z03!wA~!wA98lo!v:%K!zlA2I!wew5Cells4cell00K!t0~!t0$5!uZ<3nat!#3m-!sE71!v@B1!u6~!u6%1!|1x2FP4frm!~T~!~T:3Fok!#4915Logic3and00!|T<2le!|S@!vEu6C!u#$5FmtFp7INT_MAX!wSx3Mem7mem_!#5gz5Frame5munch!x`~!x`91W!uJ~5wmono!#6?~!#6?8hi!#9S%!uQ}3stk!z,|8bytes_at!|E{<F_fmt_fp_lib2zb!wi~W9F_pop_arg7va_area!t<~W:F_syscalls7got_sspC!#G7?7Z_to_bv!tc~!tc/9ssp_guard!xJt4LibA5ExecF4evtF!#Db~!#Db8POST!{{x6MState2MS!~1~3mkR!#:d?!#?t<!#KE&2!}g{8PropExec7seg_rom!xK~!xK99zb_length!#>_72eq!#Mu=3nat00C!v]<!t#%!#6NxArr;u64s_!t3~3Arr4u64s!uY23Nat3mul!yO,5Lists7ListDef6Forall02!#Of<prod00!#33~6acc_inK!tQA1!tQzStepF=rng_acc_litZ'!#Nk<subK!z<;!#Us<4bool!#XD-!sF81C4!tE&9micromega;ZifyClasses7rew_iff!tl<6of_nat!u4=mul!t2B5mkrelC!uY77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3A6mkapp2!so+5!sn$8PeanoNa!zr+!t7C!sIA9is_nonneg!v-<>pow_po!sND2l!vr>pow!#4>74True!#Kx=:pow!tG&I!vM5:ZM!vX,!s_$!{W$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!vZ8!st13Op2!wG8!sp24!sIE!#VT=unit!uuH5!t5E3!wK<8B!sm&!sH6!zX-CZ!sT$Checker_sound!sXA=!sX0C!z0<4f!xs$!#:R@!#6n,!sG90!#9$~<sf_evtF_stepK!#iiC1!#I{@D!#I{%_obligation_1K!#i4?5Instr5instr06!sRHmsize04K!#j4G4tree02!sSO1!#EvC1!#kX:?!s<2>!t,$!sE+:fetch_word!#<4A2!t0Z8is_ecallI!w<M0!#mvADecodeC:d!s-$_any!#D'w8!zO$ast?sf_install_load!z2A6bv_add!#p2H4sext!svA:bv_extract!#L4=N!xrM6BvBase@le_!#W6$to!xp&!xPX>machine_result01!xXA3Sem4core00K!sOJ1!vjI9bvmap_setI!u@Y=!u@'state!#5>u!yl4load8_direct!t<~ast=sf_addr_ztobv!#E`78eq_trans!zNA;bv_unsigned!#Ru~pExec9b_add!|3$!v=w4StepD!uD'_!#8|&!}u$!#Hz6f_equa!#I?86eq!#I>6!#Ep'9add_assoc!xX~ast6!xX$1!t3~ast7sf_refl!#>I~Aeff_fp!|3$_intro!#37D3eff!#R1~pF;sf_acc_convK!#Kh<1!sB83and01!yU85proj1!#M#<leb!#QX<leb_le!yn~!yn+4!#AtM5!sRG;branch_cond02!#\9;4negb!#8VH6bv_eqb!v+~ast8sf_cong!|v~Fast<sf_!v?&pc!y3=eqb!#Il'4Bool!s'$=negb_true!#V<$!zO7no!#T3<7eqb_neq!s`89False_i!#Kb,!tH,>!tH$f!sH%!#YQ>eqb_eq!yjN8!sRHaluop01!xq~!xq-TC!#4EC5alu64!#;t~pExec8alu_addi!xA=add_0_r!#>?;ind_r!tw~!tw%6v!tu%!#?O?9bv_!#?M%!#H?Dn!sKFnot!wqE2w!yMy!#oQ%6ret_pc!t1~e;!t1%_fold!#Al|@!#Ac&lit_self!vT~e6w1_lit!#3-M4!t]x!#sW$;stk_releas!#<bx!$3P$:cells_size!#^eH!#A-zExecF9evtF_done!#kp9x!#kp3!s@,!$4`~W:StdioFile!#|t$!$>~~!#vF<6S_EXIT".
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
  Lemma L_EXIT : S_EXIT.
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_exit ()) [] "#0\yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%pg002;Q!th$2gS1;!t_$!tW&<O1S1=Q1:O2S1>Q10Q11Q!t^%?O1S1@!sf%3LS1A!sD'5!sa%BO1pB1!us$Cp,2Stg003nS1D!tV>4LS1EQ1BO1S1FQ!s%&!s?$lp,2RBp,3RNGp,4rstkp,4rfmtp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3!tR%APp,2VAp,5slotsp,3nla!s+$tOPg006eS1Gg007Ep,2Fpp,1Bp,2BS!u5-!u'm!tyPf?OJg009;S1Hg00:^S1If@g00<ES1Jp,1qg00<bS1K!zr2Q1;!x\&O1S1L!s/'MO1S1NO2S1Og00=@!t@&!v-,f=f<f;f:f9f8f7f6f5O<O4Q1HQ1IfAQ!tB%Q!t=0;!s21!z\&PO1S1QO1S1R!tK%!s=%SO2S1Tg00?:S1Ug00?ZS1Vg00A<S1Wg00B^S1XQ!s%gg00C=S1Y!tM,!tS'Z!s95[!s95\f5O2g00C\S1]Q1VO1O3!v%+B!v%8!ux%;Q!}R%^O1S1_!sy/`O2S1aQ1UQ1VQ1W!uKV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,\!|=5b!s95c!s95d!s95e!s95f!s95g!s95h!s95i!s95j!s95k!s95l!s93!s$cS1m!sKE!s$~!s$vS1nf5O2Q!#5d,p,4SINKfCfBO2!#5q%Dp,2AP!#5;$g00D<S1of6O1!s^/g00E^S1pfFO1g00G;S1qp,1FfHO2g00I0S1rg00IKS1sg00IgS1tfEO2Q1sfEg00JES1uO2O2Q!sN$KkS1vQ1IfH!s8'MLS1wg00Nm!#=i21q!#<m%2APO6S1xp,2m0fHO3!s`%P`S1yQ1I!s=/!uP&H!#8C@!#;@%zO1S1{O1S1|O1S1}O1S1~O1S20O2S21g00RA!#?@%!#?<l!#?2%O>S22O4!u@%T;S23!u-$!uh$Q1O!s@'UZS24!s@&1Ag00W<S25!#?k$O1!sL'XdS26!sc$!#?w+!v,0g00ZRS27!#:o&og00\AS28Q19g00\gS29O2!xh/S2:!#<1'HQ29!s`+!u8,!sT0;O4O2!s$/g00^XS2<!wg$3RNGg00`9S2=p,2St!xZ3!z[$!#E[~!#E[%!#CZ52APfGfHOLg00aoS2>g00cNS2?ffQ!v?$Q1OO2S2@!td,fefdfcfbfaf`f_f^f]f\f[fZfYfX!sZ%fGO2fWfVfUfTfSfRfQfPfOfNfMfLOOfKQ!wA'dmS2A!z_4!#C94;!sA-RO1S2B!~Q22CO1S2D!s4'E!sA+2S2FfJg00eKS2GQ1:O1S2HfIg00emS2IQ1IO1O7O4f8Q!}R%J!}R$Q1wQ!}&'K!yd&!|},K!yv/KQ21Q!{5&Q!{0%K!{00Q!{'%Kp,1AQ!z~2Q26!sT$!zy9KQ27Q!zJ-KQ29Q!z+5!t~2L!t~4L!s{/L!t~5L!t~7L!t~;L!t~<L!t~2L!t~7Q!{}-Q!{x~!{x^KfLOLQ2>Q2?fjQ!{c0ifhfgff!{k7!{c&KO2!{u'!{k3OOfOQ2FfNQ2HfMQ!z=/0!x0/N!x04O!w,/O!x05O!x07O!x0;O!x0<O!x02O!x08!tj1P!sg/P!tj5P!tj7P!tj;P!tj<P!tj2P!tj5!yr~!yrkOfP!yr+n!yr1mflfkfj!yz7!yr&OO2!#6q2!yz'OOfSQ2FfRQ2HfQ!yr3!wt,R!vq/S!wt5S!wt7S!wt;S!wt<S!wt2S!wt6!sS+T!tV5T!tV7T!tV;T!tV<T!tV2T!tV3!yJ~!yJkSfT!yJ+r!yJ1qfpfofn!yR7!yJ&SO2!#=E:OOfWQ2FfVQ2HfU!yJ3!vM$V!w`5W!w`7W!w`;W!w`<W!w`2W!w`4!tA+X!tA7X!tA;X!tA<X!tA2X!tA1!xy~!xykWfX!xy+v!xy1uftfsfr!y%7!xy&WO2!#:[:OOf[Q2FfZQ2HfY!xy2!wK%Z!wK7[!wK;[!wK<[!wK2[!wK2!t&+\!t&;\!t&<\!t&2\!t&/!xM~!xMk[f\!xM+z!xM1yfxfwfv!xU7!xM&[O2!#96:OOf_Q2Ff^Q2Hf]!xM3!w4$^!w4;_!w4<_!w42_!w40!sd%`!sd<`!sd2`!sd,!wp~!wpk_f`!wp+~!wp1}f|f{fz!wx7!wp&_O2!#7\:OOfcQ2FfbQ2Hfa!wp36fb!vn<c!vn2c!vn-!sK+d!sK2d!sK'!w9~!w9kcfd!w9'p+01C!w<0p+01Bp+01Ap+01@f~!wM7!wE&cO2!#6$:OOfgQ2FffQ2Hfe!#;Y7f!va2g!va'g00gV!|M'g00iQS2Jg00ikS2Kg00jJS2LQ1B!|s/2S2MQ2LQ1D!s9&2S2NO3S2Og00jj!xV+1Q2JQ2K!sQ$Bg00lO!sA,O2S2Pg00mmQ1Z!sH$:!sC+2S2QO2S2RO3S2Sg00nDS2Tg00neS2UQ1:Q2KO2S2Vg00oES2W!xp%O1g010hS2X!sI%!#Uc&!#\G2~!#Sw$YO1S2ZO2S2[O2S2\Q1ZO4S2]Q1]Q2VO1S2^g011HS2_!#w#&2log0132S2`!#^+'O2S2aQ2[!u=$AQ15O1S2bp,6RG_stkg013OS2cQ1DQ2bO2S2dQ2cg013iS2eg014IS2fO2S2gg014iS2hQ2SQ2JQ1Dg015PS2iQ2PO1S2jg0160S2kQ2bQ2iQ2QO1S2lO2S2mO3S2ng016MS2oQ2K!t=$JQ2KO1!sQ$JQ1DO1!v3$Kg0172!s9%Q2if1!sI$f0O1O3!sZ%f1f0O3g017O!s1$2O3i201ypB0120i211x!s1$1S2pQ2PQ2jQ!uW&jO2Q2RQ2mg0182!t=%!t\&!s%$g018X!t_$!s%%kg0198!vY$bQ2dQ2QQ2l!ss'lO2OBO<S2qf0O4Q2nQ2hQ2O!u0+Q2MO1S2r!s1$NO1S2sO3S2tQ!ux@pQ2MQ2r!t3'rO2Q2NQ2s!s7'sO2O<S2uf2O4Q2tg019[S2v!t0&wQ1sQ1t!sM$S2xQ2v!wM&y!s?'!wV$z!s?$!tm${!s?'rO2S2|!s?$!x=$}!s?'jO2S2~g01:@S30Q!#\L%!#cy$31!s6$;Q!#uD$S32O2S33g01:hS34Q1tQ31O2S35!st&32O2Q!s?$g01;DS36Q31!s<$S37O2!$$&$!$$0%38!s['!si$9g01;aS3:g01<=S3;!s`%f1O3pB0000i222Ha!xi$2S3<Q39Q3:!si'!t'/!sF$=Q30Q!u6&8O1S3>O2S3?Q!ty,>!ty'Q!tt&!sH$@!tt3A!t7&!t_&>!t_,!tY'B!tY1@!tY3C!z?']g01<aS3DO1Q1EQ3DO1g01=M!zY%=kS3EQ1Df2O2f1g01>I!yK$O4S3Fg01>gS3G!s8$g01?ES3Hg01?iS3I!s;'@TS3JQ1GQ1Gg01A3S3Kg01ASS3LQ!sL&Q!sG'Q!sB$B7S3!tM&BbS3N!tu$3O2S3Og01CES3Pg01ClS3QQ1DQ!sG&!y6&2S3Rg01DOS3S!z{$!#bw-!#bq42!#|+$3TO1S3UO1S3VO!#nG23WO2!#m]$1E2S3XO7S3YQ2GQ1!#6^$ERS3Z!uB7Q!uY9Q!uT$Q3OQ!u?$F6S3[!s7$RQ!u&&ZO2O3S3\O4Q3XO7!snB!sc%\!sc'bO2S3]O3Q3P!sB'OQ!vI&RQ3OO3O3S3^!t&&O7O8g01FY!t0,KO2S3_g01G;f0f2Q2gQ2JQ2eg01Gmf0f2O2Q2fO3dg01HY!wC$tf1O3O4S3`i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zu$6i274__x2!s4$7!z`'sf0Q2`f1Q!wO$2S3aQ1rQ1sf1Q1Jf2!vM$S3bO2!{S$JQ3b!u{$Q1Jf1Q2`f2f1!s^%cO2!{m06!s+$7f0!#q^-LOO3S3di287__arith!tx$8i298__sat129!s8$9i2:!s8&30!s8$:i2;!s8'1!s8$;i2<!s8'2!s8$<i2=5cstr!s5%=i2>!s5$!sV%>i2?!s5$!sw%?i2@4cstr!s4$@i2A4LZB!sB%Ai2B3LU!s3%BO:g01I8Q2VQ!#>:+O2S3eO6g01IYS3f!sC1Q1U!s7$]Q2^O3O3g01J:S3g!#Dl~!#DlfifjOL!#Di%I!#Di3Hp+01Gp+01Fp+01Ep+01Dp+01C!#E/;!#D{%iO2S3h!#N]:OOfmQ2FflQ2Hfk!#D~&g01KcS3iQ1?!#:2&;!#3u<!s++;!#4562Q2BO1S3!$#$,S3!#~z43!#~z3S3mg01LFS3nQ1?Q3m!#3C$og01M9S3pg01MeS3qQ2fQ3iQ1=Q2AQ!#5G$rQ3n!s7'lO1!s_%s!sL&31!sD-k!sD%!sA$1Q1QO1S3t!s@$jO1S3uQ3nQ3tQ3u!sj%vO5S3w!v2$4O1S3xQ2>g01NQS3yQ1:Q!s+@g01O>!#rB$3zg01OkS3{Q1:fnO2Q3zO4Q!s5%}O2S3|!s8-!xe$O2S3}!su'z!sQ&v!s`&S3~!sS+,2gpO2S40!tP1!sY&Q3h!t<0!yU$O2S41!t&3r!t&'42O4!sU/IO2S43!u\7!sa'{!sa+!s]-DO2S45!sQ3t!sQ+6!t2/HO2S47!t+9x!sY+8!sW,@O2S49!sQ3p!sQ+:O4S4;O4S4<O4Q2H!wq=!sb'|!sb+=!t5,EO2S4>!sQ3u!sQ+?O4S4@!wP+t!wP$A!t/9y!s\+B!t/,AO2S4C!sQ3q!sQ+DO4S4E!vI'Q2!un$F!u>?z!sb+G!s['8Q19Q!#zy5!s%52!s/4!s%%QO1S4HO1S4I!}n3!s$7S4JO2S4KO2S4L!to3s!to+M!xq/GO2S4N!uJ9w!sY+O!s8&~O2S4P!sN3o!sN+QO4!s$%fm!uv4;Q!#}%/4R!#5e1O7S4SQ2cQ1AQ1@O1S4T!t-$@Q3oO2S4UO2Q2JQ4Tg01PMS4VQ1IQ2FO2Q4UO3dQ2c!#?L$QOS4WO2S4X!#?_'QoS4YQ3oO1Q4W!sR&1AQ2Ug01RoS4ZQ!|F%[O1S4\Q3{Q4[Q2XQ!s?$Q3wQ3xO4O2S4]!tR&\g01S[S4^!s{&]!#@^$TLS4_!te$!uI%fkg01V:S4`!v%$@g01V_S4aQ3tQ19Q3vO3O3S4bQ1ZQ1Fg01WJQ19g01X3!s-&Qf0O1O4i2C2bspB012CS4cQ4K!#5@$YQS4d!u>%ZYS4eQ1CO2S4f!u3$eQ1Cg01[BS4gg01[kS4hQ1=!x%$sf0!}R=!s+$4QQ4P!#4q$4NQ4OO4Q!#5C:!#;I$jO2!#5J3!t\$iQ4M!#520!ze$j!t7'@Q43Q4EO4O4S4k!#3<B!#7Y$S4lQ3}Q3~O4S4mQ!~[+4GQ41Q42O4S4nO4S4oQ4FQ4<!zT$5fnQ!wQ&F!z]&3xO2S4pO3fmQ2HO5S4qflO4O!#Ds$1Q4dg01\[S4rQ4SO2S4sg01]bS4tQ1IfkQ1O!$25'fh!#AM$!s3%g!s3/f!s3/e!s3/d!s3-!|@-!#>'7!s2n!s%zzO1S4uO1S4vO1S4w!#4[>!s$?S4x!sKE!s$@2O1S4y!vy:!s%P!vRL!u&iz!$8u,3nla!y6-!$Tt%!yG3!$=t$!sc${!yb=!#D^1!s25;!#BK$4|O1S4}O1S4~!tx@50!{+,c!tc/4KO1S5!{=8!z}d4IO1S52!tg<!s$7!t{$3!t{,b!}6/!v~-WQ1\f`!$Cz/!s$BQ1jQ4KQ4bfZ!#:V&VO1Q3{Q1VQ51O2O2g01_PS54Q4bQ2[Q1JQ1OQ2iQ1jO1S55!sG$a<S56Q1:!sJ$!#e8%Q1OQ3uO2S57O2S58Q2\Q!sK4g01aZS59!#9S$O2S5:!#Gj$2Q58g01bDS5;Q2@Q3tQ3vO3g01coS5<!t''O6g01e^S5=Q!$^M$!t#$O1S5>Q57!#ff'JQ1N!s~&S5?g01f;S5@Q1DQ5?Q57g01fWS5A!sS%!sP$3O4O6O6S5Bg01g:S5C!sC$2ZQ1NQ1!#cc'ZO2O5O5O:g01h_S5DQ4sO1O;g01jES5E!#P~/9Q4b!#;;$l3S5FQ4qO1i2D1vpB012Dg01l[S5G!#Q4%4bQ2\Q1ZQ5Bf0O6!s_%nCS5H!sU%S5IO6Q2T!#R41!#i`'4K!#i4$5JQ2^Q!#i#&!#[V9!s%/8O1O1S5!{j$!$\y&5M!zM,S5N!slF!s%+!#3c&!{ZGS5OQ4J!#fz$!#jM$imgQ2dQ2gg01n_S5PQ1sQ5NQ4JO2S5Q!#X@%4J!#[=$5RQ1JQ5NQ5OO2S5SO2S5Tg01o:S5U!#B&'oUS5V!sk'Q2fO3S5WQ5Q!#Xh$Q5QQ5W!s2%g0202S5X!sS,gQ5WdO4Q!su'Q5VQ5RQ5S!sp+YQ5T!sp'TQ5Y!s2'X!sN,gQ5YdO4O4O:Q3eO6Q!#WB9!x%$!}]$!#W=~!#W=hjfkO!#I$&!#A9-!#@M$!#Bu/4Q4LQ46O4Q47Q4;!#H=%nQ4RfmQ2Hfl!#ES&Q!#VXU3U!yi3!$av45[Q!#V&$5[O2O3S5\Q3pQ!#Ux-!#Up-!sg$!sM$]!sD33r!#Uk&3tQ1t!#U[%1t!sU%^O5S5_Q3xQ2>!v8K!#E7$!$Mu'2S5`!vI7!#NX5!v-'2DO1S5aO1S5bO1S5!$Zu+2S5d!w$2O7S5eQ2cQ!#Kp'5\O2S5f!#Kp&Q!#Kk$4RO2Q5fO3dQ!#K[&Q4YQ5\!#KV-!#K>4!ut$O4O2S5g!#K>&Q4^!s^%5g!su$!#K4/l!#F\%4KQ!#K&'5^O3S5hO3S5iQ1ZQ4c!v>+!vS$dQ!#JL,Q4gQ!#JB'5]!#JBD:Q49!#JB%7Q48O4S5j!#JEAk!#JE'S5kQ45!wg$!#J;-KO2S5l!t0'mQ4jQ4nO4S5mO4S5n!#J>A!#Kz%S5o!#K}&S5p!#J>,4Q!#KV%S5qO4S5r!y]4=!|o$?O4!#K]+O4O5fo!v|'RQ4pO3fn!#JO$5sfm!#JO/Q4rQ5eO2S5tQ!#JE$lQ4JQ2;Q1Y!wB,5if4!#>s4!$Us/!#<_$uQ54Q5iQ4J!#7R&iQ1YO1O2!#>O%5i!#>t+!#>J$4KO2!|V%2!sA,4J!s9'5;Q4KQ3t!y2$Q5<!sA+6S5vg020R!s8$Y!#==%!}G%O5O:Q5DQ5tO1O;Q!#=335i!tZ$FQ5sO!#kV$DQ!#<|'5i!#<?$Q5vf0O6Q!#<kA!}V&!}&$w!#<v%x!#<v-!$9:$2aQ21!#;5-stk!#;5$Q!#~2%nQ2q!#ym$!#{1'tQ2uf4O4!s0$wQ2xQ2yQ2zQ2{Q2|Q2}Q2~Q33Q38Q3<Q3=Q3?Q3AQ3BQ!#uJ,Q!#uE-Q3FQ!#ts%Q3H!#px8!#rN'Q!#rI[Q!#rD20O2S5yO3S5z!#qC%S5{!#rJF5zQ!#r?'!#q~-Q3_Q3`!#q0$!#p|$!#ps$!#pk$!#pc/!#pR3!t[$|O2S5!#|s$JQ5|!#pU$!#pE:Q3d!#p$$!#ot$!#oh$!#o\$!#oP$!#oG$!#o>$!#o5$!#o,$!#n}$!#nv&!#>@@x!#>@~!#>@pkflOLS5~!#44%!#5>-!#4R75`!#4R1S60O4foQ5dfnQ2Hfm!#>FJ;!#>F5!#>^/2!sY:PO1S61O1S6!#Es'S63!#>h,64O!#>{265!s956!#?6%66O2O3S67!#?622AQ1^O1S68!#?>+!so$!sU$9!#n05!tH$!#?C+2AQ63O1S6:!#?K%6:!sb%;O5S6<!#?K/!s+/!#:k-5kQ!#?4%O4Q5lQ5m!#iX$60O4S6=f!#RF6!#>}+S6>O2S6?!wb2O7S6@!#?$/67O2S6A!#?$15dO2Q6A!#?$267!#?$@!uQ$O4O2S6B!#?$-!s^$6B!#?$4m!#^^&@!#?$+6;O3O3S6C!#>}P69!#>}DDQ4C!#>}%3Q4BO4S6D!#>}Al!#>}+6EQ4>!{l$!#>}-LO2S6!|='5p!wq$qO4S6G!#nPC!#@Z%S6H!#@]&!#>w,=!#@:,!}E3lQ5`Q3~O4!#@;&O4S6IO4O5fp!vp&5d!#>t$o!#>t$6Jfn!#>t36@O2S6K!#>t%mQ2!#[B-!#>U'!s:-4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!#YtFS6L!#B&/6CfFQ!#A_$6C!vT$JQ21!#A_36C!#YU/6:O2S6MO2S6NQ5w!sK65:!#3/$2Q6NQ!#Y@'6;!#Al$!si&O6Q!#Y6'5>Q6M!#Y-0!sg%S6OQ!#Y%$6OQ6MQ!#X|+6:!#X|'6PQ!#Xw&0Q20!#B`+20!#Xw&Q5DQ6K!#B`86C!tQ$FQ6J!#B`46CQ5wQ1ZQ6P!#B`+!#;\-5~Q6=foQ!#4Q3!#95<!#8x7!sG2!s+-4~O1S6Q!#8H-R!#8[2!s$3S6S!#8k&S!#7X$Tg0227g022c!#P|5!sx$!$#P&=Q!#9#/Q!$#k/!#:W$U!uN$LO1S6VQ3nQ6UQ6V!t7%WO4S6X!#8i%!#8-$eQ1:g023US6Yg0243Q19!#=],!}X'3O1S6Z!#Pt6!#<P,2CO1S6[!u[%!%,9,S6]O2S6^!se95bO1S6!%5~'S6`O2S6an010!s#$20000S6b!#9]3!#9Z0TO2S6c!#9Z16?O2Q6c!#9Z3T!#9ZAX!#9Z'd!#9Z/TO1Q6dO3dg024`Q!#8|%r!#<X8!#8F-6E!#@l&O4Q6FQ!#7`&6IO4fpf0foQ2Hfn!$Mm,!#6E$0!wh%Q6Z!#6r%6?Q4aQ6U!s2$WO3O3!s?-pO3!vU-101Q6bg026GQ6ZQ6>Q6]Q6`Q3x!y&$W!}@&6]O2!s1'`O2O9O4Q5HQ6ZQ2e!#yw$f0!u{%2eQ6Zf0O3S6e!s3$e!$Rz~!$Rziofp!$Rz$!#;k;!#;6$6Q45!#=N$6FQ4=!#xiCo!#xi+5`Q48!#=H0OO2S6f!t<7zQ41!#=%%gQ4jQ4G!s^/NO2S6h!sR&5o!#x^&!t'$!#>#Ai!s|&iQ5lQ44!#>#-6H!#V7'6j!#>&4!sj,!#@H$S6!#DF$B!th/MO2S6!#Wi'l!#@5+O4O4fs!zf%f1Q6^Q!}s3frQ2Hfq!$V2-i2E2KcpB112Ef1!ys+Q2fO3!#dy+6Yg0282S6m!#U\$!#^E-6nQ6nO2S6oO1S6p!#eB$6q!s`'o!~>$S6r!#eD%6rQ6q!#fB'8OQ6oO1f0O4Q6r!#Rc&r!sc'm!$QH$S6s!sl$g0290S6tQ2JQ1Df2f1O3S6u!%M['6vQ!sC+1!|-%wO!uK+m!$Ae$S6x!ta&y!ta'y!s],3f2O3S6z!sz'g029I!tT%f1n20!vn'1!vo$!$K\&!s+%1!u6&6v!vn$!#QI$1f0Q!vA$!t{%{!t9+!s<%O3S6|O1g029j!}{~!}{kqfrOLS6}!}~E3~!|B$!}~$hQ5o!}~DqO2S6~O2S70!~+,G!~+1QO2S71!|B:!#3<$S72!#3?'!s^+PO2S7!$:N&6k!#b/'7!|C$S75!~2C>!t&&6Q6lQ4lO4S77!~5-g!#K&'7!s}$9!~836i!uE$4O4Q6fQ6j!}d%S7:fuQ6^ftQ2Hfs!$dy2!#8Y$nO2O1O!$Gz$Ei2F1H!s1$F!s7%!z7$E!}n,4W!}n0p!{Q%7;!}E,!}V$7<!{b&7<Q7;!{Q+:I!}E,7<!}E4s!~u%6u!|~&7=Q6w!sC'x!t$&>!t$'>Q6z!t$,k!|S?i2G1m!uA$Gi2H1n!s1$H!tN&7=!|W$G!s+$HQ6{Q6|!#E5/6}Q!vg%a!vg2!#E59!#Du:!s;-4|O1S7?!#A@%7@!#Az,7AO!#Dw27B!#Dw%7BO2O3S7Cg02;KS7Dg02<7S7E!#D}5!sn$!#D}+2AQ7?O1S7F!sI&7F!sD$5^O4S7G!#VE/!zn/!z&870!z&4fu!#VB5!#Ct+O2S7H!zF4!#C`/7CO2S7I!#C`2aO2Q7I!#C`27C!#C`@!uH$O4O2S7J!#C`-!s^$7J!#C`$<cS7KQ!%^:$!#Cf=!s+/4OQ4N!#3}%fQ6H!#3}CrO2O2S7L!#3z+!}Q&M!#3E+RO2S7!$?n&77Q71Q!~F%OO4S7P!$8dB!#5]$S7Q!#5`&S7R!#3C,i!#?d&S7SO4S7T!x?372!tY%f0O2S7U!#52$73Q7!#>3&vQ7HfuQ2!x/$!#F7+i2I1t!|Y$Ig02>JS7VQ7EQ6~Q5hO3S7W!s1$6!t1$W!#QP'fqQ1tO2S7XO2S7Y!sJ8!#lz%6~!#lz+7Yg02?2S7ZQ6~!#lo,!su&!#R$17Xfqg02@\S7[fqO1O6O6O5Q5H!#l$C!$lO,5O1S7\O2S7]O2S7^!#l<$7_!#l<77]!#l<D9!#l<4;!#l<~!#l<~!#l<+7\!#4C$`O!$_ZL7`!#l6s!wp%a!$]b'7a!#l3~!#l3H!yB$!#l3~!#l3mrfs!$'M'!#3z-!#3677L!#3+1S7b!#3/8!#l0E!s52!#l0@!sG%6O1S7!#ho+7!%\],S7!%\W47!%\W47g!#<B&g!z}%h!#l$63O!#k_,!sl$!sR$i!#k}5!tE$!#k}/7dO1S7j!#k}%7j!sb%kO5S7l!#k}5!#8`',2raO2S7mQ7O!#Ou$!v{&!#YM5!#YP$aO1S7nO1S7o!uY+2S7p!#7[3S7q!#<b0hO2S7r!#<b17HO2Q7r!#<b3h!#<bAl!#<b's!#<b/hO1Q7s!#kx4t!#kx57kO3O3S7t!#kx&2raQ!#kt@7i!#ktD8Q47!#<q$73Q6k!#=MCs!#=M$u!#=M+=!{M%v!#=M+SO2S7w!x+'RQ7NQ!#<P$x!#TsD!#?&$S7y!#?,&S7z!#=J+72!#U2&S7{!#Tv476Q7uQ4lO4!#>i+|O4S7}O4O5fw!vu&7H!#k}$v!#k}$7~fu!#k}37qO2S80!#k}%tQ21Q6LQ1k!w>%7tfM!$'o82ra!$'k$Q54Q7tQ7]!#i/,k!#i/,7t!#i//7jO2S81O2S82Q7^!sK65:!|9%2Q82!#i/+7k!#i/'!sD$!#>,081!#i/0!sg%S83!#i/%83Q81!#i/,7j!#i/'84!#i/&7\Q20Q1k!#M/%7\!#i/-80!#i/87t!tQ$FQ7~!#i/47tQ7^Q1ZQ84!$+iL!#?g,6O1S85O2S86O2S87!#?g$88!#?g786!#?gD:!#?g4<!#?g~!#?g~!#?g+85O2O3S89!#?gM89!#?gs!wp%:!#?g'8:!#?g~!#?gH!yB$!#?g~!#?gmsft!#?g'!#5>%vQ7mQ7xO4S8;Q2HQ7}O4fwQ7pfvQ2Hfu!#?KJ!#>|-!#?KF2Q!#?C,8<!#>u,8=O!#?028>!s95?!#?C%8?!zY%@!#?C3b!#>x+!sg$!sM$A!#?>5!t@$!#?>/8<O1S8B!#?>%8!#Uj$8CO5S8D!#?>/!vS%!#9w47y!#?P&3s0eO2S8E!#R%%AQ!#9f&7|O4!w3$!#U+4!#?K/8F!wR2O7S8G!#?K/8@O2S8H!#?K2pO2Q8H!#?K28@!#?K@!uY$O4O2S8I!#?K-!s^$8I!#?K4u!#?K58CO3O3S8J!#?K&3s0eQ!#?L@8A!#?LDBQ43!#?L%1Q6g!#?LCt!#:E$K!#?L+lO4O4S8LQ7m!ws'zQ7w!w]$O4S8M!#??B!#@t$S8N!#@w&S8O!#??,6!#cC&S8P!#??5QQ8K!#d{$!#@[&8!$o=$5fx!#?<&p!#?<$w!#?<$8Rfv!#?<38GO2S8S!#?<%u!#?<&j!w/&8JfN!#?=8!$&6$!#?>&8JQ86!#?>%55!#?9'8J!#?9/8BO2S8TO2S8UQ87!sK65:!|4%2Q8U!#?9+8C!#?9'!sD$!#?91T!#?90!sg%S8V!#?9&VQ8T!#?9,8B!#?9+W!#?9&85Q20!$[;+85!#?9/S!#?988J!tQ$FQ8R!#?948JQ87Q1ZQ8W!#?9WRO1S8XO2S8YO2S8Z!#?9%[!#?98Y!#?9D;!#?94=!#?9~!#?9~!#?9,X!#6S$!%8VN8\!#?9t!wp$]!#?9+]!#?9~!#?9I[!#?9~!#?9ptfu!#?9'!#69:8NQ8E!#Oy%AQ!#5l&8QO4S8^O4fxQ8FfwQ2Hfv!#WzS!#?UI;Q17!#>z+!&>H-8`O!#?B3a!s95b!#?U&b!zu%c!#Wr54|O!#?<-a!#?Z&d!#?Z6`!#?Z3_O1S8e!#?Z&e!sb%fO5S8g!#Wr5!#:_-!#9Q%!#?Z,1eO2S8h!#?Z$!#:{'Q2HQ!w8&!#X75;Q7nO1S8!&7`+2S8j!w_2O7S8k!#?b0cO2S8l!#?b18FO2Q8l!#?b3c!#?bAg!#?b'm!#?b/cO1Q8m!#?b4v!#?b6f!#?b$n!#?b+1!#?bCd!#?bDGQ4j!#?b%NQ6i!#?bC!$o:$8o!#?b'5o!#?I$p!x%,8O!#X<+TO2S8q!|/$!#X,D!#A<$S8r!|j$g!$,z-7Q!#{&'8sO4S8t!#?l3yQ8o!y32S8uO4O5fy!vp&8F!#?l$x!#?l%vfw!#?l4kO2S8w!#?l%v!#?l&i!w9&8nfO!#?l:1!#?l-nQ8Y!#X+,i!#X+,8n!#?q0!{?$xO2S8yQ8Z!sK65:!|K%2Q8y!#?q,f!#?q+e!#?q4x!#?q1!sg$S8z!#?q&zQ8x!#?q-e!#?q+{!#?q'XQ20Q1i!#?q&X!#?q/w!#?q9nQ!#?q%v!#?q5nQ8ZQ1ZQ8{!#?qW7O1S8|O2S8}O2S8~!#?q$90!#?q8}!#?qD<!#?q4>!#?q~!#?q~!#?q,|O2O3S91!#?qM91!#?qt|O2S92!#?q'92!#?q~!#?qH!yB$!#?q~!#?qmufv!#X+1!#6g-!s8&NQ8h!#?q$!#6h'S93Q2HQ8uO4fyQ8jfxQ2Hfw!#XHM!#?b-!#?q0!$}2$S9!$]A49!$]A49!$]A&9!$]A$9!$]A64}!#?K-9!$]>&98!#?K59!$]>35LO1S99!#?K%99!sb%:O5S9;!#?K/!v2%!vS&tQ!%E4?!xB%!$Y-&9<!#9R4!vx$!#X54!#?Q/9=!w?2O7S9>!#?Q/97O2S9?!#?Q2jO2Q9?!#?Q29!$]TA!ug$O4O2S9@!#?Q-!s^$9@!#?Q4w!#?Q59:O3O3S9A!#?Q+2!#?QB98!#?QD4Q5l!#?Q%wQ72O4S9B!#?TAvO2O2S9C!#?T'6HO4O4!{h4r!{h$g!$;c-UO2S9DQ8sO4S9EO4S9F!#?eB!#A?$S9GQ8E!#AB%!#?e'y!$/L'9HO4S9I!yU38NQ9C!}<2O4O5fz!#?b&j!#?b$y!#?b$9Jfx!#?b39>O2S9!$]e&w!#?b&h!wJ&9AfP!#?b:2!#?b,9AQ8}!#?b,h!#?b,9A!#?b/99O2S9LO2S9MQ8~!sK65:!|b%2Q9M!#?b+9:!#?b'!sD$!#?b09L!#?b0!sg%S9N!#?b%9NQ9L!#?b,99!#?b'9O!#?b'|Q20Q1h!#?b&|!#?b-9!$Zq99A!tQ$FQ9!$Zq59AQ8~Q1ZQ9O!#?bV3VO1S9PO2S9QO2S9R!#?b%S!#?b79Q!#?bD=!#?b4?!#?b~!#?b~!#?b+9P!#7%$T!#?bNT!#?bs!wp%U!#?b+U!#?b~!#?bIS!#?b~!#?bpvfw!#?b'!#6;-!#5R49<!#5R4S9VO4fzQ9=fyQ2Hfx!#XUM!#?b<!sS32Q!%La&S9W!#?]-X!#?p4!&qa49Z!#@'&!%qw$9[!#@'2!$F6'2AQ!sg$!sM$\!#?~6X!#?~29WO1S9]!#?~&]!sb%^O5S9_!$v>;!#;Y<!xR%!#?x'`!#;U09E!#Se$!w<&!#XY5!s%'6[O1S9aO1S9bO1S9!%6n-9d!ws2O7S9!%6n09[O2S9!%6n29=O2Q9!%6n39[!#@>A!%6n'9!%6n/!s^$9!%6n5x!#@>6!|_$S9h!#@>+3!#@>C\!#@>D=Q6F!#?_$8qQ76O4S9i!#@>Aw!#;,$j!#@>+k!#@>69GQ8h!#?H$!#@>'VO2S9kQ!#?D$l!#XzC!#B%%S9mQ8E!#B+%n!#@>+8N!$2@'9o!#qh49<Q9j!#Ag$!#AZ'pO4S9qO4O5f{!w+&9=!#@A$z!#@A%rfy!#@A4eO2S9s!#@A%x!#@A&g!wM&9hfQ!#@A:3!#@A-hQ9Q!#@A,g!#@A-h!#@A0]O2S9tO2S9uQ9R!sK65:!|}%2Q9u!#@A,^!#@A+]!#@A4t!#@A1!sg$S9v!#@A&vQ9t!#@A-]!#@A+w!#@A&9PQ20Q1g!#@A%9P!#@A/s!#@A9hQ!#@A%r!#@A5hQ9RQ1ZQ9w!#@AV2BO1S9xO2S9yO2S9z!#@A%{!#@A8y!#@AD>!#@A4@!#@A~!#@A~!#@A,x!#7D$|!#@AN|!#@At!wp$}!#@A+}!#@A~!#@AI{!#@A~!#@Apwfx!#X}1!#5F%!#7_,!#<$%!#7?'9lO4S9~Q2HQ9qO4f{Q9dfzQ2Hfy!$2GP!#qm-!$2GB4v!#?k':0!#?x,:!#@11O1S:!%W-3S:3!#@F%:3!zu$:4!#YK53UO!#@,,!sl$!sR$5!#@K5!tE$!#@K/:0O1S:6!#@K%:!#Z[$:7O5S:8!#YK0~!#:H2!#9~-!#:N'!#@Q'4!#@Q':9!#:B&!#:?$9pO4!wF$!#YK4!#@3/::!we2O7S:;!#@3/:4O2S:<!#@32dO2Q:<!#@32:4!#@3@!ug$O!sx$=!#@3-!s^$:=!#@34y!#@35:7O3O3S:>!#@3+4!#@3B:5!#@3DlQ6!#YK%9DQ7Q!#qv-!{O&gO4O4S:?!#?k3mQ8h!#>x$:@!#?n+WO2S:AQ9!#r5$:B!#?nA!#AY%S:CQ8E!#A\$:D!#?n,r!$2o':E!#?n7!#Au-xO2O2!#AN$!#AA&:F!#Y=%|!#?z&!%7|%{!#?z$:Gfz!#?z3:;O2S:H!#?z%y!#?z&f!w<&:>fR!#?z:4!#?z,:>Q9y!#?z,f!#?z,:>!#?z/:6O2S:IO2S:JQ9z!sK65:!|T%2Q:J!#?z+:7!#?z'!sD$!#?z0:I!#?z0!sg%S:K!#?z%:KQ:I!#?z,:6!#?z':L!#?z'xQ20Q1f!#?z&x!#?z-:H!#?z8:>!tQ$FQ:G!#?z4:>Q9zQ1ZQ:L!#qyW}O1S:MO2S:NO2S:O!#?z$:P!#?z7:N!#?zD?!#?z4A!#?z~!#?z~!#?z+:M!#6s$Q!#?zM:Q!#?zs!wp%R!#?z':R!#?z~!#?zH!yB$!#?z~!#?zmxfy!#?z'!#6M4!#6'-:9!#6'&!#6$$:FO4S:SO4f|Q::f{Q2Hfz!$2lP!#?zL!s;$4uO1S:T!#?O+!%hk,S:!&M@4:W!s95X!#@&&!$:k$:Y!$ch6;Q3!t4$!#?i,W!#@/&Z!#@/6V!#@/3UO1S:[!#@/&!%j7$:\O5S:]!#YT5!#;F-:@Q:!#@/<5!#@/+^!#@/+!#T?$!wS&!#YT5;Q9bO1S:!$yq-:`!wz2O7S:a!#@70YO2S:b!#@71::O2Q:b!#@73Y!#@7A]!#@7'c!#@7/YO1Q:c!#@74z!#@76\!#@7$d!#@7+5!#@7CZ!#@7C5oQ6h!#@7%kQ7y!#@75i!#?X$e!#@72:CQ8h!#?A%f!#@7+XO2S:gQ:EO!$2xD!#AZ%S:hQ8E!#A]%!}+/1!#A]'i!#@1AyO2O2!#Al%jQ!#A_,kO4O5f}!vp&::!#@4$|!#@4%lf{!#@44aO2S:m!#@4%z!#@4&!#4$%Q:dfS!#@4:5!#@4-dQ:N!#@4,e!#@4-d!#@40[O2S:nO2S:oQ:O!sK65:!|Y%2Q:o!#@4,\!#@4+[!#@44n!#@41!sg$S:p!#@4&pQ:n!#@4-[!#@4+q!#@4&:MQ20Q1e!#@4%:M!#@4/m!#@49dQ!#@4%l!#@45dQ:OQ1ZQ:q!#@4W8O1S:rO2S:sO2S:t!#@4%u!#@48s!#@4D@!#@44B!#@4~!#@4~!#@4,r!#6x$v!#@4Nv!#@4t!wp$w!#@4+w!#@4~!#@4Iu!#@4~!#@4pyfz!#Y01!#7/-:fQ:g!s2'^!#@4+O4S:xQ2HQ:kO4f}Q:`f|Q2Hf{!$3/P!#Y0N!#@+-y!#?^-zO!#?q3{!s95|!#@+&!$:~$:}!#@+62!%is$:~!#@//{!#@/%;0!#@/6z!#@/3yO1S;1!#@/%;!sb&2O5S;3!#@//!v`%!s2&!#9v,!#9V$!#:h1!#@5'6!#@5';4!#@5-!wN$!#Y84!#@#/;5!wm2O7S;6!#@#0}O2S;7!#@#2`O2Q;7!#@#3}!#@#@!ug$O4O2S;8!#@#/}O1Q;8!#@#4{!#@#5;2O3O3S;9!#@#+6!#@#B;0!#@#C6HQ6f!vg&:Q:AQ8N!#@&472O4S;;!#r$4:hQ8h!#?7$!#@#'YO2S;<!|<-!#?D';=O4S;>!#@;B!#A^$S;?Q8E!#Aa%!#@;-N!#Aa&;@!#@;Az!#@;$6O4S;AQ!#Ac'O4O5f~!#@8&`!#@8$}!#@8$;Bf|!#@83;6O2S;C!#@8%{!#@8&d!wJ&;9fT!#@8:6!#@8,;9Q:s!#@8,d!#@8,;9!#@8/;!ze$DO2S;EQ:t!sK65:!|b%2Q;E!#@8+;2!#@8'!sD$!#@80;D!#@80!sg%S;F!#@8%;FQ;D!#@8,;1!#@8';G!#@8'rQ20Q1d!#@8&r!#@8-;C!#@88;9!tQ$FQ;B!#@84;9Q:tQ1ZQ;G!#@8W!~B$4}!#59%;HO2S;IO2S;J!#@B$;K!#@B7;I!#@BDA!#@B4C!#@B~!#@B~!#@B+;H!#73$L!#@BM;L!#@Bs!wp%M!#@B';M!#@B~!#@BH!yB$!#@B~!#@Bmzf{!#@B'!#6T-!#5n-!#5N$!s2&4!#@H/;NO4f~Q;5f}Q2Hf|!$3gP!#YPO;Q1{O1S;O!#?o';P!#?|,;!%qY,!s9'!%q_3S;!%qO&;!%qO$;T!#@J6_!#@B-;!%qS%S;U!#@B5;Q!#@B2;PO1S;V!#@B&!%qN$;WO5S;X!$3y;!v{&:!#@<,!#@6,7!#@6+Y!#<G$!#<6&;=!#Tf$!wN&!#YK5!#YN$aO1S;ZO1S;!+%=+2S;\!w}2O7S;]!#@R/;TO2S;^!#@R1;5O2Q;^!#@R2;!%q'A;!%q'';_!#@R-!s^$;_!#@R4|!#@R6W!#@R$`!#@R+7!#@RCU!#@RDkQ7!$d&%;aQ:gQ8r!#@R56O4S;b!#@R4;?Q8h!#?N$!#@R'ZO2S;c!sG&:^!#?[-d!#YdD!#B-&eQ8E!#B-%!#@O-!$N|%;f!#roC{!#@O$QO4Q!#B0';4!#B0-gO4S;hO4O5p+01@!w:&;5!#@c$~!#@c%if}!#@c4]O2S;j!#@c%|!#@c&!w[';`fU!#@c:7!#@c-`Q;I!#@c,c!#@c-`!#@c0VO2S;kO2S;lQ;J!sK65:!}'%2Q;l!#@c,W!#@c+V!#@c4k!#@c1!sg$S;m!#@c&mQ;k!#@c-V!#@c+n!#@c&;HQ20Q1c!#@c%;H!#@c/j!#@c9`Q!#@c%i!#@c5`Q;JQ1ZQ;n!#@cY!'6X$S;oO2S;pO2S;q!#@^%r!#@^8p!#@^DB!#@^4D!#@^~!#@^~!#@^,o!#7O$s!#@^Ns!#@^t!wp$t!#@^+t!#@^~!#@^Ir!#@^~!#@^p{f|!$4+7!#5N%aQ:gQ!#<3'!#7o%;dO4S;uQ2HQ;hO4!#5[$;\f~Q2Hf}!$4/P!#@^-!#Y}B!#@Y-v!#@3-!&sH3S;!&pt3S;y!#@Y&y!zx%z!#@Y6RO1S;{!#@>,x!#@\&|!#@\6w!#@\3vO1S;}!#@\&}!sb%~O5S<0!#@\/!v^%!w96eQ8E!#:v+!#@b'8!#@b'<1!#:{$!#:j&;gO4!wL'!#Y{4!#@O/<2!wk2O7S<3!#@O0zO2S<4!#@O2\O2Q<4!#@O3z!#@O@!uj$O4O2S<5!#@O/zO1Q<5!#@O4}!#@O6~O3O3S<6!#@O+8!#@OC|!#@ODgQ7!&,M$Q;<!{J+!#>Q%!#@L$QO4O4S<7!#@L3eQ8h!#?K$!#@L'[O2S<8!sG&:^!#?X'<9!sk%:!#@OA!#B'&<;Q8E!#B'%!#@O,!$O5&<<!#@OC|!#@O$yO4Q!#B,';4!#B,,<=!#Z-$p+01A!#@L&\Q4pO3!y\&HO5S<>f~!#@O3<3O2S<?!#@O%}!#@O&b!w[&<6fV!#@O:8!#@O,<6Q;p!#@O,b!#@O,<6!#@O0}O2S<@O2S<AQ;q!sK65:!|v%2Q<A!#@O,~!#@O+}!#@O3<@!#@O1!sg$S<B!#@O%<BQ<@!#@O-}!#@O'<C!#@O'oQ20Q1b!#@O&o!#@O-<?!#@O8<!u6$5FQ<>!#@O4<6Q;qQ1ZQ<C!#Z4\:!&}$%S<DO2S<EO2S<F!#@T$<G!#@T7<E!#@TDC!#@T4E!#@T~!#@T~!#@T+<DO2O3S<H!#@TM<H!#@Ts!wp%I!#@T'<I!#@T~!#@TH!yB$!#@T~!#@Tm|f}!#@T'!#6h:!#6W$!#<'&!#6F&<=O4S<J!#<-$AQ<2!#5X&f~!$4dP!#@WL;Q1|!#?|'<K!#@1,<LO!#@D2<M!s95N!#@W%<N!z{%O!%$,6HO!#@6,!sl$!sR$P!#@T5!tE$!#@T/<KO1S<Q!#@T%<Q!sb%RO5S<S!#Z25!#;h:!#:{'!#@T'9!#@T+TO4Q<8Q!#;f$Q2HQ!wL,!#Z55;Q;ZO1S<!$8'+2S<V!ws5O7S<W!#@_/<OO2S<X!#@_1<2O2Q<X!#@_2<O!#@_AS!#@_'Y!#@_-!s^$<Y!#@_4~!#@_5<R!#@_$Z!#@_+9!#@_B<P!#@_DiQ7!&0?%;c!#@_8y!#>>$[!wu3<;Q8h!#?[$!#@_'\O2S<\!sG&:^!#?h+]O!$4kD!#B8%S<^!}'/!sr&9!$O^&O4S<_!#@\A!#=/%`!#BM$!#B@';!%&p+<a!sp%b!#@b&B!w:&<2!#@b'A!#@b%c!yH$!#@e4WO2S<d!#@e%~!#@e&\!wa&<ZfW!#@e:9!#@e-ZQ<E!#@e,\O1S<e!#@h+Z!#@h/<QO2S<fO2S<gQ<F!sK65:!}2%2Q<g!#@h+<R!#@h'!sD$!#@h1f!#@h0!sg%S<h!#@h&hQ<f!#@h,<Q!#@h+i!#@h&<DQ20Q1\!#@h%<D!#@h/d!#@h9ZQ!#@h%c!#@h5ZQ<FQ1ZQ<i!%$UWjO1S<jO2S<kO2S<l!#@^%m!#@^8k!#@^DD!#@^4F!#@^~!#@^~!#@^,!&%q$<n!#@^Nn!#@^t!wp$o!#@^+o!#@^~!#@^Im!#@^~!#@^p}f~!#Z41!#7Z:!#<5$\Q!#7<$S<pQ2HQ<b!#<8$BQ!#;i$AQ2H!#;q%!$59N!#@aB2!%$+,S<q!#@74r!s95s!#@J&s!zg%t!$4z86!sS$u!#@R/r!#@R&v!#@R6q!#@R22YO1S<w!#@R&w!sb%xO5S<y!#@R/!vR%!s2&!#:,6<`!#:w+!#@X%!&pO$!#@Y&z!#@Y%a!#x4$!wA%!#Z%4!#@K0{!w`8O7S<|!#@N0tO2S<}!#@N2VO2Q<}!#@N3t!#@NAy!#@N'~!#@N/tO1Q<~!#@N3p!#oG,!#@Q/xO3O3S=0!#@Q&!v/$Q!#@RAv!#@RC72Q7w!#@R$<8Q;YO4S=1!#@U28NO!%$/5<^!{v+!#@R']O2S=2!sG&:^!#?^,=3O4S=!#@UC!&3C%=5!#@U8k!#B1&=6!#@UA~O2O2S=7!#BC$!#B6';!%'/+=8!yT%!#@R$C!#@R&V!#@R'B!#@R$=9!yO$!#@R4|O2S=:!#@R$!yj&!#@U$[!we'=0fX!#@V8!{6%!#@W'=0Q<k!#@W,[!#Z>,=0!#@T0wO2S=;O2S=<Q<l!sK65:!}4%2Q=<!#@T,x!#@T+w!#@T3=;!#@T1!%,|$==!#@T%==Q=;!#@T-w!#@T'=>!#@T'jQ20Q1[!#@T&j!#@T-=:!#@T8=0!tQ$FQ=9!#@T4=0Q<lQ1ZQ=>!#Z>\<uO1O1S=?O1S=@O2S=AO2S=B!#@a$=C!#@a7=A!#@aDE!#@a4G!#@a~!#@a~!#@a+=@O2O3S=D!#@aM=D!#@as!wp%E!#@a'=E!#@a~!#@aH!yB$!#@a~!#@am~!#N8$LS=!#5~&!#6|-!#6>7=7Q!#<I$\Q=8O4S=GO4S=H!#<O$CQ!#<0$B!#<0%A!$5aP!#ZMN!'9o,=I!#@[,=JO!#@n2=K!s95L!#A%%=L!{/%M!#A%562!#@y-!sl$!sR$N!#@y5!tE$!#@y/=IO1S=O!#@y%=O!sb%PO5S=Q!$5Y;!#<F4!#;='!#@s+1!#@s&O4S=R!#<c$!#<%$SQ2HQ=HO4S=T!wV%!#ZT52Q6\O1S=!#A/-=V!w}8O7S=!#ZW0=MO2S=!#ZW3{O2Q=!#ZW3=M!#A/@!v#$O4O2S=!#ZW/!s^$=Y!#A/7A!#A/5=P!#A/$Z!#A/,!%tCC=N!#A/D6Q8q!#A/%\!#A/%[!#A/3r!#A/6=5!#A/4^O2S=!#Z[,!#@8,]!#Z[D!#B`$S=!#Z[8!$P~%O4S=!#Z[A!~Q%2O2!}~%!#Bh';4!#Bh-`!#A++D!#A+&{!#A+'C!#A+%a!yL$!#A+3=WO2S=b!#A++A!#A+&Z!wb'=ZfY!#A+;!%tm-=ZQ=A!#A+,Z!#A+-!#ZZ0=OO2S=cO2S=dQ=B!sK65:!}?%2Q=d!#A++=P!#A+'!sD$!#A+1c!#A+0!sg%S=e!#A+&eQ=c!#A+,=O!#A++f!#A+&=@Q20Q1!'mB$!#<,%!#A++b!#A+9!#ZZ&=a!#A+5ZQ=BQ1ZQ=f!'7|8=FQ!~c'!~<:!#7;9!#6o-!$'{9!s>0!'iX-=!,9v4=!,9v4=i!#6|&i!#5l$jQ7DQ!&q}+!#6V-h!#6V+!sA3g!#6q21MO1S=k!#6q&k!t'%lO4S=m!#6q/!#6#$!s2&6!|+0,1qO2S=nO2S=oQ=G!#PJ&!#6I4;Q!#6A0p!#6A9!#6>0jO2S=q!#6>1=VO2Q=q!#6>3j!#6>Am!#6>'r!#6>/jO1Q=rO3dQ!&r?F!#5&$!#9@']O4S=s!v?-_Q7UQ!~p%!~n%!ua%C!ua&B!ua,!~f&IQ!&oq$!#7J/l!#7J$tQ=n!}P't!#H[1tO2S=uO2S=v!sL8!}X$kO2S=wO2S=xQ=v!sK65:!xi%2Q=xQ7Z!~C'l!~C,k!~C5w!~C2!sg$S=y!~C'yQ=w!~C/k!~C'!sm1u!sG$7[!y]$!&q,+g02A=S=z!'?'$A[p,2rag02CCQ!&r%$2S={O2S=|!zG$J!sN%CkS=}Q19f0g02DPS=~Q19g02E5S>0O2S>1O3g02EZS>2!&]%&3i2J1b!wL$JQ!t?$!zv-!+Q]$>3!t3+Q!t-$Q=|Q!t&$!+\M$Q!st-!so-D!'3b&!&eu$>4Q!+Zs$!sl+!#SZ$0O2!ss%Q>3O2S>5!sw1i2K1z!s|$K!tm%!s@$!t_2f0Q!s^3!uH0!s>+!s^+f0!sS62c!sS0O2!t+%!t@%>5!v[$G=!sD'!$-;&>4O2g02He!s?,1JQ>4!z]$Q7[Q>4!sT%!uq3!sM&=!$K2$!u73e!w83!sG5>0g02JPO6!#<_$!tv%5hO3S>6Q5;!s6%!&xI%!tO2>6Q>1O3S>7!v;0e!#KL~!#KLjp+01@p+01A!#e5'!#4,1=o!#4,%S>8!#40?!#:p3!#~E05!#J#4>9!#:%%>!%}E$>:g02L!#9e&!'tH$!#9e$5KO1S>;!#:',2!&p02!|o%!',+$3S>!'\K&!u''!w`+!#6<9!#8w/>:O2S>=!#8w2pO2Q>=!#8w2>:!#8w@>!'[S'>>!#8w-!s^$>>!#8wJ!s+/7QQ9D!#GB$=2!#zw'!#9;&!#9U/!#a:5_O2S>?!sG&:^!#F=+!#G-C!#H_%S>@!#G-8g!#H_&=o!sa0!#G'4A!#G',!#a1,!#Hd'!#;6&Ef0!x-%!ww%C!#;55!},/f0!#8A&L_S>A!#G$%B!#[{$!+>2-~O!'XP+f}!s3/|!s3/{!s3/z!s3+!+:@'!+8EM!+83'!+7#-!'\E+!+6w'!+5I-x!tM/w!s3,WQ1\fv!+5INS>BfVfp!#^\/G!#^\4I!#^\~!#^\@!#^ES1NO2S>CO3!#]e&!#]cR!#]`'1N!#]H~8!,0P$!zG/JQ1OQ2ig02NFS>DQ>!,LA$2O4!wg0H!wg5J!wg]!wd3EQ1Df1O2S>E!wn,!#b$D3O!wF'SO2S>FO3S>Gg02OlS>H!sJ'!sP'>CO3!'v7&AQ7@O1S>IO2!wz+!wxA!#@s&DQ1Jf0!t?&J!v]$!s6$NO2Q!su%!w|%!+fQ$O1!w{e!tE'T!wr+Q1m!#CG$KO3!#Bq%>!+vY$!xK'E!xK$f0O4!#BA$f1Q1Tf0O6!sI,D!xn&TO4Q!#4L'E!s;'!~<0x!~</S>Lf0fr!y30J!y35L!}t~!}tm>F!}igS!}i~!}i/E!}i,TQ2iQ>DQ>L!}d8K!wW5M!}dl!}Z[`O2S>MO3S>NQ!}U+>G!$bQ&{!}B\!t#$OQ1JQ>J!sn&!};{a!wD&<eO2S>P!}6,PQ!}6/H!}66a!}61!#sD%1a!}6/!,bX&!,uJ-nfz!}61Qf0ft!x]0M!x]5O!}6~!}6nM!}6g`!}6~!}6/H!}6,a!}6'Q!}68N!wW5P!}6~!}6B5yO3S>R!}'-N!}'&!#L5$!}'W20O2S>S!}'$O!sn&!}'z!'ws$!w9%1n!#;@$T!}0,T!}00K!}0521!}01J!#}N%1!}0/K!s;'Q6Lf0fc!x=0P!x=5R!|n~!|nA5{!|9S5}!|'~!|''K!|'+!#kg$>DQ6!#:;8Q!vl5S!|'~!|':O!{u-!+;W'AQ1~O1S>U!{}Uf0!{r$SQ!sc%!{ry!#bx&!#oj%l!{s%V!{s,V!{s0N!{s4p,1q!{t1M!#Z$%1qO4g02PSQ!#[l~!#[lhL!u/$!'tUF<^!#Vj+`O2S>W!#WQ$!s;+hO2S>X!#W^?!#Vq'=\!#Vq%Y!#Wo4jO2S>Z!#V~&!tD-bO2S>[Q=^!#W|G>?!t1&\!#W|7!s|+cO2S>]Q>@!#X1HLO2S>^!#X4&!sl+iO2S>_!s\&;!s?-aO2S>`Q=5!#XN-P!#]O0O!#XV%N!#~c,>ag02R9S>bQ!-@V%2RSS>c!s4%Q!s/~!s/8>Q1>!s/$@Q1@!sA1C!s%$rQ2J!#]|G!wg,]!wg&d!vL+22O2S>e!yo12:O2S>f!yoI!s[+0O2S>g!t0&h!y|42<O!$@~,!s<+4O2S>i!su51eO2S>!&[K%>k!z?H!s{+1O2S>!&'P%!zI?25O2S>m!tL6fO2S>n!tL&o!zgI^O2S>p!zg32;O2S>q!s\&!zg-23O2S>r!tK6dO2S>s!tK&t!{,/b!{,1a!{,&`!#eV->Q2?!#k,$=n!#57+fAf@f?!#5=-Q>pf>!-CJ-!#5N`!-D0$f4OOf!#m%,f2Q2Hf0!#bM,!,Yb$!,wM+0O3S>u!s;$!,pn+!s;$v!s;$vQ1If!yr$w!s6$pf2O1!s0$!-2d$!vd$xQ!,i\'0!#8b,S>yQ1r!#8D%!#d0$_O!-2T$2RmS>zf0!#7G'O2S>{!s~$H!sm'!-4H&Q1of1O!-4C/S>|!$<t$Q1t!xj&Q1s!s0$Q!-3t$!s$7i2L2m'pB012LO2i2M3ap!+l-$MO2i2N3fc!sD%NO2i2O2F!'jy$OO2i2P2t!#AS$PO2i2Q2t!#=[$QO2i2R2t!#;l$RO2i2S2t!#sD$SO2i2T2a7!s4$TO2i2U2a!sl%UO2i2V2a!sl%VO2i2W2a!sl%WO2i2X2a!sl%XO2i2Y2a!#gN$YO2i2Z2a!$'R$ZO2i2[2t!sB%[O2i2\2t!sB%\O2i2]2t!+$G$]p+01jQ!#6[&!#6M~!#6M~!#6M/[!}Y&}Q!#3s&!~:+9O2S>~!#6@P1oO2S?!+$$$S?1!#6@'!#3C':^Q>rQ!~p'!#5c8>h!#5H7>iQ!#6C$!#4uD]O2S?!#ml'>!+4G&;4Q>eQ>d!#4=-a!#4=0`!#4=%_!#4=Dp+02;!#4@3?2!#4@~!#4@?!#41$!#3z$!#3p2!#3e$!#3R4!~S$rQ!#3=$!~o2]!~o+]!~o>!|%$L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&XO!}q+!s-$ZO!}e+!s-$\p+01i!}Q~!}Q9!}Hw`!|K&3Q!#?p%!}H,8O2S?4!}HRnO2S?!+1k%?6!}H,!{{':^!{{/!}H9?1!}H9!~$'!}HE\O2S?7!}H+!+^b&;4Q>lQ>}!}H/`!}H1_!}H&^!}HI!#4i$!}K37!}K~!}Ku]!}K>\!}K+\!}K~!}Kap+01h!}C~!}C0!}:w!#Q\$S?8Q!#:j%!}:,7O2S?9!}:RmO2S?:!s{&!$mq+!{m+:^!{m/!}::6!}:9!}r'!}:E[O2S?<!}:'?4!sO&;4Q>gQ?3!}:/_!}:1^!}:&]!}:I9p+028!vL$!}=1<!}=~!}=u\!}=>[!}=+[!}=~!}=Y!#J-'!}9~!}0q>\Q!#:A%!|w,6O2S?=!|wRlO2S?!+Dt%??!|w+!{R+:^!{R/!|w:;!|w9!}W'!|wEZO2S?@!|w+9!|w,?0Q?8!|w/^!|w1]!|w&\!|wI!|r&+026!|w1@!xr+!|~~!|~s[!|~>Z!|~+Z!|~~!|~Qp+01c!|ry!|inYQ!#9p%Q>m!|\RkO2S?A!|\&B!|\,9!|\,!{7-!|\:?!|\9!}<'!|\EYO2S?C!|\+=!|\-5Q>\!|\/]!|\1\!|\&[!|\I!|W&+025!|\1C!#iy++020!|_~!|_qZ!|_>Y!|_+Y!|_~!|_Ip!#aM$!|Wn!#DCu=!%,g%?DQ!#9X%Q>i!|_I>Z!sa&E!|R,!{,':^!{,/!|R:B!|R8!}2+!|REXO2S?F!#N='!tv';4Q?:Q>Y!|R/\!|R1[!|R&Z!|RI!|M&+024!|R1F!|R/1op+01n!|U~!|UoY!|U>X!|U+X!|U~!|UAp!#]]$!|Me!|Dv<!#wZ%?GQ!#9@%Q>r!|DJ_!sa&H!#MG+!sQ':^!zw/!|D:E!|D9!||'!|DEWO2S?I!|D+!#rA&;4Q?>Q?D!|D/[!|D1Z!|D&Y!|DI!|?&+023!|D1I!|D0np+01mp+01l!|G~!|GmX!|G>W!|G+W!|G~!|G9p!#\T$!|?\!|6w8!{S&J!#8|&Q>e!|6JX!sa&K!|6,!zi':^!zi/!|6:H!|69!|n'!|6EVO2S?L!|6+!#x^&;4Q?AQ?G!|6/Z!|61Y!|6&X!|6I!|1&+022!|61L!|60!|1%p+01kp+01j!|9~!|9kW!|9>V!|9+V!|9~!|91p!#[K$!|1S!|$v;c!{E&M!#8`&Q>l!#L7QgO2S?!%D]%?O!|5,!zh':^!zh/!|5:K!|59!|m'!|5EUO2S?P!|5+e!sO&;4Q>ZQ?J!|5/Y!|51X!|5&W!|5I!|0&+021!|51P!|50!|0-p+01ip+01h!|8~!|8iV!|8>U!|8+U!|8~!|8%p!#Z\$!|0J!|#w<!{7&Q!#8Q&Q>g!|#@>o!{a,e!{a,!z<-!{a:O!{a9!|A'!{aETO2S?R!{a+l!{a-_Q?M!{a/X!{a1W!{a&V!{aI!{\&+020!{a1R!{a0!{\3p+01gp+0!'79$!{d~!{dcU!{d>T!{d+T!{d|!t+%!{\B!{Sv:!$<D%?SQ!#7o%Q?0!{SAk!{S,l!{S-!z-,!$,T9o!#]G8!|3'!{SESO2S?T!{S+!&V+,>XQ?Q!{S/W!{S1V!{S&U!{SI!{N&+0!+JR&!{S'T!{S0!{N9+0!$I]c+01[!{V~!{:+!{V:S!{V+S!{Vt!s|%!{N9!{Ew!#e<&UQ!$BQ%Q?5!{EAt!{E,!&vH,!yx-!{E:k!{E9!{}'!{EERO2S?V!#ef'0!{E,?NQ?S!{E/V!{E1U!{E&T!{EI!{@&+01n!{E1V!{E0!{@9+0!&me$!{EaZp+01Y!{H~!{+&!{H:R!{H+R!{Hl!st%!{@0!{7v9k!{7&WQ!$L0%Q?:!{7Ad!#dK+0!{7,!yj-!{7:t!{79!{o'!{7EQO2S?X!{7+5!{7,>nQ?U!{7/U!{71T!{7&S!{7H!{2'+01m!{71X!{70!{29+0!&\9$!{7aYp+01Xp+01W!{:~R!{:>Q!{:+Q!{:d!sl%>b!{%y!%5,$S?YQ!$Q@%Q?>!{%A}!{%,5!{%,!y\-!{%:d!#H-8!{a'!{%EPO2S?Z!{%+:!{%-jQ?W!{%/T!{%1S!{%&R!{%I!#ba,!{%1Z!{%0!z|9+0!&Jk$!{%a!z|%p+01Vp+01U!{+|Q!{+>P!{++P!{+\!sd%>b!zsf>@!$]p&Q?A!zb@?3!zb,:!zb-!y=,!zb:}!#6e8!{B'!zbEOO2S?[!zb+>!zb-sQ?!#t2/S!zb1R!zb&Q!zbI!#a5-!zb0[!zb0!z]9+01a!zbe!z]-p+01TOO!uM2!zeV!$[3$p!#>q,!zp4P!zp>O!zp+O!zpT!s\%!#>r/!z_R=^!$V&&Q>Z!z_A8!z_,>!z_-!y:,!#WK93!z_9!{?'!z_ENO2S?\!z_+A!z_-!$kq&!z_'R!z_1Q!z_&P!z_I!#__-!z_0\!z_0!zZ9+01`!z_e!zZ-p!yh$O!uM:!zbI!sT$!ze3R!ze;O!ze>N!ze+N!zeLp+01@!z]$!zTS5!$S6&Q>_!#=q@\!zT,A!zT-!y/,!zT:8!zT9!{4'!zTEMO2S?]!#VL'Z!zT-!$tE+!zT%Q!x,1P!zT&O!zTI!#^R-!zT0]!zT0!zO9+01_!zTe!zO-p!yW$O!uM:!zTMP!zT3Q!zT;N!zT/!$ix7p+01AO!$i{/!zz0M!zz+M!zzD!t@$Q5P!zi&>a!wa?!#Z`-!wa/>^!wa0!w\9+01^!wae!w\-p!vd$!#@M&!wa/!$yJ5O3S?^!vD$!$oV'!sH$O3S?_!s>$!$oY'!s>+`!s>$v!%%<&O2S?a!x@,O!x@3PO2S?b!~U$!%%p0!$oh%?c!xY,!sC%!|e'd!x_$z!sX&!vh&O2S?e!xr+!st'!xu2@!xu1S?f!xx0L!xx+L!xx&S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2Q2c!y'%O2Q?^eQ5PQ?_Q?ofn!s1$`Q?nfj!s1$aQ?mfrQ5P!v;-?lfw!sC$bQ?kfv!s1$cQ?jf0!s1$dQ?ify!s1$eQ?h!sb$!u`+!%~a0!&&j1!s8/2Q=?!%_+2!s$/!%VJ,!07t2!t7%4JQ2;O4fVfUO4Q?e!u\%fQ?gfxfu!#5,&!s$S!%-s~!%-sfQ>aOMeO5i2^2STpB212^!s+$Fi2_4FRhi!s4$_!s@1`3PAD!s3$`!s?1a3DIG!s3$a!s?1b3LOW!s3$bODi2c3sfE!s5$cODODi2d3sf!%3a$dOD!s-~!s-,!tM%!,ov/n0112J01!-&[$f0!%6#%!sP%JOD!sx;!,w$~!,w$ihfi!/Uy-H!/863!/81P!+ep&fhO2!/_e:OOflQ2FfkQ2Hfj!#7$,4ei2e2LU!v[$ei2f3LZB!s3$fi2g4SSP!#:2$gi2h4SSP!$zZ$h!,rh$!,rf'10121!,|;,Fi2i3VAA!s3$i!sSEj2BY!s2$j!sRC!s+$^!sL+1!sL>_!sLCi2k2WM!s2$k!sREl2MU!s2$l!sREm2MI!s2$m!sR=i2n2Hr!sL$ni2o3FOK!s3$oi2p3FR!tf%pi2q3APC!s3$qi2r2HS!s2$!s_%`!s+$!/N`$bi2s2F!tE%si2t2_!,y\$!%%Z$Mi2u3pad!s3$ui2v4dig!/'x$vi2w4j128!s4$wi2x3ahi!s3$xi2y3alo!s3$yi2z4l10!,x%$zi2{3plp!s3${i2|2pl!s2$|i2}2z!tb%}i2~3s2!t6%~i303pfxpB0130i311!u;$31i322s!tu$3!z'%Gi332fc!s8$!%&C$Oi343x3!z<$34i353x3!w4$35i363x29!s3$6i373x!u@%37i383x27!s3$8i393x!%F~$39i3:3x!%C,$3:i3;3x24!s3$;i3<3x2!tC$3<i3=3x2!tb$3=i3>3x2!tP%>i3?3x!-+b$3?i3@3x1!tC%@i3A3x1!tC%Ai3B3x1!tC%Bi3C3x1!tC%Ci3D3x1!tC%Di3E3x1!tC%Ei3F3x1!tC%Fi3G3x1!tC%Gi3H3x1!tC%Hi3I2x!ul%Ii3J2x!tN%Ji3K2x!tM%Ki3L2x!tL%Li3M2x!tK%Mi3N2!/K\$3Ng02T^!#5|72RB!#6%'3!0VN~!0VNzUeo").
Qed.
End PrintfCore.
End CANSEC1.
