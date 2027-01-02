(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]










 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Pf Require Import Printf_zfacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_printf_core_cvu () := KReplay.lz_vm "#$]9I47Corelib4Init9Datatypes3nat00C;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU2PfDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!tk+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vt<6option00I!uQ=Z!sD/!sf24list00I:!w]U6C!wD$7P!wW$L<!s-%_model4parg!tE?bool!x|y7ctx_all!tJ=uni!zHz4finvC9!t#U3Lib4Step8rw_cellsC:!tm]5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3add!{v>Z03!v@w8lo!uV&!}d@7Z_to_bv!to@1K!{<A2I!wPZ5Cells4cell00K!skf5K!#5l?2!sEA!u^C1!tqg1!y?=mul!wN@2!sa<2le!y[b>!y[+iface8args_ok3C!t_+5Lists7ListDef5skipn!t_<6to_natI!sd:6Forall!#4g>prod!#3Cc!uL2<fpcall_stmt3C!#71q8fp_calls!~,w3sfx!#5FZ2FP4frm!#7/w3Fok!x225Logic3and00!u%W4Spec6Prelim7zlength!{_>t!t2W!x6&5FmtFp7INT_MAX!u>82or!zd4!s@&eq!#@w-!#<g72!sFB!~k>pow!x_[3Mem7mem_!#;k]5Frame5munch!yOw1W!thbwmono!#<$whi!#<$%!to`3stk!x/_8bytes_a!{F_<F_fmt_fp_lib2zb!vMb9F_pop_arg7va_area!#As^:F_syscalls7got_ssp!suj9ssp_guard!#4-[5Monad5implM!skcmbind!#9dsconv_int!t#s:dec_digits!t%s;!|{&loop!#J4wPOST!}&[6MState2MS!~VbmkR!#7|<b2z!sC=sub!#8~;!#Q6&2!tl[8PropExec7seg_rom!wHw9zb_!#=H%!u?<!sF&!#5qZArr;u64s_!sne4u64s!tw23Nat3mul!s~[7SysStep=impl_from_evt!#M7[Nodes4node!#B'X!sk,7at_node!#W$V!sl$ITree3Exc3exc!t\^!sn$5epost!y;<3f!sC?snd!{l\StepFast;sf_evt_stepI!#\49?!s<2>Riscv!sE+=machine_state!v0c4implK!#_AC1!#T~@D!#T~%_obligation_1K!#^d?5Instr5instr07!sRHmsize04K!#_dG4tree02!sSO1!#5]C1C!wzY<write_to_mem!#B}^2wa!#R[<of_nat!tqK6BvBase=!x%$le_bytesK!#K9:!up[:fetch_word!shZ8is_ecallI!yfM!#M7=prod!uD=!y,&DecodeC:d!s-$_any!~Xd@sf_inst!#U_$ore!|`A6bv_add!#h8H4sext!svA;bv_unsigne!s{B3Sem2w0K!wtY>!#4L&result01I!t;D4core00K!sOJ1!wQdAsf!wI%8_direct0!syd=sf_addr_ztobvC!|T78eq_trans!#B%c9b_add!xb$!sqZ4StepD!x~'_!#7d&!z/$!u167f_equal!sC86eq_sym!#4E;9add_assoc!w+d6!w+$!xoe7sf_refl!v]`>!#l9&_bou!#>Y\!#e{$:!sp%size!xBa!#Yv%!{F%_c!#7{<4Tru!|[^!t<$A!uy+!t=%ok!u|a5c!uw_!sj%7cell!#WfY!sl,6!vX%!y7jwrit!uMb8!uM$updC4!|v&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkre!~}98if!|{&!t7Bmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#5B8iff!#4~64Znat5Nat2Z7inj!v3$!sI'5!sH$8PeanoNa!#O3+!siB!sIA9is_nonneg!#6Y;>pow_po!sN'I!~F=0!sj<:pow!sf+!vS4:ZM!v^,!s_$!zx$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op203!spE!sIF!#mE=unit!vAH3!wL<8B!sJ&C!yu@CZ!sT$Checker_sound!sXA=!sX0C!z1<4f!xt9!vn65!vKE7!#7nZ3Tac5dfact!#DM;ind_rK!uk@!}<02!uLD5Psatz06!sOK2!tLN!y,7!~D,3!sD@!{iF4!z4F6!wS\Mem3le8!sf_:!#aA$_!sm_Tac?!#C1%tx_introK!sr^4ib!#5%$!yw63and!#Cv\!z|$ib!#Ci]3Tac9!ub+!sl[9StoreFastF!#tX&!#B=$_other_n!#>8A;!#AV%_rev!sQB8or!#AY$!#3BH1!uIe@!#D`'frame_n!w2_B!ss2lit!#kBv:sink!#Wx%!uwd=munch!x?&n!#@^75Fals!#c}^Frame6inside!ska;wmono!#IT`!ur,;stk!up'!#diM!#5Y[!#Rl'?!#]0,load!#\7@:bv_extract!$8D=N!#agL!#bf%@!#ba&_to!#ae?!#^909bvmap_set!u~hload!#[\&!sw\!#uI'v_auipc!#f0<shiftl!w7A9bv_!#`F%!t_Z4!uX$!#[46_r!tJEconca!v'fb!v'%!{AN2!xAd8sf_congT!tDN8!sRHaluop!#gnB3Sem5alu64!v]d8alu_addi!spd6v!sn`!$$?%6w0_lit!vvN3!x<l!#a7hbtg!#dn\!wY$evt_done!#<Ev;implM_eq_m!$Bxw7pfx_sub!#<R2Peano2le00!$$06add!#WX=6inj_le!#Xe?!shA7inj_!$Q//!$HO81!$[nyCV_U".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [pf sink3] transport tactics patched for the third sink region *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".  (* the [Local Notation] re-bindings below *)
(* [psegs] : F_printf_iface's Notation = psegs *)

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt3 Fp B BS D DS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt3 Fp B BS D DS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.            (* spec 2026-09: the stack lies below TASK_SIZE = 2^47 *)
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  (** memory layout: the format is static data below [STATIC_SPLIT]; the FILE and the sink
      buffer lie either below the stack (static FILEs) or inside the callers' frames between the
      va_list cell [AP] and the argument area [VA]; AP and VA are in the callers' frames. *)
  Hypothesis HA : (A + zlength fmt <= AddrU.seg1_lo)%Z.          (* STATIC_SPLIT =        : end of the r-- window of this image [lane P] *)
  (* a static FILE lies between the GOT's guard-pointer slot and __stack_chk_guard; a static
     buffer above the guard; otherwise both are in the callers' frames *)
  Hypothesis SEP_F : ((AddrU.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrU.d___stack_chk_guard) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrU.d___sysinfo <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  (* [comment removed for export]
 *)
  Hypothesis SEP_D : ((AddrU.d___sysinfo <= D /\ D + DS <= lo) \/ (AP + 8 <= D /\ D + DS <= VA) \/ (AP + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47))%Z.
  Hypothesis DS0 : (0 <= DS)%Z.


  (** the shared section-level names of Ref/F_printf_core_common.v, instantiated on this Section *)
  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W Fp B BS D DS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS D DS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS D DS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS D DS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq q gp tp lo LO GLO QHI).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS D DS SINK TOPOK OUT TOK HOUT q gp tp lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP VAHI BS0 SEP_D DS0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS D DS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP SEP_D).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS D DS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS D DS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  (** the section-local tactics (Ltac definitions do not survive [End]; re-declared per file) *)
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
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LT;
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
  Ltac mk_finv := unfold finv, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W, hi_cells, got_ssp, ssp_guard, va_area;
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
        (* normalise the address sum left-nested as the stepper computes it *)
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
  (** ---- SINK in the store / call bookkeeping: Lib/StoreFast's fast transports + [SINK] cases
      (build-time tuning; same transported / dropped hypotheses as Lib/Tac's versions) ---- *)
  Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | exact Ha | rewrite Hn; exact Hl | rewrite Hn; tslia | rewrite Hn; tslia | rewrite Hn; tslia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
  Local Ltac transport_call_extra segs W m m' MU WM ::=
    repeat match goal with
    | H : SINK m ?st |- _ =>
        first [ eapply (sink_call W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil | repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil ]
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
        [ match goal with H : rw_cells _ _ AddrU.a___init_ssp_1 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ AddrU.d___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | | | ]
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length prefix) as LP;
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

  Hypothesis HS_FMTU : S_FMTU.

  (* NEEDS: S_FMTU *)
  Lemma L_CV_U : S_CV_U.
  Proof using GLO HA HAP HS_FMTU HVA LO QHI SEP_B SEP_F SFR SEP_D DS0.
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_cvu ()) [] "#+{@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,1Dp,2DSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OWg001jS11g002MS12g002kS13Q!s%1g003PS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Ug0045Q!tM$4aS1<!tD$!t<&=O1S1>Q1;O2S1?Q11Q12Q!tC%@O1S1A!sf%5FS1B!sD'6!sa%CO1pB1!x<$D!x7$g005hS1EQ!s%$g006FS1Fg006fS1GO1Q!sA-8=S1H!s4$!u#5FQ1CO1S1IQ!s%$g008]!x_~!x_jOLS1Jg00:9S1Kg00:YS1L!{B<!uD+!u:m!u0PfDOLg00<2S1Mg00=8S1NfEg00>@S1Op,1qg00>]S1P!zk2Q1<!xp$S1QO1!s$,S1RO2S1Sg00?;S1T!t@&!{v-:f9f8f7f6g00@XS1UQ1:g00A>S1VO2S1WQ!s9$f;O2f5f4O<O4Q1MQ1NfFQ!t`%Q!t[0<!s21!{6&XO1S1YO1S1Z!tk/[O2S1\g00A\S1]g00B<S1^g00CAS1_g00DFS1`Q!s%gg00DeS1a!tG%bO1S1cO1S1dO1S1e!t_'fO1S1g!v`/!s$5S1hf4O2g00EDS1iQ1^O1O3S1j!v8+G!v88!v/%<Q!~;%kO1S1lO1S1m!s}'nO1S1oO2S1pQ1]Q1^Q1_!u`V!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,h!|TA!s$~!s$ZS1q!sKE!s$QS1r!sKE!s$~!s$vS1sf4O2Q!#5O,tO4!#DD%fHfGO2!#5\%Ip,2AP!#4x$g00EdS1u!#9C$Q1Op,2VAg00FiS1vg00GFS1w!#:`%xfFO2!s$$1!t5,O4g00GdS1yQ1VfGO2g00H@S1z!#=b<!#<g'1q!tY$g00IWS1{!#Ar$J5S1|fHO1!#<j&O3fFO!s@$US1}g00K6S1~Q!s%,EQ1EO2S20!s-$!s',S21g00KV!#G]O!#GW$O9S22g00M1S23fbg00NJS24!#>]$fJO2fGO3O3g00ObS25fNO1g00PbS26p,1FfP!u~$R:S27Q!v8%MO2Q1yfMg00RUS28Q1E!st%O2S29O2O2Q!sR+JO2S2:g00S]S2;fJQ1w!#?=3!s%59!xu$2<O1S2=!y762>!t4'2:Q1yfJg00T9S2?!tK1N!tw%NQ!s?%g00UBS2@Q27g00U\S2AQ1H!sc$V6S2BO3Q2AQ1EfKQ1P!#?>$3!t4&!sO,VS2CO3!t2,K!t2%K!t2&!tf-2;!sX$W6S2D!um'!#@:$2E!s6$9O1S2FO2S2GO2O2f@Q!#De~!#DebUOL!vW%WSS2HQ1NfV!ua$g00XWS2Ig00Y[!u5<!|-$lo!s~$O8S2J!tM$fV!vi$g00[1S2KQ1N!s=/!~C&V!#@y@!vq&LO1S2MO1S2N!s7%OO1S2PO2S2Qg00\5!va&!v]m!vS&O>S2RO4!u=%]RS2S!u'$!ue$Q1S!s@'^TS2T!s@&1Ag00_YS2U!|F&1!sL'`dS2V!sc$!w@,!v&0g00b5S2W!#CD&!#5E%g00cDS2X!#5#0S2Y!#D_'VQ2X!s[+!u3,!sT0ZO4!{&'!s$%g00dUS2[p,2StQ1N!#O$$eZS2\!s9&!#O;%f_S2]!#4K%3OUTfSfQfPfOfNfM!t0$EO1g00h8S2^fMO1O:!s^%iSS2_!s^-!#4c&fnQ!#4Q'VO2fSf0O7i204cnt'pB0120O5!v+$joS2`!#5mG!#PU~,1F!|^82APOLS2ag00lHS2bg00mJS2cfk!#:E&SO2S2d!tc,!x>+nLS2efNO1O2fjfi!sV'w!#Ln&<Q15O1S2f!{U%gO1O2S2h!sN1!s%s2LO!#=I7O1S2i!sA;!sI,jO1S2kO2S2lfhfgfffefdfcfbfa!un,iS2mQ2kfSO2O2!#P%%!vD$n!s3%!xV$O2S2o!#>%,1AfU!sV-PO2f`!s2&QO2S2!vv&fOO2S2qf_f^f]f\f[fZOOfY!vS-!#3g4!s5/!s+%!#Me&2r!s,%s!s6'tO1S2u!uh+2S2vfXg00oFS2wQ1;O1S2xfWg00ohS2yQ1NO1O7O7fAQ!#6Q$X!#94%IQ!#5x&Y!~]%!#5s,Y!~o/YQ2QQ!#4-%Q!#4%$Y!#4%/Q!#3|$Yp,1AQ!#3w1Q2V!sT$!#3r8YQ2WQ!#3H,YQ2XQ!#3&4!t~2Z!t~4Z!s{/Z!t~5Z!t~7Z!t~;Z!t~<Z!t~2Z!t~7Q!#4{/Q!#4v/Q!#4q0WfUfTfSfRfQ!#4q&Q2^fQ!#4l%Q!#4g8r!#4g+ZO2S2zfWf0O7!#4b'ZQ2aQ2bQ2cfoQ!~W5Q2efR!yQ%{fnfmQ2hQ2lflfkfjfi!|C'!sR'!|6$WO2O2S2|!{H&WO2S2}Q!|+3Y!sL%~!sL&TO2S30fd!s5&UO2S31Q2n!}C%f`f_f^OOf]Q2vf\Q2xf[Q!zn/0!xa/\!xa4]!w^/]!xa5]!xa7]!xa;]!xa<]!xa2]!xa9!tj0^!sg/^!tj5^!tj7^!tj;^!tj<^!tj2^!tj5!zKN[fYfXfWfVfU!zK/U!zKAv!zK,^O2f[!zH0^!zH,s!zH:VO1O2frfq!zE&pfofnfm!zM'!zE0[O!#6}+[O2S32!zB4]!sI-XO2f!#:K%fYO2Q2}!#8^-OOfaQ2vf`Q2xf_!z93!x;,`!w8/a!x;5a!x;7a!x;;a!x;<a!x;2a!x;7!sS'b!tV5b!tV7b!tV;b!tV<b!tV2b!tV3!yiN_!#;H&fY!yi/Y!yiAz!yi,bO2f_!yi0b!yi,w!yi:Z!yi$vfu!yi&tfsfrfq!yq'!yi0_!yF-_O2S33!yi4a!sI-\O2fl!s2&]O2Q32!#64-OOfeQ2vfdQ2xfc!yi2!vl%d!x#5e!x#7e!x#;e!x#<e!x#2e!x#5!tA'f!tA7f!tA;f!tA<f!tA2f!tA1!y@Nc!#8`&f]!y@/]!y@A~!y@,fO2fc!y@0f!y@,{!y@:^!y@$zfy!y@&xfwfvfu!yH'!y@0c!xu-cO2S34!y@4e!sI-`O2f!#D@&aO2Q33!#5/-OOfiQ2vfhQ2xfg!#4'2!wj$h!wj7i!wj;i!wj<i!wj2i!wj3!t&'j!t&;j!t&<j!t&2j!t&/!xlNg!#Hs-!xl,a!xl@p+01C!xo,jO2fg!xo0j!xo+p+01@!xr:b!xr$~f}!xr&|f{fzfy!xz'!xr0g!xO-gO2S35!xr4i!sI-dO2ft!s2&eO2Q34!#48-OOfmQ2vflQ2xfk!xr3!wY$l!wY;m!wY<m!wY2m!wY1!sd$n!sd<n!sd2n!sd,!x=Nk!#Du-!x=,e!x=DG!x=,nO2fk!x=0n!x=0D!x=:fO1O2!y1$p+01B!xC%p+01A!xs$f~f}!xQ'!xI0k!w~-kO2S36!xI4m!sI-hO2fx!s2&iO2Q35!#3A-OOfqQ2vfpQ2xfo!xI3Vfp!wG<q!wG2q!wG/!sK'r!sK2r!sK'!wjNo!#BB-!wj,i!wjDK!wj,rO2fo!wj0r!wj0H!wj:j!wj'Gp+01F!wj,E!xH$!x+,!w~1!wv0o!wS-oO2S37!wv4q!sI-lO2f!#L,&mO2Q36!~E/OOfuQ2vftQ2xfs!#=O7t!w:2u!w:'g0111!}W'Q2AQ10g012OS38Q1C!}s/2S39Q3!#iB/3:O3S3;g012oS3<!y$+!so&!sT$Cg0147S3=!sD,O2S3>g0158Q1f!sK$;!sC+2S3?O2S3@O3S3Ap,7HS_FMTUp+01Op+01NO2!$1LC!s%1?Q1AQ!$0V%!yc&1EQ1FQ!$0G/Q!$0B%F!yc%1!$0M4!$0B%Q1JQ1K!#hX~!#hXcEOL!xV&FQ1SQ!$,I69f8f7!zQ'8Q1Ef;O2O2f6Q!$,D'<!$,D3GQ1\Q!$&B,HQ1pQ!#t%-IfHO!#t%&J!#t%,Q!#s|2Q1vQ1xfG!#=\$!#sj0!#mN%!sp$!#s`MQ1{!wm$|fI!#sV/GO;Q1}Q21Q22Q23p+02>!~c,KO2fHO3O3Q25fOO1Q!#r3%QO2Q1D!#\c%0O2S3B!#:t%1fFQ2UfGO1O4!$7K$i212m'pB1121Q1}!#4_&!#og&!sd$CQ2;f0Q1wQ2<O1S3DO2O2i221cpB0122S3EfFO3!sY&FO2!s0$OfG!wd&H!~l%!#rz=n!#b-53!so&!sj%IO2Q2EO!#r^,S!sE$fSQ!#tD2PO2S3GQ2;fPQ!#sR+3GQ1yfPQ!#sM2T!sm%T!s?+@Q2!#rr&PQ!#s>,Q!#s>8PQ!#s90!wC$yfQ!#s91!t_+!yM$!#]?XfP!#]9Dp+02MQ!#]/>l!#8i02{fkfj!#8W$Q2p!#>~$!{W'!wy%=O1S3HO1S3IO2S3JfffeQ2qQ2|Q!#\z$2~Q30fdQ!#\S8!sr03!#hI9!$$v7S3KO2S3L!#];5!z|%!s+~!s+H2!|P$33pad!|Q$3i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:3pfx!s3$:i2;4PFXA!s4$;i2<6prefi!sD%<i2=1!s1%=i2>2x!t%%>i2?1!s1%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u%&B!s+$2i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vC&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x23!s3$Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!sM%Ri2S3x12!s3$Si2T3x1!t]%Ti2U2x!t5%Ui2V2x!sr%Vi2W2x!sJ%Wg015Og016]S3MQ1Ng017bS3N!zC$g018h!$']$!}=$O2S3OO1S3P!~,@u!#KN+!#D'-oO1O:S3Q!~6?1Q!#8I+xO2fu!~@,S3RfxO6g01:0Q3OQ3OQ!#v6~!#v6dg01;4!vY'f0O3g01;Q!s7/ON!uQ$?O2S3S!#FW+N!#FW9p!#By$Tp+01Mp+01L!#FZ+Kp+01Jp+01Ip+01Hp!#F~'p!#Fx'!#F`/uO2O2S3U!#?3%uO2S3V!#Fc3w!sL%!#?Y&rO2S3Xp+01C!s8&sO2S3!#t,%fqO2S3Zp!#H&4f|OOS3[f{Q2vfzQ2xfy!#5?+S3\g01;nS3]!z?%=;S3^g01>BS3_Q!zU$Q!zP&Q!z9Bv!#_u+!z9/p!#K>CR!z6,yO2fv!z6,fyO6Q3!#}V%X3ms!#}U$XQ!uF9g01?ES3`Q1@!#zb,!#w%1!#wG1<Q2fO1S3a!#8o6!#8u&bg01?hS3cQ1@Q3bO2O3S3dg01@[g01AGS3eQ3`Q1>Q2EQ3c!s/%O2O3!s<&1V!s<&1V!s<+2Q1YO1S3f!ty$ZO1S3gQ3cQ3fQ3g!t0%hO4S3i!sF$5O1S3jQ2bg01B3S3kQ1;Q!s+@g01B`!#y,$3lg01CMS3mQ1;f|O2Q3lO4Q!s5$!zf$O2S3n!s;2LO2S3o!sx'l!s?,C!sf&S3p!sV+,2gpO2S3q!tV1!s\&Q3V!tB4JO2S3r!t,6A!t,+sO4!sX/NO2S3t!ue7!sd-D!sd+u!tJ&2lO2S3v!ta4Z!sP&!t1'Q3TO2!u5:W!u54HO2S3w!sO2f~!tL+xO4!t%$2x!wl=!u,-E!s_+y!u,'hO2S3z!tY4Y!sP+{!wD-t!wD$|!u592o!sZ+}!tA,IO2S3~!tZ6@!sT'40!v<-2dO2S41!u>>Q3U!vE4KO2S42!t36B!t3+3!sV/MO2S44!t,:X!sZ+5!sX,GO2S46!wO3}!sQ+7!wO%O4f{!#DX5!$&N/48fzQ2xg01CoS49fyg01E3Q1OQ1Sg01F2S4:Q1hO1S4;O2S4<O1S4=g01FRS4>Q1f!~=&S4?!#6`,4@g01GOS4AQ1BQ1AO1S4B!tu$AQ3!vs$CO2Q2AQ4Bg01GiS4DQ1NQ2vO2Q4CO3dQ4AQ1HQ2BO2S4E!#J5$g01HkS4FQ3dO1Q2B!sM'BQ1~g01IkS4G!$CB$4HO1S4IQ3mQ4Hg01JWS4JQ!sD$Q3iQ3jO4O2S4K!tR&Ig01K7S4L!t$%4KO3dg01Kh!tb$!uK%!v7$M:S4MQ1:Q2dg01M_S4NQ3fQ1:Q3hO3O3S4OQ1fQ!v6$g01NJS4PQ1:g01O4S4QO2O2Q4?Q1Dg01OYS4R!u0%PaS4SQ1DO2S4TQ4JQ!s4$g01QJS4U!|Z=!s+$47Q46!z@%44Q3uO4Q!#4@:!#;{$v!tU$!sW%2Q43!#3w0O!~n3yQ3vQ45!{z+!#>\'qO1!sp%!t9<!#=k&x!#Nq%!|5%~Q!|r%!#3/D!#7D&z!u?9tO2S4V!#5$,!~i+}Q3rQ!#6I%!}uA!#@0-v!tu0oQ!#89$!#6{'{Q3wQ!#5:&O4f|Q!xz&v!sl&3jO2S4WO3f{Q2xO5f0O4O2pB012=Q4RQ3^Q4@O2S4Xg01R3Q1NfyQ1S!#X`'fnO1!s3,m!s3/l!s3/k!s3/j!s3-!~J-<!#>+,3!s2v<Q2j!#>g%4Y!#?&:!s$J2O1S4Z!u<:!s%P3!sPK!u&i[!$Ce,3nla!wQ-!$hv%!wb3!$@-$!sc$\!w}=!#C=1!s2-2g!t`A]!s{-WO1S4^!t47!#D?4!t7/!vi5XO1S4_O1S4`O!x`$!#Df3S4b!s3/c!t\%d!tK=!tE2!s2V!x0W!td$e!td,37!|Y/i!s3,_Q1hfhO!$X`,!s$CS4fQ1h!}U'4Ofc!#::&^O1Q3m!}r,!#8T$AQ10Q1fO2g01SFS4gQ4O!$kB:8!u9,S4hO2S4iQ4<g01TUS4jQ1;!sb$!#6p%Q1SQ3gO2S4kO2S4!$'e%Q4iO2Q!sS54P!#:m$O2S4m!#HR$2Q4lg01U3S4nQ2dQ3fQ3hO3g01V>S4o!t-'O6g01WPS4p!#j:&UQ1:O1S4qQ4k!uA+OQ1R!s~&S4rg01WmS4sQ1EQ4rQ4kg01XIS4t!sS%!sP$3O4O6!t+$XlS4u!s@$4hQ1RQ1h!vV$EQ4hO2O5O5O;g01Z4S4vQ4XO1!s5$[=!#6W'4ffcO5!#a}'!$Iq$4w!#dx$!sG$:g01\IQ4f!y5%!#b$%g01]RQ1NfzQ4=Q4^fQg01^dS4xg01_@!s@%!#7_-o!y]/!#7lS!#5R'!#3WM!#3E'!~Q+!~I+!},+!{P/!#;x$pO2S4y!#959!{Z$i!{ZQz!{Z&lO1g01`OS4{Q4^O1fd!{d8l!#EI$|!#BV$!sE&g01aSS4}Q!st$O2Q4|O3e!|0&4{!s^'1O2O:O7!#kH$Q49!wc$g01bY!t@$S4~O3!x%$c^Q1Nf{!wg0p!uj/!wtT!wg~!wg+3Z!y39!w]%j!w]P50!w]&mO1Q4^fe!wS8m!wS$51!wS0Q4}Q!se$O2Q51!wN3!$NE$2Q4xO;!#r4$Q49f{!|4$~O3!#JQ$dj!sh%Q4^O3O4!}i':!#xL$Q4~O2S52O1S53!tI&EQ53Q1xO3g01f1S54Q27Q!}^1Q1rO1S55O2S56!}]$S57O2S58!sR3!#;#-!#X/+S59!~=&S5:O2S5;g01fXQ4wQ5!sf2Ef0!#C:%59O1S5<O2S5=!sb$g01gAQ4w!s%$Ap-0Q4w!u:$!s1%Q4wO3e!u=$ggS5>!#[x%1y!s{/!s4$Q1Eg01hLS5?Q1yf1f0O2S5@O1i2Y1y!sP$Y!sV%S5AQ56Q5=g01hjS5BQ!#z?+!s%+O!t/0!s19O!sS&!wU$g01iP!tV+j3Q1O!tS%!#F0'Fi2Z1n!s1$ZS5C!v8$S!x:&1SO2S5DQ55Q5<g01jWS5EQ10!t`,4:!wz$!tX90!y%+f0O1!#GH&S5FQ1rQ59!sD&59O2O<OBQ2GQ2G!s;&2G!yI+!s=$O3eS5GO<O6S5Hf3O4Q5;Q54Q3A!sL&4:Q3>O1S5I!#yX$!s7$?O1S5JO2S5KO3S5LQ5>!u4&2AQ10O1Q4:!sf%O1!s?$0g01k<!sy+f1!sI$!u4$!#tx$0!v\$3g01kY!vg&3!x41MQ3>Q5I!uS'IO2Q3@Q5KQ5B!t1%!v^/g01l<!vc&4:Q1vg01l\Q1f!u8$!wJ%xO2S5NQ3?Q5J!s|'JO2OBS5OO<S5Pf6O4Q5L!v,$;!v,-!{;$Q!s1$:O1S5RO3S5S!uz@5MQ39Q5Q!t6'QO2Q3:Q5R!s7'RO2O<S5Tf8O4Q5Sg01m?S5U!t0&V!#<n%5RO2S5WQ5U!wJ&X!s?'!wS$Y!s?$!tm$Z!s?'QO2S5[!s?$!x5$\!s?'IO2S5]Q5UQ!#3R$^!s?'3O2S5_g01mdS5`Q!$lh%<Q1lO1S5aO1S5bO2S5cQ2;Q1VQ2EO2S5d!se'bO2!s?'DQ2E!s7$S5eO2!#tS-S5f!sV&!sd%gg01nLS5hg01nhS5i!s`%f1!xt$000i2[2Ha!xz$[S5jQ5gQ5h!tA'!t'/!sF$kQ!u/%2FO2S5lQ!tl+2F!tl,G!ta3m!s|&!tL%2F!tL,!tF'n!tF0!sh0!sF$op-!zB%ig01oLS5pO1Q1FQ5pO1g0208S5qQ1Ef1O2S5rg020VS5s!$h9%214S5tg021XS5u!s;'2CS5vQ1KQ1Kg022bS5wg023BS5xQ!sL&Q!sG'Q!sB%fS5y!sB:4JS5z!|-$255S5{!t{$VO2S5|g025XS5}g026?S5~!sL%6bS6!uI%4O2S61Q!sZ&RO2S62O3S63O4g027ES64O7g027eS65!tM7f3O6O7Q2wQ1KO1Q!tr9Q!tm$Q5|Q5}Q!tS$Q63!tC&3gO2S66O3S67O4Q64O7O8g028I!sp,wO2S6!s;$kf0f!#JE$HQ2CO2S69!#^D&29]f0f2O2Q2CO3dg02:I!v$%f1O3O4S6:i2\4__ffpB212\i2]8__varmap!s8$]i2^5__wit!s5$^i2_4__x1!y?$_i2`4__p!s4%`!y&&!#Gk+Of0!v_&;O2f1!$,p%VQ1OQ1Of1!sB$!uc&<!yx0_!s+$`f0Q5:p,1qf<O3i2a7__arith!tY$ai2b8__sat129!s8$bi2c!s8&30!s8$ci2d!s8'1!s8$di2e!s8'2!s8$ei2f5cstr3!s5$fi2g!s5$!sD%gi2h!s5$!se%hi2i!s5$!t-%ii2j4cstr!s4$ji2k4LZB!sB%ki2l3LU!s3%li2m3H!s@&m!u}&4<O2S6=Q54Q6=!s:'kO2S6>Q!#>Q<5A!va$V!#8+&VO2S6?Q4<!#?|43gO1S6@O2S6AQ!#>N^!#=l'5DQ4;Q6@Q!#=\M5FQ1hQ3g!u#&3g!#=D$S6BO<S6Cf0O4Q6>Q54Q58Q5;Q5Hf5!#=5-5LQ5P!#8}$!#:A&5SQ5Tf:O4!s0$VQ5WQ5XQ5YQ5ZQ5[Q5\Q5]Q5^Q5_Q5cQ5fQ5jQ5kQ5lQ5mQ5nQ5o!u-$iQ!#4f-Q5rQ!#4R%Q5t!}j9!~%?61g02:hS6Dg02;OS6!v8$!~0%2EO2S6FQ12Q5a!$9b%64!#3'K!~}%7!#4B&xO2S6GO3S6HQ5}Q!t7%6FQ1:O3S6I!#39'Q68Q6:!~8%!~+%!}{%!}s%!tf$;f0Q5e!$8B&Q6<!t+$!#8@2_f0!$?=%QHIO!|$%a!}&%!|v%!|j%!|^%!|U%!|L%!|C%!|:%!|2%!|&%!{{%!{t%i2n6Ha_st!|+%n!tY&4!tY%S6J!#H[$6KQ!#Ud$!#V-/4;!#W-$<Q!#Up+4;!#52$Lg02<2S6M!#@a&<Q4iO3S6NO1S6OQ3mQ20Q4J!{,'!#^-4!s+2!s/-4_O!#[{41S6P!s3/Q!sz1<Q!#^:/6RO4O2S6SQ1BQ20O1g02=4S6T!#[6$Q10Q2@!v',!#G&&Q6!$:B$Q6R!#3H%U!#G?%ZQ54Q6K!sY'k!v^&!#=V$S6W!#3[@6J!xo$A!xo%!#34a4<Q6AQ6BQ1xQ1xQ5N!#Hl'5GO<S6Xf2O4Q6W!#5R%6>Q6Cf4!~g59!~g5<!~g5>!~g^!#@W&EQ1]Q5pg02=RS6Yg02>>S6Z!#>[$>gS6[!sJ$bO2S6\Q!s?$Q!s:&`Q1aO1O2S6]!s9'aO2S6^O3O3S6_g02?PS6`!#TH$5pO1O3S6a!#Af,@<S6bQ1EQ!#Al$2O2f!s=$ZS6c!~s$O4S6d!#4L_!#3A%!%7HF3Q2O!zb'eO!{M8fO2S6gQ5}Q!#Ak%!%5V%2S6h!#513!#6JVhQ5}g02A8S6i!s7$1!u8@!}M'3HO1S6jO1S6k!u+5lO2S6mO3S6n!ts2g02A[S6o!ta8!#Cl94O6S6p!w<G6RO2!vJ$!#CT'7O8!#7EBi2o4__x!~9%o!#B@/!}x%6f!#B1%f2Q2mf1Q!uV%qO2Q2@f4!#3%%!#BJ$2!#BJ-rO2!#J00!#BR,o!#BX'1yQ6VQ6QO2!$L[,3GLOp,2LOO5!tz$!#8Sk!s+$ni2p6Hl!#8Y'p!$Tu&2B?Q1WO1O2g02C!s2&6!#5u/53O2S6s!#5t$6UO2S6teQ6MQ6tO1S6ueQ6ug02DFS6v!sV%p,1qg02ERS6wQ3mQ!#gT%S6x!s4&1PQ2=O1S6yO2S6z!yB$EO1!s-+6SO5S6{f4f3g02FUS6|Q6N!$Jz&EQ6s!#:J&6yO2O3S6}Q27Q5h!s+&6tO2S6~O2S70O2f2Q6|Q6}Q70Q4j!sf$J!uR$i!#7n$71!#;@,4h!s;$O2S72Q!#jv%!#7I%f0!sA$i2q1t!yL$qS73!#;B$f2O6!#<3%72Q71!#;z&!st%3O4S74O6Q6|!tl$~Q4x!s2'tQ4xf!#|z%O4g02G0S75!sc%<Q6sQ6{O4eO7g02H2S76!w$,!s@$g02I8S77Q1Np+01D!t]$~!$T=$!$Z=-Q1xf6f5f4fBQ!#;N$3@!#;N-!sX%!#;P'4<!#;P%J!s?$O2S78!#;R&g02JQS79!sb4Q3@O1S7:O2S7;!#H>$7<!{T%!sl+=!|R$!s^/5KO2S7>!sV&?Q7=!zJ$K<Q7<Q7=Q!s9$!#<O@7;Q7>!#<Ga!$Yc%!u@$A!$BN$VAO2Q7:Q5K!#HcQ!#\C%OO<OBQ4k!s%$!#A^$kO2O<Q5!u\$1O6!#?=%6WQ6X!#=;$!#=N06!#=N4;!#=N4>!#=N4@!#=NhEQ!#<;+Q!#<6$!#;}%f!s632!#<P%3O2S7@O4O4!#<C`!#Hg$!#RU$LO2S7AQ6GO3Q5}Q61!#;Og!u\%!%G2%2S7BQ5}Q7A!t&3!#:YP5O6!uOG!s+/7BQ62O3Q66O3S7C!u]5!#:rF!#:j$i2r4__x!#c}$r!#:x3!|L%Of2Q1xO2f0!#;&%f3!#:w$5!#8B%!#:w$3!#:w,7D!#6$%Ef2!#;%Cr!#;/'7?!$c&%1q!|m&3H!s+%APO6!u5$!#;,q!s+$pO4Q3>Q!$i2-!#:q,!#3|%I!#5<&78O2eO<!$a?$Q49!#6E%!#p\$!#6G4O4Q!#6l'E!#6l&!$uh/Q1xf7f6f5fG!~>05!~>57!~>5<!~>5?!~>5A!~>k!s%&]Q5pQ6Y!#HL0dO2S7F!s:1cO2S7GQ6_O3O3Q!#HH0!#302!#HF,4O2S7Hf2!#35&O4!#3G'!sG%5O2S7If3!sG,!#3Ga6hg02Kd!~E'=O2S7J!#3>f!#4H%1Q7J!}^%!#b8%FO2S7K!#4Hg!#Iu-!v7$L!s}g7L!s}$iQ!#3z%m!#Xz4!#5B9!v-I6h!v-%7C!s}'!#5z97O6S7M!#5+$!#50J!#5$$i2s4__x4!s4$si2t4__x5!s4$t!#5D6!s%$2AQ1Ef1f4!$kP%Of1f5O2Q!$jf&6f!s5$1yf6Q2mf5Q6lO2!#@5,f4!z\%N!#5o%6!#5o+O2f9!#5d3!#5pB!$b/$t!#J,0p,1AO2Q5R!#J1'Q5Qp,1Af:p,2HA!#J?-!vI%!#68w!#5|,1A!#sj$!#D9-1AO2!#6+4E!#6++!%+I1g02LKS7O!#6-%F!$sDDp!$TV$O!$sG1S7P!#6j$Q1x!%{\$fk!#6[/6!#6[48!#6[4=!#6[4@!#6[4B!#6[h!#d21!#Vda6h!#A18!#@,:p!#?mR6h!#?m-QQ6GO3S7R!#?p3!}dL!}B-5@Q2@f!}5&Q6r!#?4%Sf1!#?4/!#S17!y5$AP!sY&TQ4kO2!#?8%AP!#?2%4!tQ$!{x~!{x$2APQ4:Q1f!#M94AP!|#'!$0`&!{V$!#?,,APQ7PO4Q!{s+GQ!&#4/sfs!$2~-S7U!{W,!&+7$n!{W07!{W59!{W5>!{W5A!{W5CO!#l]{!#9H\!#9N'!#]4%oO2O3S7V!#<^&DO2!#GN%!#[B&!|OBHQ5}Q7V!{1+!#l2E!#XT&!#UR$oO2S7W!tH$!{,$;!#GC%X!#lS'7X!ze&YQ7W!{A&!#lR'O!#u?$!zd~!ty$p!zb$s!zb2Q1p!z`7G!$8E+pQ7U!z^/HQ1\!$:^/u!z^1Z!z^,!&3q$p!z^08!z^5:!z^5?!z^5B!z^5D!z^~!z^l[!z^%[Q66!zVW[!zV][O2S7\!zK$Q!zK'7YQ7\!z@~!z@?\Q4;!z;2\!z;7H!z;,\Q7ZO4g02M^S7]!z@&I!#Mu'qQ6{Q4cQ2Zf5fBQ69!$@I,!sP&!sp&!sK$O4Q!sk+J!sk16Q!$CG,!{3,^f6fD!s~5J!s~+6QQ7^!|,/KQ2Q!$Df,!%rx,!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO1!$F?FS7_!~y,=f<f;fU!~y0;!~y5=!~y5B!~y5E!~y5G!~y~!~yk2P!~y%`!#pw+2OO1S7a!#:aX`!#31[2PO2S7bQ7a!#311b!#31~!#31<2QQ4:Q1qO1S7c!#3902Q!#396K!}G+2QQ7_O4g02Nm!%'WG3SFRp+01L!sn&<Q4~frf=Q6T!w[$x!s+$!te$4<f0O2S7dQ2GO2i2u1z!vp$uf<Q53f>O6!s[0!uE%7d!%va%!#D]'Fp!$$422M!#v3,7eO2S7f!uk$!#jz%u!|60<O4S7g!|93>O4S7h!|<3CO4S7i!|?3FO4S7j!|B3HO4S7k!#LQ^!#Sl3!#\-0!#[{'7G!#\+&\Q6^O3S7lO3S7m!#\%'!#\f7eO2!so-]!#\X5!#\Z9!#hZ+7HO4f1Q7@!#\4b1!#Z%,XO2S7!#z~2!s};!#3D:!$Ai7!#Xx:6!#gtH6h!#3`%7e!#3p$o!#]-+4cO2!#36+!tM:!t2F7n!#hg+!$#o'7M!s|$!#^'d7BO!#]xfB!tm$!wi4!#7pV!$7g%!ua'S7!#SWA!w:%!$#n1!#]tP!#]l$!#SB$i2v4__p!~u%v!}%7yf0!#l#%Q27!#l&&f2!xr$!xd%!%H['Of4!#K^%qf2O2f6!sC$!#^9$4!#^9$5Q2mf3!#^92!#9/%4!#ly-!#Tk$!#^q%Q1Of5!tA%7!$%36!#^JH`!s+$v!#UF$7f!#vy&1y!#6>2!$7k-!#6l%!%RH&lo!#8O&q!#Uk$p,5SEP_F!#^x~!#^x-!#8g?1B!#8f+!#:@%O2S7s!#8K0!#8;$!#8'$!#7s$!#7c$!#7Sq!#7V,7m!#7/7!#7g/!#7#+S7t!#7&D!s+$7If4!#lZ,!#lf07@O4S7u!#7?l6O2S7v!}`+w!#7Bp7M!#7&I7BO3S7xQ5}Q!#kx'O7S7y!#6u^v!#6u4S7z!#9#:8O6O7S7{!#mAh!#6GJ!#5rCx!#5r3S7|!#5s[!#lY&!#5q;!#5t%4!#5t'6!#5t&f3O2f4!#5r05!#5#$2O2f7!#5o%!#5e$2!#5e07E!#6'%Q7NQ7D!#5D+S7}!#leR!#5G/s!#5G,6R!#33$!#5,/BS!#3<$!#511B!#5'~!#5'FD!#5',!#H<$O2S7~!#5'~!#5',!#5-;7t!s/3!#5/-7l!#D}5!#4{,!#4GD!{l;y!s@<{!#3b;!~$<9O6!|8$!~#D!#5E,!|bki2w4__p!$+u$w!w4<!#?`01!|P$3!|?'!|m%7qf1O2S80f6!}%%80!|s%!|u%!#w/$!|M[!s+$wf0!t:'>!zQ,7~Q5!&$I%yQ7~!|o3D!|o2D!#P>%1q!|i&D!|w'2LOO;!v^$!|o~6OB!#Q]%!#RE%L!#mO'!%Dy$Q6LQ6OQ!$AV-Q6wQ6xQ!$A352wQ20O1O5S81f?f>Q!$A3'!$@t15hO2S82O2S83O2f0!$@t%83!$@t+71Q!$@U-!$@='0O6Q!$?x,82!$?x+5hQ4xQ4!%;j'Q!$?t/81O4eO7Q!$?o/8!#xy$PLQ1]!$UO-!#{R'O4!s@5APQ7T!s?7FpQ7f!s?61BQ7s!s>7DQ7~O4Q1i!vV%!#]_+84!%Y]$+0!$U?%~Q1xfAf@f?fa!#TY/?!#]i4A!#]i4F!#]i4I!#]i4K!#yu~!#yu[!#BN$!$OX$h!$+kOx!t<[7QO!#^TF!#zB%h!#RD+6p!#zGZ1yf0Q!$Ng%!#3]$f1Q6r!#3N%S!$:\$f3!#zR?!s`'!#y#%k!#3~%VQ7T!#5s/!zi%!sF/f!sF21B!sE0s!sE3D!sE0~O2O2g02Q\!#6_$!#{m'lo!#4v$!#{l}g02R9Q84Q!$aR$3eO;Q2IQ!|O&!#5+%O!#5+&O3g02S>!&D~&p+01P!sB%f^O6!&E@,!s_&P!s_0TH!#kI%Q!&8]&!}R,CfBfAfWO;!&9$$!sf&Q!#|v,!&96&!s@%R!#nA+DQ4AQ1Df0O!%$+$Df!tM'S!tM,Q3]Q1NQ3^Q!%a[Q!t~%!&$>'p!%d|'!#bl$!%am+!#8@$!%apBl!%ap'p+01T!&,Q$Q!%av+!s<%!%ay&!s:$X!%M}<!%M'5p+01!%[C4`O2S85!s;2fO2S86!sf6]!%W2&87!%QGBp+01PO2S88!sZ+9!so,dO2S8:!t06[!sT+;!%Qx0hO2S8<!uVB^!sd+=Q!%^f4!tf+LO2S8>O2S8?!%Pt'!%Rd/!wy'2O!%RgEp+01RO!%Ps-!t]'bO2S8@!tv6!%^8'8A!#<A$S8B!%_FJ_!sb+C!%SJ:p!%bA%8!%ay'8E!%SP2!su'cO2S8F!t66!%b3&S8G!tp%H!%S{L!xk&!v1+S8I!t#,eO2S8J!t@6\!sT+K!vd/gO2S8L!tB>p!%_T$O2S8M!sg&N!se,aO2S8O!t=6!%_j'8PO4S8Q!wP%p+01VQ48p+01UQ2xf1!%[r&Q!%kT;!$dI1!%N/1!#]~$eO1O1S8R!$dX38S!s95TQ!%kf$8TO2O3S8Ug02UVQ3eQ2C!%kN%3I!%kN&wQ!si$!sO$V!%l&21wQ!tB$!%kq%3fQ7a!%ka%!#t[$S8WO5S8XQ3jQ2b!vE&!zL/!xf5!x;'!wD,JO2S8YO2Q!x$$8LQ!vl1!%QZ5<Q2tO1S8!'8r'S8[O2S8\!w>5O7S8]Q4AQ!%bJ'8UO2S8^!#7}$4BQ!%bE$48O2Q8^O3dQ!%b:&Q4FQ8U!%b5-!%au&Q!%ap'!uq$O4O2S8_!sx&IQ4L!s^%8_!%'Q$VB!%ak-1!%[j&dQ!%aa'8W!#E7$`Q1fQ1Ig02WSQ1:g02X<!s-&Zf0O1O4i2x2b!#Nb$xQ8YQ1;Q4RQ!%aY,Q4Ug02YZ!x-$;Q8Vf0!}-7!wX/PQ8O!#4'$8LQ8=O4S8a!#7FDQ!}W-bQ8J!x,$!}1/iO2S8c!t91CQ3vQ8N!#627L!#62$S8d!tH>!#65,S!#65-8FQ8GO4S8eO4S8fO4S8g!#5kA!#:X%S8h!#5a>OO2S8i!u`+j!#5a18:Q!#9c$S8k!#59PQ!#59/lQ86Q87O4Q!#:F'8EQ8@Q8AO4S8m!#MU%5p+01W!yX&48Q4W!#O{$V!%b<$2!%b<38]O2S8ng02ZJQ1Nf1!%Lr-p+01I!$'\-+01H!s62G!s6+!%\#,p+01E!s?,!%Lz~!%Lz%8YO1S8o!tP0D!t,,_Q1hp!%w:%!%M'KQ1qQ8YQ8`f!%Dz$!%L|/8!&Ge$4gQ8`!$l>'!'%20!%^9$!#40&pO2S8!%$|$SQ!$$M$j!x5$`!zx+!s@$aO2S8rO2S8s!s?&8q!sS84m!#6d$2Q8sQ!%Yn'8WO3Q!%Yi$!sD$6!#T=&;Q4qQ8r!$n:,1R!sg&S8t!$md%8tQ8r!%&`,7a!%YR&Q!%YM%8pQ1RQ1q!$h1%8p!%YM%:Q4vQ8nO1O;Q6TQ1;g02[[Q8\g02\dg02]DS8uQ12Q6jO1S8vQ3`Q8v!#7_&!#;8,!&zB-S8wO1S8xQ3cQ8vQ8x!#9L$yO!&?n$YO1O2S8zO2S8{Q1!%F1$;f0!#8c8!#<H2!#<9'7O1!s$;S8|O2S8}O3i2y1b!|J$yS8~!uZ%!wS,8zQ8!&j{$8~!v9$;Q8}O2!sG0!%^w$8!#N-%S90g02]lQ8[Q8z!wp$!u4$Q90Q8}O3e!s5&8{!s5&!~3%8\Q4NQ1@!#8E$_@Q1@Q8v!xh$yQ1UQ3!%v\%5O3O3S91g02_hQ8\Q8y!t2/1Q8}Q1;e!#KjaRp+01Pp!#Ko5!#Kj1LO1O:S92!#Km?m!#Km/U!#Km$R!&5u,93!s?%!#Kp0S9!%{P&!#7z-!#6n48!#7c3K!wx%!#6U%!#6D$S95!#?A$WQ!#>o$VQ2xf2!#C/;!%2v4!s8-8w!ya-96!yt497!#Bk%97!{@$98g02a1!&/5&wQ1kO1S99!#BO+!sk$2O3!x>$S9:!#B9/!ud0!#=:,8b!up&8}O2S9;!#<z%S9<Q8cQ8f!%vV$95O4S9=!ur%!|P3<Q!#B,+O2S9>!v95O7!#B#/98O2S9?!#B#18\O2Q9?!#B#298!#B#@!u_$O4O2S9@!#B#-!s^$9@!#B#$a]S9!{E$!#A+$3^!v89!vD0AQ8@!#>a%<Q8CO4S9B!#@kDRO2S9!&1W'9D!sF%f0O2S9E!yg$!#@x-jO2S9F!tF1hQ3vQ!#MP$!#@x3M!w%%GO2S9H!tX>!#@{,T!#3Y$I!#@~'!#?^$S9JO!%{|D!#Ce&3zQ89!#@O2!#C?&S9K!#@OPR!ta%L!ta+?!#Dk$9MQ!#C}'8j!#Bx&!t1%N!}1%XQ!yv%WQ2xf3!&JN,!#@K$q!#4n$f0O5!#4l%94Q!zw'!zX7!#Mt9!s/5!s25<!sGCQ!~13O!s3/P!sD1O1S9Q!s95R!~d'R!~d%Sg02bgS9Tg02cSS9U!~o-QO1!~l-Q!#N=+1>Q!#3//P!#NX/1wQ9OO1S9V!#N`%9!&0R$9WO4S9X!#3M5!~{%!x^D1!&Ow=!s;%9!ug3!um'YO2S9!#Ua'9[!#Is'8dQ8e!zw'!#76+!#=l5!wP-!'7H&O1S9\!t5+2S9]!#4YDSO2S9!#OZ29>O2Q9!#OZ39S!#4YA!#OZ'9!#OZ/!s^$9_O3dQ!#4TF!#45-9DQ9;!#3]%S9`Q!#3S1!w^+9E!~#&!#3a%9HQ!~_,!|k-]!|k?g02d?S9aQ9UQ8}!#Q;+9!#Q;$9bQ9Z!#Ee%9b!#Ee,!#@l$}O2!#G-,!x{-!'I%$!xm/!&x^,Q1OQ8|Q!s9%g02dgS9dQ8}!zg$!#FP%!sF'6O5!#E8'f1S9eQ4QQ8uQ3f!{Q&!#Wd$!s/$!{I%fO2S9gO2Q!#DP,3J!%eE%yS9h!#CT&W!sH+Q9ef0Q!s[$!sP,!#C{21V!sH$O2Q9!%y]$;Q3J!uI/!v2%1WO2!sO&S9iQ4o!s_+!#Bm'i!t4$!#Cy&9eQ1W!tK,eQ4Qg02g9O6Q!w]%4Q!w]-f!w]%jQ9dQ4Q!vP$fO3!t&,jQ3J!#CqeSp!#hb&!#Cv2!#Cq1M!#h]Cn!#Cn/V!#Cn$S!#h]0V!#Ck3k!|,1!{l4!#3F%!{^0S9l!{aE!#8lB3!#5$0!s%4!%E8&S9m!{I1O1S9!&dA3S9o!#8<&!$h2$9pQ9TQ!#82-2M!#82/n!#82/!&LR+wQ!t?$2O3Q9fO4S9q!#7l/!uq%!s2&!#=R,!#<n1!#7r$3JO2S9r!#<y'O4S9s!vQ%!#854!#6]+S9tO2S9u!#3V6!#6`0pO2S9v!#6`2]O2Q9v!#6`3p!#6`Aq!#6`'w!#6`/pO1Q9w!#6`J!s+/8GQ8F!#@6%cQ8h!#n@FS!#\M+9;Q8=!#C{0kO2!z]7j!#Cx7N!#l~NUO!#]o-!#B~&O4S9x!#CoB@!#Co+b!#Co26!#9W'y!#CoP!#_O0M!#Gl%z!}V,89Q9E!#^F%O!#f7%YQ!yL%XQ2xf4!#Ci6jQ3J!#Ci-kQ!zP'!z-7!#NV6<!}r-3!s%N!&9c$S9{!}r3!}|/|!s95}!~7'}!~7%~g02h?!}n7|!~1-2Q1<Q3H!si$:0!sE${O1S:!~a$:0Q:!#kE$:2O2S:3!~A&!v%'3L!}17S:4!}41~O2S:5!}43uO2Q:5!}44~!}4A!tR$!}4$:6!}40~O1Q:6!#NI$h!xg$!}32!z^/!y{/!yB3r!yB3f0!yA>Y!#Xh%9uQ4NQ:0Q1:Q:2O3O3Q3Lg02j5Q9tQ3K!vj$!%p-$EQ3KO2O5O4g02k>!yu&:4g02l!&};+!#;W092Q93!#e7$UQ2aQ:4!&cT+j!&cT09Gp+01ip+01h!&qH%8>Q8}p+01!~M$dQ3Jp+01bp+01aQ9ZQ9LQ9CQ2oQ9IQ8!s`$_Q88Q8Dp+01^p+01]p+01\p+01[p+01Z!v7$OOp!xu@7Q4AQ3^Q:4!wp%!s1$Q:7O3ef!sY$j!tx-!to/!tl,!tZ$!tTA!tR$!tO$f!#Z?$p+01!#>s+Rp!#>x:p!#[p/9!so$!&fd1!&f_2p+01CQ6|!&{]%!&wj&!$+k'f3O3S:8!s;$!'Ja+!s;$9Q2!'1v&!$fO'S::Q!'Bs'!$'w,S:;Q!'=-'!%304S:<!sE0!%BU4S:=!t=/!$r/%S:>!s9+!$sB%S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2fJQ6|Q:8Q:Ef6!s1$9Q:Df5!s1$:Q:Cf:!s1$;Q:Bf4!s1$<Q:Af@!s1$=Q:@fA!s1$>Q:?f;f<!|k'!s$'!'+x~!'+xc3OLefIf=f>f9f?!$:m/MO4S:F!$:p2OO4S:G!$:s?!%rj~!%rj/!%}m$!%4@'S:H!$:_':H!%qOF3CQ1y!%}>$2S:I!$8W-!#5l$!}M$FO!%qBF!$6fA!'72&Q1DQ3Bg02mdf1Q1aQ1af0Q79g02o@S:Jg02oZ!s>%O2S:KQ1g!$8e$!#M%$1VO2S:LQ1w!&la$:MO2S:N!&2L+:JQ4:Q1yg0301Q:KQ:L!&4A930S!&4A,Og0313!tG$VQ6?!s/+OBQ1gQ:M!#8%%:M!%W\$!y>-O!$A,4Q!$A,A!y8;!$@v2!$\W$!y:,!$YZD5|Q5|!%HZ-!u#$!$?a%!x~:Q:Nf0!xPeO4O5i2z3MI!&r?$!$sn$1g031V!z'$EO2Q!|_%!|OZ!v=`|!v2,9YO2S:O!v5C!|%$!sS$!v=g!uq~!uqC!y0$:O!y0+!%NY+!uq?OQ9Y!|~$Q3F!uyj!s}+!&Gd%E!#=5&O2O1S:P!t:&e!sO,2!sL1S:Q!sJ+!ya~!yaG6F!vcC5g!vSk:PQ2E!v6&:Q!s2&!uv`!$MnZ!$Lo8:H!$N0G!$LE+S:R!#:I+R!$LNH!u'&27!#:U$f0!%GX$Q27Q:I!$Yx$!%_w0!$L='f0Q5Rp!#EA&AO3!w\f!&96&p!#p-$S:SQ1y!s3$!&Dl$2e!tg$!s<,!'?$$!w}e!#?%T!wz\6D!%1l&>!$|g,S:T!x&,T!&1vG!wy$2;f0!'Ab,:IQ2;f1!s8&!#?a4[p!&ze$!wrf!w9~!w9s!#:B'2k!w90U!w9,U!w9CS:V!|71!ss%!|8/!s8&!w</S:W!w?%Zf~!w<h!|0/OO2!{o&O!'F2%!{oa:VQ!t}']f}!t}tR!t}+R!t}'fq!}p~!}pw!&<P+7S:X!yU,X!}hSG!}h4G!}h9Wf{!wPgOlO9O4OBOBi2{3sfE!s=${OBOB!s0'i2|4Heq!$ZU$|i2}2m!%=:$}i2~2ST!s2$~i302WMpB2130i312MU!s2$1i323dSC!s3$2i333dH!tm$33i342HS!s2$4i354FRh!to$35i364SSP!t4$36i374SSP!uc$37i383DIG!s3$8i393PAD!s3$9i3:3AP!t8%:i3;2BY!s2$;i3<3VAA!s3$<!tW'=4dHPQ!s4$=i3>9diet_hull!s9$>!tq'?5Hl_st!s5$?i3@5Ha!s5'@i3A5Hn!s5'Ai3B2CH!s2$Bi3C2MI!s2$Ci3D2H!vl$3DOBO8!'P9?3QQ3RO5fxQ2aQ3\O7ei3E2NX!se$E!'PtMt!'j;+!#r4,fn!#r1CP!'>Z+wO2ft!'Q+/w!'br/M!'CA9oO!'br%!$];%!'C>'!'C9Ap!'BI+!'&4%t!{u$4!'C14!',^%!'B]$Q3XQ4yp!'hg3OOfzQ2vfyQ2xfx!#bM,7S:YeQ:Yei3F2L!zh%Fi3G3LZ!wo%GpB013!un$36!&_z$n200100001012!s/$00i3H1H!sK$!s+%<!sQ=!sL-;!sLG2~!sL+1!sr>5!sLH0!sLH1!sLHC!sL=i3I3FI'!v`$Ii3J2Hu!sY$Ji3K2XP!s2$Ki3L2Hc!s2$Li3M2Hw!s2$Mi3N3Hfl!s3$Ni3O3Hi4!s3$Oi3P3FOK!s3$Pi3Q3FRM!s3$Qi3R3FPC!s3$Ri3S3A!sM&Si3T2Hk!s2$T!s+$:!s+$!sx%9!s+$8i3U3LOW!s3$Ui3V2FI!s2$Vi3W2_!~$%!sD$2!#~t$!%r\$!%rT$6!s+$7i3X2p!u&%X!s8$8!s+$!t/$2:i3Y1!ux%!&fH$>!s+$?!s+$@!s+$A!s+$B!s+$!#iz$!uC$2D!s+$E!s+$F!s+$!zP$2!y1%!tu$2J!s+$!uf$2L!s+$!v4$2!'M}$Oi3Z3x1!{%%Z!s9$!wG$2Qi3[3x1!v$%[!s9$R!s+$S!s+$Ti3\3x1!x`%\!s9$U!s+$V!s+$Wi3]2H!xx%]i3^4fue!uv%^g0327!#3[%!+x7~!+x7~!+x7>OVeo").
Qed.
End PrintfCore.
