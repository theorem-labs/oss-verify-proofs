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
Ltac2 kr_t_F_printf_core_intc () := KReplay.lz_vm "#$N9I47Corelib4Init9Datatypes3nat00C;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU2PfDF_printf_core_common6S_HEADI45stdpp9bitvector;definitions2bv00K!tk+7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vt<6option00I!uQ=Z!sD/!sf24list00I:!w]U6C!wD$7P!wW$L<!s-%_model4parg!tE?bool!x|y7ctx_all!tJ=uni!zHz4finvC9!t#U3Lib4Step8rw_cellsC:!tm]5DUImg5psegsC56Stdlib6ZArith6BinInt1Z3add!{v>Z03!v@w8lo!uV&!}d@7Z_to_b!vjX4Spec6Prelim7zlength!u_@1K!|+A2I!x@Z5Cells4cell00K!skf5K!#6\?2!sEA!u^C1!tqg1!z/=mul!wN@2!sa<2le!zKb>!zK+iface8args_ok3C!t_+5Lists7ListDef5skipn!t_<6to_natI!sd:6Forall!#5W>prod!#43c!uL2<fpcall_stmt3C!#7yq8fp_calls!~uw3sfx!#66Z2FP4frm!#7ww3Fok!tf[3Mem8bytes_at!skW!wT&<F_fmt_fp_lib2zb!yj25Logic3and00!|O>t!s]82eq00!uW_7mem_!#;;Y!uV&5FmtFp7INT_MAX!tu9or!#CC-!#?372!sFB!#4G=pow!uz[5Frame5munch!z?w1W!thbwmono!#=`whi!#=`%!to`3stk!tmb9F_pop_arg7va_area!#As^:F_syscalls7got_ssp!suj9ssp_guard!#@e[5Monad5implM!skcmbind!#8tsconv_int!t#s;!z@&loop!#I1wPOST!{1[6MState2MS!{sbmkR!#4U<b2z!sC=sub!#5W;!#P3&2!tl[8PropExec7seg_rom!wHw9zb_!#H|$C!u?<!sF&!#:OZArr;u64s_!sne4u64s!tw23Nat3mul!}Pb1M!uw<4andb!xs=eqb!}-s9!~/$tail!#IO=a!#CC[7SysStep=impl_from_evt!#N/[Nodes4node!#@e\!sk%7at_node!#XhV!sl$ITree3Exc3exc!#By=3ltb!yGb4munr!t/<4land!sD>not!#CDc8ZERO_PAD!w;\!vM$5epost!{d<3f!sC?snd!tL[4Exec3evtI!#`G9?!s<2>Riscv!sE+=machine_stat!z9_!u|$4implC!#G-68eq_ind_rK!#IC:1!s^86!s^%!#8Mc6v_slti!#ZZ@9bv_signedK!#ehC1!sqAD!#[M%_obligation_!#I><4lxor!swA;bv_un!tl%!#4a[ZBridgeA!so'_lit_!|s$!sxb:!v}%_b2z!#gh@3Sem5alu64K!sN@5Instr5aluop04!#hdH4sext!y@d8alu!yB%!sp[StepFast;sf_evt_step!udHinstr08K!udItree02!sSO1!#BFC1C!#3MX:fetch_word!shZ8is_ecallI!vHM!#S_=prod!uD=!v;&DecodeC:d!s-$_any!xbd8sf_congTK!u}Y>!#76&result01!{6d5v_!~?fBinr64_!#3?-!syc6zr_b2z!~fN:!v'd7alu_and!}EN:!sRN5!sRG;branch_cond02!#GW<negb!#5OH6bv_eqb!z{l1!#7jD2w0!#:N@6bv_add!tbd<sf_!vO&pc!v}T1!#B6_8evt_done!#PCv;implM_eq_ms!#AK73a!u7$4!#>r%9micromega;ZifyClasses7rew_iff!#l^<of_nat!smB5mkre!#C@87iff_sym!t034Znat5Nat2Z7inj!tS$!t3A6mkapp!#p:+5!sn$8PeanoNa!#Q:+!t7B!sIA9is_nonneg!v1<>pow_po!sN'!#f674True!#Lj=:pow!sf+!ul4:ZM!uw,!s_$!yK$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE!#k6=unit!}&8!uR&B!u#&C!xb@CZ!sT$Checker_sound!sXA=!sX0C!xv<4f!wa9!z/;2!vSD5Psatz06!sOK4!v~>3Pol!wnF!sp&2!u>N1!|G@!xbF3!yTI!t6A!{[G5!t7I5!u%E7!#4';8land_0_l!#S9;!#7V5!#8`+ltb_ge!uBF3!#Ciflit!tY=modulo!sF<9mod_small!tXc<zb_lxor_sign!#VLfadd!#P0[4StepD!#Gr'!#V%&!#Ae]!#l5%6w0!#Hh^!sl&;lit_ad!#I[_!vI+9b_addsext!#GnM6!sRHmsize04!#E9c?sf_install_load!#FW@:bv_extract!$22=N!#SQL6BvBase@le_!$&R$to_wordI!#HSC4core00K!sOJ1!#JlH9bvmap_set!vxhload8_direc!swe=sf_addr_ztobv!#bH;trans!#FL8f_equa!#m%<9add_assoc!t{d6!t{$1!snd7sf_refl!#KLwland_bound'!#uqwnzmask_eq!$LnyINTC".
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

  Hypothesis HS_INTC2 : S_INTC2.

  (* NEEDS: S_INTC2 *)
  Lemma L_INTC : S_INTC.
  Proof using HS_INTC2.
    ltac2:(KReplay.run1z_chk (kr_t_F_printf_core_intc ()) [] "#,`Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Op,2Stp,2Fpp,1Bp,2BSp,1Dp,2DSp,4SINKp,5TOPOKp,3OUTp,5OUTFPp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tf0OWg001jS11g002MS12g002kS13Q!s%1g003PS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Rg0045Q!tJ$4aS1<!tA$!t9&=O1S1>Q1;O2S1?Q11Q12Q!t@%@O1S1A!sf%5FS1B!sD'6!sa%CO1pB1!x9$D!x4$g005hS1EQ!s%$g006FS1Fg006fS1GO1Q!sA-8=S1H!s4$FQ1EO1!s-,!sJ%!u7/FQ1CO1S1IQ!s%$g008]!xl~!xljOLS1Jg00:9S1Kg00:YS1L!{O<!uD+!u:m!u0PfFOLg00<2S1Mg00=8S1NfGg00>@S1Op,1qg00>]S1P!zx2Q1<!y$&!s$,S1QO2S1Rg00?;!t:&!v7,g00@XS1SQ1:f9O2f8f7Q!s4$g00A>S1TQ1Ef<O2O2f6!s?+BFS1UO2S1V!s9%f=O2f5f4O<S1WO4Q1MQ1NfHQ!tz%Q!tu0<!s21!{`&XO1S1YO1S1Z!u2-2S1[g00BdS1\g00CDS1]g00DIS1^g00ENS1_Q!s%gg00EmS1`!t[%a!v]1b!s5/!s$7S1cf4O2g00FLS1dQ1]O1O3S1e!v%+I!v%8!ux%<Q1=!sl%fO1S1g!sz'hO1S1iO2S1jQ1\Q1]Q1^!uQV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%,cO1!s$QS1k!sKE!s$~!s$~!s$~!s$~!s$5f4O2Q!#5F,lO4!#DS%fJfIO2!#5S%Kp,2AP!#4r$g00FlS1m!#9-$Q1Op,2VAg00H1S1ng00HNS1oQ!#BN$pfHO2!s$$1!t5,O4g00HlS1qQ1UfIO2S1rg00IHS1s!#=g<!#<l'1q!t\$g00J_S1t!#B/$K=S1ufJO1!#<o&O3fHO!s@$]S1vg00L>S1wQ!s%,EQ1EO2S1x!s-$!s',S1yg00L^!#GoO!#Gi$O9S1zg00N9S1{fcg00ORS1|!#>b$fLO2fIO3O3g00PjS1}fPO1g00QjS1~p,1FfRO2g00SBS20Q1NfQfDg00TGS21fEO1O4Q1v!#Cw'URS22Q!va%0O2S23g00UmS24f0Q1o!#:<&9O1O1S25O1O2O2i201cpB0120S26fFO3S27g00VIS28!t%$OfFQ!#>p$GO2O2Q1jO3S29!t7$!s=$HO2!t,$ZO1S2:O2S2;Q1Dg00VcS2<Q1Nf0O2Q!u7%1fIQ21fLO1O4!#FY$i212m'pB1121S2=!uG&26fKO3S2>Q1r!t8$OfJ!t=&M!tT%o!#<b0!s%/h!{<5S2?O2S2@!u+,N!sk,!#@=$2AO2S2BQ!vb+XO2Q1qfX!sW%!wy%O2S2C!tO$!sM+UO2S2DQ24fU!td@3Q!w:$!te2EO1S2FO1S2G!s}'2DQ1qfUg00WgS2H!t<1Y!tc%YQ!s?%S2Ig00Y0S2J!sa$8Q1H!sa$YJS2KO3!s8$EfVQ1P!u^%3!t2&!sO,jS2LO3!t0,V!t0%V!t0&!td-24!sX$ZJS2MQ2A!ud$9O1S2NO2S2O!t^%PfIQ!#HT~!#HTb`OL!uE$!zW$a!uR$g00ZgS2Qg00[k!u0<1q!t4&2APO8S2R!tH$fa!vZ$g00]AS2SQ1N!s=/!#6'%a!#DX@!z>&TO1S2U!y3+2S2Vg00^E!vS&!vOm!vE&O>S2WO4!u4%_bS2X!tz$!u\$Q1R!s@$!}m&ap,1AQ21!{k&1!s\'`dS2Y!sY$!w$,!uo0g00b5S2Z!#Fk&m!#K5'cDS2[!#8T0S2\!#H''aQ2[!s[+!u%,!sT0]O4!z`'!s$%g00dUS2!#7O$Q1N!#5n$eZS2_!s9&!#6%%f_S2`!#7u%3OUTf^f\f[fZfYfXfWfVO:!sN%h8S2a!sN-!#7}&fxQ!#7k'aO2f^f0O7i224cnt'pB0122O5!ut$iTS2b!#9/G!#St~,1F!|682APOLS2cg00jmS2dg00koS2efu!#=b&RO2S2f!tc,!x-+m1S2gfYO1O2ftfs!sV'o!#Os&<Q1!#5E%S2h!{5%i!sK1!s%s2T!t<%jO1S2!#E>US2lO1S2mO2S2nfrfqfpfofnfmflfk!un,NS2oQ2mf^!#9~$SQ1:f^O2S2!v:&!xV$O2S2q!#AF,1Af`!sV-[O2S2r!s3&U!s=+\!s0+ZO2fjfifhfgfffeOOfd!v[-!#3C-!w4+!#3[1g!uI%s!uT,t!ug22S2ufcg00mkS2vQ1;O1S2wfbg00nMS2xQ1NO1O7O7fJ!#6,%c!#8Y%QQ!#5T&d!~L%!#5O,d!~^/dQ2VQ!#3k%Q!#3f$d!#3f6d!#3f6Q2Y!sT$!#3a8dQ2ZQ!#37,dQ2[Q!~q5!t~2e!t~4e!s{/e!t~5e!t~7e!t~;e!t~<e!t~2e!t~7Q!#4j/Q!#4e/Q!#4`0bf`f_f^f]!#4h$O:!sI$!#4[7|!#4[+eO2fbf0O7!#4S'eQ2cQ2dQ2efyQ!~H5Q2gf]!~C$xfwQ2iQ2nfvfuftfs!|1'!sO'!{|$b!{L-bO2S2yQ!{o3d!sI-_!s0+YO2S2z!s3&`O2Q2p!}2'fjfiOOfhQ2ufgQ2wffQ!z\/0!xO/g!xO4h!wL/h!xO5h!xO7h!xO;h!xO<h!xO2h!xO9!tj0i!sg/i!tj5i!tj7i!tj;i!tj<i!tj2i!tj5!z9Nffdfcfbfa!zA%!z9>p+01A!z<,iO2ff!z<0i!z<,}!z<:a!z<$|f{!z<&zfyfxfw!zD'!z<0f!yq-fO2S2{!z<4h!sI-c!s0+]!s0+dO2Q2y!#8M-OOflQ2ufkQ2wfj!z93!x;,k!w8/l!x;5l!x;7l!x;;l!x;<l!x;2l!x;7!sS'm!tV5m!tV7m!tV;m!tV<m!tV2m!tV3!yiNj!#;0&!yq%!yiBE!yi,mO2fj!yi0m!yi+p+01B!yl:eO1O2!z]$p+01@!yr&~f}f|f{!yz'!yr0j!yO-jO2S2|!yr4l!sI-g!s0+a!s0+hO2Q2{!#6>-OOfpQ2ufoQ2wfn!yr2!vu%o!x05p!x07p!x0;p!x0<p!x02p!x05!tA'q!tA7q!tA;q!tA<q!tA2q!tA1!yINn!#8i&!yQ%!yIBI!yI,qO2fn!yI0q!yI0F!yI:i!yI'Ep+01D!yI%p+01C!z#$!yc,!y]'!yU0n!y2-nO2S2}!yU4p!sI-k!s0+e!s0+lO2Q2|!#5W-OOftQ2ufsQ2wfr!#4I2!x#$s!x#7t!x#;t!x#<t!x#2t!x#3!t&'u!t&;u!t&<u!t&2u!t&/!y%Nr!#I$-fj!y%BM!y%,uO2fr!y%0u!y%0J!y%:m!y%'Ip+01H!y%,G!y_$!yC,!y=7!y50r!xj-rO2S2~!y54t!sI-o!s0+i!s0+pO2Q2}!#4r-OOfxQ2ufwQ2wfv!y53!wt$w!wt;x!wt<x!wt2x!wt1!sd$y!sd<y!sd2y!sd,!xXNv!#EW-fn!xXBQ!xX,yO2fv!xX0y!xX0N!xX:q!xX'Mp+01L!xX,K!y6$!xr,!xl7!xX0v!x5-vO2S30!xX4x!sI-s!s0+m!s0+tO2Q2~p!#4%9OOf|Q2uf{Q2wfz!xd3Yf{!wb<|!wb2|!wb/!sK'}!sK2}!sK'!x,Nz!#CH-fr!x,BU!x,,}O2fz!x,0}!x,0R!x,:u!x,'Qp+01P!x,,Op+01Np!xG+p!xA6!x,0z!wb-zO2S31!x,4|!sI-wO2S3!s3'q!s=+xO2S33Q30p!#33?O!tm$AQ2up!#@4$wf~!#>c6!sD&!w^/!s_&!wa%g00oV!~A'Q28Q10g0114S34Q1C!~]/2S35Q34!#ig-36O3S37g011T!yL+!sl&!sQ$Cg012\S38!sD,O2S39g013]Q1b!sK$;!sC+2S3:O2S3;O3S3<p,8HS_INTC!wf$Yp+01XO2!$67I!s%4?Q1AQ!$5D%!z9&1!$4q$!$55-!s:'!$5,A!$4}%Q1JQ1K!#iL~!#iLcEOL!}E&FQ1RQ!$1#,GQ1[Q!$-4,HQ1jQ!#w|-I!#qw$!sC$J!#w|,Q!#ww2Q1nQ1p!#rd$!#we2!#mR%!sp$!#wXMQ1t!w/$ufI!#wN/GO;Q1vQ1yQ1zQ1{p+02K!~c,KO2fHO3O3Q1}fOO1Q!#v'%QO!#?j&PfDQ!#uy'27Q29Q2;Q2=Q!#sW$2@Q!#rG-WO2Q1qfWQ!#r92TO2S3=Q24fTQ!#qV+3=Q1qfTQ2HO2S3>!sW,!#pq$fTO2Q!s=%IQ2P!#5l?1Hg0144!s9'O2S3?g0155S3@g015SS3AfVQ1UO2S3BQ3AfW!s3$O2g0160S3C!#6T-[!#i5%U!w`$EO1O8Q!sH6g017JS3DfWQ1O!#ud%TO2Q!$>+$3BQ1o!u?$Q1Un010!s#$20000O2O2fUfTO8!s>1!#7c>2^!w~,^O2f[!#7c/^!#UU+s!#7`/!#=q$!#NT%!#CY,fifh!#75/[!w\%r!#7'3]!#7',X!s0+SO2Q!#\T'WO2!#Q'/Ofa!sj'!#e;-!#e%&2tO1S3EO1O1S3F!#e-'3GO2S3Hf`Q2wf_!#7D-!#{#$!s+~!s+`2000i233padpB1123i244digs!s4$4i254j128!s4$5i263ahi!s3$6i273plp!s3$7i282za!s2$8i293s2!sg%9i2:4PFXA!s4$:i2;2B!s2%;i2<4body!s4$<i2=6prefix!s6$=i2>4arg!t:%>i2?1!t8%?i2@1w!s1$@i2A2fl!s2$Ai2B4ar!u,&B!s+$0i2C1k!s1$Ci2D2i4!s2$Di2E2st!s2$Ei2F1m!s1$Fi2G2fc!s2$Gi2H2F!sI%Hi2I3x31!s3$Ii2J3x30!s3$Ji2K3x29!s3$Ki2L3x!vG&Li2M3x27!s3$Mi2N3x26!s3$Ni2O3x1!s@%Oi2P3x1!s@%Pi2Q3x15!s3$Qi2R3x1!u#%Ri2S3x13!s3$Si2T3x12!s3$Ti2U3x1!tj%Ui2V3x1!tj%Vi2W2x!t5%Wi2X2x!t4%Xi2Y2x!t3%Yi2Z2x!sc%Zg017gg0195S3IQ1Ng01::S3J!{,$g01;@!$/C$!~>$O2S3KO1S3L!#4x3Q3?Q3@f{g01<HS3Mf|!#4Y+<e!#59-N!sT+Q3Afz!#55%OQ3A!sZ&S3PO2!#4i0!#@]$1HQ1E!t1$=iS3Qf~g01>GS3Rg01>eS3SO1O2f~i2[2xpn0112[!#4S&S3Tf}f|fy!#5s:!t0%3Tf}Q3Df|!#5r+x!#5r+O!#5r@yfx!#5r2!s401S3U!#6'>1[!#6''p+01D!#]8%!#61+S3V!s?%6g01?oQ3KQ3KQ!#yW~!#yWdg01A3S3W!yY'f0O3g01APS3X!s:/ON!uZ$?O2S3Y!#IH+X!#IH9{!#IH&Wp+01V!#IH+Up+01!x<$Sp+01Rp!#Il'p!#If'!#99-!w%$!#8{+!s5&S3Z!#9I2p+01C!#9L,}O2S3[Q!#IT'~O2S3\!s3&|O2S3]p!#Jv?!#IT$G!#IT%FQ2wp+01E!#99+S3^Q!$1O-{Q!$1J,|!$1J8{Q!$1E0|!#@k$|Q2m!#C?$g01AmS3_!~I%BnS3`g01D5S3aQ!~_$Q!~Z&Q!~C=}Q3Mf~!~>&Q!~/0PQ3A!sA&S3b!}}7C!}}&}Q3!w^$AQ3RQ!}q%!s5$!}n3cp!#R8%{!}q?CQ!sO&Q3Df~!}t,z!}t,P!}tA{fz!}tA!}q@]!}q0F!uB%C!}q,!s<%6Q3Y!$+Z$\3ms!$+Y$\!{S,Y!{S:|!v;'Xp+01W!{S,!~m$!{XB!{S3B!{S1BO2S3d!{S7D!xL%\Q33!sU,@O2S3eQ3[p!#S??!{B%H!{B&G!{B&F!#AU,3fU!zt,|!{@/}!{@9}!sJ/~!sJ,Q!{2$Q3`Q!{$M!u@$Q3!u1$A!{-8bQ3A!sD1!z03!st$!#Ta$@!{1&C!{11C!{13fp!#ZM'f}!{4?EQ!sR&Q3D!tT&!{7'|!{7,b!{7A}f|!{7^_!{70H!#iq%!{71H!{7+!{03[!{0:~!v:'Zp!{V%!{0'!{@%p!{:@!{03D!{01DO2S3g!{07F!x0%ZQ31Q3dQ3!tq$!#8^,p!{,1!z{%J!z{&I!z{&H!z{/S3hf0!zW%p!#Ys$KO3g01E8S3iQ1HQ2K!s+$8!y8&C!znaf2!zk&E!zk8!#::$!#6s%j!s6&!sQ%S3k!z{7I!#7'%2!zx&G!zx1G!zx3lp!#]:/B!z{?IQ!sU&!z{&E!z{+p!#<K$!z~'j!z~>S3m!tY%!|=%!{/^c!{/0L!#kw%!#B3-!z?$L!{2<_!{2:1!vL'^p+01]!{2,\p+01[p!{L+p!{F6!{23!$H]$3o!{5,HO2S3p!{57J!sR%q!sR,EO2S3rQ!#?e&p!{Z%S3sQ3gp!#8l?!{R%N!{R&M!{R&L!{R1t!#PC&012[!{;,B!{;/i!zn$!s6%!xL$!{LUQ2KQ3Mf1!{J8jQ3A!sA-!z34p!#dx'f1p!zaD!sT,Q3Df1Q!z+N0Q!yGZQ2K!#dH$!w1$!yKX3oQ!y%%3qQ!x^%3!$/$%f!|B$vp!x[c!#HS$g01EVS3w!wF$!w^&!xK,!wI$S3xO!#=1%!sF$xO3g01F0S3y!#5V+!xsSf1!#5/5D!#4w%zQ3A!tS0S3{!xy7Jp!#q?'!sU'p!#5v$!y#=!sZ/3D!t4,!#4g,BO2S3|!#4j&z!#4j?}!#>?%!s^%!yd2S3~!yg2!#4m>d!#4m/M!t#%J!#4m,40!s?%!zL;`!zL2!ya$_p+01^!z<,]p!zAE!#4a2I!xu$41!#3z+IO2S42!#4a6K!sR%3Q3sQ3e!sX,GO2S44!sU'!#3T%2S45p!#FW?OOS46p+01O!{2&N!{2&M!{2/i2]1b!v,$]Q3iQ1;g01FLS47Q45g01GTS48Q12Q1YO1S49g01H<S4:Q49Q1Ug01H_S4;!s4%O2O3S4<O2S4=!#n\$28Q1;f0!~<,3M!$K`z!s%/2l!#bV%4>!$H^1!s$-S4?!sC=!sI'@O1S4!#E/$!$\hB!s%~!s%72F!u4C!s$aS4BO2S4CO2!z'%D!#5M%]S4E!y?%!xD/g01IRS4Fg01J0S4GQ1:Q45O2S4HQ!$]_'2kO1S4!{f$JO2!vs&4JO2S4K!t5'LQ!t,&EQ3Q!#3i+!yJ$4@!ti$2!~i$8!tP2Q4Ff0Q4BO2Q!u',MQ4DO3i2^1z!u3$^Q3wQ1;Q4DO2Q4Hg01JZ!|`+1O6!s}&4L!s^$eQ!{l$!{@$g01KlS4N!s6'O6g01M7S4Og01M_S4P!|>%NKS4Q!{u$:Q4<O3S4RO3S4Sg01O6S4TQ45Q4<O2!t:,SQ4DQ1;eO3g01P@S4U!#8]K3~Q!#5/9!~WBQ4:Q1@!}A-!yl%!$R@13!sA4<!~e&V!yD5W!s95XQ4;Q1@Q4X!~x%Yg01QMQ4P!tM$>!|^'=O1S4ZO1S4[!sW$!s?$!sv$2O3!sQ,4VO1S4\!sI&4\!sD%<O4S4]!sq$5O1S4^Q2dg01R9S4_!v}$!s+?g01Rf!$TC$4`g01SSS4aQ1;!#6=$2Q4`O4Q!s8+XO2S4b!s;2^O2S4c!s{'`!s?%Q3e!sd&!sQ+,2gpO2S4d!tT1!sW'42!sW&S4e!t',\O2S4f!sR2p+01T!sT+gO4S4hO4S4i!sE,`O2S4j!ul7!sj-V!sj+k!tS&2nO2S4l!tj45!sP+m!uF'Q1VO2S4n!uD:3!v[4ZO2S4o!tU6R!t'+pO4S4q!vR$2w!x#=!sb-W!sb+r!u9'iO2S4s!t_44!sP+t!wY-t!wY$u!u;92q!sZ+v!tA,[O2S4w!tZ6S!sT+xO4O4S4y!sn'fO2S4z!uA>Q41!sc+{!s9'DO2S4|!t76U!sR+}!w#/_O2S4~!t-93s!sZ'50!sX,YO2S51!t06Q!sT+2O4S53O4O4O4p!#^f,!#;P43EO1S54O1S5!$q8+2S56p!#?_8Q3wQ1BQ1AO1S57!tJ$AQ4!ta$8!#GY$57g01T5S59Q1NQ2uO2Q58O3dS5:!sc$HQ2KO2S5!#?L$Hg01U7S5<Q4YO1Q2K!sP$=!t5'wg01V7S5>!#pm$5?O1S5@Q4aQ5?g01VcS5AQ!sD$Q4]Q4^O4O2S5B!tX&@g01WCS5C!t'%5B!t'$Dg01X4S5!$/7%g01Y>S5FQ3`Q2d!z~=!s+$52Q51!|1&~!wu4Z!#3D,!#379!#DK'JO2S5G!wx+H!x5,]O2S5IQ4}O4S5JO4S5K!sC,aO2S5L!t&1rQ4lQ!~B%n!tD>!#F0,LO2O2S5M!~M+wQ4xO4S5N!{j$5O!~$C!#6M$S5PQ!}k53p!uL+QO4Q!}^,vQ4fQ4g!t1%RQ!|jA!#H^1!#Um$5!}d+5T!sN%f0O2S5UQ4kO4Q!#6:+tQ4oQ4pO4S5V!t>%W!{p%PQ5!#<Q&w!{I&!#Gz'2i2_1tpB012_!#=v$f0O5!#H+'ZFS5XQ1V!~B%5YQ!#GO33QQ1U!#@e&AQ4BO2S5ZO1S5[O2S5\O2S5]!#Bn&!#Ad%5[!#AM2!sl$f0O2O2Q!sU+!#A8&5]O2Q!#C-$!sT%5[!v8%^g01[MS5_Q5[g01\`S5`Q5ZO1!#@B,!tt/5^!t/+e!sE3!t-&V!t9+4DO2!sU45Y!s5&4Og01]gS5a!v<&3S5bg01^SS5c!vO'!tS+5bQ5]!#Ao$Q!#AjM!#S>+kQ!#Ry8Kp!$?|,!#Ry+D!#Ry>!sZ/!#Ry9CO2S5d!#Ry&k!#Ry>5e!#Qx$!$@4$!$2iN1e!#Rh/N!sn%K!#Rh,5f!s?%!#D_0S5g!{Y&!}j/!|k55TQ4|!|3+!{z%!{wB!#EB<<!#EB6!#O0-!#EW,4ZO1O1S5!%,N%S5i!#EF35j!s95k!#EY%5kO2O3S5lg01_\S5mQ5a!#E1%!#EL-!si$!#EL/1=O1S5n!sI-i!sI0!sd+4[!t0%oO4S5pQ4^!#8S+!vqEa!}I,!vy8!#<d2<Q!#<T+S5qO2S5r!wC8!#<W$!#<O'5lO2S5s!#<O&Q!#<J$56O2Q5sO3dS5tQ!#<?&Q5<Q5l!#<:+u!sp$!#;z%Q!#;u'!ub$!#;u$v!#;u&Q5C!sa%5v!sa$wQ!#;k&Q!#;fI4pQ4o!#9J%j!#7y23d!#;fMKO2S5x!#8='yQ4c!w'$S5zO4S5{!#;Y+bO2S5|!wb1P!#;YSM!#58%!u2%!#:F$S5}!#93$~!#;VA!#>R%S60Q4sQ4e!#;=1!#=d%O4S61!#;=PK!td-S62Q5UQ4rO4Q!#>A'5Q!#=S'63!t1%!z<&QQ!yr%P!yr&O!#;0-!#;'%5bQ5]!#;''EQ1UQ!#iTY!#cT$F!#cA$65!#7I9Lp!#|3'!#7I-E!#7I>!sZ/!#7I9D!#q,'65!#7F>66!#x8%!s[%!#7FNf!#7F/O!sn%L!#7F,67!s?%!#c04!wo&!yZ-!xt562!|2'vO2S68!xT+6!#I<,!x@?!#>d&!#<@$!#8dMn!#4i3S69!t4%!#4J9!#8g9!#8j:!#WC=3!sb4XO1S6:O1S6;!#8],6<!s3/=O1!s$AS6>!#95%6>O2O3S6?g01`HS6@g01a4!#975!s{$!#97,U!sA-<!sA-2Q!tl%A!#7{/!s+%!u%'S6B!s/'CQ4;Q6AQ6C!tV%DO4S6E!#9[%!w,'1H!#E6$afS6Fg01bDS6!#B_%Q1VO3S6HO1S6I!#O&6<!w/1!#dt$s!v5;JO2S6K!sn954O1S6L!sS,MO2S6N!#lL16Op!#:ME6?O2S6P!#:M2rO2Q6PO3dS6Q!#:M/6?!#:M'6R!#:M8!vT$O4O2S6S!#:M-!sa$6S!sa$Tg01c1S6UQ!#:O4!}5En!}&9f0!}%;2i2`1y!}-$`S6V!x6%Q6FQ!x+'g01d;S6WO3S6XO1g01d`S6YQ1:Q5rQ4QQ6AQ1:Q6DO3O3S6ZQ!sB+!wh%4^O2S6[O3S6\!wN-101Q6Og01eES6]Q6IQ5qQ6JQ6MQ4^!z+$DQ3w!vS$JO2!s1'MO2O9O4!#3#+!z='6N!~Da!s2$5h!z29!ya%^!}E'^!{m%_Q!}@$fS!|}&!#C-'5n!};8U!s<'!}-&YO1S6`!|j'`!s{%aO4S6b!|j7Q6HQ3H!#Bk5!{U/cO2S6d!{U3e!{UH_O2S6f!{U26NO2Q6f!zX$g!{U1_!{U,h!{U:b!{U+i!{U0_O1Q6i!sa$jQ6UQ!z6,X!yU&6N!yq-a!yq%k!sB,!yf%l!yf3eQ6]Q6HQ6MQ3GQ6c!ya'a!yV&3GO2S6m!yd'!vL$nO9O4g01gES6o!yl&!wB-3H!v[:S6pg01hKS6q!#?2'!#j?5O5p!#\j$cQ6p!#xA+a!#xA6`p!$$%$iQ2n!s9&!#xDAQ5SQ5GQ2qQ5MQ44Q3ZQ3pQ!#wB$!$6d<!$#K$!uR@rQ3wQ3`Q6p!x#%!s1$Q6rO3ef!v8$a!u&1!t|Hp!$@^Ip+!$kxCp!#~z2!$w#7!%'u0g01ikS6s!%@:$!t3$!$?d%QQ1\Q1xQ5A!x%%!$cJ'O4!s@5AP!$d^$APQ1pO2!sI7Fp!sI%Fp!#:?2!%N},1!sb81B!#IE$!$OJ$!sI9D!sI%!$Od$!sI%dQ1xO1O3!s$'S6t!$Nm$!u\$3S6u!u_$!%4:'!s>+v!$rV'!s9$Q2V!%Mk8!s:+4s11e!s830!s813s9!s738!s737!s736!s735!s734!s733!s732!s73!ty23s!tx22raO!$i^-!s$<S6wO4S6xQ!%/W&!vM$!%&Y+S6yQ!%%X&!sA&!$|e1S6z!sH32VAQ!$pc/4S6{!wW2!#id2<!s+4!s/-6:O1!s$?S6|!us+!#Ax6!#;_4!#9Y$B!sw=}O2O1S6~!%S~,70O4S71!u</6}Q2]O4S72O2S73O2S74O2S75O2S76O2S77O2S78O2fYQ6sQ6uQ78fU!s1$vQ77fQ!s1$xQ76fM!s1$yQ75fI!s1$zQ74fE!s1${Q73fAQ6sQ71Q72f=f<!#A=$!s$,!$rE~!$rEb!}M%Le!%8N+g01jFS79Q3<Q28Q1Eg01jmS7:Q39O1S7;!$qk$Q7:Q3:O1S7<O2S7=O3S7>g01kMS7?Q1!#O}$8Q10O1Q7:!sp%O1!s?$0g01l!$86$EQ7:f1!sI$f0O1!$NJ%0f1!$Zq%lO!s1$2!#Ng%`i2a1x!s1$aS7@Q39Q7;!#<K%7;O2Q3;Q7=g01m2!t8%!tW&!s%$g01mXQ7:!s%&1ng01n8Q1bQ1p!sj&1pO2Q3:Q7<!s{'<O2OBO<S7Af:O4S7BQ7>Q79Q37!u6+Q35O1S7C!s1$6O1S7DO3S7EQ!u~?7@Q35Q7C!t6'CO2Q36Q7!#EZ&7DO2O<S7Ff<O4S7GQ7Eg01n[S7H!$|:%!$Kd%7IO1S7J!$Z9$!uQ$IO1O2S7KQ!sQ/FO2S7LO1S7M!sQ-L!sQ%N!sQ$!u1$O!sD'!t&$P!s?$!xT$Q!s?'!x]$R!s?$!un$S!s?'CO2S7T!s?$!y?$U!s?';O2S7Vg01o@S7W!%e}&<Q1f!~/$7XO2S7YQ24Q1UQ2AO2S7Z!sb'XO2!s?'MQ2A!s7$S7[O2!$n8-S7\!sV&!sd%]g01ohS7^g020DS7_!s`%f1!y]$000i2b2Ha!y^$bS7`Q7]Q7^!tA'!t'/!sF$aQ!u+%2NO2S7bQ!tl+2N!tl,O!ta3c!s|&!tL%2N!tL,!tF'd!tF0!sh0!sF$e!zQ$dg020hS7fO1Q1FQ7fO1g021TS7gQ1Ef!x/$hg0222S7i!ys$g022PS7jg0234S7k!s;'3_S7lQ1KQ1Kg024>S7mg024^S7nQ!sL&Q!sG'Q!sB$5BS7o!|I$25mS7p!t_$UO2S7qg026PS7rg0277S7s!sA$4O2S7tO4g027ZS7uO7S7vQ2vQ1KO1Q7vO8g028:!t<,mO2S7wg028\f0f!#N4$HQ2L!$D5&g029Nf0f2O2Q2LO3dg02::!tU%f1O3O4S7xi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x1!wM$fS7y!}Y$3!$cc%!vn$z!wO-fS7{!#R+$Xf}O2i2g7__arith!su$gi2h8__sat129!s8$hi2i!s8&30!s8$ii2j!s8'1!s8$ji2k!s8'2!s8$ki2l5cstr4!s5$li2m!s5$3!s5$mi2n!s5$!sS%ni2o!s5$!st%oi2p!s5$!t=%pi2q4cstr!s4$qi2r4LZB!sB%ri2s3LU!s3%s!${N-Q!#52%GQ7EQ7JQ7KQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ7YQ7\Q7`Q7aQ7bQ7cQ7dQ!zs&!s%%\Q7fg02:YS7|g02;ES7}!yd%;n!s-%<W!sO$!$C'&g02=8S7~!s;$_Q1`O1O2S80O3Q!s;&`O2S81O3g02=aS82O2Q1d!{{$O3!|,->MS83Q1EQ!|3%2O2S84f1!s5&3O2O4Q!|<&Q7j!{d7Q!{{9Q!{v'>kS85!t0$tQ!{d&!%w^%2S86O3S87g02?NQ!sL&!sI%!%pi%2Q!|Z&iO2O3O4Q!|9$88!|9+88O8Q7wQ7x!{;%!{/%!z~%!zv%i2t4__x!#ha$ti2u4__x!#;l$uS89!wL,2!%{z&0!{B$8:Q1Of2!tI&!sD,1!vC%;Q1Of3!sD&!{l/!s+$!$zd$uS8<f0p,1qQ7:!#9Y+OO2O1S8=p+01NfvO!{/%g!{z%!{n%!{b%!{V%!{M%!{D%!{;%!{2%!{%%!zy%!zq%!zj%!ty+p+01A!tH0BO2S8>O1S8?O!%~L$e!sT23|!s?+!{Mo!z8%!z6'Q7h!yk_!y`$r!y0&2:!zb%!y-$@!y-,@!y-CS8!#Nu$qf0!sk$Q1qf1!s0$!#5&/8Bf0Q8=fuO2!wmr1qQ8?!t?$eQ1qQ3|!s2%fgff!wBl7yQ!#7;&Mfr!u9t!#5`q!y<2!#4G$84f1g02@5S8C!#q{$4S8D!yV`87!yV-?!yV-E!yV,E!yVC!#3V$S8F!u4'qQ8:!su$!s1$;!s1$!~w5S8Gf0!}K0P!~m%H!wk%qO3!wkr1q!~<&@!tE0C!tE%IO2!tx$e!sN/5d!s<+!~d~!~doAO2S8J!x7+K!x7,K!~gEL!~g,A!~g+A!~g3Mf0Q8Hfp!~gxI!t?$!wK$5d!s2&!|l~O1Q!|RDg02@SS8N!wI9v!wcG86!wX&O7S8O!wZ,O!|kKP!u3&22!#EO$!#=2&QO2S8RQ22Q7z!wv$!#='$S!}$9Tf0Q7Dp+01Yfo!|nt!%'u&p!$@G$S8UQ1q!s3$!#QS$2eQ22Q!s<-!%F%$!|i~!|iG!xF\g02A7S8V!}0'GO2S8W!xV-X!xV,X!}2EY!xM,24f0!%Hz%S8Z!xK&24f1!s;&!}E1[!#:u$Ufn!#:u~!#:uc!w_~!w_2!#5d,mO2S8\!#5d']O7S8^!w],^!w]E_!}+1!%40%S8`!}&-!t6&a!w`3b!w`%Tfm!w`t!|z/GO2!|a&G!&@>%!|an!#6'2!#?a$!x&+!wk;!wh@!#L8$!$k-'8cQ7rQ8c!wm&!#@AA!sS%!xB'O7!x/;Q!%R//!t=/d!s>/!x>%f0!wfu!t62!w_r8_Q!yv'Wfl!yv~01J!yv+J!yvu!~x~!~x68Vg02A^S8!tH$8JQ1:O3S8f!#7\,g!~},g!~}Eh!#7\2OO2!#wX$!#7Y'!&J2$8i!~z1j!x&%Qfj!x&sOsO9O4!$>[%!#~h0!$$P$2LQ3HQ!$&b2p!$Ss93eOB!ss?KQ6KQ!$4-38k!sv@5\g02BAQ5[O1O6OBi2v3sfE!u7$vOB!s-%Q3xf0O6i2w1H!s8$w!$A$Ux!$}b5B!#bq$8l!$A49Hp!%3-'!#}V-A!$A4>!sZ/!$A49@!$A4'8l!$A4>8!%+5%!#~_$!%+5A!$AB>b!$AB/K!s|%H!$AB,8!%r\$!$}L;^!$+10!%+b$!$%x$!$}L+!$%~F!$GU2!#@j%oQ44!$}?6!$}k$8pQ3gQ3[Q3r!$+^%!$&i<!$+^$M!$qF%L!z6&K!z60p!%FK%6!u]$!sG$A!s5,!#s=$n20!v~%1012!w/&!sF&0O1Q!%Cr-!%Kh/}!#ME$}!%Kh'Q!%Cy-!sQ0~!sQ%~!sQ&Q!%<s3L!%48%HQ2L!s+$!#72,C!#72'C!sf+!%5/1!sT-B!sT+B!sT&g02BcS8q!{y$Mp!%<`+8rQ2KQ!#K'+8!sH%!v4%!%F3$8S!t7%Q8Q!sF,2f1!sF&!#o,%8sQ8S!sF,3!#kP$!sF+g02C?!s|%f0!w4+001!{5$!u='`!s+$aS8!~+'8!%^Y$`!s+$aS8u!#6=$DQ1UQ!#yp$7>Q7Af8O4S8v!#vq+7EQ7Ff:O4S8w!s3$HQ!#a-$x!vD%Q8?O2S8y!#:c&!#:]Pp-0!#:`qg02C_S8z!sE7f3O6O7S8{!#p-/!#fsBx4__p!#ny$xS8|!u%&22Q23!#PQ$}Q!#n|0!s+$xS8~f0!yS&Q!yS$!s0$f>!#PEr!sv&wO4!yK&2KQ3@Q2LQ8rO2O3S90eQ90Q!%78nzQ65!%6s7!%Dw%H!%Dw+S91p!%z}/!%7$@Q!sU&!%Dd%FQ!%6DA92!s701Q!%5_R!$/G'!#F[$93p!%5oZ41Q!%5M$!%57'44Q3rp!%4rB9!$th%!%4r=!u;$!%4m%Q47Q3gQ!%40>4!#<6%4BO2S95!%,F+96!%/K'97!%/K4Q4F!$i~%3gO2S98Q4JO2Q!%-{'99Q!s]&!$%C$Q!#oS%;Q4MQ!t&+!$l0&!t`5D!%-}19:O2Q98Q5!w6$Dg02DCS9;!sQ%!#44$!#3|$8xQ!#3iZ!#3fY^!#FDN9<Q1EQ8`Q!#E{19=!#E{&>!#E{s2!$n$,99Q9:!%2,%3gQ!$|p$N!s1'O6Q4OQ4P!yL$RO3S9>Q4T!s4$!%1^-9>Q9:!$nmT92!}%;!{>BQ4Y!$zi$!$eC3iQ!%+J2kQ!%'|43r!$ae&9?!%#N&Q93O2S9@Q!%',3y!$bm3!%$W&96O2Q!%$9$~Q!%#20!$~[<5:Q5=Q5D!$g^A5KQ!$zb750O4Q9@Q!$y}%9AQ2wQ!$w`G!vz$_!x?'r!x?$Q96!$wf+Q5XQ93!uL$S9BQ!$wa7!#Ga%!}Q/F!#33%C!s-&DO1O2O2S9E!$wm1!s[%95!sN&FO1S9G!~g,!t33!$x,%!sm+!~{1!t[-9!#FQ$9H!$xE1!s>'IQ5_Q9GQ5`Q9FO!$x;8!sq'I!tB%H!$x@;93!t4+96!#EF%!sU/9B!s5&4OQ5a!vn&3S9JQ5c!v|'!|G,JQ9H!$x6aAp!$Ks$UO2S9K!$xC7!#<I%I!#<I-Lp+!&>l-!$xP@Q!sU&!#<I%GQ!$wlA!$w/8!{-&!zq%!{L&!$s9<!#8R-9C!#8H,M!$sQ;!$wL:5lQ!$te1!tRJ9E!t:=!$tC;5tQ5uQ!$rwC5{Q!$qH8t!~?&!$ot$9NQ2wQ!$noN!z7,MO3Q9E!~?$!#K=$9DQ2KQ8tQ8uf0!}u&G!}E&OQ4B!}_%g02EJ!#w-%G!%E[$9PQ2OO2S9Q!z>$qQ4Jf0!t@&^S9R!~@&9PQ9R!#J3/;O4S9S!#J32=O4S9T!#J3%!#x\'EO2S9UO1S9V!#J@%7:Q!s7%WO2S9X!sT0GO2S9YO1S9Z!sT-!s7$[O2S9\!#>,<WQ2AQ4IO2S9]!$=w+4I!$=w'4JO!$=w09^!$=w/4I!$=w39_!$=w/!sh0!sF$`!#L8t!#KT,!#f6?!#_X'2Q2kO1O3S9aQ7r!$4\&tQ9aO3S9b!#_q&!#uoFx!u,&8}!x}%Q1Of1!yC&c!#uY5x!#LA'V!#LA'VfC!#LABi2y!$<%&!sP%yi2z!s8'!$3{$z!s+$!#e8N9Qg02EjQ!{<$Q!z]%!zM%9VQ9XQ9ZQ!yU>9]Q9^Q9_Q!xA=!#Dhd!#lJVqQ7rQ!x4+!sSA9bQ8VQ!#eT,!xcC!xZ$`!#X1'Q9c!|<%9c!#e=%!x`/!#F:$VfC!#F:Gy!s+$!x5TO3O6!#4r+JO2g02FM!s5%!xBS!x6;9<Q!#HX&TfA!#HXu6!#T269DO3!#S{_Q3@Q9K!#>Z%I!#>Z%d!#>Z6M!#>Z%K!#>Z-!&\b$p!$d=&F!#>Z>MQ!sU&!#>Z%I!#eN/E!#eN'9K!#eN=!~m%!#Q1$!%#YOg!#e=/P!sn%M!#e=+!s<%!%7v19f!%0sExQ4w!%-g$!#HU+!%0O3CO2S9g!%1$MLO2S9h!%/i'~Q4rO4S9iO!%Kt,cO2S9!#L4060Q4lQ5Q!#>X$!t1=!#fF,NO!%0z,!%0''O4S9k!%EOB!%3c$S9lQ4sQ5H!%0w1!%3&%O4S9m!%0wPL!ta-S9n!sK0!#Jz/f0!#Ja$O2Q5PO4Q5|Q4h!#B[+R!#A;%Q!#A;%P!#X>:g02GZQ5rQ48!$xB$O2S9oO2S9pQ!#LL%!#Jp$;O2S9qQ5A!s4%!tb5!%nq%9rQ!$z`19rQ6WO3O1S9sf0Q!$y{/001O4!s{-VQ6OO4S9t!#Z41!x%'Q5qQ4^!t7%u!to&!td/!tL+9sQ9pf!#nM-100O4Q!t$5V!sm?!u;-f0O3O1Q9pQ9u!s}F!u#-9o!wn$!t5IQ1V!vJ%vf0!t810!t84wQ9qQ9tO2!t=,!#N5$5rO2!tE&S9wg02HbS9x!tZ+6!vU=vQ9w!uW;e!s]@!v6<eQ6Wg02J4O6Q6\g02K:!x5+6Q6Zg02LES9yQ5r!zA&3!tp?sQ6ZQ!%$X2O4S9zQ9tQ9q!#P7+9!%^:&!~-/!}H5!|u+9r!|\SQ6?Q!%0W'!t:Kn!t24S9{!t5%!%/>$!}k6Q6QQ6RQ6TQ5E!xc$q!%AAKgQ4f!#59%!%[V2Q3!#7?NM!#6'+4j!u:$!#79-dO2S9!#Nk09lQ4l!%?m$!#79JO!#79-!#6E'O4S9}!#79B!#:%$S9~Q4sQ5y!#792!#9>%:0O4S:!%A5Q!%Bs-S:!%;j'W!sQ$;!~w$2Q6!{V$jQ5J!yO,SQ3X!sK,!xR%!xJ%Q!#QL5!{$$f0O5!z~,!y/+N!z>:_Q!%-''!sR'!#3Y%!#Z%%!%7b$:3!$&36S:4!z-<gQ6hQ!%+K$!#TM4!wT/!vk5:2Q4n!v-4S:!#{k$!#DY$!u~=`!u736WO3Q6kQ!%,D3:4Q6]Q:3!%,D56mQ!%,-$!vi6d!vi9!%3o;!$xG:!$xJ3!s%&ZO1S:!'r',S:7!$w[3:8!s959!%4M%:9O2O3S::g02MPg02N<Q2L!%>l5!sk$!sQ$;!sD&2A!sD-7O!%>o'49!s8$6O1S:<Q!%|_$:<!sb%=O5S:>!#4rQ!}s/!%}#U3Q!%|+DO!v3$?O2S:@O2S:A!#7A9!tT,!wH'!&a0+O2S:B!{I:S:C!%6=/::O2S:DO!%6=1dO2Q:DO3d!%6:/::!%6:&!%678!vo$O4O2S:EO!%67,!s^$:E!$l#$NhQ!#^T+!tl%!%5v$2fQ!%xT':=O3O3S:FQ1bQ1Ig02P9Q1:g02Pb!s-%Q@f0O1O4i2{2bs!|R${Q:@!}m&1wg02R@S:GQ1DO2Q5AQ!s1$g02Rig02SR!yF$;Q:;f0Q:5!%5E$S!%7P&dQ6[!#4h+!sC%QO4!}b&a!~w&:CO2S:Hg02TB!%#X%PQ1R!%$x+3dO!%'{,+01A!s62@!s6-!xA&9W!&o%$!s<&f~!sI51!'QB-!%>L3!s2b!&++>!s$H!u4/Q:@O1S:I!%/1-nla!u|/!+%#$!uZ3!'Tp$2!ur?!#411!s2-2h!tkI1V!s4+6~!%,v<!vwa!%~54!s$D!ts03s!x|/}!s3,^Q1c!&N2$!%2dD!s$%Q1kQ:@Q:FfwQ!%rA%]O1!~g$]Q:IO!$3Q$USQ:F!#@'$!'`f32!%ad,S:JO2S:KQ1OQ1RQ7:Q1kO!$qt$VbS:L!|l$F!#Hr+1RQ:<O2S:MO2S:!&^$&:KO2Q!sS5!#IG$2fO2!#7X$2Q:NQ9yQ2fQ49!~|$Q9x!sy'O6g02W@Q1E!#7F'O1Q:M!u;+OQ1Q!sn&S:OQ8qQ1EQ:OQ:Mg02W]!sK%!sH$3O4O6!sv$X@!s=$:JQ1QQ1k!%&o%:JO2O5O5O:g02YHQ:HO1O;!#u|+5GQ!#7^$PQ!#u|5p+01KQ!#8+$QO2S:R!#u_0p+01JQ!#uN3f0!sZ$O2Q!sW+!#uI2!s`%!sL%S:S!#t8'5GO2S:T!$%D%JQ!$%?$J!#kP/<O4!#kM2>O4!s0$!$Iu$!#jz,HO2S:UO1S:!#kP,!s7%WO2S:X!$&%~!$&%,X!$&%MQ1EQ8Z!$%~1!$M|&p!$%{~!we+Q:T!x1+S!#y85:T!wv&:@!#HC%!sM/:P!s5&!#qw$!yz%3S:YQ5c!z0'!tA+:YQ:S!#y0^A!xV$!#aQ$:Z!s6&J!s6&[!#aa6N!z?&L!#aa,:\p!%F}/G!#aa>NQ!sU&!#aa%J!#aa/F!#aa':Z!#aaC!$7z$!#aaOh!#aa/Q!sn%N!#aa0Q!#zP9!#J0B:A!#J0/S:]!#M;+!#C&$!#J13!%rYE!s8/<!sA4!s5$4!+9P,S:^!#9Z2S:_!s95`!#HY&!%U'$:aQ!%rQ-2:!#H4,_O!%`@-!sA0^!sA&5oO4S:b!#H10!#R-9!#Qu$!s8&!#QE&:R!#TU,uQ:0O4Q4zQ!va/!%Op$!#Ml5!#Fb0aO2S:c!#Fb1:BO2Q:c!#Fb3a!#FbA!%Us':d!#Fb/aO1Q:d!su$!%qnR}Q5I!#US$9jQ!$3@$!#W=BN!#V/+5L!yz$!#W=-eO2S:e!w%4l!#f3$!#W=JP!#W=/!#VI$O!&8xE!#Yo$S:f!xC05U!x;-!s<&v!#YJ-!#WBN!#i;/:AQ9lO4Q9|Q5z!#M;+T!y5&S!y5&R!$%I;5xQ:@O3Q:Rf0O5g02Z!#=A'!#;p/=O4S:g!#;s2?O4S:hQ7E!#sQ&!#;v,IO2S:iO1S:j!#;v,i!#5y$k!$aWT|Q8~f0Q2!uW$XQ2G!#4\$X!$|Hu!u_%!uO/:jQ!u&V!$h<B!#zYE!$h'$:!%$[+!$gF;!w&%:?!$f|t!'PN$!t-&Q!%%>$:!y=%!zH$!$-f$!#;O,1oQ2!'6R$:lO2S:mQ!%x+Y:[!#<s%L!#n+%!#</4P!tG&N!#<p-np!%\y/I!#<p>PQ!sU&!#<p%L!#<p/HO2S:o!#<s&[!#<sC!'#+%!#<sNj!#<s/S!sn%P!#<s0S!#wV2:p!#6[EkQ4c!#6[%|!$@s$!#6[COO2S:!&E`&Q5|Q9l!#6^0fO2!si0:fQ4l!#eU$!#6[JQ!#Hy$r!#h'3O4S:s!#6aA!#8}%S:t!#6a/68!#6a6!#8n%S:u!#6dR!$i\$:v!#6g-~O4Q:eQ9iO4S:w!#6j&U!#6j%T!#6j%S!#vx3^Q3y!|0/!#Lt$xQ!$w0/p!#hE&!sY%f0Q:mg02\1!sZ%!#72->!#K|4@!#K|$:VQ:!$7x0JO2S:yO1!#7%,yO1O2!#6~TYQ!$}1&YfrO2S:z!#3lq2S:{O6!#3q,m!#3q%!#{o+Q!%l^$!{c/!yG;!y62!xS/!wN%MQ!#4K$|O2S:}!#BN0!yE&!xSHS:~Q!%mg;!$,P+d!#4x%K!#4x;O!tg+!#4x+;!w7$!%jn+H!#4x>OQ!sU&!#4x%K!#4x/GO2S;1!#4x%9d!#4xC!$FF$!#4xOi!#4x/R!sn%O!#4x+!#b+$RQ2cQ:~!$[J+f!$[J0!$[:$!s@$d!%ph%:@p+01bp+01ap!%o%'p!&qh'p+01\Q:vQ:qQ2qQ:rQ9hQ3sQ:}Q5xp!$[n?!$k0$!xN?;2Q!%ph$:~O!%ph&:~Q;2O3ef>p!u7$!u&0!t|Hp!%q%gQ:|p!y70!'c7<p!%p|9Q!%pm-S!$lX%QQ!%nL,SO3S;3Q!%nL3!s>$!#>Z$!%g]&SQ2VQ6wO4S;5Q!%k>-S!%k>,;!~C$!%jt'S!%k>4;7!sH3!%k>5;8!tI26|Q70O4S;9!s<0!%i>%;:O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@O2f^Q6sQ;3Q;@fZ!s1$4Q;?fV!s1$5Q;>fR!s1$6Q;=fN!s1$7Q;<fJ!s1$8Q;;fF!s1$9Q;:fBfA!#:r$!s$,!%i>~!%i>fSOLe!'t9+!#9j/?O4S;A!#9m2AO4S;BQ7E!#GG&!#9p,KO2S;CO1S;D!#9s+;C!#5,$E!#9vS!%Kx,!|O$C!#]Tr!+4m/!ua%!uQ/;DQ!u+V89Q!%UA7TO2O1S;!}U$Sf{!%UA~1FQ9[O!%U+6FQ;1!s?+!uhlAQ8Bf0Q;FfzO!%G8u9[!%Ry+;!%TF$eflfk!u7l!z#-Rfw!u9t!w-lFQ!%P@3U!yl%G!u2%vO!%P@{EQ:W!%P-4EQ:o!s<+!u^lLQ8Mf0Q;G!%Yax:W!%Mx+:o!s2&!u3lPQ!%K',^ftO!%K'~QO2S;H!${''!%K',!s<-!%K'&!uYj!$Y_&!%h{%Q7|Q7}Q1E!%h=&aO2!s7&80Q81O3O3Q!%hC8!%Zu&!s+54f2!#Y1&O!s2=!#YU'O4!%Gq~!%hW&7O2S;I!%BU+!$[|'!tAP!%%P94O6!tYA;IQ8VQ!%Mu,!%Mr/!%SLH!s+$x!x/,8RQ22f3Q24f2!%N}$;JO!'pH,2O2Q;!$`S1!%SV-!$]%,!zO&Z!#Ix$Z!#LG%ZQ:lO2f=fsO5!{mr!}gl_Q8bQ!#R9rQ!%U>1H!}9pQ1!$^W~!$^W9!%K>$7t!#bt&8]!$^,R!%>P$f1O2Q!%P92!%x|&EO!%I>y!%@S+K!%8a'K!w^t!%KZ,\fqO!%KZ~O!u=+O!u=uhQ!%Hm&VfoO!%Hmwi2|3FL!%Fg$|Q:xQ:{O6!s4%!%F}&!%HE'!$\Y$!$F;02K!%I::!$Ww7e!ss:!%Hu$!sY;!tV%!#i?W65Q:Z!&b87!$-@'!#[;,!#Tx1!&bE@Q!sU&!#[;%HQ!&adA!&a#B!$us$!s2%!&a#=!$'G'!$\Q+!'Lz%!#tL$!&a>ReQ3MQ9OQ4BO2!%E\$212w!xk,!wC'@Q2L!%C1%D!$\1&;L!sX,!weU;L!%;T/8lQ3z!%Lu7!wq&F!wq/Mp!#YW/!%M&@Q!sU&!wq&DQ!%LIM1Q!%KdQ!#iG%gQ2LO!'Wz%!%KqW!%K\'!%KF-9gp+!%KFbi2}2Hp!u<$}p!%KC91!ux$!%KC7!sD-2!s/$!s'$O8!+0k?3UQ3V!#be$DQ2cQ3^O7e!+@3L!tu%!&Pq/O:!sx6i2~2NX!zO$~!t+Q@!+Vl0!+A<AZ!#eG/C!xT%@!#eG2C!+AE/W!'^89z!y<'!'W=%!y<+!#baAp!xW$!#pM1@!#iY$e!%R+6!'nj$3]Q30Q3[!sE%f{!tJ%!&UP<!yh%F!yh&E!yh&D!yh-7S;NeQ;Nei302LUpB2130i313LZB!s3$1i324SSP2pB0132i334SSP1!s4$3!%RNBi343VAA!sS$4!sSE52BY!sR$5!sRE62ST!sR$6!{^Ci374FRhi!sT$7!sTE82WM!sR$8!sRE92MU!sR$9!sRE:2MI!sR$:!sR=i3;3FI'!w@$;i3<5H!+1x$013<i3=2XP!s2$=i3>2Hc!s2$>i3?2Hw!s2$?i3@3Hfl!s3$@i3A3Hi4!s3$Ai3B3PL!x4%Bi3C3PF!x3%Ci3D3PF!tu$3Di3E4PRNG!s4$Ei3F4HPFX!s4$Fi3G4BLEN!s4$Gi3H4BEND!s4$Hi3I4B!s^'Ii3J4BOD!x;%Ji3K3FOK!s3$Ki3L3FR!w#%Li3M3FPC!s3$Mi3N3A!sM&Ni3O2Hk!s2$Oi3P3A!sL&Pi3Q2HS!s2$Qi3R3PA!tP%Ri3S3DI!tO%Si3T3LOW!s3$Ti3U2F!wA%Ui3V2_H!v~$VpB012!#yd$!vC$25!s+$!#6M$!~k%8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$[!s+$?!s+$@!s+$!{]$2B!s+$!xs%!u9$2!t~$2E!s+$F!s+$!u'$2H!s+$!tv$2J!s+$!v&$2L!s+$!vP$2!++I$O!s+$!xy$2Q!s+$R!s+$!v5$2!{}$2!zU$2!uZ%!u~$2!x4$2Zi3W2H!t:$3Wi3X4fue!yF%Xg02]!,];~!,];~!,];FOVeo").
Qed.
End PrintfCore.
