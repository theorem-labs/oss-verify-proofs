(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_printf_core_width.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 4 of its 299 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/F_printf_core_width.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_mlib Printf_zfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_m2s I_consts. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import IcptSpec. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_printf_core_width () := KReplay.lz_vm "#$2<C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1BDF_printf_core_common7S_WLOOPI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!ven3Lib5Fcsr05fcsr000I!tQ+4Init9Datatypes6option00I!uG:?!s<2>!uW$!sE+=machine_state!t7/!wF4Z!tU>4list00!yb~!yb+ctx_all!tY=uni!tY~!tY-4finvC!xfr4Step8rw_cells!t+s6ImageA5bsegsC56Stdlib6ZArith6BinInt1Z3add!}?>Z03!v|~!v|'8lo!uz&!#3<?7Z_to_bv!t~@1!yD25Logic3and00!u|<2le!sB>t!uyo4Spec6Prelim7zlength!u%82eq!}<?prod!{aq!th$;P!wd$Model6getint!xo~!xo'3sfxK!#5NB1K!v'A1C!xh8notK!#4z@1!w+=bool!w+~odel8is_digi!y||4znthK!uYA2!uY~el7INT_MAX!#6?sExec3evt!#6:sMState2MS!t$s5Frame3mkR!#4t?2C!#?Jw3fcv!|vD!tJp6C!#80$PropExec7seg_rom!uVs3Mem7mem_!#=>u!wz%5munch!#5c~!#5c%1W!u7zwmono!#=e~!#=e&hi!#@ax!|K&stk!yUw8bytes_a!#;7q6FX_lib2zb!s~q9F_pop_arg7va_area!#6]s!#Ev$o!x;u1B9FX_Layout7got_ssp!#=;A2!#N4sCells4cell00K!t'~1!vX{9ssp_guard!~3~!~3'9zb_!#F+7!wo,3nat00C!#9V;!se%!}qtArr;u64s_!t-}4u64s!uO23Nat3mulK!v,@2!sEA1!x$~!x$'7fmt_rngC4!#LP%9micromega;ZifyClasses7rew_iff!#Lw;6of_nat!#PY<mul!t2B5mkrel!#Hv77iff_sym!t,34Znat5Nat2Z7inj_iffK!sf72eq01!tMB6mkapp2!t1+5!t0$8PeanoNa!x@+!tQC!sIA9is_nonneg!vH<>pow_po!sND3pow!#P&74True!#R-=:pow!t'&I!v15:ZM!v<,!s_$!z7$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr!sI8!st13Op2!wk8!sp2!#4@<!#_5$!t8J5!w+<8B!uN&!sH6!z9-CZ!sT$Checker_sound!#Q\A1!sxA=!sx0C!z1<4find!#4378eq_ind_r!#7=n!#Lq26v_addi!#^&@9bv_signedK!#jhC1!sqAD!#^u%_obligation_!sYB;bv_un!tN%!#E+wD!t+'_!tk'add!#ko@3Sem5alu64K!sN@5Instr5aluop01!#lkH4sext!xb~c8alu!xd%!vlr8StepFast;sf_evt_step!v?Hinstr08K!v?Itree02!sSO!wA<!#neA:fetch_word!shZ8is_ecallI!u~M0!y?BDecodeC:d!s-$_any!x8|8sf_congTK!uuY>!#rF&result!{jC3Sem2w0!yJN5!sRG;branch_cond05!}=I6bv_ltu!vx~!vx%!#5TA6!#4=%!tU{<sf_!v<&pc!#D'<ltb!#:C76!#:C$!s_<4lan!u3t7ZBridgeA!#7_'lit_!t8$!#JN;ltb_lt!u:89False_!#<v:5proj!#bfo1P=!#h_$_zfacts:digit_test!#CRE3!#HT75!u;$!#yv~!#yv'8sfx_cons!v2~sD!#rN$!t6$_non!#nT$!#Nk7f_equal!#>ZsExec6evt_eq!{b<!#P35!z21ge!yk=1!sa<7add_0_r!#5_M3!#3%{7sf_btg!#vz~!#vz&7S_WIDTH".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".

Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS SINK TOPOK OUT.
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : fcsr0) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.

  Hypothesis HA : (A + zlength fmt <= 819200)%Z.

  Hypothesis SEP_F : ((839160 <= Fp /\ Fp + 232 <= 847232) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6442336 <= B /\ B + BS <= lo /\ B + BS <= 6451200) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  Hypothesis RIP : rip_stmt.
  Hypothesis HA0 : aext m0 lo q A fmt B BS.

  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (F_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (F_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (F_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_common.arg_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation args_ok_W := (F_printf_core_common.args_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation lo_cells14 := (F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_common.strnlen_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation out_postq := (F_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp m0 lo canary A fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0 HA0).
  Local Notation memset_callq := (F_printf_core_common.memset_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation memset_postq := (F_printf_core_common.memset_postq q gp tp lo).
  Local Notation chkr_W := (F_printf_core_common.chkr_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation ictx_W := (F_printf_core_common.ictx_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation hsh := (F_printf_core_common.hsh B BS q m0 lo A fmt HA0).
  Local Notation chkr_stack0 := (F_printf_core_common.chkr_stack0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_fmt0 := (F_printf_core_common.chkr_fmt0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_pfx0 := (F_printf_core_common.chkr_pfx0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_xdig0 := (F_printf_core_common.chkr_xdig0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_nulls0 := (F_printf_core_common.chkr_nulls0 B BS q m0 lo A fmt HA0).
  Local Notation arg_ok_chk := (F_printf_core_common.arg_ok_chk Fp B BS).
  Local Notation chkr_buf0 := (F_printf_core_common.chkr_buf0 B BS q m0 lo A fmt HA0).
  Local Notation fp_postq := (F_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP).
  Local Notation S_EXIT := (F_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (F_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (F_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (F_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (F_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (F_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (F_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (F_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (F_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (F_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (F_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (F_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (F_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (F_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (F_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (F_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (F_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (F_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (F_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation nullstr_arg_ok := (F_printf_core_common.nullstr_arg_ok Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP).
  Local Notation S_CV_S2 := (F_printf_core_common.S_CV_S2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (F_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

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

        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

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
  Ltac chk0_tac :=
    first [ apply chkr_stack0; try unfold zrepeat; unfold zlength in *; rewrite ?repeat_length, ?Z2Nat.id by lia; lia
          | apply chkr_fmt0; unfold zlength in *; lia
          | apply chkr_pfx0; unfold PFX_A, zlength in *; lia
          | apply chkr_xdig0; unfold XDIG_A, zlength in *; lia
          | match goal with H : chkr m0 ?b ?n |- chkr m0 _ _ => apply (chkr_sub m0 b n _ _ H); unfold zlength in *; lia end ].
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : ro_cells _ _ 825088 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 6442328 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | chk0_tac ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call bsegs m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := idtac.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | lazymatch goal with |- @eq Z _ _ => zl | |- @eq nat _ _ => zl end | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp & BCHK);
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
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Lemma L_WLOOP : S_WLOOP.
  Proof using HF.
    intros x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc m Q pos acc w s2 pfx s2s za pl plp alo ahi j128 _
           FI LOW Hpos Hacc DG G NE HK.
    remember (Z.to_nat (zlength fmt - pos)) as kk eqn:Hkk.
    revert pos acc x5 x6 x12 x14 x15 x16 x17 Hpos Hacc DG G HK Hkk.
    induction kk as [|kk IH]; intros; [unfold zlength in *; exfalso; lia|].
    pose proof FI as FI'. dest_finv FI. unfold lo_cells, ssp_guard in LOW.
    pose proof (proj1 (digit_range _) DG) as DGR.
    rewrite (sfx_cons fmt pos) in G by (unfold zlength in *; lia). rewrite (getint_cons_digit _ _ _ DG) in G.
    destruct (214748364 <? acc) eqn:OV1; [discriminate|]. destruct (INT_MAX - 10 * acc <? znth fmt pos - 48) eqn:OV2; [discriminate|]. cbn [orb] in G.
    apply Z.ltb_ge in OV1. apply Z.ltb_ge in OV2. unfold INT_MAX in OV2.

    assert (Hnx : (pos + 1 < zlength fmt)%Z).
    { destruct (Z.lt_ge_cases (pos + 1) (zlength fmt)) as [|Hge]; [assumption|]. exfalso.
      rewrite sfx_nil in G by lia. cbn in G. injection G as _ <-. apply NE. reflexivity. }
    zs. zs. br K.
    zs. zs. try rewrite (swrap32_small (acc * 10)) by lia.
    zs. rewrite Z.add_0_r, (swrap32_small (znth fmt pos + -48)) by lia.
    rd_fmt (pos + 1)%Z. zs. fix_u8 (pos + 1)%Z.
    zs. try rewrite (lxor_imax (acc * 10)) by lia.
    zs. try rewrite (swrap32_small (acc * 10 + (znth fmt pos + -48))) by lia.
    zs. try rewrite (proj2 (Z.ltb_ge (2147483647 - acc * 10) (znth fmt pos + -48))) by lia. cbn [Z.b2z].
    zs. try change (bv_swrap 32 (0 - 0)) with 0%Z.
    zs. zs. zs. try rewrite Z.lor_0_l. zs. zs. brf K2.
    -
      assert (ND : is_digit (znth fmt (pos + 1)) = false).
      { destruct (is_digit (znth fmt (pos + 1))) eqn:E; [|reflexivity]. exfalso. apply (proj2 (digit_test _ RG)) in E. lia. }
      rewrite (sfx_cons fmt (pos + 1)) in G by (unfold zlength in *; lia). rewrite (getint_cons_nondigit _ _ _ ND) in G.
      injection G as Ew Es2.
      zs. br K3.
      jump (apply (HK (pos + 1)%Z); [zl | | exact ND | unfold INT_MAX; zl]).
      rewrite (sfx_cons fmt (pos + 1)) by zl. symmetry. exact Es2.
    -
      assert (D2 : is_digit (znth fmt (pos + 1)) = true) by (apply (proj1 (digit_test _ RG)); lia).
      jump (apply (IH (pos + 1)%Z (10 * acc + (znth fmt pos - 48))%Z); [zl | zl | exact D2 | exact G | | zl]).
      intros k2 t0' t1' a1' a3' a4' a5' a6' a7' Hk2 Hs2 Hnd Hw. apply HK; try assumption. zl.
  Qed.

  Lemma L_WIDTH : S_WLOOP -> S_WIDTH.
  Proof using HF.
    ltac2:(KReplay.run1z (kr_t_F_printf_core_width ()) [] "#&D&p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000p,2Fpp,1Bp,2BSp,2rap,1qp,2gpp,2tpp,3s0ep,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9ep,4s10!s,%1ep,1Fp,3fc0p,2m0p,2lop,6canaryp,1Ap,3fmtp,2APp,2VAp,5slotsp,3nla!s+$tOOS10g001[S11g002>S12g002\S13Q!s%1g003AS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:Q!s%gg003fQ!t\$4RS1;!tS$!tK&<O1S1=Q1:O2g0057!sU%6US1>Q11Q12Q!ti'?O1pB1000g0077S1@p-0!s7+8>S1AQ1Ag008\S1BQ1AO1!t^:BQ1?O1g009<!xE~!xEkLg00:gS1Cg00;GS1D!zW<!u-m!t|Pf=OJg00<oS1Eg00>MS1Ff>g00?jS1Gp,1qg00@GS1H!zD2Q1;!xK&!s$-2S1Ig00@e!t7&!v$,f9f8f7f6f5g00BQS1JQ19g00C7S1KO2S1Lf4f3f2O<O4g00CUS1Mg00D0S1NQ1Kf=!yx$DLS1Of=g00DhQ!uK'O2S1PO2!sG$FHS1QQ1>g00FbS1RQ1AQ!yf&O2S1SO1S1Tg00GBS1Ug00HfS1V!sm%f>O2Q1K!sm$JMS1WQ1Sg00JoS1X!sm-f=f<O4O2O3g00KOQ1Q!s@,g00KhS1Y!t>%3O1!s^$!|h;MQ1NfIf8O2Q1Of8Q1PO2S1ZO2!sz/HQ!tn+9O2S1[O3Q1Qg00LHS1\g00LhS1]g00NNS1^!sP&:O2!|1$OkS1_O3S1`!t<%Q1KfKO2Q1NfKg00PKS1a!vW&R0S1bQ1FfNg00SIS1cg00TcS1dfiQ!ws$Q1IO2S!yw$!|{&f;f:ffQ!x9'V=S1fQ!#3#%;Q!#4H$gO1S1h!y3'!sq+!sN%!s%z!#4K%j!zS%S1k!zd2!s$FS1lO1S1mO2S1nfef9!u/'Gp,1Af<O2O2S1o!{:'f4f_f^f]f\!sN%fLO2fZfYfXfWfVfUfTfSfROOfQ!uw-!|W/;!s/-;!s8-!s;2<O1S1p!ty3qO1S1r!u;7sO2S1tg00V[S1ufP!y+$X5S1vQ1:O1S1wfOg00XWS1xQ1FO1O7O3!#7=$!s+5i202a7pB1120i212a6!s2$1i222a5!s2$2i232a4!s2$3i242a3!s2$4i252a1!s2$5i262t!s2%6i272t0!s2$7i282k2!s2$8f5Q!#6&~!#6&YCOJQ1Mg00Z;S1yQ1FfDO2!s8%[WS1zg00]3!u+31q!t0&2APO6S1{!tD$fDO3!s`%^XS1|Q1F!s=/Q1E!t+$!z-%qQ!#6|2!{A+}O1S1~!|k$20g00`4!vE&!vAm!v7&O>S21O4!u&%a`S22!tp$!uR$Q1I!s@'c:S23!s@&1Ag00dWS24!#7O%!sf+eoS25!sc$!v|,!v-'gOS26!sh$g00hmS27g00jMS28g00jmS29g00lJS2:!#4$'mgS2;O2O1Q1YQ29O1O3S2<O4Q!so&Q2;Q28Q29Q2:!uG,!sT0=O4O2!s$/Q!#5e$DQ1cQ1df_Q!#5P/!~J&iQ1nf[!~2'!#6}&C!sf%!#37-!s9$!~p5fQfPfOfNfMfLfKfJfIfHOOfG!#3+63!~{4q!~I-2>O1S2?!s8+2S2@Q1ufFO1Q1wfEQ!~?-f6Q!z|%F!z|$Q1zQ!zT'G!z=&!zO,G!zO/GQ20Q!xu&Q!xp%G!xp0Q!xk%!uk$Q!xf2Q25!sT$!xa2!wk&GQ27Q!w{-G!w{$!w]6!t~0H!t~4H!t~/H!t~5H!t~7H!t~;H!t~<H!t~2H!t~7!y[&H!y[&c!y[1bfaf`!y[&_!y[3G!y[5!s9$!z9%f[!ycAOOfKQ!xp%J!xp%I!xp00!vc/J!vc4K!vc/K!vc5K!vc7K!vc;K!vc<K!vc2K!vc9!tj0L!tj/L!tj5L!tj7L!tj;L!tj<L!tj2L!tj5!xM&L!xM&g!xM1ffefd!xM&c!xM3K!xM5!s9$!y'%!#?4&!xU;OOfO!xM&N!xM%M!xM3!vO,N!vO/O!vO5O!vO7O!vO;O!vO<O!vO2O!vO7!tV'P!tV5P!tV7P!tV;P!tV<P!tV2P!tV3!w}&P!w}&k!w}1jfifh!w}&g!w}3O!w}5!s9$!x[%fc!x,AOOfS!w}&R!w}%Q!w}3!v;$R!v;5S!v;7S!v;;S!v;<S!v;2S!v;5!tA'T!tA7T!tA;T!tA<T!tA2T!tA1!wT&T!wT&o!wT1nfmfl!wT&k!wT3S!wT5!s9$!x2%fg!w\AOOfW!wT&V!wT%U!wT2!u~%V!u~7W!u~;W!u~<W!u~2W!u~3!t&'X!t&;X!t&<X!t&2X!t&/!w$&X!w$&s!w$1rfqfp!w$&o!w$3W!w$5!s9$!w^%fk!w0AOOf[!w$&Z!w$%Y!w$3!ug$Z!ug;[!ug<[!ug2[!ug1!sd$\!sd<\!sd2\!sd,!vK&\!vK&w!vK1vfuft!vK&s!vK3[!vK5!s9$!w%%fo!vSAOOf_!vK&^!vK%]!vK35f^!uI<_!uI2_!uI/!sK'`!sK2`!sK'!ul&`!ul&{!ul1zfyfx!ul&w!ul3_!ul5!s9$!vJ%fs!utAOOfc!ul&b!ul%a!ul3!tx$b!u02c!u0'g00oI!yO'Q1Qg0116S2Ag011US2BQ1?!yp/2S2CQ2B!#\'-2DO3S2Eg0125!vx+1Q1QQ2A!sQ$?g013U!sA,O2S2Fg014ng015ES2GQ!s%7g015d!#TB32H!sz$:!su+2S2IO2S2JO3S2Kg016C!ti%p,2HFfdg017nS2LQ2KQ1QQ1Ag018US2MQ2FO1S2Ng0195S2OQ1fQ16O1S2PQ2MQ2IO1S2QO2S2RO3S2Sg019RS2TQ2AQ1A!uV%O1Q2M!s}%O1!uf$Ag01:7!s9%Q2Mf1!sI$f0O1O3!sZ%f1f0O3g01:T!s1$2O3i291ypB0129i2:1x!s1$:S2UQ2FQ!tp$;7S2V!sy$NO2Q2JQ2Rg01;!w&%A!ta'!#g'$1<7!u7$!s%%Og01<WQ2HQ2PQ!sj&PO2Q2IQ2Q!s7'QO2OBO<S2Wf0O4Q2SQ2LQ2E!u=+Q2CO1S2X!s1$DO1S2YO3S2ZQ!v,@UQ2CQ2X!t3'XO2Q2DQ2Y!s7'YO2O<S2[f2O4Q2Zg01=:S2\!w_&]!#_X$!uh$S2^Q2\!tI&_!s?'YO2S2`!s?$!ws$a!s?'!w|$b!s?$!u-$c!s?'XO2S2dg01=_S2e!#P/&!#^/$2f!s6$kO1S2gO2S2hQ1O!s\$fO2S2i!sj'gO2!s?%g01>GS2jQ2f!s<$S2kO2!#[8-S2l!s['!si$mg01>dS2ng01?@S2o!s`%f1O3pB0000i2;2Ha!xl$;S2pQ2mQ2n!si'!t'/!sF$qQ2eQ!u+&8O1S2rO2S2sQ!ty,r!ty'Q!tt&!sH$t!tt3u!t7&!t_&r!t_,!tY'v!tY1t!tY3w!z='Yg01?dS2xO1Q1BQ2xO1g01@PS2y!zZ%@nS2zQ1Af2O2S2{f1g01ALS2|!#fs$4S2}g01AjS2~!s8$g01BHS30g01BlS31!s;'CWS32Q1CQ1Cg01D6S33g01DVS34Q!sL&Q!sG'Q!sB$E:S35!sB;^S36!to%FIS37!uB$KO2S38g01FlS39g01GSS3:!sA$4O2S3;O4g01H6S3<O7Q!t&9Q!s}$Q3;g01HVS3=Q!sh&!z5&2S3>O4Q3<O7S3?O7S3@Q1vQ1CO1Q3@O8g01I=!t#,3O2S3Ag01I_f0f2!|W$\g01JQS3BO!#ip$\g01K1f0f2O2Q3BO3dg01K]!uI%f1O3O4S3Ci2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!y#$?i2@4__x2!s4$@S3D!xm'!#jD&0!z7$f0f!uX$E!#<2$!sA%1!sA%1!xo$3F!y`0?!s+$@S3Gf0Q2YfofaO3i2A7__arith!tZ$Ai2B8__sat129!s8$Bi2C!s8&30!s8$Ci2D!s8'1!s8$Di2E!s8'2!s8$Ei2F5cstr!s5%Fi2G!s5$!sV%Gi2H!s5$!sw%Hi2I4cstr!s4$Ii2J4LZB!sB%Ji2K3LU!s3%K!u`,dO2S3HQ1Ofd!#5B$2eQ1MQ!s9'!#q'$e!#C3$!|g%!#>S'!sa$I!}t%3I!#]_,8!#]6&O2g01L<S3JQ1:g01LZS3K!#?B2eO2S3LO2S3Mg01N=S3NQ12!#^M,!#5P$3OO1S3PO1S3Qg01NeS3RQ3Q!#^~63Q!#l}0S3SO1S3Tg01OHS3UQ3QQ3TO2O3S3VO2S3WO2Q1:!zW$:f0!#@v'!tr,fO2S3X!#ey+3P!s~%YO1S3ZO!y<$[O3i2L1b!z-$LS3\Q!um$!st,3LQ3!#H:$3\!{{$!sB2!sn&]!|1&:Q3]Q3]O3e!sM+g01P;S3^Q19Q3MO2!sv&g01PeS3_!t0+6g01ROS3`g01S7S3aQ!vz$ScS3b!vR$9Q3VO3S3cO3S!}1$TNS3eQ3M!v9$VO3O6!tR'dQ3]Q1:eO3g01V3S3fQ1FfgQ1dp+01C!#Ds/p+01Bp+01Ap+01@!#D|%~!u6&3XO2S3g!#Du0f!uk%hf}f|f{!#E\$fw!#E-:OOfj!#Dx%i!#Dx$h!#Dx&Q3R!yM$7O1S3i!#t+,!y,/!#q?1!#eN4!s>'3S!yU/jO!#Ch23!#sv3S3lQ3UQ3iQ3l!yq%mg01WXS3nQ3a!tl$=!td$pO1S3oQ3U!s7&!sq$2O3!sI&!sA0j!sA'VO4S3p!sf$5O1S3qQ1cg01XDS3r!wm$!s+?g01Y1!#rk$3sQ1WQ1:fkO2Q3sO4!s5&{O2S3t!s8-!x/$O2S3u!sp'!s`'s!s`&S3v!sS+,2gpO2S3w!tK1!sY'w!sY+x!s8%Q3[O2!sL3o!sL+yO4!tV/CO2S3z!uT7!sa'y!sa+{!t/&1nO2S3|!sO3q!sO+}!t0/BO2S3~!t&9u!sY'40!s8&}O2S41!sN3m!sN+2O4S43!u:%w!wa=!s_'z!s_+!t`&Q1iO2S45!sO3r!sO+6!w@-tpO2S47!t&9v!sY+8!w@'h!w@5n!sL+9!w@,Q1eO2S4!u1@x!s_+;!s8&~O2S4<!sN3p!sN+=!w=/AO2S4>!t%9t!sY+?!s8&|O2S4@!sN3l!sN+AO4!s$%fj!#3j&!#8j';Q!#pF/4B!#3I6O7Q2VQ!$4E$3iO1S4CO1S4DQ1WQ4CQ3mO2S4E!#7E$4Dg01Y^S4FQ1FQ2@O2Q4EO3d!#@|$Q1_O2S4G!#@z'Z`S4HQ3mO1Q1_!sM'>Q1Rg01[`S4IQ!v'%JO1S4K!t?$JQ1XQ!s?$Q3pQ3qO4O2S4L!tM&Kg01\LS4M!s{%4L!#Ay$]=S4N!x'$:g01^_S4OQ1@Q1c!zE=!s+$4AQ4@!~]%4>Q4?O4S4PQ!~-+!xM+0O2S4QQ4=O4S4R!x:/DO2S4S!s{14Q3|Q!zk$!}u+48Q4<Q!y~%S4T!|1D!#4C%S4UQ45Q3vO4Q!{R,!#3T&!#9H/gO!#_Q$!#3L$S4VQ!{&3{Q3uQ3}O4S4WQ3~Q!}b%S4XO4fkQ!y2%j!y2%i!#WO,2i2M1tpB012MQ3`Q3aQ3gQ3cO3Q3[f0O5!#>/%3Kg01_gS4YQ3NQ3QQ!#@7%KQ!#?a$1KO2O3S4ZO2S4[!#?a1LO3!#?#%4!#?#31KQ4!#\n$4!#?#'L!#>l'1L!sd$!#>l+Q!#>g$1LO2S4]!sa'3_!sn+6!u<&4YQ!#>V'4ZO3S4^O3S4_Q3e!sB$Q!s<$!#>Q'4_!t:$:eO3Q!#>L$h!yh7!yU6!#B85gO2!#A0%O2!ym$O4Q4SQ4TO4S4`Q1wQ!w]@!vz$!#>+=3!#<^$4a!#=E34b!#=E%4b!wU%cQ!#=@14aO1S4d!#<}%4d!#=;,!x:%!s/$!s<$4ZO4S4eQ3q!|y,!u4%!s2&!zC-!z2%!{M2!v=&L!#4{'fQ41Q42!#5%'k!#5%3!#5+$>O1S4g!#51-h!z}9Q2VQ!#4y'4cO2S4i!#4y&Q!#4t$4BO2Q4iO3dQ!#4i&Q4HQ4c!#4d-!#4L4!un$!#4L$j!#4L&Q4M!s^%4j!su$!#4B%Q!#4=J2Q41!#4=$3~Q40O4!yc,!#=y+!yc4h!yc+S4kO2!~B$O4S4l!#4U+EO2S4m!t;1UQ3|Q3vO4S4nQ!#4r+xQ3u!#3L%O4S4o!#4XA!#6>%S4pQ45Q4?!#4X-!{g4p,1Afh!{]0S4q!#4X24!#74$6O4S4rQ!#A92sQ4Q!#7Y%!#6P&!yA$lQ!xr%k!xr%j!#4q-!#4l%!}y$!#4a/Q!#4\2fQ1gO1S4s!#4d%4s!|5%tO2S4u!#MG64sO2S4v!#4o+w!#4o6u!ui%w!#4o%4v!#4o'4vQ4v!#4o/4]!sV'!#4d%u!#4d:tO3O3S4x!#4a,t!#4a-xQ4v!#4a/i!w%'!xE-!wG/!w6/4f!w$/S4y!w'>!#4?B!$=[-3!s%:h!#4S+z!#4f4{!s95|!#4y&|!wj%}!#4y21;Q3OO1S4~O1S50!#K$+!st$!#5-6fQ!tJ$2O3Q4tO4S51!#53/!v7&lQ!|Z+!|I2!{U%4vO2S5!#<z&!#>'$4yO4S53fl!#C'5!#4x+S54O2S55!{/9!#4{0}O2S56!#4{2hO2Q56!#4{3}!#4{@!u^$O!tJ$7!#4{/}O1Q57!#4{W9Q4<!#4{%zQ48!#4{-!#Ii+!#4{3i!#4{+58O2!~e$O4S59!#4{+FO2S5!t;2pQ3|!#CG$5;Q4mQ4RO!#KOD!#6k%S5<Q45!#6n$!#BD+{!#4j6i!#BD&}!t,$!#4g2UQ3~!#C4%!y''4f!#6N/5=O4fmQ!xP%l!xP%k!#4Y6xQ4v!#4Y$!}o&!yR$!y09!}4:3!}C4;!}@1!}L2!s/-!#[0$!zP%>!}&-5?!};1!s$5S5@!}M&5@!}M$5Ag01`Lg01a8!|~&!}A/!sx$!#U^8!tH$!sA'2Q!}|%B!|H01;!s=$!tK,CQ3UQ5BQ5C!tK%DO4S5E!}{&!}5%\!#JD$ajS5FQ19Q4vQ4kO3S5GQ1t!#?V6!s%2r!t8%H!tA'I!tL,JO2S5Kn010!s#$20000S5L!~+F5AO2S5M!~+255O2Q5M!~+35A!~+BE!~++N!~+/!s^$5N!#MJ$bWS5OQ!~-;59Q!|q+!|`%!{5&;Q5!#=Q&!|n%!{8%f0!{7@9!w=%Q5Gg01d9S5PQ19Q55Q3bQ5B!s2$DO3O3Q!s?+!wN%3qO2O3!vo-101Q5Lg01d^Q5GQ54Q1sQ5JQ3q!xd$D!#tn%1sO!#kH$AQ5JO2O9O4Q5GQ1!#J_$\f0O2S5Q!vp&!xu+58O3f0O3!t{$!sA1!#4W4k!#I9+!s[&bQ1Ffm!#5pD3}Q3~!#5p$5:Q3{!#5p-5<!#5p;l!#5p,RO2Q40O!#[v/IO2S5S!t>7sQ3u!#5@%TQ3|Q3x!s^/HO2S5U!#4q+52Q3v!xN,!u<<sQ4>!s|&VQ45Q4;!#D&/p!#6>6l!#D&&?!#6>6!t#,!#9/$S5WQ4m!#92$!t}+GO2S5X!t4'fQ3z!#8r%O4O4fp!z#%f1Q1tQ!}A3Q1ufo!za%n!$&i-i2N1KpB112Nf1!xhEj!xh-S5YQ3BO3!z'&4s!#C^%AQ4s!#Q@%!#>L$ZO3S5[dS5\Q5[Q3J!zY$Z!zj$!#X{%fDS5]f0!#Qv&!tE4m!tE&S5^!xs%_O2S5`!tM$i2O1z!|x$Of1Q4sf0!#D3%\Q5]!tY,5R!s`%a!s[$g01faS5b!tY$_!tY+!sX%!|1%c!sO$!t#&0g01g=S5dQ5^!#9c,!s%~Q1lO1!s$eS5eO2S5fg01g[Q5^O1S5g!v?25fO2S5h!x;%!#v1+!sH&!$+<$S5i!sF&Of2f1!#uv&S5j!#v5$0!xk&!sX$!sG$S5k!sX$S5l!sR%Q5lQ1Of3f2!sd'g01iE!sc%f1n20!zp'1!zq$000i2P1m!wI$Pi2Q1n!s1$Q!tr&5j!zv$P!s+$Qf0!uA$d!yN0o!yN&Q!u|%mf1O3S5nQ1O!sS$mO2Q1]!sU,pO2S5oO1S5!|Z$!#5|'!sJ/qO2S5qO1S5r!#6-0!sK/sO2S5sO1S5t!sK%QQ1\f!#:W$i2R1E!u&$R!}$+!sb/rO2S5uO1S5v!zi'ie!sN&3B!si$g01jDQ1N!ue&5s!|'&w!u^$!#NU$5x!t&6tO2S5yO1!{A&!w\$!w|&t!xM&!s{+y!vX,!sx$!wy+j_S5zQ5sf>O2f0O4Q5xQ!$47$2SQ2Wf@!$0y-2ZQ2[fBO4!s0$]Q2^Q2_Q2`Q2aQ2bQ2cQ2dQ2hQ2lQ2pQ2qQ2sQ2uQ2vQ2wp-0!xY$YQ!$'?-Q2yQ1AQ!$&y%f!s6<zQ1A!zF%{f1!sE'!#8&%!$'L%Q30!$%T8!$%k?!$%`$!yB$|Q39Q!$&v$!w;%}!$%l%!$%d+!t0V5}Q3=Q5|!sr2g01lFS5~!s`7f3O6O8O8Q3AQ3C!$%t$!$%h$!$%_$!$%W&S4__p!$%e$S!v}'N!|I$O2S60!|#%f1O2f!$fo2!$%=&Sf0g01lj!|y2!#sD%!yJ,f;f?O4!$%Q$!$%E$!$%9$!$%,$!$$y$!$$p$!$$g$!$$^$!$$V$!$$N$!$$G$!s+$R!#B&%R!zl'v!{n$Q4G!s=%n0112L!#A\%0f0O!$%d$R!s+$L!s['p!s[%5b!$pV&!$pT+qO2!s;,QQ1TQ1Uf0Q1KO2Q1WQ1SQ!$rM0qfpO4O2S61O3i2T1l!tV$TfbQ28!x1$q!t&+Q1GfqQ1f!$0$%O2O3S62g01mGS63!tN'!|P0=!|P5?!|PXQ3DQ!$-4&|fnO3!wVe!$+w+qO2S64Q1Ofq!$+w-!s9'!$+w&!#Z2&TQ1UQ62!vr=pfoO4O2!wh&!sU$!vk&u!vk0r!vk/S65O3S66!s}&T!t9%f0!t08rf!#J9$67O3i2U1o!w|$U!sT9Q1KQ66!sV%8g01o3Q5uQ65!$2L$4!uL+68Q61O3g020dS69!tR$!sh'TQ1>!t#$!tO&0Q!$ys/!s>,f0i2V1pn200112V!#;J$12O12T!u{'y!u{0t!yh3:n10112U000210!sj$i2W1e!uY$W!uW;!t&&s!t&0s!t&3;O4O2Q67!#B9'!sg&6;fqO3Q!uk&A!uf-A!ua5Af0!#={%!uW31K!u25!u,A6:!$L0$!xR6sfrO4O2f1!ty&AQ1Kfs!#<r%!s3$t!s3&!su&!uy%!#;i'vO2!v'0v!v'1!sd$!#Df$1K!s+$!$}bAp+01B!$}e+2YO2S6<O!$}e-p+01AQ!$}[$!$}&,!sK$Nf<Q!$|}$!#M{$p+01G!$NN$p+01bQ!$|i2p+01_!$0V$p+01^f9Q!$z0-p+01Xp+01Wp+01Vp+01U!#H?$f=O2p+01Sp+01Rp+01Qp+01Pp+01Op+0!uA%Mp+01Lp+01KO!s<$JQ1tQ1up+01IO1Q1wp+01H!#K%-!#9?1!#9K0!s+%!$xF$!$x4$!$xj%!s+$!$y6$!$yH$!$yZ$8!#Pz%z!#PzD5W!#MP+OO2S6=!#Q/$!s;+SO2S6!$#s'sQ5X!#N9$6?!#n</!sE'!s^+KO2S6!#lj%6A!#Qk;y!#u?-!sl+3z!s_&B!#Qy0V!sK,!tE:MO2S6C!sd&DQ!$-i-4m!s=&E!sy/UO2S6F!sv35S!sR&GQ52Q5V!#RMG!sz+NO2S6H!#nC%!$--,5:!s|&I!#b$/!sf4JO2S6J!sR&K!vZ2p,1Afy!vP4!#V/$S6L!#S??!t1+LO2S6M!sZ&N!s>,RO2S6O!vS-!v#'P!vS/TO2S6Q!sL&4f!s?,PO2S6RQ5T!#Sw'}!{a%f|!#S^${!#S^0X2H!#S_$Xi2Y1wpB012Y!#35GAf8O2Q!#3'5@!#3'3!$IE$6S!s4'a!#;Z$T!#33+F!#33+a!#337^!#33+]!#335!#3-,!v=$Q!~\%!#3#Fp!x^$!sA$I!#3++H!#3+'G!#3+|g021AS6UQ1Ffy!#31E<Q!{;'6OQ!{&$!~^+!zd4!~@,xO2S6V!#]0&6WO2Q!zc&!},26NQ3|Q!z#$!yr+!zF+5U!zF&X!}G$T!}G?6DQ45Q!~E$!|s+6G!|U7x!tb%YO!~B'!|G3!#4h&!x7$O2Q6BO4Q!#5e'4fQ6=Q5W!{S+|!{S&{!{S%z!x&,S6Z!yz,U!$Ce3Tp!#9K'!z$,QQ6WQ6YQ4v!yTA!yR$!yL$!z6&!{:$Ep+01Dp+01Cp!$Do0f~f}OO!t{@[Q2VQ1@Q6!%;Z&@Q6ZQ6[O3ef0fxp!u%+Q6W!tn:!#H{/DO4S6\!#H~2FO4S6]!#RS]!#RV5}!#QnC!$U{7Q!#PA94O6Q3?!#Qb-4!#RlU;Q39Q3;!#Qb&3?O7!#Q=B!s+$@!#Q;0AQ1Mf2Q!$S[+f1f1O2Q!$SQ8!s+$Sf0!#5M$!x|$O2Q2Y!s0$fu!#Q-f!tT&xfx!#CA$x!#CA%^O2S6_eQ6_eQ3J!#Dt16V!#Dj/x!#Go2`!#FC+!%Bk+wf0!#bF%Tg022]!#H,+`fvf1O4!#Q]+xO2Q!#PB'xQ!z5%!y}X!#P$,!vS'!#P'oxO2S6aQ6^!#O|&a!vc%!#O|,f7!u7`!|,4!#[$$!|2,!{4W8!{4$8!$]R&6b!sVH!$_?$mO2!s^&O7!{g;!v%$!#=D'mO2O2f0!w>f6TeO=O6!y\$Xfvf1ffO7i2Z3Es!#Y0$Zi2[2E!#?l$[f0O1i2\1!sp%\!#X~'\i2]1!t3%]!s+%i2^2N!tW%^!s+$N!sO%!s2-!s8+012N!#Ya&Y!#Ya%!#l`8Q5`!sF$!sZ$!#k|4a!#ZF+!#kd1c!s]/0Q5fQ!#iC-h!s^%1!#i81i!s=&N!$`+%6c!#i2%6dQ1N!$`\$!sR'k!sR$S6e!#dK%6eQ1Nf2f3!#d-+239!#i%>!tk$9!s+$!#a_$AQ6dpB1!s;$112:Q5nQ1NQ5mQ4sO2g023Y!#eL,o!#eL1!tg'r!#f15p!#j~$6f!sf-q!#f47Q5zQ5of;O2!#:Y/<!#\V4>!#\VX!#:M55{!#e=`;Q39Q!#e#'S6g!#:F'6g!#9XB!w<$0!xa$!u|-!#98$f0!#m<2{!#c>0O!$dh$!}G`O4Q6f!$;q+!#Bx/qO2S6hO2S6iQ!$ID3!sO/r!#CI$j!$;f'6k!$;f26h!$Ht&!sB&AQ6h!|?'!sN&f0O2Q!sl+O!$<5%6!$CR%!s1$Q6iO3e!sw&!%WT$244Q6hO1O6!t<,!#vH$!s`$!$J:+!tQ'!$<T&6iQ4^O3S6lQ3eQ6i!$J+36lQ6i!$<I/s!#Hg;!s+&x!#GK&Q6MQ5T!#Hm/P!#Hm25u!$J>,UO4O4S6mQ6=!#F|0IQ3|Q5<O4S6nQ6H!s='LQ52Q3{!#HR??Q45Q5W!#HR/B!tT&6jO2S6oQ44!#HB7EQ6@Q4pO4Q6C!#H8+5SQ4;!tA%S6pO4fvQ5KQ1ufu!#F>$t!$>j[3Y!#x[/6q!#xn36r!$3z%6r!#@2$s!$>I/!$3v-!sd$!$>9,fQ3PO1S6t!sI&6tO!$LI'6u!$><5!wM/!w<26o!w<06pO4S6vf!$#j'!$4g,!$3<,6wO2S6x!vI7!$3'16sO2S6yO!$3'1KO2Q6y!$3'26sO!$3'?!uS$!#g@$zO!$3',!s^$6z!$>1W;!#Z7&Q6CQ5V!{I0E!{I05!uk${O2!y_$O4S6|Q6R!za33|!za$S6}!w:-BQ4Q!zY&!{D<X!{D$T!{D0P!#Pp6s!#4M$~O2S70!|x&!{W4I!}h$<O4!x\,4fQ6J!x\+S71O4fwQ!x4%v!x4%u!$=m5!#3d%jQ4^O3Q6j!$=x,sQ!yA$!xw9!|B4;!|66!s%B~!|E3!z@+72!s953!|`&73!|`$74g024U!$GW5!sc$!$=<+!t\&<!sn'5!u'$}O1S76Q3UQ75Q76!sy%7O2S78!|q&!|6:!s%+!$<^&!tp,9O2S7:!|EF74O2S7;!|E26xO2Q7;!|E374!|EA!u#$!|E$7<!|E/!s^$7<O3dQ!$<E=!{L/!{;270!{;071O4S7=fw!$<H$!yj<9!$;y%6xQ3bQ75Q19Q77O3O3Q7:g025AQ6wQ79!w?$!$fh$AQ79O2O5O4p+01PQ10Q!#\S$tQ1cQ7=fwQ!vv%!tC5S7>!#Xu+P!#Xu3!#Vb,!#Xu+LQ6{Q6~Q6~p!#X\0p+01Gp!#X^5!#Xu%!#X\+!$u{+OO!tl@?!#Xf%7>!#Xf'7>Q7?O3ef0p!#`w:!tiN!tf;!$wc+Q1K!%=n7aff!#F6/?O4S7@!#F92AO4S7A!#{la~fp!#RgpsO2S7BQ1Ofs!#{l-!s9'!#Rn%Q!uE%!u5Y!#RhB6b!#QE;6S!#Q5ff2fdfcQ!#iRAOf|!#u^$!%t;1{!#uQ4~O2Q1Nf~!#iG%fof<f;f:!%x=+f4!y#0L!#L74N!#L7\!#_d8!$2t${f1!$2y%3O2!$2hE!#W'9?!#LkA>Q!%5j+!%-O%!#V[&S7C!#`Bh!%6`&Q7C!#`BJi2_4__x!#Jh$_!vK-MQ3EQ3!%fx%6c!$=|$3O2!#`K;_!|}%Gp+01Lf>!#`@lp+0!%vI$Q1Of<!}%&S7DeQ7Def2f1f0O=i2`2H!#X[$`i2a3Hnd!s3$ai2b3H!#Y%%bi2c3Hk!s3%ci2d3a7'!s3$di2e3a6!s3%ei2f3a5!s3%fi2g3a4!s3%gi2h3a3!s3%hi2i3a1!s3%ii2j3t!s3&ji2k3t0!s3%k!s+$8O_O6i2l3NXL!uS$lOBOBi2m3sf!v&%mi2n2D!v&%n!s+$!#Z8A!$59%1!$Oo$!#[9'!sJ%LOBO!w<%m!s-3i2o3RG!sS%o!#|k%e!#:g+A!#:g3@f~f}!%1?%|!#?}%!%7[$!#Dk-d!~6$!%15CfjfiOOfh!%19%g!#:V$f!#s?-ei2p2LU!to$pi2q3LZ!u1%qi2r4SSP!x/%ri2s4SSP!$:[$s!#Za$!#Z_'10121!#Z_,\i2t3VAA!s3$t!sSEu2BY!s2$u!sREv2ST!s2$v!sR+1!sR;w4FRhi!s4$w!sTEx2WM!s2$x!sREy2MU!s2$y!sREz2MI!s2$z!sR=i2{3FI'!w@${!sS$Xi2|2NE!s2$|!s+$]i2}3Hk!wI%}i2~3LOW!s3$~i302F!t3$30i312_!~?$31i324j128!s@$2i333a!v-%33i343alo!s3$4i353plp!s3$5i362pl!s2$6i372za!s2$7i383s2s!s3$8i393pfx!s3$9i3:2!~U%3:!t_$Yi3;2!tx%3;i3<1Q!s1$<!sC$Pi3=2fc!s8$=i3>2Ft!s2$>i3?3x3!s\%?i3@3x3!vc$3@i3A3x!#aN$3Ai3B3x!uJ&Bi3C3x27!s3$Ci3D3x26!s3$Di3E3x25!s3$Ei3F3x24!s3$Fi3G3x23!s3$Gi3H3x2!u3%Hi3I3x2!tP%Ii3J3x2!tP%Ji3K3x1!tP%Ki3L3x1!tP%Li3M3x1!tP%Mi3N3x1!tP%Ni3O3x1!tP%Oi3P3x1!tP%Pi3Q3x1!tP%Qi3R3x1!t6%Ri3S2x!ss%Si3T2x!sr%Ti3U2x!sq%Ui3V2!%G\$3Vg026b!&AP~!&APxei3W3HWL!u;$Wo").
Qed.
End PrintfCore.
