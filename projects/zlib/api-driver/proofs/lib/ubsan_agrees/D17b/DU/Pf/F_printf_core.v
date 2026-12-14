(* reloc14 708a232cad151bdb39792bf8b229638c *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_printf_core_exit F_printf_core_end F_printf_core_exit1 F_printf_core_scan F_printf_core_flags F_printf_core_width F_printf_core_prec F_printf_core_state F_printf_core_dir F_printf_core_t6 F_printf_core_t5 F_printf_core_t4 F_printf_core_t3 F_printf_core_t2 F_printf_core_t1 F_printf_core_tail F_printf_core_intc2 F_printf_core_intc F_printf_core_dloop F_printf_core_fmtu2 F_printf_core_fmtu F_printf_core_cvd F_printf_core_cvu F_printf_core_xloop F_printf_core_cvx F_printf_core_cvs F_printf_core_cvfp F_printf_core_conv F_printf_core_head F_printf_core_p1 F_printf_core_pro.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Export F_printf_core_common.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_F_printf_core () := KReplay.lz_vm "##b-I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Monad1M!t/=unit00C;!t/VD17b2DU2Pf>F_printf_iface?sink_frame_stmt!t+xlags!t+v:topok!t#v8out!s}%4ELinuxProcessSemantics5Riscv7Prelude5bvmap!yvG1I:!tvU6Common7P!tp$L<!s-%_model4parg!z3Y3Lib3Mem8bytes_atC:!vb]5DUImg5psegsC!~,@;bv_unsigned!u,W!v+&<F_fmt_fp_lib2zb!|D,5Lists7ListDef6Forall!}n45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!#4#=Z01!s`>t!s`@2!t]82eq00!v]A7Z_to_bv!x`[4Step8rw_cellsK!#4{@2I!t4Z5Cells4cell00K!skf!w0=3add!sC=mul!uZB1!#3Aa9F_pop_arg7va_area!#4:p7args_okC!{G:5skipn!ux<6to_nat!#9K<prod!#9Kr;fpcall!#6A$!#5Hq8fp_callsC!#=A;length!|0[5Frame3stk!ym=sub!#9hqPC_DEPTH!#7'^:StdioFiles;GLOBALS_TOP!u==pow!t>j9ssp!#3Y$!#:%^7mem_in!#53[2FP4frm!#Bb\6Prelim7z!yY&!xRp<STATIC_SPLIT!#8N8or!}Ad=!tC+coreB!s2-_proof3!#Dn|3of2!#Bgu!s}uA!v4/stmt!v3r<!#7Z%!u1v<!#6Y$s!t%$K!y[;1!s@<2!#Kfa5implM!#7{r<p!s3-!xZ~post3!#3dZ6MState2MS!#9QamkR!#?{;!#Pv&2!t2[8PropExec7seg_rom!x_b:!x_$_mono!w_q@!w_3I!#N'9?!s<2>Riscv!sE+=machine_state!#I_92ex!#M<\!xg&6ret_pc!xka5munchK!#Bm@1!t2bw!wt$!#L_7no!#R3A3Sem7reg_get!#N^]5FmtFp7INT_MAX!tZ88eq_ind_rK!wx;!#4u83and!#58:eq!v[c<!wg$_weaken!sqa7outside!ut87and_ind!zm84True00!s_86or!s^<5Fals!s_;9!sC$_indK!tB=!v\b6sub_fp!#30}stmt".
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

  (** ---- the statements, re-derived closed ---- *)
  Lemma L_EXIT : S_EXIT.
  Proof using LO.
    clear SEP_D DS0.
    first [ apply F_printf_core_exit.L_EXIT; first [eassumption]
          | intros; eapply F_printf_core_exit.L_EXIT; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_END : S_END.
  Proof using GLO HAP LO SEP_F VAHI.
    clear SEP_D DS0.
    first [ apply F_printf_core_end.L_END; first [eassumption | eexact L_EXIT]
          | intros; eapply F_printf_core_end.L_END; first [eassumption | eexact L_EXIT] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_EXIT1 : S_EXIT1.
  Proof using LO.
    clear SEP_D DS0.
    first [ apply F_printf_core_exit1.L_EXIT1; first [eassumption]
          | intros; eapply F_printf_core_exit1.L_EXIT1; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_SCAN : S_SCAN.
  Proof using A0 HA HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_scan.L_SCAN; first [eassumption]
          | intros; eapply F_printf_core_scan.L_SCAN; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FLAGS : S_FLAGS.
  Proof using HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_flags.L_FLAGS; first [eassumption]
          | intros; eapply F_printf_core_flags.L_FLAGS; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_WLOOP : S_WLOOP.
  Proof using HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_width.L_WLOOP; first [eassumption]
          | intros; eapply F_printf_core_width.L_WLOOP; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_WIDTH : S_WLOOP -> S_WIDTH.
  Proof using HF.
    clear SEP_D DS0.
    first [ intro; apply F_printf_core_width.L_WIDTH; first [eassumption]
          | intros; eapply F_printf_core_width.L_WIDTH; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PLOOP : S_PLOOP.
  Proof using HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_prec.L_PLOOP; first [eassumption]
          | intros; eapply F_printf_core_prec.L_PLOOP; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PREC : S_PLOOP -> S_PREC.
  Proof using HF.
    clear SEP_D DS0.
    first [ intro; apply F_printf_core_prec.L_PREC; first [eassumption]
          | intros; eapply F_printf_core_prec.L_PREC; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_STATE : S_STATE.
  Proof using HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_state.L_STATE; first [eassumption]
          | intros; eapply F_printf_core_state.L_STATE; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DIR : S_DIR.
  Proof using HF.
    clear SEP_D DS0.
    first [ apply F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact (L_WIDTH L_WLOOP) | eexact (L_PREC L_PLOOP) | eexact L_STATE]
          | intros; eapply F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact (L_WIDTH L_WLOOP) | eexact (L_PREC L_PLOOP) | eexact L_STATE] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T6 : S_T6.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ SEP_D DS0 VAHI.
    first [ apply F_printf_core_t6.L_T6; first [eassumption]
          | intros; eapply F_printf_core_t6.L_T6; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T5 : S_T5.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_t5.L_T5; first [eassumption | eexact L_T6]
          | intros; eapply F_printf_core_t5.L_T5; first [eassumption | eexact L_T6] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T4 : S_T4.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_t4.L_T4; first [eassumption | eexact L_T5]
          | intros; eapply F_printf_core_t4.L_T4; first [eassumption | eexact L_T5] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T3 : S_T3.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_t3.L_T3; first [eassumption | eexact L_T4]
          | intros; eapply F_printf_core_t3.L_T3; first [eassumption | eexact L_T4] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T2 : S_T2.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_t2.L_T2; first [eassumption | eexact L_T3]
          | intros; eapply F_printf_core_t2.L_T2; first [eassumption | eexact L_T3] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T1 : S_T1.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_t1.L_T1; first [eassumption | eexact L_T2]
          | intros; eapply F_printf_core_t1.L_T1; first [eassumption | eexact L_T2] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_TAIL : S_TAIL.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_tail.L_TAIL; first [eassumption | eexact L_T1 | eexact L_T2]
          | intros; eapply F_printf_core_tail.L_TAIL; first [eassumption | eexact L_T1 | eexact L_T2] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_INTC2 : S_INTC2.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_intc2.L_INTC2; first [eassumption | eexact L_TAIL]
          | intros; eapply F_printf_core_intc2.L_INTC2; first [eassumption | eexact L_TAIL] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_INTC : S_INTC.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_intc.L_INTC; first [eassumption | eexact L_INTC2]
          | intros; eapply F_printf_core_intc.L_INTC; first [eassumption | eexact L_INTC2] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DLOOP : S_DLOOP.
  Proof using GLO LO QHI.
    clear SEP_D DS0.
    first [ apply F_printf_core_dloop.L_DLOOP; first [eassumption]
          | intros; eapply F_printf_core_dloop.L_DLOOP; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FMTU2 : S_FMTU2.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_fmtu2.L_FMTU2; first [eassumption | eexact L_INTC]
          | intros; eapply F_printf_core_fmtu2.L_FMTU2; first [eassumption | eexact L_INTC] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FMTU : S_FMTU.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_fmtu.L_FMTU; first [eassumption | eexact L_FMTU2 | eexact L_DLOOP]
          | intros; eapply F_printf_core_fmtu.L_FMTU; first [eassumption | eexact L_FMTU2 | eexact L_DLOOP] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_D : S_CV_D.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_cvd.L_CV_D; first [eassumption | eexact L_FMTU]
          | intros; eapply F_printf_core_cvd.L_CV_D; first [eassumption | eexact L_FMTU] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_U : S_CV_U.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_cvu.L_CV_U; first [eassumption | eexact L_FMTU]
          | intros; eapply F_printf_core_cvu.L_CV_U; first [eassumption | eexact L_FMTU] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_XLOOP : S_XLOOP.
  Proof using GLO LO QHI.
    clear SEP_D DS0.
    first [ apply F_printf_core_xloop.L_XLOOP; first [eassumption]
          | intros; eapply F_printf_core_xloop.L_XLOOP; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_X : S_CV_X.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_cvx.L_CV_X; first [eassumption | eexact L_INTC | eexact L_XLOOP]
          | intros; eapply F_printf_core_cvx.L_CV_X; first [eassumption | eexact L_INTC | eexact L_XLOOP] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_S : S_CV_S.
  Proof using BS0 GLO HA HAP HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_cvs.L_CV_S; first [eassumption | eexact L_TAIL]
          | intros; eapply F_printf_core_cvs.L_CV_S; first [eassumption | eexact L_TAIL] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_FP : S_CV_FP.
  Proof using GLO HA HAP HVA LO QHI SEP_B SEP_F TOK TQ SEP_D DS0.
    first [ apply F_printf_core_cvfp.L_CV_FP; first [eassumption]
          | intros; eapply F_printf_core_cvfp.L_CV_FP; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CONV : S_CONV.
  Proof using BS0 GLO HA HAP HF HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ apply F_printf_core_conv.L_CONV; first [eassumption | eexact L_CV_D | eexact L_CV_U | eexact L_CV_X | eexact L_CV_S | eexact L_CV_FP]
          | intros; eapply F_printf_core_conv.L_CONV; first [eassumption | eexact L_CV_D | eexact L_CV_U | eexact L_CV_X | eexact L_CV_S | eexact L_CV_FP] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_HEAD : forall fuel, S_HEAD fuel.
  Proof using A0 BS0 GLO HA HAP HF HOUT HVA LO QHI SEP_B SEP_F SFL SFR TOK TQ VAHI SEP_D DS0.
    first [ intro; apply F_printf_core_head.L_HEAD; first [eassumption | eexact L_SCAN | eexact L_DIR | eexact L_CONV | eexact L_END]
          | intros; eapply F_printf_core_head.L_HEAD; first [eassumption | eexact L_SCAN | eexact L_DIR | eexact L_CONV | eexact L_END] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_P1 : S_P1.
  Proof using A0 HA HF LO.
    clear SEP_D DS0.
    first [ apply F_printf_core_p1.L_P1; first [eassumption | eexact L_SCAN | eexact L_DIR | eexact L_EXIT1]
          | intros; eapply F_printf_core_p1.L_P1; first [eassumption | eexact L_SCAN | eexact L_DIR | eexact L_EXIT1] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PRO : S_PRO.
  Proof using BS0 GLO HA HAP HVA LO QHI SEP_F DS0.
    clear SEP_D.
    first [ apply F_printf_core_pro.L_PRO; first [eassumption]
          | intros; eapply F_printf_core_pro.L_PRO; first [eassumption] ].
    (* section variables mentioned only through [ctx_all] stay uninstantiated: any value does *)
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.

  Let HS_PRO := L_PRO.
  Let HS_HEAD := L_HEAD.
  Let HS_P1 := L_P1.
  
  (** the whole function, second pass (f = the FILE) *)
  Lemma L_CORE2 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (st : St) (i : Z) (args : list parg),
      let _ := ctx_all in
      SINK m0 st -> stk psegs m0 lo q -> mem_inv psegs m0 -> bytes_at psegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      rw_cells psegs m0 AP [C8 (Z_to_bv 64 (VA + 8 * i))] -> (0 <= i)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls (length fmt) fmt args) ->
      (0 < Fp)%Z -> (Fp + 232 <= 2^64)%Z ->
      implM psegs (printf_model OUT OUTFP fmt args) st OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core.PrintfCore.POST
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e FPv (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrU.f_printf_core) fc0 None m0 (seg_rom psegs)).
  Proof using FRM0 HS_HEAD HS_PRO SEP_D DS0 VAHI.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 st i args _ HS0 ST0 MI0 BY0 VAA0 SSP0 APC0 Hi AOK FPC HF0 HF1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    unfold printf_model. ienter.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 Fp); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    pose proof FI as FI'. destruct FI' as (MI & MU & WM & _).
    assert (HS : SINK m st).
    { eapply (SFR [(q + -544, q)]%Z m0 m st HS0 MUq WM); (apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]). }
    assert (APC : rw_cells psegs m AP [C8 (Z_to_bv 64 (VA + 8 * i))]).
    { eapply rw_cells_transport; [ | exact MUq | exact WM | cbn [disjoint_from]; simpl_sizes; lia]. exact APC0. }
    stmt (HS_HEAD (length fmt)) as NXH.
    jumpM (eapply NXH with (i := 0%Z) (cnt := 0%Z) (l := 0%Z) (k := i) (args := args));
      [ exact FI | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC
      | exact FRM0 | apply Fok_refl | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.

  (** the whole function, first pass (f = 0) *)
  Lemma L_CORE1 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word),
      let _ := ctx_all in
      stk psegs m0 lo q -> mem_inv psegs m0 -> bytes_at psegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      pass1_ok fmt = true ->
      evt psegs (POST1 0)
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrU.f_printf_core) fc0 None m0 (seg_rom psegs)).
  Proof using HS_P1 HS_PRO DS0.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 _ ST0 MI0 BY0 VAA0 SSP0 P1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 0%Z); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    stmt HS_P1 as NX1.
    jump (eapply NX1; [ exact FI | eapply munch_weaken; [|exact MUq]; unfold sub_fp; cbn [outside]; intros; lia | exact LOW | exact DIG | exact PAD | exact P1 ]).
  Qed.

End PrintfCore.


(** ** Ref/F_printf_iface.v's statements *)
(* [comment removed for export] *)
Theorem printf_core_proof3 : forall (St : Type) (Fp B BS D DS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
    (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z),
  sink_frame_stmt3 Fp B BS D DS SINK -> sink_flags_stmt Fp SINK -> topok_stmt TOPOK -> out_stmt3 Fp B BS D DS SINK TOPOK OUT ->
  printf_core_stmt3 Fp B BS D DS SINK TOPOK OUT OUTFP.
Proof.
  intros St Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary fmt VA i slots args
         HS BY HF Ha0 APC VAA Hi AOK FPC ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB DS0 SEPD HAP HVA VAHI.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  pose proof (L_CORE2 Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA (proj1 Ra1) VAHI BS0 SEPD DS0
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply implM_mono.
  { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
  cbv beta. intros r st' ms' P. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.POST, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W in P. unfold printf_core_post3, SR3.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact Hr.
Qed.

Theorem printf_core_proof : forall (St : Type) (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
    (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z),
  sink_frame_stmt Fp B BS SINK -> sink_flags_stmt Fp SINK -> topok_stmt TOPOK -> out_stmt Fp B BS SINK TOPOK OUT ->
  printf_core_stmt Fp B BS SINK TOPOK OUT OUTFP.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_F_printf_core ()) [] "#/y0p%1p%2p%3p%4p%5p%6p%7p'2p'3p200g0000S10Q!s%$g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1O1S15!s,%6O1S17O1S18O1S19g002YQ11Q12Q!sJ%O1pB1!t?$:f4p-0!s4%!s+%Q10!s8+g003;S1;Q10O1g003[S1<f6g004\O2!sV+!s%1<f!sV$2!s{/!s+5g005<f7f6f5f4f3O5g006Zf8f7f4O3g0088f4!tC$9Qf:f9!s@$!sS$O7Q19!s%}g00:hQ!w:$;TS1=!w1$!w%$S1>O1S1?Q19O2S1@!vq'6!sC%AQ1:f]!uy$9Q!vR&!v2';Q19O1Q1;g00<9O1faf8f7O2g00=Pg00>US1Bf9g00?]S1CQ18fP!sD$@Gf5O1O4g00ARS1D!y6+B3S1Eg00BNS1Fg00BjS1Gf0!s[$CHS1Hf0g00CdS1I!yF'7!xi%O2O2i201cpB0120f6!w5$DBS1JQ19fSg00D\S1KQ18fgO2!sD$EBS1LQ1Bf<Q!tl%R!t7$FHS1Mg00FhS1Ng00GmS1OQ!sa$g00I2S1Pf7g00IOS1QQ1I!z=$S1Rf6O2!s$$1g00IlS1SQ1NO1O3!u_$JLf=f8f6O3Q1FQ1Gf8!t;$K]fkfjfif?f=!tT&_O2!s0&U!sI$M3S1T!x2%MQS1Uf9O1f8O3f7O9Q1Dg00N1S1VQ!s%,0!zi$S1W!s-$!s',g00NQfmfl!tB&hffO7g00OkS1Xg00QDS1YQ10f<O2f<f8O3!vF$QdS1ZQ1BfAf?!th&aO2S1[O4Q1Ff@g00Rf!s?&bO2S1\g00SCO2O2Q!x5$TZfAO2Q1H!sK&dO2S1]g00UmS1^Q!x;&!zM&_!s6$=!s%'>!s<%`!xS%S1aO2fm!sn&e!w3&VJS1bfFfC!uY$W[S1cQ1BfG!s5$X_S1dfIO1!w>$P!sa&`!sB$Y_S1eQ10fEO2!s7$Zg!u&$Q1GftO2S1fg00\BS1gQ1E!s>$I!#4Y,!to%3!s+1!s/5=Q!#4{+h!zl&!s$:S1ifw!tP&Pfw!t=4!tC+4!s`5jO2S1k!sY1!ts/!sh2!s/+!ta:S1l!s3/m!x<%E!vc'[Q1RO2!t{+kfF!{c%Q!vI<!su0n!u]/fvO2S1ofJ!t22\!t21ofG!t2'F!x4&m!|9+c!s?+PQ1]!s_%I!t1+JQ1QQ1RQ1eQ19fH!sm'^Q!z+&7!#3G$g00\\f}f|f{fz!s&$yfxfwfvg00^<!s?+yfuO6ftfsg00_Z!s=-!sR$frO9O>g00a1!sq7O:f0frfqfpfofn!}C0gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBg00bQ!tM&QfO!vC&q!vM+gO2S1pQ1TQ19Q1UfKO1fJO3fIfAO:g00clf~!uO-wQ1XQ!~y%MO2fMfIO3f@O9f?f>f=f<f;!#:l0f6!xv-nf|!wO+|f{O2S1qfO!xZ2p!wy%!sP'qfL!yd2nf}!sl+}f|O2S1rfPO2O2S1s!sN-!~?'hO2S1t!s|%}O2S1u!sE$rfM!sZ%v!sW$u!s]+fM!y:0K!y:%!tC+rQ1a!s9%!s=$4Q1sg00eGS1w!tp,~!tp+~!tB%xfQ!t<%y!tp6iO2!tm%~O2S1z!sB$xfN!sW%{!sT$z!tm,N!tm0L!tV&!t@'x!tm+S1!v:$}f0O3i212SBpB0121f0O1Q1vg00eaQ1yQ1}Q1wQ1{Q1|f0O3O3!sM,n2001000010211000!s'$f3f2f1Otg00f;f~Q1B!#=J$g@S1~f~!{D$MfIO5fPg00h]S20!yZ+!y^%!{\'kfj!{F8SQ1p!{;$QOLg00j=S21g00k?S22!|AaOOfS!#=X$!#5v3!#5g4!s>+`O1!s$>2S23fRg00lAQ19O1S24fQg00lcS25Q1BO1O7O7g00mlp+01@!vO%Q1~!s4$!~m$NfJO5fQQ20!s:%!vM%!vQ%s!uh&lfk!uR8TQ1t!~b$R!vK$o6S26!sl/!shPJQ21Q22!sY+!w,XOOfTQ23fSQ24fRQ!u{+f0Q1!uW$Ag010US27!ug&Cp+01B!s@$!u0$!s0,f~fvfuftfs!tY$!tI7W!|T&kO2fSfRfUf2f1f0OOS28g011\S2!#F}&!s/~!s/A@Q1@!s/$AQ1A!sA1:!s%$EQ1JQ27fC!wF%p+01Jp+01Ip+01Hp+01GfAf@f?!vM,!{,%fEO2!#6y1!#9s$!vS%!x4'!#J{&Of3g0126S2:!t2$O1f2Q24f0!wl,O3Q1Eg013<S2;Q1MQ1Wg014@S2<!#E#$f!#Ci%!tn$O2S2=O4!sN%Q!sI'!wY&~O2S2>Q1PQ2>Q1RO2!sO4p+01UQ1P!s-&j!sI:T!sI&Tp+01SO2O4S2?!sN'?Q1SQ1WO1S2@O3!s$'fhf0!uA'4`S2AQ1B!s:+Q!#DF$0O2S2B!s6$df2O1!s0$1Q1?O1S2Cg015dS2DQ1J!uI'?f0O2!#3@&>!~\$3O1S2!x,$19g016=S2Ff5f!~u$GQ2Fflf1O2O3!#O~$i221kpB112!#;:$Z!tU$ffQ!vc%Ep+01Rf0fD!#;Z%bf0fe!s2&L!sR$!vi$MQ1NQ1Of1O1Q!#J|'S2H!sj$Q1FQ1GfEO2Q1FfEg016gS2I!#:S+!s$1i232m'pB0123O2i243apv!s5$4O2i253fc!sD%5O2i262Ft!s4$6O2i272t6!s4$7O2i282t5!s4$8O2i292t4!s4$9O2i2:2t!#9O$:O2i2;2a7!s4$;O2i2<2a!sl%<O2i2=2a!sl%=O2i2>2a!sl%>O2i2?2a!sl%?O2i2@2a2!s4$@O2i2A2a1!s4$AO2i2B2t!sB%BO2i2C2t!sB%CO2i2D2t0!s4$D!~g~!~g9!s/5!~yLD!~y,K!~~2!~y,D!~~$!~y&F!~y4y!~{6!~y-Q!~t%K!~t;Q!~o'!}S+fg!~j,JO2S2J!~j:p+01@O2S2K!~m$K!~m=V!~J&V!~m=!#38'!~r$!sK$!~Y,fi!~C'!~R%!s5,!~H22CQ!}o'Q!}a%m!}a/!}\5gQ!uU%!}\$Sf0!|q%!}\&f!}\2KQ!}E1F!}E%FQ!}@=!zR$3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?O!|B+!s-$AO!|6+!s-$C!s-&DO2f0Q!|$~!|$mE!|$,L!|,2!|$,!w{$D!|$&G!|$4z!|&6!|$5L!|$Nh!{_,KO2S2L!|$>AO2S2M!|$$M!|$=W!{]&W!|$=!|K+!|,$!#;o$N!sN'NQ!#;g/j!|61j!|6Mn!|6AhQ!uc%!w9$Tf0!{b%!|6&g!|62M!|62G!|6%G!|6~!|6k!{x~!{x9!s/+!|%LF!|%,M!|-2fB!|%'F!|-$!|%&H!|%4{!|'6!|%5M!|%Ni!{`,LO2S2O!|%>BO2S2P!|%$P!|%=X!{^&X!|%=!|L+!|-$!|%%Q!sN'Q!|%1k!|%1k!|%Mo!|%AiQ!uc%!|%$Uf0!{U%!|%&h!|%2P!|%2H!|%%H!|%~!|%i!{v~!{v9!s/5!|0LH!|0,Op+01Np!|:+!#93+!#N@$!|0&JO2S2R!|32!#a22uft!|36O!|3Nk!{j,NO2S2SO4S2T!|6<DO2S2U!|6$U!|6&S2V!{n6Z!{n&Z!|9&S2W!sL6Y!sL&Yp+01X!sN%X!|3$S2Y!|4&m!|41m!|4Mq!|4AkQ2S!|4+Wf0!#f?$!|4&j!|42U!|42J!|4%J!|4:S2ZO!#BJ~!#BJ~!#BJs!|4hD!|42!|&~!{e+!{?+!zz+XQ!zV'!zX+!xX~!xXN!xC~!xCbI!xC,P!xH2fEfA!xC%!#Pp$!#5Q%K!#>[3~!xL6!xJ5P!#5NMl!#5&+OO2S2[!#>[=EO2S2\Q1PQ2\!#>[<[!#4z%[!#>[<!#5k'p+01Y!#5E$]!sN']!#>[0n!#5M0n!#5MLr!#5M@lQ!uc%Ep+01Xf0!#4y$!#5M%k!#5M1\!#5M1K!#5M$K!#>[~!#>[_!{n~!{n9!s/5!|$LL!|$,Sp+01Rp+01Q!{0$!#>S+!#Gr$!|$&NO2S2^!|'1p!#iL0!|:2!|45S!|4No!{k,RO2S2_O4S2`!|7<HO2S2a!|7$a!#>\'b!{o6^!{o&^!#>\'c!sL6]!sL&]p+01\!sN%d!#>\%e!|5&q!|51q!|5Mu!|5AoQ2_!|5+[f0fM!|5-n!|52a!|52N!|5%N!#>\;fO!#>\~!#>\~!#>\j!|4LK!|4,!|/-p+01OfGfC!|4%!#P{$!|4&M!#962p!|+;w!|-6R!|-Nn!{b,QO2S2g!#9<=GO2S2h!|'$h!#9<<!{Z+!#9<<\!sI&\!zX$!{}%i!sN'i!#9<0p!|,1p!|,Mt!|,AnQ!uc%!|,$Zf0fL!|,-m!|,2h!|,2!|Y$FfM!#9<~!#9<Y!{e~!{eY!#8s>HfDf@p!#8s+!#8i~!#8i&!#8L'!#7~'!#7a'dQ!#7=&!#7?'!#5?~!#5?B!x9~!x90!s/>!xTLP!xT,!#\$$p!#n7'!#>I+!#5K$!#5;%R!#5;6!#_J$p!#qY'!xo9!xg5W!#5JMs!#5%+VO2S2j!#5J42OQ1P!s+$!#5=:b!#4r%b!#5=<a!sI&ap+01`O!#q51u!#5/0u!#5/Ly!#5/@sQ!uH%!vd$_f0fQ!#5/,r!#5/1O!#5/1R!#5/$R!#q5~!#q5~!#q5y!{mLN!{m,!{c%p!#5M'fJfFf!{2$!#PJ$!{m&P!{m7!{c?{fz!{g6U!{gNq!{g,TO2S2k!{g6J!{g$J!{g=`!{D&`!{g=_!sI&_p+01^!#=~$l!sN'l!#=~0s!{u1s!{uMw!{uAqQ!uV%!{u$]f0fO!{u-p!{u2J!{u2P!{u%P!{u~!{uS!{P~!{PPO!{P,!#8:,p+01SfKfGf!z|$!#Xy$!{P&QO2f?!{P3!#8:C{!{S6V!{SNr!{S,UO2S2m!{S6L!{S$L!{S=!#7q'!{S=!{v+p+01_!{S%n!sN'n!{S1t!{S1t!{SMx!{SArQ!uV%!vt$^f0!{#%!{S&q!{S2L!{S2Q!{S%Q!{S~!{SQ!{Q~!s/K!{uLT!{u,[p!#^`'p+01X!#A6+!|,%!{u&VO2S2o!#8J4!$?w2p!#AM?!|+6[!|+Nw!|+,ZO2S2pO4S2q!|/3!sJ+PO2S2r!|<$r!#Xn's!{t6f!{t&f!#Xn't!sL6e!sL&ep+01d!sN%u!#Xn%v!|:&y!|:1y!|:M}!|:AwQ2p!|:+cf0fU!|:-v!|:2r!|:2V!|:%V!#Xn;wO!#Aa~!#Aa~!#AaX!|7LQ!|7,Xp!#JL0fMfIf!wU$!#P,$!|7&SO2fA!|43!{}Bp!#98'!|-5X!|-Nt!{b,WO2S2xO!#Xn<MO2S2y!|'$y!#9A<c!{Z&c!#9A<!#Jz'p+01a!{}%z!sN'z!#9A0v!|,1v!|,Mz!|,AtQ!uc%!v}$`f0!#J9$!|,&s!|,2y!|,2S!|,%S!#9A~!#9AI!{U~!{UGR!{U,!#8\$p!{Z+fNfJf!{%$!#Xa$!{U&TO2fBf>!{U1!#8YFp!{Z&!{X5Y!{XNu!{7,XO2S2{!#Af5S!{K$S!{K=d!{$&d!{K=!{n+p+01b!{K%|!sN'|!{K1w!{K1w!{KM{!{KAuQ!uV%!vn$af0!zw%!{K&t!{K2S!{K2T!{K%T!{K~!{KI!{Iy!s/P!{vLX!{v,!#O}$p!#p-'!#A^+!|3%!{v&ZO2S2}!#A^4!$&:,p!$Nk5p!|?1!{|6_!{|N{!{|,^O2S2~O4S30!|#4k!|#$k!#AQ&31!{_6j!{_&j!#AQ&32!sL6i!sL&ip+01h!sN%3!#AQ$34!{}&}!{}1}!{}Lp+01B!|$A{Q2~!|$+gf0fY!|$-z!|$2k!|$2Z!|$%Z!#AT:35O!#AT~!#AT~!#ATO!#J\gPfLf!{4$!#J\%2ofDf@!#JR~!#JR9!#J5'!#Ig'!#IJ'uQ!#H~&!#I$'!#G$~!#G$+!wu~!wu>U!wu,!#tr$p!wz+fQfMf!wP$!#X_$!#4s%WO2fEfAf=!w|/!#4aAp!x%1!w|6\!#4pMx!#4p+[O2S36!#=n5gQ1P!s+$!#=n:g!#4D%g!#=n<!#O`'p+01e!#4g$7!sN&37!#=n0z!#4o0z!#=nL~!#4l@xQ!uV%!vb$df0!#Nn$!#4l%w!#4l1g!#4l1W!#4l$W!#=n~!#=n?!{;p!s/Y!{qL\!{q,!#CP$p!#oX'!#=f+!|3%!{q&^!#ig6!$%O2p!#=w?!{q6c!{qMp!$xl$!{t'bO2S38!{t6{!{t${!{t=n!{Q&n!{t=m!sI&mp+01lO!#rb0p!~5$!{i/!s81!#=]FF!{o@!ua%!uT%!{r$kf0f]!{r-~!{r2{!{r2^!{r%^!#rn~!#rn~!#rn^!{jLW!{j,!#FM,p+01[fSfOf!zx$!#OZ$!{j&YO2!$1q$!{j/!#FJKp+01D!{j6^!#8]Mz!{g,]O2S39O!#X#<SO2S3:Q1PQ3:!{t=!#F0'!{t=h!sI&hp+01g!#8j$!th'3;!#8j0|!#8j0|!{|PA!#8m@zQ!uf%!vh$ff0fX!{y-y!{y13:!{y2Y!{y%Y!{y~!{y;!{<~!{<5!#Nh>TfPf!zh$!#Nh%2}!$1A$f<!#N^~!#N^4!#NA'!#N$'!#Mc'33Q!#M?&!#MA'!#K>~!wbg!s/b!xIL`!xI,gp!#C2'p+01d!#=K+!#tw$!#4_%bO2S3<!#=N4!#xI2p!#=b?!xS6g!#=NPD!#4D+fO2S3=O4S3>!#4h;\O2S3?Q1PQ3?!#TC'@!s~522!#4H$22!#TC'A!sL61!sL&1p+020!sN%B!#TC%C!#=j+F!#=j3F!#4lOJ!#=jCDQ3!%-G+of0fa!#4o+p+01C!#4r1?!#4r1b!#4r$b!#TO;DO!#=p~!#=p~!#=p=!|-LZ!|-,!#FI$p!#5['fVfRf!{4$!#OV$!|-&\O2!$1V$f>!|',!#FIFp!%9/+!|'5a!#=gM}!{\,`O2S3E!#FP5jQ1P!s+$!#=Z:l!#=7%l!#=Z<k!sI&kp+0!|:'F!#6r&F!#=Z/p+01@!{r4@!{rPD!#=`@}Q!u_%!{o$if0f[!#=`,|!#F[1j!{l2\!{l%\!#=`~!#=`1!z|~!z|+[!z|,!#NL,p+01_fWfSf!zP$!#WY$!z|&]O2!$1&$f?f;!z|'!#NLKp+01H!z|6b!z|N~!z|,aO2S3G!z|6x!z|$x!z|=!#N''!z|=!{G+p+01k!z|%H!z|'H!z|4A!z|4A!z|PE!z|A~Q!u_%!z|$jf0!zP%!z|&}!z|2x!z|2]!z|%]!z|~!z|1!zz^!s/k!{jLd!{j,!#4W$p!#jj'!#@p+dp!#t6$!{j$fO2S3I!#@p4!#ea,p!$Kc5p!#A+0!{m6k!#@pPH!{p,jO2S3JO4S3K!{s33EQ1P!s+$!#@c%L!#@=56!#@=%6!#@c'M!sL65!sL&5p+024!sN%!%41$S3O!{q,J!{q4J!{qPN!#@cCHQ3!%=N'23!%Gx,!#@c%G!#@c1E!{w2f!{w%f!#@c;PO!#@c~!#@c~!#@c4!{pL]!{p,!{V%p!#8f'fYfUfQp!#O='!{p&_!%ah$!#h~%!{m&!#IPAp!%4c1!{m5d!{mQA!{m,cO2S3QO!#WF<YO2S3R!{w$R!#8l<o!#8I%o!#8l<!#`_'p+01m!{q%S!#8l&S!#8l3C!{y4C!{yPG!{yDAQ!uo%Ep+01lf0!#_v$!{y,@!{y2R!{y2_!{y%_!#8r~!#8r%!{%~^!{%,!#Q[$p!{-+fZfVf!zU$!#WE$!{%&`O2!$0+$!#H_%!y=$!#QXFp!{-+!{%6e!{%QB!z`,dO2S3T!#@b5pQ1P!s+$!zt:20!#7D%0!zt=!{?+p+01n!zt%U!zt'U!zt4D!zt4D!ztPH!ztDBQ!ub%!zt$mf0!zE%!zt,A!#@h1p!zt2`!zt%`!zt~!zt%!zrU!s/t!{kLh!{k,!xW%p!#mm'!#@`+!#e/$!{k&j!#pw6!#ho2p!#@q?!{k6o!{kQL!{k,nO2S3V!{k53TQ1P!s+$!{k;:!{k&:!{k<29!sI&9p+028O!#pw4N!{]4N!{]PR!{]DLQ!uT%Ep+027f0!%s7$!{],K!#7S1T!{]2j!{]%j!#pz~!#pz~!#pzC!#b~g\fXfTp!#b~+3<!$/H$!#hM%!#bt~!#bt/!#bT'!#b-'!#ai'3BQ!#aE&!#aG-!#_;h!w4ua!w4,!#3F$p!w9+f]fYf!vg$!#VC$!#3`%cO2!$-f$!#DR&p!#M0Dp!w@1!w;6h!#3`PE!#3`+gO2S3W!#3`59Q1P!s+$!#3`:3!#3=%3!#3`<!#gA'p+021!#<M$X!xX'X!#<M3G!#3n3G!#3nOK!#3nCEQ!ub%Ep+020f0!#fL$!#3n+D!#3n19!#3n1c!#3n$c!#3n{!zaL!s/}!{cLl!{c+23!xT,!vx%!#<E'!#[t$!{c&nO2S3Y!#<H4!#_R2p!#<\?!{f523!{fQP!{f+22O2S3ZO4S3[!{i3!|2+hO2S3\!{v$!%Bb&S3]!{V6>!{V&>!#V4'^!sL6=!sL&=p+02<!sN%_!#V4%`!{t,R!{t4R!{tPV!{tDPQ3Z!{t+;!%0J,!{t&O!{t2!%Bo2n!{t%n!#V4;aO!#<g~!#<g~!{kLc!#8P+!#^g,p+01gf_f[fWp!#N/'!{k&eO2!$-Y$!#g\&p!#^dNp+01P!#8P5j!{hQG!{D,iO2S3bO!#Uz<_O2S3c!{e$c!#8]<!#^J'!#8]<4!sI&4!}i%!{_$d!#8]&d!#8]3I!{g4I!{gPM!{gDGQ!uo%!{g$2f0fd!{g1F!{g2c!{g2e!{g%e!#8]u!z_l!#fM>`f\f!z3$!#fM%3I!$,u$!#DA&p!#fCT8!#fCV!#e{'!#eb'!#eE'3NQ!#dy&!#d{-!#bo^!vyC!s/~!s/'!x+Lp!#<R+7p+026p!#h='!#<R'!&8p$o!#3e%rO2S3e!#<R4!#J#,p!$D`5p!#<f0!#<R57!#3hPT!#<R+6O2S3fO4S3g!#3k;lO2S3hQ1PQ3!%Ex&S3i!#3K5B!#3K%B!#<R'j!sL6A!sL&Ap+02@!sN%k!#<R%l!yc,V!#3i3!s8$S3m!#3lKZf1O2S3n!#3o?TQ3f!#3o'?!$~O,!#3o%S!#3o1!%F32r!#3o$r!#3o1S3o!#3rf!s-$!#<X~!#<X5!{hLf!#4n+!#ZQ$p!#4x'fbf^fZp!{C+!{h&hO2!$,A$!#cL&p!#ZQIp!%/m+:!#4u3m!{eQJQ3h!#Ml58!{H$8!#<5<8!zw&8!#<5<7!sI&!~o%!{B%p!#6,&p!#<53L!{J4L!#<5OP!#<5C!ub'!{D$5!&%8,!{D&I!{D28!{D2h!{D%h!#<5m!z4cg!z4,!#ad,p+01kfcf_f!y`$!#UD$!z4&iO2!$+Q$!#C_&p!#adNp+01Tf;f7!z42n!z4QK!#6O+mO2S3q!zA6Q!zA$Q!zA=!#aF'!zA=!zd+!zF$!zA%r!zA'r!zA4M!zA4M!zAPQ!zADKQ!ub%!zA$6!&#P,!zA&J!zA2Q!zA2i!zA%i!zAl!z?:!s/~!s/4!{SLt!#?K+;p+0!#>,$!#g4$!#?K+!#I'$!{S&v!#j>6!#Ln2p!#?\?!#?H5;!{SQX!#?H+:O2S3sO!#L2;20O2S3t!{`$t!{`=F!{=&F!{`=E!sI&!z#$DO!#jK4Z!{R4Z!{RP^!{RDXQ!ua%!tQ$Cf0fu!{R1W!{R2t!{R2v!{R%v!#jK~!#jK~!#jK$!{DLi!{D,!v=$!#ra,fefaf]p!zu+!{D&kO2!$'f$!#e~&p!#]'Dp!%,71=f9!{D20!{DQM!#7q+oO2S3u!{D=1eO2S3v!{D$v!{D=;!zy&;!{D=!#s4'p+029!#7~$w!#7~&w!#7~3O!{R4O!{RPS!{RDMQ!uo%!{R$8!&/B,!{R&L!{R2v!{R2k!{R%k!{Rf!z=Zj!z=,1!zB2fffbf!yi$!#69$!z=&lO2!$&z$!#F@&p!#dGIp!zB+f>f:f6!z=01!z=QNQ3t!#>{5=!y{$=!y{=<!yX&<!y{=!zF+!z$$!y{%x!y{'x!y{4P!y{4P!y{PT!y{D!ub'!y{$9!&#p,!y{&M!y{2=!y{2l!y{%l!y{d!#=_9!s/~!s/4!{>Lx!{>,?p+02>p!#iI'!#>s+!#DN$!{>&zO2S3y!#>v4!#H/2p!#?2?!#>v5?!{AQ\!#>U+>O2S3zO4S3{!#>y;4O2S3|!{^$|!#W@'}!{>6J!{>&J!#W@'~!sL6I!sL&Ip+02H!sN$40!#W@$41!{\,^!{\4!s8$S42!{_Lbf1O2S43!{b@\Q!uv$4!{e'G!$kM$S45!{h/[O2S46!{k0|!{k2z!{k%z!{k&S47!{n]!s-&!#??~!#??3!#uMghfdf`!{0,Q3Y!$&S$!#e'&p!#uCT@f<f8!#uCR!#t{'!#tU'!#t8'3_Q!#sl&!#sn-!#qbH!vHQm!vH,4!vM2fifef!u{$!~W%!#3%%oO2!$%n$!#BZ&p!#c1D!vT2!$G`%5!vO-4!~~QQ!~Z,3O2S4!%$/53b!~n$b!#;N<?!~E&?!#;N<!#x|'p+02=!~h%9!sN&49!#;N3S!~p4S!#;NOW!#;NCQQ4!%$='2<!&31,!~d&P!#;N1b!~a2o!~a%o!#;N[!#:DK!s/}!{CL|!{C,Cp+02Bp!#h='!#;F+<p!#@~$!{C$~O2S4:!#;F3!#DJ8p!#;Z:!#;F5C!{FQ`!{F,BO2S4;O4S4<!#;F;8O2S4=Q1PQ4!#C~&S4>!{66N!{6&N!#;F&4?!sL6M!sL&Mp+02L!sN%@!#;F%A!{T,b!{T4b!{TPf!#;C$B!{W@`Q4;!{W+K!$a/,!{W&_!{W14!#D#2!'2q$f~!#;:'C!{ZU!s-&!#;:~!#;:5!{JIo!{J,!#t#,p+023fkfgfc!zn,!{J&qO2!$%,$!#d8&p!#s|Np+01\!$j%%7!{G-6!{GQS!z{,5O2S4DO!#SA<kO2S4E!{D$E!#7t<!#sU'!#7t<@!sI&@p+02?!{>%!$qS&4!$qS4U!{F4U!{FPY!#7tCSQ!uo%!{C$>!%{x,!{C&R!{C2!$`b2q!{C%q!#7tU!ysH!#zy>lfhfdp!#zy+3e!$$:$!#B$&p!#zoT!$Ez%OOf4!#zoL!#zO'!#z%'!#yd'3kQ!#y@&!#yB1!#y3EFf6f1O2Q!#y,3!#wwF!#:|]!s/k!#;lJp+01A!xV,Gp+0!z}$!#dm%!#;o+!|D%!#3K$p!%%|$!#;o4!#422p!#<'?!#;o5G!#3NPd!#3N+FO2S4G!#3N<2<O2S4HQ1PQ4H!#3N<R!#3'%R!#3N<Q!sI&Qp+02PO!#h/4f!#3@3f!#3@Oj!#;`$I!#3C?dQ4!$uu'2O!s:%B!#3F0c!#3F1H!#3F0!x4&Q!%8s$C!#;i'J!#3ON!s-$!#;i~!#;i=!#4k?r!{;,!#p7$p!#4u'fnfjff!zZ,!#;`%tO2!$$>$!#`h&p!#p7Ip!%#%+!$e&%OOf6!{8&9!{8QVQ4!'?153VQ1P!s+$!zv;D!zS&D!zv=C!sI&!#G3$!#;F$!$7=&4K!#;F3X!{+4X!{+HFf8f1O2!{2&\!#;LC!uh'!{/$A!%uV,!{+&U!#LB1V!{+,fQ1Fft!#;EM!yG?s!yG,:!yL2fofkfgp!#5$'!yG&uO2!$#Q$!#B'&p!#v]Np+01`!$DP&OOf7!yG&:O1f3!yGMW!#58+9O2S4!'0q53u!yT$u!yT=!#v2'!yT=!yw+!yY$!yT%!$=Y&4M!yT4Y!yT4Y!yT43!yT89!yT-]!yTDWQ4!'0v'2B!%s_,!yT&V!yT2u!#Az1u!#Az$u!y[L!#=<o!s/Y!#=rN!'8f+2Kp+02Jp!#c`'!#=r+!xB%!#=r+GO2S4N!#=u4!{~3p!#>1?!#=u5K!#5cP!'95+2JO2S4!'02=2@O2S4PQ1PQ4!'02<2!'8j%2!'B7<2!'B7%2Up+02T!#=u5j!#fe$Q!{D0!s;&RQ!#={Jn!#={$S!{D@hQ4!'09'2S!s:%F!{G1!'9B14P!#={4G!#={'!'9H&S4T!{D'S4U!{S=!s-&!#f}~!#f}K!#7T0u!{>,!#Za$p!z^+fqfmfip!zU+!#7T%wO2!$#4$!#cD&p!#o1Dp!$|?1!$fR%OOf9!{8&<O1f5!{8MY!zo,;O2S4V!{8>!y6$W!{8$W!{8=G!zm&G!{8=!$/['p+02E!#7a$!$e{&4!$e{4[!#7a3[!#7a35!#7a7;!#7a,_!#7aCYQ4!$rq+D!&=n,!{@&X!{@2W!#7a1!'oq$fw!#7aE!yW6v!yW,=!y\2frfnfjp!#53'!yW&xO2!#~N$!#DP&p!#ugIp!y\+!$F-&OOf:!yW&=O1f6!yWMZQ4H!#=x5ZQ1P!s+$!y=;H!xr&H!y==!y`+!yB$!y=%Y!y='Y!y=4\!y=4\!y=46!y=8<!y=-`!y=D!uh'!y=$E!%si,!y=&Y!#=x1Z!u%$NQ1O!#6~$!+#_+!yQ,x!yQ%x!yQD!#=`~!s/J!#>+N!'/4+2Op+02Np!#fF'!#>++H!x[&!#>+&KO2S4Z!#>+4!#~n,p!$>w5p!#>@0!#>+5O!#>+P!'/[+2NO2S4!'/[=2DO2S4\Q1PQ4!'/[<2!'/8%2Z!{[=!'=z%2Yp+02X!#>+5n!{M4n!#T{N22!#=~$]!{J@lQ4!'/\'2W!s:%J!{M1!'/b14\!#=~4K!#=~'!'/h&S4^!{@5S4_!#5p+!s-$!#=~~!#=~M!$-:Itfpflp!$-:+3y!#}l$!#b]&p!$-0T!$d>%OOf<!$-0,8!#bYA!$,h&!$,B'!$+}'40Q!$+Y&!$+[1!$+L18!#5w7>f1O2Q!$+F64!x`$!$+%$!$'u3!#5N'4!#5N1!$'p8!w4,y!w4,@!w92fufqfmp!~T+!#;R%{O2!#~_$!#B,&p!#unD!w@2!$BY&OOf=!w;&@O1f9Q24f1!#37G]!~n,?O2S4`!#3744DQ1P!s+$!#3&:K!~_&K!#3&<!$2U'p+0!|f$4S4a!xX'a!#;_3_f1!#381!s8+!'q%$1!wB&df9!xm8?!#;f,c!#;f>1!u|%!uo%Ep+02Hf1!&>?'b!sF%\!#3?-1!v&$!y>'5!#;f:{!#;f${!#;f;!#;L~!#;L7!s/5!#;^NM!{G,Sp+02Rp!#f>'!#;^+L!xu&!#;^&OO2S4b!#;^4!$#-,p!#4N5p!#KT1!#;^4S!#;^O2!#;=,RO2S4c!#;^=HO2S4d!{Z$d!{Z=!';#%2^!{Z=!'2H%2]p+02\!#;^422!#;^2!s8-!#;^F6!#;^$e!#;^>20Q!ud%!{B$[!#;O$N!#;^0o!#;^1d!#;^4O!#;^'O!#;^'f!{:5S4g!#:-%!#;^~!#;^UJQ27f{!{%,!z?3fwfsfop!z6+!#7J%}O2!#~B$!#c%&p!$-DNp+01h!$cr&OOf?!z{&BO1f;Q24f3!z{/g0180Q27!$0A=xftfpp!$0A+4:!#y;$!#=O&p!$07T!$<b%OOf@!$07,<Q24f4!tl,Q27!|j;1a!|I,CO2S4!$l@54L!|]$!&t/<2O!|:&O!|]=!$0H'p+02M!#99$!#zO&4i!#993cf5O3S4j!|n/!s;%Q!#9<'5!#9<'=!#9<7C!#9<,g!#9<>5!v#%4!$lP+Lf5!&9s'b!sF%`!|u/5!v,$!#9<&9!#9<9p!%Y:&!tQ$@!#9B9S4k!#9E~!#9Es!+3e,2Wp+02Vp!#ac'!#9B+!x~'!#9B&SO2S4l!#9B4!#Z1$p!#eZ'p!#9V?!#9B5!'5r6S4m!#9E=4!{Y,VO2S4n!#9E=LO2S4o!{f$o!{f=!&j1%2!'6,<2!&}:%2ap+02`!#9E56!#9E36!#9EO:!#VFB24Q!ua%!w4$_!#93$R!#9B/23!#9B1o!#9B4S!{7+!&j^&S4p!{<7q!#7j%!#9B~!#9BQ!v;%i2E3ms!+4=$E!y<0!$>a'!$>;'!$=v'4@Q!$=R&!$=T&4!#Fc1!s8+!#4M$4!#4M'<!#4M7!#G,$!$=U<4p!$=U44!$=U,!sF$!$=U/4Q4=!#4D+8!#Lr2!$=P5Q1EQ4jQ4k!#3t~!#3t7!s/5!#4-J!#4+<p!%e:&Ip!&E_%!#45&4lp+01Af|!#<s$flfhp!#4'T!#=@%!+Ep$!#4''PQ24fH!#4'-rQ4mO3Q!{h~!{h\f0!#>E8c!#5I+EO2S4!$so54VQ1P!s+$!#5]:!$26'!#5]<P!sI&!w^%!#>E$!&`6&4t!#>E3ef7!|s2ff8!|s/8!|s+@!|s8F!|s%!$2h;8p!$2h4!s:$!$2h+!s5$!$2h/8Q4H!|v,<!|v3!$2]3g018NS4uQ!|p~!|pyZp!#aP'p!}#&!x-$!%o+$Hp!#P]'!#>#+VO2S4vp!&aT&@f{!#Hl$fkp!#|g'p!$;o5p!#GY6!#I2%OOfW!}$&ZO1!+Oy$K!#F^-!t~;!#?v+!tu&4v!#?i4!tbR!#?i4Z!#R,P7!|z,YO2S4w!#?f=OO2S4x!}/$!&3a$S4y!|g8!'3s%2e!}2$S4z!sL8!&{@%2dp+02cO2S4{!#?o39!#?o39!#?oO=!#?oC7Q!uj%!w'$!$4S1!#?o%6!#?o1x!#?o4V!#?o'!'4V&S4|!#;%4!#5R%!#7&~!#7&Of}Q!~h~!~hA!~_U!~Z12Vp!%e9&Kp!&S$%!#\9%!~_,UO2S4}p+01Cf~fzfv!#yD+!|sLp+02?!#yb&OOfV!|x&YO1fRQ24fJ!~\7!t{8!~_'!tu&4!&}B4!teS!~_5Y!~_Q6!~>,XO2S4~!#<[5[!~R$[!#<[<!~%+!#<[<!'-C%2cp+02b!#K:58!~I48!~IP<!~ID6Q4!&}?'2a!~I%T!~I15!~I2[!~I5U!~I+U!$eO[!s-&!~F~!~F%fy!~>~!~>9!~5U!|312Up!%t]&Jp!&^2%!#gC%!~5,TO2S5!x-$Bf}fy!#o}$!$3+$!|ILp+02>!#pC&OOfU!|N&XO1fQQ24fI!~57!t{=!~8%!tx&50!~85!thR!~85X!~8Q5!~8,WO2S51!#=q=MO2S52Q1PQ5!+qp$S53!}}A!#=q$54O!#W&?p+02aO2S55!~N47!~N47!~NP;!~ND5Q!uj%!w5$`!~N%S!~N14!~N152!~N5T!~N+T!~N~!~Nafu!~F~!~F0!~=L4r!#RzX!#_|~!#_|,!#Rq~!#RqCfq!wu~2!#7'W!wd12Sp!#Mn-1!w?$!$42$!#7'+RO2S5!+w?%!#Mn'!$S_$!wtLp+02<!#oz&OOfS!wy&VO1fOQ24fG!#7'6!t{M!tn'!yi2!tnR!yi5V!#71P3!#6h+UO2S57!#71=KO2S58Q1PQ5!%\f$S59O!#fD?!#71%:!sL8!'d[%2`p+02_O2S5;!#7135!#7135!#71O9f1O2S5<!#74?3Q!um%!wB$^!#74$Q!#7402!#7418!#744R!#74'!'v7&S5=!#77~!#77Hfm!~0y!~#U!{}12Rp!#M6-1!{U$!#uM$!~#,QO2S5>!#M6-!$d~$!|/Lp+02;!$Gr&OOfR!|4&UO1fNQ24fF!}|7!txM!tk&!}y0!tkR!}y5U!}yQ2!}X,TO2S5?!#M>5OQ1P!s+$!#M>:!}C+!#M><!'wp%2_p+02^O2S5@!}f44!}f44!}fP8!#AqC2Q!uW%!}c$]!}c%P!}c11!#MA1O!}c5Q!}c+!'oP~!'oPHfi!}Xp!}OU!{P12Qp!#LP-!x4%!$IR$!}O,PO2S5A!#LP-fep!{]Op+02:!$=m&OOfQ!{b&TO1fMQ24fE!}O7!txM!tk+!}O-!tkR!}O5T!}OQ1!}O,SO2S5B!#<J=IO2S5CQ1PQ5C!#<J%D!}<A!#<J%E!sL8!$6x'p+02]O2S5F!}b43!}b43!}bP7!}bD1Q!uj%!}b$\!}b%O!}b10!#<G1C!}b5P!}b+!+&a~!+&a@fe!}Zg!}QU!$?+2p!#Ka-1!{,$!$?5%4b!#w]-!%/Z$!{RLp+029!$5w&OOfP!{W&SO1fLQ24fD!}D7!tkX!$@m~!#MS$!$<L{fa!xs^!xjU!vx12Op!#Je-1!vS$!$py$!#7=+NO2S5G!#Lb-fc!w,Pp+028!$=^&OOfO!w2&RO1fKQ24fC!xw7!txM!tk0!xw&!tkR!xw5R!$[FP!+Zm+2QO2S5H!#7==GO2S5IQ1PQ5I!#7=%J!#6o7!$FF'!#7=%K!sL8!+Qk%2\p+02[O2S5L!#7=31!#7=31!#7=O!,@^$5M!$[O?oQ5!$cs+Z!s:%M!#7@/1!+Z|15I!#7@4N!#7@'!+[&&S5N!#7C~!#7C$f]!}>U!}5U!{612Np!#Iv'f~p!$TT'!}2,MO2S5O!#Kp-fbp!{@Op+027!$ld&OOfN!{E&QO1fJQ24fB!}27!tuJ!th2!t;$!thR!}/5Q!}/Q!+[n+2PO2S5P!#Ko5GQ1P!s+$!#Ko:!|Q+!|w&Q!sL8!+nE%2[p+02ZO2S5R!|w40!|w40!|wP4!#A6B1nQ!uZ%!|t$Y!s:%L!|t1!+[k14G!|t5M!|t+!+[q~!+[q$fY!|iL!|`U!zd12Mp!#I/'f}p!$,8'!|`,LO2S5S!#K%-fap!zqOp+026!$ap&OOfM!zv&PO1fIQ24fA!|`7!tuJ!thf!|`5P!|`QmQ4!+3S54s!|S$s!#:O%T!|0A!|V&U!sL8!$o@'p!$0U%5V!$nx3o!|V3!s8-!|VG3!|VD!u]'!|V$X!s:%K!|V1l!|V2s!|V5L!|V+L!|V|fU!|NC!|EU!$v`2p!#H0'f|p!$vf+4Z!#Iu-f`p!zIOp+025!$o?&OOfL!zN&OO1fHQ24f@!|87!th~!th4!$xCI!$sz\fQ!x%:!wxU!v112Kp!$==,p!#|^'!#5?+JO2S5W!#I'-f_!v>Pp+024!%Cf&OOfK!vC&NO1fGQ24f?!x,7!tuJ!thj!x,1N!#5?PkQ5!#>M4Q4hQ1P!s+$RO2S5X!#4q7!$|h'!#5?%Y!sL8!,Ek%!$%|%O2S5Z!#5?3m!#5?3m!#5?O1!#Hh$[!#5B?!u`'Ep+02V!s:%I!#5B0!,<D14h!#5B4J!#5B'!,<J&S5\!#5EdfM!|21!|%U!z,12Jp!$:_&p!#|>'!{~,IO2S5]!#Gw-f^p!z7Op+023!%5]&OOfJ!z<&MO1fFQ24f>!{~7!trG!tel!{{/M!{{QjQ4o!{{6;!{{$;!{{&^!{UA!{{&_!sL8!,NE%!$%\%O2S5`!{{4l!{{4l!{{P0!#><C!u]'!{x$U!s:%H!{x1i!{x2;!{x5I!{x+I!#><cfI!{m$!{dU!yk12Ip!$86&p!#~9'!{d,HO2!#E6-f]p!yuOp+02!&Dk'OOS5afI!y}&LO1fEQ24f=!{d15a!zH+L!zHQiQ5!&$j5!#OT'AO2S5bQ1PQ5!&$w$S5c!z/A!zU&d!sL8!%M3'p!$$D&e!zU4k!zU4k!zUO1o!zUD!uj'!w}$T!s:%G!zU1!,U{15b!zU5H!zU+!,V%\fE!zM$!zDL!%Sg2p!$`C&p!#z\'Q4N!#C8-f\p!z5Op+021!%pr&OOS5ffH!yo&KO1fDQ24f<!z:2!sI1!z:9!%R&$!%QsEFfJ!$]$$!%Qm1S5gQ!%PVFfA!#;-0!vg:!vb12!x?$@f{fwp!#st'!~,,FO2!#A|-f[p!vlOp+020!%`N&OOS5hfG!vN&JO1fCQ24f;!vq2!sI6!~,IgQ5CO4S5!&o\2Q4`Q1P!s+$!}{$jO4S5k!}X6!%WB'!}~&lO4S5m!sO6!,~k%!#x#%O2S5nO4S5o!~+$S5p!~/,i!~/4!,s34C!xy8If!$z?+!,s<5S5q!~82!uu%!~8&R!s:%E!~81!,sH14`!~85F!~8+!,sN&S5r!~;Ef=!z9$!z0:!$_'2!$/A$p!#p]'!z,,EO2!#@--fZp!z$Op+01o!%mv&OOS5sfF!yb&IO1fBQ24f:!z,2!sI6!z,IfQ4!#874Q3zQ1P!s+$!#aA:!yS+!$-2<S!sI&!#tY$!$TJ1S5tp+01h!yp4h!yp4B!yp8H!yp-l!#9#C!u]'!ym$Q!s:%D!ym1!-+m13!+f/$NQ1Of>O!%%4<E!z%+E!#9;Cf9g018hS5u!yr3!$Z>2!$%w$p!#qX'!yr,DO2!#?~-fYp!ymOp+01n!&B7&OOfE!yL&HO1fAQ24f9!yL,S5vQ5v!yR>eQ5IO4S5w!#?c;=O2S5xQ1PQ5!'s=&S5y!yB?!ye&S5z!sL6!%|g'p!#sF$O4S5{!#4]%|!yn'}p+01gf9O3S5~!yq0!s;$!x'$cQ1Bf9!x_&dfA!yx8G!yx-k!yx?9!v',!yx&P!s:%!++4&b!s5%d!yx/9!v1$!yx'=!yx>D!yx+D!%0-:60O2g019CQ27Q5vO2Q5uQ5~Q60g019!&It&!wo+!wI+!w++5{Q!v`'O3S61Q!ve+Q10g01:hS62Q5t!-[a$1;nS63!#8\-;O3S64!vz,;!vz+!#8f%!#87-;p!#874!s:$!#87+!s5$!#87/;Q4`!vN,?!vN2!#8+2!x=$D!ve%p!%53&Q1Hf1Q5!$~c$1!sI/Q4`!sG-j!sG5p+02U!sI-l!sI9T!sI-n!sI%S65Q1EQ65g01<KS66!ts-!vP/<!vP+D!vP&g!vP,<p!%lW4!s:$!%lW+!s5$!%lW/<Q4P!vP,@!vP2!%lL+!t['3!vP0if3!uA%3Q58!uA'7!vS05b!sJ-c!sJ'8!v33W!sL-d!sL'9!sL3V!sL-e!sL':Q66O2S6;O!xB&!tP%!t2%!sj%6:Q!sE%!u;%!tp14;!%,z$Hf4Q5!%X5$!wz4X!sI-_!sI9W!sI-`!sI&!x7'Q63!x0&?O2S6<!s\$dfG!#3Y7M!y6$!#\t<?p!#\t4!s:$!#\t+!s5$!#\t/?Q4h!xV,C!|$3!#\i/!uP21k!%>a$Hf5Q52!us5Q4h!sG-X!v<9Y!sI-Y!w&;!sI,Z!sI%S6=Q1EQ6=Q!{y1!v_'H!v_8N!#Jy$!%^h;@p!%^h4!s:$!%^h+!s5$!%^h/@Q4\!v_,D!|73!%^]/!|5/Q4sf7!uN%7Q5T!uN'>!ut3[!sL-U!sL'?!sL3Z!sL-V!sL'@!{g&A!x%5m!sV,4x!w=,!tM%!t,%6@Q6A!u0,!tg4\!%,3$Hf8Q5QO!x$8[!sI-R!sI&!ww%!{_$dfK!wn8Q!{O%!$//;Cp!$//4!s:$!$//+!s5$!$///CQ5I!wn,G!{O3!$-|,!vJ3o!#>'$Hf9Q5H!u_5Q5I!sG-J!v$9]!sI-K!sI9\!sI-L!x1'BQ1EQ6B!{M1!vW<R!{G%!%RQ;Dp!%RQ4Dp!%RQ/!s5$!%RQ/DQ4d!vW,H!{G3!%RF,!#8T12_!#=`$Hf;Q5E!uH'C!un3^!sL-F!sL'D!zy&E!sT31!sT-B!wS7C!sG-D!sG,!tF%6DQ6E!t},!tZ4_!#<8$Hf<Q5@!sc&66!uP&!w21!#=g$!$\O2S6F!w5,Gp!$\R4Gp!$\R/!sI$!$\R/GQ58!w5,K!zf3!$\G'!u133f=!u1%=Q57!v778!sG-9!sG5p+02a!sI-:!sI9`!sI-;!wt'G!vz$G!#731!v$-Hp!%GF4Hp!%GF/!sI$!%GF/HQ4o!v$,L!z73!%G;'!z53bf?!tq%?Q55!tq'HQ66!uB35!sO-1!vQ72!sG-3!v-9c!sI-4!sI,6H!s+&!v11!tT$63!v4&Kp+!%1c&S6I!v7&b!&=<$!%1f+!sL$!%1f/KQ4!#It,O!v73!%1[%!tx37!-w|%fAQ4w!ud64x!sG-y!ud9e!sI-z!sI9d!sI-{!wD'J!v+$J!v+2!ui'c!+\<$!+q\+L!t~$!ui/LQ5!#Ee,PO!#L_<!+qv$!s0$!#L_/Q63!tm%M!sL&S6K!t=&Mp+028!t=/MQ5!%?h,Q!t=>X!t=+X!t=-!v339fC!v3%C!#R=+[!sS&!z22H!sQ-P!tU$R!sO7p+02g!sQ/!s7$!#R_$!sS8f!sS3f!x?$!sU'S6L!wj$L!wj2!vB'N!u=$!vB/NQ4c!vB,R!vB>Y!vB+!+de-!{n$bfOp+!'<'$6M!t&,OQ5B!t&,S!t&>Z!t&+!,,F+!uq3;!-UZ$Hf!'s{+2]O2S6N!wG7B!sT-P!tV$!wG<i!sQ/!s7$!wG>h!sS3h!wy$!wG,O!wG$O!wG2!v4-PQ5?!v4,T!v4>[!v4+[!v4,63!sn&QQ57!sn,U!sn1S6P!sq0\!sq+!+S0&!uO3=!-GF$Hf!'fP+2_!u|7Q57!sQ-P!tT$!vz<k!sQ/!s7$!vz>j!sS3j!wT$!vz,Q!vz$Q!vz2!u`1]!u`+!+Ml&!vQ$!sE'^O2S6R!sH&!+ui$!tU3?!-A:$HfI!v$,aO2S6S!v'71!sT-PQ51!v'>m!sQ/!s7$!v'>l!sS3l!v]$!v',T!v'$T!v'2!uQ'!+>m$g01<gS6U!v@'ip+02!&wD$!s|&!+B$$S6VQ!/,E$S6W!sS'PQ4w!#n$$6X!s^-6Vp+02>!sS%Y!u,3A!-5t$Hf!'PP+2cO2S6Z!v[64w!sT,6!#Pi9o!sI-V!sI9n!tB-!uK$n!v{$!vI,[!vI$[!vI2W!y/'ip+030O2S6\!v7+3!+=C$S6]Q!$I[&!tA/B!,~i$Hf!+5r+2dO2S6!#V`5!sH,ZO2S6_!sa-PQ6_!w%&`!uR830!sT,6]!v@;!sw-!s7$!uz$!uu,a!uu$a!uu0S6bQ!ue/1!ue&c!ue%!yI,n!sD$!yI-31!vM+dp!&5z$O2S6e!sW'!'{Z,\O2S6f!uW&g!so-!s`%A!s`%h!uG3D!-3A$HfN!sq,fO2S6i!v{66f!sT,6g!vc92!sw-!u9$2!}/=31!sv-!#]B'j!va$j!yX2e!yX'!vC$!uC$k!vF,2!ug&S6!}q$E!y\5E!,nG$H!/2K&p!#9A-!u\1N!sQ-PQ6N!vs&m!u:93!sT/!s7$!ug>2!sS,6!#c[%S6n!ug$n!yJ2oQ!uW/3!ul+pp!&CR$!uN&GfQO2S6qQ1HfR!uQ,!tP$S6rfOQ5u!sQ&I!,N,$Hf!&wR,kO2O!/#?$4O1i2F3H19pB012Fi2G3H1!-tF$GQ6qQ6rg01=CS6s!#N~'000!}'0`O2f!vJ$t!t5&PQ6!,Qm%2S6ufL!t[%!sW,bO2S6v!,OA$HfT!sW$!'L|%!td+!t]'H2H!s2%HQ6tQ6uQ!tW4p+037fSO2S6w!sv'p+03!'en%2S6xfI!v-+39fUO2S6yQ1Hf!#}]%39!sQ+z!tN3I2H!-v^$IQ6wQ6x!tN;TO2S6{!s{/8!s?$!s}%|fF!tP/VO2S6}Q1Hf!$1a%39!sX$!sS%~!tR3J2H!-y-$JQ6{Q6|!tR35u!{[0K!,e;$!tX$!w9'!#7R%S70O1S7!{a2Z!sW-PQ6Z!#<P'S72O1S73!sU,6yQ6zO2S74O1S75!{P38!sp$6|O2S76O1S77Q1EQ77!#WM$78O2S79O2S7:O2Q70!~<%p+02L!v2$7;!v2&!u,'nO!~e$sQ!s@%!&dR,o!yC$6!-~t$Hf!'\P+30!sZ&!v;%f0!sI$6sg01=`Q6sf0O2S7<pB212Gi2K2H6!s2$Ki2L3H2!x[%L!wA%f0O!-}U$KQ71eQ5uQ73Q7:Q7!#A%&6^!u-%=!x:'Q6^!v\&!u+$=!u+&!#7Y,eO2!{Q'5!u4-PQ6i!s`,!u22Q!t~&H!tx%!tq;3!tq%5Q79Q74!v{+3:!ts%>!z//!+JD%!tu%>!tu'p+03!'Vs%2f4!tm/p+03<!sZ,!to:I!toA5!to%7Q78Q76Q63Q6}Q6~Q6sQ!{u%!tR':!{z$!tT$3!tT3;!sG$!tVAJ!tVA7eS7?!tY&66Q7?g01>?O4!s$'!sj-I!w?-GS7@i2M3H18!sp$Mi2N3H1!/++$N!t/+GQ6h!y6'mp!#7h%7A!s6$lp+02BO2Q6oQ!s9&pp+02CO2Q7@!s|%!su3p+01iO6S7Bi2O3H1!/,6$Oi2P3H1!sJ%P!tK/Y!tK'`!{u&S7C!s6$]p+02?O2Q6bQ!s9&cp+02@O2Q7!/AH$O!su3p+01gO6i2Q3H1!#44$Qi2R3H1!$&N$R!sQ,i2S3H1!#4d$S!s=+Ri2T3H1!|f%T!s=+Si2U2H!vf%U!s<+Ti2V2H!vo%Vf2O5i2W2H!#::$W!s+$Kf2!sR&Ui2X2H!s2%X!s<+V!s+$J!s6+Ki2Y2H!tz%Y!s<+X!s+$I!s6+Ji2Z2H!#;=$Z!s<+Y!s+$H!s6+Ii2[1H!s1$[f2O5Q6!,5^&!$8X'!$8<'!$7t'5oQ!$7M&O3f1O2ei2\2Ha!sm$\i2]1!s1%]g01>[Q61Q5}O2ef1O6f0!zQ,!s$Ai2^4REST!sp$^i2_2MU!s2$_f1f0O2n2111!/F;$12!s/$0!wW%[f|f0O!yh%[!sRC!s+$3!sL%i2`1xn20!sQ-12`!sQ14!sw'!sL@5!sLH6!sLCi2a3x3!z<%a!sSEb3x3!s3%b!sSEc3x2!zC%c!sSEd3x2!{>%d!sSEe2b!{T%e!sREf2b!wo%f!sREg2b!zr%g!sREh2b!~7%h!sREi2b!|4%i!sREj2b!}-%j!sREk2b!x%%k!sREl2x!vR%l!sREm2x!vR%m!sREn2x!vR%n!sR=Q26p+!,rt:!-l~&pfo!/J97!#@3%flO2fTfSfV!/PL%MS7Dei2o1P!tM$o!s+$Ei2p3st!&2>$pi2q1r!s1$q!$8#%AQ27Q28Q7D!#pg,Ei2r2s'!s2$r!s+$]eO:i2s2P3pB212s!s+%i2t4VAHI!sx$ti2u3HVA!s3$ui2v3HA!tX%vi2w4SEP!#8j$wi2x4SEPF!s4$xi2y3BS!v\%yi2z2H!sh%zi2{3FR!#:e${i2|2M!t6%|i2}3SS!t%%}i2~2TQ!s2$~i304SP!t]%30i313GLO!s3$1i322!s2&2i332!#5:$33i343FPC!s3$4i353AOK!s3$5i362Hi!s2$6i373VA!tf$37i383A!sY&8i393Ha!u4$39i3:2H!uM$3:i3;2BY!s2$;i3<2HS!s2$<i3=4args!s4$=i3>5slot!s5%>i3?1!tA%?i3@2!vj%3@i3A3fmt!s3$Ai3B6canary!s6$Bi3C2l!xZ$3Ci3D2s!sN%Di3E1m!s1$Ei3F2fc!s2$Fi3G1!tq%GpB012!{i%!#3o$!#4J$:i3H3s!#<o$3Hi3I3s!#<e$3Ii3J2s!sL$3Ji3K2s!s^$3Ki3L2s!sp$3Li3M2s!|;$3Mi3N2s!{s$3Ni3O2s4!s2$Oi3P2s!~_$3Pi3Q2s!~?$3!x5%;!s+$<!s+$=!s+$>!s+$?!s+$!#@k$Ai3R2!w=&Ri3S2s!t}%Si3T2s!s>%!#:d$!z2%!wt$2Di3U2tp!sD$Ui3V2g!s2%Vi3W2s!s2%Wi3X2ra!s2$Xg01?`!%Eq&!$y='8ei3Y4HOU!yZ%Yi3Z3T!yM&Zi3[3SFL!s3$[i3\3SFR!s3$\i3]5OUTF!zw$3]i3^3!si'^i3_5TOP!sk&_i3`4SIN!s4%`i3a2B!yU%ai3b1!uI$3bi3c2F!u'%ci3d2S!xg%do").
Qed.

Theorem printf_core1_proof : printf_core1_stmt.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo canary fmt
         BY HF P1 Ha0 ST LO GLO SPHI SSP MI HA HAP A2HI.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in LO, GLO, HA.
  pose proof (L_CORE1 AddrU.a___libc_exit_fini_1 0 0 0 0 ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) (bv_unsigned a2 + 8)%Z [] a3 a4 HF
                      ltac:(unfold PC_DEPTH; lia) ltac:(unfold GLOBALS_TOP; lia) SPHI HA ltac:(lia) HAP ltac:(lia) (proj1 Ra1) ltac:(lia) ltac:(lia)
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 ST MI BY) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply evt_mono.
  { apply C; [ | exact SSP | exact P1 ]. unfold va_area. cbn [u64s map concat]. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_printf_core_common.bytes_at_nil; lia. }
  cbv beta. intros ms' P. unfold POST1 in P. unfold printf_core1_post.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SSP').
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact SSP'.
Qed.
