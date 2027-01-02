(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate FormatSecond to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require FormatFile Blockp1 Blockstate Blockdir Blockdirs Blockpstar.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require FormatFirst Blockt6 Blockt5 Blockt4 Blockt3 Blockt2 Blockt1 Blocktail Blockintc2 Blockintc Blockintcw Blockfmtu2 Blockfmtu Blockcvd Blockcvu Blockcvx Blockcvs Blockcvfp Blockconv Blockoloop Blockcvo Blockcvc Blockconvn Blockhead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFloatCalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_printf_core_exit F_printf_core_end F_printf_core_exit1 F_printf_core_scan F_printf_core_flags F_printf_core_width F_printf_core_prec F_printf_core_state F_printf_core_dir F_printf_core_t6 F_printf_core_t5 F_printf_core_t4 F_printf_core_t3 F_printf_core_t2 F_printf_core_t1 F_printf_core_tail F_printf_core_intc2 F_printf_core_intc F_printf_core_dloop F_printf_core_fmtu2 F_printf_core_fmtu F_printf_core_cvd F_printf_core_cvu F_printf_core_xloop F_printf_core_cvx F_printf_core_cvs F_printf_core_cvfp F_printf_core_conv F_printf_core_head F_printf_core_p1 F_printf_core_pro.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require FormatModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model2 Printf_sn2 Printf_ref2 Printf_ref2r.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit Stdio_kitI F_syscalls StdioFiles MonadF MonadF2 RtCells Strnlen_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_pop_argL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Pf Require Import Printf_zfacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_iface F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".

Section CANSEC1. Context {rc : runConstT}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.zb_length in *; cbn [length] in *; unfold zlength in *.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z) (RB RDst : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt3 Fp B BS D DS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt3 Fp B BS D DS RB RDst SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt rpfx : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.

  Hypothesis HA : (A + zlength fmt <= (addr! (AddrAUS.d__ZTVN11__sanitizer17SymbolizerProcessE + 0x30)))%Z.

  Hypothesis SEP_F : ((AddrAUS.d__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= AddrAUS.d___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrAUS.d___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : ((AddrAUS.d___abort_lock <= D /\ D + DS <= lo) \/ (AP + 8 <= D /\ D + DS <= VA) \/ (AP + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47))%Z.
  Hypothesis DS0 : (0 <= DS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rpfx AddrAUS.a_printf_core_3 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RDI : inreg RDst D DS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_D : rng RNG D DS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_pfx : rrng RNG rpfx.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis RR_D : rrng RNG RDst.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_pfx : rclean m0 rpfx.
  Hypothesis RC_B : rclean m0 RB.
  Hypothesis RC_D : rclean m0 RDst.

  Local Notation ctx_all := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.W Fp B BS D DS q lo AP).
  Local Notation appW_W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.appW_W Fp B BS D DS RB RDst q m0 lo AP VA LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation ashsafe_W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.ashsafe_W Fp B BS D DS q lo AP VA slots LO GLO SEP_F SEP_B HAP SEP_D DS0 KH).
  Local Notation env_now := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.env_now Fp B BS D DS q m0 lo AP VA slots LO GLO SEP_F SEP_B HAP SEP_D DS0 KH ENV0).
  Local Notation rc_now := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.rc_now Fp B BS D DS RB RDst q m0 lo AP VA LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation arg_ok_s_W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.arg_ok_s_W Fp B BS D DS RNG q lo fmt AP slots).
  Local Notation Fok := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.Fok F).
  Local Notation Fok_refl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.finv Fp B BS D DS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.fmt_rng fmt HF).

  Local Notation sink_store := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.sink_store (St:=St) Fp B BS D DS SINK SFR).
  Local Notation sink_call := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.sink_call (St:=St) Fp B BS D DS SINK SFR).
  Local Notation arg_ok_W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.arg_ok_W Fp B BS D DS RB RDst RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation args_ok_W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.args_ok_W Fp B BS D DS RB RDst RNG q m0 lo fmt AP VA slots LO SEP_F HAP KH RBI RDI RC_B RC_D).
  Local Notation lo_cells14 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.pop_arg_callq RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va).
  Local Notation strnlen_callq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.strnlen_callq Fp B BS D DS RB RDst HSTRN RNG q gp tp m0 lo AP VA slots LO GLO QHI SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img ENV0 RC_B RC_D).
  Local Notation out_postq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.out_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation out_callq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.out_callq (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D).
  Local Notation fp_postq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.fp_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation fp_callq := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.fp_callq (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D).
  Local Notation S_EXIT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_EXIT (St:=St) Fp B BS D DS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_SCAN Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_FLAGS Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_WLOOP Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_WIDTH Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_PLOOP Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_PREC Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATEM := (FormatModel.S_STATEM Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRM := (FormatModel.S_DIRM Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_END (St:=St) Fp B BS D DS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEADM := (FormatModel.S_HEADM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONVM := (FormatModel.S_CONVM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.body_loc Fp B BS D DS q lo).
  Local Notation S_TAILM := (FormatModel.S_TAILM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinvM := (FormatModel.tinvM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUTFP RNG ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6M := (FormatModel.S_T6M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5M := (FormatModel.S_T5M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4M := (FormatModel.S_T4M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3M := (FormatModel.S_T3M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2M := (FormatModel.S_T2M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1M := (FormatModel.S_T1M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2M := (FormatModel.S_INTC2M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCM := (FormatModel.S_INTCM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2M := (FormatModel.S_FMTU2M (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTUM := (FormatModel.S_FMTUM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_DM := (FormatModel.S_CV_DM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_UM := (FormatModel.S_CV_UM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_XM := (FormatModel.S_CV_XM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_SM := (FormatModel.S_CV_SM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FPM := (FormatModel.S_CV_FPM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_EXIT1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1M := (FormatModel.S_P1M Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_PRO Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Notation sfx := (sfx fmt).
  Notation qq := (q + -544)%Z.
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Notation FPv := (Z_to_bv 64 Fp).
  Ltac hush := idtac.
  Ltac seps := idtac.
  Ltac seps_all := idtac.

  Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.zb_length, ?length_map, ?length_firstn, ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
  Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
  Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
  Ltac body_reg_stk := exists rstk; split; [ exact RC_stk | split; [ inreg_side | exact RR_stk ] ].
  Ltac hypMU := match goal with H : munch _ m0 _ |- _ => exact H end.
  Ltac hypWM := match goal with H : wmono _ m0 _ |- _ => exact H end.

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
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.zb_length fmt) as LT;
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

        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
  Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _ => k M end end.
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Ltac stmt H := let NX := fresh "NX" in pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.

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
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ _ [C8 (Z_to_bv 64 AddrAUS.d___stack_chk_guard)] |- _ => exact H end
        | match goal with H : rw_cells _ _ AddrAUS.d___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | first [ zl | (unfold zlength, zrepeat in *; rewrite ?repeat_length, ?Z2Nat.id in * by lia; lia) | idtac ] | |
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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.zb_length prefix) as LP;
    let BB := fresh "BB" in pose proof (bytes_at_bound _ _ _ _ BODY) as BB; rewrite LB in BB.
  Ltac mk_tinv :=
    lazymatch goal with |- tinvM ?m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      unfold tinvM, body_loc;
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

  Local Notation S_CONVNM := (FormatModel.S_CONVNM (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_OLOOP := (FormatModel.S_OLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation oloop_post := (FormatModel.oloop_post q gp tp).
  Local Notation S_CV_C := (FormatModel.S_CV_C (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_O := (FormatModel.S_CV_O (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCW := (FormatModel.S_INTCW (St:=St) Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PSTAR1 := (FormatModel.S_PSTAR1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PSTAR2 := (FormatModel.S_PSTAR2 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM1 := (FormatModel.S_DIRSM1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM2 := (FormatModel.S_DIRSM2 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation pstar_ok := (FormatModel.pstar_ok fmt).
  Local Notation S_DIR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_DIR Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_common.S_STATE Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Lemma L_DLOOP : S_DLOOP.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_dloop.L_DLOOP; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_dloop.L_DLOOP; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.

  Lemma L_XLOOP : S_XLOOP.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_xloop.L_XLOOP; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_xloop.L_XLOOP; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.

  Lemma L_RENDER_SCAN : S_SCAN.
  Proof.
    first [ apply FormatFirst.L_SCAN; first [eassumption] | intros; eapply FormatFirst.L_SCAN; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_RENDER_DIR : S_DIR.
  Proof.
    first [ apply FormatFirst.L_DIR; first [eassumption] | intros; eapply FormatFirst.L_DIR; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_RENDER_DIRM : S_DIRM.
  Proof.
    first [ apply FormatFirst.L_DIRM; first [eassumption] | intros; eapply FormatFirst.L_DIRM; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_RENDER_DIRSM2 : S_DIRSM2.
  Proof.
    first [ apply FormatFirst.L_DIRSM2; first [eassumption] | intros; eapply FormatFirst.L_DIRSM2; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_RENDER_T6M : S_T6M.
  Proof.
    exact (Blockt6.L_T6 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RSK RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_stk RR_B RR_D ENV0 RC_stk RC_B RC_D).
  Qed.
  Lemma L_RENDER_T5M : S_T5M.
  Proof.
    exact (Blockt5.L_T5 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D L_RENDER_T6M).
  Qed.
  Lemma L_RENDER_T4M : S_T4M.
  Proof.
    exact (Blockt4.L_T4 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RSK RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_stk RR_B RR_D ENV0 RC_stk RC_B RC_D L_RENDER_T5M).
  Qed.
  Lemma L_RENDER_T3M : S_T3M.
  Proof.
    exact (Blockt3.L_T3 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RSK RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_stk RR_B RR_D ENV0 RC_stk RC_B RC_D L_RENDER_T4M).
  Qed.
  Lemma L_RENDER_T2M : S_T2M.
  Proof.
    exact (Blockt2.L_T2 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFL TOK HOUT RNG rstk rfmt rpfx ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RPF RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_pfx RR_B RR_D ENV0 RC_pfx RC_B RC_D L_RENDER_T3M).
  Qed.
  Lemma L_RENDER_T1M : S_T1M.
  Proof.
    exact (Blockt1.L_T1 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RSK RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_stk RR_B RR_D ENV0 RC_stk RC_B RC_D L_RENDER_T2M).
  Qed.
  Lemma L_RENDER_TAILM : S_TAILM.
  Proof.
    exact (Blocktail.L_TAIL Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 RG_stk L_RENDER_T1M L_RENDER_T2M).
  Qed.
  Lemma L_RENDER_INTC2M : S_INTC2M.
  Proof.
    exact (Blockintc2.L_INTC2 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI SEP_F SEP_B HAP HVA SEP_D DS0 RSK RG_stk RR_stk RC_stk L_RENDER_TAILM).
  Qed.
  Lemma L_RENDER_INTCM : S_INTCM.
  Proof.
    exact (Blockintc.L_INTC Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO RG_stk L_RENDER_INTC2M).
  Qed.
  Lemma L_RENDER_FMTU2M : S_FMTU2M.
  Proof.
    exact (Blockfmtu2.L_FMTU2 Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_INTCM).
  Qed.
  Lemma L_RENDER_FMTUM : S_FMTUM.
  Proof.
    exact (Blockfmtu.L_FMTU Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_FMTU2M L_DLOOP).
  Qed.
  Lemma L_RENDER_CV_DM : S_CV_DM.
  Proof.
    exact (Blockcvd.L_CV_D Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_FMTUM).
  Qed.
  Lemma L_RENDER_CV_UM : S_CV_UM.
  Proof.
    exact (Blockcvu.L_CV_U Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_FMTUM).
  Qed.
  Lemma L_RENDER_CV_XM : S_CV_XM.
  Proof.
    exact (Blockcvx.L_CV_X Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_INTCM L_XLOOP).
  Qed.
  Lemma L_RENDER_CV_SM : S_CV_SM.
  Proof.
    exact (Blockcvs.L_CV_S Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RBI RDI RG_stk RG_img ENV0 RC_B RC_D L_RENDER_TAILM).
  Qed.
  Lemma L_RENDER_CV_FPM : S_CV_FPM.
  Proof.
    exact (Blockcvfp.L_CV_FP Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP TOK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 SEP_D DS0 KH RBI RDI RG_stk RG_img RG_F RG_B RG_D RR_B RR_D ENV0 RC_B RC_D).
  Qed.
  Lemma L_RENDER_CONVM : S_CONVM.
  Proof.
    exact (Blockconv.L_CONV Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI HA SEP_F SEP_B HAP HVA VAHI SEP_D DS0 RG_stk RG_img RG_ap RG_va RG_F RG_fmt L_RENDER_CV_DM L_RENDER_CV_UM L_RENDER_CV_XM L_RENDER_CV_SM L_RENDER_CV_FPM).
  Qed.
  Lemma L_RENDER_CV_C : S_CV_C.
  Proof.
    exact (Blockcvc.L_CV_C Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RSK RG_stk RR_stk RC_stk L_RENDER_TAILM).
  Qed.
  Lemma L_RENDER_INTCW : S_INTCW.
  Proof.
    exact (Blockintcw.L_INTCW Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO RG_stk L_RENDER_INTC2M).
  Qed.
  Lemma L_RENDER_OLOOP : S_OLOOP.
  Proof.
    exact (Blockoloop.L_OLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI RG_stk).
  Qed.
  Lemma L_RENDER_CV_O : S_CV_O.
  Proof.
    exact (Blockcvo.L_CV_O Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA SEP_D RG_stk L_RENDER_INTCW L_RENDER_OLOOP).
  Qed.
  Lemma L_RENDER_CONVNM : S_CONVNM.
  Proof.
    exact (Blockconvn.L_CONVNM Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI HA SEP_F SEP_B HAP HVA VAHI SEP_D DS0 RG_stk RG_img RG_ap RG_va RG_F RG_fmt L_RENDER_CONVM L_RENDER_CV_C L_RENDER_CV_O).
  Qed.
  Lemma L_RENDER_END : S_END.
  Proof.
    first [ apply FormatFirst.L_END; first [eassumption] | intros; eapply FormatFirst.L_END; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_RENDER_HEADM : forall fuel, S_HEADM fuel.
  Proof.
    exact (Blockhead.L_HEADM Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI TQ HA SEP_F SEP_B HAP HVA A0 VAHI BS0 SEP_D DS0 KH RFM RBI RDI RG_stk RG_img RG_F RG_B RG_D RG_fmt RR_fmt RR_B RR_D ENV0 RC_fmt RC_B RC_D L_RENDER_SCAN L_RENDER_DIR L_RENDER_DIRM L_RENDER_DIRSM2 L_RENDER_CONVM L_RENDER_CONVNM L_RENDER_END).
  Qed.
  Lemma L_RENDER_PRO : S_PRO.
  Proof.
    first [ apply FormatFirst.L_PRO; first [eassumption] | intros; eapply FormatFirst.L_PRO; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Let HS_PRO := L_RENDER_PRO.
  Let HS_HEAD := L_RENDER_HEADM.
  Lemma L_CORE2 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (st : St) (i : Z) (args : list parg),
      let _ := ctx_all in
      SINK m0 st -> stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      rw_cells asegs m0 AP [C8 (Z_to_bv 64 (VA + 8 * i))] -> (0 <= i)%Z ->
      args_ok3 Fp B BS D DS RNG m0 lo q AP (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS RB RDst SINK TOPOK OUTFP) (FormatModel.Pure.fp_calls2 (length fmt) fmt args) ->
      (0 < Fp)%Z -> (Fp + 232 <= 2^64)%Z ->
      implAM RNG (printf_model2r OUT OUTFP fmt args) st POST
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e FPv (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrAUS.f_printf_core) fc0 None m0 (seg_rom asegs)).
  Proof.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 st i args _ HS0 ST0 MI0 BY0 VAA0 SSP0 APC0 Hi AOK FPC HF0 HF1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    unfold printf_model2r. ienter.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 Fp); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    pose proof FI as FI'. destruct FI' as (MI & MU & WM & _).
    assert (HS : SINK m st).
    { eapply (SFR [(q + -544, q)]%Z m0 m st HS0 MUq WM); (apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]). }
    assert (APC : rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * i))]).
    { eapply rw_cells_transport; [ | exact MUq | exact WM | cbn [disjoint_from]; simpl_sizes; lia]. exact APC0. }
    stmt (HS_HEAD (length fmt)) as NXH.
    jumpM (eapply NXH with (i := 0%Z) (cnt := 0%Z) (l := 0%Z) (k := i) (args := args));
      [ exact FI | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC
      | exact FRM0 | apply Fok_refl | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.

End PrintfCore.
Theorem printf_core_proof3 : forall (St : Type) (Fp B BS D DS : Z) (RB RDst : region) (SINK : (word -> option byte) -> St -> Prop)
    (TOPOK : Z -> Prop) (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z),
  sink_frame_stmt3 Fp B BS D DS SINK -> sink_flags_stmt Fp SINK -> topok_stmt TOPOK -> out_stmt3 Fp B BS D DS RB RDst SINK TOPOK OUT ->
  strnlen_a_stmt ->
  FormatFile.render Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP.
Proof.
  intros St Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN.
  intros RNG rstk rfmt rpfx ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary fmt VA i slots args
         HS BY HF Ha0 APC VAA Hi AOK FPC ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB DS0 SEPD HAP HVA VAHI
         KH ENV RCS RSlo RShi RCF RFM RCP RPF RCB RBI RCD RDI RGstk RGimg RGap RGva RGF RGB RGD RGfmt RRS RRF RRP RRB RRD.
  destruct FPC as (pieces & result & rendered).
  pose proof (GzipPrintfFloatCalls.no_float_calls (length fmt) fmt args 0 (pieces,result) rendered) as fp.
  assert (FPC : Forall (fpcall_stmt3 Fp B BS D DS RB RDst SINK TOPOK OUTFP) (FormatModel.Pure.fp_calls2 (length fmt) fmt args)) by (rewrite fp; constructor).
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  pose proof (@L_CORE2 St Fp B BS D DS RB RDst SINK TOPOK OUT OUTFP SFR SFL TOK HOUT HSTRN RNG rstk rfmt rpfx ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) VA slots a3 a4 HF LO GLO SPHI TQ FRM HA SEPF SEPB HAP HVA (proj1 Ra1) VAHI BS0 SEPD DS0
                      KH (conj RSlo RShi) RFM RPF RBI RDI RGstk RGimg RGap RGva RGF RGB RGD RGfmt RRS RRF RRP RRB RRD ENV RCS RCF RCP RCB RCD
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 st i args HS ST MI BY VAA SSP APC Hi AOK FPC) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply implAM_mono.
  { apply C; unfold PC_DEPTH, GLOBALS_TOP, zlength in *; lia. }
  cbv beta. intros r st' ms' P. unfold POST, W in P. unfold printf_core_post3, SR3.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & Ft & fc' & apv & m' & -> & MU & WM & MI' & FRM' & FOK & ST' & HS' & SSP' & APC' & Hr).
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, Ft, fc', apv, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact Hr.
Qed.

End CANSEC1.
