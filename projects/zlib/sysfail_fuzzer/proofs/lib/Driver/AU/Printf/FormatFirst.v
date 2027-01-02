(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate FormatFirst to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Printf Require FormatFile Blockp1 Blockstate Blockdir Blockdirs Blockpstar.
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
  Lemma L_EXIT : S_EXIT.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_exit.L_EXIT; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_exit.L_EXIT; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_END : S_END.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_end.L_END; first [eassumption | eexact L_EXIT]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_end.L_END; first [eassumption | eexact L_EXIT] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_EXIT1 : S_EXIT1.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_exit1.L_EXIT1; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_exit1.L_EXIT1; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_SCAN : S_SCAN.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_scan.L_SCAN; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_scan.L_SCAN; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_FLAGS : S_FLAGS.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_flags.L_FLAGS; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_flags.L_FLAGS; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_WLOOP : S_WLOOP.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_width.L_WLOOP; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_width.L_WLOOP; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_WIDTH : S_WLOOP -> S_WIDTH.
  Proof.
    first [ intro; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_width.L_WIDTH; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_width.L_WIDTH; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PLOOP : S_PLOOP.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_prec.L_PLOOP; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_prec.L_PLOOP; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PREC : S_PLOOP -> S_PREC.
  Proof.
    first [ intro; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_prec.L_PREC; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_prec.L_PREC; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_STATE : S_STATE.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_state.L_STATE; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_state.L_STATE; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_DIR : S_DIR.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact (L_WIDTH L_WLOOP) | eexact (L_PREC L_PLOOP) | eexact L_STATE]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_dir.L_DIR; first [eassumption | eexact L_FLAGS | eexact (L_WIDTH L_WLOOP) | eexact (L_PREC L_PLOOP) | eexact L_STATE] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.
  Lemma L_PRO : S_PRO.
  Proof.
    first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_pro.L_PRO; first [eassumption]
          | intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_core_pro.L_PRO; first [eassumption] ].

    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots | exact RB | exact RNG | exact rstk | exact rfmt | exact gp | exact tp | exact canary | exact A | exact AP | exact VA | exact nla | exact nlt | exact s0e | exact lo].
  Qed.

  Lemma L_PSTAR1 : S_PSTAR1.
  Proof.
    exact (Blockpstar.L_PSTAR1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt).
  Qed.
  Lemma L_PSTAR2 : S_PSTAR2.
  Proof.
    exact (Blockpstar.L_PSTAR2 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO HA SEP_F HAP HVA VAHI DS0 RG_stk RG_ap RG_va RG_fmt).
  Qed.
  Lemma L_STATEM : S_STATEM.
  Proof.
    exact (Blockstate.L_STATEM Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF RG_img RG_fmt).
  Qed.
  Lemma L_DIRM : S_DIRM.
  Proof.
    exact (Blockdir.L_DIRM Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt L_FLAGS (L_WIDTH L_WLOOP) (L_PREC L_PLOOP) L_STATEM).
  Qed.
  Lemma L_DIRSM1 : S_DIRSM1.
  Proof.
    exact (Blockdirs.L_DIRSM1 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt L_FLAGS (L_WIDTH L_WLOOP) L_PSTAR1 L_STATEM).
  Qed.
  Lemma L_DIRSM2 : S_DIRSM2.
  Proof.
    exact (Blockdirs.L_DIRSM2 Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt L_FLAGS (L_WIDTH L_WLOOP) L_STATEM L_PSTAR2).
  Qed.
  Lemma L_P1M : S_P1M.
  Proof.
    exact (Blockp1.L_P1M Fp B BS D DS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt L_SCAN L_DIR L_DIRM L_DIRSM1 L_EXIT1).
  Qed.
  Let HS_PRO := L_PRO.
  Let HS_P1 := L_P1M.
  Lemma L_CORE1 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word),
      let _ := ctx_all in
      stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      pass1_ok2 fmt = true ->
      evtF asegs RNG (POST1 0)
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrAUS.f_printf_core) fc0 None m0 (seg_rom asegs)).
  Proof.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 _ ST0 MI0 BY0 VAA0 SSP0 P1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 0%Z); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    stmt HS_P1 as NX1.
    jump (eapply NX1; [ exact FI | eapply munch_weaken; [|exact MUq]; unfold sub_fp; cbn [outside]; intros; lia | exact LOW | exact DIG | exact PAD | exact P1 ]).
  Qed.

End PrintfCore.
Theorem printf_core1_proof3 : FormatFile.first_pass.
Proof.
  intros RNG rstk rfmt ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo canary fmt
         BY HF P1 Ha0 ST LO GLO SPHI SSP MI HA HAP A2HI KH ENV RCS RSlo RShi RCF RFM RGstk RGimg RGfmt RGap RRS RRF.
  subst a0. pose proof (bv_unsigned_in_range 64 a1) as Ra1. pose proof (bv_unsigned_in_range 64 a2) as Ra2.
  unfold bv_modulus in Ra1, Ra2. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Ra1, Ra2.
  unfold PC_DEPTH, GLOBALS_TOP, STATIC_SPLIT in LO, GLO, HA.

  pose proof (@L_CORE1 AddrAUS.d__ZN6__asanL17kSuppressionTypesE AddrAUS.a_printf_core_3 0 AddrAUS.a_printf_core_3 0 rfmt RNG rstk rfmt ra (bv_unsigned sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo canary
                      (bv_unsigned a1) fmt (bv_unsigned a2) (bv_unsigned a2 + 8)%Z [] a3 a4 HF
                      ltac:(unfold PC_DEPTH; lia) ltac:(unfold GLOBALS_TOP; lia) SPHI HA HAP ltac:(lia) (proj1 Ra1)
                      RGstk RGimg RGfmt
                      t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 ST MI BY) as C.
  cbv zeta in C. rewrite !Z_to_bv_bv_unsigned in C.
  eapply evtF_mono.
  { apply C; [ | exact SSP | exact P1 ]. unfold va_area. cbn [u64s map concat]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_nil; lia. }
  cbv beta. intros ms' P. unfold POST1 in P. unfold printf_core1_post.
  destruct P as (x5 & x6 & x7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SSP').
  exists x5, x6, x7, b1, b2, b3, b4, b5, b6, b7, x28, x29, x30, x31, m'.
  rewrite Z_to_bv_bv_unsigned.
  repeat (split; [assumption || reflexivity|]). exact SSP'.
Qed.
End CANSEC1.
