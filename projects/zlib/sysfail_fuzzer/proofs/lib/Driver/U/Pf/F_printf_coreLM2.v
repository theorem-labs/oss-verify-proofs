(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_printf_coreLM2 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Pf Require Import Printf_zfacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_core_commonL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_core_commonLM2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model2 Printf_sn2 Printf_ref2r.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import StoreFast L1Steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_core_exitL F_printf_core_endL F_printf_core_exit1L F_printf_core_scanL F_printf_core_flagsL F_printf_core_widthL F_printf_core_precL F_printf_core_stateL F_printf_core_dirL F_printf_core_stateLM2 F_printf_core_dirLM2 F_printf_core_t6LM2 F_printf_core_t5LM2 F_printf_core_t4LM2 F_printf_core_t3LM2 F_printf_core_t2LM2 F_printf_core_t1LM2 F_printf_core_tailLM2 F_printf_core_intc2LM2 F_printf_core_intcLM2 F_printf_core_intcwLM2 F_printf_core_dloopL F_printf_core_fmtu2LM2 F_printf_core_fmtuLM2 F_printf_core_cvdLM2 F_printf_core_cvuLM2 F_printf_core_xloopL F_printf_core_cvxLM2 F_printf_core_cvsLM2 F_printf_core_cvfpLM2 F_printf_core_convLM2 F_printf_core_oloopLM2 F_printf_core_cvoLM2 F_printf_core_cvcLM2 F_printf_core_pstarLM2 F_printf_core_dirsLM2 F_printf_core_convnLM2 F_printf_core_headLM2 F_printf_core_p1LM2 F_printf_core_proL.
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
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= AddrUS.seg1_lo)%Z.
  Hypothesis SEP_F : ((AddrUS.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrUS.d___stack_chk_guard) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((AddrUS.d___sysinfo <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (AddrUS.img_lo <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : (0 <= D /\ D + DS <= AddrUS.img_lo)%Z.
  Hypothesis DS0 : (0 <= DS)%Z.

  Local Notation ctx_all := (F_printf_core_commonL.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.W Fp B BS D DS q lo AP).
  Local Notation Fok := (F_printf_core_commonL.Fok F).
  Local Notation Fok_refl := (F_printf_core_commonL.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_commonL.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (F_printf_core_commonL.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (F_printf_core_commonL.lo_cells AP nla nlt).
  Local Notation finv := (F_printf_core_commonL.finv Fp B BS D DS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (F_printf_core_commonL.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (F_printf_core_commonL.implM_eq_ms (St:=St)).
  Local Notation sink_store := (F_printf_core_commonL.sink_store (St:=St) Fp B BS D DS SINK SFR).
  Local Notation sink_call := (F_printf_core_commonL.sink_call (St:=St) Fp B BS D DS SINK SFR).
  Local Notation arg_ok_W := (F_printf_core_commonL.arg_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation args_ok_W := (F_printf_core_commonL.args_ok_W Fp B BS D DS q lo fmt AP slots).
  Local Notation lo_cells14 := (F_printf_core_commonL.lo_cells14 AP nla nlt).
  Local Notation lo_split := (F_printf_core_commonL.lo_split q AP nla nlt).
  Local Notation lo_join := (F_printf_core_commonL.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (F_printf_core_commonL.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (F_printf_core_commonL.strnlen_callq q gp tp lo LO GLO QHI).
  Local Notation out_postq := (F_printf_core_commonL.out_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation out_callq := (F_printf_core_commonL.out_callq (St:=St) Fp B BS D DS SINK TOPOK OUT TOK HOUT q gp tp lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP VAHI BS0 SEP_D DS0).
  Local Notation fp_postq := (F_printf_core_commonL.fp_postq (St:=St) Fp B BS D DS SINK q gp tp lo canary).
  Local Notation fp_callq := (F_printf_core_commonL.fp_callq (St:=St) Fp B BS D DS SINK TOPOK OUTFP TOK q gp tp lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP SEP_D).
  Local Notation S_EXIT := (F_printf_core_commonL.S_EXIT (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (F_printf_core_commonL.S_SCAN Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (F_printf_core_commonL.S_FLAGS Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (F_printf_core_commonL.S_WLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (F_printf_core_commonL.S_WIDTH Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (F_printf_core_commonL.S_PLOOP Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (F_printf_core_commonL.S_PREC Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (F_printf_core_commonL.S_STATE Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (F_printf_core_commonL.S_DIR Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (F_printf_core_commonL.S_END (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEADM := (F_printf_core_commonLM2.S_HEADM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONVM := (F_printf_core_commonLM2.S_CONVM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_commonL.body_loc Fp B BS D DS q lo).
  Local Notation S_TAILM := (F_printf_core_commonLM2.S_TAILM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_commonL.tregs Fp q gp tp A).
  Local Notation tinvM := (F_printf_core_commonLM2.tinvM (St:=St) Fp B BS D DS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6M := (F_printf_core_commonLM2.S_T6M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5M := (F_printf_core_commonLM2.S_T5M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4M := (F_printf_core_commonLM2.S_T4M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3M := (F_printf_core_commonLM2.S_T3M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2M := (F_printf_core_commonLM2.S_T2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1M := (F_printf_core_commonLM2.S_T1M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2M := (F_printf_core_commonLM2.S_INTC2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCM := (F_printf_core_commonLM2.S_INTCM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_commonL.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_commonL.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2M := (F_printf_core_commonLM2.S_FMTU2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTUM := (F_printf_core_commonLM2.S_FMTUM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_DM := (F_printf_core_commonLM2.S_CV_DM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_UM := (F_printf_core_commonLM2.S_CV_UM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_commonL.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_commonL.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_XM := (F_printf_core_commonLM2.S_CV_XM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_SM := (F_printf_core_commonLM2.S_CV_SM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FPM := (F_printf_core_commonLM2.S_CV_FPM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_commonL.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_commonL.S_EXIT1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_commonL.S_P1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_commonL.S_PRO Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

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
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.zb_length fmt) as LT;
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
  Ltac mk_finv := unfold finv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.W, hi_cells, got_ssp, ssp_guard, va_area;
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
  Ltac mseq := cbv delta [mkR]; repeat first [ reflexivity | zl | progress f_equal ].
  Tactic Notation "jump" tactic3(tac) := eapply evt_eq; [ | tac ]; [ mseq | .. ].
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end);
    eapply implM_eq_ms; [ | tac ]; [ mseq | .. ].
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
  Ltac out_call :=
    ileave; eapply implM_bind;
    [ eapply out_callq;
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ AddrUS.a___init_ssp_1 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ AddrUS.d___stack_chk_guard _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | | | | ]
    | cbv beta ].
  Ltac out_ret m :=
    let st' := fresh "st" in intros [] st'; post_call psegsUS m;
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    ienter;
    try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
  Ltac fix_rsegs := cbv delta [psegsUS psegsUS] in *; fold psegsUS in *.
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
  Ltac dest_tinv H body prefix :=
    let FI := fresh "FI" in
    destruct H as (FI & LOW & DIG & PAD & HS & APC & Hk & AOK & FPC & BODY & BRNG & BLOC & BHI & Hn & HPFX & PRNG & PF0 & PF1 & Hpl & PL2 & Hi4 & Hfl & HnI & Hnp & Hplp);
    pose proof FI as FI'; dest_finv FI; unfold lo_cells, ssp_guard in LOW; unfold body_loc in BLOC; unfold INT_MAX in *;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_commonL.zb_length prefix) as LP;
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
      repeat (split; [first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl] |]); first [assumption | reflexivity | lia | zl | unfold INT_MAX in *; zl]
    end.

  Local Notation S_CV_C := (F_printf_core_commonLM2.S_CV_C (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_O := (F_printf_core_commonLM2.S_CV_O (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_OLOOP := (F_printf_core_commonLM2.S_OLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation oloop_post := (F_printf_core_commonLM2.oloop_post q gp tp).
  Local Notation pstar_ok := (F_printf_core_commonLM2.pstar_ok fmt).
  Local Notation S_PSTAR1 := (F_printf_core_commonLM2.S_PSTAR1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PSTAR2 := (F_printf_core_commonLM2.S_PSTAR2 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM1 := (F_printf_core_commonLM2.S_DIRSM1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM2 := (F_printf_core_commonLM2.S_DIRSM2 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCW := (F_printf_core_commonLM2.S_INTCW (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONVNM := (F_printf_core_commonLM2.S_CONVNM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATEM := (F_printf_core_commonLM2.S_STATEM Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRM := (F_printf_core_commonLM2.S_DIRM Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1M := (F_printf_core_commonLM2.S_P1M Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).


  Lemma L_EXIT : S_EXIT.
  Proof.
    first [ apply F_printf_core_exitL.L_EXIT; first [eassumption]
          | intros; eapply F_printf_core_exitL.L_EXIT; first [eassumption] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_END : S_END.
  Proof.
    first [ apply F_printf_core_endL.L_END; first [eassumption | eexact L_EXIT]
          | intros; eapply F_printf_core_endL.L_END; first [eassumption | eexact L_EXIT] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_EXIT1 : S_EXIT1.
  Proof.
    first [ apply F_printf_core_exit1L.L_EXIT1; first [eassumption | eexact L_EXIT | eexact L_END]
          | intros; eapply F_printf_core_exit1L.L_EXIT1; first [eassumption | eexact L_EXIT | eexact L_END] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_SCAN : S_SCAN.
  Proof.
    first [ apply F_printf_core_scanL.L_SCAN; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1]
          | intros; eapply F_printf_core_scanL.L_SCAN; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FLAGS : S_FLAGS.
  Proof.
    first [ apply F_printf_core_flagsL.L_FLAGS; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN]
          | intros; eapply F_printf_core_flagsL.L_FLAGS; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_WLOOP : S_WLOOP.
  Proof.
    first [ apply F_printf_core_widthL.L_WLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS]
          | intros; eapply F_printf_core_widthL.L_WLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_WIDTH : S_WIDTH.
  Proof.
    first [ apply F_printf_core_widthL.L_WIDTH; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP]
          | intros; eapply F_printf_core_widthL.L_WIDTH; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PLOOP : S_PLOOP.
  Proof.
    first [ apply F_printf_core_precL.L_PLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH]
          | intros; eapply F_printf_core_precL.L_PLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PREC : S_PREC.
  Proof.
    first [ apply F_printf_core_precL.L_PREC; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP]
          | intros; eapply F_printf_core_precL.L_PREC; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_STATE : S_STATE.
  Proof.
    first [ apply F_printf_core_stateL.L_STATE; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC]
          | intros; eapply F_printf_core_stateL.L_STATE; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DIR : S_DIR.
  Proof.
    first [ apply F_printf_core_dirL.L_DIR; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE]
          | intros; eapply F_printf_core_dirL.L_DIR; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_STATEM : S_STATEM.
  Proof.
    first [ apply F_printf_core_stateLM2.L_STATEM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR]
          | intros; eapply F_printf_core_stateLM2.L_STATEM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DIRM : S_DIRM.
  Proof.
    first [ apply F_printf_core_dirLM2.L_DIRM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM]
          | intros; eapply F_printf_core_dirLM2.L_DIRM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T6M : S_T6M.
  Proof.
    first [ apply F_printf_core_t6LM2.L_T6M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM]
          | intros; eapply F_printf_core_t6LM2.L_T6M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T5M : S_T5M.
  Proof.
    first [ apply F_printf_core_t5LM2.L_T5M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M]
          | intros; eapply F_printf_core_t5LM2.L_T5M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T4M : S_T4M.
  Proof.
    first [ apply F_printf_core_t4LM2.L_T4M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M]
          | intros; eapply F_printf_core_t4LM2.L_T4M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T3M : S_T3M.
  Proof.
    first [ apply F_printf_core_t3LM2.L_T3M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M]
          | intros; eapply F_printf_core_t3LM2.L_T3M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T2M : S_T2M.
  Proof.
    first [ apply F_printf_core_t2LM2.L_T2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M]
          | intros; eapply F_printf_core_t2LM2.L_T2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_T1M : S_T1M.
  Proof.
    first [ apply F_printf_core_t1LM2.L_T1M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M]
          | intros; eapply F_printf_core_t1LM2.L_T1M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_TAILM : S_TAILM.
  Proof.
    first [ apply F_printf_core_tailLM2.L_TAILM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M]
          | intros; eapply F_printf_core_tailLM2.L_TAILM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_INTC2M : S_INTC2M.
  Proof.
    first [ apply F_printf_core_intc2LM2.L_INTC2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM]
          | intros; eapply F_printf_core_intc2LM2.L_INTC2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_INTCM : S_INTCM.
  Proof.
    first [ apply F_printf_core_intcLM2.L_INTCM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M]
          | intros; eapply F_printf_core_intcLM2.L_INTCM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_INTCW : S_INTCW.
  Proof.
    first [ apply F_printf_core_intcwLM2.L_INTCW; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM]
          | intros; eapply F_printf_core_intcwLM2.L_INTCW; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DLOOP : S_DLOOP.
  Proof.
    first [ apply F_printf_core_dloopL.L_DLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW]
          | intros; eapply F_printf_core_dloopL.L_DLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FMTU2M : S_FMTU2M.
  Proof.
    first [ apply F_printf_core_fmtu2LM2.L_FMTU2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP]
          | intros; eapply F_printf_core_fmtu2LM2.L_FMTU2M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_FMTUM : S_FMTUM.
  Proof.
    first [ apply F_printf_core_fmtuLM2.L_FMTUM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M]
          | intros; eapply F_printf_core_fmtuLM2.L_FMTUM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_DM : S_CV_DM.
  Proof.
    first [ apply F_printf_core_cvdLM2.L_CV_DM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM]
          | intros; eapply F_printf_core_cvdLM2.L_CV_DM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_UM : S_CV_UM.
  Proof.
    first [ apply F_printf_core_cvuLM2.L_CV_UM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM]
          | intros; eapply F_printf_core_cvuLM2.L_CV_UM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_XLOOP : S_XLOOP.
  Proof.
    first [ apply F_printf_core_xloopL.L_XLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM]
          | intros; eapply F_printf_core_xloopL.L_XLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_XM : S_CV_XM.
  Proof.
    first [ apply F_printf_core_cvxLM2.L_CV_XM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP]
          | intros; eapply F_printf_core_cvxLM2.L_CV_XM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_SM : S_CV_SM.
  Proof.
    first [ apply F_printf_core_cvsLM2.L_CV_SM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM]
          | intros; eapply F_printf_core_cvsLM2.L_CV_SM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_FPM : S_CV_FPM.
  Proof.
    first [ apply F_printf_core_cvfpLM2.L_CV_FPM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM]
          | intros; eapply F_printf_core_cvfpLM2.L_CV_FPM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CONVM : S_CONVM.
  Proof.
    first [ apply F_printf_core_convLM2.L_CONVM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM]
          | intros; eapply F_printf_core_convLM2.L_CONVM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_OLOOP : S_OLOOP.
  Proof.
    first [ apply F_printf_core_oloopLM2.L_OLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM]
          | intros; eapply F_printf_core_oloopLM2.L_OLOOP; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_O : S_CV_O.
  Proof.
    first [ apply F_printf_core_cvoLM2.L_CV_O; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP]
          | intros; eapply F_printf_core_cvoLM2.L_CV_O; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CV_C : S_CV_C.
  Proof.
    first [ apply F_printf_core_cvcLM2.L_CV_C; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O]
          | intros; eapply F_printf_core_cvcLM2.L_CV_C; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PSTAR1 : S_PSTAR1.
  Proof.
    first [ apply F_printf_core_pstarLM2.L_PSTAR1; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C]
          | intros; eapply F_printf_core_pstarLM2.L_PSTAR1; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PSTAR2 : S_PSTAR2.
  Proof.
    first [ apply F_printf_core_pstarLM2.L_PSTAR2; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1]
          | intros; eapply F_printf_core_pstarLM2.L_PSTAR2; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DIRSM1 : S_DIRSM1.
  Proof.
    first [ apply F_printf_core_dirsLM2.L_DIRSM1; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2]
          | intros; eapply F_printf_core_dirsLM2.L_DIRSM1; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_DIRSM2 : S_DIRSM2.
  Proof.
    first [ apply F_printf_core_dirsLM2.L_DIRSM2; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1]
          | intros; eapply F_printf_core_dirsLM2.L_DIRSM2; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_CONVNM : S_CONVNM.
  Proof.
    first [ apply F_printf_core_convnLM2.L_CONVNM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2]
          | intros; eapply F_printf_core_convnLM2.L_CONVNM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_HEADM : forall fuel, S_HEADM fuel.
  Proof.
    first [ intro; apply F_printf_core_headLM2.L_HEADM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM]
          | intros; eapply F_printf_core_headLM2.L_HEADM; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_P1M : S_P1M.
  Proof.
    first [ apply F_printf_core_p1LM2.L_P1M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM | eexact L_HEADM]
          | intros; eapply F_printf_core_p1LM2.L_P1M; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM | eexact L_HEADM] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.
  Lemma L_PRO : S_PRO.
  Proof.
    first [ apply F_printf_core_proL.L_PRO; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM | eexact L_HEADM | eexact L_P1M]
          | intros; eapply F_printf_core_proL.L_PRO; first [eassumption | eexact L_EXIT | eexact L_END | eexact L_EXIT1 | eexact L_SCAN | eexact L_FLAGS | eexact L_WLOOP | eexact L_WIDTH | eexact L_PLOOP | eexact L_PREC | eexact L_STATE | eexact L_DIR | eexact L_STATEM | eexact L_DIRM | eexact L_T6M | eexact L_T5M | eexact L_T4M | eexact L_T3M | eexact L_T2M | eexact L_T1M | eexact L_TAILM | eexact L_INTC2M | eexact L_INTCM | eexact L_INTCW | eexact L_DLOOP | eexact L_FMTU2M | eexact L_FMTUM | eexact L_CV_DM | eexact L_CV_UM | eexact L_XLOOP | eexact L_CV_XM | eexact L_CV_SM | eexact L_CV_FPM | eexact L_CONVM | eexact L_OLOOP | eexact L_CV_O | eexact L_CV_C | eexact L_PSTAR1 | eexact L_PSTAR2 | eexact L_DIRSM1 | eexact L_DIRSM2 | eexact L_CONVNM | eexact L_HEADM | eexact L_P1M] ].
    Unshelve. all: first [exact ra | exact q | exact F | exact fc0 | exact m0 | exact fmt | exact slots].
  Qed.

  Let HS_PRO := L_PRO.
  Let HS_HEAD := L_HEADM.
  Let HS_P1 := L_P1M.

   
  Lemma L_CORE2M2 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (st : St) (i : Z) (args : list parg),
      let _ := ctx_all in
      SINK m0 st -> stk psegsUS m0 lo q -> mem_inv psegsUS m0 -> bytes_at psegsUS m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      rw_cells psegsUS m0 AP [C8 (Z_to_bv 64 (VA + 8 * i))] -> (0 <= i)%Z ->
      args_ok3 Fp B BS D DS m0 lo q AP (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls2 (length fmt) fmt args) ->
      (0 < Fp)%Z -> (Fp + 232 <= 2^64)%Z ->
      implM psegsUS (printf_model2r OUT OUTFP fmt args) st POST
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e FPv (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrUS.f_printf_core) fc0 None m0 (seg_rom psegsUS)).
  Proof using SFR SFL TOK HOUT HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 SEP_D DS0.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 st i args _ HS0 ST0 MI0 BY0 VAA0 SSP0 APC0 Hi AOK FPC HF0 HF1.
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO.
    unfold printf_model2r. ienter.
    stmt HS_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 Fp); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    pose proof FI as FI'. destruct FI' as (MI & MU & WM & _).
    assert (HS : SINK m st).
    { eapply (SFR [(q + -544, q)]%Z m0 m st HS0 MUq WM); (apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]). }
    assert (APC : rw_cells psegsUS m AP [C8 (Z_to_bv 64 (VA + 8 * i))]).
    { eapply rw_cells_transport; [ | exact MUq | exact WM | cbn [disjoint_from]; simpl_sizes; lia]. exact APC0. }
    stmt (HS_HEAD (length fmt)) as NXH.
    jumpM (eapply NXH with (i := 0%Z) (cnt := 0%Z) (l := 0%Z) (k := i) (args := args));
      [ exact FI | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC
      | exact FRM0 | apply Fok_refl | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.

   
  Lemma L_CORE1M2 : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word),
      let _ := ctx_all in
      stk psegsUS m0 lo q -> mem_inv psegsUS m0 -> bytes_at psegsUS m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      pass1_ok2 fmt = true ->
      evt psegsUS (POST1 0)
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 AddrUS.f_printf_core) fc0 None m0 (seg_rom psegsUS)).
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
