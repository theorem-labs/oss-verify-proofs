(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_printf_core_convnM2 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Plain/F_printf_core_conv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_core_commonM2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model2 Printf_sn2 Printf_ref2r.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import StoreFast L1Steps.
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
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis SEP_D : ((AddrUS.d___sysinfo <= D /\ D + DS <= lo) \/ (AP + 8 <= D /\ D + DS <= VA) \/ (AP + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47))%Z.
  Hypothesis DS0 : (0 <= DS)%Z.

  Local Notation ctx_all := (F_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.W Fp B BS D DS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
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
  Local Notation S_HEADM := (F_printf_core_commonM2.S_HEADM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONVM := (F_printf_core_commonM2.S_CONVM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (F_printf_core_common.body_loc Fp B BS D DS q lo).
  Local Notation S_TAILM := (F_printf_core_commonM2.S_TAILM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (F_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinvM := (F_printf_core_commonM2.tinvM (St:=St) Fp B BS D DS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6M := (F_printf_core_commonM2.S_T6M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5M := (F_printf_core_commonM2.S_T5M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4M := (F_printf_core_commonM2.S_T4M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3M := (F_printf_core_commonM2.S_T3M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2M := (F_printf_core_commonM2.S_T2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1M := (F_printf_core_commonM2.S_T1M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2M := (F_printf_core_commonM2.S_INTC2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCM := (F_printf_core_commonM2.S_INTCM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (F_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (F_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2M := (F_printf_core_commonM2.S_FMTU2M (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTUM := (F_printf_core_commonM2.S_FMTUM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_DM := (F_printf_core_commonM2.S_CV_DM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_UM := (F_printf_core_commonM2.S_CV_UM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (F_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (F_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_XM := (F_printf_core_commonM2.S_CV_XM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_SM := (F_printf_core_commonM2.S_CV_SM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FPM := (F_printf_core_commonM2.S_CV_FPM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (F_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (F_printf_core_common.S_EXIT1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (F_printf_core_common.S_P1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (F_printf_core_common.S_PRO Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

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
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length fmt) as LT;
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
  Ltac mk_finv := unfold finv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.W, hi_cells, got_ssp, ssp_guard, va_area;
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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.zb_length prefix) as LP;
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

  Local Notation S_CV_C := (F_printf_core_commonM2.S_CV_C (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_O := (F_printf_core_commonM2.S_CV_O (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_OLOOP := (F_printf_core_commonM2.S_OLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation oloop_post := (F_printf_core_commonM2.oloop_post q gp tp).
  Local Notation pstar_ok := (F_printf_core_commonM2.pstar_ok fmt).
  Local Notation S_PSTAR1 := (F_printf_core_commonM2.S_PSTAR1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PSTAR2 := (F_printf_core_commonM2.S_PSTAR2 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM1 := (F_printf_core_commonM2.S_DIRSM1 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRSM2 := (F_printf_core_commonM2.S_DIRSM2 Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTCW := (F_printf_core_commonM2.S_INTCW (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONVNM := (F_printf_core_commonM2.S_CONVNM (St:=St) Fp B BS D DS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATEM := (F_printf_core_commonM2.S_STATEM Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIRM := (F_printf_core_commonM2.S_DIRM Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1M := (F_printf_core_commonM2.S_P1M Fp B BS D DS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_CONV : S_CONVM.
  Hypothesis HS_CV_C : S_CV_C.
  Hypothesis HS_CV_O : S_CV_O.

  Lemma L_CONVNM : S_CONVNM.
  Proof.
    intros fuel HH x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c d a args pfx s2s za pl plp alo ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Ht CT Hfl Hw Hp XP Hc.
    destruct (Z.eqb_spec (d_t d) 99) as [T99 | N99];
      [ | destruct (Z.eqb_spec (d_t d) 111) as [T111 | N111] ].
    3: { assert (CT1 : dir_tyok d).
         { unfold dir_tyok2, conv_type2, conv_type_l2, conv_type_ll2 in CT. unfold dir_tyok.
           rewrite ?(proj2 (Z.eqb_neq _ _) N99), ?(proj2 (Z.eqb_neq _ _) N111) in CT. exact CT. }
         unfold conv2. cbv zeta. rewrite (proj2 (Z.eqb_neq _ _) N99), (proj2 (Z.eqb_neq _ _) N111).
         exact (HS_CONV fuel HH x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c d a args pfx s2s za pl plp alo ahi
                  j128 digs pad FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Ht CT1 Hfl Hw Hp XP Hc). }
    2: {  
    assert (ETYS : (d_ty d = 11 \/ d_ty d = 14 \/ d_ty d = 12)%Z).
    { unfold dir_tyok2 in CT. rewrite T111 in CT. destruct CT as [E | [E | E]].
      - change (conv_type2 111) with (Some 11%Z) in E. injection E as E. left. symmetry. exact E.
      - change (conv_type_l2 111) with (Some 14%Z) in E. injection E as E. right; left. symmetry. exact E.
      - change (conv_type_ll2 111) with (Some 12%Z) in E. injection E as E. right; right. symmetry. exact E. }
    pose proof FI as FI'. dest_finv FI. unfold INT_MAX in *.
    cbn [args_ok] in AOK. destruct (skipn (Z.to_nat k) slots) as [|slot slots'] eqn:ESK; [destruct AOK|]. destruct AOK as [AOK1 AOK].
    assert (NTH : nth_error slots (Z.to_nat k) = Some slot).
    { rewrite <- (Nat.add_0_r (Z.to_nat k)), <- nth_error_skipn, ESK. reflexivity. }
    assert (ESK' : skipn (Z.to_nat (k + 1)) slots = slots').
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, ESK. reflexivity. }
    rewrite <- ESK' in AOK.
    destruct (lo_split _ _ _ _ _ _ _ _ _ _ LOW) as (LOW14 & ARGC & J128). unfold lo_cells14, ssp_guard in LOW14. clear LOW.
    assert (TR : (65 <= d_t d <= 122)%Z) by lia.
    assert (PSR : (0 <= dir_ps d <= 2)%Z).
    { unfold dir_ps. repeat match goal with |- context [if ?cc then _ else _] => destruct cc end; unfold LPRE, LLPRE, BARE; lia. }
    assert (LSLC : Z.land (Z.b2z (0 <? dir_ps d)) (Z.b2z (Z.land (Z.land (d_t d) 15 + -3) 18446744073709551615 <? 1)) = 0%Z)
      by (rewrite T111; destruct (0 <? dir_ps d); reflexivity).
    pose proof (land_bound' (d_fl d) 18446744073709486079 ltac:(lia) ltac:(lia)) as FLB. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.nzmask_eq (d_fl d)) in FLB by lia.
    unfold conv2. cbv zeta.
    replace (d_t d =? 99)%Z with false by (rewrite T111; reflexivity).
    replace (d_t d =? 111)%Z with true by (rewrite T111; reflexivity).
    unfold LEFT_ADJ, ZERO_PAD.
    assert (T120 : (d_t d <= 120)%Z) by lia.
    ienter. zs. 1: brf K. 2: try (exfalso; lia). 1: try (exfalso; lia). zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ _ => eapply evt_cut; [ (eapply pop_arg_callq; [lia | exact APC | exact VAA | exact NTH | lia | exact ARGC | exact ST | exact MI
      | clear - ETYS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_ULLONG in *; lia]) | ] end. l1_topen_auto psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. lazymatch goal with | CC : call_ctx psegsUS ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono psegsUS ?m ?m', H : SINK ?m ?st |- _ => eapply (sink_call W m m' st) in H; [ | exact MU | exact WM | | | ] end. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. l1_tclose_a psegsUS. l1_tclose_b psegsUS. l1_tclose_c. l1_tclose_d. try fix_stk.
    match goal with H : rw_cells _ _ (q + -544 + 112)%Z _ |- _ => rename H into ARGC' end.
    match goal with H : Fokd ?F1 ?F2, G : Fok ?F1 |- _ => pose proof (Fok_trans _ _ G H) as FOK2 end.
    zs.
    match goal with H : SINK ?mm _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (SFL _ _ H) as (fb & FLC & FB) end; zs; zs; zs; br K1; clear FLC.
    rd_fmt (i4 - 1)%Z; zs; fix_u8 (i4 - 1)%Z; rewrite Ht.
    1: zsto (addr! (AddrUS.f_printf_core + 0x504))%Z.
    1: rewrite LSLC.
    1: zs.
    1: br K2a.
    1: zsto (addr! (AddrUS.f_printf_core + 0x518))%Z.
    1: rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.nzmask_eq (d_fl d)) by lia.
    1: zs.
    1: brf K2.
    2: assert (K2' : Z.land (d_fl d) 8192 <> 0%Z) by (intros E; apply (proj2 (fl_shl50 _ Hfl)) in E; lia);
         rewrite (proj2 (Z.eqb_neq _ _) K2'); rewrite ?iff; zs.
    1: apply (proj1 (fl_shl50 _ Hfl)) in K2; rewrite (proj2 (Z.eqb_eq _ _) K2); rewrite ?ift.
    all: zsto (addr! (AddrUS.f_printf_core + 0x528))%Z; zs; br K3; zsto (addr! (AddrUS.f_printf_core + 0x53c))%Z.
    all: replace (Z.shiftl (d_t d + -65) 2 + AddrUS.a_printf_core_2)%Z with (AddrUS.a_printf_core_2 + 4 * (d_t d - 65))%Z by (rewrite Z.shiftl_mul_pow2; lia).
    all: destruct ETYS as [ETY | [ETY | ETY]]; destruct a as [sv | iv | uv | dd | iv | uv];
         try solve [ try rewrite ETY; cbn [negb orb]; ileave; apply implM_unr_l ].
    all: rewrite ETY in ARGC'; cbn [pop_arg_lo pop_arg_hi is_ty64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR T_INT T_UINT T_DBL T_LONG T_ULONG T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR Printf_model.T_INT Printf_model.T_UINT Printf_model.T_DBL Printf_model.T_LONG Printf_model.T_ULONG Printf_model.T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_PTR F_pop_arg.T_INT F_pop_arg.T_UINT F_pop_arg.T_DBL F_pop_arg.T_LONG F_pop_arg.T_ULONG F_pop_arg.T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_ULLONG Z.eqb Pos.eqb orb] in ARGC'.
    all: try rewrite ETY.
    all: let v := eval vm_compute in (firstn 4 (skipn (Z.to_nat (4 * (111 - 65))) (zb JT1))) in
         the_mi ltac:(fun M => pose proof (jt1_read_lit _ (d_t d) v M ltac:(lia) ltac:(rewrite T111; vm_compute; reflexivity)) as RD1).
    all: zs. all: zs. all: zs.
    all: destruct AOK1 as [Huv Emod];
         first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
         pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW'.
    all: let s8v := getreg 24%Z in lazymatch s8v with Z_to_bv 64 ?f => set (fl' := f) in |- * end.
    all: assert (Hfl' : (0 <= fl' < 131072)%Z) by (subst fl'; lia).
    all: stmt (HS_CV_O fuel HH) as NX.
    all: jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d)
                               (xp := d_xp d) (u := uv));
           [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
           | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]. }
     
    assert (ETY : d_ty d = 10%Z).
    { unfold dir_tyok2 in CT. rewrite T99 in CT. destruct CT as [E | [E | E]].
      - change (conv_type2 99) with (Some 10%Z) in E. injection E as E. symmetry. exact E.
      - discriminate E.
      - discriminate E. }
    assert (EPS : dir_ps d = 0%Z) by (unfold dir_ps; rewrite ETY; reflexivity).
    destruct a as [sv | iv | uv | dd | iv | uv];
      try solve [ unfold conv2; cbv zeta; rewrite (proj2 (Z.eqb_eq _ _) T99); apply implM_unr_l ].
    pose proof FI as FI'. dest_finv FI. unfold INT_MAX in *.
    cbn [args_ok] in AOK. destruct (skipn (Z.to_nat k) slots) as [|slot slots'] eqn:ESK; [destruct AOK|]. destruct AOK as [AOK1 AOK].
    assert (NTH : nth_error slots (Z.to_nat k) = Some slot).
    { rewrite <- (Nat.add_0_r (Z.to_nat k)), <- nth_error_skipn, ESK. reflexivity. }
    assert (ESK' : skipn (Z.to_nat (k + 1)) slots = slots').
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, ESK. reflexivity. }
    rewrite <- ESK' in AOK.
    destruct (lo_split _ _ _ _ _ _ _ _ _ _ LOW) as (LOW14 & ARGC & J128). unfold lo_cells14, ssp_guard in LOW14. clear LOW.
    assert (TR : (65 <= d_t d <= 122)%Z) by lia.
    assert (PSR : (0 <= dir_ps d <= 2)%Z) by (rewrite EPS; lia).
    assert (LSLC : Z.land (Z.b2z (0 <? dir_ps d)) (Z.b2z (Z.land (Z.land (d_t d) 15 + -3) 18446744073709551615 <? 1)) = 0%Z)
      by (rewrite EPS; reflexivity).
    pose proof (land_bound' (d_fl d) 18446744073709486079 ltac:(lia) ltac:(lia)) as FLB. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.nzmask_eq (d_fl d)) in FLB by lia.
    unfold conv2. cbv zeta. rewrite (proj2 (Z.eqb_eq _ _) T99). unfold LEFT_ADJ, ZERO_PAD.
    assert (T120 : (d_t d <= 120)%Z) by lia.
    ienter. zs. 1: brf K. 2: try (exfalso; lia). 1: try (exfalso; lia). zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ _ => eapply evt_cut; [ (eapply pop_arg_callq; [lia | exact APC | exact VAA | exact NTH | lia | exact ARGC | exact ST | exact MI
      | clear - ETY; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_ULLONG in *; lia]) | ] end. l1_topen_auto psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. l1_tstep psegsUS. lazymatch goal with | CC : call_ctx psegsUS ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono psegsUS ?m ?m', H : SINK ?m ?st |- _ => eapply (sink_call W m m' st) in H; [ | exact MU | exact WM | | | ] end. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. l1_tclose_a psegsUS. l1_tclose_b psegsUS. l1_tclose_c. l1_tclose_d. try fix_stk.
    match goal with H : rw_cells _ _ (q + -544 + 112)%Z _ |- _ => rename H into ARGC' end.
    match goal with H : Fokd ?F1 ?F2, G : Fok ?F1 |- _ => pose proof (Fok_trans _ _ G H) as FOK2 end.
    zs.
    match goal with H : SINK ?mm _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (SFL _ _ H) as (fb & FLC & FB) end; zs; zs; zs; br K1; clear FLC.
    rd_fmt (i4 - 1)%Z; zs; fix_u8 (i4 - 1)%Z; rewrite Ht.
    1: zsto (addr! (AddrUS.f_printf_core + 0x504))%Z.
    1: rewrite LSLC.
    1: zs.
    1: br K2a.
    1: zsto (addr! (AddrUS.f_printf_core + 0x518))%Z.
    1: rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_core_common.nzmask_eq (d_fl d)) by lia.
    1: zs.
    1: brf K2.
    2: assert (K2' : Z.land (d_fl d) 8192 <> 0%Z) by (intros E; apply (proj2 (fl_shl50 _ Hfl)) in E; lia);
         rewrite (proj2 (Z.eqb_neq _ _) K2'); rewrite ?iff; zs.
    1: apply (proj1 (fl_shl50 _ Hfl)) in K2; rewrite (proj2 (Z.eqb_eq _ _) K2); rewrite ?ift.
    all: zsto (addr! (AddrUS.f_printf_core + 0x528))%Z; zs; br K3; zsto (addr! (AddrUS.f_printf_core + 0x53c))%Z.
    all: replace (Z.shiftl (d_t d + -65) 2 + AddrUS.a_printf_core_2)%Z with (AddrUS.a_printf_core_2 + 4 * (d_t d - 65))%Z by (rewrite Z.shiftl_mul_pow2; lia).
    all: replace (negb (d_ty d =? T_INT)) with false by (rewrite ETY; reflexivity).
    all: rewrite ETY in ARGC'; cbn [pop_arg_lo pop_arg_hi is_ty64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR T_INT T_UINT T_DBL T_LONG T_ULONG T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_PTR Printf_model.T_INT Printf_model.T_UINT Printf_model.T_DBL Printf_model.T_LONG Printf_model.T_ULONG Printf_model.T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_PTR F_pop_arg.T_INT F_pop_arg.T_UINT F_pop_arg.T_DBL F_pop_arg.T_LONG F_pop_arg.T_ULONG F_pop_arg.T_LLONG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.T_ULLONG Z.eqb Pos.eqb orb] in ARGC'.
    all: let v := eval vm_compute in (firstn 4 (skipn (Z.to_nat (4 * (99 - 65))) (zb JT1))) in
         the_mi ltac:(fun M => pose proof (jt1_read_lit _ (d_t d) v M ltac:(lia) ltac:(rewrite T99; vm_compute; reflexivity)) as RD1).
    all: zs. all: zs. all: zs.
    all: destruct AOK1 as [Hiv Emod];
         first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
         pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW'.
    all: let s8v := getreg 24%Z in lazymatch s8v with Z_to_bv 64 ?f => set (fl' := f) in |- * end.
    all: assert (Hfl' : (0 <= fl' < 131072)%Z) by (subst fl'; lia).
    2: replace (Z.land fl' (Z.lnot 65536)) with fl' by (subst fl'; rewrite land_land_same; reflexivity).
    all: stmt (HS_CV_C fuel HH) as NX.
    1: jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d)
                             (xp := d_xp d) (i := iv) (fl10 := Z.land fl' (Z.lnot 65536)));
         [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
         | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | reflexivity ].
    1: jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d)
                             (xp := d_xp d) (i := iv) (fl10 := fl'));
         [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
         | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia
         | subst fl'; rewrite ?land_land_same; reflexivity ].
  Qed.
End PrintfCore.
