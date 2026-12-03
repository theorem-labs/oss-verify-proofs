(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]










 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memset F_memcpy F_memchr F_strnlen Stdio_kit F_syscalls StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Pf Require Import Printf_zfacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_printf_core_common.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast L1Steps.                   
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
  Local Notation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W Fp B BS D DS q lo AP).
  Local Notation Fok := (F_printf_core_common.Fok F).
  Local Notation Fok_refl := (F_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (F_printf_core_common.Fok_trans F).
  Local Notation POST := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.POST (St:=St) Fp B BS D DS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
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
    destruct H as (MI & MU & WM & FRhi & ST & BY & VAA & SSP1 & SSP2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W in MU; unfold hi_cells in FRhi;
    unfold got_ssp, ssp_guard in SSP1, SSP2; unfold va_area in VAA;
    unfold PC_DEPTH, GLOBALS_TOP in LO, GLO;
    try (let LT := fresh "LZB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length fmt) as LT;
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
  Ltac mk_finv := unfold finv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.W, hi_cells, got_ssp, ssp_guard, va_area;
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length body) as LB; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.zb_length prefix) as LP;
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

  Hypothesis HS_CV_D : S_CV_D.
  Hypothesis HS_CV_U : S_CV_U.
  Hypothesis HS_CV_X : S_CV_X.
  Hypothesis HS_CV_S : S_CV_S.
  Hypothesis HS_CV_FP : S_CV_FP.

  (* NEEDS: S_CV_D S_CV_U S_CV_X S_CV_S S_CV_FP *)
  Lemma L_CONV : S_CONV.
  Proof using BS0 GLO HA HAP HF HS_CV_D HS_CV_FP HS_CV_S HS_CV_U HS_CV_X HVA LO QHI SEP_B SEP_F SFL SFR VAHI SEP_D DS0.
    intros fuel HH x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c d a args pfx s2s za pl plp alo ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Ht CT Hfl Hw Hp XP Hc.
    pose proof FI as FI'. dest_finv FI. unfold INT_MAX in *.
    (* the argument slot *)
    cbn [args_ok] in AOK. destruct (skipn (Z.to_nat k) slots) as [|slot slots'] eqn:ESK; [destruct AOK|]. destruct AOK as [AOK1 AOK].
    assert (NTH : nth_error slots (Z.to_nat k) = Some slot).
    { rewrite <- (Nat.add_0_r (Z.to_nat k)), <- nth_error_skipn, ESK. reflexivity. }
    assert (ESK' : skipn (Z.to_nat (k + 1)) slots = slots').
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, ESK. reflexivity. }
    rewrite <- ESK' in AOK.
    destruct (lo_split _ _ _ _ _ _ _ _ _ _ LOW) as (LOW14 & ARGC & J128). unfold lo_cells14, ssp_guard in LOW14. clear LOW.
    (* [DSL M1b] the classes now include l / ll: CASES over (d_ty, d_t); the parser state only enters the ls/lc test *)
    pose proof (dir_tyok_cases _ CT) as CASES.
    assert (TR : (65 <= d_t d <= 122)%Z).
    { destruct CASES as [[_ E]|[[_ E]|[[_ E]|[[_ E]|[[_ E]|[_ E]]]]]]; try lia. pose proof (proj1 (conv_type_dbl _ E)). lia. }
    assert (PSR : (0 <= dir_ps d <= 2)%Z).
    { destruct (dir_ps_cases _ CT) as [[E _]|[[E _]|[E _]]]; rewrite E; unfold BARE, LPRE, LLPRE; lia. }
    pose proof (lslc_zero _ CT) as LSLC.
    pose proof (land_bound' (d_fl d) 18446744073709486079 ltac:(lia) ltac:(lia)) as FLB. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.nzmask_eq (d_fl d)) in FLB by lia.
    unfold conv. cbv zeta. unfold LEFT_ADJ, ZERO_PAD.
    (* [comment removed for export]
 *)
    assert (T120 : (d_t d <= 120)%Z).   (* the jump-table range test [bltu 55, t-65] without the class *)
    { destruct CASES as [[_ E]|[[_ E]|[[_ E]|[[_ E]|[[_ E]|[_ E]]]]]]; try lia. pose proof (proj1 (conv_type_dbl _ E)). lia. }
    ienter. zs. 1: brf K. 2: try (exfalso; lia). 1: try (exfalso; lia). zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ _ => eapply evt_cut; [ (eapply pop_arg_callq; [lia | exact APC | exact VAA | exact NTH | lia | exact ARGC | exact ST | exact MI
      | clear - CASES; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in *; lia]) | ] end. l1_topen_auto psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. l1_tstep psegs. lazymatch goal with | CC : call_ctx psegs ?m ?m' ?X ?B, MU : munch ?W ?m ?m', WM : wmono psegs ?m ?m', H : SINK ?m ?st |- _ => eapply (sink_call W m m' st) in H; [ | exact MU | exact WM | | | ] end. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. 2: repeat (apply Forall_cons; [ cbn [fst snd]; tslia | ]); apply Forall_nil. l1_tclose_a psegs. l1_tclose_b psegs. l1_tclose_c. l1_tclose_d. try fix_stk.
    match goal with H : rw_cells _ _ (q + -544 + 112)%Z _ |- _ => rename H into ARGC' end.
    match goal with H : Fokd ?F1 ?F2, G : Fok ?F1 |- _ => pose proof (Fok_trans _ _ G H) as FOK2 end.
    zs.
    match goal with H : SINK ?mm _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (SFL _ _ H) as (fb & FLC & FB) end; zs; zs; zs; br K1; clear FLC.
    rd_fmt (i4 - 1)%Z; zs; fix_u8 (i4 - 1)%Z; rewrite Ht.
    1: zsto (addr! (AddrU.f_printf_core + 0x504))%Z.
1: rewrite LSLC.
1: zs.
1: br K2a.
1: zsto (addr! (AddrU.f_printf_core + 0x518))%Z.
1: rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_printf_core_common.nzmask_eq (d_fl d)) by lia.
1: zs.
1: brf K2.
2: assert (K2' : Z.land (d_fl d) 8192 <> 0%Z) by (intros E; apply (proj2 (fl_shl50 _ Hfl)) in E; lia);
        rewrite (proj2 (Z.eqb_neq _ _) K2'); rewrite ?iff; zs.
1: apply (proj1 (fl_shl50 _ Hfl)) in K2; rewrite (proj2 (Z.eqb_eq _ _) K2); rewrite ?ift.
    all: zsto (addr! (AddrU.f_printf_core + 0x528))%Z; zs; br K3; zsto (addr! (AddrU.f_printf_core + 0x53c))%Z.
    all: replace (Z.shiftl (d_t d + -65) 2 + AddrU.a_printf_core_2)%Z with (AddrU.a_printf_core_2 + 4 * (d_t d - 65))%Z by (rewrite Z.shiftl_mul_pow2; lia).
    (* the argument's kind against d_ty: mismatches are unmodelled; the conversion char per class *)
    2: destruct a as [sv | iv | uv | dd | iv | uv].
7: (* [DSL M1b] %lu %lx %lX %llu %llx %llX *)
        destruct (Z.eqb_spec (d_ty d) T_ULONG) as [ETY|NTY1].
8: destruct (Z.eqb_spec (d_ty d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG) as [ETY|NTY2].
9: cbn [negb orb]; ileave; apply implM_unr_l; cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
8: cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
7: cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
6: (* [DSL M1b] %ld %lld *)
        destruct (Z.eqb_spec (d_ty d) T_LONG) as [ETY|NTY1].
7: destruct (Z.eqb_spec (d_ty d) T_LLONG) as [ETY|NTY2].
8: cbn [negb orb]; ileave; apply implM_unr_l; cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
7: cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
6: cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
5: destruct (Z.eqb_spec (d_ty d) T_DBL) as [ETY|NTY].
6: cbn [negb]; ileave; apply implM_unr_l.
5: cbn [negb]; assert (TFP : conv_type (d_t d) = Some T_DBL) by (destruct CASES as [[E _]|[[E _]|[[E _]|[[_ E]|[[E _]|[E _]]]]]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in E, ETY; first [exact E | lia]); pose proof (proj1 (conv_type_dbl _ TFP)) as TFR.
4: destruct (Z.eqb_spec (d_ty d) T_UINT) as [ETY|NTY].
5: cbn [negb]; ileave; apply implM_unr_l.
4: cbn [negb]; assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia); destruct TUX as [T117 | TX].
5: replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia).
4: rewrite (proj2 (Z.eqb_eq _ _) T117).
3: destruct (Z.eqb_spec (d_ty d) T_INT) as [ETY|NTY].
4: cbn [negb]; ileave; apply implM_unr_l.
3: cbn [negb]; assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia).
2: destruct (Z.eqb_spec (d_ty d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR) as [ETY|NTY].
3: cbn [negb]; ileave; apply implM_unr_l.
2: cbn [negb]; assert (T115 : d_t d = 115%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia).
1: destruct a as [sv | iv | uv | dd | iv | uv].
6: (* [DSL M1b] %lu %lx %lX %llu %llx %llX *)
        destruct (Z.eqb_spec (d_ty d) T_ULONG) as [ETY|NTY1].
7: destruct (Z.eqb_spec (d_ty d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG) as [ETY|NTY2].
8: cbn [negb orb]; ileave; apply implM_unr_l; cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
7: cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
6: cbn [negb orb]; (assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (destruct TUX as [T117 | TX]; [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%Z with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity); cbn [negb] ]).
5: (* [DSL M1b] %ld %lld *)
        destruct (Z.eqb_spec (d_ty d) T_LONG) as [ETY|NTY1].
6: destruct (Z.eqb_spec (d_ty d) T_LLONG) as [ETY|NTY2].
7: cbn [negb orb]; ileave; apply implM_unr_l; cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
6: cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
5: cbn [negb orb]; (assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia)); (replace ((d_t d =? 100) || (d_t d =? 105))%Z with true by (symmetry; apply orb_true_iff; destruct TDI as [E|E]; rewrite E; [left|right]; reflexivity)); cbn [negb].
4: destruct (Z.eqb_spec (d_ty d) T_DBL) as [ETY|NTY].
5: cbn [negb]; ileave; apply implM_unr_l.
4: cbn [negb]; assert (TFP : conv_type (d_t d) = Some T_DBL) by (destruct CASES as [[E _]|[[E _]|[[E _]|[[_ E]|[[E _]|[E _]]]]]]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in E, ETY; first [exact E | lia]); pose proof (proj1 (conv_type_dbl _ TFP)) as TFR.
3: destruct (Z.eqb_spec (d_ty d) T_UINT) as [ETY|NTY].
4: cbn [negb]; ileave; apply implM_unr_l.
3: cbn [negb]; assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia); destruct TUX as [T117 | TX].
4: replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; clear - TX; lia).
3: rewrite (proj2 (Z.eqb_eq _ _) T117).
2: destruct (Z.eqb_spec (d_ty d) T_INT) as [ETY|NTY].
3: cbn [negb]; ileave; apply implM_unr_l.
2: cbn [negb]; assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia).
1: destruct (Z.eqb_spec (d_ty d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR) as [ETY|NTY].
2: cbn [negb]; ileave; apply implM_unr_l.
1: cbn [negb]; assert (T115 : d_t d = 115%Z) by (clear - CASES ETY; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, T_INT, T_UINT, T_DBL, T_LONG, T_ULONG, T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR, Printf_model.T_INT, Printf_model.T_UINT, Printf_model.T_DBL, Printf_model.T_LONG, Printf_model.T_ULONG, Printf_model.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR, F_pop_arg.T_INT, F_pop_arg.T_UINT, F_pop_arg.T_DBL, F_pop_arg.T_LONG, F_pop_arg.T_ULONG, F_pop_arg.T_LLONG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG in CASES, ETY; lia).
    all: rewrite ETY in ARGC'; cbn [pop_arg_lo pop_arg_hi is_ty64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR T_INT T_UINT T_DBL T_LONG T_ULONG T_LLONG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR Printf_model.T_INT Printf_model.T_UINT Printf_model.T_DBL Printf_model.T_LONG Printf_model.T_ULONG Printf_model.T_LLONG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_PTR F_pop_arg.T_INT F_pop_arg.T_UINT F_pop_arg.T_DBL F_pop_arg.T_LONG F_pop_arg.T_ULONG F_pop_arg.T_LLONG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf.F_pop_arg.T_ULLONG Z.eqb Pos.eqb orb] in ARGC'; rewrite ?ift, ?iff.
    all: first [ the_mi ltac:(fun M => pose proof (jt1_read_s _ _ M T115) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_d _ _ M TDI) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_u _ _ M T117) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_x _ _ M TX) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_fp _ _ M TFP) as RD1) ].
    all: zs. all: zs. all: zs.
    (* ---- per class: rebuild the low frame with the argument cells and continue ---- *)
    all: let s8v := getreg 24%Z in lazymatch s8v with Z_to_bv 64 ?f => set (fl' := f) in |- * end.
    all: assert (Hfl' : (0 <= fl' < 131072)%Z) by (subst fl'; lia).
    22: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 21: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 20: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 19: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 18: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 17: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 16: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 15: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 14: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 13: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 12: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 11: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 10: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 9: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 8: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 7: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 6: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 5: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 4: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 3: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 2: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end. 1: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      let a__1 := eval vm_compute in (AddrU.f_printf_core + 0x5e0)%Z in let a__2 := eval vm_compute in (AddrU.f_printf_core + 0x598)%Z in let a__3 := eval vm_compute in (AddrU.f_printf_core + 0x6d0)%Z in let a__4 := eval vm_compute in (AddrU.f_printf_core + 0x748)%Z in let a__5 := eval vm_compute in (AddrU.f_printf_core + 0x548)%Z in lazymatch pc with
      | a__1 => (* %s *)
          rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          match goal with MUc : munch _ m0 mm |- _ =>
            destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & SD5 & SD6) end;
          stmt (HS_CV_S fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                 (xp := d_xp d) (P := bv_unsigned slot) (s := sv) (slack := slack));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | exact P0 | exact SD1 | exact SD2 | exact SD3 | exact SD5 | exact SD6
          | subst fl'; rewrite ?land_land_same; reflexivity ]
      | a__2 => (* %d %i ; [DSL M1b] %ld %lld *)
          destruct AOK1 as [Hiv Emod];
          first [ rewrite (sx32_int slot iv Hiv Emod) in ARGC' | rewrite (slot_i64 slot iv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__3 => (* %u ; [DSL M1b] %lu %llu *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_U fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | a__4 => (* %x %X ; [DSL M1b] %lx %llx %lX %llX *)
          destruct AOK1 as [Huv Emod];
          first [ rewrite (zx32_uint slot uv Emod) in ARGC' | rewrite (slot_u64 slot uv Emod) in ARGC' ];
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
      | a__5 => (* floating; fmt_fp gets ps = BARE in a7 *)
          replace (dir_ps d) with 0%Z by (unfold dir_ps; rewrite ETY; reflexivity);
          cbn [arg_ok] in AOK1; rewrite AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := f128_of_d dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | apply f128_of_d_range | exact TFP ]
      end end.
  Qed.
End PrintfCore.
