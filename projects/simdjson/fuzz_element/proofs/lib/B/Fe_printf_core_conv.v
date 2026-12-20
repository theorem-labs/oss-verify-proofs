(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Lib Require Import SFModel Arr SysStep ImageA FP ITree Nodes Decode.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Lib Require Bytes PropExec.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import PrintfModel.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import StrFun.
From OSSVerify.Proofs.simdjson.fuzz_element.lib Require Import U.Printf_mlib.
From OSSVerify.Proofs.simdjson.fuzz_element.lib Require Import U.Printf_zfacts.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.B Require Import Fe_pop_arg Fe_printf_iface.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.B Require Import FX_lib F_memset F_memcpy F_memchr I_strnlen F_fwritex.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Spec Require Import PrintfModel.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.B Require Import Fe_printf_core_common.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.A Require Import IcptSpec.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.B Require Import R_m2s I_consts F_achk.
From OSSVerify.Proofs.simdjson.fuzz_element.lib.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".

Local Definition zpk (P : Prop) : Prop := P.
Local Ltac zpark H := let T := type of H in change (zpk T) in H.

Local Ltac flia ::= first [ assumption | slim; lia ].
Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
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
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^63)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.

  Hypothesis HA : (A + zlength fmt <= 1515520 \/ (VA + 8 * zlength slots <= A /\ A + zlength fmt <= 2^62))%Z.

  Hypothesis SEP_F : ((1561464 <= Fp /\ Fp + 232 <= 1574080) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((7171824 <= B /\ B + BS <= lo /\ B + BS <= 7180288) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.

  Hypothesis RIP : rip_stmt.
  Hypothesis HA0 : aext m0 lo q A fmt B BS.

  Local Notation ctx_all := (Fe_printf_core_common.ctx_all ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation W := (Fe_printf_core_common.W Fp B BS q lo AP).
  Local Notation Fok := (Fe_printf_core_common.Fok F).
  Local Notation Fok_refl := (Fe_printf_core_common.Fok_refl F).
  Local Notation Fok_trans := (Fe_printf_core_common.Fok_trans F).
  Local Notation POST := (Fe_printf_core_common.POST (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation hi_cells := (Fe_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e canary).
  Local Notation lo_cells := (Fe_printf_core_common.lo_cells AP nla nlt).
  Local Notation finv := (Fe_printf_core_common.finv Fp B BS ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation fmt_rng := (Fe_printf_core_common.fmt_rng fmt HF).
  Local Notation implM_eq_ms := (Fe_printf_core_common.implM_eq_ms (St:=St)).
  Local Notation sink_store := (Fe_printf_core_common.sink_store (St:=St) Fp B BS SINK SFR).
  Local Notation sink_call := (Fe_printf_core_common.sink_call (St:=St) Fp B BS SINK SFR).
  Local Notation arg_ok_W := (Fe_printf_core_common.arg_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation args_ok_W := (Fe_printf_core_common.args_ok_W Fp B BS q m0 lo A fmt AP VA slots LO SEP_F SEP_B HAP HA0).
  Local Notation lo_cells14 := (Fe_printf_core_common.lo_cells14 AP nla nlt).
  Local Notation lo_split := (Fe_printf_core_common.lo_split q AP nla nlt).
  Local Notation lo_join := (Fe_printf_core_common.lo_join q AP nla nlt).
  Local Notation pop_arg_callq := (Fe_printf_core_common.pop_arg_callq q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA).
  Local Notation strnlen_callq := (Fe_printf_core_common.strnlen_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation out_postq := (Fe_printf_core_common.out_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation out_callq := (Fe_printf_core_common.out_callq (St:=St) Fp B BS SINK TOPOK OUT TOK HOUT q gp tp m0 lo canary A fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP BS0 HA0).
  Local Notation memset_callq := (Fe_printf_core_common.memset_callq Fp B BS q gp tp m0 lo A fmt AP VA LO GLO QHI SEP_F SEP_B HAP RIP HA0).
  Local Notation memset_postq := (Fe_printf_core_common.memset_postq q gp tp lo).
  Local Notation chkr_W := (Fe_printf_core_common.chkr_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation ictx_W := (Fe_printf_core_common.ictx_W Fp B BS q m0 lo A fmt AP VA LO SEP_F SEP_B HAP HA0).
  Local Notation hsh := (Fe_printf_core_common.hsh B BS q m0 lo A fmt HA0).
  Local Notation chkr_stack0 := (Fe_printf_core_common.chkr_stack0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_fmt0 := (Fe_printf_core_common.chkr_fmt0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_pfx0 := (Fe_printf_core_common.chkr_pfx0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_xdig0 := (Fe_printf_core_common.chkr_xdig0 B BS q m0 lo A fmt HA0).
  Local Notation chkr_nulls0 := (Fe_printf_core_common.chkr_nulls0 B BS q m0 lo A fmt HA0).
  Local Notation arg_ok_chk := (Fe_printf_core_common.arg_ok_chk Fp B BS).
  Local Notation chkr_buf0 := (Fe_printf_core_common.chkr_buf0 B BS q m0 lo A fmt HA0).
  Local Notation fp_postq := (Fe_printf_core_common.fp_postq (St:=St) Fp B BS SINK q gp tp lo canary).
  Local Notation fp_callq := (Fe_printf_core_common.fp_callq (St:=St) Fp B BS SINK TOPOK OUTFP TOK q gp tp m0 lo canary A fmt AP VA LO GLO QHI TQ SEP_F SEP_B HAP HA0).
  Local Notation S_EXIT := (Fe_printf_core_common.S_EXIT (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_SCAN := (Fe_printf_core_common.S_SCAN Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (Fe_printf_core_common.S_FLAGS Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WLOOP := (Fe_printf_core_common.S_WLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (Fe_printf_core_common.S_WIDTH Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PLOOP := (Fe_printf_core_common.S_PLOOP Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (Fe_printf_core_common.S_PREC Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (Fe_printf_core_common.S_STATE Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (Fe_printf_core_common.S_DIR Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (Fe_printf_core_common.S_END (St:=St) Fp B BS SINK ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_HEAD := (Fe_printf_core_common.S_HEAD (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CONV := (Fe_printf_core_common.S_CONV (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation body_loc := (Fe_printf_core_common.body_loc Fp B BS q lo).
  Local Notation S_TAIL := (Fe_printf_core_common.S_TAIL (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation tregs := (Fe_printf_core_common.tregs Fp q gp tp A).
  Local Notation tinv := (Fe_printf_core_common.tinv (St:=St) Fp B BS SINK TOPOK OUTFP ra q s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T6 := (Fe_printf_core_common.S_T6 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T5 := (Fe_printf_core_common.S_T5 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T4 := (Fe_printf_core_common.S_T4 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T3 := (Fe_printf_core_common.S_T3 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T2 := (Fe_printf_core_common.S_T2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_T1 := (Fe_printf_core_common.S_T1 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC2 := (Fe_printf_core_common.S_INTC2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (Fe_printf_core_common.S_INTC (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation dloop_post := (Fe_printf_core_common.dloop_post q gp tp).
  Local Notation S_DLOOP := (Fe_printf_core_common.S_DLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU2 := (Fe_printf_core_common.S_FMTU2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (Fe_printf_core_common.S_FMTU (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (Fe_printf_core_common.S_CV_D (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (Fe_printf_core_common.S_CV_U (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation xloop_post := (Fe_printf_core_common.xloop_post q gp tp).
  Local Notation S_XLOOP := (Fe_printf_core_common.S_XLOOP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (Fe_printf_core_common.S_CV_X (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (Fe_printf_core_common.S_CV_S (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation nullstr_arg_ok := (Fe_printf_core_common.nullstr_arg_ok Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP).
  Local Notation S_CV_S2 := (Fe_printf_core_common.S_CV_S2 (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (Fe_printf_core_common.S_CV_FP (St:=St) Fp B BS SINK TOPOK OUT OUTFP ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation POST1 := (Fe_printf_core_common.POST1 ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary).
  Local Notation S_EXIT1 := (Fe_printf_core_common.S_EXIT1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_P1 := (Fe_printf_core_common.S_P1 Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PRO := (Fe_printf_core_common.S_PRO Fp B BS ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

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

  Local Ltac br K ::= brf K; try (exfalso; first [ zify_prune_plain; Zify.zify; xlia zchecker | revert K; sf_unhide; dj_prune; intros K; Zify.zify; xlia zchecker ]).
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
        [ match goal with H : ro_cells _ _ 1547224 _ |- _ => exact H end
        | match goal with H : ro_cells _ _ 7171816 _ |- _ => exact H end ]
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
  Ltac mseq ::= cbv delta [mkR tregs]; repeat first [ reflexivity | zl | progress f_equal ].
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

  Hypothesis HS_CV_D : S_CV_D.
  Hypothesis HS_CV_U : S_CV_U.
  Hypothesis HS_CV_X : S_CV_X.
  Hypothesis HS_CV_S : S_CV_S.
  Hypothesis HS_CV_FP : S_CV_FP.

  Lemma L_CONV : S_CONV.
  Proof using BS0 GLO HA HAP HF HS_CV_D HS_CV_FP HS_CV_S HS_CV_U HS_CV_X HVA LO QHI SEP_B SEP_F SFL SFR VAHI HA0 RIP.
    intros fuel HH x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 Ft fc m st i4 k c d a args pfx s2s za pl plp alo ahi j128 digs pad _
           FI LOW DIG PAD HS APC Hk AOK FPC1 FPC FRM FOK Hi4 Ht CT Hfl Hw Hp XP Hc.
    pose proof FI as FI'. dest_finv FI. unfold INT_MAX in *.

    assert (FpR : (0 <= Fp < 2^64)%Z) by (clear - SEP_F HVA VAHI HAP QHI LO GLO; unfold zlength, PC_DEPTH, GLOBALS_TOP in *; lia).

    cbn [args_ok] in AOK. destruct (skipn (Z.to_nat k) slots) as [|slot slots'] eqn:ESK; [destruct AOK|]. destruct AOK as [AOK1 AOK].
    assert (NTH : nth_error slots (Z.to_nat k) = Some slot).
    { rewrite <- (Nat.add_0_r (Z.to_nat k)), <- nth_error_skipn, ESK. reflexivity. }
    assert (ESK' : skipn (Z.to_nat (k + 1)) slots = slots').
    { replace (Z.to_nat (k + 1)) with (1 + Z.to_nat k)%nat by lia. rewrite <- skipn_skipn, ESK. reflexivity. }
    rewrite <- ESK' in AOK.
    destruct (lo_split _ _ _ _ _ _ _ _ _ _ LOW) as (LOW14 & ARGC & J128). unfold lo_cells14, ssp_guard in LOW14. clear LOW.
    pose proof (dir_tyok_cases _ CT) as CASES.
    assert (TR : (65 <= d_t d <= 122)%Z).
    { destruct CASES as [C|[C|[C|[C|[[_ CTD]|[C|C]]]]]]; try (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in C; lia). pose proof (conv_type_dbl _ CTD). lia. }
    pose proof (land_bound' (d_fl d) 18446744073709486079 ltac:(lia) ltac:(lia)) as FLB. rewrite (nzmask_eq (d_fl d)) in FLB by lia.

    pose proof (dir_ps_cases _ CT) as PSC.
    unfold conv. cbv zeta. unfold LEFT_ADJ, ZERO_PAD.

    assert (CTD : d_ty d = T_DBL -> conv_type (d_t d) = Some T_DBL).
    { intros E. destruct CASES as [C|[C|[C|[C|[[_ CT0]|[C|C]]]]]]; try (exfalso; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in C, E; lia). exact CT0. }

    destruct a as [sv | | iv | uv | zv | dd | lv];
      [ destruct (Z.eqb_spec (d_ty d) T_PTR) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) T_PTR) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) T_INT) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) T_UINT) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) PrintfModel.T_SIZET) as [ETY|NTY];
          [ cbn [negb orb] | destruct (Z.eqb_spec (d_ty d) PrintfModel.T_ULONG) as [ETY|NTY2]; [cbn [negb orb] | cbn [negb orb]; apply implM_unr_l] ]
      | destruct (Z.eqb_spec (d_ty d) T_DBL) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l]
      | destruct (Z.eqb_spec (d_ty d) PrintfModel.T_LONG) as [ETY|NTY]; [cbn [negb] | cbn [negb]; apply implM_unr_l] ].

    1: assert (T115 : d_t d = 115%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    2: assert (T115 : d_t d = 115%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    3: assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    4: assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    5: assert (T117 : d_t d = 117%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    6: assert (TUX : (d_t d = 117 \/ (d_t d = 120 \/ d_t d = 88))%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    7: assert (TFP : conv_type (d_t d) = Some T_DBL) by (apply CTD; exact ETY).
    7: pose proof (proj1 (conv_type_dbl _ TFP)) as TFR.
    8: assert (TDI : (d_t d = 100 \/ d_t d = 105)%Z) by (unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in CASES, ETY; lia).
    1-4: assert (PS0 : dir_ps d = 0%Z) by (destruct PSC as [[P _] | [(P & _ & E) | [P CL]]]; [exact P | exfalso; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia | exfalso; destruct (conv_type_l_inv _ _ CL) as [[_ E]|[_ E]]; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia]).
    7: assert (PS0 : dir_ps d = 0%Z) by (destruct PSC as [[P _] | [(P & _ & E) | [P CL]]]; [exact P | exfalso; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia | exfalso; destruct (conv_type_l_inv _ _ CL) as [[_ E]|[_ E]]; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia]).
    5: assert (PS6 : dir_ps d = 6%Z) by (destruct PSC as [[P CT0] | [(P & _ & _) | [P CL]]]; [exfalso; pose proof (conv_type_ty _ _ CT0) as TY0; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in ETY, TY0; lia | exact P | exfalso; destruct (conv_type_l_inv _ _ CL) as [[_ E]|[_ E]]; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia]).
    6: assert (PS1 : dir_ps d = 1%Z) by (destruct PSC as [[P CT0] | [(P & _ & E) | [P CL]]]; [exfalso; pose proof (conv_type_ty _ _ CT0) as TY0; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in ETY, TY0; lia | exfalso; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia | exact P]).
    8: assert (PS1 : dir_ps d = 1%Z) by (destruct PSC as [[P CT0] | [(P & _ & E) | [P CL]]]; [exfalso; pose proof (conv_type_ty _ _ CT0) as TY0; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in ETY, TY0; lia | exfalso; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL in E, ETY; lia | exact P]).
    1-4: rewrite PS0. 5: rewrite PS6. 6: rewrite PS1. 7: rewrite PS0. 8: rewrite PS1.
    5: rewrite (proj2 (Z.eqb_eq _ _) T117).
    4: destruct TUX as [T117 | TX];
         [ rewrite (proj2 (Z.eqb_eq _ _) T117) | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; lia) ].
    7: destruct TUX as [T117 | TX];
         [ rewrite (proj2 (Z.eqb_eq _ _) T117)
         | replace (d_t d =? 117)%Z with false by (symmetry; apply Z.eqb_neq; lia);
           replace ((d_t d =? 120) || (d_t d =? 88))%bool with true by (symmetry; apply orb_true_iff; destruct TX as [E|E]; rewrite E; [left|right]; reflexivity) ].

    all: ienter; zs; br K; zs; zs; zs; zs.

    all: try zpark ARGC; try zpark APC; try zpark ST.
    all: callw (eapply pop_arg_callq; [lia | exact APC | exact VAA | exact NTH | lia | exact ARGC | exact ST | exact MI | rewrite ETY; unfold T_PTR, T_INT, T_UINT, T_DBL, Fe_pop_arg.T_SIZET, Fe_pop_arg.T_LONG, Fe_pop_arg.T_ULONG, Fe_pop_arg.T_DBL, PrintfModel.T_PTR, PrintfModel.T_INT, PrintfModel.T_UINT, PrintfModel.T_SIZET, PrintfModel.T_LONG, PrintfModel.T_ULONG, PrintfModel.T_DBL; lia]).
    all: try clear ARGC APC ST.
    all: try fix_stk.
    all: idtac.
    all: match goal with H : rw_cells _ _ (q + -544 + 112)%Z _ |- _ => rename H into ARGC'; rewrite ETY in ARGC'; cbn [pop_arg_lo pop_arg_hi Fe_pop_arg.T_PTR Fe_pop_arg.T_INT Fe_pop_arg.T_UINT Fe_pop_arg.T_SIZET Fe_pop_arg.T_LONG Fe_pop_arg.T_ULONG Fe_pop_arg.T_DBL T_PTR T_INT T_UINT T_DBL PrintfModel.T_PTR PrintfModel.T_INT PrintfModel.T_UINT PrintfModel.T_SIZET PrintfModel.T_LONG PrintfModel.T_ULONG PrintfModel.T_DBL Z.eqb Pos.eqb] in ARGC' end.
    all: match goal with H : Fokd ?F1 ?F2, G : Fok ?F1 |- _ => pose proof (Fok_trans _ _ G H) as FOK2 end.
    all: zs.
    all: match goal with H : SINK ?mm _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => destruct (SFL _ _ H) as (fb & FLC & FB) end; zs; zs; zs; br K1; clear FLC.
    all: rd_fmt (i4 - 1)%Z; zs; fix_u8 (i4 - 1)%Z; rewrite Ht.

    6: rewrite T117. 7: rewrite T117.
    1-5: zsto 0x162f7c%Z; change (Z.b2z (0 <? 0)) with 0%Z; rewrite Z.land_0_l; zs; br K2a.
    9: zsto 0x162f7c%Z; change (Z.b2z (0 <? 0)) with 0%Z; rewrite Z.land_0_l; zs; br K2a.
    6-7: zsto 0x162f7c%Z;
       (let r := getreg 10%Z in lazymatch r with Z_to_bv 64 ?e => let v := eval vm_compute in e in change (Z_to_bv 64 e) with (Z_to_bv 64 v) end);
       zs; br K2a.
    10: pose proof TDI as TDI'; destruct TDI' as [TDE|TDE]; zsto 0x162f7c%Z;
       (let r := getreg 10%Z in lazymatch r with Z_to_bv 64 ?e => replace e with 0%Z by (rewrite TDE; vm_compute; reflexivity) end);
       zs; br K2a.
    8: pose proof TX as TX'; destruct TX' as [TXE|TXE]; zsto 0x162f7c%Z;
       (let r := getreg 10%Z in lazymatch r with Z_to_bv 64 ?e => replace e with 0%Z by (rewrite TXE; vm_compute; reflexivity) end);
       zs; br K2a.
    all: zsto 0x162f90%Z; rewrite (nzmask_eq (d_fl d)) by lia; zs; brf K2;
      [ apply (proj1 (fl_shl50 _ Hfl)) in K2; rewrite (proj2 (Z.eqb_eq _ _) K2); rewrite ?ift
      | assert (K2' : Z.land (d_fl d) 8192 <> 0%Z) by (intros E; apply (proj2 (fl_shl50 _ Hfl)) in E; lia);
        rewrite (proj2 (Z.eqb_neq _ _) K2'); rewrite ?iff; zs ].
    all: zsto 0x162fa0%Z; zs; br K3; zsto 0x162fb4%Z.
    all: replace (Z.shiftl (d_t d + -65) 2 + 216024)%Z with (216024 + 4 * (d_t d - 65))%Z by (rewrite Z.shiftl_mul_pow2; lia).
    all: first [ the_mi ltac:(fun M => pose proof (jt1_read_s _ _ M T115) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_d _ _ M TDI) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_x _ _ M TX) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_fp _ _ M TFP) as RD1)
               | the_mi ltac:(fun M => pose proof (jt1_read_u _ _ M T117) as RD1; pose proof RD1 as RD1';
                                      rewrite T117 in RD1'; replace (216024 + 4 * (117 - 65))%Z with 216232%Z in RD1' by reflexivity) ].
    all: zs; zs; zs.

    all: let s8v := getreg 24%Z in lazymatch s8v with Z_to_bv 64 ?f => set (fl' := f) in |- * end.
    all: assert (Hfl' : (0 <= fl' < 131072)%Z) by (subst fl'; lia).
    all: lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ ?mm _) =>
      lazymatch type of AOK1 with
      | arg_ok _ _ _ _ _ _ _ _ (PA_s _) =>
            rewrite <- (Z_to_bv_bv_unsigned slot) in ARGC';
            pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
            match goal with MUc : munch _ m0 mm |- _ =>
              destruct (arg_ok_W _ _ _ _ AOK1 MUc) as (slack & STR & SRNG & SPAD & P0 & SD1 & SD2 & SD3 & SD4 & CKc) end;
            stmt (HS_CV_S fuel HH) as NX;
            jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                   (xp := d_xp d) (PV := bv_unsigned slot) (P := bv_unsigned slot) (s := sv) (slack := slack));
            [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
            | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | left; split; [reflexivity | exact P0] | exact SD1 | exact SD2 | exact SD3
            | subst fl'; rewrite ?land_land_same; reflexivity | exact (arg_ok_chk _ _ _ _ _ _ AOK1) ]
      | arg_ok _ _ _ _ _ _ _ _ PA_sn =>
            cbn [arg_ok] in AOK1;
            rewrite <- (Z_to_bv_bv_unsigned slot), AOK1 in ARGC';
            pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
            match goal with MIc : mem_inv _ mm |- _ =>
              destruct (nullstr_arg_ok mm slot MIc AOK1) as (slack & STR & SRNG & SPAD & SD1 & SD2 & SD3) end;
            stmt (HS_CV_S fuel HH) as NX;
            jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (fl10 := Z.land (d_fl d) (Z.lnot 65536))
                                   (xp := d_xp d) (PV := 0%Z) (P := A_NULLSTR) (s := NULLSTR) (slack := slack));
            [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
            | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact STR | exact SRNG | exact SPAD | right; split; reflexivity | exact SD1 | exact SD2 | exact SD3
            | subst fl'; rewrite ?land_land_same; reflexivity | exact chkr_nulls0 ]
      | arg_ok _ _ _ _ _ _ _ _ (PA_i _) =>
          destruct AOK1 as [Hiv Emod];
          rewrite (sx32_int slot iv Hiv Emod) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := iv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
      | arg_ok _ _ _ _ _ _ _ _ (PA_u _) =>
        lazymatch pc with
        | 1454408%Z =>
            destruct AOK1 as [Huv Emod];
            rewrite (zx32_uint slot uv Emod) in ARGC';
            pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
            stmt (HS_CV_U fuel HH) as NX;
            jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv));
            [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
            | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia ]
        | 1454528%Z =>
          destruct AOK1 as [Huv Emod];
          rewrite (zx32_uint slot uv Emod) in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_X fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := uv) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | lia | exact TX ]
        end
      | arg_ok _ _ _ _ _ _ _ _ (PA_z _) =>
        lazymatch pc with
        | 1454408%Z =>
            cbn [arg_ok] in AOK1;
            pose proof (bv_unsigned_in_range 64 slot) as ZR; unfold bv_modulus in ZR;
            rewrite <- (Z_to_bv_bv_unsigned slot), AOK1 in ARGC';
            pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
            stmt (HS_CV_U fuel HH) as NX;
            jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := zv));
            [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
            | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | rewrite <- AOK1; change (2^64)%Z with 18446744073709551616%Z; cbn in ZR; lia ]
        | 1454528%Z =>
            cbn [arg_ok] in AOK1;
            pose proof (bv_unsigned_in_range 64 slot) as ZR; unfold bv_modulus in ZR;
            rewrite <- (Z_to_bv_bv_unsigned slot), AOK1 in ARGC';
            pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
            stmt (HS_CV_X fuel HH) as NX;
            jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (u := zv) (t := d_t d));
            [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
            | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | rewrite <- AOK1; change (2^64)%Z with 18446744073709551616%Z; cbn in ZR; lia | exact TX ]
        end
      | arg_ok _ _ _ _ _ _ _ _ (PA_g _) =>
          cbn [arg_ok] in AOK1; rewrite <- AOK1 in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          unfold LEFT_ADJ, ZERO_PAD in FPC1;
          first [ rewrite (proj2 (Z.eqb_eq _ _) K2) in FPC1 | rewrite (proj2 (Z.eqb_neq _ _) K2') in FPC1 ]; rewrite ?ift, ?iff in FPC1;
          stmt (HS_CV_FP fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (y := dd) (t := d_t d));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | subst fl'; exact FPC1 | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | rewrite AOK1; apply SoftFloatR.f128_of_d_range | exact TFP ]
      | arg_ok _ _ _ _ _ _ _ _ (PA_l _) =>
          destruct AOK1 as [Hiv Emod];
          rewrite <- (Z_to_bv_bv_unsigned slot), Emod in ARGC';
          pose proof (lo_join _ _ _ _ _ _ _ _ _ _ LOW14 ARGC' J128) as LOW';
          stmt (HS_CV_D fuel HH) as NX;
          jumpM (eapply NX with (i4 := i4) (k := (k + 1)%Z) (c := c) (args := args) (fl := fl') (w := d_w d) (p := d_p d) (xp := d_xp d) (i := lv));
          [ mk_finv | exact LOW' | hyp | hyp | hyp | hyp | lia | exact AOK | exact FPC | exact FRM | exact FOK2
          | zl | exact Hfl' | unfold INT_MAX; lia | unfold INT_MAX; lia | exact XP | exact Hiv ]
      end end.
  Qed.
End PrintfCore.
