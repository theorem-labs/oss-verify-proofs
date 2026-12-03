(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prelim Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_rep B.RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsB GzBInst.GzObsAW GzBInst.GzEnvB GzBInst.GzCalleeTabB GzBInst.GzDeflB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBInst.GzStackB GzBInst.GzStkbB GzBInst.GzZrdB GzBInst.GzFkA GzBInst.GzDParamsDinvAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.Z_dimgA GzDAA.DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBS.GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessB GzBH.HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzMW.MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzDA.Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBDrv.EqCasesW GzBDrv.RcaEqW GzBDrv.EqInstE0W GzBDrv.D_instGFacts GzADrv.VsE0A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzWA.WA_DInit2m.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require PlainE0.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBT.GzCasesFillL GzBT.GzCase11FillL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.IcptSnB GzB.I_rtaGz GzB.ArtIsn GzB.ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzC3B.IVsn GzC3B.IVsnBr GzC3A.GzPf80A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzBH.HarnessCase11S.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require GzEqStmt PDInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzD Require DrvGzDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.
                                                                   
Import Spec.MSafe.
Import Gz.GzContracts Gz.GzClose.
Import GzM.MHarnessMF GzM.MApiS GzM.MUniqA GzM.MUniqHW GzM.MOkPP.
Import GzMW.MWarm.
Import GzBInst.GzObsB GzBInst.GzEnvB.
Import GzBInstP.HarnessLawsB.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH.HarnessB GzBH.HarnessProP GzBH.HarnessDefsP GzBH.HarnessPreP GzBH.HarnessEpiP GzBH.HarnessBridgeW.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.

Module LBStub := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB.LBStub.
Module GzVsOf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module F_fpglue := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module GzHaltsRows := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst.GzHaltsRows.
Module DrvGzDefs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzD.DrvGzDefs.
Module PDInst := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq.PDInst.
Module DInstance := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.
Module E0W := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBDrv.EqInstE0W.E0InstW.
Module ECW := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBDrv.EqCasesW.EqCasesW.

Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).

(** E0's deflate record (D_instGFacts' projections). *)
Local Notation gdx := (@DInstance.dd_x gptr).
Local Notation gds := (@DInstance.dd_s gptr).
Local Notation gdw := (@DInstance.dd_w gptr).
Local Notation gdp := (@DInstance.dd_p gptr).
Local Notation gdh := (@DInstance.dd_h gptr).
Local Notation gdb := (@DInstance.dd_b gptr).
Local Notation gsdx := (@DInstance.set_dx gptr).
Local Notation gmk := (@DInstance.mkDState gptr).

(** The deflate credit at the instance: projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzCompPremA.v v5's floored one. *)
Definition crphiA (d : GDS) : Z := Z.max 0 ((3 * WcA (gdx d) + 16382) / 16383).

(** The vsnprintf interceptor's stack budget, at its floor ([IVSN_DEPTH + 64 <= vsn_stk]). *)
Definition vsn_stkT : Z := GzC3B.IVsn.IVSN_DEPTH + 64.

Section Top.
Context {CE__ : Ceiling}.
Local Notation ISof := LBStub.ISs.
Local Notation vsnprintf := (GzVsOf.gvs_of F_fpglue.FPP_gz).
Local Notation gfuel := GzHaltsRows.gz_fuel.
Local Notation out := DrvGzDefs.emit_out.
Local Notation popsE := (@GzEqStmt.pops CE__ ISof LBStub.i_init2_s LBStub.i_inflate_s LBStub.i_reset_s LBStub.i_end_s
                           vsnprintf).
Local Notation hops := (hzops out).
Local Notation mi_init2 := (LBStub.i_init2_s GSt gptr g_malloc g_free g_fresh).
Local Notation mi_inflate := (LBStub.i_inflate_s gptr).
Local Notation mi_reset := (LBStub.i_reset_s gptr).
Local Notation mi_end := (LBStub.i_end_s GSt gptr g_free).
Local Notation zrd := (GzZrdB.zrdA gaddr gdx gds gdw gdp gdh gdb dinvq).
Local Notation zri := (IInstance.zriG bsegs OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.Z_dimgA.ZA_ZCALLOC
                         OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.Z_dimgA.ZA_ZCFREE gaddr).
Local Notation w_dblocks := (GzZrdB.dblocksA gds gdw gdp gdh gdb).
Local Notation w_iblocks := IInstance.iblocks.
Local Notation hpot := (@GzPotA.cr_potw gptr GDS (ISof gptr) 1 12 crphiA).
Local Notation stack_of := (GzStackB.gstkA cstackA GzBInst.GzStkbB.xsA).

(** Case 11's HVSN at E0's vsnprintf: IVsnBr's theorem, its section discharged; GVS_A is
    VsE0A's equation. *)
Lemma te_hvsn : IcptSnB.vsn_callA gaddr genvA gframeA clA_live clA_frames RTA gnstepA popsE vsn_stkT.
Proof.
  eapply GzC3B.IVsnBr.vsn_callA_okA;
    first [ exact rta_art_facts | exact GzB.I_rtaGz.rta_shw_g | exact GzB.ArtIsn.rta_live_shadow
          | exact GzB.ArtIsnSn.rta_sn_consts | exact gA_env_laws | (unfold vsn_stkT; lia) | exact GzADrv.VsE0A.gvs_e0_A
          | (intros; reflexivity) ].
Qed.

(** Case 11's PFS_A at E0's vsnprintf: GzC3A/GzPf80A's five texts (each at most 62 bytes, below SN_TEXT_MAX = 80),
    through VsE0A's equation. *)
Lemma te_pfs : GzBH.HarnessCase11S.pf_someA popsE.
Proof.
  unfold GzBH.HarnessCase11S.pf_someA.
  split; [intros v _; destruct (GzC3A.GzPf80A.gvs_d v) as (o & E & L); exists o;
          split; [exact (eq_trans (GzADrv.VsE0A.gvs_e0_A _ _) E) | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros b Hb; destruct (GzC3A.GzPf80A.gvs_f b Hb) as (o & E & L); exists o;
          split; [exact (eq_trans (GzADrv.VsE0A.gvs_e0_A _ _) E) | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros c _; destruct (GzC3A.GzPf80A.gvs_c c) as (o & E & L); exists o;
          split; [exact (eq_trans (GzADrv.VsE0A.gvs_e0_A _ _) E) | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  split; [intros s Hs _; destruct (GzC3A.GzPf80A.gvs_s s Hs) as (o & E & L); exists o;
          split; [exact (eq_trans (GzADrv.VsE0A.gvs_e0_A _ _) E) | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]]|].
  intros s Hs _; destruct (GzC3A.GzPf80A.gvs_text s Hs) as (o & E & L); exists o;
    split; [exact (eq_trans (GzADrv.VsE0A.gvs_e0_A _ _) E) | eapply Z.le_trans; [exact L | apply Z.leb_le; reflexivity]].
Qed.

(** The fill's instance: E0's models in the generic form of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzCasesFill.v ([fill_inst11]: and case 11's stack budget). *)
Local Ltac fill_inst lem :=
  eapply lem with (strerror := gm_strerror) (vsnprintf := vsnprintf) (d_init2 := @gm_d_init2)
    (d_deflate := gm_d_deflate) (d_reset := gm_d_reset) (d_params := gm_d_params) (d_end := @gm_d_end)
    (i_init2 := fun CE => @LBStub.i_init2_s GSt gptr (@g_malloc CE) (@g_free CE) g_fresh)
    (i_inflate := LBStub.i_inflate_s GSt gptr) (i_reset := LBStub.i_reset_s gptr)
    (i_end := fun CE => @LBStub.i_end_s GSt gptr (@g_free CE)) (gfuel := gfuel)
    (dx := gdx) (ds := gds) (dw := gdw) (dp := gdp) (dh := gdh) (db := gdb) (d_tin := gm_d_tin)
    (d_tout := gm_d_tout) (i_tin := IInstance.i_tin) (i_tout := IInstance.i_tout) (RC := GzBDrv.RcaEqW.RCA_eq)
    (sdx := gsdx).
Local Ltac fill_inst11 lem :=
  eapply lem with (strerror := gm_strerror) (vsnprintf := vsnprintf) (d_init2 := @gm_d_init2)
    (d_deflate := gm_d_deflate) (d_reset := gm_d_reset) (d_params := gm_d_params) (d_end := @gm_d_end)
    (i_init2 := fun CE => @LBStub.i_init2_s GSt gptr (@g_malloc CE) (@g_free CE) g_fresh)
    (i_inflate := LBStub.i_inflate_s GSt gptr) (i_reset := LBStub.i_reset_s gptr)
    (i_end := fun CE => @LBStub.i_end_s GSt gptr (@g_free CE)) (gfuel := gfuel)
    (dx := gdx) (ds := gds) (dw := gdw) (dp := gdp) (dh := gdh) (db := gdb) (d_tin := gm_d_tin)
    (d_tout := gm_d_tout) (i_tin := IInstance.i_tin) (i_tout := IInstance.i_tout) (RC := GzBDrv.RcaEqW.RCA_eq)
    (sdx := gsdx) (vsn_stk := vsn_stkT).

(** The fill's model rows at E0's models (D_instGFacts; the constructor [mk] and the line [emit] are fixed by
    unification with MK and the cases' statement), DP_DINV (GzDParamsDinvAM) and case 11's three premises. *)
Local Ltac rows :=
  lazymatch goal with
  | |- context [GzWA.WA_DInit2m.dinitG2_of] =>
      intros; cbv beta; apply Z.max_lub; [lia | apply GzBDrv.D_instGFacts.gm_phi_init]
  | |- context [PlainE0.GzDP.DP_Model.deflateParams_core] => exact GzBInst.GzDParamsDinvAM.m_dp_dinv
  | |- context [GzDAA.DAA_ParModel.deflateParams_core] => exact GzBInst.GzDParamsDinvAM.m_dp_dinv
  | |- IcptSnB.vsn_callA _ _ _ _ _ _ _ _ _ => exact te_hvsn
  | |- GzBH.HarnessCase11S.pf_someA _ => exact te_pfs
  | |- 128 + _ <= _ => apply Z.leb_le; vm_compute; reflexivity
  | |- _ => first [ exact GzBDrv.D_instGFacts.gm_dx_sdx | exact GzBDrv.D_instGFacts.gm_ptr_sdx | exact GzBDrv.D_instGFacts.gm_mk
                  | exact GzBDrv.D_instGFacts.gm_dtin | exact GzBDrv.D_instGFacts.gm_dtout | reflexivity | (intros; reflexivity) ]
  end.

Lemma CASES_inst : forall cs, 0 <= cs < 26 ->
  case_stmtA popsE hops gfuel gaddr zrd zri gm_d_tin gm_d_tout IInstance.i_tin IInstance.i_tout w_dblocks w_iblocks
    genvA gframeA gclientA clA_live clA_frames cl_pushA RTA gnstepAW cr_pcr hpot cs.
Proof.
  apply ECW.cases_W.
  fill_inst11 (@GzBT.GzCase11FillL.cases_fill_all CE__ GDS); rows.
Qed.

Lemma GZCLOSE_inst : gzclose_stmtAr popsE gfuel GzStackB.gpcA stack_of gaddr zrd zri gm_d_tin gm_d_tout IInstance.i_tin
  IInstance.i_tout w_dblocks w_iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepAW fk_pcr cr_pcr
  GzFkA.lv_pd 1 12 crphiA 0.
Proof.
  apply ECW.gzclose_stmtAr_W.
  fill_inst (@GzBT.GzCasesFillL.f_close CE__ GDS); rows.
Qed.

(** THE ASan EQUIVALENCE ROW at gzio's instance, at the section's ceiling. *)
Theorem gzio_asan_equiv_row_top_ce :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  eapply E0W.gzio_asan_equiv_row_instW with (dx := gdx) (ds := gds) (dw := gdw)
    (dp := gdp) (dh := gdh) (db := gdb) (dinv := dinvq) (d_tin := gm_d_tin) (d_tout := gm_d_tout)
    (i_tin := IInstance.i_tin) (i_tout := IInstance.i_tout) (crphi := crphiA).
  - exact CASES_inst.
  - exact GZCLOSE_inst.
Qed.

End Top.

(** THE ASan EQUIVALENCE ROW, closed: the statement names no ceiling, so any one serves. *)
Theorem gzio_asan_equiv_row_top :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof. exact (@gzio_asan_equiv_row_top_ce (ceiling_of_sp 0)). Qed.
