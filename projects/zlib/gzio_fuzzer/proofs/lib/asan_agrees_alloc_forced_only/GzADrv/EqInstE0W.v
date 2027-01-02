(* SPDX-License-Identifier: MIT *)
(** * GzADrv.EqInstE0W — the equivalence row at gzio's instance with E0's premises filled where they can be now


    [gzio_asan_equiv_row_instW] is GzADrv/EqLinkW.E0Inst's [gzio_asan_equiv_row_inst] with:
    - GZOPEN filled ([gzopen_W]): GzAS/PGz_openA2's [gzopen_okAW] at E0's instance (popsE, gnstepAW), at GzStackA's
      entry table [cpcA] and GzCalleeTabA's callee budgets [cstackA], its callees from the instance files:
      - free / malloc: GzAInst/GzCalleesA's [gA_free_specA] / [gA_malloc_specA] at RCA_eq's contracts, the live
        chunks off the shadow by GzA/ArtIsn's [rta_live_shadow];
      - strlen: GzAInst/GzCCalleesAF's [gA_strlen_cspecAF]; snprintf: GzC3A/ISnBr's [snprintf1_okAF] at RTA
        (ISnBr's section discharged);
      - open: GzAInstP/GzOpenCW's [gA_open_cspecAW] (its statement is PGz_openA1's open_cspecAW word for word);
      - lseek at gnstepAW ([lseek_cspecAW]): GzAInst/GzLseekA's [gA_lseek_cspecA] at gnstepA moved by
        GzAInstP/HarnessCloseAW's [implMA_agree] (lseek's tree issues no open / unlinkat node, and GzADrv/NoOUR's
        [gnstepA_AW_agree] makes the two relations agree off those nodes);
    - E0's tables fixed: the callee budgets GzCalleeTabA.cstackA, the leaf budgets GzStkbA.xsA, the credit numbers
      C = 1, K = 12, PHI0 = 0 (GzAH/HarnessA's table);
    - filled from the table and the instance lemmas: STKB (GzAInst/GzStkbA's [gA_stkb_table]), TAIL
      (GzAInstP/GzEpiTailA's [gA_epi_tailA_u_eq]), CR_CLOSE_A (GzAInstP/HarnessPotLawsA's [cr_close_A_table] at
      HarnessA's [cr_pcr_rows]), gzopen_okAW's credit row [CR_OPEN] ([cr_pcr_rows]) and its [KEEP_MALLOC_W]
      (malloc's paths keep the fd table and the file system: GzAT/GzKeepMallocA's [keep_malloc_AW]);
    - E0's SOUND [SIMW_ALL]: GzEq/PDSoundAll's [simw_all] at the row's fuel;
    - the other premises named exactly as EqLinkW names them: CASES, GZCLOSE (GzAT/GzCasesFillL through
      GzADrv/EqCasesW).
    The read, write and close traps at gnstepAW ([read_eof_specAW], [write_ok_specAW], [close_rd_cspecAW],
    [close_wr_cspecAW], by [cc_agree]) are here for the W transfer of CASES and GZCLOSE.  EqLinkW.v stays as it
    is. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Canon.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.FOCore FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import A.Layout A.Shadow A.RT_iface A.RT_state A.RT_rep A.RT_artfacts A.RT_iclifts A.R_isPoisoned A.I_consts A.I_iodefs A.TopA_iodefs A.X_xdefs A.X_open A.X_close A.X_exit A.I_read A.I_fprintf A.I_fwrite A.I_vprintf A.L_libA A.X_trinit A.D_iface A.D_defs A.D_kit A.D_libiface A.D_clx A.D_trdefs A.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP GzM.MHarness GzM.MUniqSegW0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzAInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzADrv.T3W GzADrv.RetsW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzADrv.D_brGW GzADrv.TopEqWI GzADrv.RcaEqW GzADrv.EqLinkW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzA.I_alloca GzA.I_rtaGz GzA.ArtXit GzA.ArtIsn GzA.ArtIsnSn GzA.GzLibContractsA GzA.ImplMA GzA.GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzADrv.NoBitsG GzADrv.NoBitsH GzADrv.NoBitsI GzADrv.NoOUG GzADrv.NoOUI GzADrv.NoOUR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInstP.HarnessCloseAW GzAInstP.GzOpenCW GzAInstP.GzCloseCA GzAInstP.GzEpiTailA GzAInstP.HarnessPotLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInst.GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAT.GzKeepMallocA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzA.GzReadCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAW.GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFileA Require ReadEofA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInst.GzWriteA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInst.GzStackA GzAInst.GzZrdA GzAInst.GzZriA GzAInst.GzFkA GzAInst.GzCalleeTabA GzAInst.GzLseekA GzAInst.GzCalleesA GzAInst.GzCCalleesAF GzAInst.GzClAccA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzC3A.ISn GzC3A.ISnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAS.PGz_openA1 GzAS.PGz_openA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Z.DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInst.GzEnvA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzAInstP.HarnessLawsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require PlainE0.GzEq.GzEqStmt PlainE0.GzEq.PDNodes PlainE0.GzEq.PDPaths PlainE0.GzEq.PDInst PlainE0.GzEq.PDSoundAll.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModels GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB Require LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD Require DrvGzDefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).

Module E0InstW.
Import Spec.MSafe.
Import Gz.GzContracts Gz.GzClose.
Import GzM.MHarnessMF GzM.MApiS GzM.MUniqA GzM.MUniqHW GzM.MOkPP.
Import GzMW.MWarm.
Import GzAInst.GzObsA GzAInst.GzEnvA.
Import GzAInstP.HarnessLawsA.
Import GzADrv.NoOUG GzADrv.NoBitsG.
Import GzA.GzOpenAW GzA.I_alloca.
Import GzAS.GzCloseContractsA.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH.HarnessA GzAH.HarnessProP GzAH.HarnessDefsP GzAH.HarnessPreP GzAH.HarnessEpiP GzAH.HarnessBridgeW.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzModels.
Module LBStub := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzLB.LBStub.
Module GzVsOf := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3.GzVsOf.
Module F_fpglue := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.P.F_fpglue.
Module GzHaltsRows := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzHaltsRows.
Module DrvGzDefs := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzD.DrvGzDefs.
Module PDInst := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq.PDInst.
Module PDSoundAll := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzEq.PDSoundAll.
Module GzStackA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzStackA.
Module GzZrdA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzZrdA.
Module GzZriA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzZriA.
Module GzFkA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst.GzFkA.
Module GzPotA := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW.GzPotA.
Module IInstance := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI.IInstance.
Module E0 := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzADrv.EqLinkW.E0Inst.

Section W.
Context {CE__ : Ceiling}.
(** E0's instance, as EqLinkW.E0Inst names it. *)
Local Notation ISof := LBStub.ISs.
Local Notation i_init2_of := LBStub.i_init2_s.
Local Notation i_inflate_of := LBStub.i_inflate_s.
Local Notation i_reset_of := LBStub.i_reset_s.
Local Notation i_end_of := LBStub.i_end_s.
Local Notation vsnprintf := (GzVsOf.gvs_of F_fpglue.FPP_gz).
Local Notation gfuel := GzHaltsRows.gz_fuel.
Local Notation out := DrvGzDefs.emit_out.
Local Notation popsE := (@GzEqStmt.pops CE__ ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation rcallE := (GzEqStmt.ref_call ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).
Local Notation mi_init2 := (i_init2_of GSt gptr g_malloc g_free g_fresh).
Local Notation mi_inflate := (i_inflate_of gptr).
Local Notation mi_reset := (i_reset_of gptr).
Local Notation mi_end := (i_end_of GSt gptr g_free).
Local Notation hops := (hzops out).
Local Notation GstE := (gzst gptr GDS (ISof gptr)).

(** E0's SOUND premise, as EqLinkW states it: GzEq/PDSoundAll [simw_all] at the row's fuel (the eq
    stage lays GzEq.PDSoundAll under PlainE0). *)
Lemma SIMW_ALL : forall (CE : Ceiling) o d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_gA s mo ->
  PlainE0.GzEq.PDPaths.wpathP PlainE0.GzEq.PDNodes.PnG
    (fuzz_one_p (@GzEqStmt.pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf) (hzops o) gfuel d s)
    mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallE d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_gA s' mo'.
Proof. intros CE. exact (@PDSoundAll.simw_all CE gfuel). Qed.

(** The instance's tables, as EqLinkW takes them; the callee budgets are GzCalleeTabA's, the leaf budgets GzStkbA's
    [xsA], the credit numbers the table's (C = 1, K = 12, PHI0 = 0: GzAH/HarnessA's header). *)
Variable dx : GDS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z.DeflateState.deflate_state.
Variables (ds dw dp dh db : GDS -> gptr).
Variable dinv : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z.DeflateState.deflate_state -> Prop.
Variables (d_tin d_tout : GDS -> Z) (i_tin i_tout : ISof gptr -> Z).
Local Notation xs := GzAInst.GzStkbA.xsA.
Variable crphi : GDS -> Z.
Local Notation crC := 1%Z.
Local Notation crK := 12%Z.
Local Notation crPHI0 := 0%Z.
Local Notation cstack_of := GzAInst.GzCalleeTabA.cstackA.
Local Notation pc_of := GzStackA.gpcA.
Local Notation stack_of := (GzStackA.gstkA cstack_of xs).
Local Notation zrd := (GzZrdA.zrdA gaddr dx ds dw dp dh db dinv).
Local Notation zri := (IInstance.zriG asegs OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCALLOC
                         OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_dimgA.ZA_ZCFREE gaddr).
Local Notation w_dblocks := (GzZrdA.dblocksA ds dw dp dh db).
Local Notation w_iblocks := IInstance.iblocks.
Local Notation fk_of := fk_pcr.
Local Notation cr_of := cr_pcr.
Local Notation lv_of := GzFkA.lv_pd.
Local Notation hpot := (@GzPotA.cr_potw gptr GDS (ISof gptr) crC crK crphi).

(** Open at the instance, as EqLinkW names them. *)
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA popsE hops gfuel gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks w_iblocks genvA gframeA gclientA
    clA_live clA_frames cl_pushA RTA gnstepAW cr_of hpot cs.
Hypothesis GZCLOSE : gzclose_stmtAr popsE gfuel pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks
  w_iblocks genvA gframeA clA_live clA_frames rd_eof wr_ok RTA gnstepAW fk_of cr_of lv_of crC crK crphi crPHI0.
(** gzclose's charge within the handle's potential and the table's entry: GzAInstP/HarnessPotLawsA's
    [cr_close_A_table] at the table's two close facts (GzAH/HarnessA's [cr_pcr_rows]). *)
Lemma CR_CLOSE_A : forall f : option GstE, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.
Proof.
  destruct cr_pcr_rows as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & R16 & _ & _ & _ & NN).
  apply (GzAInstP.HarnessPotLawsA.cr_close_A_table crC crK crphi ltac:(lia) cr_of crPHI0);
    [apply NN | lia | apply NN | exact R16 | exact R15].
Qed.
(** The epilogue's tail at gnstepAW: GzAInstP/GzEpiTailA's [gA_epi_tailA_u_eq] at E0's records. *)
Lemma TAIL : epi_tailA popsE hops gaddr genvA gframeA clA_live clA_frames RTA gnstepAW cl_pushA.
Proof. exact (GzAInstP.GzEpiTailA.gA_epi_tailA_u_eq popsE (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) out). Qed.
(** The stack bounds at the table: GzAInst/GzStkbA's [gA_stkb_table]. *)
Lemma STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Proof. exact GzAInst.GzStkbA.gA_stkb_table. Qed.
(** gzopen_okAW's KEEP_MALLOC at the instance: malloc's paths keep the fd table and the file system. *)
Lemma KEEP_MALLOC_W : forall n s mo tr r mo', tpath gnstepAW (gmalloc popsE n s) mo tr r mo' ->
  GzA.GzContractsA.obsF mo mo'.
Proof. exact GzAT.GzKeepMallocA.keep_malloc_AW. Qed.

(** gzopen's credit row: its two mallocs fit cr_pcr's entry (GzAH/HarnessA's [cr_pcr_rows]). *)
Lemma CR_OPEN : 2 * mcost 1 <= cr_of FGzopen.
Proof. destruct cr_pcr_rows as (_ & R & _). exact R. Qed.

(** lseek's tree issues no open / unlinkat node. *)
Lemma noOU_lseek : forall fd off whence, noOUM (c_lseek popsE fd off whence).
Proof.
  intros fd off whence. unfold GzEqStmt.pops.
  apply noOUM_bind; [apply GzADrv.NoOUI.noOUM_g_sys_lseek | intros; apply noOUM_ret].
Qed.

(** GzAInst/GzLseekA's lseek at the may-fail relation. *)
Lemma lseek_cspecAW :
  GzA.GzLibContractsA.lseek_cspecA popsE gaddr genvA gframeA clA_live clA_frames RTA gnstepAW GzStackA.cpcA cstack_of.
Proof.
  pose proof (GzAInst.GzLseekA.gA_lseek_cspecA RTA rta_art_facts popsE (fun _ _ _ => eq_refl) GzStackA.cpcA cstack_of
                eq_refl) as H.
  unfold GzA.GzLibContractsA.lseek_cspecA, GzA.GzContractsA.call_contract_A in H |- *.
  intros O fd off whence HF HW HO. specialize (H O fd off whence HF HW HO).
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Σ PMc cf.
  specialize (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                s lo Σ PMc cf).
  repeat match goal with
         | |- ImplMA.implMA _ _ gnstepAW _ _ _ _ _ => fail 1
         | |- _ -> _ => let X := fresh "X" in intro X; specialize (H X)
         end.
  exact (GzAInstP.HarnessCloseAW.implMA_agree _ gnstepA gnstepAW _ GzADrv.NoOUR.gnstepA_AW_agree _ s _ _
           (noOU_lseek fd off whence s) H).
Qed.

(** A call contract whose action issues no open / unlinkat node moves from gnstepA to gnstepAW (HarnessCloseAW's
    [implMA_agree] under the contract's premises). *)
Lemma cc_agree : forall {A : Type} (pc stk : Z) (fk : nat) (cr : Z) (lv : nat) (O : list (gptr * Z))
    (act : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M GSt A) X K O' pre Bs R,
  noOUM act ->
  GzA.GzContractsA.call_contract_A gaddr genvA gframeA clA_live clA_frames RTA gnstepA pc stk fk cr lv O act X K O' pre
    Bs R ->
  GzA.GzContractsA.call_contract_A gaddr genvA gframeA clA_live clA_frames RTA gnstepAW pc stk fk cr lv O act X K O' pre
    Bs R.
Proof.
  intros A pc stk fk cr lv O act X K O' pre Bs R Hn H.
  unfold GzA.GzContractsA.call_contract_A in H |- *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Σ PMc cf.
  specialize (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                s lo Σ PMc cf).
  repeat match goal with
         | |- ImplMA.implMA _ _ gnstepAW _ _ _ _ _ => fail 1
         | |- _ -> _ => let Y := fresh "Y" in intro Y; specialize (H Y)
         end.
  exact (GzAInstP.HarnessCloseAW.implMA_agree _ gnstepA gnstepAW _ GzADrv.NoOUR.gnstepA_AW_agree _ s _ _ (Hn s) H).
Qed.

(** The read, write and close traps at gnstepAW, for the W transfer of CASES and GZCLOSE (their instance proofs at
    gnstepA: GzFileA/ReadEofA, GzAInst/GzWriteA, GzAInstP/GzCloseCA). *)
Lemma read_eof_specAW : forall rs,
  GzA.GzReadCallsA.read_eof_specA popsE rs gaddr genvA gframeA clA_live clA_frames RTA gnstepAW rd_eof.
Proof.
  intros rs. unfold GzA.GzReadCallsA.read_eof_specA. intros O fd Bf n H1 H2. apply cc_agree.
  - unfold GzEqStmt.pops. apply GzADrv.NoOUI.noOUM_g_sys_read.
  - exact (ReadEofA.read_eof_specA_ok RTA rta_art_facts GzA.I_rtaGz.rta_read_heap_any popsE (fun _ _ => eq_refl) rs O fd Bf n
             H1 H2).
Qed.

Lemma write_ok_specAW :
  GzAW.GzWriteCallsA.write_ok_specA popsE gaddr genvA gframeA clA_live clA_frames RTA gnstepAW GzStackA.cpcA cstack_of wr_ok.
Proof.
  unfold GzAW.GzWriteCallsA.write_ok_specA. intros O fd B bs H1 H2. apply cc_agree.
  - unfold GzEqStmt.pops. cbn [c_write gzops].
    repeat first [ apply noOUM_ret | apply GzADrv.NoOUI.noOUM_g_sys_write | apply noOUM_bind | intros ].
  - exact (GzAInst.GzWriteA.gA_write_ok_specA RTA GzA.I_rtaGz.rta_write_fileW GzA.I_rtaGz.rta_write_fileA_nc popsE (fun _ _ => eq_refl)
             GzStackA.cpcA cstack_of eq_refl O fd B bs H1 H2).
Qed.

Lemma close_rd_cspecAW :
  GzA.GzLibContractsA.close_rd_cspecA popsE gaddr genvA gframeA clA_live clA_frames RTA gnstepAW GzStackA.cpcA cstack_of
    rd_eof.
Proof.
  unfold GzA.GzLibContractsA.close_rd_cspecA. intros O fd H1. apply cc_agree.
  - unfold GzEqStmt.pops. apply GzADrv.NoOUI.noOUI_c_close.
  - refine (GzAInstP.GzCloseCA.gA_close_rd_cspecA RTA rta_art_facts _ _ _ _ _ _ _ _ _ _ _ GzStackA.cpcA cstack_of eq_refl _ rd_eof
              O fd H1).
    pose proof (GzAInst.GzCalleeTabA.cstackA_rt CClose). unfold RT_STACK in *. lia.
Qed.

Lemma close_wr_cspecAW :
  GzAW.GzWriteCallsA.close_wr_cspecA popsE gaddr genvA gframeA clA_live clA_frames RTA gnstepAW GzStackA.cpcA cstack_of
    wr_ok.
Proof.
  unfold GzAW.GzWriteCallsA.close_wr_cspecA. intros O fd H1. apply cc_agree.
  - unfold GzEqStmt.pops. apply GzADrv.NoOUI.noOUI_c_close.
  - refine (GzAInstP.GzCloseCA.gA_close_wr_cspecA RTA rta_art_facts _ _ _ _ _ _ _ _ _ _ _ GzStackA.cpcA cstack_of eq_refl _ wr_ok
              O fd H1).
    pose proof (GzAInst.GzCalleeTabA.cstackA_rt CClose). unfold RT_STACK in *. lia.
Qed.

(** gzopen at E0's instance: PGz_openA2's gzopen_okAW with its callees from the instance files. *)
Lemma gzopen_W : gzopen_stmtAW popsE pc_of stack_of gaddr zrd zri d_tin d_tout i_tin i_tout w_dblocks w_iblocks
  genvA gframeA gclientA clA_live clA_frames RTA gnstepAW fk_of cr_of lv_of.
Proof.
  apply (GzAS.PGz_openA2.gzopen_okAW popsE (fun _ _ _ _ => eq_refl) (fun _ _ => eq_refl) pc_of stack_of GzStackA.cpcA
           cstack_of).
  - (* Hcpc_f *) reflexivity.
  - (* Hcstk *) exact GzAInst.GzCalleeTabA.cstackA_nonneg.
  - (* Hstk_c *) intros cf. pose proof (GzStackA.leafA_cs cstack_of xs cf).
    unfold GzStackA.gstkA, GzStackA.sk_Gzopen, GzStackA.sk_Gz_open, GzStackA.frA, GzStackA.lmaxA in *.
    cbn [fold_right] in *. lia.
  - (* Hstk_rt *) pose proof (GzStackA.leafA_rt cstack_of xs).
    unfold GzStackA.gstkA, GzStackA.sk_Gzopen, GzStackA.sk_Gz_open, GzStackA.frA, GzStackA.lmaxA in *.
    cbn [fold_right] in *. lia.
  - (* Hlaws *) exact gA_env_laws.
  - (* Hclkeep *) exact gA_client_keep.
  - (* Hcl_errno *) intros c s sp. pose proof gA_cl_push_laws as (_ & _ & _ & _ & _ & _ & _ & _ & L). exact (L c s sp).
  - (* AF *) exact rta_art_facts.
  - (* Hnobs *) exact gAW_nstep_obs.
  - (* Hfree *) exact (GzAInst.GzCalleesA.gA_free_specA RTA rta_art_facts (rc_free RTA GzADrv.RcaEqW.RCA_eq) gnstepAW popsE
                         (fun _ => eq_refl) GzStackA.cpcA cstack_of eq_refl).
  - (* NB_FREE *) intros p s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (gfree popsE p) ltac:(apply NoBitsI.nouM_g_free) s mo).
  - (* Hcpc_s *) reflexivity.
  - (* Hcpc_sn *) reflexivity.
  - (* Hcpc_o *) reflexivity.
  - (* Hcpc_l *) reflexivity.
  - (* Hstrlen *) exact (GzAInst.GzCCalleesAF.gA_strlen_cspecAF RTA rta_art_facts (rc_strlen RTA GzADrv.RcaEqW.RCA_eq) gnstepAW
                           GzStackA.cpcA cstack_of eq_refl).
  - (* Hsnp *) eapply GzC3A.ISnBr.snprintf1_okAF.
    all: first [ exact rta_art_facts | exact GzA.I_rtaGz.rta_shw_g | exact GzA.ArtIsn.rta_live_shadow
               | exact GzA.ArtIsnSn.rta_sn_consts | exact gA_env_laws | exact gA_owned_nodup | exact gA_owned_align8
               | reflexivity | (cbn [GzAInst.GzCalleeTabA.cstackA]; unfold GzC3A.ISn.ISN_DEPTH, RT_STACK; lia) ].
  - (* Hopen *) unfold GzAS.PGz_openA1.open_cspecAW.
    exact (GzAInstP.GzOpenCW.gA_open_cspecAW RTA rta_art_facts GzA.I_rtaGz.rta_with_fs _ _ _ _ _ _ _ _ _ _ _ GzStackA.cpcA cstack_of
             eq_refl).
  - (* Hlseek *) exact lseek_cspecAW.
  - (* NB_LSEEK *) intros fd off wh s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (c_lseek popsE fd off wh)
             ltac:(unfold GzEqStmt.pops; apply nouM_bind; [apply NoBitsI.nouM_g_sys_lseek | intros; apply nouM_ret])
             s mo).
  - (* LIT *) unfold GzA.GzLibContractsA.ro_litA. split; [lia|]. split; [unfold SEGTOP_A; lia|].
    intros Σ m HA. pose proof (af_acc_lits RTA rta_art_facts Σ m HA) as L. rewrite Forall_forall in L.
    refine (L (_, _) _). unfold ACC_LITS. cbn [In]. repeat first [left; reflexivity | right].
  - (* Hcpc_m *) reflexivity.
  - (* Hcr2 *) exact CR_OPEN.
  - (* Hlv2 *) assert (E : GzFkA.lv_pd FGzopen = 2%nat) by reflexivity. rewrite E. lia.
  - (* Hmalloc *) exact (GzAInst.GzCalleesA.gA_malloc_specA RTA rta_art_facts (rc_malloc RTA GzADrv.RcaEqW.RCA_eq) GzA.ArtIsn.rta_live_shadow
                           gnstepAW popsE (fun _ => eq_refl) GzStackA.cpcA cstack_of eq_refl).
  - (* NB_MALLOC *) intros n s mo.
    exact (NoBitsH.nobits_of_nou gnstepAW (gmalloc popsE n) ltac:(apply NoBitsI.nouM_g_malloc) s mo).
  - (* KEEP_MALLOC *) exact KEEP_MALLOC_W.
  - (* Halign *) exact gA_owned_align.
  - (* AOFF_ALL *) intros Σ m p n HA HIN. pose proof (GzA.ArtIsn.rta_live_shadow Σ m p n HA HIN) as X.
    unfold F_achk.SHADOW_LO, F_achk.SHADOW_HI in X. lia.
  - (* Hclacc *) exact GzAInst.GzClAccA.gA_law_client_accF.
  - (* Hclframe *) exact gA_client_frame.
  - (* Hcl_ssp *) exact E0.l_ssp_E0.
  - (* Hclsp *) exact gA_client_sp.
  - (* L_csub *) exact gA_client_sub.
  - (* Hpc_go *) reflexivity.
Qed.

(** THE ROW at gzio's instance, GZOPEN filled. *)
Theorem gzio_asan_equiv_row_instW :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  exact (E0.gzio_asan_equiv_row_inst SIMW_ALL dx ds dw dp dh db dinv d_tin d_tout i_tin i_tout cstack_of xs
           crC crK crphi crPHI0 CASES GZCLOSE CR_CLOSE_A TAIL STKB gzopen_W).
Qed.

End W.
End E0InstW.
