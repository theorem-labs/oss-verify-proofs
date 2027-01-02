(* SPDX-License-Identifier: MIT *)
(** * GzUE.EqLinkU — the gzio UBSan equivalence row (UE) from E0's row at both images

    The row: [strong_universal_error_free_T_scfg_budgets] at [alloc_forced_cfg] and ShippedBudgets, the plain image
    (the patched build, Src_zlib_gzio_fuzzer_repro) as source and the patched UBSan image (Tgt_gzio_fuzzer_ubsan)
    as target.  Both halves are GzEq/GzEqStmt's [CANON_ROW] at GzEq/PDInst's instance (GzModels' deflate side,
    GzLB/LBStub's inflate stub, the plain top's vsnprintf and fuel):
    - the plain half: PDInst's [canon_row_inst] at the shipped source limit (GzLB/LBRow's [lim_shipped_ok]);
    - the UBSan half: GzUE/PDCanonRowU's [canon_row_u] at the shipped target limit, with PDInst's RUN_LS_ALL and
      NOEXIT_ALL, GzM/MTopMF's [gz_prog_p_model_ok_mf] at [usegs] / [ustage] for H_SAFE, and the UBSan code's
      refinement of the tree [H_IMPL_U] as a premise: U10's GzUD/UImplGzClosed.impl_gz_closed at PDInst's
      instance, from GzUD/UTop's [fuzz_one_gz_ok_u] and the U instance's obligations (the U halts row's).
    Premises left: [H_IMPL_U] and E0's SOUND [SIMW_ALL].  (No premise on temp files: with harness patch
    05 a refused mkstemp returns 0 at once, so no call meets a temp file that holds bytes.)  No W twin is needed: the
    U side is plain-kind. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image Stage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzOblAll GzOblC GzOblC11 GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs ImplGzClosed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzMW Require Import MWRowsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBDrv LBStub LBTop LBRow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MApiS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MHarnessMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MDriverMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MTopMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MNoExit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzEqStmt PDW PDNodes PDPaths PDCanonRow PDInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUE Require Import PDCanonRowU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Local Notation VS := (gvs_of F_fpglue.FPP_gz).
Local Notation UPC := Tgt_gzio_fuzzer_ubsan.M.init_pc.
Local Notation UPH := Tgt_gzio_fuzzer_ubsan.M.phdrs.
Local Notation popsC CE := (@pops CE ISs i_init2_s i_inflate_s i_reset_s i_end_s VS).
Local Notation rcallR := (ref_call ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel).
Local Notation canonE := (canon ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel).
Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation UIMG :=
  (mkImage Tgt_gzio_fuzzer_ubsan.M.loaded_segments Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs).

(** [CANON_ROW]'s body for an image at a limit, the canonical set [Tc] a parameter. *)
Definition canon_row_of_u (Tc : list (list Z) -> Fs -> list event -> Prop) (O : Image) (lim : Z) : Prop :=
  forall en inp, valid_entry O en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) -> gzio_name_canon (in_fs inp) ->
    (forall tr, bh_traces (run_scfg alloc_forced_cfg O lim en inp) tr <-> Tc (argv_Z (in_argv inp)) (in_fs inp) tr)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg O lim en inp).

(** The row from the two images' canonical rows and the name premises of every valid input (at
    ShippedBudgets and the UBSan image). *)
Theorem equiv_row_of_canon_u : forall Tc : list (list Z) -> Fs -> list event -> Prop,
  canon_row_of_u Tc PIMG ShippedBudgets.lim_source ->
  canon_row_of_u Tc UIMG ShippedBudgets.lim_target ->
  (forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp)) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    PIMG UIMG.
Proof.
  intros Tc HP HU HN enS enT inp HeS HeT Hi _.
  destruct (HN inp Hi) as [N1 N2].
  destruct (HP enS inp HeS Hi N1 N2) as [EP NP]. destruct (HU enT inp HeT Hi N1 N2) as [EU NU].
  split; [exact NP|]. split; [exact NU|].
  intros tr. rewrite (EP tr), (EU tr). reflexivity.
Qed.

(** The target limit leaves the live budget's room. *)
Lemma lim_target_ok : KLIM + SMALLREQ <= ShippedBudgets.lim_target.
Proof. vm_compute. discriminate. Qed.

Section InstU.
Variable lim : Z.
Hypothesis HLIM : KLIM + SMALLREQ <= lim.
(** SOUND at the instance: PDCanonRow's SIMW_ALL (PDInst's). *)
Hypothesis SIMW_ALL : forall (CE : Ceiling) out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
  wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gz_fuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.
(** H_IMPL at the UBSan image: the UBSan code refines the plain instance's tree (the U halts row's impl). *)
Hypothesis H_IMPL_U : forall en inp, row_pre_u UPC UPH en inp ->
  impl usegs (at_node usegs) (tree_of_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp).

(** H_SAFE at the UBSan image: GzM/MTopMF at the instance, at [usegs] / [ustage] (PDInst's [h_safe]). *)
Lemma h_safe_u : forall en inp, row_pre_u UPC UPH en inp ->
  leaves_unreachable_m nstep (tree_of_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
    (mo0 usegs lim en inp)
  /\ tsafe nstep nsafe (tree_of_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel lim en inp)
       (mo0 usegs lim en inp).
Proof.
  intros en inp (Hve & Hvi & HN1 & HN2).
  pose proof (valid_input_va_size _ Hvi) as HSv.
  exact (@gz_prog_p_model_ok_mf (ceiling_of_sp (bv_unsigned (en_sp en))) GDS GIS MIsInvInstL.gm_isinv gm_dblocks gm_iblocks
           (hd_dsinv mi_dsinv mi_dlive mi_dbud) (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105)
           gm_strerror VS (@gm_d_init2 (ceiling_of_sp (bv_unsigned (en_sp en)))) gm_d_deflate gm_d_reset gm_d_params
           (@gm_d_end (ceiling_of_sp (bv_unsigned (en_sp en)))) (@gm_i_init2 (ceiling_of_sp (bv_unsigned (en_sp en))))
           gm_i_inflate gm_i_reset (@gm_i_end (ceiling_of_sp (bv_unsigned (en_sp en)))) gz_fuel emit_out ustage
           (@gm_api_rows (ceiling_of_sp (bv_unsigned (en_sp en))) VS gz_fuel gz_fuel_ok) GzPf80.pf80_gvs
           emit_out_ok_mspec 138 (105 * KMAX + 114) gm_ob0 gm_wc ltac:(unfold KMAX; lia) gm_cap
           usegs UPC UPH lim en inp usegs_ok Hve (valid_input_either_of_valid_input _ Hvi) (conj HN1 HN2)
           (run_ceiling_eq_u UPC UPH en inp HSv Hve)).
Qed.

(** E0'S ROW AT THE UBSAN IMAGE: GzEqStmt's CANON_ROW at [usegs], at PDInst's instance. *)
Theorem canon_row_inst_u : CANON_ROW ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel usegs UPC UPH lim.
Proof.
  exact (canon_row_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel UPC UPH lim H_IMPL_U h_safe_u HLIM
           run_ls_all_inst SIMW_ALL noexit_all_inst).
Qed.

End InstU.

(** THE UE ROW at gzio's instance, from E0's SOUND and the UBSan code's refinement of the tree. *)
Theorem gzio_ubsan_equiv_row_inst :
  (forall (CE : Ceiling) out d s mo w tr r s' mo' w',
     Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
     wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gz_fuel d s) mo w tr (Ok (r, s')) mo' w' ->
     tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
     /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo') ->
  (forall en inp, row_pre_u UPC UPH en inp ->
     impl usegs (at_node usegs)
       (tree_of_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel ShippedBudgets.lim_target en inp)
       (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp)) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    PIMG UIMG.
Proof.
  intros SIMW_ALL H_IMPL_U.
  exact (equiv_row_of_canon_u canonE
           (canon_row_inst ShippedBudgets.lim_source lim_shipped_ok SIMW_ALL)
           (canon_row_inst_u ShippedBudgets.lim_target lim_target_ok SIMW_ALL H_IMPL_U)
           GzNameOk.name_ok).
Qed.
