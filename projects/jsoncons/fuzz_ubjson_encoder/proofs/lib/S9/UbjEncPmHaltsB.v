(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the SIGPIPE disposition as a launch variable; the new launch (process input, auxv, group id, exec file name); the read-only-backing form of the system-call steps; the run over the run's segments; the channel-reader premise of writev; the BMode context; imports. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import NArith ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.StoreOk S8.AsanAcct S8.HeapIface S8.HeapIfaceA S9.IcptIfaceAB0 S8.LibIface S8.LibIfaceAB S8.LibIfaceAE S8.L5Defs S8.L5Core S9.L5DefsAB0 S8.HeapIfaceAEx S8.HeapIfaceAExI S8.HeapIfaceAEr S8.HandoffBridgeK S8.ArtRuns S8.ArtBridge S9.EbrInv S9.EbrFsInv S9.EbrIfaceInst S9.EbrIfaceLayoutPM S9.EbrIfaceMcmp S9.EbrFam S9.EbrFamTop S9.ErbMainPhaseA S9.ErbInstA S9.ErbInstAX S9.ErbDiagArms S9.ErbUsageArm S9.ErbDrvMain S9.Eb0Drv_defs S9.Eb0DrvLibL S9.Eb0DrvLibInit S9.Eb0DrvG S9.Eb0ExitCells.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmStatics S8.PmStaticsA S8.PmSpecs S9.PmSpecsA S9.PeSpecsAb S8.PeSpecsAmc.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayout PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S9.PeCSinkA S9.PeCSpecsA S9.PeCSpecsAb S8.PeCStaticsA S9.PeTopAL S9.PeTopALChkB S9.PeCTopB S9.PeCTopAsmB S9.PeBLayFacts S9.PeBExitCells S9.UbjEncPmAsanLibB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.BMode S8.ShapeAlg S8.SpinAlg S8.Spec S8.BigintSpec S8.KillFree S8.HaltsKit S8.UbjEncShapes S9.FrmInitB S8.AsanInitK S9.Eb0DefsK.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require S8.SRomStable.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition cfg0 : SpuriousCfg := mkSpuriousCfg false true true true true true.
#[local] Instance ScfgP_cfg0 : ScfgP := {| SCFG := cfg0 |}.
Import PEBLF.
Module EB := AsanUbsan.M.

Lemma LIMIT_is_lim_source : AsanInitK.LIMIT = ShippedBudgets.lim_source.
Proof. reflexivity. Qed.

Lemma fork_mode_on : bm_on = true.
Proof. reflexivity. Qed.

Definition P_SB : PESKA.sink_policyA := UbjEncPmAsanLibB.P_SB art_L.
Lemma tk_SB : PECASMB.tk P_SB = 1304.
Proof. exact (proj1 (P_SB_credit art_L art_C art_pma_layout)). Qed.
Lemma tb_SB : PECASMB.tb P_SB = 107447582717.
Proof. exact (proj2 (P_SB_credit art_L art_C art_pma_layout)). Qed.

Lemma eb0_inst : inst_ok_stmt cfg0 art_L art_C BUDGET0.           Proof. exact (as0_inst_ok cfg0 BUDGET0 eq_refl). Qed.
Lemma eb0_free_null : free_null_stmt cfg0 art_L BUDGET0.           Proof. exact (as0_free_null cfg0 BUDGET0). Qed.
Lemma eb0_h4e : h4e_stmt BUDGET0.                                  Proof. exact (as0_h4e BUDGET0). Qed.
Lemma eb0_icpt : icpt_ok_stmt cfg0 art_L art_IL BUDGET0.           Proof. exact (as0_icpt_ok cfg0 art_IL BUDGET0 art_IL_ok). Qed.
Lemma eb0_ext : ext_ok_stmt cfg0 art_L PMB.EXT BUDGET0.            Proof. exact (as0_ext_ok_pma cfg0 BUDGET0 eq_refl). Qed.
Lemma eb0_gap : gap_ok_stmt BUDGET0.                               Proof. exact (as0_gap_ok BUDGET0). Qed.
Lemma eb0_dla : dla_ok_stmt cfg0 art_L art_C art_IL.               Proof. exact (as0_dla_ok cfg0 art_IL art_IL_ok). Qed.
Lemma eb0_consts : drv_consts_stmt art_L art_C art_IL.             Proof. exact (as0_drv_consts art_IL art_IL_ok). Qed.
Lemma eb0_usage : usage_stmt cfg0.
Proof. exact (as0_usage_closed cfg0 art_L art_C art_IL BUDGET0 BUDGET0_lo40 BUDGET0_hi eb0_inst eb0_free_null eb0_h4e eb0_icpt eb0_dla eb0_consts). Qed.

Lemma eb0_fam : forall MAPS0 RESV0 NOACC0 BASE rn,
    bridge_static AsanUbsan.M.loaded_segments MAPS0 RESV0 NOACC0 (art_RES rn) (rn_HI rn) BUDGET0 EbrInv.LENMAX EbrInv.KMAX ->
    art_run_ok rn -> rn_tp rn = 0x67a180 -> rn_key rn = 0 -> rn_tsd rn = 0x69b638 -> rn_loff rn = 0x10 ->
    @PECASMB.fam_ok ScfgP_cfg0 art_L art_C art_IL art_LR (rn_ar rn) (fun D => art_iface art_fsg MAPS0 RESV0 NOACC0 BASE BUDGET0 art_fsinv (art_rn_k rn D)).
Proof.
  intros MAPS0 RESV0 NOACC0 BASE rn STATIC ROK Htp Hkey0 Htsd Hloff.
  exact (art_fam_top MAPS0 RESV0 NOACC0 BASE BUDGET0 rn cfg0 art_IL eq_refl asegs_wx STATIC Htp Hkey0 Htsd Hloff art_IL_ok).
Qed.

Lemma eb0_lay : drv_lib_layoutA (PECASMB.LayA art_L P_SB) art_L.
Proof. unfold PECASMB.LayA. apply PECTB.lib_layout; [rewrite tk_SB| rewrite tb_SB]; lia. Qed.
Lemma eb0_cells : drv_lib_cellsA (PECASMB.LayA art_L P_SB).
Proof. unfold PECASMB.LayA. apply PECTB.lib_cells; [rewrite tk_SB| rewrite tb_SB]; lia. Qed.
Lemma eb0_budget : drv_budgetA art_L (PECASMB.LayA art_L P_SB).
Proof.
  intros n Hn. unfold credA, CAPk, adebit. unfold PECASMB.LayA. rewrite PECTB.LayA_credit, tk_SB, tb_SB.
  destruct (PMB.ly_cost art_L art_C art_pma_layout) as (HK & HL & HO). rewrite HK, HL, HO. cbn [fst snd]. lia.
Qed.

Lemma eb0_lsxfa : forall (ar : asan_run) (g : PMST.st) (M : word -> option byte),
  LibIface.ls_ok ((fun _ : asan_run => PECASMB.TopLSA) ar) g M -> exists ax : axv, atexit_cellsA M ax.
Proof. intros ar g M H. exact (PEBXC.lsx_atexit g M H). Qed.

#[local] Notation PTrue := (fun _ : list byte => True).
Lemma eb0_drv : drv_main_stmt cfg0 art_L art_C art_IL (PECASMB.LayA art_L P_SB) (fun _ => PECASMB.TopLSA) PTrue PTrue.
Proof. exact (as0_drv_main_closed cfg0 art_L art_C art_IL (PECASMB.LayA art_L P_SB) _ PTrue PTrue eb0_lay eb0_cells eb0_budget). Qed.

Lemma LIBBh : lib_ok_stmtFX (@PECASMB.fam_ok ScfgP_cfg0 art_L art_C art_IL art_LR) art_L (PECASMB.LayA art_L P_SB) PECASMB.TopLSA PTrue PTrue.
Proof. exact (lib_okFX_SB art_L art_C art_IL art_LR art_pma_layout art_IL_ok EbrIfaceMcmp.art_mcmp_cells). Qed.

Theorem eb0_run_on : forall sp brk0 mbase (rdraw : EntryDraw) (argv envp : list (list byte)) (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word)
                         (net : NetQueue) (nofile sigmask : word) (abrt : bool) (ur : InputStream) (kb : KernelBuild) (execfn : list byte) (sdf : bool),
  valid_sp sp -> valid_brk EB.loaded_segments brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp argv envp ->
  entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) (AsanInitK.inp argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf) ->
  valid_launch (AsanInitK.inp argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf) ->
  valid_id uid -> valid_hwcap hw -> valid_fs fs ->
  srealizes EB.loaded_segments cfg0 (init_config EB.loaded_segments EB.init_pc EB.phdrs sp brk0 mbase rdraw AsanInitK.LIMIT
                                         (AsanInitK.inp argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf))
            (spec argv fs).
Proof.
  intros sp brk0 mbase rdraw argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf
         Hsp Hbrk Hmb Hva Hve Hfit Hlau Hvl Huid Hhw Hvfs.
  assert (HPO : ue_reach_ok PTrue (AsanInitK.inp argv envp fs stdin uid gid hw groups net nofile sigmask abrt ur kb execfn sdf))
    by (intros a0s path fdata _ _ _ _ _ _; exact I).
  (* the main phase's section binds the CONFIG_RSEQ flag [r] and ties it by [HRZ]; the run's own flag discharges it *)
  eapply (as0_realizes_spec_run cfg0 eq_refl eq_refl art_L art_C art_IL (PECASMB.LayA art_L P_SB) (fun _ => PECASMB.TopLSA) PMB.EXT BUDGET0 BUDGET0_lo40 BUDGET0_hi
            eb0_inst eb0_free_null eb0_h4e eb0_icpt eb0_ext eb0_gap PTrue PTrue
            (@PECASMB.fam_ok ScfgP_cfg0 art_L art_C art_IL art_LR) LIBBh eb0_fam eb0_dla eb0_consts eb0_drv eb0_usage eb0_lsxfa);
    first [eassumption | reflexivity].
Qed.

Theorem ue_halts_both :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source codes02 (mkImage EB.loaded_segments EB.init_pc EB.phdrs).
Proof.
  intros [sp brk mb rnd] inp Hen Hvalid Hsw.
  (* LPS 727298f3: [valid_entry]'s fifth conjunct is the launch; the input facts are read through the
     model's named accessors, never by position *)
  pose proof (valid_input_va_size _ Hvalid) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb [Hfit Hlau]]]].
  pose proof (valid_input_argv _ Hvalid) as Hargv. pose proof (valid_input_envp _ Hvalid) as Henvp.
  pose proof (valid_input_fs _ Hvalid) as Hfs. pose proof (valid_input_creds _ Hvalid) as Hcreds.
  pose proof (valid_input_hwcap _ Hvalid) as Hhw. pose proof (valid_input_launch _ Hvalid) as Hvl.
  pose proof (valid_input_channel_reader _ Hvalid) as Hrd. pose proof (valid_input_sigpipe_terminal _ Hvalid) as Hspt.
  pose proof (valid_input_recorded_kernel _ Hvalid) as Hker. clear Hvalid.
  destruct inp as [argv envp fs0 stdin0 uid gid groups net nofile sigmask hw abt va ur tmp kb exfn chrd spd spt].
  cbn [in_argv in_envp in_uid in_hwcap in_va_size in_fs in_image_fs in_tmp in_kernel
       in_channel_reader in_sigpipe_default in_sigpipe_terminal] in *.
  subst va chrd spt.
  destruct Hcreds as [Hu _]. cbn [in_uid] in Hu.
  (* the kernel of record is the sixteenth field [AsanInitK.inp] writes; the SIGPIPE disposition [spd]
     is free and is the launch's [sdf] *)
  rewrite Hker in Hlau, Hvl, Hsw |- *.
  pose proof (eb0_run_on sp brk mb rnd argv envp (fs_seed_tmp fs0 tmp) stdin0 uid gid hw groups net nofile sigmask abt ur kb exfn spd
                Hsp Hbrk Hmb Hargv Henvp Hfit Hlau Hvl Hu Hhw Hfs) as RUN.
  set (inp' := AsanInitK.inp argv envp (fs_seed_tmp fs0 tmp) stdin0 uid gid hw groups net nofile sigmask abt ur kb exfn spd) in *.
  (* the run reads the binary's segments with the run's vDSO appended ([Run.run_segments]) *)
  pose proof (SRomStable.srun_init cfg0 EB.loaded_segments inp' sp mb _ _ _ _ _ _ eq_refl RUN) as RUNr.
  pose proof (top_of_guarded (bmK := bm_on_inst) _ _ _ _ _ _ _ _ _ _ _ (SRomStable.frm_safe_run_segments _ inp' sp mb frm_safe_Mb0) RUNr) as RUN0.
  change (must_exit_in_scfg forced_only_cfg codes02 (mkImage EB.loaded_segments EB.init_pc EB.phdrs) AsanInitK.LIMIT (mkEntry sp brk mb rnd) inp').
  change (~ run_scfg_budget_refused forced_only_cfg (mkImage EB.loaded_segments EB.init_pc EB.phdrs) AsanInitK.LIMIT (mkEntry sp brk mb rnd) inp') in Hsw.
  eapply (srealizes_init_must_exit (bmK := bm_on_inst) eq_refl cfg0).
  - exact RUN0.
  - apply exit_codes_in_spec.
  - apply kill_free_spec.
  - exact Hsw.
Qed.
