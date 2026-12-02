(*               (          ): W5E/A5TopA.v from W5D/A5TopA.v, stage md5                                  *)
(** * W5E.A5TopA — A5 (      ,           ): the ASan round-trip TOP, composed.  NEW.
           's start-up top (W5A/A/StartupRtA5.startup_rtAH_target_tidc5) + A5's per-config main step
    (W5D/A5MainA.a5_main, the AsanRes picked per config from the start-up layout) give: the ASan binary's initial
    configuration realizes the union over tids of T inp t, from ONE premise [HTOP]: AsmTopRtJ r7's main_realizesJ at
    RT := RTBA AR for every AR, at the ceiling of the entry sp and the frame FR := FrmA.FRm at the image's initial
    model (r2: FrmA, split out of A4EHypA, word for word; module alias FRA).
    HTOP is what AsmTopRtJ proves once its Section hypotheses are discharged by their owners (A4E: A4EHypA).
    The header is StartupRtA5's: only StartupRtAI is Required for the start-up (it loads everything), then Import.
    r5 (RtbArA r3, the MALLC ceiling link): HTOP's record is RTBA at the entry sp's ceiling, the same ceiling a5_main
    already runs at (ceiling_of_sp (bv_unsigned (en_sp en))).
    r6 (RtbArA r4): HTOP quantifies the run's layout LAY as it does AR (a5_main picks LAY := lay Σ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prelim Canon Stdio.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtAI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtA5.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_iodefs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_xdefs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.
Local Instance a5t_fx : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.FPState := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.PropExec.fx0.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.SpinAlg.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AgentLib.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanAcctImages.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymExec3Sound.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AxSymRun3.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanCore.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlan.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanSound2.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanPlanImages.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanInit.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanTablesA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartup.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.AS.AsanStartupCert.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffKit.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffStart.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffImage.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffArgv.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffCLX.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_fs_defs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_init_mem.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffRT.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffLIB.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.TopA_start.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtACert.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.HandoffSTARTM.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtAM.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtAH.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtAI.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.StartupRtA5.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
(* r2 (              closure finding): the frame from W5D/FrmA, no longer from A4EHypA (HOLD, in no package) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.FrmA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5MainA.
Local Notation asegs := RtImageB.rtb_psegs.
(*         (lps 7706 run_segments): the main stage is lifted to the run's list (image ++ vDSO pair) by Lib/RzLiftJ, as
   W5E/AsmTopRtJ.main_realizes_run_atJ does; the image carries no vDSO text *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require RzLiftJ.
Lemma asegs_nve_a5 : forall a, vdso_entry_fn asegs a = None.
Proof. apply RzLiftJ.vdso_entry_fn_none. reflexivity. Qed.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
Module DMHt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.DrvMainA1.
Module RMSAt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RTBt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Module IJA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Module IMGt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.InvMainGlueA.
Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module FRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.FrmA.
Module A5M := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5MainA.

(** r3 (          s1 AF_DRV route (a);           s4 T_NIL := exists t valid):        's NEXT start-up top, as a
    named statement.  It is startup_rtAH_target_tidc5 with (i) T_NIL in the one-tid form and (ii) the driver's constant
    cells as one more hole fact (drv_consts (ms_mem ms):        's witness for route (a)).  Today's text gives neither,
    so [SU5D_stmt] is the start-up's named slot until        's re-cut; [a5_top] composes it with a5_main. *)
Definition SU5D_stmt : Prop := forall (T : ProcInput -> word -> TSet) (en : ExecEntry) (inp : ProcInput),
  (exists t, tid_ok t /\ T inp t []) ->
  valid_entry (mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs) en inp -> valid_input inp ->
  (*         (lps 7706): StartupRtA5.startup_rtAH_target_tidc5_cert's main premise, word for word: over the run's
     list at c', its premises at the image-ROM twin with_rom (seg_rom L) c' *)
  (forall (t : word) (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c' : config),
     ms_rom (cfg_ms c') = seg_rom (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en)) ->
     DMHt.STARTM RTA OUT_repA ERR_repA XENVA LIB_A (in_argv inp) Σ usp ap ms ->
     ASTA RTA Σ (fun _ => True) (eq ms) (with_rom (seg_rom Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments) c') ->
     m_fds (cfg_model c') = fds0 -> m_fs (cfg_model c') = in_fs inp ->
     alloc_top (m_vmmaps (cfg_model c')) = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))) ->
     mstrip (cfg_model c') = mstrip (TopLevel.mo0 Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments SanitizerBudgets.lim_target en inp) ->
     m_tid (cfg_model c') = Some t -> tid_ok t ->
     entry_counts (cfg_model c') -> vm_limit (m_vmmaps (cfg_model c')) = SanitizerBudgets.lim_target ->
     C5 Σ (ms_mem ms) -> drv_consts (ms_mem ms) ->
     realizes (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en)) c' (T inp t)) ->
  srealizes (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
    (fun tr => exists t, tid_ok t /\ T inp t tr).

Theorem a5_top : SU5D_stmt -> forall (T : ProcInput -> word -> TSet) (en : ExecEntry) (inp : ProcInput),
  (forall (AR : RMSAt.AsanRes) (LAY : layoutA) (inp' : ProcInput) (fs : Fs) (B : RTBt.rtsB) (usp ap : Z) (ms : machine_state)
          (c : config),
     valid_argv (in_argv inp') -> DMHt.STARTM (@RBA.RTBA (ceiling_of_sp (bv_unsigned (en_sp en))) AR LAY) OUT_repA ERR_repA XENVA LIB_A (in_argv inp') B usp ap ms ->
     IJA.GH (@RBA.RTBA (ceiling_of_sp (bv_unsigned (en_sp en))) AR LAY) B ms c ->
     m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs ->
     alloc_top (m_vmmaps (cfg_model c)) <= @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))) ->
     forall (t : word),
       FRA.FRm (segments_reserved Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments) (en_brk en) (en_mmap_base en)
               (en_sp en) SanitizerBudgets.lim_target c inp' /\ valid_input inp' ->
       m_tid (cfg_model c) = Some t -> realizes asegs c (T inp' t)) ->
  (exists t, tid_ok t /\ T inp t []) ->
  valid_entry (mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs) en inp -> valid_input inp ->
  srealizes (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
    (fun tr => exists t, tid_ok t /\ T inp t tr).
Proof.
  intros SU T en inp HTOP T_NIL Hve Hvi.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvi'.
  assert (VA : valid_argv (in_argv inp)) by (destruct Hvi' as (VA & _); exact VA).
  apply (SU T en inp T_NIL Hve Hvi).
  intros t Σ usp ap ms c' Hrom HM HA Hfd Hfs Htop Hst Htid Hok Hcnt Hlim HC5 HDRV.
  apply (RzLiftJ.realizes_run_at asegs inp (en_sp en) (en_mmap_base en) c' (T inp t) asegs_nve_a5 Hrom).
  destruct Hcnt as (He & Ht & Hl).
  refine (@A5M.a5_main (ceiling_of_sp (bv_unsigned (en_sp en))) OUT_repA ERR_repA XENVA LIB_A T
            (fun (c0 : config) (i0 : ProcInput) =>
               FRA.FRm (segments_reserved Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments) (en_brk en)
               (en_mmap_base en) (en_sp en) SanitizerBudgets.lim_target c0 i0 /\ valid_input i0)
            HTOP inp t Σ usp ap ms (RzLiftJ.setrom (seg_rom asegs) c') VA HM HA Hfd Hfs Htop _ Htid HC5 HDRV).
  cbv beta. split; [| exact Hvi].
  unfold FRA.FRm. split; [exact Hst|]. split; [unfold ENTRY_EAGER in He; exact He|].
  split; [rewrite <- IMGt.sum_sizes_gw; unfold ENTRY_TOTSZ in Ht; exact Ht|].
  split; [exact Hl|].
  split; [rewrite Hlim; reflexivity|].
  intros t' Ht'. rewrite Htid in Ht'. injection Ht' as <-. exact Hok.
Qed.

(** r4 (       's           , StartupRtA5         ,         PASS       ): SU5D_stmt IS r4's start-up top, by exact
    (       's rider R1 on         ), so the top needs SU5D no more *)
Lemma su5d_ok : SU5D_stmt.
Proof. exact startup_rtAH_target_tidc5. Qed.

Theorem a5_top_r4 : forall (T : ProcInput -> word -> TSet) (en : ExecEntry) (inp : ProcInput),
  (forall (AR : RMSAt.AsanRes) (LAY : layoutA) (inp' : ProcInput) (fs : Fs) (B : RTBt.rtsB) (usp ap : Z) (ms : machine_state)
          (c : config),
     valid_argv (in_argv inp') -> DMHt.STARTM (@RBA.RTBA (ceiling_of_sp (bv_unsigned (en_sp en))) AR LAY) OUT_repA ERR_repA XENVA LIB_A (in_argv inp') B usp ap ms ->
     IJA.GH (@RBA.RTBA (ceiling_of_sp (bv_unsigned (en_sp en))) AR LAY) B ms c ->
     m_fds (cfg_model c) = fds0 -> m_fs (cfg_model c) = fs ->
     alloc_top (m_vmmaps (cfg_model c)) <= @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))) ->
     forall (t : word),
       FRA.FRm (segments_reserved Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments) (en_brk en) (en_mmap_base en)
               (en_sp en) SanitizerBudgets.lim_target c inp' /\ valid_input inp' ->
       m_tid (cfg_model c) = Some t -> realizes asegs c (T inp' t)) ->
  (exists t, tid_ok t /\ T inp t []) ->
  valid_entry (mkImage Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs) en inp -> valid_input inp ->
  srealizes (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc Tgt_compress_roundtrip_full_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
    (fun tr => exists t, tid_ok t /\ T inp t tr).
Proof. exact (a5_top su5d_ok). Qed.
