(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs I_iodefs X_xdefs L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
Local Instance sgz_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImagesB AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImagesB AsanInit AsanTablesB
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsBothClose AsanNodesStartX AsanNodesStartXBoth AsanSmearB AsanHeapSortB AsanStartupB
  StartupPlanBoth727 StartupHSBothLarge727 BothStartupCert.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import HandoffStart HandoffImage HandoffArgv HandoffCLX HandoffA
  RT_state RT_rep RT_init RT_init_mem HandoffRT HandoffLIB TopA_start.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import StartupGzCertB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Lemma asan_segtop : img_hi ASAN_B = SEGTOP_A.
Proof. reflexivity. Qed.
Lemma asan_shoff : shadow_off ASAN_B = SHB.
Proof. reflexivity. Qed.
Lemma asan_lim : AsanInit.LIMIT = VMLIMIT.
Proof. reflexivity. Qed.
Lemma asan_nresx : (n_resx ASAN_B <= 2)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma asan_resxb : resx_bytes ASAN_B <= 81920.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Lemma startup_shape_holes : holes_only startup_shape = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Section StartupGz.

  Hypothesis HS_OK : forall (b : bool) h ch, HS_both727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true.

  (** The name premise of STARTUP of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v. *)
  Let P (fs : Fs.Fs) : Prop := gzio_name_ok fs /\ gzio_name_canon fs.

  Variable T : list (list byte) -> Fs.Fs -> TSet.
  (** The run's trace set holds the empty trace on a named file system ([T_NIL] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v). *)
  Hypothesis T_NIL : forall argv fs, P fs -> T argv fs [].
  Hypothesis MAIN : forall (argv : list (list byte)) (fs : Fs.Fs) (c : config), valid_argv argv -> P fs ->
    START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T argv fs).

  Lemma topGz_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
      (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue)
      (nof sigm : word) (abt : bool) (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_brk ASEGS brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp argv envp -> valid_id uid -> valid_hwcap hw ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    P fs ->
    holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_B NX0 AsanInit.LIMIT (HS_both727 (rseq_z (kb_rseq kb)))
      (SINV0 APH Tgt_gzio_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
             nof sigm abt urnd kb efn sigdef)
      (argH0 sp rdraw argv envp kb efn) (fun _ _ fs' => t_or_nil (T argv fs')) fs.
  Proof using MAIN HS_OK.
    intros sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef
           Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw Hvl Hlau HP.
    intros h ch Hh E R FULL model HC.
    pose proof (HS_OK (kb_rseq kb) h ch Hh) as HT. unfold hs_all_ok in HT.
    apply andb_prop in HT as [HT HTL]. apply andb_prop in HT as [HT HTR]. apply andb_prop in HT as [Hpc HTS].
    apply Z.eqb_eq in Hpc. rewrite Hpc. cbv beta.
    pose proof HC as Hfs. apply APS.co_fs in Hfs. rewrite Hfs.
    pose proof (hs_hole_rt ASAN_B NX0 AsanInit.LIMIT fs APH Tgt_gzio_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs
                  stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve Hfit Hvl Hlau asan_in_hull
                  asan_hull_ok asan_segtop asan_shoff asan_lim asan_nresx asan_resxb E ch R FULL model HC HTS HTR LIB_A
                  (hs_lib ASAN_B NX0 AsanInit.LIMIT _ _ fs asan_in_hull asan_hull_ok
                     (argH0_high Tgt_gzio_fuzzer_both.M.init_pc sp rdraw argv envp Hsp Hva kb efn)
                     E ch R FULL model HC HTL)
                  (T argv fs) (fun c Hc => MAIN argv fs c Hva HP Hc)
                  (vdso_segments (recorded_kernel kb) sp mbase) (tail_ok_vdso (recorded_kernel kb) sp mbase)) as HR.
    apply (srz_conseq _ _ (T argv fs) _ HR).
    intros tr. exact (iff_sym (t_or_nil_eq _ (srealizes_nonempty _ _ _ HR) tr)).
  Qed.

  (** A/TopA_start's [asan_startup_lim] at gzio's certificate and [P]. *)
  Theorem startup_gz_P_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_both.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_both.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using HS_OK T_NIL MAIN.
    exact (asan_startup_lim IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert
             startup_shape_holes T P T_NIL topGz_holes).
  Qed.

End StartupGz.

(** [STARTUP] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v in the run-list form, at any limit at or above [AsanInit.LIMIT], for every [T] that
    holds the empty trace on a named file system. *)
Theorem startup_gz_lim : (forall (b : bool) h ch, HS_both727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true) ->
  forall T : list (list byte) -> Fs -> TSet,
  (forall argv fs, gzio_name_ok fs /\ gzio_name_canon fs -> T argv fs []) ->
  (forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
     gzio_name_ok fs /\ gzio_name_canon fs ->
     START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T argv fs)) ->
  forall lim, AsanInit.LIMIT <= lim ->
  forall en inp, valid_entry (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc
                                      Tgt_gzio_fuzzer_both.M.phdrs) en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp) ->
    srealizes (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
         Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
         lim inp)
      (T (in_argv inp) (in_fs inp)).
Proof.
  intros HSO T T_NIL MAIN lim Hlim en inp Hve Hvi HPi.
  exact (startup_gz_P_lim HSO T T_NIL MAIN lim Hlim en inp Hve (valid_input_either_of_valid_input _ Hvi) HPi).
Qed.

(** ... and at the equivalence row's target limit. *)
Theorem startup_gz_target : (forall (b : bool) h ch, HS_both727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true) ->
  forall T : list (list byte) -> Fs -> TSet,
  (forall argv fs, gzio_name_ok fs /\ gzio_name_canon fs -> T argv fs []) ->
  (forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
     gzio_name_ok fs /\ gzio_name_canon fs ->
     START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T argv fs)) ->
  forall en inp, valid_entry (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc
                                      Tgt_gzio_fuzzer_both.M.phdrs) en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp) ->
    srealizes (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
         Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
         SanitizerBudgets.lim_target inp)
      (T (in_argv inp) (in_fs inp)).
Proof.
  intros HSO T T_NIL MAIN. exact (startup_gz_lim HSO T T_NIL MAIN SanitizerBudgets.lim_target LIMIT_le_target).
Qed.
