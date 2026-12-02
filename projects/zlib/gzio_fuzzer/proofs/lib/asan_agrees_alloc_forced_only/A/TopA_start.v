(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start over the launch input ProcInput, the CONFIG_RSEQ flag and the m_channel_reader fact). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA_start.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 121 of its 163 lines of code are new or changed and 178 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/TopA_start.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Vdso Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
Local Instance topa_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import
  ShapeAlg SpinAlg AgentLib AsanAcct AsanAcctImages AxSymExec3 AxSymExec3Sound AxSymRun3
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanSound2 AsanPlanImages AsanInit AsanTablesA
  AsanNodesIface AsanNodesMmA AsanNodesMmB SumsAsanClose AsanNodesStartX AsanNodesStartXAsan AsanSmearA AsanHeapSortA AsanStartup.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => (holes_only a && holes_only b)%bool
  | SAlt2 a b => (holes_only a && holes_only b)%bool
  | _ => false
  end.

Lemma sd_holes_only : forall (HOLES : nat -> env -> Fs.Fs -> TSet) (D : TSet) (E : env) (fs : Fs.Fs) (T : TSet) (s : shape),
  (forall h, t_eq (HOLES h E fs) T) -> holes_only s = true -> t_eq (sd HOLES D E fs s) T.
Proof.
  intros HOLES D E fs T s HH. induction s as [| c | fd ps s' IH | a IHa b IHb | e mid a IHa b IHb | h | ];
    cbn [holes_only sd]; intros Hs; try discriminate.
  - apply andb_prop in Hs as [H1 H2]. intros tr. unfold t_alt2. rewrite (IHa H1 tr), (IHb H2 tr). tauto.
  - apply andb_prop in Hs as [H1 H2]. destruct (bv_unsigned (edenot E e) <=? mid); [exact (IHa H1) | exact (IHb H2)].
  - exact (HH h).
Qed.

(** The equivalence row's target budget holds the certificate's limit.  (No [LIMIT_le_source] as in projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v: AsanInit.LIMIT is
    source_alloc_limit, 16 GiB, above the source budget [lim_source], 2 GiB; the ASan image runs at the target
    budget only.) *)
Lemma LIMIT_le_target : AsanInit.LIMIT <= SanitizerBudgets.lim_target.
Proof. vm_compute. discriminate. Qed.

(** [T] with the empty trace added: what each hole is asked to realize. *)
Definition t_or_nil (T : TSet) : TSet := fun tr => tr = [] \/ T tr.

Lemma t_or_nil_eq : forall T : TSet, T [] -> t_eq (t_or_nil T) T.
Proof. intros T HT tr. unfold t_or_nil. split; [intros [->|H]; assumption | intros H; right; exact H]. Qed.

Section StartupGen.

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  (** The rseq constant: the holes' start states and the plan may depend on the run's rseq flag (0 / 1); the
      certificate is checked at both values, to one shape. *)
  Variable HS_asan : Z -> nat -> option acs.
  Variable startup_plan : Z -> plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert : forall b : bool,
    check ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_asan (rseq_z b)) KC0 BFUEL FUEL None
          (asan_a_init (rseq_z b)) (startup_plan (rseq_z b)) = COk startup_shape.
  Hypothesis Hshape : holes_only startup_shape = true.

  Variable T : list (list byte) -> Fs.Fs -> TSet.
  Variable P : Fs.Fs -> Prop.
  Hypothesis T_nil : forall argv fs, P fs -> T argv fs [].
  (** Each hole of the certificate realizes [T] over the run's list (the image's segments and the vDSO pair), at
      every launch input the boot reads. *)
  Hypothesis T_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
      (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue)
      (nof sigm : word) (abt : bool) (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_brk ASEGS brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp argv envp -> valid_id uid -> valid_hwcap hw ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    P fs ->
    holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_A NX0 AsanInit.LIMIT (HS_asan (rseq_z (kb_rseq kb)))
      (SINV0 APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
             nof sigm abt urnd kb efn sigdef)
      (argH0 sp rdraw argv envp kb efn) (fun _ _ fs' => t_or_nil (T argv fs')) fs.

  (** The boot at the launch input [AsanInit.inp], over the run's list, at any limit at or above the
      certificate's. *)
  Lemma asan_boot : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
      (fs : Fs.Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue)
      (nof sigm : word) (abt : bool) (urnd : InputStream) (lim : Z) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_brk ASEGS brk0 -> valid_mmap_base mbase -> valid_argv argv -> valid_envp envp ->
    entry_stack_fits sp argv envp -> valid_id uid -> valid_hwcap hw -> AsanInit.LIMIT <= lim ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    P fs ->
    srealizes (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase)
      (init_config (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase) Tgt_gzio_fuzzer_asan.M.init_pc APH
         sp brk0 mbase rdraw lim (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef))
      (T argv fs).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    intros sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim kb efn sigdef
           Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw Hlim Hlaunch Hlau HP.
    pose proof (TopLevel.vdso_nonexec (recorded_kernel kb) sp mbase) as VS_nx.
    assert (VS_res : segments_reserved (vdso_segments (recorded_kernel kb) sp mbase) = []).
    { exact (TopLevel.run_segments_reserved [] (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef)
               sp mbase). }
    pose proof asan_img_facts as IMG.
    rewrite (init_cfg_eq_run ASEGS ASAN_A APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw
               groups net eq_refl nof sigm abt urnd lim kb efn sigdef (vdso_segments (recorded_kernel kb) sp mbase) VS_res).
    pose proof (init_cs_ok ASEGS ASAN_A APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw
                  groups net IMG eq_refl Hsp Hbrk Hmb Hva Hve Hfit Huid nof sigm abt urnd lim Hlim kb efn sigdef Hlaunch Hlau)
      as HC.
    pose proof (argH0_high Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw argv envp Hsp Hva kb efn) as AH.
    pose proof (argH0_agree sp rdraw argv envp kb efn) as AA.
    pose proof (SINV0_frame APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                  nof sigm abt urnd kb efn sigdef) as SF.
    pose proof (SINV0_agree APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                  nof sigm abt urnd kb efn sigdef) as SA.
    pose proof (T_holes sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef
                  Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau HP) as HOLES_sound.
    pose proof asan_wx as AW. pose proof asan_in_hull as AIH. pose proof asan_hull_ok as AHO.
    pose proof asan_shadow_ok as ASO. pose proof asan_res_len as ARL. pose proof asan_res_hull as ARH.
    pose proof asan_hull_cover as AHC.
    apply (srz_conseq (ASEGS ++ vdso_segments (recorded_kernel kb) sp mbase) _
             (sd (fun (_ : nat) (_ : env) (fs' : Fs.Fs) => t_or_nil (T argv fs')) t_nil
                 (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) fs startup_shape)).
    2: { intros tr.
         pose proof (sd_holes_only (fun (_ : nat) (_ : env) (fs' : Fs.Fs) => t_or_nil (T argv fs')) t_nil
                       (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn) fs (t_or_nil (T argv fs))
                       startup_shape (fun h tr' => iff_refl _) Hshape tr) as Hsd.
         exact (iff_trans Hsd (t_or_nil_eq (T argv fs) (T_nil argv fs HP) tr)). }
    refine (check_sound ASEGS (vdso_segments (recorded_kernel kb) sp mbase) VS_nx IT0 IT0_ok ASAN_A NX0 AsanInit.LIMIT
              (rseq_z (kb_rseq kb)) (HS_asan (rseq_z (kb_rseq kb))) XN0 XE0 XB0
              AW AIH AHO ASO
              (SINV0 APH Tgt_gzio_fuzzer_asan.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                     nof sigm abt urnd kb efn sigdef)
              (argH0 sp rdraw argv envp kb efn) AH AA SF SA
              (fun (_ : nat) (_ : env) (fs' : Fs.Fs) => t_or_nil (T argv fs')) (fun _ _ _ _ _ => eq_refl)
              (fun _ _ fs' => or_introl eq_refl)
              fs KC0 _ _ _ _ _ _ _ _ _ _ _ _ HOLES_sound
              FUEL BFUEL None (startup_plan (rseq_z (kb_rseq kb))) (asan_a_init (rseq_z (kb_rseq kb))) startup_shape
              (startup_cert (kb_rseq kb)) _ _ _ _ t_nil HC I eq_refl).
    (* the twelve node obligations, each by its lemma; the image facts and the SINV0 / argH0 facts are in context *)
    all: first
      [ eapply AsanNodesMmB.node_sys_sound
      | eapply AsanNodesMmB.node_brk2_sound
      | eapply AsanNodesMmB.node_brk2s_sound
      | eapply node_mmap2_sound_OBL
      | eapply node_mmapin_sound_OBL
      | eapply node_mprotect2_sound_OBL
      | eapply AsanNodesMmB.node_exit_sound
      | eapply asan_node_x_sound_all
      | eapply node_join_sound
      | eapply XN0_sound
      | eapply XE0_sound
      | eapply XB0_sound ];
      solve [ eauto | intros ? ? Hs; exact Hs ].
  Qed.

  (** Every valid start, read as the launch input of [asan_boot], at any limit at or above the certificate's. *)
  Theorem asan_startup_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_asan.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    intros lim Hlim [sp brk0 mbase rdraw] inp Hve Hvi HP.
    pose proof Hvi as (Hva & Hvenv & _ & _ & _ & (Huid & _) & _ & _ & Hhw & Hsv & _ & Hlaunch & Hrdr & Hsigt & Hkern).
    rewrite (valid_entry_sv48 _ _ _ Hsv) in Hve. destruct Hve as (Hsp & Hbrk & Hmb & Hfit & Hlau).
    destruct inp as [argv envp ifs stdin uid gid groups net nof sigm hw abt vasz urnd tmp kern efn rdr sigdef sigt].
    cbn [in_argv in_envp in_fs in_image_fs in_tmp in_uid in_hwcap in_va_size in_channel_reader in_sigpipe_terminal
         in_kernel en_sp en_brk en_mmap_base en_draw] in *.
    subst vasz rdr sigt.
    rewrite Hkern in Hlaunch, Hlau |- *.
    unfold run_segments.
    exact (asan_boot sp rdraw brk0 mbase argv envp (fs_seed_tmp ifs tmp) stdin uid gid hw groups net nof sigm abt urnd lim
             kern efn sigdef Hsp Hbrk Hmb Hva Hvenv Hfit Huid Hhw Hlim Hlaunch Hlau HP).
  Qed.

  (** ... at the equivalence row's target limit. *)
  Theorem asan_startup_gen : forall en inp,
    valid_entry (mkImage ASEGS Tgt_gzio_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp -> P (in_fs inp) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_gzio_fuzzer_asan.M.init_pc APH
         (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
      (T (in_argv inp) (in_fs inp)).
  Proof using IT0_ok startup_cert Hshape T_nil T_holes.
    exact (asan_startup_lim SanitizerBudgets.lim_target LIMIT_le_target).
  Qed.

End StartupGen.
