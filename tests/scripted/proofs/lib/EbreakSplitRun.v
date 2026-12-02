(** What the refutations of the toy's split halts statements (Statements.v) share: each shape of the toy's
    ScriptedShapes.v is false of lps's ebreak image, at EVERY budget and exit set, so in particular at the ones the
    statements use.  The path walk and these refutations run at the scripted controls' own model.

    The pieces are lps's own ([Checks.BudgetPremise], [Checks.Omni]): the ebreak image's one instruction faults, so
    its run on lps's demo input is never refused memory and reaches an error.  The demo input has one argument, so
    it does not ask for counting mode ([demo_input_not_counting]). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase MemImageType StackLayout State Run RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import
  ExecutableSpecs Examples Omni AbortWitness BudgetPremise.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit HaltsAllowed.
From OSSVerify.Tests.toy.ebreak Require ScriptedShapes.
Import ListNotations.

Lemma ebreak_never_refused_demo : forall cfg lim,
  ~ run_scfg_budget_refused cfg ebreak_image lim demo_entry demo_proc_input.
Proof.
  intros cfg lim.
  change (source_within_budget_scfg cfg lim ebreak_image demo_entry demo_proc_input).
  apply source_within_budget_scfg_of_source_within_budget.
  apply ebreak_source_within_budget.
Qed.

Lemma demo_input_not_counting : ~ ScriptedShapes.counting_requested demo_proc_input.
Proof. unfold ScriptedShapes.counting_requested. cbn. intros []. Qed.

(** ** Halting outside counting mode *)

Theorem ebreak_refutes_halts_within_budget_not_counting : forall lim allowed,
  ~ ScriptedShapes.halts_within_budget_not_counting lim allowed ebreak_image.
Proof.
  intros lim S H.
  apply (must_exit_in_scfg_refuted_by_error forced_only_cfg S ebreak_image lim
           demo_entry demo_proc_input (ebreak_errors_cfg forced_only_cfg lim)).
  exact (H demo_entry demo_proc_input (demo_entry_valid_ebreak _ demo_input_valid)
           demo_input_valid demo_input_not_counting (ebreak_never_refused_demo forced_only_cfg lim)).
Qed.

(** ** Halting in counting mode

    The counting input: lps's demo input with a second argument, the one-byte name of a two-byte file in the
    working directory whose second byte is 128, so bit 15 of the little-endian config word (the counting bit) is
    set; and that file.  On it the ebreak run is the demo run's: lps's own argument, redone for this input. *)
Definition cnt_name : list byte := [Z_to_bv 8 102].
Definition cnt_file : list byte := [Z_to_bv 8 0; Z_to_bv 8 128].
Definition cnt_input : ProcInput :=
  mkProcInput [[]; cnt_name] [] [(cnt_name, cnt_file)] IEof demo_uid demo_gid demo_groups net_silent
              default_nofile (Z_to_bv 64 0) demo_hwcap false Sv48.
Definition cnt_entry : ExecEntry := demo_entry_of cnt_input.

Lemma cnt_input_valid : valid_input cnt_input.
Proof.
  unfold cnt_input, valid_input, valid_argv, valid_envp.
  cbn [mkProcInput in_argv in_envp in_fs].
  repeat split; cbn;
    try (unfold valid_nofile; apply Z.leb_le; vm_compute; reflexivity);
    try (unfold valid_sigmask; apply bv_eq; vm_compute; reflexivity);
    try (unfold valid_hwcap; left; reflexivity);
    try (unfold valid_launch; split;
         [ unfold valid_execfn, valid_path_name, default_execfn; left; split;
           [ cbn; lia
           | cbn; intros [Hz | []]; apply (f_equal bv_unsigned) in Hz;
             vm_compute in Hz; discriminate ]
         | unfold e2big_limit; apply Z.leb_le; vm_compute; reflexivity ]);
    try (unfold valid_execfn, valid_path_name, default_execfn; left; split;
         [ cbn; lia
         | cbn; intros [Hz | []]; apply (f_equal bv_unsigned) in Hz;
           vm_compute in Hz; discriminate ]);
    try (unfold e2big_limit; apply Z.leb_le; vm_compute; reflexivity);
    try lia; try reflexivity;
    (* the second argument has a byte, so "no NUL in it" is ruled out byte by byte, where the demo's one empty
       argument needs only [intros []] *)
    repeat first [ apply Forall_nil | apply Forall_cons | split
                 | cbn; lia | reflexivity
                 | (intros Hin; repeat (destruct Hin as [Hz | Hin];
                      [apply (f_equal bv_unsigned) in Hz; vm_compute in Hz; discriminate | ]);
                    destruct Hin)
                 | intros [] ].
  all: try valid_image_vm.
  all: try valid_urandom_default.
Qed.

Lemma cnt_input_counting : ScriptedShapes.counting_requested cnt_input.
Proof. unfold ScriptedShapes.counting_requested. vm_compute. reflexivity. Qed.

(** The same filename and two-byte header with bit 15 clear are in the other half. *)
Definition clear_input : ProcInput :=
  mkProcInput [[]; cnt_name] [] [(cnt_name, [Z_to_bv 8 0; Z_to_bv 8 127])] IEof
    demo_uid demo_gid demo_groups net_silent default_nofile (Z_to_bv 64 0) demo_hwcap false Sv48.

Lemma clear_input_not_counting : ~ ScriptedShapes.counting_requested clear_input.
Proof. vm_compute. discriminate. Qed.

Fail Definition clear_input_in_counting_half : ScriptedShapes.counting_requested clear_input := eq_refl.
Fail Definition cnt_input_in_noncounting_half : ~ ScriptedShapes.counting_requested cnt_input :=
  clear_input_not_counting.


(** The run on the counting input, in the words of lps's ebreak run on the demo input ([Checks.Omni]). *)
Open Scope bv_scope.

Abbreviation cnt_rsegs :=
  (run_segments ebreak_segments cnt_input (en_sp cnt_entry) (en_mmap_base cnt_entry)).

Definition cnt_ms : machine_state :=
  init_machine_state cnt_rsegs 0x100 demo_phdrs (en_sp cnt_entry)
    (en_mmap_base cnt_entry) (en_draw cnt_entry) cnt_input.

Definition cnt_model (lim : Z) : Model :=
  with_vdso (Vdso.vdso_run_init (ed_vdso (en_draw cnt_entry)))
    (init_model (segments_reserved cnt_rsegs) (en_brk cnt_entry)
       (en_mmap_base cnt_entry) (en_sp cnt_entry) lim cnt_input).

Lemma cnt_config : forall lim,
  init_config cnt_rsegs 0x100 demo_phdrs (en_sp cnt_entry)
    (en_brk cnt_entry) (en_mmap_base cnt_entry) (en_draw cnt_entry) lim cnt_input
  = mkCfg cnt_ms (cnt_model lim).
Proof. reflexivity. Qed.

Lemma cnt_faults : RiscvSemantics.step cnt_rsegs cnt_ms = MachineFault.
Proof. unfold cnt_ms, run_segments. vm_compute. reflexivity. Qed.

Lemma cnt_only : forall lim evs st,
  sstep cnt_rsegs (mkCfg cnt_ms (cnt_model lim)) evs st -> evs = [] /\ st = SError.
Proof. intros lim. apply sstep_fault_only; [reflexivity | reflexivity | exact cnt_faults]. Qed.

Lemma cnt_fault_is_not_budget_refused : forall lim,
  ~ budget_refused_at cnt_rsegs (mkCfg cnt_ms (cnt_model lim)).
Proof.
  intros lim (_ & [(_ & [(r & E & _) | (HU & _)]) | (x8 & Hx8 & _)]); cbn [cfg_ms cfg_model] in *.
  - pose proof (drop_step_accesses cnt_rsegs cnt_ms) as Hd.
    rewrite E, cnt_faults in Hd. discriminate Hd.
  - apply mi_account_step_unmodeled_inv in HU.
    pose proof (drop_step_accesses cnt_rsegs cnt_ms) as Hd.
    rewrite HU, cnt_faults in Hd. discriminate Hd.
  - assert (Hnone : ms_svc_pending cnt_ms = None) by (vm_compute; reflexivity).
    congruence.
Qed.

Lemma cnt_source_within_budget : forall lim,
  source_within_budget lim ebreak_image cnt_entry cnt_input.
Proof.
  intros lim. unfold source_within_budget, run_budget_refused, ebreak_image.
  rewrite (entry_eta cnt_entry). cbn beta iota zeta. rewrite cnt_config.
  intros (tr & c & Hstar & Hb).
  inversion Hstar as [c0 Heq | c1 evs c2 tr' c3 Hss Hstar']; subst.
  - exact (cnt_fault_is_not_budget_refused lim Hb).
  - destruct (cnt_only _ _ _ Hss) as (_ & Habs). discriminate Habs.
Qed.

Lemma cnt_never_refused : forall cfg lim,
  ~ run_scfg_budget_refused cfg ebreak_image lim cnt_entry cnt_input.
Proof.
  intros cfg lim.
  change (source_within_budget_scfg cfg lim ebreak_image cnt_entry cnt_input).
  apply source_within_budget_scfg_of_source_within_budget.
  apply cnt_source_within_budget.
Qed.

Lemma cnt_errors_cfg : forall cfg lim,
  bh_errors (run_scfg cfg ebreak_image lim cnt_entry cnt_input).
Proof.
  intros cfg lim. unfold run_scfg, ebreak_image.
  rewrite (entry_eta cnt_entry). cbn beta iota zeta delta [bh_errors].
  rewrite cnt_config.
  exists [], (mkCfg cnt_ms (cnt_model lim)), []. split; [apply star_cfg_refl |].
  apply sstep_cfg_instr_fault; [reflexivity | reflexivity |].
  no_lazy. rewrite cnt_faults. reflexivity.
Qed.

Theorem ebreak_refutes_halts_within_budget_counting : forall lim allowed,
  ~ ScriptedShapes.halts_within_budget_counting lim allowed ebreak_image.
Proof.
  intros lim S H.
  apply (must_exit_in_scfg_refuted_by_error forced_only_cfg S ebreak_image lim
           cnt_entry cnt_input (cnt_errors_cfg forced_only_cfg lim)).
  exact (H cnt_entry cnt_input (demo_entry_valid_ebreak _ cnt_input_valid)
           cnt_input_valid cnt_input_counting (cnt_never_refused forced_only_cfg lim)).
Qed.
