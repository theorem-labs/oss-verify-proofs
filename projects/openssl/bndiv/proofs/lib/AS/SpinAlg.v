(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (a node's new sys_rob premise, via RomBase; write's new `access_okb` premise; munmap's error arm in node_munmap and srz_munmap; the place_declined_b premise of mmap; spin_shape lemmas over the run's segment list `run_segments`). *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.openssl.bndiv.lib Require Import
  VCommon.SimInv AS.ExitSim AS.CatSim AS.MmapSim AS.ShapeAlg AS.DivergeSim AS.LazyFrame AS.SymTac.
From OSSVerify.Proofs.openssl.bndiv.lib.VCommon.Cfg Require RomBase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithSegs.
Variable segs : list Segment.

(* [comment removed for export] *)

Inductive srealizes : config -> TSet -> Prop :=
| srz_node : forall c (I : Type) (evs : I -> list event) (nx : I -> config)
                    (T : I -> TSet) (i0 : I),
    node_ok segs c I evs nx ->
    (forall i, srealizes (nx i) (T i)) ->
    srealizes c (t_alt (fun i => t_emit (evs i) (T i)))
| srz_halt : forall c,
    m_halted (cfg_model c) <> None ->
    srealizes c t_nil
| srz_spin : forall c,
    to_spin segs (cfg_ms c) (cfg_model c) ->
    m_halted (cfg_model c) = None ->
    srealizes c t_nil
| srz_conseq : forall c T T',
    srealizes c T -> t_eq T T' -> srealizes c T'.

(* [comment removed for export] *)
Lemma srealizes_of_realizes : forall c T,
  realizes segs c T -> srealizes c T.
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hrob Hcont IH | c Hh | c T T' H IH Heq].
  - exact (srz_node c I evs nx T i0 Hnode IH).
  - exact (srz_halt c Hh).
  - exact (srz_conseq c T T' IH Heq).
Qed.

(* [comment removed for export] *)
Lemma srz_spinning : forall c, spinning segs c -> srealizes c t_nil.
Proof. intros c [Hspin Hh]. exact (srz_spin c Hspin Hh). Qed.

(* [comment removed for export] *)

Lemma srealizes_nonempty : forall c T, srealizes c T -> T [].
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq].
  - exists i0. left. apply is_prefix_nil.
  - reflexivity.
  - reflexivity.
  - apply Heq. exact IH.
Qed.

Lemma srealizes_pclosed : forall c T, srealizes c T ->
  forall tr tr', T tr -> is_prefix tr' tr -> T tr'.
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq];
    intros tr tr' HT Hp.
  - destruct HT as [i [Hpre | (tr0 & -> & HT0)]]; exists i.
    + left. eapply is_prefix_trans; eauto.
    + apply is_prefix_app_split in Hp as [Hp | (tr0' & -> & Hp)].
      * left. exact Hp.
      * right. exists tr0'. split; [reflexivity | eapply IH; eauto].
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - apply Heq. eapply IH; [apply Heq; exact HT | exact Hp].
Qed.

(* [comment removed for export] *)

Lemma srealizes_star_only : forall c T, srealizes c T ->
  forall tr c', star_cfg segs ncfg c tr c' -> T tr.
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq];
    intros tr c' Hstar.
  - inversion Hstar as [|c1 e c2 tr2 c3 Hss Hstar2]; subst.
    + exists i0. left. apply is_prefix_nil.
    + destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c2) Hss) as (i & -> & Heq2).
      inversion Heq2; subst c2.
      exists i. right. exists tr2.
      split; [reflexivity | eapply IH; exact Hstar2].
  - destruct (star_cfg_halted_nil segs ncfg c tr c' Hh Hstar) as [-> _]. reflexivity.
  - destruct c as [ms model]; cbn in Hspin, Hh.
    exact (spin_star_nil segs ms model tr c' Hspin Hh (star_cfg_sub segs ncfg _ _ _ Hstar)).
  - apply Heq. eapply IH; exact Hstar.
Qed.

(* [comment removed for export] *)

Lemma srealizes_admits : forall c T, srealizes c T ->
  forall tr, T tr -> obs_trace_cfg segs ncfg c tr.
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq];
    intros tr HT.
  - destruct Hnode as [Hcomp _].
    destruct HT as [i [Hpre | (tr0 & -> & HT0)]].
    + exists (evs i), (nx i). split; [apply star_cfg_one; apply Hcomp | exact Hpre].
    + destruct (IH i tr0 HT0) as (tr'' & c'' & Hstar & Hp).
      exists (evs i ++ tr''), c''.
      split; [eapply star_cfg_step; [apply Hcomp | exact Hstar]
             | apply is_prefix_app_mono; exact Hp].
  - unfold t_nil in HT; subst tr. apply obs_trace_cfg_nil.
  - unfold t_nil in HT; subst tr. apply obs_trace_cfg_nil.
  - apply IH. apply Heq. exact HT.
Qed.

(* [comment removed for export] *)
Theorem srealizes_obs_iff : forall c T, srealizes c T ->
  forall tr, obs_trace_cfg segs ncfg c tr <-> T tr.
Proof.
  intros c T H tr. split.
  - intros (tr' & c' & Hstar & Hp).
    eapply srealizes_pclosed;
      [exact H | eapply srealizes_star_only; eauto | exact Hp].
  - apply srealizes_admits; exact H.
Qed.

(* [comment removed for export] *)

Lemma srealizes_step : forall c T e c',
  srealizes c T -> sstep_cfg segs ncfg c e (SNext c') -> exists T', srealizes c' T'.
Proof.
  intros c T e c' H; revert e c';
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq];
    intros e c' Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e (SNext c') Hss) as (i & _ & Heq2).
    inversion Heq2; subst c'. exists (T i). apply Hcont.
  - exfalso. apply Hh. eapply sstep_halted_none; exact Hss.
  - destruct (silent_loop_sstep segs (spinning segs) c e (SNext c')
                (spinning_silent_loop segs) (conj Hspin Hh) (sstep_cfg_sub segs ncfg _ _ _ Hss))
      as (_ & c'' & Heq2 & Hsp').
    injection Heq2 as ->.
    exists t_nil. exact (srz_spinning _ Hsp').
  - eapply IH; exact Hss.
Qed.

Lemma srealizes_no_sserror : forall c T e,
  srealizes c T -> ~ sstep_cfg segs ncfg c e SError.
Proof.
  intros c T e H; revert e;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c Hspin Hh | c T T' H IH Heq];
    intros e Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate.
  - apply Hh. eapply sstep_halted_none; exact Hss.
  - destruct c as [ms model]; cbn in Hspin, Hh.
    exact (spin_no_sstep_error segs ms model Hspin Hh e (sstep_cfg_sub segs ncfg _ _ _ Hss)).
  - eapply IH; exact Hss.
Qed.

Definition srz_path (c : config) : Prop := exists T, srealizes c T.

Lemma srealizes_star : forall c T tr c',
  srealizes c T -> star_cfg segs ncfg c tr c' -> exists T', srealizes c' T'.
Proof.
  intros c T tr c' H Hstar. revert T H.
  induction Hstar as [c | c1 e c2 tr c3 Hss Hstar IH]; intros T H; [exists T; exact H|].
  destruct (srealizes_step c1 T e c2 H Hss) as [T2 H2]. exact (IH T2 H2).
Qed.

Theorem srealizes_no_error : forall c T,
  srealizes c T -> ~ reaches_error_cfg segs ncfg c.
Proof.
  intros c T H (tr & c' & e & Hstar & Hss).
  destruct (srealizes_star c T tr c' H Hstar) as [T' H'].
  exact (srealizes_no_sserror c' T' e H' Hss).
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma srz_silent1 : forall c c' T,
  node_ok segs c unit (fun _ => []) (fun _ => c') ->
  srealizes c' T ->
  srealizes c T.
Proof.
  intros c c' T Hnode Hc.
  apply (srz_conseq c (t_alt (fun _ : unit => t_emit [] T))).
  - apply (srz_node c unit (fun _ => []) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - eapply t_eq_trans;
      [ apply (t_alt_unit (fun _ : unit => t_emit [] T))
      | apply t_emit_nil_eq; eapply srealizes_nonempty; exact Hc ].
Qed.

(* [comment removed for export] *)
Lemma srz_emit1 : forall c c' e T,
  node_ok segs c unit (fun _ => e) (fun _ => c') ->
  srealizes c' T ->
  srealizes c (t_emit e T).
Proof.
  intros c c' e T Hnode Hc.
  apply (srz_conseq c (t_alt (fun _ : unit => t_emit e T))).
  - apply (srz_node c unit (fun _ => e) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - apply t_alt_unit.
Qed.

(* [comment removed for export] *)
Lemma srz_alt2 : forall c (IA IB : Type) (nx : IA + IB -> config) (A B : TSet)
                        (a0 : IA) (b0 : IB),
  node_ok segs c (IA + IB) (fun _ => []) nx ->
  (forall i, srealizes (nx (inl i)) A) ->
  (forall i, srealizes (nx (inr i)) B) ->
  srealizes c (t_alt2 A B).
Proof.
  intros c IA IB nx A B a0 b0 Hnode HA HB.
  assert (HA0 : A []) by (eapply srealizes_nonempty; apply (HA a0)).
  assert (HB0 : B []) by (eapply srealizes_nonempty; apply (HB b0)).
  apply (srz_conseq c
    (t_alt (fun i : IA + IB =>
              t_emit [] (match i with inl _ => A | inr _ => B end)))).
  - apply (srz_node c (IA + IB) (fun _ => []) nx
             (fun i => match i with inl _ => A | inr _ => B end)
             (inl a0) Hnode).
    intros [i|i]; [apply HA | apply HB].
  - intro tr. unfold t_alt2. split.
    + intros [[i|i] Hi];
        [ left; exact (proj1 (t_emit_nil_eq A HA0 tr) Hi)
        | right; exact (proj1 (t_emit_nil_eq B HB0 tr) Hi) ].
    + intros [H | H];
        [ exists (inl a0); exact (proj2 (t_emit_nil_eq A HA0 tr) H)
        | exists (inr b0); exact (proj2 (t_emit_nil_eq B HB0 tr) H) ].
Qed.

(* [comment removed for export] *)
Lemma srz_step : forall ms model ms' T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  srealizes (mkCfg ms' model) T ->
  srealizes (mkCfg ms model) T.
Proof.
  intros ms model ms' T Hh Hlazy Hsvc Hstep Hc.
  eapply srz_silent1; [apply node_instr; eassumption | exact Hc].
Qed.

Lemma srz_msteps : forall ms ms' model T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  srealizes (mkCfg ms' model) T ->
  srealizes (mkCfg ms model) T.
Proof.
  intros ms ms' model T Hh Hlazy Hms;
    induction Hms as [ms | ms ms1 ms2 Hsvc Hstep Hms IH];
    intro Hc; [exact Hc|].
  eapply srz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep
                   | apply IH; exact Hc].
Qed.

(* [comment removed for export] *)
Lemma node_instr_disjoint : forall ms model ms' ranges,
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step_accesses segs ms
    = MachineOk (@mkAccessReport machine_state ms' ranges) ->
  accesses_outside_lazy ranges (m_vm_lazy model) ->
  node_ok segs (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms' model).
Proof.
  intros ms model ms' ranges Hh Hsvc Hstep Hout.
  pose proof (mi_account_step_disjoint segs ms model ms' ranges Hstep Hout)
    as Hacc.
  apply node_ok_of0; [apply transparent_instr; exact Hsvc|].
  split.
  - intros []. apply (sstep_instr segs ms model ms' model); assumption.
  - intros e st Hss.
    inversion Hss; subst; try congruence.
    match goal with
    | H : mi_account_step _ _ _ = MachineOk _ |- _ =>
        rewrite Hacc in H; injection H; intros; subst
    end.
    exists tt. split; reflexivity.
Qed.

Lemma rz_step_disjoint : forall ms model ms' ranges T,
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step_accesses segs ms
    = MachineOk (@mkAccessReport machine_state ms' ranges) ->
  accesses_outside_lazy ranges (m_vm_lazy model) ->
  realizes segs (mkCfg ms' model) T ->
  realizes segs (mkCfg ms model) T.
Proof.
  intros ms model ms' ranges T Hh Hsvc Hstep Hout Hc.
  eapply rz_silent1; [eapply node_instr_disjoint; eassumption | apply RomBase.sys_rob_instr; exact Hsvc | exact Hc].
Qed.

Lemma srz_step_disjoint : forall ms model ms' ranges T,
  m_halted model = None ->
  ms_svc_pending ms = None ->
  RiscvSemantics.step_accesses segs ms
    = MachineOk (@mkAccessReport machine_state ms' ranges) ->
  accesses_outside_lazy ranges (m_vm_lazy model) ->
  srealizes (mkCfg ms' model) T ->
  srealizes (mkCfg ms model) T.
Proof.
  intros ms model ms' ranges T Hh Hsvc Hstep Hout Hc.
  eapply srz_silent1; [eapply node_instr_disjoint; eassumption | exact Hc].
Qed.

(* [comment removed for export] *)
Lemma srz_write1 : forall ms model x8 buf T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 64%Z ->
  ms_gpr ms 0 = Z_to_bv 64 1 ->
  ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some buf ->
  (* the range [vfs_write]'s [access_ok] accepts; see [CatSim.write1_check_n] *)
  access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
  buf_modeled buf ->
  (1 <= length buf)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
     srealizes (mkCfg (advance_past_svc
                         (set_gpr0 ms (len_word (firstn n buf)))) model) T) ->
  srealizes (mkCfg ms model) (t_write_ch (Z_to_bv 64 1) buf T).
Proof.
  intros ms model x8 buf T Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbm Hnb Hc.
  unfold t_write_ch.
  apply (srz_node (mkCfg ms model) (wr_index buf)
           (fun i => map (WriteEv (Z_to_bv 64 1)) (firstn (proj1_sig i) buf))
           (fun i => mkCfg (advance_past_svc
                              (set_gpr0 ms (len_word (firstn (proj1_sig i) buf))))
                           model)
           (fun _ => T) (wr_full buf Hnb)).
  - apply (node_write1 segs ms model x8 buf); assumption.
  - intros [n [Hn1 Hn2]]. cbn [proj1_sig]. apply Hc; assumption.
Qed.

(* [comment removed for export] *)
Lemma srz_exit : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  srealizes (mkCfg ms model)
            (t_exit (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)).
Proof.
  intros ms model x8 Hh Hsvc Hx8.
  apply srealizes_of_realizes. apply (rz_exit segs ms model x8); assumption.
Qed.

(* [comment removed for export] *)
Lemma srz_silent_all : forall c (I : Type) (nx : I -> config) (T : TSet) (i0 : I),
  node_ok segs c I (fun _ => []) nx ->
  (forall i, srealizes (nx i) T) ->
  srealizes c T.
Proof.
  intros c I nx T i0 Hnode HT.
  assert (HT0 : T []) by (eapply srealizes_nonempty; apply (HT i0)).
  apply (srz_conseq c (t_alt (fun _ : I => t_emit [] T))).
  - apply (srz_node c I (fun _ => []) nx (fun _ => T) i0 Hnode).
    intros i; exact (HT i).
  - intro tr. split.
    + intros [i Hi]. exact (proj1 (t_emit_nil_eq T HT0 tr) Hi).
    + intro H. exists i0. exact (proj2 (t_emit_nil_eq T HT0 tr) H).
Qed.

Lemma node_munmap : forall ms model x8,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  node_ok segs (mkCfg ms model) unit (fun _ => [])
    (fun _ => mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1))
                                  model)).
Proof.
  intros ms model x8 Hh Hlazy Hsvc Hno Hargs.
  (* LPS 08b1429: [alloc_mark_sysnos] gained 215
     ([Run.v]: "Definition alloc_mark_sysnos : list Z := [214; 215; 216; 222; 226]%Z"),
     put there by the [injected_table] entry
     "(* munmap *) mkInjectedArm 215%Z FamAlloc munmap_errnos".  So munmap is an
     injected allocation arm, [transparent_no] no longer applies to 215, and
     [sstep_munmap_inv] now returns a disjunction: the step may answer one of
     [munmap_errnos].  Under [ncfg] that answer is a spurious refusal, so the node
     keeps only the success half and [node_ok_filter_in] ([AS/ShapeAlg.v]) asks the
     forward step on that half alone.  The statement below is unchanged. *)
  pose (nx0 := fun i : unit + {e : Z | In e munmap_errnos} =>
              match i with
              | inl _ =>
                  mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1))
                                      model)
              | inr (exist _ e _) =>
                  mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model
              end).
  assert (Hrefb : forall r, refusal_b (sys_input segs ms x8) model r
                            = ret_in_errnos munmap_errnos r).
  { intros r. unfold refusal_b. cbn [sys_input in_sysno]. rewrite Hno. reflexivity. }
  assert (Hn : node_ok segs (mkCfg ms model) unit (fun _ => [])
                       (fun g => nx0 (inl g))).
  { apply (node_ok_filter_in segs ms model x8 unit {e : Z | In e munmap_errnos}
             (fun _ => []) nx0 tt Hsvc).
    - intros []. cbn [nx0].
      apply (sstep_syscall segs ms model x8 (munmap_eff ms)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
      + exact Hh.
      + exact Hsvc.
      + apply munmap_ok; assumption.
      + rewrite munmap_model_halted; exact Hh.
      + apply materialize_model_accesses_no_lazy.
        exact (munmap_model_no_lazy _ _ _ Hlazy).
    - intros e st Hss.
      destruct (sstep_munmap_inv segs ms model x8 e st Hh Hlazy Hsvc Hno Hargs Hss)
        as [-> [(er & Her & ->) | ->]].
      + exists (inr (exist _ er Her)). split; reflexivity.
      + exists (inl tt). split; reflexivity.
    - unfold injected_family_off. cbn [sys_input in_sysno]. rewrite Hno. reflexivity.
    - intros [[] | [e He]]; cbn [nx0 cfg_model]; [rewrite munmap_model_halted|]; exact Hh.
    - intros []. cbn [nx0]. rewrite Hrefb, ret_of_apply_effect. reflexivity.
    - intros [e He]. cbn [nx0]. rewrite Hrefb.
      rewrite <- (apply_effect_no_write ms (errno_ret e)), ret_of_apply_effect.
      cbn [eff_ret]. unfold ret_in_errnos. apply existsb_exists. exists e.
      split; [exact He | apply bv_eqb_eq; reflexivity]. }
  exact Hn.
Qed.

Lemma srz_munmap : forall ms model x8 T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  (forall e, In e munmap_errnos ->
     srealizes (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model) T) ->
  srealizes (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                   (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)) T ->
  srealizes (mkCfg ms model) T.
Proof.
  intros ms model x8 T Hh Hlazy Hsvc Hno Hargs Hfail Hc.
  (* [Hfail] is no longer consumed: the [munmap_errnos] answer that
     [sstep_munmap_inv] now allows is, under [ncfg], a spurious refusal, and
     [node_munmap] already drops it (see the note there).  The premise is kept so
     the statement is unchanged for callers. *)
  apply (srz_silent_all (mkCfg ms model) unit
           (fun _ => mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                           (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1))
                                         model)) T tt);
    [apply (node_munmap ms model x8); assumption |].
  intros []. exact Hc.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma srz_mmap : forall ms model x8 B,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
     srealizes (mkCfg (advance_past_svc
                        (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                      (mmap_model a (page_round_up (ms_gpr ms 1)) model)) B) ->
  (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
  srealizes (mkCfg ms model) B.
Proof.
  intros ms model x8 B Hh Hlazy Hsvc Hno Hargs Hdecl HB Hex.
  pose proof (node_mmap_grants segs ms model x8 Hh Hlazy Hsvc Hno Hargs Hdecl Hex) as Hnode.
  destruct Hex as [a0 Ha0].
  assert (HB0 : B []) by (eapply srealizes_nonempty; apply (HB a0 Ha0)).
  eapply srz_conseq.
  { apply (srz_node (mkCfg ms model) _ (fun _ => []) _ (fun _ => B) (exist _ a0 Ha0) Hnode).
    intros [a Ha]. apply HB; exact Ha. }
  intro tr. split.
  - intros [i Hi]. exact (proj1 (t_emit_nil_eq B HB0 tr) Hi).
  - intro HBtr. exists (exist _ a0 Ha0). exact (proj2 (t_emit_nil_eq B HB0 tr) HBtr).
Qed.

(* [comment removed for export] *)
Lemma srz_mmap_spin : forall ms model x8 B,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (forall e, In e mmap_errnos ->
     to_spin segs (advance_past_svc (set_gpr0 ms (errno_ret e))) model) ->
  (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
     srealizes (mkCfg (advance_past_svc
                        (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                      (mmap_model a (page_round_up (ms_gpr ms 1)) model)) B) ->
  (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
  srealizes (mkCfg ms model) B.
Proof.
  intros ms model x8 B Hh Hlazy Hsvc Hno Hargs Hdecl _ HB Hex.
  exact (srz_mmap ms model x8 B Hh Hlazy Hsvc Hno Hargs Hdecl HB Hex).
Qed.

End WithSegs.

(* [comment removed for export] *)

(* LPS 08b1429: [run_scfg] reads the binary against the run's segment list ([run_segments]),
   so the walk is over that list.  Same change, same shape, as THIS FILE'S SIBLING
   [AS/ShapeAlg.shape_run_scfg] (:885-895), which is this lemma with [realizes] for
   [srealizes], already carries the identical repair with this identical citation, and is
   `ok` in a build-cluster round -- the round in which this file reads `fail`.  So the
   donor is in-unit, already green, and measured by the same instrument as the defect.
   openssl/ct AS/SpinAlg.v:525-548 agrees independently (normalised floor 24 lines against
   this file, i.e. near-identical twins).
   This CHANGES THE HYPOTHESIS of a tree-local theorem and weakens nothing: the CONCLUSION
   is untouched, and the premise moves from the binary's own segment list to the one
   [run_scfg] actually walks, which is what the conclusion was always about.  The old form
   was not a weaker statement but an unprovable one -- [cbn [run_scfg ...]] exposes
   [init_config (run_segments segs inp sp mb) ...] and [srealizes_obs_iff] over bare [segs]
   cannot meet it, which is exactly the measured error at :532.
   Tree-local, checked rather than assumed: [spin_shape_run_scfg], [srealizes] and
   [run_scfg] occur 0 times in projects/openssl/bndiv/Statements.v (firing control in the
   same scan: plain_halts 5) and 0 times in any proofs/*/Proof.v. *)
Theorem spin_shape_run_scfg :
  forall segs pc ph sp brk0 mb (rnd : EntryDraw) (lim : Z) (T : TSet) (inp : ProcInput),
  srealizes (run_segments segs inp sp mb)
            (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) T ->
  (forall tr, bh_traces (run_scfg ncfg (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp) tr <-> T tr)
  /\ ~ bh_errors (run_scfg ncfg (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp).
Proof.
  intros segs pc ph sp brk0 mb rnd lim T inp H. cbn [run_scfg bh_traces bh_errors]. split.
  - intros tr. exact (srealizes_obs_iff _ _ T H tr).
  - exact (srealizes_no_error _ _ T H).
Qed.

Theorem spin_shape_error_free_scfg :
  forall source_segs rpc rph rsp rbrk rmb (rrnd : EntryDraw) (rlim : Z)
         target_segs apc aph asp abrk amb (arnd : EntryDraw) (alim : Z)
         (T : TSet) (inp : ProcInput),
  srealizes (run_segments source_segs inp rsp rmb)
            (init_config (run_segments source_segs inp rsp rmb) rpc rph rsp rbrk rmb rrnd rlim inp) T ->
  srealizes (run_segments target_segs inp asp amb)
            (init_config (run_segments target_segs inp asp amb) apc aph asp abrk amb arnd alim inp) T ->
  Equivalence.error_free (run_scfg ncfg (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp)
  /\ Equivalence.error_free (run_scfg ncfg (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp)
  /\ Equivalence.trace_equiv
       (bh_traces (run_scfg ncfg (mkImage source_segs rpc rph) rlim (mkEntry rsp rbrk rmb rrnd) inp))
       (bh_traces (run_scfg ncfg (mkImage target_segs apc aph) alim (mkEntry asp abrk amb arnd) inp)).
Proof.
  intros source_segs rpc rph rsp rbrk rmb rrnd rlim target_segs apc aph asp abrk amb arnd alim T inp Hs Ht.
  destruct (spin_shape_run_scfg _ _ _ _ _ _ _ _ _ _ Hs) as [Hs1 Hs2].
  destruct (spin_shape_run_scfg _ _ _ _ _ _ _ _ _ _ Ht) as [Ht1 Ht2].
  split; [exact Hs2|]. split; [exact Ht2|]. intros tr. rewrite (Hs1 tr). symmetry. apply Ht1.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Ltac chain_mst_sp :=
  first [ (eapply srz_msteps; [ sym_halted | sym_no_lazy | | ])
        | chain_mst ].

(* [comment removed for export] *)
Lemma chain_mst_srealizes : forall segs ms ms' model T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  srealizes segs (mkCfg ms' model) T ->
  srealizes segs (mkCfg ms model) T.
Proof.
  intros segs ms ms' model T Hh Hlazy Hms Hr.
  chain_mst_sp; [exact Hms | exact Hr].
Qed.

Lemma chain_mst_srealizes_mmap : forall segs ms ms' model a n T,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  msteps segs ms ms' ->
  srealizes segs (mkCfg ms' (MmapSim.mmap_model a n model)) T ->
  srealizes segs (mkCfg ms (MmapSim.mmap_model a n model)) T.
Proof.
  intros segs ms ms' model a n T Hh Hlazy Hms Hr.
  chain_mst_sp; [exact Hms | exact Hr].
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Corollary srz_spin_alloc_writes : forall segs ms0 ms model x8 bs cs,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  fd1chan model ->
  msteps segs ms0 ms ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (forall e, In e mmap_errnos ->
     to_spin segs (advance_past_svc (set_gpr0 ms (errno_ret e))) model) ->
  (forall a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
     MmapSim.twm segs
       (advance_past_svc
          (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
       (mmap_model a (page_round_up (ms_gpr ms 1)) model) bs cs) ->
  (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true) ->
  bufs_modeled bs ->
  srealizes segs (mkCfg ms0 model) (t_writes bs (t_exit cs (m_fs model))).
Proof.
  intros segs ms0 ms model x8 bs cs Hh Hlazy Hfd Hms Hsvc Hno Hargs Hdecl
    Hrefuse Hgrant Hex Hbs.
  eapply srz_msteps; [exact Hh | exact Hlazy | exact Hms |].
  eapply srz_mmap_spin; try eassumption.
  intros a Ha. apply srealizes_of_realizes.
  rewrite <- (mmap_model_fs a (page_round_up (ms_gpr ms 1)) model).
  apply twm_realizes;
    [ rewrite mmap_model_halted; exact Hh
    | exact (eq_trans (mmap_model_lazy _ _ _) Hlazy)
    | apply mmap_model_fd1chan; exact Hfd
    | apply Hgrant; exact Ha
    | exact Hbs ].
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Section SpinBranchReal.
Variable segs : list Segment.
Variables (ms : machine_state) (model : Model) (x8 : word).
Variables (bs : list (list byte)) (cs : word).

Hypothesis Hh : m_halted model = None.
Hypothesis Hlazy : m_vm_lazy model = [].
Hypothesis Hfd : fd1chan model.
Hypothesis Hsvc : ms_svc_pending ms = Some x8.
Hypothesis Hno : bv_unsigned x8 = 222%Z.
Hypothesis Hargs : mmap_args_ok ms.
(* new at LPS 727298f3 (#144, #146): the walk may only claim a modeled outcome for a
   hint the model does not decline.  Discharged where the walk pins the hint. *)
Hypothesis Hdecl : place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
  (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false.
(* [comment removed for export] *)
Hypothesis Hrefuse : forall e, In e mmap_errnos ->
  to_spin segs (advance_past_svc (set_gpr0 ms (errno_ret e))) model.
(* [comment removed for export] *)
Hypothesis Hgrant : forall a,
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  MmapSim.twm segs
    (advance_past_svc
       (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
    (mmap_model a (page_round_up (ms_gpr ms 1)) model) bs cs.
Hypothesis Hex : exists a,
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true.
Hypothesis Hbs : bufs_modeled bs.

(* [comment removed for export] *)
Theorem spin_branch_node_srealizes :
  srealizes segs (mkCfg ms model) (t_writes bs (t_exit cs (m_fs model))).
Proof.
  eapply srz_mmap_spin; try eassumption.
  intros a Ha. apply srealizes_of_realizes.
  rewrite <- (mmap_model_fs a (page_round_up (ms_gpr ms 1)) model).
  apply twm_realizes;
    [ rewrite mmap_model_halted; exact Hh
    | exact (eq_trans (mmap_model_lazy _ _ _) Hlazy)
    | apply mmap_model_fd1chan; exact Hfd
    | apply Hgrant; exact Ha
    | exact Hbs ].
Qed.

(* [comment removed for export] *)
Theorem spin_branch_node_obs_iff : forall tr,
  obs_trace_cfg segs ncfg (mkCfg ms model) tr
  <-> is_prefix tr (wevents bs ++ [ExitEv cs (m_fs model)]).
Proof.
  intro tr.
  rewrite (srealizes_obs_iff segs _ _ spin_branch_node_srealizes tr).
  apply t_writes_exit_iff.
Qed.

(* [comment removed for export] *)
Theorem spin_branch_node_no_error : ~ reaches_error_cfg segs ncfg (mkCfg ms model).
Proof.
  exact (srealizes_no_error segs _ _ spin_branch_node_srealizes).
Qed.

End SpinBranchReal.
