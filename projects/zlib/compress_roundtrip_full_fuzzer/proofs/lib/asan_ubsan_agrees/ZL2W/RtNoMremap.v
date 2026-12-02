(** * ZL2W.RtNoMremap (unit-d,           ;           s1: LimMono 79, route (b)). NEW.
    The plain 1.3.1 image never makes syscall 216 (mremap): at every configuration reachable from its initial
    configuration, at every limit >= LIM2 and every spurious-failure configuration below alloc_forced_cfg (so the
    graded forced_only_cfg), the pending syscall number, if any, is not 216 ([rt_no_mremap]).
    Why: the image refines the whole plain model (ZL2W/RtWire131.impl_rt_from_main), the model is forced-only at a
    fuel (ZL2W/RtWireTop.rt_whole_fo, closed at 1.3.1 by RtPlainNil.RTM131), and every machine run stays in
    Lib/ITreeFO's tree relation ([RI_star], ITreeFO.run_inv_star_cfg with the halted case carrying the exit node's
    pending number). In that relation the machine is either between nodes (no syscall pending: Lib/Exec mstep) or AT
    a node, and Lib/Nodes' [at_node] pins one syscall number per node constructor, none of them 216 (Lib/Nodes has no
    mremap node). The register-equivalence step (Lib/RegsEquivFO.star_eqv_fo) moves the run from lps's initial
    machine state to TopLevel.ms0, keeping ms_svc_pending. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITreeFO RegsEquivFO NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.LBC.Unforced2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.
(*         B port of U6 (       ): RtModel14.rt_model14 -> RtPlainNil.RTM131 (both WH.RT_MODEL_txt); the B tree keeps the [14] Z2Inst, under which Z2Glue14 (RtModel14's import) does not end *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World Require Import Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* kitfix4 alias stage: Module W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131 expanded *)
(* kitfix4 alias stage: Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop expanded *)
(* kitfix4 alias stage: Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB expanded *)
(* kitfix4 alias stage: Module WN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain expanded *)
(* kitfix4 alias stage: Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2 expanded *)
(* kitfix4 alias stage: Module PN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil expanded *)
(* kitfix4 alias stage: Module U2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.LBC.Unforced2 expanded *)

Local Notation psegs := RtImage.rt_psegs.
Local Notation PC := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

(** a machine state whose pending syscall, if any, is not mremap *)
Definition NO216 (ms : machine_state) : Prop :=
  forall x8, ms_svc_pending ms = Some x8 -> x8 <> Z_to_bv 64 216.

(** every node's pending syscall number, Lib/Nodes' at_node: none is 216 *)
Lemma at_node_svc : forall segs n ms, at_node segs n ms ->
  exists k, ms_svc_pending ms = Some (Z_to_bv 64 k) /\ k <> 216 /\ 0 <= k < 2 ^ 64.
Proof.
  intros segs n ms H. destruct n; cbn [at_node] in H;
    match type of H with
    | (_ \/ _) /\ _ => destruct H as [[H|H] _]
    | _ /\ _ => destruct H as [H _]
    | _ => idtac
    end;
    (eexists; split; [exact H| split; [discriminate| split; [lia| reflexivity]]]).
Qed.

Lemma at_node_no216 : forall segs n ms, at_node segs n ms -> NO216 ms.
Proof.
  intros segs n ms H x8 Hx E. destruct (at_node_svc segs n ms H) as (k & Hk & Hne & Hr).
  rewrite Hk in Hx. injection Hx as Hx. subst x8.
  apply Hne. apply (f_equal bv_unsigned) in E.
  assert (R216 : 0 <= 216 < 2 ^ 64) by (split; [lia| reflexivity]).
  rewrite (MState.unsigned_lit k Hr), (MState.unsigned_lit 216 R216) in E. exact E.
Qed.

Local Notation TreeAt := (tree_at psegs (at_node psegs) nstep_rt minv nsafe_rt).
Local Notation NS := (nodes_sound_fo_rt psegs).

(** in the tree relation the machine is between nodes (nothing pending) or at a node *)
Lemma tree_at_no216 : forall {R} (t : itree node R) Q ms mo, TreeAt t Q ms mo -> NO216 ms.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros Q ms mo HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep_rt r mo Hl).
  - destruct HT as (Ht & _). cbn in Ht. destruct Ht as (ms1 & Hm & Hat & _).
    inversion Hm; subst.
    + exact (at_node_no216 psegs n _ Hat).
    + match goal with H : mstep psegs ms _ |- _ => destruct H as [Hsvc _] end.
      intros x8 Hx. rewrite Hsvc in Hx. discriminate Hx.
  - destruct (tree_at_pick node psegs (at_node psegs) nstep_rt minv nsafe_rt k Q ms mo HT) as [bs HT'].
    exact (IH bs Q ms mo HT').
Qed.

(** ITreeFO's run invariant, its halted case carrying NO216 *)
Definition RI {R} (Q : R -> machine_state -> Prop) (c : config) : Prop :=
  (exists t : itree node R, TreeAt t Q (cfg_ms c) (cfg_model c))
  \/ (m_halted (cfg_model c) <> None /\ NO216 (cfg_ms c)).

Lemma RI_step : forall {R} (Q : R -> machine_state -> Prop) c evs X,
  RI Q c -> sstep_cfg psegs alloc_forced_cfg c evs X -> exists c', X = SNext c' /\ RI Q c'.
Proof.
  intros R Q [ms mo] evs X Hg Hss. destruct Hg as [(t0 & HT0) | (Hh & _)]; cbn [cfg_ms cfg_model] in *.
  - destruct (tree_at_unpick node psegs (at_node psegs) nstep_rt nexit minv nsafe_rt t0 Q ms mo HT0)
      as (t & HT & Hhp & _).
    destruct (@impl_sstep_inv_cfg alloc_forced_cfg node psegs (at_node psegs) nstep_rt nexit minv nsafe_rt NS R
                t Q ms mo evs X Hhp HT Hss)
      as [(ms' & -> & _ & _ & HT') | [(n & k & rsp & mo' & _ & _ & -> & _ & HT')
         | (n & k & code & mo' & _ & Hat & -> & _ & _ & Hh')]].
    + eexists; split; [reflexivity|]. left. exists t. exact HT'.
    + eexists; split; [reflexivity|]. left. exists (k rsp). exact HT'.
    + eexists; split; [reflexivity|]. right. cbn [cfg_ms cfg_model].
      split; [congruence| exact (at_node_no216 psegs n ms Hat)].
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'. exact Hss.
Qed.

Lemma RI_star : forall {R} (Q : R -> machine_state -> Prop) c tr c',
  star_cfg psegs alloc_forced_cfg c tr c' -> RI Q c -> RI Q c'.
Proof.
  intros R Q c tr c' Hstar. induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros Hg; [exact Hg |].
  destruct (RI_step Q c1 evs (SNext c2) Hg Hss) as (c2' & E & Hg'). inversion E; subst. auto.
Qed.

Lemma star_cfg_le : forall segs cfg1 cfg2, cfg_le cfg1 cfg2 ->
  forall c tr c', star_cfg segs cfg1 c tr c' -> star_cfg segs cfg2 c tr c'.
Proof.
  intros segs cfg1 cfg2 Hle c tr c' H. induction H as [c | c1 evs c2 tr c3 Hss Hstar IH].
  - apply star_cfg_refl.
  - eapply star_cfg_step; [eapply sstep_cfg_mono; [exact Hle| exact Hss] | exact IH].
Qed.

(*         (lps         ): RtWireTop.rt_whole_fo takes the fuel monotonicity and the launch premise LC_RT_prop
   (as RtWireMain.rt_halts_plain_of_RT passes them), so the lemma takes LC_RT_prop too *)
(** THE LEMMA: no configuration the plain 1.3.1 image reaches makes syscall 216 *)
Theorem rt_no_mremap : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall (lim : Z) (en : ExecEntry) (inp : ProcInput), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.LBC.Unforced2.LIM2 <= lim ->
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  forall cfg, cfg_le cfg alloc_forced_cfg ->
  forall tr c, star_cfg psegs cfg (init_config psegs PC PH (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
                 tr c ->
  forall x8, ms_svc_pending (cfg_ms c) = Some x8 -> x8 <> Z_to_bv 64 216.
Proof.
  intros HLC lim en inp Hlim VE VI cfg Hle tr c Hstar.
  pose proof VI as (_ & _ & VIM & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.rt_whole_fo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.BUD2_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.NLIVE2_ok (fun CE => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d H1 H2 H3 H4 H5 => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.HFZ_rt CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) F fuel Y d H1 H2 H3 H4 H5)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.HRT_of_RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.RTM131) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.FOKr_mono HLC lim en inp Hlim VE VI) as [fuel Hw].
  destruct (etwf_fo_leaves _ _ (Hw _ _ (conj eq_refl eq_refl))) as [HL HS].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131.impl_rt_from_main fuel en inp VE VI) as Himpl.
  pose proof (star_cfg_le psegs cfg alloc_forced_cfg Hle _ _ _ Hstar) as Hstar'.
  rewrite init_config_eq in Hstar'.
  assert (Heq0 : cfg_eqv
                   (mkCfg (init_machine_state psegs PC PH (en_sp en) (en_mmap_base en) (en_draw en) inp)
                             (mo0 psegs lim en inp))
                   (mkCfg (ms0 psegs PC PH en inp) (mo0 psegs lim en inp))).
  { split; [| reflexivity]. cbn [cfg_ms]. unfold ms0. apply init_machine_state_eqv. }
  destruct (star_eqv_fo psegs alloc_forced_cfg _ _ _ Hstar' _ Heq0) as (c1 & Hstar1 & Heqv).
  assert (H0 : RI (epost (fun (_ : Empty_set * Prog.PState) (_ : machine_state) => True))
                 (mkCfg (ms0 psegs PC PH en inp) (mo0 psegs lim en inp))).
  { left. exists (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire131.rt_whole (ceiling_of_sp (bv_unsigned (en_sp en))) fuel (in_argv inp) (Prog.ps_init (Prog.reservedZ psegs))).
    cbn [cfg_ms cfg_model].
    exact (conj Himpl (conj HL (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ RDR VIM) HS)))). }
  pose proof (RI_star _ _ _ _ Hstar1 H0) as H1.
  destruct Heqv as [(_ & _ & _ & Hsvc & _) _].
  intros x8 Hx. rewrite Hsvc in Hx.
  destruct H1 as [(t & HT) | (_ & HN)]; [exact (tree_at_no216 t _ _ _ HT x8 Hx) | exact (HN x8 Hx)].
Qed.

(** at the graded row's own image text and the graded configuration / budget (forced_only_cfg, lim_source) *)
Corollary rt_no_mremap_graded : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall (en : ExecEntry) (inp : ProcInput),
  valid_entry (mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments PC PH) en inp -> valid_input inp ->
  forall tr c,
    star_cfg Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments forced_only_cfg
      (init_config Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments PC PH (en_sp en) (en_brk en)
         (en_mmap_base en) (en_draw en) ShippedBudgets.lim_source inp) tr c ->
  forall x8, ms_svc_pending (cfg_ms c) = Some x8 -> x8 <> Z_to_bv 64 216.
Proof.
  intros HLC en inp VE VI.
  exact (rt_no_mremap HLC ShippedBudgets.lim_source en inp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.lim2_source_ok VE VI forced_only_cfg
           (forced_only_cfg_least alloc_forced_cfg)).
Qed.

(**         (lps 7706): the run reads the image's list followed by the vDSO pair (TopLevel.run_segments), so the
    lemma is needed over that list (LM/LimNoMr.run_no_mremap_of_neq, RtPlainRow.plain_row_source).  First the run
    invariant above over ANY list of segments (the same proofs, the list as an argument). *)
Lemma tree_at_no216_s : forall (segs : list Segment) (R : Type) (t : itree node R) Q ms mo,
  tree_at segs (at_node segs) nstep_rt minv nsafe_rt t Q ms mo -> NO216 ms.
Proof.
  intros segs R t. induction t as [r|n k IH|k IH]; intros Q ms mo HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep_rt r mo Hl).
  - destruct HT as (Ht & _). cbn in Ht. destruct Ht as (ms1 & Hm & Hat & _).
    inversion Hm; subst.
    + exact (at_node_no216 segs n _ Hat).
    + match goal with H : mstep segs ms _ |- _ => destruct H as [Hsvc _] end.
      intros x8 Hx. rewrite Hsvc in Hx. discriminate Hx.
  - destruct (tree_at_pick node segs (at_node segs) nstep_rt minv nsafe_rt k Q ms mo HT) as [bs HT'].
    exact (IH bs Q ms mo HT').
Qed.

Definition RI_s (segs : list Segment) {R} (Q : R -> machine_state -> Prop) (c : config) : Prop :=
  (exists t : itree node R, tree_at segs (at_node segs) nstep_rt minv nsafe_rt t Q (cfg_ms c) (cfg_model c))
  \/ (m_halted (cfg_model c) <> None /\ NO216 (cfg_ms c)).

Lemma RI_step_s : forall (segs : list Segment) (R : Type) (Q : R -> machine_state -> Prop) c evs X,
  RI_s segs Q c -> sstep_cfg segs alloc_forced_cfg c evs X -> exists c', X = SNext c' /\ RI_s segs Q c'.
Proof.
  intros segs R Q [ms mo] evs X Hg Hss. destruct Hg as [(t0 & HT0) | (Hh & _)]; cbn [cfg_ms cfg_model] in *.
  - destruct (tree_at_unpick node segs (at_node segs) nstep_rt nexit minv nsafe_rt t0 Q ms mo HT0)
      as (t & HT & Hhp & _).
    destruct (@impl_sstep_inv_cfg alloc_forced_cfg node segs (at_node segs) nstep_rt nexit minv nsafe_rt
                (nodes_sound_fo_rt segs) R t Q ms mo evs X Hhp HT Hss)
      as [(ms' & -> & _ & _ & HT') | [(n & k & rsp & mo' & _ & _ & -> & _ & HT')
         | (n & k & code & mo' & _ & Hat & -> & _ & _ & Hh')]].
    + eexists; split; [reflexivity|]. left. exists t. exact HT'.
    + eexists; split; [reflexivity|]. left. exists (k rsp). exact HT'.
    + eexists; split; [reflexivity|]. right. cbn [cfg_ms cfg_model].
      split; [congruence| exact (at_node_no216 segs n ms Hat)].
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'. exact Hss.
Qed.

Lemma RI_star_s : forall (segs : list Segment) (R : Type) (Q : R -> machine_state -> Prop) c tr c',
  star_cfg segs alloc_forced_cfg c tr c' -> RI_s segs Q c -> RI_s segs Q c'.
Proof.
  intros segs R Q c tr c' Hstar. induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros Hg; [exact Hg |].
  destruct (RI_step_s segs R Q c1 evs (SNext c2) Hg Hss) as (c2' & E & Hg'). inversion E; subst. auto.
Qed.

(** from the tree relation at a start configuration, no reached configuration makes syscall 216 *)
Lemma no216_of_tree : forall (segs : list Segment) (R : Type) (t : itree node R) Q msi moi tr c,
  tree_at segs (at_node segs) nstep_rt minv nsafe_rt t Q msi moi ->
  star_cfg segs alloc_forced_cfg (mkCfg msi moi) tr c -> NO216 (cfg_ms c).
Proof.
  intros segs R t Q msi moi tr c HT Hs.
  assert (H0 : RI_s segs Q (mkCfg msi moi)) by (left; exists t; exact HT).
  destruct (RI_star_s segs R Q _ _ _ Hs H0) as [(t' & HT') | (_ & HN)].
  - exact (tree_at_no216_s segs R t' Q _ _ HT').
  - exact HN.
Qed.

(** THE LEMMA at lps 7706, over the run's list: the tree is the 1.4 whole model's (RtWire14.impl_rt_from_main at
    RtModel14.rt_model14, as RtPlainRow.plain_row_source16), carried to the run's list by TopLevel.impl_lift (as
    RtWire14.must_exit_rt does) *)
Theorem rt_no_mremap14 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.LC_RT_prop -> forall (lim : Z) (en : ExecEntry) (inp : ProcInput), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.LBC.Unforced2.LIM2 <= lim ->
  valid_entry (mkImage psegs PC PH) en inp -> valid_input inp ->
  forall cfg, cfg_le cfg alloc_forced_cfg ->
  forall tr c, star_cfg (run_segments psegs inp (en_sp en) (en_mmap_base en)) cfg
                 (init_config (run_segments psegs inp (en_sp en) (en_mmap_base en)) PC PH (en_sp en) (en_brk en)
                    (en_mmap_base en) (en_draw en) lim inp) tr c ->
  forall x8, ms_svc_pending (cfg_ms c) = Some x8 -> x8 <> Z_to_bv 64 216.
Proof.
  intros HLC lim en inp Hlim VE VI cfg Hle tr c Hstar.
  pose proof VI as (_ & _ & VIM & _ & _ & _ & _ & _ & _ & _ & _ & RDR & _).
  destruct (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.rt_whole_fo OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.BUD2_ok OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.NLIVE2_ok (fun CE => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d H1 H2 H3 H4 H5 => @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.HFZ_rt CE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.BUD2 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.NLIVE2 (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.rt_heap2 CE) F fuel Y d H1 H2 H3 H4 H5)
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.HRT_of_RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainNil.RTM131) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireMain.FOKr_mono HLC lim en inp Hlim VE VI) as [fuel Hw].
  destruct (etwf_fo_leaves _ _ (Hw _ _ (conj eq_refl eq_refl))) as [HL HS].
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWire14.impl_rt_from_main fuel en inp VE VI) as Himpl.
  pose proof (star_cfg_le _ cfg alloc_forced_cfg Hle _ _ _ Hstar) as Hstar'.
  rewrite init_config_run_eq in Hstar'.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  set (V := vdso_segments (in_kernel inp) sp mb).
  pose proof (impl_lift psegs V _ _ (ms0 psegs PC PH (mkEntry sp brk mb rnd) inp) (vdso_nonexec _ _ _) Himpl)
    as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_brk en_mmap_base en_draw] in Himpl'.
  change (run_segments psegs inp sp mb) with (psegs ++ V) in Hstar'.
  assert (Heq0 : cfg_eqv
                   (mkCfg (init_machine_state (psegs ++ V) PC PH sp mb rnd inp) (mo0 psegs lim (mkEntry sp brk mb rnd) inp))
                   (mkCfg (init_ms (psegs ++ V) PC PH sp mb rnd inp) (mo0 psegs lim (mkEntry sp brk mb rnd) inp))).
  { split; [| reflexivity]. cbn [cfg_ms]. apply init_machine_state_eqv. }
  destruct (star_eqv_fo (psegs ++ V) alloc_forced_cfg _ _ _ Hstar' _ Heq0) as (c1 & Hstar1 & Heqv).
  pose proof (no216_of_tree (psegs ++ V) _ _ _ _ _ _ _
                (conj Himpl' (conj HL (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ RDR VIM) HS)))) Hstar1)
    as H1.
  destruct Heqv as [(_ & _ & _ & Hsvc & _) _].
  intros x8 Hx. rewrite Hsvc in Hx. exact (H1 x8 Hx).
Qed.
