(** * W5D.JBehaviorA — rider R3 of the J gate (      ,           ; R1 option 2).  NEW, in                

    J_obs (W5D/ImplJAProofs) speaks of lps's configuration semantics: obs_trace_cfg / reaches_error_cfg at FO.RzCfg's
    [rz_cfg] (= alloc_forced_cfg, the zlib re-issue's configuration) over a configuration [c].  The graded statement
    speaks of [Run.behavior]: [run_scfg rz_cfg (mkImage segs pc ph) lim en inp].  This file is the bridge, PROVED:
    - [rz_run_bridge]: the behavior's traces / errors / unmodeled points are the config semantics' at [rz_c0], the
      initial configuration with lps's [init_machine_state] replaced by RegsEquiv's [init_ms] (the machine state the
      startup walks start from; Lib/RegsEquivFO.init_behaviour_eqv_cfg transfers all four observations);
    - [J_behavior]: J of the whole program at [rz_c0] (post False: the program never returns, it exits) plus J's three
      model premises gives the behavior's trace set EXACTLY (the prefix closure of the model's ttrace), no error, and
      no unmodeled point (lps's run_scfg_unmodeled_errors);
    - [JM_behavior]: the same at the walk level (the ghost), from JM at [Σ ms] and GH at [rz_c0], on the ASan image.
    The configuration [rz_c0] and the premises at it (GH, MR, the model premises) are A5's / the endgame's to supply
    (riders R1, R2); nothing here is a hypothesis.

    lps          port (         ,           , the run move): [run_scfg] now runs the image's [run_segments segs inp sp
    mbase] (the image's segments with the launch's pages, at the entry's stack top and mmap base), its initial
    configuration is [init_config] over those segments, and [init_machine_state] takes (sp, mmap base, draw, inp).  So:
    [rz_c0] is init_config's configuration over the run's segments with its machine state replaced by RegsEquiv's
    [init_ms] (7706 argument order) and init_config's model kept as it is; every statement here speaks of the run's
    segments where it spoke of [segs] (srealizes_run_bridge: the 7706 form W5D/A5EndA.a5_end_srz concludes in);
    JM_behavior's premise is JM's own body at the run's segments (W5D/ImplJA's JM is at the image's segments). *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg SpinAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Exec asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.RzCPS plain_halts.Lib.RegsEquiv plain_halts.Lib.RegsEquivFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO Require Import RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Import ListNotations.
Local Notation asegs := RtImageA.rta_psegs.

Section JBeh.
Variable segs : list Segment.

(** the initial configuration, at RegsEquiv's [init_ms] (TopLevel's ms0 / mo0, inlined): lps         's init_config
    over the run's segments, its machine state replaced by [init_ms], its model kept *)
Definition rz_c0 (pc : N) (ph : PhdrInfo) (lim : Z) (en : ExecEntry) (inp : ProcInput) : config :=
  mkCfg (init_ms (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_mmap_base en) (en_draw en)
           inp)
        (cfg_model (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en)
                      (en_mmap_base en) (en_draw en) lim inp)).

(** run_scfg at rz_cfg, unfolded (TopLevel.run_scfg_eq's text at rz_cfg, by the same reflexivity) *)
Lemma rz_run_scfg_eq : forall pc ph lim en inp,
  run_scfg rz_cfg (mkImage segs pc ph) lim en inp =
  let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
  let c0 := init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp in
  {| bh_traces := obs_trace_cfg vsegs rz_cfg c0;
     bh_errors := reaches_error_cfg vsegs rz_cfg c0;
     bh_all_errors := all_traces_error_cfg vsegs rz_cfg c0;
     bh_unmodeled := reaches_unmodeled_cfg vsegs rz_cfg c0 |}.
Proof. intros pc ph lim [sp brk mb rnd] inp. reflexivity. Qed.

(** THE BRIDGE: Run.behavior at rz_cfg is the configuration semantics at rz_c0, over the run's segments *)
Lemma rz_run_bridge : forall pc ph lim en inp,
  (forall tr, bh_traces (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) tr <->
              obs_trace_cfg (run_segments segs inp (en_sp en) (en_mmap_base en)) rz_cfg (rz_c0 pc ph lim en inp) tr)
  /\ (bh_errors (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) <->
      reaches_error_cfg (run_segments segs inp (en_sp en) (en_mmap_base en)) rz_cfg (rz_c0 pc ph lim en inp))
  /\ (bh_unmodeled (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) <->
      reaches_unmodeled_cfg (run_segments segs inp (en_sp en) (en_mmap_base en)) rz_cfg (rz_c0 pc ph lim en inp)).
Proof.
  intros pc ph lim en inp. rewrite rz_run_scfg_eq. cbn [bh_traces bh_errors bh_unmodeled].
  destruct (init_behaviour_eqv_cfg (run_segments segs inp (en_sp en) (en_mmap_base en)) rz_cfg pc ph (en_sp en)
              (en_mmap_base en) (en_draw en) inp
              (cfg_model (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en)
                            (en_mmap_base en) (en_draw en) lim inp)))
    as (Htr & Herr & _ & Hunm).
  split; [exact Htr|]. split; [exact Herr| exact Hunm].
Qed.

(** J of the whole program at rz_c0 (over the run's segments) -> the behavior: traces exactly the model's, no error,
    no unmodeled point *)
Theorem J_behavior : forall (step : node -> Model -> resp -> Model -> list event -> Prop)
    (nexit : node -> Model -> word -> Model -> Prop) (silent : node -> Prop) (MR : Model -> Model -> Prop)
    {St A : Type} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St A) (s : St) pc ph lim en inp (mm : Model),
  J (run_segments segs inp (en_sp en) (en_mmap_base en)) step nexit silent MR act s (fun _ _ _ => False)
    (rz_c0 pc ph lim en inp) ->
  MR mm (cfg_model (rz_c0 pc ph lim en inp)) ->
  unr_free step (act s) mm -> prog_free step nexit silent (act s) mm ->
  sinv step nexit silent (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil)) ->
  (forall tr, bh_traces (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) tr <->
              exists full, ttrace step nexit (act s) mm full /\ is_prefix tr full)
  /\ ~ bh_errors (run_scfg rz_cfg (mkImage segs pc ph) lim en inp)
  /\ ~ bh_unmodeled (run_scfg rz_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros step nexit silent MR St A act s pc ph lim en inp mm H HMR Hu Hp Hs.
  destruct (J_obs (run_segments segs inp (en_sp en) (en_mmap_base en)) step nexit silent MR act s _ mm H HMR Hu Hp Hs)
    as (HT & HE).
  destruct (rz_run_bridge pc ph lim en inp) as (BT & BE & BU).
  split; [intros tr; rewrite (BT tr); exact (HT tr)|].
  split; [intros HB; apply HE, BE, HB|].
  intros HU. apply HE, BE. exact (run_scfg_unmodeled_errors rz_cfg (mkImage segs pc ph) lim en inp HU).
Qed.

(** the bridge at lps's own initial configuration, from SpinAlg's [srealizes] (the form        's start-up theorems
    W5A/A/StartupRtAM.startup_rtAM* conclude in), over the run's segments (lps         ; W5D/A5EndA.a5_end_srz's
    form): the behavior's traces are exactly T, with no error and no unmodeled point *)
Theorem srealizes_run_bridge : forall pc ph lim en inp (T : TSet),
  srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
    (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
       (en_draw en) lim inp) T ->
  (forall tr, bh_traces (run_scfg rz_cfg (mkImage segs pc ph) lim en inp) tr <-> T tr)
  /\ ~ bh_errors (run_scfg rz_cfg (mkImage segs pc ph) lim en inp)
  /\ ~ bh_unmodeled (run_scfg rz_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros pc ph lim [sp brk mb rnd] inp T H. cbn [en_sp en_brk en_mmap_base en_draw] in H.
  cbn [run_scfg bh_traces bh_errors bh_unmodeled].
  split; [exact (srealizes_obs_iff _ _ T H)|].
  split; [exact (srealizes_no_error _ _ T H)|].
  intros HU. apply (srealizes_no_error _ _ T H). exact (reaches_unmodeled_cfg_reaches_error_cfg _ rz_cfg _ HU).
Qed.
End JBeh.

(** the walk level (the ghost), on the ASan image: JM's body of the whole program at Σ ms over the run's segments
    (lps         ), and GH at rz_c0 *)
Corollary JM_behavior : forall (step : node -> Model -> resp -> Model -> list event -> Prop)
    (nexit : node -> Model -> word -> Model -> Prop) (silent : node -> Prop) (MR : Model -> Model -> Prop)
    (RT : rt_sig) {St A : Type} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St A) (s : St) (Σ : rts RT) (ms : machine_state) pc ph lim en inp (mm : Model),
  (forall c, GH RT Σ ms c ->
     J (run_segments asegs inp (en_sp en) (en_mmap_base en)) step nexit silent MR act s
       (fun a s' c' => exists (Σ' : rts RT) (ms' : machine_state), GH RT Σ' ms' c' /\ False) c) ->
  GH RT Σ ms (rz_c0 asegs pc ph lim en inp) ->
  MR mm (cfg_model (rz_c0 asegs pc ph lim en inp)) ->
  unr_free step (act s) mm -> prog_free step nexit silent (act s) mm ->
  sinv step nexit silent (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil)) ->
  (forall tr, bh_traces (run_scfg rz_cfg (mkImage asegs pc ph) lim en inp) tr <->
              exists full, ttrace step nexit (act s) mm full /\ is_prefix tr full)
  /\ ~ bh_errors (run_scfg rz_cfg (mkImage asegs pc ph) lim en inp)
  /\ ~ bh_unmodeled (run_scfg rz_cfg (mkImage asegs pc ph) lim en inp).
Proof.
  intros step nexit silent MR RT St A act s Σ ms pc ph lim en inp mm HJM HG HMR Hu Hp Hs.
  apply (J_behavior asegs step nexit silent MR act s pc ph lim en inp mm); [| exact HMR| exact Hu| exact Hp| exact Hs].
  eapply J_mono; [exact (HJM _ HG)|]. intros a s' c' (Σ' & ms' & _ & []).
Qed.

(** rider R2 (the hole glue, named): GH is ASTA at the model predicate True, so any ASTA witness at a stronger model
    predicate (       's hs_startm_witness, at PMfd fds0 fs) weakens to it, by Lib/RzCPS.AST_conseq *)
Lemma GH_of_ASTA : forall (RT : rt_sig) (Σ : rts RT) (PMc : Model -> Prop) (ms : machine_state) (c : config),
  ASTA RT Σ PMc (eq ms) c -> GH RT Σ ms c.
Proof.
  intros RT Σ PMc ms c H. unfold GH, ASTA in *.
  eapply AST_conseq; [exact H| intros ms' Hm; exact Hm| intros mo (HA & _); split; [exact HA| exact Logic.I]].
Qed.
