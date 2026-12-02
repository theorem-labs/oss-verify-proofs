(** * Lib.ITreeInvS —                   (row 1 step 1, G2; unit-d       ,           s7).  NEW.
    Lib.ITreeInv's model-to-machine run lemma with a PREFIX-level Pick invariance in place of [pick_inv]:
    [ppick_inv t mo] says that at every Pick reachable from [t] at [mo], every complete trace of one choice is a PREFIX
    of a complete trace of any other choice that has one.  That is all the machine walk needs: at a Pick, the machine's
    own choice has some complete trace ([ITreeFO.ttrace_exists_cfg]), so the model trace's choice is covered by a
    longer trace of the machine's choice, and the observed traces are prefix-closed anyway.
    - [ttrace_star_pinv_cfg]: every complete model trace is a prefix of a trace the machine runs;
    - [impl_run_traces_pinv_cfg]: obs_trace_cfg = the prefixes of the complete model traces (ITreeInv's statement);
    - [ppick_inv_of_pick_inv]: ITreeInv's [pick_inv] implies it;
    - [ppick_inv_of_sinv]: W5D/ImplJA's [sinv] at the empty continuation implies it at the same step relation
      (through ImplJAProofs.tsem_ttrace and tsem_ext), which is how the plain tree's junk Picks are covered. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes ITreeFO ITreeInv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJAProofs.
(* kitfix4 alias stage: Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJAProofs expanded *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section ITreeInvS.

Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.

(** every complete trace of one choice is a prefix of a complete trace of any choice that has one *)
Fixpoint ppick_inv {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => forall rsp mo' evs, nstep n mo rsp mo' evs -> ppick_inv (k rsp) mo'
  | Pick k => (forall bs bs' full, ttrace nstep nexit (k bs) mo full ->
                 (exists f0, ttrace nstep nexit (k bs') mo f0) ->
                 exists full', ttrace nstep nexit (k bs') mo full' /\ is_prefix full full')
              /\ forall bs, ppick_inv (k bs) mo
  end.

Lemma ppick_inv_of_pick_inv : forall {R} (t : itree node R) mo,
  pick_inv node nstep nexit t mo -> ppick_inv t mo.
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo H; cbn in *.
  - exact I.
  - intros rsp mo' evs Hs. exact (IH rsp mo' (H rsp mo' evs Hs)).
  - destruct H as [Hsame Hrec]. split.
    + intros bs bs' full Hf _. exists full. split; [exact (Hsame bs bs' full Hf)| apply is_prefix_refl].
    + intros bs. exact (IH bs mo (Hrec bs)).
Qed.

Lemma ttrace_star_pinv_cfg : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe ->
  forall {R} (t : itree node R) Q ms mo full,
  ppick_inv t mo -> ttrace nstep nexit t mo full -> tree_at segs at_node nstep minv nsafe t Q ms mo ->
  exists full' c', is_prefix full full' /\ star_cfg segs cfg (mkCfg ms mo) full' c'.
Proof.
  intros NS R t. induction t as [r | n k IH | k IH]; intros Q ms mo full Hpi Hf HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - pose proof HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg cfg segs ms ms1 mo Hh (nsc_lazy _ _ _ _ _ _ _ _ NS mo Hinv) Hm) as Hs0.
    cbn in Hf. destruct Hf as [(code & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Hf' & ->)].
    + destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
      exists [ExitEv code (Fs.fs_observe (m_fs mo'))], (mkCfg ms1 mo'). split; [apply is_prefix_refl|].
      change [ExitEv code (Fs.fs_observe (m_fs mo'))] with ([] ++ [ExitEv code (Fs.fs_observe (m_fs mo'))]).
      eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
    + destruct (tree_at_step_cfg cfg node segs at_node nstep nexit minv nsafe NS n k Q ms1 mo rsp mo' evs
                  Hat Hk Hl Hh Hinv Hsf Hst) as [HT' Hss].
      destruct (IH rsp Q (nret ms1 rsp) mo' tr' (Hpi rsp mo' evs Hst) Hf' HT') as (full'' & c' & Hp & Hs').
      exists (evs ++ full''), c'. split; [apply is_prefix_app_l; exact Hp|].
      change (evs ++ full'') with ([] ++ (evs ++ full'')).
      eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
  - (* the machine's own choice [bs0] is live, and covers the model trace's choice up to a prefix *)
    destruct Hpi as [Hsame Hrec]. destruct Hf as [bs Hf].
    destruct (tree_at_pick node segs at_node nstep minv nsafe k Q ms mo HT) as [bs0 HT0].
    destruct (ttrace_exists_cfg cfg node segs at_node nstep nexit minv nsafe NS (k bs0) Q ms mo HT0) as [f0 Hf0].
    destruct (Hsame bs bs0 full Hf (ex_intro _ f0 Hf0)) as (full1 & Hf1 & Hp1).
    destruct (IH bs0 Q ms mo full1 (Hrec bs0) Hf1 HT0) as (full2 & c' & Hp2 & Hs2).
    exists full2, c'. split; [exact (is_prefix_trans _ _ _ Hp1 Hp2)| exact Hs2].
Qed.

(** [ITreeInv.impl_run_traces_inv_cfg] with [ppick_inv] for [pick_inv] *)
Theorem impl_run_traces_pinv_cfg : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe ->
  forall {R} (t : itree node R) Q ms mo,
  ppick_inv t mo ->
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr <->
             exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof.
  intros NS R t Q ms mo Hpi Ht Hl Hh Hinv Hsf tr.
  assert (HT : tree_at segs at_node nstep minv nsafe t Q ms mo) by (repeat split; assumption). split.
  - exact (impl_run_traces_sub_cfg cfg node segs at_node nstep nexit minv nsafe NS t Q ms mo Ht Hl Hh Hinv Hsf tr).
  - intros (full & Hf & Hp).
    destruct (ttrace_star_pinv_cfg NS t Q ms mo full Hpi Hf HT) as (full' & c' & Hp' & Hs).
    exists full', c'. split; [exact Hs| exact (is_prefix_trans _ _ _ Hp Hp')].
Qed.

End ITreeInvS.

(** W5D/ImplJA's [sinv] (over Lib/Nodes' nodes) at a continuation that is the empty trace set everywhere gives
    [ppick_inv] at the same step relation *)
Lemma ppick_inv_of_sinv : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (nexit : node -> Model -> word -> Model -> Prop) (silent : node -> Prop) {R} (t : itree node R) mo
    (K : R -> Model -> TSet),
  (forall r mo', t_eq (K r mo') t_nil) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.sinv nstep nexit silent t mo K -> ppick_inv node nstep nexit t mo.
Proof.
  intros nstep nexit silent R t. induction t as [r | n k IH | k IH]; intros mo K HK Hs;
    cbn [ppick_inv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.sinv] in *.
  - exact I.
  - destruct Hs as [_ Hrec]. intros rsp mo' evs Hst. exact (IH rsp mo' K HK (Hrec rsp mo' evs Hst)).
  - destruct Hs as [Hsame Hrec]. split; [| intros bs; exact (IH bs mo K HK (Hrec bs))].
    intros bs bs' full Hf (f0 & Hf0).
    (* tsem at K is tsem at the empty continuation, the prefixes of the complete traces *)
    assert (E : forall b tr0, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep nexit (k b) mo K tr0 <->
                              exists full1, ttrace nstep nexit (k b) mo full1 /\ is_prefix tr0 full1).
    { intros b tr0.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJAProofs.tsem_ext nstep nexit (k b) mo K (fun _ _ => t_nil) HK tr0) as E1.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJAProofs.tsem_ttrace nstep nexit R (k b) mo tr0) as E2.
      split; intros H0; [exact (proj1 E2 (proj1 E1 H0))| exact (proj2 E1 (proj2 E2 H0))]. }
    assert (H2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep nexit (k bs') mo K f0).
    { apply (proj2 (E bs' f0)). exists f0. split; [exact Hf0| apply is_prefix_refl]. }
    assert (H1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5D.ImplJA.tsem nstep nexit (k bs) mo K full).
    { apply (proj2 (E bs full)). exists full. split; [exact Hf| apply is_prefix_refl]. }
    exact (proj1 (E bs' full) (Hsame bs bs' (ex_intro _ f0 H2) full H1)).
Qed.
