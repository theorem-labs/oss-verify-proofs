(** * W5D.RzMustExitA —                   (the ASan halts row's core, H1:               price).  NEW.
    Termination from realization.  AS/ShapeAlg's [realizes] is INDUCTIVE (rz_node: every successor realized; rz_halt:
    halted; rz_conseq), so a realized configuration must exit, given that its trace set never shows a kill and shows
    exit codes only in S:
      [realizes_must_exit] : realizes segs c T -> no_kill T -> codes_in S T -> halt_ok S c ->
                             must_exit_in_at_cfg rz_cfg segs S c
    (realizes' node_ok reads the CONFIGURED step relation sstep_cfg at FO.RzCfg.rz_cfg = alloc_forced_cfg, so the
    conclusion is the configured must-exit at rz_cfg; FOCore.halts_core_mono moves it to any cfg <= rz_cfg.)
    lps's [sstep_cfg_next_halts_by_exit] names the only two ways into a halted configuration (an ExitEv step,
    killed = None; a KillEv step), and realizes_nonempty puts each step's events into a trace of T.
    [srealizes_must_exit] is the same for AS/SpinAlg's srealizes (       's start-up states it). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO.RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.
Import ListNotations.
(* kitfix4 alias stage: Module SA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg expanded *)
(* kitfix4 alias stage: Module SPA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg expanded *)

Section RzME.
Variable segs : list Segment.
Variable S : list word.

Definition no_kill (T : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet) : Prop := forall tr, T tr -> forall sig fs, ~ In (KillEv sig fs) tr.
Definition codes_in (T : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet) : Prop := forall tr, T tr -> forall code fs, In (ExitEv code fs) tr -> In code S.
Definition halt_ok (c : config) : Prop :=
  forall code, m_halted (cfg_model c) = Some code -> In code S /\ m_killed (cfg_model c) = None.

Theorem realizes_must_exit : forall c T, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.realizes segs c T -> no_kill T -> codes_in T -> halt_ok c ->
  must_exit_in_at_cfg RzCfg.rz_cfg segs S c.
Proof.
  intros c T H. induction H as [c I evs nx T i0 Hnode Hcert Hcont IH | c Hh | c T T' H IH Heq]; intros NK CI HO.
  - destruct Hnode as (Hall & Hex).
    assert (Hh : m_halted (cfg_model c) = None) by exact (sstep_cfg_not_halted _ _ _ _ _ (Hall i0)).
    assert (Hbr : forall i tr, T i tr -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_alt (fun j => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_emit (evs j) (T j)) (evs i ++ tr)).
    { intros i tr Ht. exists i. right. exists tr. split; [reflexivity| exact Ht]. }
    apply must_exit_in_at_cfg_running; [exact Hh | exists (evs i0), (SNext (nx i0)); exact (Hall i0) | |].
    + intros e He. destruct (Hex e SError He) as (i & _ & E). discriminate E.
    + intros e c' Hs. destruct (Hex e (SNext c') Hs) as (i & -> & E). injection E as ->.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.realizes_nonempty segs _ _ (Hcont i)) as N0.
      apply (IH i).
      * intros tr Ht sig fs Hin. exact (NK (evs i ++ tr) (Hbr i tr Ht) sig fs (in_or_app _ _ _ (or_intror Hin))).
      * intros tr Ht code fs Hin. exact (CI (evs i ++ tr) (Hbr i tr Ht) code fs (in_or_app _ _ _ (or_intror Hin))).
      * intros code Hc.
        destruct (sstep_cfg_next_halts_by_exit segs RzCfg.rz_cfg c (evs i) (nx i) (Hall i))
          as [Hn | [(evs0 & code' & Ee & Hc' & Hk) | (evs0 & sig & Ee & Hk)]].
        -- rewrite Hn in Hc. discriminate Hc.
        -- rewrite Hc in Hc'. injection Hc' as <-. split; [| exact Hk].
           apply (CI (evs i ++ []) (Hbr i [] N0) code (Fs.fs_observe (m_fs (cfg_model (nx i))))).
           rewrite app_nil_r, Ee. apply in_or_app. right. left. reflexivity.
        -- exfalso. apply (NK (evs i ++ []) (Hbr i [] N0) sig (Fs.fs_observe (m_fs (cfg_model (nx i))))).
           rewrite app_nil_r, Ee. apply in_or_app. right. left. reflexivity.
  - destruct (m_halted (cfg_model c)) as [code|] eqn:E; [| exfalso; apply Hh; first [reflexivity | exact E]].
    assert (HO' : In code S /\ m_killed (cfg_model c) = None) by (apply HO; first [exact E | reflexivity]).
    destruct HO' as (Hin & Hk).
    eapply must_exit_in_at_cfg_halted; [exact E | exact Hin | exact Hk].
  - apply IH.
    + intros tr Ht. apply NK. apply Heq. exact Ht.
    + intros tr Ht. apply CI. apply Heq. exact Ht.
    + exact HO.
Qed.

Corollary srealizes_must_exit : forall c T, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.srealizes segs c T -> no_kill T -> codes_in T -> halt_ok c ->
  must_exit_in_at_cfg RzCfg.rz_cfg segs S c.
(*            (   ): by its own induction (SpinAlg.realizes_of_srealizes now needs a certificate on every
   config); the proof is realizes_must_exit's, node for node *)
Proof.
  intros c T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros NK CI HO.
  - destruct Hnode as (Hall & Hex).
    assert (Hh : m_halted (cfg_model c) = None) by exact (sstep_cfg_not_halted _ _ _ _ _ (Hall i0)).
    assert (Hbr : forall i tr, T i tr -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_alt (fun j => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_emit (evs j) (T j)) (evs i ++ tr)).
    { intros i tr Ht. exists i. right. exists tr. split; [reflexivity| exact Ht]. }
    apply must_exit_in_at_cfg_running; [exact Hh | exists (evs i0), (SNext (nx i0)); exact (Hall i0) | |].
    + intros e He. destruct (Hex e SError He) as (i & _ & E). discriminate E.
    + intros e c' Hs. destruct (Hex e (SNext c') Hs) as (i & -> & E). injection E as ->.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.srealizes_nonempty segs _ _ (Hcont i)) as N0.
      apply (IH i).
      * intros tr Ht sig fs Hin. exact (NK (evs i ++ tr) (Hbr i tr Ht) sig fs (in_or_app _ _ _ (or_intror Hin))).
      * intros tr Ht code fs Hin. exact (CI (evs i ++ tr) (Hbr i tr Ht) code fs (in_or_app _ _ _ (or_intror Hin))).
      * intros code Hc.
        destruct (sstep_cfg_next_halts_by_exit segs RzCfg.rz_cfg c (evs i) (nx i) (Hall i))
          as [Hn | [(evs0 & code' & Ee & Hc' & Hk) | (evs0 & sig & Ee & Hk)]].
        -- rewrite Hn in Hc. discriminate Hc.
        -- rewrite Hc in Hc'. injection Hc' as <-. split; [| exact Hk].
           apply (CI (evs i ++ []) (Hbr i [] N0) code (Fs.fs_observe (m_fs (cfg_model (nx i))))).
           rewrite app_nil_r, Ee. apply in_or_app. right. left. reflexivity.
        -- exfalso. apply (NK (evs i ++ []) (Hbr i [] N0) sig (Fs.fs_observe (m_fs (cfg_model (nx i))))).
           rewrite app_nil_r, Ee. apply in_or_app. right. left. reflexivity.
  - destruct (m_halted (cfg_model c)) as [code|] eqn:E; [| exfalso; apply Hh; first [reflexivity | exact E]].
    assert (HO' : In code S /\ m_killed (cfg_model c) = None) by (apply HO; first [exact E | reflexivity]).
    destruct HO' as (Hin & Hk).
    eapply must_exit_in_at_cfg_halted; [exact E | exact Hin | exact Hk].
  - apply IH.
    + intros tr Ht. apply NK. apply Heq. exact Ht.
    + intros tr Ht. apply CI. apply Heq. exact Ht.
    + exact HO.
Qed.

(** a running configuration is halt_ok *)
Lemma halt_ok_running : forall c, m_halted (cfg_model c) = None -> halt_ok c.
Proof. intros c H code E. rewrite H in E. discriminate E. Qed.
End RzME.
