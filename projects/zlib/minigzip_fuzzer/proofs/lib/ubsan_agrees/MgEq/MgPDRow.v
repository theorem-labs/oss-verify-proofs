(** * MgEq.MgPDRow — an image's traces at the row's configuration are canonical, from a word spec of its program
    tree, with errno words (       , 2026-11-03; S4, gzio's GzEq/PDRow)

    [row_of_twfW] is MgEq/MgEqStmt's row shape ([CANON_ROW]) for one entry and input, from:
    - the tree's refinement and safety (what [TopLevel.run_of_tree] takes: [impl] at the image's start, the leaves
      unreachable, [tsafe] at [nsafe]), and [tsafe] at a node fact [ne] (gzio's was submission 5's [no_enomemG]; here
      it is a section variable, which S9 fixes for minigzip);
    - the word spec: for every errno word [w], every exit along a path that follows [w] is the canonical trace at [w]
      ([ct_of w]).  Unlike gzio's, the driver's own open is not a separate [ok] bit: it is the word's first letter.
    Machine to canon: a machine trace is a prefix of a whole tree trace ([impl_run_traces_sub_cfg]), which follows the
    word of its own letters ([MgWordRun.ttrace_wtraceE]), so it is an exit of [twfW] ([MgPDW.twfW_wtexit]).  Canon to
    machine: the word [w] has a whole machine run ([MgWordRun.word_runE]), whose trace is again an exit of [twfW],
    hence the canonical trace at [w].  No error: [impl_run_safe2_cfg].  [tsafe_Pn] is gzio's PDNodes [tsafe_PnG] at
    any [ne].
    mgz-w (2026-11-19, the c0dd model; gz-st EA's BUILT PlainE0/GzEq/PDRow): the run reads every step against the
    run's list, the image's segments then the vDSO pair ([TopLevel.run_scfg_eq]); the tree over the image's list
    is carried there by [TopLevel.impl_lift], and the initial model's invariant needs the launch's channel reader
    ([TopLevel.mo0_minv]), the one new premise. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree ITreeFO Nodes RegsEquiv RegsEquivFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgWordRun MgPDW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** lps's model invariant and halting flag along a tree that is safe at [nsafe] and at [ne] (PDNodes' [tsafe_PnG]). *)
Lemma tsafe_Pn : forall (ne : node -> Model -> Prop) {R} (t : itree node R) mo,
  tsafe nstep nsafe t mo -> tsafe nstep ne t mo -> minv mo -> m_halted mo = None -> tsafe nstep (Pn ne) t mo.
Proof.
  intros ne R t. induction t as [r0|n k IH|k IH]; intros mo H1 H2 Hmi Hh; cbn in *; [exact I| |].
  - destruct H1 as [Hs1 Hk1]. destruct H2 as [Hs2 Hk2].
    split; [split; [exact Hs1| split; [exact Hs2| split; assumption]]|].
    intros rsp mo' evs Hst. destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hs1 Hst) as [Hh' Hmi'].
    apply IH; eauto.
  - intros bs. apply IH; auto.
Qed.

Section Row.
Variable ne : node -> Model -> Prop.
(** The canonical trace at a word (S3's [ctrace_of] at argv and the file system). *)
Variable ct_of : rword -> option ctraceM.

Definition Xw (w : rword) (tr : list event) : Prop :=
  exists ct, ct_of w = Some ct /\ tr = cm_events ct.

Definition canon_of (tr : list event) : Prop :=
  exists w ct, ct_of w = Some ct /\ is_prefix tr (cm_events ct).

Theorem row_of_twfW : forall segs pc ph lim en inp {R} (t : itree node (exc R)) Q P,
  launch_ok inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  tsafe nstep ne t (mo0 segs lim en inp) ->
  (forall w, twfW ne (Xw w) t (mo0 segs lim en inp) w [] P) ->
  (forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp) tr <-> canon_of tr)
  /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros segs pc ph lim en inp R t Q P Hrdr Himpl Hl Hs Hne Htw. rewrite run_scfg_eq. cbn [bh_traces bh_errors].
  (* the c0dd model (gz-st EA's PDRow): the tree over [segs], carried to the run's list [vs] = [segs ++ tail] *)
  match goal with |- context [reaches_error_cfg (segs ++ ?tl) _ _] => set (tail := tl) in * end.
  pose proof (impl_lift segs tail t Q (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. clear Himpl.
  set (vs := segs ++ tail) in *.
  set (mo := mo0 segs lim en inp) in *.
  set (ms := init_ms vs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) in *.
  assert (Hmi : minv mo) by (apply mo0_minv; exact Hrdr).
  assert (HPn : tsafe nstep (Pn ne) t mo) by (apply tsafe_Pn; [exact Hs| exact Hne| exact Hmi| apply mo0_not_halted]).
  assert (HT : tree_at vs (at_node vs) nstep minv nsafe t
                 (fun r ms' => exists msp, ms' = set_rom (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common.PropExec.seg_rom vs) msp /\ Q r msp) ms mo).
  { split; [exact Himpl'|]. split; [exact Hl|]. split; [apply mo0_not_halted|]. split; [exact Hmi| exact Hs]. }
  pose proof (nodes_sound_fo vs) as NS.
  destruct (init_behaviour_eqv_cfg vs alloc_forced_cfg pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp mo)
    as (Htr & Herr & _ & _).
  change (init_ms vs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) with ms in Htr, Herr.
  split.
  - intros tr. rewrite (Htr tr). split.
    + intros Hobs.
      destruct (impl_run_traces_sub_cfg alloc_forced_cfg node vs (at_node vs) nstep nexit minv nsafe NS t _ ms mo
                  Himpl' Hl (mo0_not_halted _ _ _ _) Hmi Hs tr Hobs) as (full & Hf & Hp).
      destruct (ttrace_wtraceE t mo full Hf) as (w & Hw).
      pose proof (twfW_wtexit ne (Xw w) t mo w [] P full (Htw w) HPn (wtraceE_wtexit t mo w full Hl Hw)) as Hx.
      destruct Hx as (ct & Hct & Efull). cbn [app] in Efull.
      exists w, ct. split; [exact Hct|]. rewrite <- Efull. exact Hp.
    + intros (w & ct & Hct & Hp).
      destruct (word_runE vs t _ ms mo w HT) as (full & c' & Hstar & Hw).
      pose proof (twfW_wtexit ne (Xw w) t mo w [] P full (Htw _) HPn (wtraceE_wtexit t mo _ full Hl Hw)) as Hx.
      destruct Hx as (ct' & Hct' & Efull). cbn [app] in Efull. rewrite Hct in Hct'.
      injection Hct' as <-. exists full, c'. split; [exact Hstar|]. rewrite Efull. exact Hp.
  - rewrite Herr.
    exact (impl_run_safe2_cfg alloc_forced_cfg node vs (at_node vs) nstep nexit minv nsafe NS t _ ms mo
             Himpl' Hl (mo0_not_halted _ _ _ _) Hmi Hs).
Qed.

End Row.
