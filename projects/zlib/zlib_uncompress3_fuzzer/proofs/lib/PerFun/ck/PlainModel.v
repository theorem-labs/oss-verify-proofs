(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/TopLevel.v (lines 520-557: run_of_tree, here
   must_exit_of_tree, with a halting conclusion and its proof changed to match) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainClosed.v (lines 17-21: the
   statement of plain_impl_closed, here tree_walk_stmt over any image, with plain_walk_stmt and ubsan_walk_stmt its two
   instances), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other lemmas are new; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   4 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/PlainModel.v, SHA-256
   86f329ef7c003893114aca0c9a8ff04608c5c8b3b67197e79a4488ca9ef33ddb and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/TopLevel.v, SHA-256
   4920b045cd8c201ccb33f17176f1ddcfe54c96b7d923c59f5b56bf2a7dc8dd06 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ITree.v, SHA-256
   f6f29d0ab8a1b8a36e0d41c34976aa96c99f40cb2976f6f95fa189f8bc3e5dce; what one whole-program walk gives; run_of_ctree and
   must_exit_of_ctree follow run_of_tree, implC_lift follows impl_lift, for a tree with choices; names of files that are
   joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/PlainModel.v,
   SHA-256 efc5e5a4f110efe759816e823be19ac2c86c8ad0f97ee5a841c6396b6d61dd92; with the module paths of this target. *)
(** * ck/PlainModel: what one whole-program walk gives, for the plain and the UBSan build

    [tree_walk_stmt]: the image implements the program's model ([Spec/CRSimAnd7More.ProgC.progC_tree]), a choice tree.
    It takes every answer of the kernel, so it names no budget and no setting of the environment.  [plain_walk_stmt] and
    [ubsan_walk_stmt] are its two instances.

    From such a walk, on an image with [ModelGame.small_image], for every budget from 2 GiB:
    - [walk_traces]: the run has the traces of the model, with its choices closed in any way, and reaches no error;
    - [walk_must_exit]: the run ends in an exit whose code is in [S], if the model's exits have their codes in [S].
    [run_of_ctree] and [must_exit_of_ctree] follow [TopLevel.run_of_tree]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad
  Specs Vdso Run.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes RegsEquivAnd2More ITreeFOAndRegsEquivFO CTree CTreeGame.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Exec ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
    RegsEquivAnd2More.RegsEquiv
    ITreeFOAndRegsEquivFO.ITreeFO CTree
    CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require InitMem.
Import InitMem ITreeFOAndRegsEquivFO.RegsEquivFO.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More.
Import CRSimAnd7More.ProgC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require Import UImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import CTreeRun ModelGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import ListNotations.
Open Scope Z_scope.

(** ** The run of an image that implements a choice tree *)

(** The run's segment list has the vDSO pair behind the image's segments. *)
Lemma implC_lift : forall segs tail {R} (c : ctree node R) (Q : R -> machine_state -> Prop) ms,
  Forall (fun s => seg_executable s = false) tail ->
  implC segs (at_node segs) c Q ms ->
  implC (segs ++ tail) (at_node (segs ++ tail)) c
        (fun r ms' => exists msp, ms' = set_rom (seg_rom (segs ++ tail)) msp /\ Q r msp)
        (set_rom (seg_rom (segs ++ tail)) ms).
Proof.
  intros segs tail R c. induction c as [r | n k IH | a IHa b IHb]; intros Q ms NX H; cbn [implC] in H |- *.
  - exact (evt_lift segs tail _ _ ms NX H).
  - eapply evt_mono; [exact (evt_lift segs tail (seg_rom (segs ++ tail)) _ ms NX H) |].
    intros ms' (msp & -> & Hat & Hk). split; [apply at_node_lift; exact Hat |].
    intros rsp. rewrite nret_set_rom. apply IH; [exact NX | apply Hk].
  - eapply evt_mono; [exact (evt_lift segs tail (seg_rom (segs ++ tail)) _ ms NX H) |].
    intros ms' (msp & -> & [HI | HI]); [left; apply IHa | right; apply IHb]; assumption.
Qed.

(** At any setting [cfg] of the environment, with [step] the model's step there. *)
Section Start.
Context {R : Type} (cfg : SpuriousCfg) (step : node -> Model -> resp -> Model -> list event -> Prop)
  (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z) (c : ctree node R)
  (Q : R -> machine_state -> Prop) (en : ExecEntry) (inp : ProcInput).
Hypothesis NS : forall ss, node_sound_cfg cfg node ss (at_node ss) step nexit minv nsafe.
Hypothesis VE : valid_entry (mkImage segs pc ph) en inp.
Hypothesis VI : valid_input_either inp.
Hypothesis IMPL : implC segs (at_node segs) c Q (ms0 segs pc ph en inp).
Hypothesis SAFE : forall D, leaves_unreachable_m step (res D [] c) (mo0 segs lim en inp)
                            /\ tsafe step nsafe (res D [] c) (mo0 segs lim en inp).

Local Notation VV := (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)).

Lemma cat_start : exists Q', cat node (segs ++ VV) (at_node (segs ++ VV)) step minv nsafe c Q'
  (init_ms (segs ++ VV) pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) (mo0 segs lim en inp).
Proof using VE VI IMPL SAFE. ltac2:(PinC.pin_clear [@VE; @VI; @IMPL; @SAFE]).
  eexists. split; [| split; [| split]].
  - pose proof (implC_lift segs VV c Q (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) IMPL) as H.
    rewrite set_rom_ms0 in H. exact H.
  - apply (call_of_res _ _ _ _ []). intros D. destruct (SAFE D) as [HL HS].
    pose proof (tall_and _ _ _ _ _ _ _ (tall_tsafe _ _ _ _ HS) (tall_leaves _ _ _ HL)) as H.
    revert H. generalize (res D [] c) (mo0 segs lim en inp). clear.
    intros t. induction t as [r | n k IH]; intros mo H; [exact (proj2 H) |].
    destruct H as [[Hn _] Hk]. split; [exact Hn |]. intros rsp mo' evs Hst. exact (IH rsp mo' (Hk _ _ _ Hst)).
  - apply mo0_not_halted.
  - exact (mo0_minv segs pc ph lim en inp VE (valid_input_either_va_size _ VI) (valid_input_either_reader _ VI)).
Qed.

Theorem must_exit_of_ctree : forall S,
  call step (exits_ok node nexit S) (fun _ _ => True) c (mo0 segs lim en inp) ->
  must_exit_in_scfg cfg S (mkImage segs pc ph) lim en inp.
Proof using NS VE VI IMPL SAFE. ltac2:(PinC.pin_clear [@NS; @VE; @VI; @IMPL; @SAFE]).
  intros S HS. destruct cat_start as (Q' & HA).
  pose proof (crun_must_exit _ _ _ _ _ _ _ _ (NS (segs ++ VV)) S c Q' _ _ HS HA) as H.
  pose proof (must_exit_in_at_cfg_init_ms _ cfg S pc ph _ _ _ inp _ H) as H'.
  clear H HA HS IMPL SAFE VE. destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg].
  unfold mo0 in H'. cbn [en_sp en_mmap_base en_draw en_brk] in H'.
  rewrite <- (run_segments_reserved segs inp sp mb) in H'. exact H'.
Qed.
End Start.

Section Run.
Context {R : Type} (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z) (c : ctree node R)
  (Q : R -> machine_state -> Prop) (en : ExecEntry) (inp : ProcInput).
Hypothesis VE : valid_entry (mkImage segs pc ph) en inp.
Hypothesis VI : valid_input_either inp.
Hypothesis IMPL : implC segs (at_node segs) c Q (ms0 segs pc ph en inp).
Hypothesis SAFE : forall D, leaves_unreachable_m nstep (res D [] c) (mo0 segs lim en inp)
                            /\ tsafe nstep nsafe (res D [] c) (mo0 segs lim en inp).

Local Notation VV := (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)).

Theorem run_of_ctree :
  (forall full, angel nstep nexit c (mo0 segs lim en inp) full Kend -> demon nstep nexit c (mo0 segs lim en inp) full
    Kend) ->
  (forall D, trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp))
                         (tree_traces (res D [] c) (mo0 segs lim en inp)))
  /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof using VE VI IMPL SAFE. ltac2:(PinC.pin_clear [@VE; @VI; @IMPL; @SAFE]).
  intros GAME. rewrite run_scfg_eq. cbv zeta. cbn [bh_traces bh_errors].
  destruct (init_behaviour_eqv_cfg (segs ++ VV) alloc_forced_cfg pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp
              (mo0 segs lim en inp)) as (Htr & Herr & _ & _).
  destruct (cat_start nstep segs pc ph lim c Q en inp VE VI IMPL SAFE) as (Q' & HA).
  pose proof (nodes_sound_fo (segs ++ VV)) as NS. split.
  - intros D tr. rewrite (Htr tr). unfold tree_traces. split.
    + intros H. destruct (crun_angel _ _ _ _ _ _ _ _ NS c Q' _ _ tr HA H) as (full & Hf & Hp).
      exists full. split; [| exact Hp]. apply tends_ttrace. exact (demon_res _ _ _ D [] _ _ _ (GAME _ Hf)).
    + intros (full & Hf & Hp). apply tends_ttrace in Hf. apply res_angel in Hf.
      exact (demon_crun _ _ _ _ _ _ _ _ NS c Q' _ _ full tr HA (GAME _ Hf) Hp).
  - rewrite Herr. exact (crun_safe _ _ _ _ _ _ _ _ NS c Q' _ _ HA).
Qed.
End Run.

(** ** The walk statement, and what it gives *)

Definition tree_walk_stmt (segs : list Segment) (pc : N) (ph : PhdrInfo) (rs : Z) : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    implC segs (at_node segs) (progC_tree segs rs inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
          (ms0 segs pc ph en inp).

Theorem walk_traces : forall segs pc ph rs, small_image segs -> tree_walk_stmt segs pc ph rs ->
  forall lim D, 2 ^ 31 <= lim -> forall en inp,
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp))
              (tree_traces (progD D segs rs inp en) (mo0 segs lim en inp))
  /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros segs pc ph rs HS W lim D Hlim en inp He Hi.
  destruct (run_of_ctree segs pc ph lim (progC_tree segs rs inp en) _ en inp He Hi (W en inp He Hi)) as [H1 H2].
  - intros D'. rewrite res_progC_tree. exact (small_model_ok segs pc ph lim D' rs en inp HS Hlim He Hi).
  - exact (game_self segs pc ph lim rs en inp HS Hlim He Hi).
  - split; [| exact H2]. rewrite <- res_progC_tree. exact (H1 D).
Qed.

Theorem walk_must_exit : forall segs pc ph rs S, small_image segs -> tree_walk_stmt segs pc ph rs ->
  forall lim, 2 ^ 31 <= lim -> forall en inp,
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  call nstep (exits_ok node nexit S) (fun _ _ => True) (progC_tree segs rs inp en) (mo0 segs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros segs pc ph rs S HS W lim Hlim en inp He Hi HC.
  apply (must_exit_of_ctree alloc_forced_cfg nstep segs pc ph lim (progC_tree segs rs inp en) _ en inp nodes_sound_fo He
    Hi
           (W en inp He Hi)); [| exact HC].
  intros D'. rewrite res_progC_tree. exact (small_model_ok segs pc ph lim D' rs en inp HS Hlim He Hi).
Qed.

(** ** The two builds *)

(** What the plain walk gives (proved in ck/PlainWalkToday.v). *)
Definition plain_walk_stmt : Prop := tree_walk_stmt psegs p_init_pc p_phdrs PREAD_STAGE.

Lemma plain_is : Images.plain = mkImage psegs p_init_pc p_phdrs.
Proof. reflexivity. Qed.

(** What the UBSan walk gives (proved in ck/UbsanWalk.v). *)
Definition ubsan_walk_stmt : Prop := tree_walk_stmt usegs u_init_pc u_phdrs UREAD_STAGE.

Lemma ubsan_is : Images.ubsan = mkImage usegs u_init_pc u_phdrs.
Proof. reflexivity. Qed.
