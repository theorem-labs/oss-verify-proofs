(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDet.v,
   SHA-256 895a2e758ce0f6b1e4bd35b7c3fcfe23bda29130e3e12dd2c2aebbe4ad1f7c97, with the same code but for load lines. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling Image Stage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver Prog Canon ModelInv.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import ProgDetIface ProgDetLogic ProgDetNodes ProgDetMalloc ProgDetStdio ProgDetTarget ProgDetDriver.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
Definition Xcanon (sel : option bool) (argv : list (list Z)) (fs : Fs) (tr : list event) : Prop :=
  exists b, compat sel b /\ tr = ct_events fs (ctrace_of argv fs b).

Lemma ct_code_cases : forall argv fs b, ct_code (ctrace_of argv fs b) = 0 \/ ct_code (ctrace_of argv fs b) = 2.
Proof.
  intros argv fs b. unfold ctrace_of. destruct (negb _); [right; reflexivity|].
  destruct (if b then open_class _ fs else OCFail) as [| |data]; try (right; reflexivity).
  unfold file_trace, mkCT. repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; auto.
Qed.

Lemma exit_code_small : forall c, c = 0 \/ c = 2 -> exit_code c = Z_to_bv 64 c.
Proof. intros c [->| ->]; apply bv_eq; vm_compute; reflexivity. Qed.

Section Whole.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable rstage : Z.
Variable fs : Fs.
Variable argv : list (list Z).
Hypothesis Hargv : Forall (fun a => zlength a < 2^32) argv.

Let X := Xcanon sel argv fs.

Lemma startup_E : forall (P : assnE PState),
  (forall s mo tr mo', P s mo tr -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> P s mo' tr) ->
  mspecE sel X P startup (fun _ => P).
Proof.
  intros P HP. unfold startup.
  eapply mspecE_seq with (R := P); [|intros _; apply mspecE_ret; auto].
  apply msysE_node; [exact I| intros; apply nprog_set_tid|].
  intros s mo tr rsp mo' evs a H Hst _. destruct (stepR_set_tid sel mo rsp mo' evs Hst) as (-> & Hfd & Hfs).
  rewrite app_nil_r. eapply HP; eauto.
Qed.

Lemma exit_model_E : forall code,
  mspecE sel X (Qmain sel fs [] argv code) (exit_model Prog.io code) (fun _ _ _ _ => False).
Proof.
  intros code. unfold exit_model. apply mspecE_pointwise. intros s0 mo0 tr0 (b & Hb & Hcode & Hfs & Hl & Htr).
  eapply mspecE_seq.
  { eapply mspecE_pre; [apply (stdout_exit_flush_E ps_so set_so_ps sel X (fun _ _ => eq_refl) (fun mo => m_fs mo = fs) (ps_so s0) tr0 Hl)|].
    intros s mo tr (-> & -> & ->). unfold SoA. auto. }
  intros _. apply msysE_exit. intros s mo tr (Hfs' & ->). exists b. split; [exact Hb|].
  rewrite Htr, Hfs', Hcode, exit_code_small by apply ct_code_cases. unfold ct_events. cbn [app]. reflexivity.
Qed.

Lemma prog_with_E : forall (P0 : assnE PState),
  (forall s mo tr, P0 s mo tr -> m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = []) ->
  mspecE sel X P0 (prog_with rstage argv) (fun _ _ _ _ => False).
Proof.
  intros P0 HP0. unfold prog_with.
  eapply mspecE_seq with (R := fun s mo tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = []).
  { eapply mspecE_pre; [apply startup_E|exact HP0]. intros s mo tr mo' (H1 & H2 & H3 & H4) E1 E2. splits; congruence. }
  intros _. eapply mspecE_bind; [apply (main_model_E sel X rstage fs [] argv Hargv)|].
  intros code. apply exit_model_E.
Qed.

End Whole.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma prog_twfE : forall {CE__ : Ceiling} sel segs rstage argv mo,
  Forall (fun a => zlength a < 2^32) (argv_Z argv) -> m_fds mo = fds_std ->
  twfE sel (Xcanon sel (argv_Z argv) (m_fs mo)) (prog segs rstage argv) mo [] (fun _ _ _ => True).
Proof.
  intros CE sel segs rstage argv mo Hargv Hfd. unfold prog. apply twfE_ebind.
  eapply twfE_mono.
  - apply (prog_with_E sel rstage (m_fs mo) (argv_Z argv) Hargv (fun s mo' tr => s = ps_init (reservedZ segs) /\ mo' = mo /\ tr = [])).
    + intros s mo' tr (-> & -> & ->). splits; auto.
    + auto.
  - intros p mo' tr' [].
Qed.

Lemma run_ceiling_eq : forall segs pc ph en inp,
  in_va_size inp = Sv48 ->
  valid_entry (mkImage segs pc ph) en inp ->
  bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (run_ceiling en).
Proof.
  intros segs pc ph en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  cbn [en_sp]. unfold run_ceiling, sp_window_lo, sp_window_hi, stack_max_size in *. cbn [en_sp].
  rewrite ceiling_of_sp_eq; [reflexivity| lia| exact H3].
Qed.

Theorem prog_det_gen : forall segs rstage pc ph lim,
  segs_ok segs ->
  prog_no_enomem_stmt segs rstage pc ph lim ->
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  forall tr, tree_traces (the_prog segs rstage inp en) (mo0 segs lim en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof.
  intros segs rstage pc ph lim Hsegs Hne en inp Hve Hvi tr.
  pose proof (prog_model_ok (CE__ := run_ceiling en) segs rstage pc ph lim en inp Hsegs Hve Hvi
                (run_ceiling_eq segs pc ph en inp (vie_va_size _ Hvi) Hve)) as [Hl Hs].
  pose proof (Hne en inp Hve Hvi) as Hne'. unfold the_prog in *.
  set (t := @prog (run_ceiling en) segs rstage (in_argv inp)) in *.
  set (mo := mo0 segs lim en inp) in *.
  assert (HPn : tsafe nstep Pn t mo) by (apply tsafe_Pn; [exact Hs| exact Hne'| apply mo0_minv; exact (valid_input_either_channel_reader inp Hvi)| apply mo0_not_halted]).
  assert (Hargv : Forall (fun a => zlength a < 2^32) (argv_Z (in_argv inp))) by (apply argv_Z_short; exact (proj1 Hvi)).
  (* port727 (a worker): TopLevel.mo0 is now with_vdso of init_model (the vDSO draw, Run.init_config); with_vdso keeps
     the fd and fs subsystems, so both facts hold by conversion, as m_fds_init_model / m_fs_init_model themselves do *)
  assert (Hfd : m_fds mo = fds_std) by (unfold mo, TopLevel.mo0; reflexivity).
  assert (Hfs : m_fs mo = in_fs inp) by (unfold mo, TopLevel.mo0; reflexivity).
  split.
  - intros (full & Hfull & Hp).
    apply ttrace_split in Hfull. destruct Hfull as [Hx|(r & mo' & Hpath)]; [|exfalso; exact (Hl _ _ _ Hpath)].
    pose proof (texit_nstep_stepR t mo full HPn Hx) as HxR.
    pose proof (twfE_texit None _ t mo [] _ full (prog_twfE (CE__ := run_ceiling en) None segs rstage (in_argv inp) mo Hargv Hfd) HxR) as (b & _ & E).
    cbn [app] in E. rewrite Hfs in E. apply canonT_iff. exists b. rewrite <- E. exact Hp.
  - intros Hc. apply canonT_iff in Hc. destruct Hc as (ok & Hp).
    pose proof (prog_twfE (CE__ := run_ceiling en) (Some ok) segs rstage (in_argv inp) mo Hargv Hfd) as Htw.
    destruct (twfE_exists (Some ok) _ t mo [] _ Htw HPn Hl) as (full & Hx).
    pose proof (twfE_texit (Some ok) _ t mo [] _ full Htw Hx) as (b & Hb & E).
    rewrite (Hb ok eq_refl) in E. cbn [app] in E. rewrite Hfs in E.
    exists full. split; [apply ttrace_split; left; exact (texit_stepR_nstep (Some ok) t mo full Hx)|]. rewrite E. exact Hp.
Qed.

(* [comment removed for export] *)
Theorem prog_det :
  prog_no_enomem_stmt psegs pstage Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs source_alloc_limit ->
  forall en inp,
    valid_entry (mkImage psegs Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs) en inp ->
    valid_input_either inp ->
  forall tr, tree_traces (the_prog psegs pstage inp en) (mo0 psegs source_alloc_limit en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof. intros Hne. apply prog_det_gen; [exact segs_ok_psegs| exact Hne]. Qed.

(* [comment removed for export] *)
Theorem prog_det_U :
  prog_no_enomem_stmt usegs ustage Tgt_example_large_fuzzer_ubsan.M.init_pc Tgt_example_large_fuzzer_ubsan.M.phdrs target_alloc_limit ->
  forall en inp,
    valid_entry (mkImage usegs Tgt_example_large_fuzzer_ubsan.M.init_pc Tgt_example_large_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input_either inp ->
  forall tr, tree_traces (the_prog usegs ustage inp en) (mo0 usegs target_alloc_limit en inp) tr
             <-> canonT (argv_Z (in_argv inp)) (in_fs inp) tr.
Proof. intros Hne. apply prog_det_gen; [exact segs_ok_usegs| exact Hne]. Qed.

(* [comment removed for export] *)
Corollary trees_equiv_of_no_enomem :
  prog_no_enomem_stmt psegs pstage Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs source_alloc_limit ->
  prog_no_enomem_stmt usegs ustage Tgt_example_large_fuzzer_ubsan.M.init_pc Tgt_example_large_fuzzer_ubsan.M.phdrs target_alloc_limit ->
  forall (enP enU : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs) enP inp ->
    valid_entry (mkImage usegs Tgt_example_large_fuzzer_ubsan.M.init_pc Tgt_example_large_fuzzer_ubsan.M.phdrs) enU inp ->
    valid_input_either inp ->
    trace_equiv (tree_traces (the_prog psegs pstage inp enP) (mo0 psegs source_alloc_limit enP inp))
                (tree_traces (the_prog usegs ustage inp enU) (mo0 usegs target_alloc_limit enU inp)).
Proof.
  intros HP HU enP enU inp HvP HvU Hvi tr.
  rewrite (prog_det HP enP inp HvP Hvi tr). rewrite (prog_det_U HU enU inp HvU Hvi tr). reflexivity.
Qed.

(* [comment removed for export] *)
