(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MStdio MOwn MDriver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.
Variable rstage : Z.

Section MainMF.
(** The harness, called as [main_model] calls it: the config byte, then the payload. *)
Variable run : Z -> list Z -> Monad.M GSt Z.
Variable fsinv : Fs.Fs -> Prop.

(** [MDriver]'s [Hrun] over [nstep]. *)
Hypothesis Hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run cfg payload) (fun _ => lownA own_w X).

(** GzInst/GzProg's [prog_with_g] / [prog_g] with [run] for the harness. *)
Definition prog_with_run (argv : list (list Z)) : Monad.M GSt Empty_set :=
  mbind startup_g (fun _ =>
  mbind (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (fun code =>
  exit_model io_g code)).

Definition prog_run (segs : list Segment) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  ebind (prog_with_run (argv_Z argv) (gs_init segs mo)) (fun p => match fst p : Empty_set with end).

Lemma main_model_spec_mf : forall X FS argv, fsinv FS ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec (own_k X md_fds0 FS)
        (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv)
        (fun _ s mo => exists X', own_w X' s mo).
Proof.
  intros X FS argv Hfs Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_if; intros Hlen2.
  { eapply mspec_seq; [apply (s_diag_R (own_k X md_fds0 FS) (DUsage (nth 0 argv [])) (Hnth 0%nat))|].
    intros _. apply mspec_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspec_bind; [apply read_all_spec_g; [apply Hnth| exact Hp1]|].
  intros [|buf content]; cbn beta iota; [apply mspec_ret; intros s mo H; exact H|].
  apply mspec_pure. intros [Hlen Hby].
  apply mspec_if; intros _.
  { eapply mspec_seq; [apply (s_diag_R (own_k (buf :: X) md_fds0 FS) DShortHdr I)|]. intros _.
    eapply mspec_seq; [apply drv_free_g_spec_k|]. intros _. apply mspec_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  apply mspec_if; intros _.
  { eapply mspec_seq; [apply (s_diag_R (own_k (buf :: X) md_fds0 FS) DCfgOverrun I)|]. intros _.
    eapply mspec_seq; [apply drv_free_g_spec_k|]. intros _. apply mspec_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  eapply mspec_seq; [apply mspec_ret; intros s mo H; exact H|]. intros _.
  eapply mspec_seq;
    [eapply mspec_pre; [eapply Hrun; [exact Hfs| apply md_forall_skipn; exact Hby]|
                        intros s mo [H HG]; split; [exists []; exact H| exact HG]]|].
  intros status.
  eapply mspec_seq with (R := lownA own_w (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_ret; intros s mo H; exact H].
    eapply mspec_seq; [apply mspec_ret; intros s mo H; exact H|]. intros n. apply mspec_ret.
    intros s mo H; exact H. }
  intros status'. unfold lownA. apply mspec_exI. intros Y.
  eapply mspec_seq.
  { eapply mspec_pre; [apply (drv_free_w (Y ++ X) buf)|]. intros s mo Ho.
    eapply own_w_perm; [| exact Ho]. apply Permutation_sym, Permutation_middle. }
  intros _. apply mspec_ret. intros s mo Ho. exists (Y ++ X). exact Ho.
Qed.

Lemma prog_with_spec_mf : forall FS argv, fsinv FS ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec (own_k [] md_fds0 FS) (prog_with_run argv) (fun _ _ _ => False).
Proof.
  intros FS argv Hfs Hargv Hpaths. unfold prog_with_run.
  eapply mspec_bind; [apply startup_spec_k|]. intros u.
  eapply mspec_bind; [apply (main_model_spec_mf [] FS argv Hfs Hargv Hpaths)|]. intros code.
  apply exit_model_spec_g.
Qed.

(** gzio_fuzzer's program model, with the harness [run], is safe over [nstep] (the may-fail configuration). *)
Theorem prog_run_model_ok_mf : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep (prog_run segs mo (in_argv inp)) mo
  /\ tsafe nstep nsafe (prog_run segs mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hve Hvi Hfs Htop mo.
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_run. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  apply (mspec_program (own_k [] md_fds0 (m_fs mo)) (prog_with_run (argv_Z (in_argv inp)))).
  - apply prog_with_spec_mf; [exact Hfs| apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - split.
    + apply (own_g_init segs); [exact Hbrk| exact (proj1 Hsegs)| apply md_segs_ok_ceil; exact Hsegs
        | exact (proj2 (proj2 Hsegs))| exact Hmb| exact Htop| exact Hrdr].
    + split; reflexivity.
Qed.

End MainMF.

(** [prog_run] at GzProg's harness is GzProg's [prog_g]. *)

End WithCeiling.
