(** * MgP.MgDriverB — MgP/MgDriver over        's [nstep_fo_b] (            , 2026-11-03; HMODELB).
    Generated from MgDriver (5ca3178f) by                         [mspec_fo] -> [mspec_fob] (MgP/MSafeFOB),
    [nstep_fo] -> [nstep_fo_b], lemma names with a [b]. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MSafeFO MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MSafeFOB MgDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section MainRB.
Context {CE__ : Ceiling}.
Variable rstage : Z.
Variable run : Z -> list Z -> Monad.M GSt Z.
(** What the harness needs of the input file system (MDriver's [fsinv]). *)
Variable fsinv : Fs.Fs -> Prop.

(** MDriver's [Hrun] at [run]. *)
Hypothesis Hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fob (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run cfg payload)
           (fun _ => lownA own_w X).

Lemma main_model_spec_rb : forall X FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fob (own_kc X md_fds0 FS)
           (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv)
           (fun _ s mo => exists X', own_w X' s mo).
Proof.
  intros X FS argv Hfs Hlinks Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_fob_if; intros Hlen2.
  { eapply mspec_fob_seq; [apply mspec_fob_of, (s_diag_R (own_kc X md_fds0 FS) (DUsage (nth 0 argv [])) (Hnth 0%nat))|].
    intros _. apply mspec_fob_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 (proj1 Ho))). }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspec_fob_bind; [apply mspec_fob_of; apply read_all_spec_g; [apply Hnth| exact Hp1| exact Hlinks| reflexivity]|].
  intros [|buf content]; cbn beta iota; [apply mspec_fob_ret; intros s mo H; exact H|].
  apply mspec_fob_pure. intros [Hlen Hby].
  apply mspec_fob_if; intros _.
  { eapply mspec_fob_seq; [apply mspec_fob_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DShortHdr I)|]. intros _.
    eapply mspec_fob_seq; [apply mspec_fob_of, drv_free_g_spec_k|]. intros _. apply mspec_fob_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  apply mspec_fob_if; intros _.
  { eapply mspec_fob_seq; [apply mspec_fob_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DCfgOverrun I)|]. intros _.
    eapply mspec_fob_seq; [apply mspec_fob_of, drv_free_g_spec_k|]. intros _. apply mspec_fob_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  eapply mspec_fob_seq; [apply mspec_fob_ret; intros s mo H; exact H|]. intros _.
  eapply mspec_fob_seq;
    [eapply mspec_fob_pre; [eapply Hrun; [exact Hfs| apply md_forall_skipn; exact Hby]|
                           intros s mo [H HG]; split; [exists []; exact H| exact HG]]|].
  intros status.
  eapply mspec_fob_seq with (R := lownA own_w (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_fob_ret; intros s mo H; exact H].
    eapply mspec_fob_seq; [apply mspec_fob_ret; intros s mo H; exact H|]. intros n. apply mspec_fob_ret.
    intros s mo H; exact H. }
  intros status'. unfold lownA. apply mspec_fob_exI. intros Y.
  eapply mspec_fob_seq.
  { eapply mspec_fob_pre; [apply mspec_fob_of, (drv_free_w (Y ++ X) buf)|]. intros s mo Ho.
    eapply own_w_perm; [| exact Ho]. apply Permutation_sym, Permutation_middle. }
  intros _. apply mspec_fob_ret. intros s mo Ho. exists (Y ++ X). exact Ho.
Qed.

Lemma prog_with_spec_rb : forall FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fob (own_kc [] md_fds0 FS) (prog_with_r run rstage argv) (fun _ _ _ => False).
Proof.
  intros FS argv Hfs Hlinks Hargv Hpaths. unfold prog_with_r.
  eapply mspec_fob_bind; [apply mspec_fob_of, startup_spec_kc|]. intros u.
  eapply mspec_fob_bind; [apply (main_model_spec_rb [] FS argv Hfs Hlinks Hargv Hpaths)|]. intros code.
  apply mspec_fob_of, exit_model_spec_g.
Qed.

(** The program model is safe at forced_only, given the harness's part ([Hrun]). *)
Theorem prog_r_model_okb : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  (* mgz-w round 15 (c0dd): MgP/MgDriver's round-14 form (ff7e0419) over [nstep_fo_b]: the start model is the run's
     own start, with_vdso of init_model (TopLevel mo0); own_g_init's c0dd premises as in MgDriver *)
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_r run segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_r run segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hve Hvi Hfs Hcwd Hlinks Htop mo.
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_r. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  apply (mspec_fob_program (own_kc [] md_fds0 (m_fs mo)) (prog_with_r run rstage (argv_Z (in_argv inp)))).
  - apply prog_with_spec_rb; [exact Hfs| exact Hlinks| apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - split; [split|].
    + apply (own_g_init segs); [exact Hbrk| exact (proj1 Hsegs)| apply md_segs_ok_ceil; exact Hsegs
        | exact (proj2 (proj2 Hsegs))| exact Hmb| exact Htop| exact Hrdr].
    + split; reflexivity.
    + exact Hcwd.
Qed.

End MainRB.
