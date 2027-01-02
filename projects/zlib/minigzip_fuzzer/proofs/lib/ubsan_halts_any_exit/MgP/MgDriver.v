(** * MgP.MgDriver — the driver's part of the model side with the harness's run as a parameter (            ,
      2026-11-03; TL 18:14Z item 3)

    GzM/MDriver's Section Main (pc-inflate) with [GzProg.run_g gops hops gfuel] replaced by any [run]: the harness
    enters MDriver's proofs only through its hypothesis [Hrun] (main_model_spec_g's call), so the proofs are
    MDriver's word for word.  [prog_r_model_ok] is MDriver's [prog_g_model_ok] for MgProg's [prog_r run]; minigzip's
    [prog_mg] is [prog_r run_mg] (MgProg), gzio's [prog_g] is [prog_r run_g] (MgProg.prog_with_g_r).
    The lemmas outside MDriver's Section Main (the assertions, read_all, startup, exit, the initial state) are
    MDriver's own, used as they are. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
(*        m23 (#2049): launch clauses 2 and 3 in Lib/WalkSafe's form (         d1), LEMMA HYPOTHESES ONLY
   (                      rows LC-procsys, LC-cwd) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MSafeFO MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section MainR.
Context {CE__ : Ceiling}.
Variable rstage : Z.
Variable run : Z -> list Z -> Monad.M GSt Z.
(** What the harness needs of the input file system (MDriver's [fsinv]). *)
Variable fsinv : Fs.Fs -> Prop.

(** MDriver's [Hrun] at [run]. *)
Hypothesis Hrun : forall X cfg payload FS, fsinv FS -> Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run cfg payload)
           (fun _ => lownA own_w X).

(**        m23 (#2049, MDriver p7d1 word for word): the precondition carries launch clause 3 ([own_kc]) and the lemma
    takes clause 2 ([links_off_proc_sysb FS]), both LEMMA HYPOTHESES. *)
Lemma main_model_spec_r : forall X FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_kc X md_fds0 FS)
           (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv)
           (fun _ s mo => exists X', own_w X' s mo).
Proof.
  intros X FS argv Hfs Hlinks Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspec_fo_if; intros Hlen2.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_kc X md_fds0 FS) (DUsage (nth 0 argv [])) (Hnth 0%nat))|].
    intros _. apply mspec_fo_ret. intros s mo Ho. exists X. exact (own_g_w _ _ _ (proj1 (proj1 Ho))). }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspec_fo_bind; [apply mspec_fo_of; apply read_all_spec_g; [apply Hnth| exact Hp1| exact Hlinks| reflexivity]|].
  intros [|buf content]; cbn beta iota; [apply mspec_fo_ret; intros s mo H; exact H|].
  apply mspec_fo_pure. intros [Hlen Hby].
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DShortHdr I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  apply mspec_fo_if; intros _.
  { eapply mspec_fo_seq; [apply mspec_fo_of, (s_diag_R (own_k (buf :: X) md_fds0 FS) DCfgOverrun I)|]. intros _.
    eapply mspec_fo_seq; [apply mspec_fo_of, drv_free_g_spec_k|]. intros _. apply mspec_fo_ret. intros s mo Ho.
    exists X. exact (own_g_w _ _ _ (proj1 Ho)). }
  eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros _.
  eapply mspec_fo_seq;
    [eapply mspec_fo_pre; [eapply Hrun; [exact Hfs| apply md_forall_skipn; exact Hby]|
                           intros s mo [H HG]; split; [exists []; exact H| exact HG]]|].
  intros status.
  eapply mspec_fo_seq with (R := lownA own_w (buf :: X)).
  { destruct (Z.testbit _ 15); [|apply mspec_fo_ret; intros s mo H; exact H].
    eapply mspec_fo_seq; [apply mspec_fo_ret; intros s mo H; exact H|]. intros n. apply mspec_fo_ret.
    intros s mo H; exact H. }
  intros status'. unfold lownA. apply mspec_fo_exI. intros Y.
  eapply mspec_fo_seq.
  { eapply mspec_fo_pre; [apply mspec_fo_of, (drv_free_w (Y ++ X) buf)|]. intros s mo Ho.
    eapply own_w_perm; [| exact Ho]. apply Permutation_sym, Permutation_middle. }
  intros _. apply mspec_fo_ret. intros s mo Ho. exists (Y ++ X). exact Ho.
Qed.

(**        m23 (#2049, MDriver p7d1 word for word): from [own_kc]; clause 2 as a lemma hypothesis. *)
Lemma prog_with_spec_r : forall FS argv, fsinv FS -> links_off_proc_sysb FS = true ->
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspec_fo (own_kc [] md_fds0 FS) (prog_with_r run rstage argv) (fun _ _ _ => False).
Proof.
  intros FS argv Hfs Hlinks Hargv Hpaths. unfold prog_with_r.
  eapply mspec_fo_bind; [apply mspec_fo_of, startup_spec_kc|]. intros u.
  eapply mspec_fo_bind; [apply (main_model_spec_r [] FS argv Hfs Hlinks Hargv Hpaths)|]. intros code.
  apply mspec_fo_of, exit_model_spec_g.
Qed.

(** The program model is safe at forced_only, given the harness's part ([Hrun]). *)
Theorem prog_r_model_ok : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  fsinv (in_fs inp) ->
  (*        m23 (MDriver p7d1): launch clauses 3 and 2, LEMMA HYPOTHESES ONLY (                     ) *)
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  (* mgz-w round 14 (c0dd): the start model is the run's own start, with_vdso of init_model (TopLevel mo0), and the
     proof is GzM/MDriver's BUILT prog_g_model_ok word for word (own_g_init's c0dd premises: the 2^33 bound,
     mmap_base_min, the channel reader) *)
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo (prog_r run segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo nsafe (prog_r run segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hve Hvi Hfs Hcwd Hlinks Htop mo.
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_r. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  apply (mspec_fo_program (own_kc [] md_fds0 (m_fs mo)) (prog_with_r run rstage (argv_Z (in_argv inp)))).
  - apply prog_with_spec_r; [exact Hfs| exact Hlinks| apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - split; [split|].
    + apply (own_g_init segs); [exact Hbrk| exact (proj1 Hsegs)| apply md_segs_ok_ceil; exact Hsegs
        | exact (proj2 (proj2 Hsegs))| exact Hmb| exact Htop| exact Hrdr].
    + split; reflexivity.
    + exact Hcwd.
Qed.

End MainR.
