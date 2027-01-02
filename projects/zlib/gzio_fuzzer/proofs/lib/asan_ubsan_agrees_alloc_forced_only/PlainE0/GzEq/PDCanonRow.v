(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Malloc Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MNoExit MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBDrv LBRow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzCanon GzEqStmt PDW PDNodes PDMalloc PDDriver
  PDHarness PDPaths PDRow.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The driver's allocator invariant at [True]: the source's malloc and free specs. *)
Section IaTrue.
Context {CE__ : Ceiling}.

Lemma Ia_true_malloc : forall X n (K : assnW (St:=PState)), fstable K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ True) (raw_malloc n)
    (fun r s mo w tr => (K s mo w tr /\ True) /\ r <> None).
Proof.
  intros X n K HK Hn. apply raw_malloc_W; [|exact Hn].
  intros s mo w tr s' mo' [H _] Hso Hfd Hfs. split; [exact (HK s mo w tr s' mo' H Hso Hfd Hfs)| exact I].
Qed.

Lemma Ia_true_free : forall X p (K : assnW (St:=PState)), fstable K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ True) (raw_free p) (fun _ s mo w tr => K s mo w tr /\ True).
Proof.
  intros X p K HK. apply raw_free_W.
  intros s mo w tr s' mo' [H _] Hso Hfd Hfs. split; [exact (HK s mo w tr s' mo' H Hso Hfd Hfs)| exact I].
Qed.

End IaTrue.

Section Row.
(** GzEq/GzEqStmt's section variables, in its order (the ceiling is the run's, below). *)
Variable ISof : Type -> Type.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> M St (option ptr)) -> (option ptr -> M St unit) -> (ptr -> Z -> M St (list Z)) -> M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> M St unit) -> ISof ptr -> M St Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variables (pc : N) (ph : PhdrInfo) (lim : Z).

Local Notation popsC CE := (@pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation rcallR := (ref_call ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel).

(** The program tree of a run: the plain instance at the run's ceiling. *)
Definition tree_of (en : ExecEntry) (inp : ProcInput) : itree node (exc unit) :=
  @prog_g (ceiling_of_sp (bv_unsigned (en_sp en))) _ _ (popsC (ceiling_of_sp (bv_unsigned (en_sp en)))) ghops gfuel
    psegs pstage (mo0 psegs lim en inp) (in_argv inp).

Definition row_pre (en : ExecEntry) (inp : ProcInput) : Prop :=
  valid_entry (mkImage psegs pc ph) en inp /\ valid_input inp
  /\ gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp).

Hypothesis H_IMPL : forall en inp, row_pre en inp ->
  impl psegs (at_node psegs) (tree_of en inp) (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 psegs pc ph en inp).
Hypothesis H_SAFE : forall en inp, row_pre en inp ->
  leaves_unreachable_m nstep (tree_of en inp) (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (tree_of en inp) (mo0 psegs lim en inp).
Hypothesis HLIM : KLIM + SMALLREQ <= lim.
Hypothesis RUN_LS_ALL : forall CE : Ceiling, @run_LS_stmt CE (run_g (popsC CE) ghops gfuel).
Hypothesis SIMW_ALL : forall (CE : Ceiling) out d s mo w tr r s' mo' w',
  Forall (fun b => 0 <= b < 256) d -> call_pre_g s mo ->
  wpathP PnG (fuzz_one_p (popsC CE) (hzops out) gfuel d s) mo w tr (Ok (r, s')) mo' w' ->
  tr = [] /\ ps_so (gs_p s') = ps_so (gs_p s)
  /\ rcallR d (m_fds mo) (m_fs mo) w = Some (r, m_fds mo', m_fs mo', w') /\ call_pre_g s' mo'.
Hypothesis NOEXIT_ALL : forall (CE : Ceiling) out d s, noexit (fuzz_one_p (popsC CE) (hzops out) gfuel d s).

(** gzio_fuzzer's segments satisfy the model side's layout facts (as GzInst/GzHalts' [gz_segs_ok]). *)
Lemma psegs_ok : MDriver.segs_ok psegs.
Proof. unfold MDriver.segs_ok. split; [| split]; vm_compute; first [reflexivity | intro H; discriminate H]. Qed.

(** The stack top the kernel places is the run's ceiling (as GzInst/GzHalts' [gz_run_ceiling_eq]). *)
Lemma run_ceiling_eq : forall en inp, in_va_size inp = Sv48 -> valid_entry (mkImage psegs pc ph) en inp ->
  bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))).
Proof.
  intros en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  cbn [en_sp]. unfold sp_window_lo, sp_window_hi, stack_max_size in *.
  rewrite ceiling_of_sp_eq; [reflexivity| lia| exact H3].
Qed.

(** No ENOMEM along the tree: GzLB/LBRow's [prog_run_no_enomemG] for the harness at the live budget. *)
Lemma noenomem_tree : forall en inp, row_pre en inp ->
  tsafe nstep no_enomemG (tree_of en inp) (mo0 psegs lim en inp).
Proof using H_SAFE HLIM RUN_LS_ALL.
  intros en inp Hpre. pose proof Hpre as (Hve & Hvi & _ & _).
  pose proof (valid_input_va_size _ Hvi) as HSv.
  exact (@prog_run_no_enomemG (ceiling_of_sp (bv_unsigned (en_sp en))) pstage _ (RUN_LS_ALL _) psegs pc ph lim en inp
           psegs_ok HLIM Hve (valid_input_either_of_valid_input _ Hvi) (run_ceiling_eq en inp HSv Hve)
           (proj2 (H_SAFE en inp Hpre))).
Qed.

Theorem canon_row_plain : CANON_ROW ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf gfuel psegs pc ph lim.
Proof.
  intros en inp Hve Hvi HN1 HN2.
  assert (Hpre : row_pre en inp) by (split; [exact Hve| split; [exact Hvi| split; assumption]]).
  set (CE := ceiling_of_sp (bv_unsigned (en_sp en))).
  set (mo := mo0 psegs lim en inp).
  destruct (H_SAFE en inp Hpre) as [Hl Hs].
  set (argv := argv_Z (in_argv inp)).
  set (ct_of := ctraceG_of gm_strerror vsnprintf (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z)
                  (i_reset_of Z) (i_end_of RSt Z r_free) gfuel argv (in_fs inp)).
  assert (Hfs : m_fs mo = in_fs inp)
    by (unfold mo, mo0; exact (m_fs_init_model (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
  assert (Hfd : m_fds mo = fds_std)
    by (unfold mo, mo0; exact (m_fds_init_model (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
  assert (HRUN : forall X fs cfg payload wh tr0, zlength payload < 67108864 -> Forall (fun b => 0 <= b < 256) payload ->
            (fun fs => gzio_name_ok fs /\ gzio_name_canon fs) fs ->
            mspecW no_enomemG X (run_pre (fun _ => True) fs wh tr0) (run_g (popsC CE) ghops gfuel cfg payload)
              (fun status => run_post gm_strerror vsnprintf (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z)
                               (i_reset_of Z) (i_end_of RSt Z r_free) gfuel
                               fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status)).
  { intros X fs cfg payload wh tr0 Hz Hd HN.
    exact (@H_RUN_g CE _ _ gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
             (i_init2_of GSt gptr g_malloc g_free g_fresh) (i_inflate_of GSt gptr) (i_reset_of gptr) (i_end_of GSt gptr g_free)
             gfuel _ (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z) (i_reset_of Z) (i_end_of RSt Z r_free)
             gfuel (SIMW_ALL CE) (NOEXIT_ALL CE) (fun _ => True) X fs cfg payload wh tr0 Hz Hd HN). }
  assert (Htw : forall w, twfW no_enomemG (Xw ct_of w) (tree_of en inp) mo w [] (fun _ _ _ _ => True)).
  { intros w.
    pose proof (@prog_twfW CE (fun _ => True) Ia_true_malloc Ia_true_free _ gm_strerror vsnprintf
                  (i_init2_of RSt Z r_malloc r_free r_fresh) (i_inflate_of RSt Z) (i_reset_of Z) (i_end_of RSt Z r_free) gfuel
                  (fun fs => gzio_name_ok fs /\ gzio_name_canon fs) (run_g (popsC CE) ghops gfuel) HRUN
                  psegs pstage mo (in_argv inp) w (md_argv_Z_short _ (proj1 Hvi)) Hfd
                  (conj (eq_rect_r _ HN1 Hfs) (eq_rect_r _ HN2 Hfs)) I) as H.
    rewrite Hfs in H. exact H. }
  destruct (row_of_twfW ct_of psegs pc ph lim en inp (tree_of en inp) _ _
              (valid_input_either_channel_reader _ (valid_input_either_of_valid_input _ Hvi)) (H_IMPL en inp Hpre) Hl Hs
              (noenomem_tree en inp Hpre) Htw) as [Htr Herr].
  split; [| exact Herr]. intros tr. rewrite Htr. reflexivity.
Qed.

End Row.
