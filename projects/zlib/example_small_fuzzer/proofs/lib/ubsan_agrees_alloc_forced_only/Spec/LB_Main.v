(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths, names and numbers changed for zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode Image.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Monad MSafe Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Malloc ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require ZTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Target Driver Prog KInv KStep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require ModelInv MI_Inv.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require MI_Cnt.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require MallocCtrl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require LB_Inv LB_Sum LB_Logic LB_StmtA LB_Raw LB_Init LB_WMalloc LB_Alloc LB_PDriver LB_PTarget.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Prelim OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Monad OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.MSafe OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Stdio OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.Malloc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.ZApi OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.ZHarness OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec.ZInst OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec.ZTarget OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Target OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Driver OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Prog OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.KInv OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.KStep OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.Stdio.Relim OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.ModelInv OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec.MI_Inv OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec.MI_Cnt OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec.MallocCtrl.LB_Tables OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Inv OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Sum OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Logic OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_StmtA OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Raw OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Init OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_WMalloc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_Alloc OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_PDriver OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.LB_PTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Unforced.   (* [comment removed for export] *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Section WithCeiling. Context {CE__ : Ceiling}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition Pstat (c : Z) : Z := 16.

Lemma Pstat_nonneg : forall c, 0 <= Pstat c.
Proof. intros; unfold Pstat; lia. Qed.

Lemma PHI_Pstat_val : PHI Pstat = ltac:(let v := eval vm_compute in (PHI Pstat) in exact v).
Proof. vm_compute. reflexivity. Qed.

Lemma PHI_Pstat : PHI Pstat + SUMMAX + 16 * (IB + UNIT + 4096) + (MAX_INPUT + 1) <= LBUDGET.
Proof. rewrite PHI_Pstat_val. vm_compute. discriminate. Qed.

Definition mal_okQ (X : list (bptr * Z)) (n : Z) : Prop :=
  ROOMX X Pstat n /\ PHI Pstat + R63X X + bigb n <= LBUDGET.

Lemma bigb_le n : 0 <= n -> bigb n <= n + IB + UNIT + 4096.
Proof.
  intros Hn. unfold bigb. destruct (MMAP_THRESHOLD <=? n); [| unfold IB, UNIT; lia].
  pose proof (round_up_pg_spec (n + IB + UNIT)) as [[_ H] _]. lia.
Qed.

Lemma R63X_sum X : nonnegX X -> R63X X <= szsum X + zlen X * (IB + UNIT + 4096).
Proof.
  induction X as [|[p n] X IH]; intros SX.
  - unfold R63X, zsum, zlen, szsum. cbn. lia.
  - rewrite R63X_cons. inversion SX as [|x l Hx HX]; subst. cbn [snd] in Hx. specialize (IH HX).
    pose proof (bigb_le n ltac:(lia)). unfold zlen, szsum in *. cbn [length fold_right snd]. rewrite Nat2Z.inj_succ. unfold IB, UNIT in *. lia.
Qed.

Lemma LRX_le_len X c : LRX X c <= zlen X.
Proof. unfold LRX. apply zcount_le_len. Qed.
Lemma n63X_le_len X : n63X X <= zlen X.
Proof. unfold n63X. apply zcount_le_len. Qed.

(* [comment removed for export] *)
Lemma OK_sum : forall X n, (length X <= 15)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_okQ X n.
Proof.
  intros X n HL SX HS Hn. assert (HzL : zlen X <= 15) by (unfold zlen; lia).
  pose proof (LRX_le_len X (size_to_class n)). pose proof (n63X_le_len X).
  split.
  - split; intros _; unfold Pstat; lia.
  - pose proof (R63X_sum X SX). pose proof (bigb_le n ltac:(lia)). pose proof PHI_Pstat.
    pose proof (R63X_nonneg X). unfold IB, UNIT, MAX_INPUT in *. nia.
Qed.

Lemma OK_first : mal_okQ [] 65536.
Proof. apply OK_sum; [cbn; lia| constructor| unfold szsum, SUMMAX, MAX_INPUT, ZH_MAX; cbn; lia| unfold MAX_INPUT; lia]. Qed.

Lemma OK_grow : forall b k, (k <= 9)%nat -> mal_okQ [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).
Proof.
  intros b k Hk. assert (Hp1 : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2 : 2 ^ Z.of_nat k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in Hp2.
  apply OK_sum; [cbn; lia| |unfold szsum, SUMMAX, MAX_INPUT, ZH_MAX; cbn [fold_right snd]; lia| unfold MAX_INPUT; lia].
  constructor; [cbn [snd]; lia| constructor].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Notation QIX := (fun X => QI X Pstat).

Lemma QI_minv' : forall X s mo, QI X Pstat s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo H. exact (QI_minv _ _ _ _ H). Qed.
Lemma QI_fds' : forall X s mo mo', QI X Pstat s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> m_kernel mo' = m_kernel mo -> QI X Pstat s mo'.
Proof. intros X s mo mo' H. exact (QI_fds _ _ _ _ _ H). Qed.
Lemma QI_live' : forall X s mo, QI X Pstat s mo -> live mo <= LBUDGET.
Proof. intros X s mo H. exact (QI_live _ _ _ _ H). Qed.

Lemma writev_LQ X fd bufs (dec : resp -> option Z) : mspecL LBUDGET (QI X Pstat) (msys (NWritev fd bufs) dec) (fun _ => QI X Pstat).
Proof. apply (writev_L LBUDGET (QI X Pstat) (QI_live' X)). Qed.
Lemma ioctl_LQ X fd req : mspecL LBUDGET (QI X Pstat) (msys (NIoctl fd req) dec_ioctl) (fun _ => QI X Pstat).
Proof. apply (ioctl_L LBUDGET (QI X Pstat) (QI_live' X)). Qed.
Lemma QI_set_so' X : forall s mo v, QI X Pstat s mo -> QI X Pstat (set_so_ps v s) mo.
Proof. intros s mo v H. apply QI_set_so. exact H. Qed.

Lemma err_LQ : forall X ps, mspecL LBUDGET (QI X Pstat) (stderr_fprintf ps) (fun _ => QI X Pstat).
Proof. intros X ps. apply (stderr_fprintf_L LBUDGET (QI X Pstat) (writev_LQ X)). Qed.
Lemma out_LQ : forall X ps, mspecL LBUDGET (QI X Pstat) (stdout_vprintf ps_so set_so_ps ps) (fun _ => QI X Pstat).
Proof. intros X ps. apply (stdout_vprintf_L ps_so set_so_ps LBUDGET (QI X Pstat) (QI_set_so' X) (writev_LQ X) (ioctl_LQ X)). Qed.
Lemma diag_LQ : forall X d, mspecL LBUDGET (QI X Pstat) (io_diag io d) (fun _ => QI X Pstat).
Proof. intros X d. unfold io, io_S. cbn [io_diag]. apply (s_diag_L LBUDGET (QI X Pstat) (writev_LQ X)). Qed.
Lemma exitio_LQ : forall X, mspecL LBUDGET (QI X Pstat) (io_exit io) (fun _ => QI X Pstat).
Proof. intros X. unfold io, io_S. cbn [io_exit]. apply (stdout_exit_flush_L ps_so set_so_ps LBUDGET (QI X Pstat) (QI_set_so' X) (writev_LQ X) (ioctl_LQ X)). Qed.

Lemma raw_malloc_LQ' : forall X n, 0 <= n ->
  mspecL LBUDGET (fun s mo => QI X Pstat s mo /\ mal_okQ X n) (raw_malloc n)
         (fun r s mo => match r with Some p => QI ((p, n) :: X) Pstat s mo /\ n < 2^63 | None => QI X Pstat s mo end).
Proof. intros X n Hn. exact (raw_malloc_LQ X Pstat n Hn). Qed.
Lemma raw_free_LQ' : forall X p n, mspecL LBUDGET (QI ((p, n) :: X) Pstat) (raw_free p) (fun _ => QI X Pstat).
Proof. intros X p n. exact (raw_free_LQ X Pstat p n). Qed.
Lemma QI_perm' : forall X Y s mo, Permutation X Y -> QI X Pstat s mo -> QI Y Pstat s mo.
Proof. intros X Y s mo HP. apply QI_perm. exact HP. Qed.

Lemma fw_LQ : forall X bs, mspecL LBUDGET (QI X Pstat) (stderr_fwrite bs) (fun _ => QI X Pstat).
Proof. intros X bs. apply (stderr_fwrite_L LBUDGET (QI X Pstat) (writev_LQ X)). Qed.

Lemma run_LQ : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL LBUDGET (QI [(b, cap)] Pstat) (run cfg payload) (fun _ s mo => exists Y, QI (Y ++ [(b, cap)]) Pstat s mo).
Proof.
  intros b cap cfg payload Hcap Hpl. unfold run.
  apply (target_run_L LBUDGET raw_malloc raw_free ps_so set_so_ps QIX mal_okQ
           raw_malloc_LQ' raw_free_LQ' QI_perm' err_LQ fw_LQ out_LQ OK_sum [(b, cap)] cfg payload); [cbn; lia| | | exact Hpl].
  - constructor; [cbn [snd]; lia| constructor].
  - unfold szsum. cbn [fold_right snd]. lia.
Qed.

Lemma alloc_init_LQ : forall X bm, mspecL LBUDGET (QI X Pstat) (alloc_init bm) (fun _ => QI X Pstat).
Proof. intros X bm. unfold alloc_init. apply mspecL_ret. auto. Qed.
Lemma alloc_count_LQ : forall X, mspecL LBUDGET (QI X Pstat) alloc_count (fun _ => QI X Pstat).
Proof. intros X. unfold alloc_count. apply mspecL_ret. auto. Qed.

(* [comment removed for export] *)
Lemma prog_with_L : forall rstage argv,
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspecL LBUDGET (QI [] Pstat) (prog_with rstage argv) (fun _ _ _ => False).
Proof.
  intros rstage argv Hargv Hpaths. unfold prog_with.
  eapply mspecL_seq; [apply (startup_L LBUDGET (QI [] Pstat)); [apply QI_minv'| apply QI_fds'| apply QI_live']|]. intros u.
  eapply mspecL_bind.
  - apply (main_model_L LBUDGET io raw_malloc raw_free rstage alloc_init run alloc_count QIX mal_okQ
             raw_malloc_LQ' raw_free_LQ' QI_perm' diag_LQ alloc_init_LQ alloc_count_LQ run_LQ QI_minv' QI_fds' QI_live'
             OK_first OK_grow argv Hargv Hpaths).
  - intros code. eapply mspecL_pre; [eapply (exit_model_L LBUDGET io QIX); apply exitio_LQ|]. intros s mo H. exact H.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Theorem prog_noerr_gen : forall segs rstage pc ph lim en inp,
  segs_ok segs -> KLIM + SMALLREQ <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  tsafe nstep node_noerr (prog segs rstage (in_argv inp)) (TopLevel.mo0 segs lim en inp).
Proof.
  intros segs rstage pc ph lim [sp brk0 mbase] inp Hsegs Hlim Hve Hvi Htop.
  assert (Hva : in_va_size inp = Sv48)
    by (destruct Hvi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hv & _); exact Hv).
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hvi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  assert (Hmb : mmap_base_min <= bv_unsigned mbase).
  { destruct Hve as (_ & _ & (Hm & _) & _). rewrite Hva in Hm. exact Hm. }
  destruct Hve as (_ & Hbrk & _). destruct Hvi as (Hargv & _).
  unfold prog. cbn [en_brk en_mmap_base en_sp] in *.
  apply (mspecL_program_noerr LBUDGET (QI [] Pstat) (prog_with rstage (argv_Z (in_argv inp))) (fun _ _ _ => False)).
  - apply prog_with_L; [apply argv_Z_short| apply argv_Z_paths]; exact Hargv.
  - unfold reservedZ. unfold valid_brk in Hbrk. cbn [img_segments] in Hbrk.
    assert (HQ0 : QI [] Pstat (ps_init (reservedZ segs)) (init_model (segments_reserved segs) brk0 mbase sp lim inp)).
    { apply QI_init; [exact Hbrk| exact (proj1 Hsegs)| apply segs_ok_ceil; exact Hsegs| exact Htop| exact Pstat_nonneg| | exact (proj2 (proj2 Hsegs))| exact Hlim| exact Hrd| exact Hmb].
      pose proof PHI_Pstat. unfold SUMMAX, MAX_INPUT, ZH_MAX, IB, UNIT in *. lia. }
    unfold TopLevel.mo0. cbn [en_brk en_mmap_base en_sp].
    eapply QI_fds'; [exact HQ0| reflexivity| apply TopLevel.minv_with_vdso, minv_init; exact Hrd| reflexivity| reflexivity].
  - intros [].
Qed.

End WithCeiling.

(* [comment removed for export] *)
Definition noerr_stmt (segs : list Segment) (rstage : Z) (pc : N) (ph : PhdrInfo) (lim : Z) : Prop :=
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    tsafe nstep node_noerr (@Prog.prog (ceiling_of_sp (bv_unsigned (en_sp en))) segs rstage (in_argv inp))
          (TopLevel.mo0 segs lim en inp).

Theorem prog_noerr : forall segs rstage pc ph lim,
  segs_ok segs -> KLIM + SMALLREQ <= lim ->
  noerr_stmt segs rstage pc ph lim.
Proof.
  intros segs rstage pc ph lim Hsegs Hlim en inp Hve Hvi.
  apply (@prog_noerr_gen (ceiling_of_sp (bv_unsigned (en_sp en))) segs rstage pc ph lim en inp Hsegs Hlim Hve Hvi).
  rewrite <- (TopLevel.mo0_alloc_top_ceiling segs pc ph lim en inp (vie_va_size _ Hvi) Hve). reflexivity.
Qed.

(* [comment removed for export] *)
