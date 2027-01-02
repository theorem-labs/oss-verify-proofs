(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad MSafe Stdio
  Malloc ProgramModel Driver PState Prog KInv KStep StepB EquivK_iface EquivK_needs MI_Inv MI_Cnt LB_Tables LB_Inv
  LB_Sum LB_Logic HeapBoundAndBoundSteps_QM HeapBoundAndBoundSteps_Raw LB_PStdio Gap.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad MSafe Stdio Malloc
  ProgramModel.Adapter Driver PState Prog KInv KStep StepB EquivK_iface EquivK_needs MI_Inv MI_Cnt LB_Tables LB_Inv
  LB_Sum LB_Logic HeapBoundAndBoundSteps_QM.LB_StmtA HeapBoundAndBoundSteps_Raw.LB_Raw
  HeapBoundAndBoundSteps_Raw.LB_Init HeapBoundAndBoundSteps_Raw.LB_Alloc HeapBoundAndBoundSteps_Raw.LB_PCaps
  HeapBoundAndBoundSteps_Raw.LB_Hist HeapBoundAndBoundSteps_Raw.LB_Proph LB_PStdio
  HeapBoundAndBoundSteps_Raw.LB_PTarget Gap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import UImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ImgFacts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma OK_firstQ : malokA [] 65536.
Proof. refine (malokA_amb0 65536 [] AMBZ_nil ltac:(cbn; lia) _). lia. Qed.

Lemma OK_growQ : forall b k, (k <= 9)%nat -> malokA [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).
Proof.
  intros b k Hk. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as Hq.
  assert (Hp : 2 ^ Z.of_nat k <= 512). { change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia. }
  refine (malokA_amb0 _ [(b, 65536 * 2 ^ Z.of_nat k)] _ _ _); [| cbn; lia| lia].
  apply AMBZ_cons; [apply AMBZ_nil| cbn; lia| lia].
Qed.

Lemma prog_with_Q : forall rs argv, mspecL LBUDGET (Qamb []) (prog_with rs argv) (fun _ _ _ => False).
Proof.
  intros rs argv. unfold prog_with.
  eapply mspecL_seq; [apply (startup_L LBUDGET (Qamb [])); [apply Qamb_minv| apply Qamb_fds| apply Qamb_live]|]. intros _.
  eapply mspecL_bind.
  - apply (main_model_L LBUDGET io raw_malloc raw_free rs alloc_init run alloc_count Qamb Qrun Qamb_Qrun malokA).
    + intros X n Hn. apply malloc_Qamb. exact Hn.
    + intros X p n. apply free_Qamb.
    + intros X p n. apply free_Qrun.
    + intros X Y s mo HP. apply Qamb_perm. exact HP.
    + intros X d. cbn [io io_diag io_S]. apply (s_diag_L LBUDGET (Qamb X) (Qamb_live X)).
    + intros X bm. unfold alloc_init, target_alloc_init. apply mspecL_ret. intros s mo H; exact H.
    + intros X. unfold alloc_count, target_alloc_count. apply mspecL_ret. intros s mo H; exact H.
    + exact run_Q.
    + intros X s mo H. exact (Qamb_minv _ _ _ H).
    + intros X s mo mo' H. exact (Qamb_fds _ _ _ _ H).
    + intros X s mo H. exact (Qamb_live _ _ _ H).
    + exact OK_firstQ.
    + exact OK_growQ.
  - intros code. cbn beta. apply (exit_model_L' LBUDGET io Qrun).
    intros X. cbn [io io_exit io_S]. apply (stdout_exit_flush_L LBUDGET (Qrun X) (Qrun_live X) (Qrun_so X)).
Qed.

Theorem live_bound_nf : forall segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  tlive LBND (Prog.prog segs rs inp en) (mo0 segs lim en inp) /\ tnf (Prog.prog segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros segs rs pc ph lim [sp brk0 mbase dr] inp Hpos Hceil Hfloor Hresv Hlim Hve Hvi Hlow.
  (* the launch facts LB_Init QI_init takes: the channel reader (valid_input_either's
     13th conjunct, Run.v) and mmap_base_min <= mbase (valid_mmap_base, valid_entry's third conjunct). *)
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hvi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hvi) in Hve. destruct Hve as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
  unfold prog, prog_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
  change LBND with LBUDGET.
  apply (mspecL_program LBUDGET (Qamb []) (prog_with rs (argv_Z (in_argv inp))) (fun _ _ _ => False)).
  - apply prog_with_Q.
  - unfold Qamb. apply QI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hfloor| exact Hresv| exact Hlim| exact Pamb_nonneg| exact Pamb_ok| exact PHI_Pamb| exact Hrd| exact Hlow| exact Hmb].
  - intros [].
Qed.

Theorem live_bound : forall segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  tlive LBND (Prog.prog segs rs inp en) (mo0 segs lim en inp).
Proof. intros. eapply live_bound_nf; eauto. Qed.

Theorem never_forced : forall segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  tnf (Prog.prog segs rs inp en) (mo0 segs lim en inp).
Proof. intros. eapply live_bound_nf; eauto. Qed.


Theorem live_bound_p : live_bound_p_stmt.
Proof. intros rs en inp He Hi. apply (live_bound psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| apply lim_p| exact He| exact Hi| apply low_plain]. Qed.

Theorem live_bound_u : live_bound_u_stmt.
Proof. intros rs en inp He Hi. apply (live_bound usegs rs u_init_pc u_phdrs); [apply top_pos_ubsan| apply ceil_ubsan| apply floor_ubsan| apply resv_ubsan| apply lim_u| exact He| exact Hi| apply low_ubsan]. Qed.

Theorem live_bound_pL : forall lim rs en inp, 2^31 <= lim ->
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  tlive LBND (Prog.prog psegs rs inp en) (mo0 psegs lim en inp).
Proof. intros lim rs en inp Hlim He Hi. apply (live_bound psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| exact Hlim| exact He| exact Hi| apply low_plain]. Qed.

Theorem never_forced_pL : forall lim rs en inp, 2^31 <= lim ->
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  tnf (Prog.prog psegs rs inp en) (mo0 psegs lim en inp).
Proof. intros lim rs en inp Hlim He Hi. apply (never_forced psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| exact Hlim| exact He| exact Hi| apply low_plain]. Qed.

Theorem never_forced_p : never_forced_p_stmt.
Proof. intros rs en inp He Hi. apply (never_forced psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| apply lim_p| exact He| exact Hi| apply low_plain]. Qed.

Theorem never_forced_u : never_forced_u_stmt.
Proof. intros rs en inp He Hi. apply (never_forced usegs rs u_init_pc u_phdrs); [apply top_pos_ubsan| apply ceil_ubsan| apply floor_ubsan| apply resv_ubsan| apply lim_u| exact He| exact Hi| apply low_ubsan]. Qed.
