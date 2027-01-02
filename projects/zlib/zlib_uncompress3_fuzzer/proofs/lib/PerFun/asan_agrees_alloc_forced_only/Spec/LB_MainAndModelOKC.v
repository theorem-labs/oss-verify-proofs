(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Main.v, SHA-256
   6901b4f9cfaeae23e23cb713efdb909d6c146cd020c3809be63236c459c583df and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelOK.v, SHA-256
   496453859d59ada178f678a18dc37628d0bd80313431eb839be34c31e365879c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/ModelOKC.v, SHA-256
   bf19c4c258bf692b6775df76bff52a9a913ad1a0cfeb530a8c5f1566807916a9; 3 files joined in one, each a module with its old
   name; the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_MainAnd2More.v, SHA-256
   ae369db5dee0a9438c2ce1e1f8bd1589ef4ed9ba7e4b7174a122bca7b7cf8708; 2 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_MainAndModelOKC.v, SHA-256
   e5d5dba1c17fe07031d5d518eda6fb13cf91e389ea62464bad9bf47eb945a53c; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them LB_MainAndModelOKC.<module>: LB_Main,
   ModelOKC. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  RegsEquivAnd2More InitMem CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require
  ModelInvCAndLB_Proph_data Prelim StdioAnd5More MallocAnd3More AsanProgDepsAnd2More KStepAnd2More Prog KInv
  RSimAnd8More EquivK_iface MI_Inv MI_CntAnd2More LB_Inv RSimProgAnd5More LB_WSlotAnd7More LB_WMallocAnd3More ImgFacts
  CRSimAnd7More STree KEv LB_WNtfAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0 Require UImg.

Module LB_Main.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem.
Import ModelInvCAndLB_Proph_data.LB_Proph_data.LB_Proph.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe StdioAnd5More.Stdio MallocAnd3More.Malloc
  AsanProgDepsAnd2More.Adapter StdioAnd5More.Driver KStepAnd2More.PState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog KInv
    KStepAnd2More.KStep
  RSimAnd8More.StepB EquivK_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
    MI_CntAnd2More.MI_Cnt
  MallocAnd3More.LB_Tables
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.LB_Inv
  RSimProgAnd5More.LB_Sum RSimAnd8More.LB_Logic LB_WSlotAnd7More.LB_StmtA LB_WSlotAnd7More.LB_Raw
  LB_WMallocAnd3More.LB_Init LB_WMallocAnd3More.LB_Alloc LB_WSlotAnd7More.LB_PCaps LB_WSlotAnd7More.LB_Hist
  LB_WSlotAnd7More.LB_Proph RSimProgAnd5More.LB_PStdio LB_WMallocAnd3More.LB_PTarget RSimAnd8More.Gap.
Import TopLevel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.UImg.
Import ImgFacts.
Import CTree.
Import RSimAnd8More.CMonad RSimAnd8More.CLogic CRSimAnd7More.ProgC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma OK_firstQ : malokA [] 65536.
Proof. refine (malokA_amb0 65536 [] AMBZ_nil ltac:(cbn; lia) _). lia. Qed.

Lemma OK_growQ : forall b k, (k <= 9)%nat -> malokA [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).
Proof.
  intros b k Hk. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as Hq.
  assert (Hp : 2 ^ Z.of_nat k <= 512). { change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia. }
  refine (malokA_amb0 _ [(b, 65536 * 2 ^ Z.of_nat k)] _ _ _); [| cbn; lia| lia].
  apply AMBZ_cons; [apply AMBZ_nil| cbn; lia| lia].
Qed.

Lemma prog_withC_Q : forall rs argv, cspecL LBUDGET (Qamb []) (prog_withC rs argv) (fun _ _ _ => False).
Proof.
  intros rs argv. unfold prog_withC.
  eapply cspecL_seq; [apply cspecL_lift; apply (startup_L LBUDGET (Qamb [])); [apply Qamb_minv| apply Qamb_fds| apply Qamb_live]|]. intros _.
  eapply cspecL_bind.
  - apply (main_modelC_L LBUDGET io raw_malloc raw_free rs alloc_init alloc_count Qamb Qrun Qamb_Qrun malokA).
    + intros X n Hn. apply malloc_Qamb. exact Hn.
    + intros X p n. apply free_Qamb.
    + intros X p n. apply free_Qrun.
    + intros X Y s mo HP. apply Qamb_perm. exact HP.
    + intros X d. cbn [io io_diag io_S]. apply (s_diag_L LBUDGET (Qamb X) (Qamb_live X)).
    + intros X bm. unfold alloc_init, target_alloc_init. apply mspecL_ret. intros s mo H; exact H.
    + intros X. unfold alloc_count, target_alloc_count. apply mspecL_ret. intros s mo H; exact H.
    + intros X s mo H. exact (Qamb_minv _ _ _ H).
    + intros X s mo mo' H. exact (Qamb_fds _ _ _ _ H).
    + intros X s mo H. exact (Qamb_live _ _ _ H).
    + exact OK_firstQ.
    + exact OK_growQ.
    + exact runC_Q.
  - intros code. cbn beta. unfold CRSimAnd7More.DriverC.exit_model. apply cspecL_lift. apply (exit_model_L' LBUDGET io
    Qrun).
    intros X. cbn [io io_exit io_S]. apply (stdout_exit_flush_L LBUDGET (Qrun X) (Qrun_live X) (Qrun_so X)).
Qed.

Theorem live_bound_nf_D : forall D segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  tlive LBND (progD D segs rs inp en) (mo0 segs lim en inp) /\ tnf (progD D segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros D segs rs pc ph lim [sp brk0 mbase dr] inp Hpos Hceil Hfloor Hresv Hlim Hve Hvi Hlow.
  (* the launch facts LB_Init QI_init takes: the channel reader (valid_input_either's
     13th conjunct) and mmap_base_min <= mbase (valid_mmap_base, valid_entry's third conjunct). *)
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hvi as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hvi) in Hve. destruct Hve as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _).
  unfold progD, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp].
  change LBND with LBUDGET.
  apply (mspecL_program LBUDGET (Qamb []) (prog_withD D rs (argv_Z (in_argv inp))) (fun _ _ _ => False)).
  - unfold prog_withD. apply cspecL_RES. apply prog_withC_Q.
  - unfold Qamb. apply QI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hfloor| exact Hresv| exact Hlim| exact Pamb_nonneg| exact Pamb_ok| exact PHI_Pamb| exact Hrd| exact Hlow| exact Hmb].
  - intros [].
Qed.

Theorem never_forced_D : forall D segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  tnf (progD D segs rs inp en) (mo0 segs lim en inp).
Proof. intros. eapply live_bound_nf_D; eauto. Qed.
End LB_Main.

Module ModelOKC.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.Image
  InitMem CTree.
Import Prelim StdioAnd5More.Monad StdioAnd5More.MSafe RSimAnd8More.MSafeP RSimAnd8More.CMonad STree
  MallocAnd3More.Malloc StdioAnd5More.Stdio KStepAnd2More.PState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog CRSimAnd7More.ProgC
    KInv
  RSimAnd8More.KLink KEv RSimAnd8More.StepB RSimAnd8More.Gap LB_WNtfAnd7More.ModelInv
  ModelInvCAndLB_Proph_data.ModelInvC ImgFacts LB_Main.
Import TopLevel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.UImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Theorem prog_model_ok_D : forall D segs rs pc ph lim en inp,
  0 < reserved_top (segments_reserved segs) ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 4 * PGSZ <= alloc_ceiling_lo ->
  reserved_top (segments_reserved segs) + brk_aslr_max + 2^34 + 8 * PGSZ <= FLOOR ->
  live_bytes (segments_reserved segs) <= 2^30 -> 2^31 <= lim ->
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  reserved_top (segments_reserved segs) + brk_aslr_max <= 2 ^ 33 ->
  leaves_unreachable_m nstep (progD D segs rs inp en) (mo0 segs lim en inp)
  /\ tsafe nstep nsafe (progD D segs rs inp en) (mo0 segs lim en inp).
Proof.
  intros D segs rs pc ph lim en inp Hpos Hceil Hfloor Hresv Hlim Hen Hinp Hlow.
  pose proof (never_forced_D D segs rs pc ph lim en inp Hpos Hceil Hfloor Hresv Hlim Hen Hinp Hlow) as HNF.
  (* the launch facts Spec/LB_WNtfAnd7More.ModelInv GI_init takes. *)
  assert (Hrd : in_channel_reader inp = true)
    by (destruct Hinp as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr & _); exact Hr).
  destruct en as [sp brk0 mbase dr]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hinp) in Hen.
  destruct Hen as ((HspL & HspH & _) & Hbrk & (Hmb & _) & _). destruct Hinp as (Hargv & _ & _ & _).
  revert HNF. unfold progD, progD_itree, mo0, entry_atop. cbn [en_brk en_mmap_base en_sp]. intros HNF.
  apply (mspecP_program (GI []) (prog_withD D rs (argv_Z (in_argv inp)))).
  - apply prog_withD_GIP. apply argv_Z_short. exact Hargv.
  - eapply GI_init; [exact Hbrk| exact Hpos| split; [exact HspL| exact HspH]| reflexivity| exact Hceil| exact Hlow| exact Hmb| exact Hrd].
  - exact HNF.
Qed.

Theorem prog_model_ok_plain_DL : forall lim D rs en inp, 2^31 <= lim ->
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep (progD D psegs rs inp en) (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (progD D psegs rs inp en) (mo0 psegs lim en inp).
Proof. intros lim D rs en inp Hlim He Hi. apply (prog_model_ok_D D psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| exact Hlim| exact He| exact Hi| apply low_plain]. Qed.

Theorem never_forced_p_DL : forall lim D rs en inp, 2^31 <= lim ->
  valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
  tnf (progD D psegs rs inp en) (mo0 psegs lim en inp).
Proof. intros lim D rs en inp Hlim He Hi. apply (never_forced_D D psegs rs p_init_pc p_phdrs); [apply top_pos_plain| apply ceil_plain| apply floor_plain| apply resv_plain| exact Hlim| exact He| exact Hi| apply low_plain]. Qed.

Theorem prog_model_ok_ubsan_D : forall D rs en inp,
  valid_entry (mkImage usegs u_init_pc u_phdrs) en inp -> valid_input_either inp ->
  leaves_unreachable_m nstep (progD D usegs rs inp en) (mo0 usegs target_alloc_limit en inp)
  /\ tsafe nstep nsafe (progD D usegs rs inp en) (mo0 usegs target_alloc_limit en inp).
Proof. intros D rs en inp He Hi. apply (prog_model_ok_D D usegs rs u_init_pc u_phdrs); [apply top_pos_ubsan| apply ceil_ubsan| apply floor_ubsan| apply resv_ubsan| apply lim_u| exact He| exact Hi| apply low_ubsan]. Qed.

Theorem never_forced_u_D : forall D rs en inp,
  valid_entry (mkImage usegs u_init_pc u_phdrs) en inp -> valid_input_either inp ->
  tnf (progD D usegs rs inp en) (mo0 usegs target_alloc_limit en inp).
Proof. intros D rs en inp He Hi. apply (never_forced_D D usegs rs u_init_pc u_phdrs); [apply top_pos_ubsan| apply ceil_ubsan| apply floor_ubsan| apply resv_ubsan| apply lim_u| exact He| exact Hi| apply low_ubsan]. Qed.
End ModelOKC.
