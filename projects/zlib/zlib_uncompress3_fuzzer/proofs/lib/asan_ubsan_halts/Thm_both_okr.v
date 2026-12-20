(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/zlib_uncompress3_fuzzer_asan_ubsan/BothMain.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the proof of its theorem halts_bothC, restated as halts_both_okr_core and halts_both_okr with the exit set Exits.ok_or_refused in place of AnyExit.codes. *)
(** * asan_ubsan_halts.Thm_both_okr: the ASan+UBSan build halts with status 0 or 2 (memory forced-only, then forced-only)

    The proof of [zlib_uncompress3_fuzzer_asan_ubsan.BothMain.halts_bothC] with the exit set [Exits.ok_or_refused] in place of
    [AnyExit.codes], at the trace family [TAC source_alloc_limit] (the plain build's program tree at the shipped
    budget) in place of [TAC (2^31)]:
    - the strict realization is [MainEntryBoth.both_side_srz_lim] over [BothMain.both_sideC_main] at that budget,
      as in [halts_bothC];
    - every trace of [TAC source_alloc_limit] that ends in an exit is, by [EquivPA.equiv_PP_D] and
      [ZTopC.plain_side_okC], a trace of the plain build's run under [alloc_forced_cfg] at that budget, so by
      [Run.obs_trace_cfg_sub] an observable trace of the plain build, whose exit status is 0 or 2 by
      [PlainOkrObs.plain_obs_exit_okr];
    - no trace of a program tree ends in a kill ([TopLevel.tree_traces_no_kill]).
    [HaltsBS.halts_of_srealizes_S] turns this into the halting core; the forced-only statement follows by
    monotonicity in the configuration, as [BaseBothU3.halts_both_u3]. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_halts Require PlainOkrObs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.zlib_uncompress3_fuzzer_asan_ubsan.Plain Require PlainClosed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ADriver_iface AMain_u3closed.
(* the imports of AsanMain.v, then AsanMain itself *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel ZTopC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF AcctCore TopLevelGen ITreeA NodesA ModelX SysStepF CTreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import HaltsA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainExport MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad CMonad Prog ProgA ProgC ProgAC EquivPA AsanProgDeps AsanOK.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ModelOKC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto CProto ATsafeMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import BothMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_ubsan_halts Require Import HaltsBS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.
(* the plain image's read stage and the empty oracle of [ZTopC.TAC], by full name: the library has other
   definitions of these short names *)
Local Notation PRS := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.PREAD_STAGE.
Local Notation D0P := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.ZTopC.D0.
Local Notation DPP := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.ZTopC.DP.

Lemma lim_ok : 2^31 <= source_alloc_limit. Proof. vm_compute. discriminate. Qed.

(** Every exit of the plain program tree at the shipped budget has status 0 or 2. *)
Lemma tac_exit_okr : forall en inp,
  valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input inp ->
  forall tr code fs, TAC source_alloc_limit inp en (tr ++ [ExitEv code fs]) -> In code OKR.
Proof.
  intros en inp Hv Hi tr code fs H.
  pose proof (valid_input_either_of_valid_input inp Hi) as Hie.
  pose proof (toP_valid _ _ _ en inp Hv) as HvP.
  unfold TAC in H. cbv beta in H.
  pose proof (equiv_PP_D source_alloc_limit lim_ok (DPP inp (toP en)) D0P PRS PRS
                (toP en) (toP en) inp HvP HvP Hie) as HE.
  apply (proj2 (HE _)) in H.
  destruct (plain_side_okC PlainClosed.plain_implC_closed source_alloc_limit lim_ok (toP en) inp HvP Hie) as [HS _].
  apply (proj2 (HS _)) in H.
  rewrite run_init_config in H. cbv zeta in H. cbn [bh_traces] in H.
  pose proof (obs_trace_cfg_sub _ _ _ _ H) as Hobs.
  exact (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_halts.PlainOkrObs.plain_obs_exit_okr
           (toP en) inp HvP Hi tr code fs Hobs).
Qed.

Theorem halts_both_okr_core :
  halts_core alloc_forced_cfg source_alloc_limit OKR (mkImage bsegs b_init_pc b_phdrs).
Proof.
  apply (halts_of_srealizes_S OKR bsegs b_init_pc b_phdrs (TAC source_alloc_limit)).
  intros en inp Hv Hi. cbv zeta. split.
  - first [ pose proof (both_sideC_main PlainClosed.plain_implC_closed ADriver_iface.ASTAGE AMain_u3closed.both_implC_u3
                          source_alloc_limit lim_ok) as HSD
          | pose proof (both_sideC_main ADriver_iface.ASTAGE AMain_u3closed.both_implC_u3 source_alloc_limit lim_ok) as HSD ].
    exact (both_side_srz_lim (TAC source_alloc_limit) source_alloc_limit (Z.le_refl _) HSD
             en inp Hv (valid_input_either_of_valid_input inp Hi)).
  - split.
    + intros tr code fs H. exact (tac_exit_okr en inp Hv Hi tr code fs H).
    + intros tr sig fs H. unfold TAC in H. cbv beta in H.
      apply (tree_traces_no_kill _ _ _ H sig fs). apply in_or_app. right. left. reflexivity.
Qed.

(** The forced-only entry's halts row with the exit set 0 or 2, at the shipped budget, read off the core by
    monotonicity in the configuration (as [BaseBothU3.halts_both_u3]). *)
Theorem halts_both_okr :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OKR (mkImage bsegs b_init_pc b_phdrs).
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_both_okr_core).
Qed.
