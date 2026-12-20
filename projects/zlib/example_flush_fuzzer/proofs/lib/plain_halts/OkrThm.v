(* SPDX-License-Identifier: MIT *)
(** * OkrThm: the plain build halts with status 0 or 2.

    [HaltsFO.zc_halts_plain_core] and [FO.Thm_halts_fo] with the exit set [Exits.ok_or_refused] in place of
    [AnyExit.codes]: the same tree facts ([ZTopC.plain_tree_okC]) and, for the exit set, [OkrModel.progD_exits_okr]
    through [OkrTop.halts_core_of_trees_X]. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import TopLevel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require Import ZTopC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Spec Require Import ImgFacts.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import ExFlushIface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Spec Require Import ModelInvC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require FL4Inst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require Spec.MF_Kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain Require Plain.PlainClosed.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.plain_halts Require OkrTop OkrModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ITree.Exc.
Open Scope Z_scope.

Section Halts.
Variable FM : flush_model.
Variable FK : fkit.

Theorem zc_halts_plain_core_okr :
  plain_implC_stmt FM ->
  halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage psegs p_init_pc p_phdrs).
Proof.
  intros HP.
  apply (OkrTop.halts_core_of_trees_X psegs p_init_pc p_phdrs (tP FM)
           (epost (fun (_ : unit) (_ : machine_state) => True)) OSSVerify.Core.Shapes.Exits.ok_or_refused).
  intros en inp Hve Hvi.
  destruct (plain_tree_okC FM FK HP source_alloc_limit lim_p en inp Hve (valid_input_either_of_valid_input _ Hvi))
    as (Hi & Hl & Hs).
  split; [exact Hi |]. split; [exact Hl |]. split; [exact Hs |].
  intros tr0 code fs Hx.
  exact (OkrModel.progD_exits_okr FM (DP FM inp en) psegs PREAD_STAGE inp en _ tr0 code fs Hx).
Qed.

End Halts.

Definition img : Image :=
  mkImage Src_zlib_example_flush_fuzzer_repro.M.loaded_segments Src_zlib_example_flush_fuzzer_repro.M.init_pc
    Src_zlib_example_flush_fuzzer_repro.M.phdrs.

Theorem halts_plain_okr_core_af :
  halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  exact (zc_halts_plain_core_okr
           OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.FL4Inst.FL4
           OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Spec.MF_Kit.QF_kit
           OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Plain.PlainClosed.plain_implC_closed).
Qed.

Theorem halts_plain_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_plain_okr_core_af).
Qed.
