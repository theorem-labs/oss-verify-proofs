(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in two. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names): lines 4-21, 25-27, 48-72 and
   106 (the section heads and Section Decomposed with adrv_of_parts), word for word but for these: these modules of its
   Require lines re-pointed: Spec/EquivPA -> left out (the file uses none of its names); Spec/AsanOK -> left out (the
   file uses none of its names); asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth; Spec/MallocCtrl required (not
   imported) after the first ck Require line, as the modules it replaces loaded it: it sets Keyed Unification for every
   file that loads it (Global Set); the Require of ck/AMainBoth put before the BothW Require lines (ck/AMainBoth also
   states BothW/ADriver_iface's ASTAGE, so ASTAGE keeps naming BothW/ADriver_iface's); TT, RNG0 and adrv_stmt are
   ck/AMainBoth's, which holds lines 23-46 word for word and states them outside the section, so line 54's `RNG0 V mo`
   is `RNG0 A0 V mo` and line 61's `adrv_stmt` is `adrv_stmt A0`; the rest of that file is left out; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 1 section lemma; 2 Local redefinitions that set the tactic hooks addr_diff and
   transport_after_call back to their release bodies, copied (renamed with _default) in the Defaults_ modules of
   ck/C8_1.v; 1 other Local redefinition, of transport_chunks, with the body that a release file gives it, but with
   names in it written with a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Require of AF_atexit_proof, a module of the merged ck/ files; 3 Import sentences of
   modules of the merged ck/ files (for example Import C8_1.AProto), 2 of them between the parts of 1 Require sentence
   of the release text, which is split around them; in 1 sentence besides the Local redefinitions, a name written with
   the merged ck/ file and module that hold it in front (AF_atexit_proof.funcs_on_exit_proofA as
   C8_2.AF_atexit_proof.funcs_on_exit_proofA). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(** * ck/PBMain_asm: [adrv_of_parts] for the ASan+UBSan image: the driver's walk [adrv_stmt] of ck/AMainBoth from the
    statements about its parts, as in ck/AMain_asm for the ASan image.

    No axiom, no parameter, no unfinished proof. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF AcctCore TopLevelGen
  ITreeA NodesA AsanMachineSteps_MmapAnswers SysStepF.
Import ExecF AcctCore TopLevelGen ITreeA NodesA AsanMachineSteps_MmapAnswers.ModelX SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport. From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS
  Require Import MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog ProgA AsanProgDeps. From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require MallocCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import AMainBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C8.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothOutputAndExit.
Import BothStatementsAndWalkKit.AUri_kit BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section Asm.
  Variable NMAX : nat.
  Variable A0 : (nat -> Z) -> alw.

  Section Decomposed.
    Context {rc : runConstT}.
    Variable apat : alayout -> footprint -> ProcInput -> APS -> machine_state -> Prop.
    Hypothesis APAT : forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp ->
      bmain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      exists L, apat L (RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
    Hypothesis BMAIN : forall L RNG inp s0 ms,
      apat L RNG inp s0 ms ->
      implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                             (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
             (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.

    Lemma adrv_of_parts : adrv_stmt A0.
    Proof using A0 rc apat APAT BMAIN. ltac2:(PinC.pin_clear [@A0; @rc; @apat; @APAT; @BMAIN]).
      unfold adrv_stmt. intros en inp w V m ms mo Hv Hi HM HA.
      destruct (APAT en inp w V m ms mo Hv Hi HM HA) as [L HP].
      unfold progA_tree. eapply implF_ebind.
      -
        unfold progA_main. apply (implMA_unfold _ _ _ (fun (_ : Empty_set) _ _ _ => True)). eapply implMA_bind.
        + exact (BMAIN L _ inp _ ms HP).
        + cbv beta. intros code s' RNG' ms' HE. apply (aexit_from_aat_exit C8_2.AF_atexit_proof.funcs_on_exit_proofA).
          exact HE.
      - intros [e ?] RNG' ms' _. destruct e.
    Qed.
  End Decomposed.
End Asm.
