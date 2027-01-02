(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanMain.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: lines 4-25, 30-79 and 129, word for word, with its comments reworded and
   its Require lines changed as said below; the rest of that file is left out; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 3 comments are reworded; 2 comments are removed. *)
(* ck/AsanMain: words of the ASan walk statement (W5): the state at [main] ([amain_open]; [amain_at_open] says that
   AS/MainEntry's [amain_at] is this state for some [w], [V] and [m]; the Boolean [w] picks one of two sets of extra
   facts) and what the ASan image runs from there ([asan_impl_stmt]); ck/AMain_asm holds the others.  The driver's
   start state comes from ck/PAAsanStart, which the Require lines name for it. *)
(* [amain_open] follows AS/MainEntry's [amain_at]; it names [StackLayout.block_items] and [AsanPlanCore.APC.rseq_z] by
   their modules, and the entry pc as AsanW/AImg's [a_init_pc]. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF AcctCore TopLevelGen
  ITreeA NodesA AsanMachineSteps_MmapAnswers SysStepF.
Import ExecF AcctCore TopLevelGen ITreeA NodesA AsanMachineSteps_MmapAnswers.ModelX SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry MainFactsAsan
  MainEntry.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import PAAsanStart.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition amain_open (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte)
    (ms : machine_state) (mo : Model) : Prop :=
  let usp := bv_unsigned (en_sp en) in
  let argc := Z.of_nat (length (in_argv inp)) in
  let envc := Z.of_nat (length (in_envp inp)) in
    ms = MS (mkR (Z_to_bv 64 ARA) (Z_to_bv 64 (usp - 48)) (Z_to_bv 64 AGP) (Z_to_bv 64 ATP)
                 (Z_to_bv 64 (V 712%nat)) (Z_to_bv 64 (V 713%nat)) (Z_to_bv 64 (V 714%nat))
                 (Z_to_bv 64 (usp + 8)) (Z_to_bv 64 argc) (Z_to_bv 64 argc) (Z_to_bv 64 (usp + 8))
                 (Z_to_bv 64 (usp + 8 * argc + 16)) (Z_to_bv 64 0x6000000000000000)
                 (Z_to_bv 64 (V 715%nat)) (Z_to_bv 64 (V 716%nat)) (Z_to_bv 64 (V 717%nat)) (Z_to_bv 64 (V 718%nat))
                 (Z_to_bv 64 AMAIN) (Z_to_bv 64 (usp + 8 * argc + 16))
                 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                 (Z_to_bv 64 (V 719%nat)) (Z_to_bv 64 (V 720%nat)) (Z_to_bv 64 (V 721%nat)) (Z_to_bv 64 (V 722%nat)))
            bvmap_empty (Z_to_bv 64 AMAIN) (Z_to_bv 32 0) None m (seg_rom asegs)
    /\ (forall n, 0 <= V n < 2 ^ 64)
    /\ (V 0%nat = usp / 32768 /\ V 6%nat = usp mod 4096 / 16 /\ V 10%nat = usp mod 32768 / 4096
        /\ 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat = usp
        /\ V 1%nat = argc /\ V 2%nat = envc
        /\ V 3%nat = Z.of_nat (length (nth 0 (in_argv inp) [])) /\ V 7%nat = Z.of_nat (length (nth 1 (in_argv inp) []))
        /\ V 4%nat = Wpad en inp /\ V 5%nat = bv_unsigned (en_brk en) / 4096 /\ V 8%nat = bv_unsigned (in_uid inp)
        /\ V 9%nat = bv_unsigned (in_hwcap inp)
        (* as in AS/MainEntry's amain_at *)
        /\ V 11%nat = Z.of_nat (StackLayout.block_items (in_argv inp) (in_envp inp) mod 2))
    /\ Forall (mfact_ok asegs V m) (asan_mem_facts ++ asan_mem_facts_w w)
    /\ Forall (pfact_ok V) (asan_pure_facts ++ asan_pure_facts_w w)
    /\ Forall (mfact_ok asegs V m) (asan_argv_facts (AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp))))
    /\ mem_inv asegs m
    /\ stk asegs m (usp - ASTK) usp
    /\ (forall a, hidden_arg en inp a ->
          m (wa a) = wrap_mem inp (en_mmap_base en) a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc))
                       (en_sp en) (en_draw en) (wa a))
    /\ ashadow0 V m
    /\ amodel V (en_sp en) (in_fs inp) mo.

Lemma amain_at_open : forall en inp ms mo,
  amain_at en inp ms mo <-> exists w V m, amain_open en inp w V m ms mo.
Proof. intros; reflexivity. Qed.

Definition asan_impl_stmt (rsA : Z) : Prop :=
  forall en inp w V m ms mo,
    valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
    amain_open en inp w V m ms mo ->
    exists NMAX RNG A Q,
      tree_atA asegs (at_nodeA asegs) nstepA minvA (nsafeA NMAX) fstepS NMAX RNG A
        (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) (atop_of (en_sp en))) rsA (argv_Z (in_argv inp)))
        Q ms (MX mo []) mo.

Section Assembly.
  Variable rsA : Z.
  Hypothesis asan_impl : asan_impl_stmt rsA.
End Assembly.
