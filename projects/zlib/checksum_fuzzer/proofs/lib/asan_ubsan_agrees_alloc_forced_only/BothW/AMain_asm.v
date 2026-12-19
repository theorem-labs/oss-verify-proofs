(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF AcctCore TopLevelGen ITreeA NodesA ModelX SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import MainExport.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog ProgA EquivPA AsanProgDeps AsanOK.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto AMalloc_iface AUri_kit ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require AF_atexit_proof.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import BothMain.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition TT : unit -> footprint -> machine_state -> Prop := fun _ _ _ => True.

Section Asm.
  Variable NMAX : nat.
  Variable A0 : (nat -> Z) -> alw.

  Definition RNG0 (V : nat -> Z) (mo : Model) : footprint := fp_ok (m_vm_lazy (MX mo [])) (A0 V).

  Definition adrv_stmt {rc : runConstT} : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp ->
      bmain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      implS bsegs (RNG0 V mo) (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ASTAGE (argv_Z (in_argv inp)))
            (epostF TT) ms.

  Definition progA_model_ok {rc : runConstT} : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp ->
      bmain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      tsafeA nstepA (nsafeA NMAX) fstepS NMAX (RNG0 V mo) (A0 V)
             (progA_tree AAllocAsan (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ASTAGE (argv_Z (in_argv inp))) (MX mo []).

  Definition A0_init_stmt : Prop :=
    forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of ASHOFF V both_vis) p -> A0 V p.

  Section Decomposed.
    Context {rc : runConstT}.
    Variable apat : alayout -> footprint -> ProcInput -> APS -> machine_state -> Prop.
    Hypothesis APAT : forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp ->
      bmain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
      exists L, apat L (RNG0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
    Hypothesis BMAIN : forall L RNG inp s0 ms,
      apat L RNG inp s0 ms ->
      implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                             (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
             (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.

    Lemma adrv_of_parts : adrv_stmt.
    Proof.
      unfold adrv_stmt. intros en inp w V m ms mo Hv Hi HM HA.
      destruct (APAT en inp w V m ms mo Hv Hi HM HA) as [L HP].
      unfold progA_tree. eapply implF_ebind.
      -
        unfold progA_main. apply (implMA_unfold _ _ _ (fun (_ : Empty_set) _ _ _ => True)). eapply implMA_bind.
        + exact (BMAIN L _ inp _ ms HP).
        + cbv beta. intros code s' RNG' ms' HE. apply (aexit_from_aat_exit AF_atexit_proof.funcs_on_exit_proofA). exact HE.
      - intros [e ?] RNG' ms' _. destruct e.
    Qed.
  End Decomposed.

  Hypothesis ADRV : forall rc : runConstT, @adrv_stmt rc.
  Hypothesis MODEL_OK : forall rc : runConstT, @progA_model_ok rc.
  Hypothesis A0_init : A0_init_stmt.

  Lemma valid_sp_of_entry : forall en inp, valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> valid_sp (en_sp en).
  Proof.
    intros [sp brk mb draw] inp Hv Hi. rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv. destruct Hv as (Hsp & _). exact Hsp.
  Qed.

  Theorem both_impl : both_impl_stmt ASTAGE.
  Proof.
    unfold both_impl_stmt. intros en inp w V m ms mo Hv Hi HM.
    set (rc := run_consts_of en (Z_to_bv 64 0) (valid_sp_of_entry en inp Hv Hi)).
    assert (HA : atop_of (en_sp en) = @ATOP rc) by reflexivity.
    exists NMAX, (RNG0 V mo), (A0 V), (epostF TT).
    (* amain_open gains the argv-facts conjunct (AS/MainEntry , batch 4 row e) *)
    pose proof HM as (_ & HV & _ & _ & HP & _ & _ & _ & _ & _ & HMOD).
    apply Forall_app in HP as [HP _].
    rewrite HA.
    split; [exact (ADRV rc en inp w V m ms mo Hv Hi HM HA)|].
    split. {
      rewrite <- HA. destruct (equiv_PA_asan_toP (2^31) ltac:(lia) PREAD_STAGE ASTAGE V (en_sp en) _ _ _ en inp mo Hv Hi HMOD HP) as [_ HL].
      exact HL. }
    split. { rewrite m_halted_MX. exact (bm_halted _ _ _ _ HMOD). }
    (* minvA_std_fds also takes the channel reader (minv's last conjunct): amodel's am_rdr *)
    split. { apply minvA_std_fds; [rewrite m_fds_MX; exact (bm_fds _ _ _ _ HMOD) | reflexivity | | exact (bm_rdr _ _ _ _ HMOD)].
             rewrite m_vmmaps_MX, (bm_top _ _ _ _ HMOD). pose proof (bm_usp _ _ _ _ HMOD). unfold sp_window_lo, sp_window_hi. lia. }
    split. { exact (MODEL_OK rc en inp w V m ms mo Hv Hi HM HA). }
    change (MX mo []) with (canon mo). apply mrel_canon.
    - exact (bm_mat_nodup _ _ _ _ HMOD).
    - intros p Hp. destruct (bm_mat _ _ _ _ HMOD p Hp) as (Hal & _ & Hallow). apply A0_init; assumption.
  Qed.
End Asm.
