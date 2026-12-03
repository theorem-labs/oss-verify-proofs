(** * LM.LimTableI —                   (LimMono route (a),           s1: the generic invariant).  NEW.
    LimMono for ANY image, with no per-image premise, from:
    - [SI_disp]: every syscall keeps LimInvDefs.Inv (unit-d's ZL2W/RtVmEnd.syscall_spec_preserves_end, word for word
      by conversion: vm_end_ok is Inv);
    - [SBI_disp]: the reverse transport at every arm under Inv (index 79 = mremap by LM/LimMrRev.armok79_revI, every
      other index by its unguarded ArmOK, LM/LimTableIdxQ);
    - SF / SP from LM/LimTableQ.
    Results:
    - [lim_mono_inv]: the behaviors at L1 <= L2 agree, from "never budget-refused at L1" alone;
    - [halts_mono_inv] / [halts_row_mono_inv]: a halts row at L1 from must-exit at L2 (LM/LimHaltsUp's lockstep at
      Q := Inv), with no no-mremap premise.
                       (lps         ): mremap is at table index 82 now (four arms inserted before it), so the reverse
    there is LM/LimMrRev.armok82_revI; no statement of this file changes. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableIdxQ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimTableQ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimStepQ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMonoQ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimInvDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimMrRev.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.LM.LimHaltsUp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtVmEnd.
Import ListNotations.
Open Scope Z_scope.

(** the reverse at every arm of the table, under Inv *)
Lemma table_revI : forall a, In a spec_table ->
  forall L i m o2, Inv m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  bv_unsigned (in_sysno i) = sa_no a ->
  sa_spec a i (setlim L m) o2 -> exists o1, sa_spec a i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros a H. destruct (In_nth spec_table a dflt_arm H) as (k & Hk & <-).
  rewrite spec_table_lengthQ in Hk.
  destruct (Nat.eq_dec k 82) as [-> | Hne].
  - intros L i m o2 HI HL HR Hno. apply armok82_revI; try assumption. all: rewrite Hno; reflexivity.
  - intros L i m o2 _ HL HR Hno.
    assert (HA : ArmOK (nth k spec_table dflt_arm)).
    { apply (armok_idx_ex k Hk). unfold MISS_IDX. cbn [In]. intros [E | []]. apply Hne. symmetry. exact E. }
    exact ((proj1 (proj2 HA)) L i m o2 HL HR Hno).
Qed.

Theorem SBI_disp : forall L i m o2, Inv m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros L i m o2 HI HL HR. unfold syscall_spec, dispatch.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E.
  - destruct (lookup_some _ _ _ E) as (Hi & Hn). exact (table_revI a Hi L i m o2 HI HL HR (eq_sym Hn)).
  - unfold unmodeled. intros ->. exists Unmodeled. split; reflexivity.
Qed.

Theorem SI_disp : forall i m x m' evs, Inv m -> syscall_spec i m (Ok x m' evs) -> Inv m'.
Proof. intros i m x m' evs HI H. exact (RtVmEnd.syscall_spec_preserves_end i m x m' evs H HI). Qed.

(** ** LimMono, route (a): no per-image premise *)
Theorem lim_mono_inv : forall cfg img en inp L1 L2, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg img L1 en inp ->
  behavior_equiv (run_scfg cfg img L1 en inp) (run_scfg cfg img L2 en inp).
Proof.
  intros cfg [segs pc ph] [sp brk0 mbase rnd] inp L1 L2 HL12 HNR.
  exact (lim_mono_segs_inv segs cfg L2 (SF_dispQ L2) (SBI_disp L2) SP_dispQ SI_disp pc ph sp brk0 mbase rnd L1 inp
           HL12 HNR).
Qed.

(** ** the halts rows *)
Theorem halts_mono_inv : forall cfg S img en inp L1 L2, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg img L1 en inp ->
  must_exit_in_scfg cfg S img L2 en inp -> must_exit_in_scfg cfg S img L1 en inp.
Proof.
  intros cfg S [segs pc ph] [sp brk0 mbase rnd] inp L1 L2 HL12 HNR HME.
  cbn [run_scfg_budget_refused must_exit_in_scfg] in *. cbv zeta in *.
  (*         (lps         ): the run steps over run_segments (the image's segments and the vDSO pages) *)
  set (vs := run_segments segs inp sp mbase) in *.
  set (c0 := init_config vs pc ph sp brk0 mbase rnd L1 inp) in *.
  change (init_config vs pc ph sp brk0 mbase rnd L2 inp) with (lift L2 c0) in HME.
  assert (HN : nbrq_from vs cfg (fun _ m => Inv m) c0).
  { intros tr c St. split.
    - intros Hb. apply HNR. exists tr, c. split; [exact St| exact Hb].
    - split; [intros x8 _| intros fn n _ _];
        exact (inv_star vs cfg SI_disp c0 tr c St (inv_init vs pc ph sp brk0 mbase rnd L1 inp)). }
  exact (must_exit_bwdQ vs cfg L2 (fun _ m => Inv m) (SF_dispQ L2) (SBI_disp L2) SP_dispQ S _ HME c0 eq_refl HN
           HL12).
Qed.

Theorem halts_row_mono_inv : forall cfg S img L1 L2, L1 <= L2 ->
  (forall en inp, valid_entry img en inp -> valid_input inp -> source_within_budget_scfg cfg L1 img en inp ->
     must_exit_in_scfg cfg S img L2 en inp) ->
  halts_allowed_T_scfg_budgets cfg L1 S img.
Proof.
  intros cfg S img L1 L2 HL12 HME en inp Hve Hvi Hsw.
  exact (halts_mono_inv cfg S img en inp L1 L2 HL12 Hsw (HME en inp Hve Hvi Hsw)).
Qed.
