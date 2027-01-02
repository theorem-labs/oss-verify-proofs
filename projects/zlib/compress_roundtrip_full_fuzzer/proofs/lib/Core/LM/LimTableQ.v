(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimTableQ —                   (LimMono route (b),           s1).  NEW.
    LimMono for a run that never makes syscall 216 (mremap) from a configuration reachable at L1.
    - Why: ArmOK's reverse half is FALSE at mremap (LM/ZzMrCex2.armok_79_false), so the reverse transport is asked
      only at syscall numbers other than 216 ([Q216], through LM/LimMonoQ).
    - [ArmOKQ]: ArmOK with that guard on the reverse half.  Every arm but 79 has ArmOK (LM/LimTableIdxQ, 79 excluded);
      arm 79 has ArmOKQ from its forward half (LM/LimMr.limFm_79), its LimP (LM/LimArmP03.limP_79), and a vacuous
      reverse (its syscall number is 216).
    - [lim_mono_q]: the run-level statement.  Its one premise beyond lim_mono's is [run_no_mremap] at L1 — for the
      plain 1.3.1 image, unit-d's star_cfg lemma from Lib/Nodes' node set (          s1).  It is per image: an image
      with an mremap node needs route (a). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem Require Import Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableIdxQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimArmP03.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimStepQ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMonoQ.
Import ListNotations.
Open Scope Z_scope.

Definition Q216 (i : SyscallInput) (m : Model) : Prop := bv_unsigned (in_sysno i) <> 216.

(**                    (lps         ): Q216 at a vDSO call's syscall input (LM/LimStepQ.QC's second half): no vDSO
    function's number is 216 *)
Lemma vdso_q216 : forall segs fn n ms m, vdso_fn_sysno fn = Some n -> Q216 (sys_input segs ms (Z_to_bv 64 n)) m.
Proof.
  intros segs fn n ms m Hn E. destruct fn; cbn in Hn; try discriminate Hn; injection Hn as <-;
    vm_compute in E; discriminate E.
Qed.

Definition ArmOKQ (a : SpecArm) : Prop :=
  (forall L i m o, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false -> bv_unsigned (in_sysno i) = sa_no a ->
     sa_spec a i m o -> sa_spec a i (setlim L m) (setlim_o L o))
  /\ (forall L i m o2, Q216 i m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
     bv_unsigned (in_sysno i) = sa_no a ->
     sa_spec a i (setlim L m) o2 -> exists o1, sa_spec a i m o1 /\ o2 = setlim_o L o1)
  /\ LimP (sa_spec a).

Lemma armokq_of : forall a, ArmOK a -> ArmOKQ a.
Proof.
  intros a (F & B & P). split; [exact F|]. split; [|exact P].
  intros L i m o2 _. exact (B L i m o2).
Qed.

(**                    (lps           four arms inserted, sys 34 / 99 / 114 / 287): index 79 is now recvmsg (sys 212),
    an ordinary arm (statement kept, by armok_idx_ex); mremap moved to 82, its ArmOKQ is the new armokq_82 (the
    former armokq_79 proof over LM/LimMr.limFm_82 and LimArmP03.limP_82). *)
Lemma armokq_79 : ArmOKQ (nth 79 spec_table dflt_arm).
Proof.
  apply armokq_of. apply (armok_idx_ex 79%nat); [lia|].
  unfold MISS_IDX. cbn [In]. intros [E | []]. discriminate E.
Qed.

Lemma armokq_82 : ArmOKQ (nth 82 spec_table dflt_arm).
Proof.
  split; [|split].
  - intros L i m o HL _ _ H. exact (limFm_82 L i m o HL H).
  - intros L i m o2 HQ _ _ Hno _. exfalso. apply HQ. rewrite Hno. reflexivity.
  - exact limP_82.
Qed.

Lemma spec_table_lengthQ : length spec_table = 94%nat.
Proof. reflexivity. Qed.

Lemma table_okq : forall a, In a spec_table -> ArmOKQ a.
Proof.
  intros a H. destruct (In_nth spec_table a dflt_arm H) as (k & Hk & <-).
  rewrite spec_table_lengthQ in Hk.
  destruct (Nat.eq_dec k 82) as [-> | Hne].
  - exact armokq_82.
  - apply armokq_of. apply (armok_idx_ex k Hk). unfold MISS_IDX. cbn [In]. intros [E | []]. apply Hne. symmetry. exact E.
Qed.

Theorem SF_dispQ : forall L i m o, vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i m o -> syscall_spec i (setlim L m) (setlim_o L o).
Proof.
  intros L i m o HL HR. unfold syscall_spec, dispatch.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E.
  - destruct (lookup_some _ _ _ E) as (Hi & Hn). exact ((proj1 (table_okq a Hi)) L i m o HL HR (eq_sym Hn)).
  - unfold unmodeled. intros ->. reflexivity.
Qed.

Theorem SB_dispQ : forall L i m o2, Q216 i m -> vm_limit (m_vmmaps m) <= L -> alloc_budget_refused_b i m = false ->
  syscall_spec i (setlim L m) o2 -> exists o1, syscall_spec i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros L i m o2 HQ HL HR. unfold syscall_spec, dispatch.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E.
  - destruct (lookup_some _ _ _ E) as (Hi & Hn).
    exact ((proj1 (proj2 (table_okq a Hi))) L i m o2 HQ HL HR (eq_sym Hn)).
  - unfold unmodeled. intros ->. exists Unmodeled. split; reflexivity.
Qed.

Theorem SP_dispQ : forall i m x m' evs, syscall_spec i m (Ok x m' evs) -> vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).
Proof.
  intros i m x m' evs. unfold syscall_spec, dispatch.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E.
  - destruct (lookup_some _ _ _ E) as (Hi & _). exact (proj2 (proj2 (table_okq a Hi)) i m x m' evs).
  - unfold unmodeled. intros H. discriminate H.
Qed.

(** the premise: no configuration reachable from the run's start makes syscall 216.
                       (lps         ): over the segments the run steps on, [run_segments segs inp sp mbase] (the
    image's and the vDSO pages), as Run.run_scfg's own configurations are *)
Definition run_no_mremap (cfg : SpuriousCfg) (img : Image) (lim : Z) (en : ExecEntry) (inp : ProcInput) : Prop :=
  match img, en with
  | mkImage segs pc ph, mkEntry sp brk0 mbase rnd =>
    let vsegs := run_segments segs inp sp mbase in
    forall tr c x8, star_cfg vsegs cfg (init_config vsegs pc ph sp brk0 mbase rnd lim inp) tr c ->
      ms_svc_pending (cfg_ms c) = Some x8 -> bv_unsigned x8 <> 216
  end.

(** LimMono, route (b) *)
Theorem lim_mono_q : forall cfg img en inp L1 L2, L1 <= L2 ->
  ~ run_scfg_budget_refused cfg img L1 en inp -> run_no_mremap cfg img L1 en inp ->
  behavior_equiv (run_scfg cfg img L1 en inp) (run_scfg cfg img L2 en inp).
Proof.
  intros cfg [segs pc ph] [sp brk0 mbase rnd] inp L1 L2 HL12 HNR HNM.
  exact (lim_mono_segsQ (run_segments segs inp sp mbase) cfg L2 Q216 (SF_dispQ L2) (SB_dispQ L2) SP_dispQ
           segs pc ph sp brk0 mbase rnd L1 inp eq_refl HL12 HNR
           (fun tr c St => conj (fun x8 Hs => HNM tr c x8 St Hs)
                              (fun fn n _ Hn => vdso_q216 (run_segments segs inp sp mbase) fn n (cfg_ms c)
                                                   (cfg_model c) Hn))).
Qed.
