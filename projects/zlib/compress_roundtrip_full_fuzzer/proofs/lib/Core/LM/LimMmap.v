(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMmap —                   (LimMono, the mmap arm, table index 84, sys 222).  NEW.
    mmap's three budget gates read no destination the [choose] picks: [mmap_noreserve_backed_ok] (the backing in use
    plus the request, against the limit), [mmap_fixed_rw_budget_ok] / [mmap_fixed_rw_span_budget_ok] (the post-state at
    the FIXED address).  Its mark, [mmap_budget_refused_b], is the same three gates, case for case.  So, as LM/LimMm
    did for mprotect:
    - forward ([limFm_84]): every gate is monotone in the limit;
    - down ([limFd_84]): at a target where the request is not refused, every gate the outcome passed holds there.
    [with_mmap_backing] cases on [mmap_noreserve_b], which no setlim lemma can see through, so it is unfolded first and
    cased with the other scrutinees.
                       (lps         ): the table gained four arms (sys 34 / 99 / 114 / 287), so mmap (sys 222) moved from table index 81 to 84; every index of this file (statements and names) follows it. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMm.
Import ListNotations.

(** ** the gates across setlim *)
Lemma mnb_setlim : forall L f m nZ,
  mmap_noreserve_backed_ok f (setlim L m) nZ = if mmap_noreserve_b f then true else Z.leb (vm_backing_used m + nZ) L.
Proof. reflexivity. Qed.

Lemma mfrw_setlim : forall L f m a n,
  mmap_fixed_rw_budget_ok f (setlim L m) a n =
  Z.leb (vm_backing_used (with_mmap_replacement f a n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps m) a n) m))) L.
Proof.
  intros. unfold mmap_fixed_rw_budget_ok, with_mmap_replacement, with_mmap_backing.
  destruct (mmap_noreserve_b f); reflexivity.
Qed.

Lemma mfsp_setlim : forall L f m a n,
  mmap_fixed_rw_span_budget_ok f (setlim L m) a n =
  Z.leb (vm_backing_used (with_mmap_replacement f a n (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps m) a n) m))) L.
Proof.
  intros. unfold mmap_fixed_rw_span_budget_ok, with_mmap_replacement, with_mmap_backing.
  destruct (mmap_noreserve_b f); reflexivity.
Qed.

Lemma mnb_mono : forall L m z, vm_limit (m_vmmaps m) <= L ->
  (vm_backing_used m + z <=? vm_limit (m_vmmaps m)) = true ->
  (vm_backing_used (setlim L m) + z <=? vm_limit (m_vmmaps (setlim L m))) = true.
Proof.
  intros L m z HL H. change (vm_backing_used (setlim L m)) with (vm_backing_used m).
  change (vm_limit (m_vmmaps (setlim L m))) with L. apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

Lemma mfrw_mono : forall L f m a n, vm_limit (m_vmmaps m) <= L ->
  mmap_fixed_rw_budget_ok f m a n = true -> mmap_fixed_rw_budget_ok f (setlim L m) a n = true.
Proof.
  intros L f m a n HL H. rewrite mfrw_setlim.
  assert (E : mmap_fixed_rw_budget_ok f m a n =
              Z.leb (vm_backing_used (with_mmap_replacement f a n (with_vmmaps (mmap_fixed_rw_next (m_vmmaps m) a n) m)))
                    (vm_limit (m_vmmaps m))).
  { unfold mmap_fixed_rw_budget_ok, with_mmap_replacement, with_mmap_backing.
    destruct (mmap_noreserve_b f); reflexivity. }
  rewrite E in H. apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

Lemma mfsp_mono : forall L f m a n, vm_limit (m_vmmaps m) <= L ->
  mmap_fixed_rw_span_budget_ok f m a n = true -> mmap_fixed_rw_span_budget_ok f (setlim L m) a n = true.
Proof.
  intros L f m a n HL H. rewrite mfsp_setlim.
  assert (E : mmap_fixed_rw_span_budget_ok f m a n =
              Z.leb (vm_backing_used (with_mmap_replacement f a n
                       (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps m) a n) m)))
                    (vm_limit (m_vmmaps m))).
  { unfold mmap_fixed_rw_span_budget_ok, with_mmap_replacement, with_mmap_backing.
    destruct (mmap_noreserve_b f); reflexivity. }
  rewrite E in H. apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

(** ** the passes *)
Ltac mm_gates HL :=
  repeat match goal with
  | H : (vm_backing_used ?m + ?z <=? vm_limit (m_vmmaps ?m)) = true |- _ =>
      let H' := fresh "Hn" in pose proof (mnb_mono _ m z HL H) as H'; clear H
  | H : mmap_fixed_rw_budget_ok ?f ?m ?a ?n = true |- _ =>
      let H' := fresh "Hr" in pose proof (mfrw_mono _ f m a n HL H) as H'; clear H
  | H : mmap_fixed_rw_span_budget_ok ?f ?m ?a ?n = true |- _ =>
      let H' := fresh "Hs" in pose proof (mfsp_mono _ f m a n HL H) as H'; clear H
  end.

Ltac lim_auto_mm :=
  let HL := fresh "HL" in
  intros ? ? ? o HL H; cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  unfold with_mmap_backing, with_mmap_replacement, mmap_noreserve_backed_ok in *;
  destruct o; cbn [setlim_o]; revert H; lim_proj; try lim_scrut; lim_case; intro H;
  repeat progress (lim_dest2; lim_hcase);
  lim_mono_gates HL; mm_gates HL; lim_comm;
  try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].

(** the goals whose model read (an inner get_model) the head pass left as an existential: the model is the setlim
    one, then the finishing pass *)
Ltac mm_fin :=
  lazymatch goal with HL : vm_limit (m_vmmaps ?m) <= ?L |- _ =>
    unfold with_mmap_backing, with_mmap_replacement, mmap_noreserve_backed_ok in *;
    mm_gates HL; lim_mono_gates HL;
    first [ solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin]
          | exists (setlim L m), (setlim L m), (@nil event), (@nil event); split; [reflexivity|];
            split; [|reflexivity]; solve [lim_fin3] ]
  end.

Ltac mm_fin_d :=
  first [ solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin]
        | match goal with |- context [Ok (setlim ?L ?m) (setlim ?L ?m) []] =>
            exists (setlim L m), (setlim L m), (@nil event), (@nil event); split; [reflexivity|];
            split; [|reflexivity]; solve [lim_fin3] end ].

(** ** forward, under the limit premise *)
Lemma limFm_84 : LimFm (sa_spec (nth 84 spec_table (mkSpecArm 0%Z unmodeled))).
Proof.
  unfold spec_table; cbn [nth sa_spec]; unfold LimFm.
  lim_auto_mm.
  all: mm_fin.
  Unshelve. all: exact tt.
Qed.

(** ** DOWN to any limit at which the request is not refused *)
(** The outcome cases on [a && c] and the mark on [a] and then on [true && c]: this closes a branch where the two
    disagree.  [congruence] finds that too, but takes seconds. *)
Ltac mm_contra :=
  match goal with
  | E1 : ?a = true, E2 : ?a && ?c = ?b, E3 : true && ?c = ?d |- _ =>
      rewrite E1 in E2; rewrite E2 in E3; discriminate E3
  end.
Definition LimFd84 : Prop :=
  forall L i M o, alloc_budget_refused_b i (setlim L M) = false -> bv_unsigned (in_sysno i) = 222 ->
    sa_spec (nth 84 spec_table (mkSpecArm 0%Z unmodeled)) i M o ->
    sa_spec (nth 84 spec_table (mkSpecArm 0%Z unmodeled)) i (setlim L M) (setlim_o L o).

Lemma limFd_84 : LimFd84.
Proof.
  unfold LimFd84, spec_table; cbn [nth sa_spec].
  intros L i M o HR Hno H.
  unfold alloc_budget_refused_b in HR. rewrite Hno in HR. cbn [Z.eqb Pos.eqb] in HR.
  unfold mmap_budget_refused_b in HR.
  cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  unfold with_mmap_backing, with_mmap_replacement, mmap_noreserve_backed_ok in *;
  destruct o; cbn [setlim_o]; revert HR H; lim_proj; try lim_scrut; lim_case; try mm_contra; intros HR H;
  repeat progress (lim_dest2; lim_hcase);
  try apply Bool.negb_false_iff in HR;
  lim_comm; try mm_contra;
  try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].
  all: unfold with_mmap_backing, with_mmap_replacement, mmap_noreserve_backed_ok in *; mm_fin_d.
  Unshelve. all: exact tt.
Qed.
