(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimMm —                   (LimMono, the budgeted mm arms).  NEW.
    mprotect (sys 226, table index 85) first, as LimBrk did brk: the model step commutes with setlim, and the budget
    gate is monotone in the limit (forward) and exact under "not refused" (reverse).
                       (lps         ): the table gained four arms (sys 34 / 99 / 114 / 287), so mprotect (sys 226) moved from table index 82 to 85; every index of this file (statements and names) follows it. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
Import ListNotations.

(** ** mprotect *)
Lemma mpn_setlim : forall L m a n, mprotect_model_next (setlim L m) a n = setlim L (mprotect_model_next m a n).
Proof. reflexivity. Qed.

Lemma mpn_limit : forall m a n, vm_limit (m_vmmaps (mprotect_model_next m a n)) = vm_limit (m_vmmaps m).
Proof. reflexivity. Qed.

Lemma mprotect_budget_ok_setlim : forall L m a n,
  mprotect_budget_ok (setlim L m) a n = Z.leb (vm_backing_used (mprotect_model_next m a n)) L.
Proof. reflexivity. Qed.

Lemma mprotect_budget_ok_mono : forall L m a n, vm_limit (m_vmmaps m) <= L -> mprotect_budget_ok m a n = true ->
  mprotect_budget_ok (setlim L m) a n = true.
Proof.
  intros L m a n HL H. rewrite mprotect_budget_ok_setlim.
  unfold mprotect_budget_ok, vm_backing_within_limit in H. rewrite mpn_limit in H.
  apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

(** LimFm of one budgeted arm: lim_auto2's pass with the limit premise kept, and every budget gate of the input
    model lifted to the setlim model before the finishing pass *)
Ltac lim_mono_gates HL :=
  repeat match goal with
  | H : mprotect_budget_ok ?m ?a ?n = true |- _ =>
      let H' := fresh "Hm" in pose proof (mprotect_budget_ok_mono _ m a n HL H) as H'; clear H
  end.

Ltac lim_auto_m :=
  let HL := fresh "HL" in
  intros ? ? ? o HL H; cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  destruct o; cbn [setlim_o]; revert H; lim_proj; try lim_scrut; lim_case; intro H;
  repeat progress (lim_dest2; lim_hcase);
  lim_mono_gates HL; lim_comm;
  try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].

(** forward, under the limit premise *)
Lemma limFm_85 : LimFm (sa_spec (nth 85 spec_table (mkSpecArm 0%Z unmodeled))).
Proof.
  unfold spec_table; cbn [nth sa_spec]; unfold LimFm.
  lim_auto_m.
  Unshelve. all: exact tt.
Qed.

(** DOWN to any limit at which the request is not refused: the refusal mark, read at the target model, is the
    negated gate in the one charging branch *)
Definition LimFd85 : Prop :=
  forall L i M o, alloc_budget_refused_b i (setlim L M) = false -> bv_unsigned (in_sysno i) = 226 ->
    sa_spec (nth 85 spec_table (mkSpecArm 0%Z unmodeled)) i M o ->
    sa_spec (nth 85 spec_table (mkSpecArm 0%Z unmodeled)) i (setlim L M) (setlim_o L o).

Lemma limFd_85 : LimFd85.
Proof.
  unfold LimFd85, spec_table; cbn [nth sa_spec].
  intros L i M o HR Hno H.
  unfold alloc_budget_refused_b in HR. rewrite Hno in HR. cbn [Z.eqb Pos.eqb] in HR.
  unfold mprotect_budget_refused_b in HR.
  cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  destruct o; cbn [setlim_o]; revert HR H; lim_proj; try lim_scrut; lim_case; intros HR H;
  repeat progress (lim_dest2; lim_hcase);
  repeat match goal with
         | HR : negb (mprotect_budget_ok _ _ _) = false |- _ => apply Bool.negb_false_iff in HR
         end;
  lim_comm;
  try solve [lim_fin3 | lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].
  all: idtac.
  Unshelve. all: exact tt.
Qed.
