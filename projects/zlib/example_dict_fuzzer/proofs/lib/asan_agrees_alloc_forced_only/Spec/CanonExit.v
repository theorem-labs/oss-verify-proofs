(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType Fs State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma is_prefix_In {A : Type} : forall (l1 l2 : list A) (x : A), is_prefix l1 l2 -> In x l1 -> In x l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x Hp Hin; [destruct Hin|].
  destruct l2 as [|b l2]; [destruct Hp|]. destruct Hp as [Hab Hp]. subst b.
  destruct Hin as [Hx|Hin]; [left; exact Hx| right; exact (IH l2 x Hp Hin)].
Qed.

Lemma evw_writes : forall fd bs e, In e (evw fd bs) -> exists f b, e = WriteEv f b.
Proof.
  intros fd bs e H. unfold evw in H. apply in_map_iff in H. destruct H as (b & Hb & _). subst e. eauto.
Qed.

Lemma evws_writes : forall cs e, In e (evws cs) -> exists f b, e = WriteEv f b.
Proof.
  induction cs as [|c cs IH]; intros e H; [destruct H|].
  rewrite evws_cons in H. apply in_app_or in H.
  destruct H as [H|H]; [exact (evw_writes _ _ _ H)| exact (IH e H)].
Qed.

Lemma ct_events_cases : forall fs ct e, In e (ct_events fs ct) ->
  (exists f b, e = WriteEv f b) \/ e = ExitEv (Z_to_bv 64 (ct_code ct)) fs.
Proof.
  intros fs ct e H. unfold ct_events in H. apply in_app_or in H.
  destruct H as [H|[H|[]]].
  - left. exact (evws_writes _ _ H).
  - right. symmetry. exact H.
Qed.

Lemma file_trace_code : forall data, ct_code (file_trace data) = 0 \/ ct_code (file_trace data) = 2.
Proof.
  intros data. unfold file_trace. cbv zeta.
  destruct (67108864 <=? zlength data); [right; reflexivity|].
  destruct (zlength data <? 6); [right; reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [right; reflexivity|].
  left; reflexivity.
Qed.

Lemma ctrace_of_code : forall argv fs ok, ct_code (ctrace_of argv fs ok) = 0 \/ ct_code (ctrace_of argv fs ok) = 2.
Proof.
  intros argv fs ok. unfold ctrace_of. cbv zeta.
  destruct (negb (Z.of_nat (length argv) =? 2)); [right; reflexivity|].
  destruct ok; [destruct (open_class (nth 1 argv []) fs) as [| |data]|];
    try (right; reflexivity); apply file_trace_code.
Qed.

Theorem canonT_no_kill : forall argv fs, no_kill (canonT argv fs).
Proof.
  intros argv fs tr sig f (ct & _ & Hp) Hin.
  destruct (ct_events_cases fs ct _ (is_prefix_In _ _ _ Hp Hin)) as [(f' & b & E) | E]; discriminate E.
Qed.

Theorem canonT_exits_in : forall argv fs, exits_in AnyExit.codes (canonT argv fs).
Proof.
  intros argv fs tr code f (ct & Hct & Hp) Hin.
  destruct (ct_events_cases fs ct _ (is_prefix_In _ _ _ Hp Hin)) as [(f' & b & E) | E]; [discriminate E|].
  injection E as Ec Ef. subst code.
  assert (Hc : ct_code ct = 0 \/ ct_code ct = 2).
  { destruct Hct as [Hct|[Hct|[]]]; subst ct; apply ctrace_of_code. }
  unfold AnyExit.codes. apply in_byte_codes. lia.
Qed.

Corollary realizes_canonT_halts : forall segs pc ph sp brk0 mbase rnd lim inp argv fs,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) (canonT argv fs) ->
  must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp argv fs H.
  exact (realizes_must_exit_in segs AnyExit.codes pc ph sp brk0 mbase rnd lim inp _ H
           (canonT_no_kill argv fs) (canonT_exits_in argv fs)).
Qed.
