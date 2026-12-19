(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Vdso State Run.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Transparent vdso_segments.

Lemma vdso_loader_filter_empty : forall kb sp mbase,
filter (fun s => negb (seg_kernel_map s)) (vdso_segments kb sp mbase) = [].
Proof.
intros kb sp mbase. unfold vdso_segments. cbn zeta.
destruct (_ <? page_size)%Z; reflexivity.
Qed.

Lemma run_segments_reserved : forall segs inp sp mbase,
segments_reserved (run_segments segs inp sp mbase) = segments_reserved segs.
Proof.
intros. unfold segments_reserved, run_segments.
rewrite list_basics.list.filter_app, vdso_loader_filter_empty, app_nil_r. reflexivity.
Qed.

Lemma run_initial_model : forall segs pc ph sp brk mbase draw lim inp,
cfg_model (init_config (run_segments segs inp sp mbase) pc ph sp brk mbase draw lim inp)
= cfg_model (init_config segs pc ph sp brk mbase draw lim inp).
Proof.
intros. cbn [init_config cfg_model]. rewrite run_segments_reserved. reflexivity.
Qed.

Lemma run_initial_stack : forall segs pc ph sp mbase draw inp,
ms_mem (init_machine_state (run_segments segs inp sp mbase) pc ph sp mbase draw inp)
= ms_mem (init_machine_state segs pc ph sp mbase draw inp).
Proof. intros. reflexivity. Qed.

Lemma run_initial_registers : forall segs pc ph sp mbase draw inp,
ms_regs (init_machine_state (run_segments segs inp sp mbase) pc ph sp mbase draw inp)
= ms_regs (init_machine_state segs pc ph sp mbase draw inp).
Proof. intros. reflexivity. Qed.

Lemma find_segment_append_hit : forall segs extra addr n seg,
find_segment segs addr n = Some seg ->
find_segment (segs ++ extra) addr n = Some seg.
Proof.
induction segs as [|s segs IH]; intros extra addr n seg H; [discriminate|].
cbn [app find_segment] in H |- *.
destruct (Z.leb (Z.of_N (seg_base s)) addr &&
 Z.leb (addr+n) (Z.of_N (seg_base s)+Z.of_N (seg_size s))) eqn:E.
- exact H.
- apply IH. exact H.
Qed.

Lemma run_memory_read_loader_hit : forall segs inp sp mbase addr n seg,
find_segment segs (bv_unsigned addr) (Z.of_N n) = Some seg ->
memory_read (run_segments segs inp sp mbase) addr n = memory_read segs addr n.
Proof.
intros segs inp sp mbase addr n seg H.
unfold memory_read, run_segments.
rewrite (find_segment_append_hit segs _ _ _ _ H), H. reflexivity.
Qed.

Definition run_initial_bundle := (run_segments_reserved, run_initial_model, run_initial_stack, run_initial_registers, find_segment_append_hit, run_memory_read_loader_hit).
Print Assumptions run_initial_bundle.
