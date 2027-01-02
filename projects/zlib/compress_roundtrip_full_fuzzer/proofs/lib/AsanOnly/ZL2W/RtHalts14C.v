(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtHalts14C — the round trip's halts_plain row at 1.4 (exits [0; 2]), with no premise.

    [RtHalts14.halts_plain_row14] takes two premises: RT_MODEL at 1.4, proved as [RtModel14.rt_model14], and the
    driver's open premise [RtWireTop.LC_RT_prop], derived from the four launch clauses by
    [RtLaunchRA.LC_RT_of_clauses].  The four clauses, in RtLaunchRA's words, are lps         's clauses of
    [Run.valid_image], and [lc4] reads each one back with its lemma:
    - [RtLaunchRA.lc_cwd_off_root]: the working folder is not "/" ([Run.valid_image_cwd_off_root]);
    - [RtLaunchRA.lc_cwd_off_dev]: the working folder is not /dev and not under /dev ([Run.valid_image_cwd_off_dev]);
    - [RtLaunchRA.lc_links_off_proc_sys]: no link body has a proc or sys component
      ([Run.valid_image_links_off_proc_sys]);
    - [RtLaunchRA.lc_links_off_devices]: no link body has a ".." component and no link resolves to a device entry
      ([Run.valid_image_links_off_devices]). *)

From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtModel14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLaunchRA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtHalts14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Local Open Scope Z_scope.


(** the four launch clauses, as RtLaunchRA.LC_RT_of_clauses takes them *)
Definition LC4 : Prop :=
  (forall inp, valid_input inp -> AsanOnly.ZL2W.RtLaunchRA.lc_cwd_off_root (in_cwd inp)) /\
  (forall inp, valid_input inp -> AsanOnly.ZL2W.RtLaunchRA.lc_cwd_off_dev (in_cwd inp)) /\
  (forall inp, valid_input inp -> AsanOnly.ZL2W.RtLaunchRA.lc_links_off_proc_sys (in_fs inp)) /\
  (forall inp, valid_input inp -> AsanOnly.ZL2W.RtLaunchRA.lc_links_off_devices (in_fs inp)).

(** the graded row at a list holding 0 and 2, from the four launch clauses *)
Theorem halts_plain_row14_lc : LC4 ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S AsanOnly.ZL2W.RtHalts14.row_img.
Proof.
  intros (H1 & H2 & H3 & H4).
  exact (AsanOnly.ZL2W.RtHalts14.halts_plain_row14 AsanOnly.ZL2W.RtModel14.rt_model14
    (AsanOnly.ZL2W.RtLaunchRA.LC_RT_of_clauses H1 H2 H3 H4)).
Qed.

(** the graded row's exit list [0; 2], from the four launch clauses *)
Theorem halts_plain_row14_exits02_lc : LC4 ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AsanOnly.ZL2W.RtHalts14.EXITS02
    AsanOnly.ZL2W.RtHalts14.row_img.
Proof.
  intros (H1 & H2 & H3 & H4).
  exact (AsanOnly.ZL2W.RtHalts14.halts_plain_row14_exits02 AsanOnly.ZL2W.RtModel14.rt_model14
    (AsanOnly.ZL2W.RtLaunchRA.LC_RT_of_clauses H1 H2 H3 H4)).
Qed.

(** the four launch clauses hold of every valid input: [Run.valid_image]'s read-back lemmas *)
Lemma lc4 : LC4.
Proof.
  split; [|split; [|split]]; intros inp VI; pose proof VI as (_ & _ & VIMG & _).
  - pose proof (Run.valid_image_cwd_off_root inp VIMG) as H. unfold Run.cwd_off_rootb in H.
    unfold AsanOnly.ZL2W.RtLaunchRA.lc_cwd_off_root. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_cwd_off_dev inp VIMG) as H. unfold Run.cwd_off_devb in H.
    unfold AsanOnly.ZL2W.RtLaunchRA.lc_cwd_off_dev. apply negb_true_iff in H. exact H.
  - pose proof (Run.valid_image_links_off_proc_sys inp VIMG) as H.
    intros k b L c Hc. pose proof (Run.links_off_proc_sysb_at _ k b H L) as HB.
    unfold Run.link_body_off_proc_sysb in HB. rewrite forallb_forall in HB.
    specialize (HB c Hc). cbv beta in HB. apply negb_true_iff, orb_false_iff in HB. exact HB.
  - exact (Run.valid_image_links_off_devices inp VIMG).
Qed.

(** the graded row at a list holding 0 and 2, with no premise *)
Theorem halts_plain_row14_p :
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S AsanOnly.ZL2W.RtHalts14.row_img.
Proof. exact (halts_plain_row14_lc lc4). Qed.

(** the graded row's exit list [0; 2], with no premise *)
Theorem halts_plain_row14_exits02_p :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AsanOnly.ZL2W.RtHalts14.EXITS02
    AsanOnly.ZL2W.RtHalts14.row_img.
Proof. exact (halts_plain_row14_exits02_lc lc4). Qed.
