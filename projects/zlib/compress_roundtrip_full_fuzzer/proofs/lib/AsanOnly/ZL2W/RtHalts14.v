(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtHalts14
    The round trip's halts_plain row (the graded skeleton word for word, exits [0; 2]) at 1.4, FROM TWO premises:
    RT_MODEL at 1.4 ([RtWireHarn.RT_MODEL_txt], the round trip of the harness model at the 1.4 zops) and, on lps
    #2049, the launch premise of the driver's open ([RtWireTop.LC_RT_prop], a lemma hypothesis until #2049's launch
    clauses land).
    - [rt_halts_plain_of_RT14]: RtExit02M.rt_halts_core_of_model02 at 1.4 (RtWire14's machine half);
    - [H_MACH14] / [h_mach_rt14]: the machine law at 1.4 (RT_MODEL_txt and the launch premise -> the core), PROVED;
    - [halts_plain_row14] / [halts_plain_row14_exits02]: the graded row, given the two premises. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtWireTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtWireHarn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtWireHarnB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtWireMain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtExit02M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Local Open Scope Z_scope.


(** THE WIRING at 1.4 and the list: RT_MODEL (its text) and the launch premise give the plain image's halting with
    status 0 or 2 *)
Theorem rt_halts_plain_of_RT14 : Asan.ZL2W.RtWireHarn.RT_MODEL_txt -> AsanOnly.ZL2W.RtWireTop.LC_RT_prop ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_core forced_only_cfg ShippedBudgets.lim_source S
    (mkImage ubsan_halts.ZL2W.RtImage.rt_psegs Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof.
  intros HRTM HLC S H0 H2. apply (AsanOnly.ZL2W.RtExit02M.rt_halts_core_of_model02 S H0 H2). intros en inp Hve Hvi.
  destruct (AsanOnly.ZL2W.RtWireTop.rt_whole_fo RtHeapInst2.BUD2 RtHeapInst2.NLIVE2 AsanOnly.ZL2W.RtWireMain.BUD2_ok
    AsanOnly.ZL2W.RtWireMain.NLIVE2_ok (fun CE => @RtHeapInst2.rt_heap2 CE) Asan.ZL2W.RtWireHarn.FOKr
              (fun CE F fuel Y d A1 A2 A3 A4 A5 => @Asan.ZL2W.RtWireHarnB.HFZ_rt CE RtHeapInst2.BUD2 RtHeapInst2.NLIVE2
                (@RtHeapInst2.rt_heap2 CE) F fuel Y d A1 A2 A3 A4 A5)
              (Asan.ZL2W.RtWireHarn.HRT_of_RT HRTM) AsanOnly.ZL2W.RtWireMain.FOKr_mono HLC ShippedBudgets.lim_source en
                inp AsanOnly.ZL2W.RtWireTop.lim2_source_ok Hve Hvi)
    as [fuel Hw].
  exists fuel. apply etwf_fo_leaves. exact (Hw _ _ (conj eq_refl eq_refl)).
Qed.

(** the image as the graded row's text names it *)
Definition row_img : Image :=
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

(** the machine law at 1.4: RT_MODEL at 1.4 and the launch premise give the core at the list *)
Definition H_MACH14 (S : list word) : Prop :=
  Asan.ZL2W.RtWireHarn.RT_MODEL_txt -> AsanOnly.ZL2W.RtWireTop.LC_RT_prop -> halts_core forced_only_cfg
    ShippedBudgets.lim_source S row_img.

Theorem h_mach_rt14 : forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S -> H_MACH14 S.
Proof. intros S H0 H2 HRT HLC. exact (rt_halts_plain_of_RT14 HRT HLC S H0 H2). Qed.

(** the graded row's statement at the list, from RT_MODEL at 1.4 and the launch premise *)
Theorem halts_plain_row14 : Asan.ZL2W.RtWireHarn.RT_MODEL_txt -> AsanOnly.ZL2W.RtWireTop.LC_RT_prop ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S row_img.
Proof.
  intros HRT HLC S H0 H2. apply halts_allowed_T_scfg_budgets_of_core. exact (h_mach_rt14 S H0 H2 HRT HLC).
Qed.

(** the graded row's exit list [0; 2], word for word *)
Definition EXITS02 : list word := [Z_to_bv 64 0; Z_to_bv 64 2].

Theorem halts_plain_row14_exits02 : Asan.ZL2W.RtWireHarn.RT_MODEL_txt -> AsanOnly.ZL2W.RtWireTop.LC_RT_prop ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source EXITS02 row_img.
Proof.
  intros HRT HLC. apply (halts_plain_row14 HRT HLC); unfold EXITS02; [left; reflexivity| right; left; reflexivity].
Qed.
