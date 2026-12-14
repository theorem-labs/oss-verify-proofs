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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Ceiling plain_halts.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import MSafeFORt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireMain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtExit02M.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Import ListNotations.
Local Open Scope Z_scope.

Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtHeapInst2.
Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireTop.
Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireHarn.
Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireHarnB.
Module WM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtWireMain.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Module EM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2W.RtExit02M.

(** THE WIRING at 1.4 and the list: RT_MODEL (its text) and the launch premise give the plain image's halting with
    status 0 or 2 *)
Theorem rt_halts_plain_of_RT14 : WH.RT_MODEL_txt -> WT.LC_RT_prop ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_core forced_only_cfg ShippedBudgets.lim_source S
    (mkImage RI.rt_psegs Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof.
  intros HRTM HLC S H0 H2. apply (EM.rt_halts_core_of_model02 S H0 H2). intros en inp Hve Hvi.
  destruct (WT.rt_whole_fo HI2.BUD2 HI2.NLIVE2 WM.BUD2_ok WM.NLIVE2_ok (fun CE => @HI2.rt_heap2 CE) WH.FOKr
              (fun CE F fuel Y d A1 A2 A3 A4 A5 => @WB.HFZ_rt CE HI2.BUD2 HI2.NLIVE2 (@HI2.rt_heap2 CE) F fuel Y d A1 A2 A3 A4 A5)
              (WH.HRT_of_RT HRTM) WM.FOKr_mono HLC ShippedBudgets.lim_source en inp WT.lim2_source_ok Hve Hvi)
    as [fuel Hw].
  exists fuel. apply etwf_fo_leaves. exact (Hw _ _ (conj eq_refl eq_refl)).
Qed.

(** the image as the graded row's text names it *)
Definition row_img : Image :=
  mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
    Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs.

(** the machine law at 1.4: RT_MODEL at 1.4 and the launch premise give the core at the list *)
Definition H_MACH14 (S : list word) : Prop :=
  WH.RT_MODEL_txt -> WT.LC_RT_prop -> halts_core forced_only_cfg ShippedBudgets.lim_source S row_img.

Theorem h_mach_rt14 : forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S -> H_MACH14 S.
Proof. intros S H0 H2 HRT HLC. exact (rt_halts_plain_of_RT14 HRT HLC S H0 H2). Qed.

(** the graded row's statement at the list, from RT_MODEL at 1.4 and the launch premise *)
Theorem halts_plain_row14 : WH.RT_MODEL_txt -> WT.LC_RT_prop ->
  forall S : list word, In (Z_to_bv 64 0) S -> In (Z_to_bv 64 2) S ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source S row_img.
Proof.
  intros HRT HLC S H0 H2. apply halts_allowed_T_scfg_budgets_of_core. exact (h_mach_rt14 S H0 H2 HRT HLC).
Qed.

(** the graded row's exit list [0; 2], word for word *)
Definition EXITS02 : list word := [Z_to_bv 64 0; Z_to_bv 64 2].

Theorem halts_plain_row14_exits02 : WH.RT_MODEL_txt -> WT.LC_RT_prop ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source EXITS02 row_img.
Proof.
  intros HRT HLC. apply (halts_plain_row14 HRT HLC); unfold EXITS02; [left; reflexivity| right; left; reflexivity].
Qed.
