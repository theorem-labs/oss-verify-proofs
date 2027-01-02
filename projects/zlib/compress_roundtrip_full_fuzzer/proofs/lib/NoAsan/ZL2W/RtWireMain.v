(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtWireMain
    The round-trip wiring, ASSEMBLED: the plain round-trip image (Src_zlib_compress_roundtrip_full_fuzzer_repro)
    halts (FOCore.halts_core at forced_only_cfg, the graded row's budget ShippedBudgets.lim_source, every exit
    status) from the round trip's RT_MODEL (here by its text, [RtWireHarn.RT_MODEL_txt]) and, on lps #2049, the
    launch premise of the driver's open ([RtWireTop.LC_RT_prop], a lemma hypothesis until #2049's launch clauses
    land):
    - ZL2W/RtWireTop.rt_halts_core_shipped, the machine half (RtWire14) with the model half (RtWireModel);
    - the heap: ZL2W/RtHeapInst2.rt_heap2 (2^31 bytes, 64 blocks);
    - the harness law: ZL2W/RtWireHarnB.HFZ_rt (both modes, ZL2W/RtMFoSF);
    - the coverage: ZL2W/RtWireHarn.HRT_of_RT, and [FOKr_mono] (more fuel keeps an answer). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtHeapInst2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtWireTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtWireHarn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2W.RtWireHarnB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGlueFuel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
Local Open Scope Z_scope.


Lemma BUD2_ok : 2 ^ 31 <= RtHeapInst2.BUD2. Proof. unfold RtHeapInst2.BUD2. lia. Qed.
Lemma NLIVE2_ok : 18 <= RtHeapInst2.NLIVE2. Proof. unfold RtHeapInst2.NLIVE2. lia. Qed.

(** more fuel keeps the harness's answer at every inode (RtGlueFuel.rtl_entry_more) *)
Lemma FOKr_mono : forall F f1 f2 d, (f1 <= f2)%nat -> NoAsan.ZL2W.RtWireHarn.FOKr F f1 d -> NoAsan.ZL2W.RtWireHarn.FOKr
  F f2 d.
Proof.
  intros F f1 f2 d Hle H ino. destruct (H ino) as [tr E]. exists tr.
  apply (RtGlueFuel.rtl_entry_more _ _ f1); [lia| exact E].
Qed.

(** THE WIRING: RT_MODEL (its text) and the launch premise of the driver's open give the plain image's halting at
    the graded budget *)
Theorem rt_halts_plain_of_RT : NoAsan.ZL2W.RtWireHarn.RT_MODEL_txt -> NoAsan.ZL2W.RtWireTop.LC_RT_prop ->
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage ubsan_halts.ZL2W.RtImage.rt_psegs Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof.
  intros HRTM HLC.
  exact (@NoAsan.ZL2W.RtWireTop.rt_halts_core_shipped RtHeapInst2.BUD2 RtHeapInst2.NLIVE2 BUD2_ok NLIVE2_ok (fun CE =>
    @RtHeapInst2.rt_heap2 CE) NoAsan.ZL2W.RtWireHarn.FOKr
           (fun CE F fuel Y d H1 H2 H3 H4 H5 => @NoAsan.ZL2W.RtWireHarnB.HFZ_rt CE RtHeapInst2.BUD2 RtHeapInst2.NLIVE2
             (@RtHeapInst2.rt_heap2 CE) F fuel Y d H1 H2 H3 H4 H5)
           (NoAsan.ZL2W.RtWireHarn.HRT_of_RT HRTM) FOKr_mono HLC).
Qed.

(** the same image as the graded row's text names it (RtImage's SrcO_ module is an alias of Src_) *)
Corollary rt_halts_plain_of_RT_src : NoAsan.ZL2W.RtWireHarn.RT_MODEL_txt -> NoAsan.ZL2W.RtWireTop.LC_RT_prop ->
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof. exact rt_halts_plain_of_RT. Qed.
