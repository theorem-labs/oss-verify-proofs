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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtGlueFuel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World Require Import Src_zlib_compress_roundtrip_full_fuzzer_repro.
Local Open Scope Z_scope.

Module HI2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtHeapInst2.
Module WT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireTop.
Module WH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarn.
Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtWireHarnB.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImage.

Lemma BUD2_ok : 2 ^ 31 <= HI2.BUD2. Proof. unfold HI2.BUD2. lia. Qed.
Lemma NLIVE2_ok : 18 <= HI2.NLIVE2. Proof. unfold HI2.NLIVE2. lia. Qed.

(** more fuel keeps the harness's answer at every inode (RtGlueFuel.rtl_entry_more) *)
Lemma FOKr_mono : forall F f1 f2 d, (f1 <= f2)%nat -> WH.FOKr F f1 d -> WH.FOKr F f2 d.
Proof.
  intros F f1 f2 d Hle H ino. destruct (H ino) as [tr E]. exists tr.
  apply (RtGlueFuel.rtl_entry_more _ _ f1); [lia| exact E].
Qed.

(** THE WIRING: RT_MODEL (its text) and the launch premise of the driver's open give the plain image's halting at
    the graded budget *)
Theorem rt_halts_plain_of_RT : WH.RT_MODEL_txt -> WT.LC_RT_prop ->
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage RI.rt_psegs Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof.
  intros HRTM HLC.
  exact (@WT.rt_halts_core_shipped HI2.BUD2 HI2.NLIVE2 BUD2_ok NLIVE2_ok (fun CE => @HI2.rt_heap2 CE) WH.FOKr
           (fun CE F fuel Y d H1 H2 H3 H4 H5 => @WB.HFZ_rt CE HI2.BUD2 HI2.NLIVE2 (@HI2.rt_heap2 CE) F fuel Y d H1 H2 H3 H4 H5)
           (WH.HRT_of_RT HRTM) FOKr_mono HLC).
Qed.

(** the same image as the graded row's text names it (RtImage's SrcO_ module is an alias of Src_) *)
Corollary rt_halts_plain_of_RT_src : WH.RT_MODEL_txt -> WT.LC_RT_prop ->
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments
       Src_zlib_compress_roundtrip_full_fuzzer_repro.M.init_pc Src_zlib_compress_roundtrip_full_fuzzer_repro.M.phdrs).
Proof. exact rt_halts_plain_of_RT. Qed.
