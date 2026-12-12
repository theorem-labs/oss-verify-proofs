(* w5-carry r2 (unit-d): MallocP/RF_alloc_slot.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.SysStep asan_agrees.Lib.SFModel asan_agrees.Lib.ITree asan_agrees.Lib.Nodes asan_agrees.Lib.Decode asan_agrees.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.World.Src_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require Import MallocTree MallocFacts_A MallocHINV Malloc_fp MallocFacts_AS ASlot_I ASlot_M0 MallocFacts_AM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Spec.STree asan_agrees.Spec.Malloc asan_agrees.Spec.MallocCtrl asan_agrees.Spec.Monad plain_halts.Spec.Prog.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocRep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMallocTree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RMalloc_fp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RAllocSlot_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_I.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_am_P.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RF_alloc_meta.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.MallocP.RASlot_M6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Malloc Require MallocFacts_inv4.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Malloc.CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma ras_pre2_intro : forall st LB t sc n, RAREACH st LB -> RMFACTS st LB -> (s_tick st < t)%N -> 0 <= sc < 48 -> 0 <= n < 2^32 ->
  n + 4 <= 16 * size_class sc -> ras_pre2 st (set_tick t st) sc n FUEL.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st LB t sc n AR MF TT SC N FIT. split; [| split; [| split; [| repeat split; lia]]].
  - exists LB. split; [exact AR| apply ist_top; exact TT].
  - apply ER_refl_tick.
  - apply ALLC_tick; [| exact TT]. exact (mf_cell_ticks _ _ MF).
Qed.

Theorem ralloc_slot_spec : ralloc_slot_stmt ras_pre2 as_inv2.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold ralloc_slot_stmt. intros fuel.
  exact (ralloc_slot_ok ram_pre ralloc_meta_spec MallocFacts_inv4.ist_ampre_proof fuel).
Qed.
End WithCeiling0.
