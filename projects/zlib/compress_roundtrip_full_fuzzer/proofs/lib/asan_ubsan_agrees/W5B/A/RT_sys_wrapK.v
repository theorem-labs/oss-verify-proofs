(* w5b-carry (          ): A/RT_sys_wrapK.v, from W5A md5                                  *)
(*                         (v2, on RT_vmgrow r2), FREE of the RT frame: the K node FREE's drain uses for its primary
   MAP_FIXED items, taken from MALLOC (B)'s V node through FREE's class (every vm_grow step is a vm_keep step).
   No copy of the fixed-commit record is needed. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.

Lemma fixed_commit_okK : fixed_commit_nodeV -> fixed_commit_nodeK.
Proof.
  intros FV Σ Σ' PMc Pm K addr len HPMc.
  exact (FV Σ Σ' PMc Pm K addr len (vmkeep_vmgrow PMc HPMc)).
Qed.
