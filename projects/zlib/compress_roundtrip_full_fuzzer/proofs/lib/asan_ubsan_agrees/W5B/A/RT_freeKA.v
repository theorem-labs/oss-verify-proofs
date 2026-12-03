(* w5b-carry (          ): A/RT_freeKA.v, from W5A md5                                  *)
(** * W5B.A.RT_freeKA — the free's K contract from its one open statement (            ,           ).  NEW.
    - [drain_stmt_ok]: drain_stmt is CLOSED: RT_drain_fin.drain_ok at RT_sys_wrapK's fixed_commit_okK and RT_dsec's
      item_sec_ok, whose node premises are RT_sys_nodesK's munmap_okK / madvise_okK and RT_sys_nodesV's
      fixed_commit_okV;
    - [free_KA_of_pass]: free_contractKA from free_pass_stmt alone (RT_freeFin.rta_freeK).
    With             's free_pass (munmap_nodeK -> madvise_nodeK -> drain_stmt_p -> free_pass_stmt), free_contractKA
    follows from drain_stmt_p alone. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmkeep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmtK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_nodesK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_nodesV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_wrapK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freestmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_dsec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drain_fin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeKdef.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freeFin.

Theorem drain_stmt_ok : drain_stmt.
Proof.
  exact (drain_ok (fixed_commit_okK fixed_commit_okV) (fun p H => item_sec_ok p munmap_okK madvise_okK H)).
Qed.

Theorem free_KA_of_pass : free_pass_stmt -> free_contractKA.
Proof.
  intros FP. exact (rta_freeK drain_stmt_ok (fixed_commit_okK fixed_commit_okV) fixed_commit_okV FP).
Qed.
