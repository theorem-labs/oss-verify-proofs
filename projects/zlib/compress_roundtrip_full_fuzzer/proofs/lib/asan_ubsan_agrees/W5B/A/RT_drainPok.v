(* w5b-carry (          ): A/RT_drainPok.v, from W5A md5                                  *)
(** * W5B.A.RT_drainPok - drain_stmt_p CLOSED (            ,           ,           section 2).  NEW.
    - [drain_stmt_p_ok]: RT_drainP.drain_ok_p at             's closed nodes, exactly as RT_freeKA.drain_stmt_ok
      closes drain_stmt from drain_ok: RT_sys_wrapK's fixed_commit_okK, RT_sys_nodesV's fixed_commit_okV, RT_dsec's
      item_sec_ok with RT_sys_nodesK's munmap_okK / madvise_okK;
    - [free_pass_closed]: free_pass_stmt with no premise (RT_freePass.free_pass at the two release nodes and this). *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_freePass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_drainP.

Theorem drain_stmt_p_ok : drain_stmt_p.
Proof.
  exact (drain_ok_p (fixed_commit_okK fixed_commit_okV) (fun p H => item_sec_ok p munmap_okK madvise_okK H)).
Qed.

Theorem free_pass_closed : free_pass_stmt.
Proof. exact (free_pass munmap_okK madvise_okK drain_stmt_p_ok). Qed.
