(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_drainPok.v, from W5A md5                                  *)
(** * W5B.A.RT_drainPok - drain_stmt_p CLOSED (            ,           ,           section 2).  NEW.
    - [drain_stmt_p_ok]: RT_drainP.drain_ok_p at             's closed nodes, exactly as RT_freeKA.drain_stmt_ok
      closes drain_stmt from drain_ok: RT_sys_wrapK's fixed_commit_okK, RT_sys_nodesV's fixed_commit_okV, RT_dsec's
      item_sec_ok with RT_sys_nodesK's munmap_okK / madvise_okK;
    - [free_pass_closed]: free_pass_stmt with no premise (RT_freePass.free_pass at the two release nodes and this). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_nodesK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_nodesV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_wrapK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeFin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freePass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drainP.

Theorem drain_stmt_p_ok : drain_stmt_p.
Proof.
  exact (drain_ok_p (fixed_commit_okK fixed_commit_okV) (fun p H => item_sec_ok p munmap_okK madvise_okK H)).
Qed.

Theorem free_pass_closed : free_pass_stmt.
Proof. exact (free_pass munmap_okK madvise_okK drain_stmt_p_ok). Qed.
