(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import A.Shadow A.RT_iface A.RT_state A.RT_rep A.RT_malcore_stmt A.RT_refillstmt A.RT_sys_stmt A.RT_sys_fixed A.RT_sys_grant A.RT_sys_madvise A.RT_sys_munmap A.RT_refill A.RT_contracts A.RT_malsec A.RT_freestmt A.RT_drain_ldefs A.RT_drain_istmt A.RT_drain_fin A.RT_freeFin A.RT_dsec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCA_eq : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
    (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok))
       fixed_commit_ok).
