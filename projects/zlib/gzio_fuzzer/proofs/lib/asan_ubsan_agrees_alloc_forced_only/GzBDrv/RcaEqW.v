(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import A.Shadow B.RT_iface B.RT_state B.RT_rep B.RT_malcore_stmt B.RT_refillstmt B.RT_sys_stmt B.RT_sys_fixed B.RT_sys_grant B.RT_sys_madvise B.RT_sys_munmap B.RT_refill B.RT_contracts B.RT_malsec B.RT_freestmt B.RT_drain_ldefs B.RT_drain_istmt B.RT_drain_fin B.RT_freeFin B.RT_dsec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCA_eq : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
    (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok))
       fixed_commit_ok).
