(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface ZA_kit Z_zriA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_updwA3 Zg_zlib_infl_closedA Zg_zlib_infl_closed4A Zg_inflate_topFLA Zg_infl_ifaceF Zg_iinitFA Zg_iinit_ifaceF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section WithRTF.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Let AF : art_facts RT := rc_facts RT RC.
Let UPDW : updatewindow_cpsG RT := updatewindow_proofG RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Theorem inflate_closedF0 : inflate_cpsF RT 0.
Proof. exact (inflate_proofFL RT AF (rc_stack_malloc_0 RT RC) UPDW Combined.adler32_gA 0 (or_introl eq_refl) (arms_okG_closed RT RC)). Qed.

Theorem inflate_closedF4 : inflate_cpsF RT 4.
Proof. exact (inflate_proofFL RT AF (rc_stack_malloc_0 RT RC) UPDW Combined.adler32_gA 4 (or_intror eq_refl) (arms_okG_closed4 RT RC)). Qed.

Theorem inflateInit_closedF : inflateInit_cpsF RT.
Proof. exact (inflateInit_proofF RT AF (rc_malloc RT RC) (rc_asan_memset RT RC)). Qed.
End WithRTF.
