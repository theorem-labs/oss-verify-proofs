(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst ZApiF ZHarnessF ZInstF ZHarnessFok ZApiOkF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs TopA_iodefs TopA_io RT_iclifts R_isPoisoned RT_xfacts RT_stackmalloc D_defs D_libiface L_libA
  N_calz Zlib_iface Zf_iface Zf_needs Zf_closed Zc_zrdA Zf_iend_ifaceF Z_trees_closedA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Zf_h_flush Zf_h_sync N_needsF Zf_deflateA Zg_defl_closed3A Zf_dendA Zf_dinitA
  Zg_zlib_infl_closedFA Zg_isync_topA Zf_iendA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require ZFlushClenF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* Zf_closed r11's HZB at the_zapiF: both bounds are Z/Deflate.compressBound_m *)
#[local] Transparent the_zapi.
Lemma hzb_flushM : forall n, ZF_MIN <= n <= ZF_MAX -> zf_bound the_zapiF n = z_bound the_zapi n.
Proof. intros n _. reflexivity. Qed.

Section Members.
Hypothesis RC : rt_contracts RTA.

Let AF : art_facts RTA := rc_facts RTA RC.

Lemma dinit_membersF : deflateInit_cpsA RTA RCA.
Proof using RC.
  exact (Zf_dinitA.deflateInit_proofFA RTA AF rta_art_xfacts (rc_malloc RTA RC) (rc_asan_memset RTA RC)
           (tr_init_closedA RTA RC)).
Qed.

Lemma needs_membersF : zf_needs RTA OUT_repA ERR_repA IO_FPA.
Proof using RC. exact (N_needsF.zf_needsA RC rta_io (rta_calloc_sec grant_node_ok fixed_commit_pab_ok)). Qed.

(* TopA_io's rta_drv is stated in a section over AF and IOC *)
Lemma drv_membersF : forall Σ m, ART RTA Σ m -> drv_consts m.
Proof using RC. exact (rta_drv AF rta_io). Qed.

Lemma dend_membersF : deflateEnd_cpsF RTA RCA.
Proof using RC.
  eapply (Zf_dendA.deflateEnd_proofF RTA).
  all: first
    [ exact AF | exact rta_art_xfacts | exact (rc_free RTA RC)
    | (intros m S ch ds ZR; first [ exact ZR | (rewrite RCA_d in ZR; exact ZR) ]) ].
Qed.

Lemma iend_membersF : inflateEnd_cpsF RTA.
Proof using RC.
  eapply Zf_iendA.inflateEnd_proofF.
  all: first [ exact AF | exact rta_art_xfacts | exact (rc_free RTA RC) ].
Qed.

Lemma tfl_membersF : rtest_flush_cpsA the_zapiF RTA OUT_repA ERR_repA IO_FPA.
Proof using RC.
  eapply (Zf_h_flush.rtest_flush_proofF RTA AF) with (R := RCA).
  all: first
    [ exact drv_membersF | exact ERR_locA | exact OUT_locA | exact IO_imgA | exact needs_membersF
    | exact rta_stack_malloc_2 | exact rta_asan_memset | exact dinit_membersF | exact dend_membersF
    | exact (Zf_deflateA.deflate_proofF RTA AF (Zg_defl_closed3A.deflate_in_closedG3 RTA RC) RCA eq_refl) ].
Qed.

Lemma tsy_membersF : rtest_sync_cpsA the_zapiF RTA OUT_repA ERR_repA IO_FPA.
Proof using RC.
  eapply (Zf_h_sync.rtest_sync_proofF RTA AF).
  all: first
    [ exact drv_membersF | exact ERR_locA | exact OUT_locA | exact IO_imgA | exact needs_membersF
    | exact rta_stack_malloc_2 | exact rta_asan_memset | exact iend_membersF
    | exact (Zg_zlib_infl_closedFA.inflateInit_closedF RTA RC)
    | exact (Zg_zlib_infl_closedFA.inflate_closedF0 RTA RC)
    | exact (Zg_zlib_infl_closedFA.inflate_closedF4 RTA RC)
    | exact (Zg_isync_topA.inflateSync_proofF RTA AF rta_stack_malloc_0 rta_asan_memset) ].
Qed.

Theorem fuzz_one_membersF : fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A.
Proof using RC.
  exact (fuzz_one_of_walksF the_zapiF (fun _ => eq_refl) (fun _ => eq_refl) ZFlushClenF.zf_clen_ok_inst the_zapiF_ok
           hzb_flushM RTA OUT_repA ERR_repA IO_FPA RC drv_membersF OUT_locA ERR_locA IO_imgA needs_membersF
           tfl_membersF tsy_membersF).
Qed.
End Members.
