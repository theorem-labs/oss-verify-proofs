(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiF ZHarnessF ZHarnessFok ZApiOkF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface L_libA Zlib_iface Zf_needs Zf_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zf_h_fuzz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Closed.
Variable za : zapiF.
Hypothesis HMSG : forall payload, harness_msg payload = harness_msgsF za payload.
Hypothesis HEXIT : forall payload, harness_exit payload = None.
Hypothesis HCLEN : zf_clen_ok za.
Hypothesis ZOK : zapiF_ok za.
Hypothesis HZB : forall n, ZF_MIN <= n <= ZF_MAX -> zf_bound za n = z_bound the_zapi n.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Hypothesis RC : rt_contracts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zf_needs RT OUT_rep ERR_rep IO_FP.

Hypothesis TFL : rtest_flush_cpsA za RT OUT_rep ERR_rep IO_FP.
Hypothesis TSY : rtest_sync_cpsA za RT OUT_rep ERR_rep IO_FP.
Theorem fuzz_one_of_walksF : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB_A.
Proof using za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc IO_img NEEDS TFL TSY.
  exact (Zf_h_fuzz.fuzz_one_of_walksF za HMSG HEXIT HCLEN ZOK HZB RT OUT_rep ERR_rep IO_FP RC AF_DRV OUT_loc ERR_loc
           IO_img NEEDS TFL TSY).
Qed.
End Closed.
