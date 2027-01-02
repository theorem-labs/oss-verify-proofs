(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit R_m2s I_consts I_qck I_iodefs RT_state RT_rep RT_facts0 RT_iclifts R_isPoisoned TopA_iodefs TopA_io N_calz Zf_needs N_zfwrite N_zfprintf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zhf_unwind_ok_ch : forall (m : mem) ra s0 sp, zhf_unwind_ok ra s0 sp -> unwind_ch m ra s0 sp.
Proof.
  intros m ra s0 sp (HI & HS). apply unwind_ok_ch. split; [| exact HS].
  unfold ZHF_ALLOC_RAS in HI. unfold ALLOC_RAS.
  destruct HI as [<-|[<-|[<-|[<-|[]]]]]; repeat (first [left; reflexivity | right]).
Qed.

Section Needs.
Hypothesis RC : rt_contracts RTA.
Hypothesis IOC : forall Σ m, ART RTA Σ m -> io_consts m.
Hypothesis CSEC : calloc_contract_sec.

Lemma calloc_zfA : calloc_zhf_contract RTA.
Proof using RC CSEC.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m k sz lo
    FDO MST Hk Hsz Hn Ha0 Ha1 Htp Hlen Hcr ART0 MI0 CALL UOK.
  pose proof (zhf_unwind_ok_ch m ra s0 sp UOK) as UCH.
  destruct (Z_le_gt_dec (k * sz) 64512) as [SMALL|BIG].
  - pose proof (rc_calloc RTA RC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m k sz lo
                  FDO MST ltac:(lia) ltac:(lia) ltac:(lia) Ha0 Ha1 Htp Hlen Hcr ART0 MI0 CALL UCH) as H.
    unfold calloc_post in H. exact H.
  - pose proof (CSEC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m k sz lo
                  FDO MST ltac:(lia) ltac:(lia) ltac:(lia) Ha0 Ha1 Htp Hlen Hcr ART0 MI0 CALL UCH) as H.
    unfold calloc_post in H. exact H.
Qed.

Lemma free_zfA : free_zhf_contract RTA.
Proof using RC.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
    FDO MST HIN Ha0 Htp ART0 MI0 CALL UOK.
  exact (rc_free RTA RC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
           FDO MST HIN Ha0 Htp ART0 MI0 CALL (zhf_unwind_ok_ch m ra s0 sp UOK)).
Qed.

Theorem zf_needsA : zf_needs RTA OUT_repA ERR_repA IO_FPA.
Proof using RC IOC CSEC.
  pose proof (rc_facts RTA RC) as AF.
  pose proof rip_proof as RIP.
  constructor.
  - intros Σ m HA. exact (io_acc_at m (IOC Σ m HA) STDERR_VAR 8 ltac:(unfold STDERR_VAR; io_in)).
  - exact calloc_zfA.
  - exact free_zfA.
  - exact (fprintf_zhf_ok RTA AF RIP rta_shw (rta_pf IOC)).
  - exact (fwrite_zhf_ok RTA AF (rta_icpt IOC) RIP rta_shw).
Qed.
End Needs.
