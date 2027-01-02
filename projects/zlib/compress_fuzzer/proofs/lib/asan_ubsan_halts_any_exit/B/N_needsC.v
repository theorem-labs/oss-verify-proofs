(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/TopA_io.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 50 of its 66 lines of code are new or changed and 143 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit R_m2s I_consts I_qck I_iodefs I_strnlenw RT_state RT_rep RT_facts0 RT_iclifts R_isPoisoned TopA_iodefs TopA_io N_cmpw N_cmpl N_calz Zh_needs Zlib_iface Zc_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Needs.
Hypothesis RC : rt_contracts RTA.
Hypothesis IOC : forall Σ m, ART RTA Σ m -> io_consts m.
Hypothesis CSEC : calloc_contract_sec.

Lemma rta_cmp : forall Σ m, ART RTA Σ m -> icells_cmp m /\ m2s_cells m.
Proof using IOC.
  intros Σ m HA. pose proof (IOC Σ m HA) as IO.
  pose proof (rta_ic Σ m HA) as (_ & _ & _ & IC4 & IC5).
  destruct IC4 as (G70 & _ & _ & _ & _ & AI & _).
  apply ro_split1 in G70 as [G70 _].
  split; [| exact IC5]. unfold icells_cmp.
  split; [exact G70|].
  split; [exact (io_ro_at m IO 0x158ee6 _ ltac:(io_in))|].
  split; [exact (io_ro_at m IO 0xc0110 _ ltac:(io_in))| exact AI].
Qed.

Lemma zc_bound_max : zc_bound the_zapiC ZC_MAX = ZC_MAX + 333.
Proof. rewrite zc_bound_eqn by (unfold ZC_MAX; lia). reflexivity. Qed.

Lemma calloc_zcA : calloc_zc_contract RTA.
Proof using RC CSEC.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sz lo
    FDO MST Hsz Ha0 Ha1 Htp Hlen Hcr ART0 MI0 CALL UCH.
  rewrite zc_bound_max in Hsz. unfold ZC_MAX in Hsz.
  assert (Hcr1 : mcost (1 * sz) <= rt_credit RTA Σ) by (rewrite Z.mul_1_l; exact Hcr).
  destruct (Z_le_gt_dec sz 64512) as [SMALL|BIG].
  - pose proof (rc_calloc RTA RC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 1 sz lo
                  FDO MST ltac:(lia) ltac:(lia) ltac:(lia) Ha0 Ha1 Htp Hlen Hcr1 ART0 MI0 CALL UCH) as H.
    unfold calloc_post in H. rewrite Z.mul_1_l in H. exact H.
  - pose proof (CSEC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m 1 sz lo
                  FDO MST ltac:(lia) ltac:(lia) ltac:(lia) Ha0 Ha1 Htp Hlen Hcr1 ART0 MI0 CALL UCH) as H.
    unfold calloc_post in H. rewrite Z.mul_1_l in H. exact H.
Qed.

Theorem zc_needsA : zc_needs RTA.
Proof using RC IOC CSEC.
  pose proof (rc_facts RTA RC) as AF.
  pose proof rip_proof as RIP.
  constructor.
  - exact calloc_zcA.
  -
    intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sz lo
      FDO MST Hsz Ha0 Htp Hlen Hcr ART0 MI0 CALL UCH.
    exact (rc_malloc RTA RC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sz lo
             FDO MST ltac:(unfold ZC_MAX in Hsz; lia) Ha0 Htp Hlen Hcr ART0 MI0 CALL UCH).
  -
    intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
      FDO MST HIN Ha0 Htp ART0 MI0 CALL UCH.
    exact (rc_free RTA RC Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p n lo
             FDO MST HIN Ha0 Htp ART0 MI0 CALL UCH).
  - exact (bcmp_zh_ok RTA AF RIP rta_shw rta_cmp).
  - exact (rc_asan_memcpy RTA RC).
  - exact (rc_asan_memset RTA RC).
  - exact (rc_stack_malloc_1 RTA RC).
  - exact (rc_stack_malloc_2 RTA RC).
  -
    intros Σ m HA. exact (io_acc_at m (IOC Σ m HA) STDERR_VAR 8 ltac:(unfold STDERR_VAR; io_in)).
Qed.
End Needs.
