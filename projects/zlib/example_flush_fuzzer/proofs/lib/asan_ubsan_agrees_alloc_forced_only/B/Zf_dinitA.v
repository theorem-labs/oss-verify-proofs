(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel ZProg RefDeflSafeI5b HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat ZPat ZApiOk DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_zrdA Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4 I_lkit D_rlkit Zg_dresetGA Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require HarnessCompress ZApiInstC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_zriA Zc_zrdA Zf_dinitGAm1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the model at Z_DEFAULT_COMPRESSION: image-free, as in A/Zf_dinitA *)
Lemma dinitF_init_m1 : d_init the_zapi = ZApiInstC.zdc_init (-1).
Proof.
  with_strategy transparent [the_zapi] (change (d_init the_zapi) with ZApiInst.zd_init).
  unfold ZApiInst.zd_init, ZApiInstC.zdc_init, ZApiInst.ds0, ZApiInst.dz0, HarnessCompress.dsC, HarnessCompress.dzC,
    HarnessCompress.dinitC, HarnessCompress.dinitC_run, ZApiInst.dinit0, HarnessSmall.dinit_run.
  try change ZIface.Z_DEFAULT_COMPRESSION with (-1).
  reflexivity.
Qed.

Lemma dinitF_dinitC_m1 : HarnessCompress.dinitC (-1) = HarnessCompress.dinitC 6.
Proof. vm_compute. reflexivity. Qed.

Lemma dinitF_init_6 : d_init the_zapi = ZApiInstC.zdc_init 6.
Proof.
  rewrite dinitF_init_m1. unfold ZApiInstC.zdc_init, HarnessCompress.dsC, HarnessCompress.dzC.
  rewrite dinitF_dinitC_m1. reflexivity.
Qed.

Lemma dinitF_cost : ZA_DINIT_COST = ZA_DINITG_COST.
Proof. unfold ZA_DINIT_COST, ZA_DINITG_COST. with_strategy transparent [the_zapi] reflexivity. Qed.

Lemma dinitF_version_byte : forall (m : word -> option byte), mem_inv bsegs m -> bytes_at bsegs m A_ZVERSION [Z_to_bv 8 49].
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold A_ZVERSION; lia| cbn; unfold A_ZVERSION; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Lemma dinitF_ro_C1 : forall (m : word -> option byte) a b, bytes_at bsegs m a [b] -> ro_cells bsegs m a [C1 b].
Proof.
  intros m a b H. split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact H]. pose proof (proj1 H). lia.
Qed.

(* acc of the version literal from the ACC_LITS rows, wherever its row is *)
Ltac dinitF_acc_from_lits L :=
  match type of L with
  | Forall _ ((?a, ?n) :: _) =>
      first [ apply (acc_sub _ _ a n); [exact (Forall_inv L)| unfold A_ZVERSION; lia| unfold A_ZVERSION; lia]
            | apply Forall_inv_tail in L; dinitF_acc_from_lits L ]
  end.

Section DINITF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MAL : malloc_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.

Theorem deflateInit_proofFA : deflateInit_cpsA RT RCA.
Proof using AF AXF MAL MSET TRINIT.
  unfold deflateInit_cpsA.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo.
  intros FDO MST E0 E1 E2 E3 ETP STRM SOK ENV LIBm LIVB CRED.
  pose proof ENV as (ART0 & MI0 & _).
  assert (VBY : ro_cells bsegs m A_ZVERSION [C1 (Z_to_bv 8 49)]) by exact (dinitF_ro_C1 m A_ZVERSION _ (dinitF_version_byte m MI0)).
  assert (VACC : acc bsegs m A_ZVERSION 1).
  { pose proof (af_acc_lits RT AF Σ m ART0) as L. unfold ACC_LITS in L. dinitF_acc_from_lits L. }
  assert (CRG : ZA_DINITG_COST <= rt_credit RT Σ) by (rewrite <- dinitF_cost; exact CRED).
  pose proof (deflateInit_proofGAm1 RT AF AXF MAL MSET TRINIT 6 eq_refl A_ZVERSION
                ltac:(unfold A_ZVERSION; lia) ltac:(unfold A_ZVERSION, ZA_SEGTOP; lia) ltac:(unfold A_ZVERSION; reflexivity)) as HG.
  unfold deflateInit_cpsGm1 in HG.
  specialize (HG Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S ni ai ti no ao to p1 p2 jmsg jstate jrest lo
                 FDO MST E0 E1 E2 E3 ETP STRM SOK ENV LIBm VBY VACC LIVB CRG).
  eapply cps_conseq; [exact HG| intros c Hc; exact Hc|].
  intros c (Σ' & As & Aw & Ap & Ah & Ab & G & HA & LV & FR & SP & CR).
  exists Σ', As, Aw, Ap, Ah, Ab. split.
  - apply (ASTA_conseq RT Σ' PMc _ _ c HA).
    intros ms (m' & RET & AFT & PRES & PUB & DQ). exists m'.
    split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|]. split; [exact PUB|].
    cbv beta iota delta [Spatial.holds Private.shadow].
    rewrite RCA_d. rewrite dinitF_init_6.
    exact (zr_dCA_init m' (Z_drep.mkDL S As Aw Ap Ah Ab 0 0) G 6 ltac:(lia) DQ).
  - split; [exact LV|]. split; [exact FR|]. split; [exact SP|]. rewrite dinitF_cost. exact CR.
Qed.
End DINITF.
