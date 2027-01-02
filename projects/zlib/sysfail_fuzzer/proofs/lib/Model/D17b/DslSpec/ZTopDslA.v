(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZTopDslA to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkTop.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Prog PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require SpinAlgU2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require AsanTailLift.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require PropExec.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Theorem side_ok_equiv_budgets :
  forall (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam) (limS limT : Z),
    side_ok segsS pcS phS limS TS ->
    side_ok segsT pcT phT limT TT ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg limS limT (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS segsT pcT phT TS TT limS limT HS HT HEQ enS enT inp HvS HvT Hvi0 _.
  pose proof (valid_input_either_of_valid_input _ Hvi0) as Hvi.
  destruct (HS enS inp HvS Hvi) as [HtrS HerrS].
  destruct (HT enT inp HvT Hvi) as [HtrT HerrT].
  split; [exact HerrS|]. split; [exact HerrT|].
  eapply trace_equiv_trans; [exact HtrS|].
  eapply trace_equiv_trans; [exact (HEQ enS enT inp HvS HvT Hvi)|].
  apply trace_equiv_sym. exact HtrT.
Qed.

 
Lemma san_lim_source : 2^31 <= SanitizerBudgets.lim_source.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma san_lim_target : SanitizerBudgets.lim_target = target_alloc_limit.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation PRS := DPImg.PREAD_STAGE.
#[local] Abbreviation ASEGS := AImg.asegs.   #[local] Abbreviation APC := AImg.a_init_pc.   #[local] Abbreviation APH := AImg.a_phdrs.

Section TopA.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  #[local] Abbreviation TP := (tP zstepD zkill_def zkill_inf zser_def zser_inf).

   
  Hypothesis PIMPL : plainD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf.
  Hypothesis MOKP : model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf PSEGS PPC PPH PRS.

  

  Variable TA : tfam.
  

  Hypothesis TA_MAIN : forall en inp, valid_entry (mkImage ASEGS APC APH) en inp -> valid_input_either inp ->
    TA inp en [] /\ forall ms mo, MainEntry.amain_at en inp ms mo ->
      SpinAlgU2.srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
        (mkCfg (AsanTailLift.msrom (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS.PropExec.seg_rom
                  (run_segments ASEGS inp (en_sp en) (en_mmap_base en))) ms) mo) (TA inp en).
   
  Hypothesis EQVA : forall enS enT inp,
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) enT inp -> valid_input_either inp ->
    trace_equiv (tree_traces (TP inp enS) (mo0 PSEGS SanitizerBudgets.lim_source enS inp)) (TA inp enT).

  Lemma plain_tree_okD_san : tree_ok PSEGS PPC PPH SanitizerBudgets.lim_source TP (epost (fun (_ : unit) (_ : machine_state) => True)).
  Proof.
    intros en inp Hen Hinp. split; [exact (PIMPL en inp Hen Hinp)|].
    exact (MOKP SanitizerBudgets.lim_source en inp san_lim_source Hen Hinp).
  Qed.

  Lemma asan_side_okA : side_ok ASEGS APC APH SanitizerBudgets.lim_target TA.
  Proof. rewrite san_lim_target. exact (MainEntry.asan_side_ok TA TA_MAIN). Qed.

   
  Theorem zc_dsl_asan :
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage PSEGS PPC PPH) (mkImage ASEGS APC APH).
  Proof.
    exact (side_ok_equiv_budgets PSEGS PPC PPH ASEGS APC APH _ TA _ _
             (side_ok_of_tree_ok PSEGS PPC PPH SanitizerBudgets.lim_source TP _ plain_tree_okD_san)
             asan_side_okA EQVA).
  Qed.
End TopA.
