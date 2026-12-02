(* SPDX-License-Identifier: MIT *)
(** * GzDAB.DAB_BdArm: deflate()'s block_done arm at every flush, composed, on gzio's both image, the B twin of
    projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_BdArm.v

    [defl_bdarmG] discharges [DAB_Bstate.defl_run2G4]'s three block_done premises from one continuation at
    flush_pending's call ([B.Zg_defl_blocksA.DKFP3G]) on [Z.DeflateSafe.bdone_st X1 flush]:
    - Z_BLOCK: no work;
    - Z_PARTIAL_FLUSH: _tr_align ([DAB_BdAlign.defl_taG]);
    - the others: the empty stored block ([DAB_BdStored.cut_tsbG], [defl_tsbretG]), and at Z_FULL_FLUSH then
      CLEAR_HASH ([DAB_BdFull1.defl_clh1G], [DAB_BdFull2.cut_msetG]) and the lookahead reset
      ([DAB_BdFull3.defl_clh3G]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Zg_defl_ifaceA Z_defl_kitA Zg_defl_kitA Zg_defl_armsA Zg_defl_pendA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZG_dinit_kit Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Model DAB_TrAlign DAB_Bstate DAB_BdAlign DAB_BdStored DAB_BdFull1 DAB_BdFull2 DAB_BdFull3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Lemma keeps_hash_sizeDB : keeps ds_hash_size true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_lookaheadDB : keeps ds_lookahead true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma lookahead_clear_hashB : forall s, ds_lookahead (clear_hash s) = ds_lookahead s.
Proof. intros s. reflexivity. Qed.

(** [bdone_st] at each flush; the booleans are rewritten to constructors first, so that no conversion has to
    unfold [tr_stored_block] *)
Lemma bdone_st_f5B : forall s fl, fl = 5 -> bdone_st s fl = s.
Proof.
  intros s fl ->. unfold bdone_st.
  replace (Z.eqb 5 Z_PARTIAL_FLUSH) with false by reflexivity. replace (Z.eqb 5 Z_BLOCK) with true by reflexivity.
  change (negb true) with false. reflexivity.
Qed.

Lemma bdone_st_f1B : forall s fl, fl = 1 -> bdone_st s fl = tr_align s.
Proof.
  intros s fl ->. unfold bdone_st. replace (Z.eqb 1 Z_PARTIAL_FLUSH) with true by reflexivity. reflexivity.
Qed.

Lemma bdone_st_fsbB : forall s fl, fl <> 1 -> fl <> 5 -> fl <> 3 -> bdone_st s fl = tr_stored_block s None 0 0.
Proof.
  intros s fl N1 N5 N3. unfold bdone_st.
  assert (E1 : Z.eqb fl Z_PARTIAL_FLUSH = false) by (apply Z.eqb_neq; unfold Z_PARTIAL_FLUSH; lia).
  assert (E2 : Z.eqb fl Z_BLOCK = false) by (apply Z.eqb_neq; unfold Z_BLOCK; lia).
  assert (E3 : Z.eqb fl Z_FULL_FLUSH = false) by (apply Z.eqb_neq; unfold Z_FULL_FLUSH; lia).
  rewrite E1, E2, E3. change (negb false) with true. reflexivity.
Qed.

Lemma bdone_st_f3B : forall s fl, fl = 3 ->
  bdone_st s fl =
  (if Z.eqb (ds_lookahead (clear_hash (tr_stored_block s None 0 0))) 0
   then set_insert (set_block_start (set_strstart (clear_hash (tr_stored_block s None 0 0)) 0) 0) 0
   else clear_hash (tr_stored_block s None 0 0)).
Proof.
  intros s fl ->. unfold bdone_st.
  replace (Z.eqb 3 Z_PARTIAL_FLUSH) with false by reflexivity. replace (Z.eqb 3 Z_BLOCK) with false by reflexivity.
  replace (Z.eqb 3 Z_FULL_FLUSH) with true by reflexivity.
  change (negb false) with true. reflexivity.
Qed.

Section BDARM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTA : tr_align_stmtA RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable B : Z.
Variable POST : config -> Prop.
Local Notation CK' := (CK RT PMc POST).

Lemma defl_bdarmG : forall Σ c X1,
  bd_ok X1 flush -> c <= B ->
  (forall Σ', DKFP3G RT Σ0 L flush rest0 lo r me Σ' c (CK' Σ') (bdone_st X1 flush)) ->
  (flush = 5 -> DKFP3G RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush = 1 -> DKTAG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush <> 1 -> flush <> 5 -> DKTSBG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X1).
Proof using HTA HTSB MSET FDO MST CTX AF.
  intros Σ c X1 (BOK1 & BOKS & BOK3) HC K.
  split; [| split].
  - intros F5. pose proof (K Σ) as KS. rewrite (bdone_st_f5B X1 flush F5) in KS. exact KS.
  - intros F1. destruct (BOK1 F1) as (BI & RPA). apply (defl_taG RT AF HTA Σ0 L flush inp rest0 lo r me CTX Σ c _ X1 BI RPA).
    pose proof (K Σ) as KS. rewrite (bdone_st_f1B X1 flush F1) in KS. exact KS.
  - intros N1 N5. destruct (BOKS N1 N5) as (BI & RPS).
    apply (cut_tsbG RT AF HTSB Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B POST Σ c X1 BI RPS HC).
    intros Σ'. apply (defl_tsbretG RT Σ0 L flush inp rest0 lo r me CTX Σ' c).
    + intros N3. pose proof (K Σ') as KS. rewrite (bdone_st_fsbB X1 flush N1 N5 N3) in KS. exact KS.
    + intros F3 x10. destruct (BOK3 F3) as (EHX & RLA).
      pose proof (k_tr_stored_block _ _ _ keeps_hash_sizeDB eq_refl X1 None 0 0) as EHT. rewrite EHX in EHT.
      pose proof (k_tr_stored_block _ _ _ keeps_lookaheadDB eq_refl X1 None 0 0) as ELT.
      apply (defl_clh1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c _ _ EHT).
      apply (cut_msetG RT AF MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST Σ' c _ EHT).
      intros Σ''. apply (defl_clh3G RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c).
      * rewrite lookahead_clear_hashB, ELT. exact RLA.
      * pose proof (K Σ'') as KS. rewrite (bdone_st_f3B X1 flush F3) in KS. exact KS.
Qed.
End BDARM.
