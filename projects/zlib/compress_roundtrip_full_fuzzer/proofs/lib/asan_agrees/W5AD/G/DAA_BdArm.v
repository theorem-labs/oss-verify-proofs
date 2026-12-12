(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/DAA_BdArm.v md5                                 ; global table               (0 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_BdArm.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_BdArm.v, source md5                                  *)
(** * GzDAA.DAA_BdArm: deflate()'s block_done arm at every flush, composed, on gzio's ASan image (gzio P2a)

    [defl_bdarmG] discharges [DAA_Bstate.defl_run2G4]'s three block_done premises from one continuation at
    flush_pending's call ([A.Zg_defl_blocksA.DKFP3G]) on [Z.DeflateSafe.bdone_st X1 flush]:
    - Z_BLOCK: no work;
    - Z_PARTIAL_FLUSH: _tr_align ([DAA_BdAlign.defl_taG]);
    - the others: the empty stored block ([DAA_BdStored.cut_tsbG], [defl_tsbretG]), and at Z_FULL_FLUSH then
      CLEAR_HASH ([DAA_BdFull1.defl_clh1G], [DAA_BdFull2.cut_msetG]) and the lookahead reset
      ([DAA_BdFull3.defl_clh3G]).
    The plain twin is [GzDA.DA_Bstate.defl_bstate4]'s block_done case. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzDAA.DAA_Model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_TrAlign.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Bstate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_BdAlign.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_BdStored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_BdFull1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_BdFull2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_BdFull3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_HfModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_RlModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_daaModelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Lemma keeps_hash_sizeD : keeps ds_hash_size true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_lookaheadD : keeps ds_lookahead true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma lookahead_clear_hash : forall s, ds_lookahead (clear_hash s) = ds_lookahead s.
Proof. intros s. reflexivity. Qed.

(** [bdone_st] at each flush; the booleans are rewritten to constructors first, so that no conversion has to
    unfold [tr_stored_block] *)
Lemma bdone_st_f5 : forall s fl, fl = 5 -> bdone_st s fl = s.
Proof.
  intros s fl ->. unfold bdone_st.
  replace (Z.eqb 5 Z_PARTIAL_FLUSH) with false by reflexivity. replace (Z.eqb 5 Z_BLOCK) with true by reflexivity.
  change (negb true) with false. reflexivity.
Qed.

Lemma bdone_st_f1 : forall s fl, fl = 1 -> bdone_st s fl = tr_align s.
Proof.
  intros s fl ->. unfold bdone_st. replace (Z.eqb 1 Z_PARTIAL_FLUSH) with true by reflexivity. reflexivity.
Qed.

Lemma bdone_st_fsb : forall s fl, fl <> 1 -> fl <> 5 -> fl <> 3 -> bdone_st s fl = tr_stored_block s None 0 0.
Proof.
  intros s fl N1 N5 N3. unfold bdone_st.
  assert (E1 : Z.eqb fl Z_PARTIAL_FLUSH = false) by (apply Z.eqb_neq; unfold Z_PARTIAL_FLUSH; lia).
  assert (E2 : Z.eqb fl Z_BLOCK = false) by (apply Z.eqb_neq; unfold Z_BLOCK; lia).
  assert (E3 : Z.eqb fl Z_FULL_FLUSH = false) by (apply Z.eqb_neq; unfold Z_FULL_FLUSH; lia).
  rewrite E1, E2, E3. change (negb false) with true. reflexivity.
Qed.

Lemma bdone_st_f3 : forall s fl, fl = 3 ->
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
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Variable POST : config -> Prop.
Local Notation CK' := (CK RT PMc POST).

Lemma defl_bdarmG : forall Σ c X1,
  bd_okG hsG lbG X1 flush -> c <= B ->
  (forall Σ', DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK' Σ') (bdone_st X1 flush)) ->
  (flush = 5 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush = 1 -> DKTAG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush <> 1 -> flush <> 5 -> DKTSBG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X1 (BOK1 & BOKS & BOK3) HC K.
  split; [| split].
  - intros F5. pose proof (K Σ) as KS. rewrite (bdone_st_f5 X1 flush F5) in KS. exact KS.
  - intros F1. destruct (BOK1 F1) as (BI & RPA). apply (defl_taG RT AF HTA Σ0 L flush inp rest0 lo r me CTX Σ c _ X1 BI RPA).
    pose proof (K Σ) as KS. rewrite (bdone_st_f1 X1 flush F1) in KS. exact KS.
  - intros N1 N5. destruct (BOKS N1 N5) as (BI & RPS).
    apply (cut_tsbG RT AF HTSB Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B POST Σ c X1 BI RPS HC).
    intros Σ'. apply (defl_tsbretG RT Σ0 L flush inp rest0 lo r me CTX Σ' c).
    + intros N3. pose proof (K Σ') as KS. rewrite (bdone_st_fsb X1 flush N1 N5 N3) in KS. exact KS.
    + intros F3 x10. destruct (BOK3 F3) as (EHX & RLA).
      pose proof (k_tr_stored_block _ _ _ keeps_hash_sizeD eq_refl X1 None 0 0) as EHT. rewrite EHX in EHT.
      pose proof (k_tr_stored_block _ _ _ keeps_lookaheadD eq_refl X1 None 0 0) as ELT.
      apply (defl_clh1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c _ _ EHT).
      apply (cut_msetG RT AF MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST Σ' c _ EHT).
      intros Σ''. apply (defl_clh3G RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c).
      * rewrite lookahead_clear_hash, ELT. exact RLA.
      * pose proof (K Σ'') as KS. rewrite (bdone_st_f3 X1 flush F3) in KS. exact KS.
Qed.
End BDARM.
