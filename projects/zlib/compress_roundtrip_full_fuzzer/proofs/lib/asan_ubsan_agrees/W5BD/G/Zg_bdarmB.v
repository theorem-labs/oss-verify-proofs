(* W5BD clone (                         ,                       ): W5BR/G/Zg_bdarmB.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_bdarmB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_bdarmB.v from live:BOBB/Zg_bdarmB.v, source md5                                  *)
(** * B.Zg_bdarmB: deflate()'s block_done arm at every flush, composed, on gzio's patched both image (gzio B2)

    [defl_bdarmGB] discharges [W5BR.G.Zg_defl_blocksA.defl_run2G]'s three block_done premises from one continuation at
    flush_pending's call ([W5BR.G.Zg_defl_blocksA.DKFP3G]) on [Z.DeflateSafe.bdone_st X1 flush]:
    - Z_BLOCK: no work;
    - Z_PARTIAL_FLUSH: _tr_align ([W5BR.G.Zg_bdalignB.defl_taGB]);
    - the others: the empty stored block ([W5BR.G.Zg_bdstoredB.cut_tsbGB], [defl_tsbretGB]), and at Z_FULL_FLUSH then
      CLEAR_HASH ([W5BR.G.Zg_bdfullB.defl_clh1GB], [cut_msetGB]) and the lookahead reset ([defl_clh3GB]).
    The B twin of [GzDAA.DAA_BdArm.defl_bdarmG]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pendA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_deflA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_tralignB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdalignB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdstoredB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_bdfullB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** the block_done arm's side conditions at each flush (the plain [GzDA.DA_Model.bd_ok], image-free) *)
Definition bd_okB (HS LB : Z) (X : deflate_state) (flush : Z) : Prop :=
  (flush = Z_PARTIAL_FLUSH -> BINV (4 * LB) X /\ ds_pending (tr_align X) <= 4 * LB)
  /\ (flush <> Z_PARTIAL_FLUSH -> flush <> Z_BLOCK -> BINV (4 * LB) X /\ ds_pending (tr_stored_block X None 0 0) <= 4 * LB)
  /\ (flush = Z_FULL_FLUSH -> ds_hash_size X = HS /\ 0 <= ds_lookahead X < 2 ^ 31).

Lemma keeps_hash_sizeB : keeps ds_hash_size true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_lookaheadB : keeps ds_lookahead true true.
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
Hypothesis HTA : tr_align_stmtB RT.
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

Lemma defl_bdarmGB : forall Σ c X1,
  bd_okB hsG lbG X1 flush -> c <= B ->
  (forall Σ', DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK' Σ') (bdone_st X1 flush)) ->
  (flush = 5 -> DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush = 1 -> DKTAG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1)
  /\ (flush <> 1 -> flush <> 5 -> DKTSBG_B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK' Σ) X1).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X1 (BOK1 & BOKS & BOK3) HC K.
  split; [| split].
  - intros F5. pose proof (K Σ) as KS. rewrite (bdone_st_f5B X1 flush F5) in KS. exact KS.
  - intros F1. destruct (BOK1 F1) as (BI & RPA). apply (defl_taGB RT AF HTA Σ0 L flush inp rest0 lo r me CTX Σ c _ X1 BI RPA).
    pose proof (K Σ) as KS. rewrite (bdone_st_f1B X1 flush F1) in KS. exact KS.
  - intros N1 N5. destruct (BOKS N1 N5) as (BI & RPS).
    apply (cut_tsbGB RT AF HTSB Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B POST Σ c X1 BI RPS HC).
    intros Σ'. apply (defl_tsbretGB RT Σ0 L flush inp rest0 lo r me CTX Σ' c).
    + intros N3. pose proof (K Σ') as KS. rewrite (bdone_st_fsbB X1 flush N1 N5 N3) in KS. exact KS.
    + intros F3 x10. destruct (BOK3 F3) as (EHX & RLA).
      pose proof (k_tr_stored_block _ _ _ keeps_hash_sizeB eq_refl X1 None 0 0) as EHT. rewrite EHX in EHT.
      pose proof (k_tr_stored_block _ _ _ keeps_lookaheadB eq_refl X1 None 0 0) as ELT.
      apply (defl_clh1GB RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c _ _ EHT).
      apply (cut_msetGB RT AF MSET Σ0 PMc L flush inp rest0 lo r me FDO MST CTX POST Σ' c _ EHT).
      intros Σ''. apply (defl_clh3GB RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c).
      * rewrite lookahead_clear_hashB, ELT. exact RLA.
      * pose proof (K Σ'') as KS. rewrite (bdone_st_f3B X1 flush F3) in KS. exact KS.
Qed.
End BDARM.
