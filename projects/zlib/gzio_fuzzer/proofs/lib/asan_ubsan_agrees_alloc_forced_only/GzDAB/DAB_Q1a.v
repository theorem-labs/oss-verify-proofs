(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit Z_slow_frame Zg_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Z_defl_path Zg_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_ledger Zg_defl_ifaceA Zg_defl_iface2A Zg_slowA_ledger Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_GzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_BdAlign DAB_Run4 DAB_Run4r DAB_Stmt4 DAB_Top4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** ** the fills at Z_NO_FLUSH never break *)

Lemma st_fill_nf : forall s, snd (st_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s E. unfold st_fill in E. cbv zeta in E. rewrite Z.eqb_refl, andb_true_r in E.
  destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [| discriminate E].
  destruct (Z.ltb_spec (ds_lookahead (fill_window s)) MIN_LOOKAHEAD) as [L|L]; [discriminate E|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [Z0|Z0]; [| discriminate E].
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in L. lia.
Qed.

Lemma hu_fill_nf : forall s, snd (hu_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s E. unfold hu_fill in E. cbv zeta in E. rewrite Z.eqb_refl in E.
  destruct (ds_lookahead s =? 0); [| discriminate E].
  destruct (ds_lookahead (fill_window s) =? 0); discriminate E.
Qed.

Lemma rl_fill_nf : forall s, snd (rl_fill s Z_NO_FLUSH) <> Some LBreak.
Proof.
  intros s E. unfold rl_fill in E. cbv zeta in E. rewrite Z.eqb_refl, andb_true_r in E.
  destruct (Z.leb (ds_lookahead s) MAX_MATCH); [| discriminate E].
  destruct (Z.leb_spec (ds_lookahead (fill_window s)) MAX_MATCH) as [L|L]; [discriminate E|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window s)) 0) as [Z0|Z0]; [| discriminate E].
  unfold MAX_MATCH in L. lia.
Qed.

(** ** so every strategy loop ends with a block state *)

Lemma sloop_nf : forall f s, sloop_ok 32768 32768 f s Z_NO_FLUSH -> snd (deflate_slow_loop f s Z_NO_FLUSH) <> None.
Proof.
  induction f as [|f IH]; intros s LOK SN; [destruct LOK|].
  rewrite sloop_ok_S in LOK. destruct LOK as [_ LOK]. rewrite sloop_step' in SN.
  revert SN LOK. destruct (snd (st_sbody s Z_NO_FLUSH)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ LOK SN).
  - unfold st_sbody in EO. revert EO. destruct (snd (st_fill s Z_NO_FLUSH)) as [o|] eqn:EF; intros EO.
    + cbn [snd] in EO. subst o. exact (st_fill_nf s EF).
    + exact (srest_nobreak _ EO).
  - discriminate SN.
Qed.

Lemma floop_nf : forall f s, loop_ok 32768 32768 f s Z_NO_FLUSH -> snd (deflate_fast_loop f s Z_NO_FLUSH) <> None.
Proof.
  induction f as [|f IH]; intros s LOK SN; [destruct LOK|].
  rewrite loop_ok_S in LOK. destruct LOK as [_ LOK]. rewrite loop_step in SN.
  revert SN LOK. destruct (snd (st_body s Z_NO_FLUSH)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ LOK SN).
  - rewrite st_body_eq2 in EO. revert EO. destruct (snd (st_fill s Z_NO_FLUSH)) as [o|] eqn:EF; intros EO.
    + cbn [snd] in EO. subst o. exact (st_fill_nf s EF).
    + unfold st_rest in EO. exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

Lemma hloop_nf : forall f s, huff_loop_ok 32768 32768 f s Z_NO_FLUSH -> snd (deflate_huff_loop f s Z_NO_FLUSH) <> None.
Proof.
  induction f as [|f IH]; intros s LOK SN; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [_ LOK]. rewrite hf_loop_step in SN.
  revert SN LOK. destruct (snd (deflate_huff_body s Z_NO_FLUSH)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ LOK SN).
  - rewrite huff_body_eq in EO. revert EO. destruct (snd (hu_fill s Z_NO_FLUSH)) as [o|] eqn:EF; intros EO.
    + cbn [snd] in EO. subst o. exact (hu_fill_nf s EF).
    + exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

Lemma rloop_nf : forall f s, rle_loop_ok 32768 32768 f s Z_NO_FLUSH -> snd (deflate_rle_loop f s Z_NO_FLUSH) <> None.
Proof.
  induction f as [|f IH]; intros s LOK SN; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [_ LOK]. rewrite rl_loop_step in SN.
  revert SN LOK. destruct (snd (deflate_rle_body s Z_NO_FLUSH)) as [| |bs] eqn:EO; intros SN LOK.
  - exact (IH _ LOK SN).
  - rewrite rle_body_eq in EO. revert EO. destruct (snd (rl_fill s Z_NO_FLUSH)) as [o|] eqn:EF; intros EO.
    + cbn [snd] in EO. subst o. exact (rl_fill_nf s EF).
    + exact (bflush_nobreak _ _ EO).
  - discriminate SN.
Qed.

(** ** the strategies' forced flags at Z_NO_FLUSH *)

Lemma slow_nf : forall X, slow_safe X Z_NO_FLUSH -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  slow_forced X Z_NO_FLUSH = 0.
Proof.
  intros X (_ & LOK & _) WS HS. rewrite WS, HS in LOK. unfold slow_forced, loop_forced.
  destruct (deflate_slow_loop (lz_fuel X) X Z_NO_FLUSH) as [s1 [bs|]] eqn:EL; [reflexivity|].
  exfalso. apply (sloop_nf (lz_fuel X) X LOK). rewrite EL. reflexivity.
Qed.

Lemma fast_nf : forall X, fast_safe X Z_NO_FLUSH -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  fast_forced X Z_NO_FLUSH = 0.
Proof.
  intros X (_ & LOK & _) WS HS. rewrite WS, HS in LOK. unfold fast_forced, loop_forced.
  destruct (deflate_fast_loop (lz_fuel X) X Z_NO_FLUSH) as [s1 [bs|]] eqn:EL; [reflexivity|].
  exfalso. apply (floop_nf (lz_fuel X) X LOK). rewrite EL. reflexivity.
Qed.

Lemma huff_nf : forall X, huff_safe X Z_NO_FLUSH -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  huff_forced X Z_NO_FLUSH = 0.
Proof.
  intros X SAFE WS HS. destruct (huff_safe_open X Z_NO_FLUSH SAFE WS HS) as (_ & LOK & _).
  unfold huff_forced, loop_forced.
  destruct (deflate_huff_loop (lz_fuel X) X Z_NO_FLUSH) as [s1 [bs|]] eqn:EL; [reflexivity|].
  exfalso. apply (hloop_nf (lz_fuel X) X LOK). rewrite EL. reflexivity.
Qed.

Lemma rle_nf : forall X, rle_safe X Z_NO_FLUSH -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  rle_forced X Z_NO_FLUSH = 0.
Proof.
  intros X SAFE WS HS. destruct (rle_safe_open X Z_NO_FLUSH SAFE WS HS) as (_ & LOK & _).
  unfold rle_forced, loop_forced.
  destruct (deflate_rle_loop (lz_fuel X) X Z_NO_FLUSH) as [s1 [bs|]] eqn:EL; [reflexivity|].
  exfalso. apply (rloop_nf (lz_fuel X) X LOK). rewrite EL. reflexivity.
Qed.

Lemma strat_nf : forall X, strat_ok X Z_NO_FLUSH -> strat_forced X Z_NO_FLUSH = 0.
Proof.
  intros X (WS & HS & SH & SR & SFa & SS & LV). unfold strat_forced.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; [reflexivity|].
  destruct (Z.eqb_spec (ds_strategy X) Z_HUFFMAN_ONLY) as [S2|S2]; [exact (huff_nf X (SH ltac:(lia) S2) WS HS)|].
  destruct (Z.eqb_spec (ds_strategy X) Z_RLE) as [S3|S3]; [exact (rle_nf X (SR ltac:(lia) S3) WS HS)|].
  destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; [exact (fast_nf X (SFa ltac:(lia) S2 S3) WS HS)|].
  exact (slow_nf X (SS ltac:(lia) S2 S3) WS HS).
Qed.

(** ** deflate_blocks, deflate()'s body, deflate() *)

Lemma blocks_nf : forall inp flush R X, blocks_pathgA4 inp flush R (fin_pathA3 flush R) X -> flush = Z_NO_FLUSH ->
  fc_blocks X flush = 0.
Proof.
  intros inp flush R X BP EF. unfold fc_blocks. destruct (blk_cond X flush) eqn:HC; [| reflexivity].
  pose proof (bp_strat_ok inp flush R _ X BP HC) as SOK. subst flush. exact (strat_nf X SOK).
Qed.

Lemma body_nf : forall inp flush R X, body_pathgA4 inp flush R X -> flush = Z_NO_FLUSH -> fc_body X flush = 0.
Proof.
  intros inp flush R X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH) EF.
  destruct HST as [E42|[E57|[E113|E666]]].
  - pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    destruct (Z.eq_dec (ds_pending (flush_pending (zhdr_st X))) 0) as [P0|PN]; [| exact (fcb_42_pn X flush E42 W1 PN)].
    rewrite (fcb_42 X flush E42 W1 P0 ST5). exact (blocks_nf inp flush R _ (B5 P0) EF).
  - pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    destruct (Z.eq_dec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN]; [| exact (fcb_57_pn X flush E57 PN)].
    rewrite (fcb_57 X flush E57 P0). exact (blocks_nf inp flush R _ (B5 P0) EF).
  - rewrite (fcb_113 X flush E113). exact (blocks_nf inp flush R X (B90 E113) EF).
  - destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN]; [| exact (fcb_666_an X flush E666 AN)].
    rewrite (fcb_666 X flush E666 A0). exact (blocks_nf inp flush R X (B98 E666 A0) EF).
Qed.

(** deflate()'s entry tests, from a nonzero forced flag (DAA_Q2's [dfc_one] at "not 0"). *)
Lemma dfc_nz : forall d flush, defl_forced_core d flush <> 0 ->
  deflateStateCheck d = false /\ 0 <= flush <= 5 /\ ~ (ds_status d = 666 /\ flush <> 4) /\ cs_avail_out (ds_strm d) <> 0.
Proof.
  intros d flush FC. unfold defl_forced_core in FC.
  destruct (deflateStateCheck d) eqn:DS; [exfalso; apply FC; reflexivity|].
  destruct (Z.ltb_spec Z_BLOCK flush) as [B|B]; [exfalso; apply FC; reflexivity|].
  destruct (Z.ltb_spec flush 0) as [N|N]; [exfalso; apply FC; reflexivity|].
  destruct ((ds_status d =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:SF; [exfalso; apply FC; reflexivity|].
  destruct (Z.eqb_spec (cs_avail_out (ds_strm d)) 0) as [A|A]; [exfalso; apply FC; reflexivity|].
  split; [reflexivity|]. split; [unfold Z_BLOCK in B; lia|]. split; [| exact A].
  intros (S & F). rewrite S in SF. unfold FINISH_STATE, Z_FINISH in SF.
  replace (flush =? 4) with false in SF by (symmetry; apply Z.eqb_neq; exact F). discriminate SF.
Qed.

(** (a) at Z_NO_FLUSH no call is forced *)
Theorem defl_qa : forall inp d flush,
  defl_pathgA4 inp flush (deflate_core d flush) d -> flush = Z_NO_FLUSH ->
  defl_forced_core d flush = 0.
Proof.
  intros inp d flush PATH EF.
  destruct (Z.eq_dec (defl_forced_core d flush) 0) as [Z0|FC]; [exact Z0| exfalso].
  destruct (dfc_nz d flush FC) as (DS & HF & NE & AN).
  rewrite (dfc_entry d flush DS HF NE AN) in FC.
  cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
  destruct (Z.eq_dec (ds_pending d) 0) as [P0|PN].
  - assert (NRK : ~ rank_err d flush).
    { intros RK. pose proof (dc_pend_rk d flush P0 RK) as C. revert FC C.
      destruct (dc_pend d flush) as [s2 [rc|]]; intros FC C; [apply FC; reflexivity| apply C; reflexivity]. }
    rewrite (dc_pend_s1 d flush P0 NRK) in FC. cbv beta iota in FC.
    exact (FC (body_nf inp flush (deflate_core d flush) _ (proj2 (proj2 (PGO AN) P0) NRK) EF)).
  - destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
    destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush)))) 0) as [A0|AO2].
    + pose proof (dc_pend_s2z d flush PN A0) as C. revert FC C.
      destruct (dc_pend d flush) as [s2 [rc|]]; intros FC C; [apply FC; reflexivity| discriminate C].
    + rewrite (dc_pend_s2 d flush PN AO2) in FC. cbv beta iota in FC.
      exact (FC (body_nf inp flush (deflate_core d flush) _ (B2 AO2) EF)).
Qed.
