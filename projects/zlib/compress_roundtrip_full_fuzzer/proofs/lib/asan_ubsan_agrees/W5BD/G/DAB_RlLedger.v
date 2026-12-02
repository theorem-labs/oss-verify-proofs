(* W5BD clone (                         ,                       ): W5BR/G/DAB_RlLedger.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_RlLedger.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_RlLedger.v from live:BOBGzDAB/DAB_RlLedger.v, source md5                                  *)
(** * GzDAB.DAB_RlLedger: the W ledger of deflate_rle's walk on gzio's both image (gzio 2b, B rle arm)

    [A.Zg_slowA_ledger]'s ledgerW / retW (patch 110) and the lemmas [GzDAA.DAA_RlTop] uses, over [DAB_Cost]'s zb_W:
    a walk at state X that has spent k credits keeps 16383 * k + 3 * W X <= BW, BW = 3 * W d at the call's entry; a full
    block lowers W by 16383 and costs 3; the tail block is paid by the call's forced part 49149 * FO.  B's own
    Zg_slowA_ledger still has the older ledger (patch 110's B twin is             's next step), so these are B-named
    copies of A's text ([ledgerB] / [retB]); the W of each rle model step is [GzDAA.DAA_RlTop]'s.  Image-free but for
    [zb_same_credit], which reads B's za_same (post-B-RT: five parts, the credit last). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel FlushBlockModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateOverlay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAB_Cost.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(*       (mmap-port           ): the ledger at lit_bufsize LB, as the A side's tier-1 ledger (geo_patches r54,
                         ) with B's names: a full block holds LB - 1 symbols; at LB = 16384 it is the old ledger *)
Definition ledgerB (LB BW k : Z) (X : deflate_state) : Prop :=
  2 <= LB /\ 0 <= k /\ (LB - 1) * k <= BW /\ 0 <= cs_avail_in (ds_strm X) /\ 0 <= ds_match_available X /\
  (LB - 1) * k + 3 * zb_W X <= BW.
Definition retB (LB BW FO k : Z) (X : deflate_state) : Prop :=
  2 <= LB /\ (LB - 1) * k <= BW + 3 * (LB - 1) * FO /\ (LB - 1) * k + 3 * zb_W X <= BW + 3 * (LB - 1) * FO.

Lemma ledgerB_k : forall {LB} BW k X, ledgerB LB BW k X -> 0 <= k.
Proof. intros LB BW k X (_ & K & _ & _ & _ & _). exact K. Qed.

Lemma ledgerB_ai : forall {LB} BW k X, ledgerB LB BW k X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros LB BW k X (_ & _ & _ & A & _ & _). exact A. Qed.

Lemma ledgerB_ma : forall {LB} BW k X, ledgerB LB BW k X -> 0 <= ds_match_available X.
Proof. intros LB BW k X (_ & _ & _ & _ & M & _). exact M. Qed.

Lemma ledgerB_lb : forall {LB} BW k X, ledgerB LB BW k X -> 2 <= LB.
Proof. intros LB BW k X (H & _). exact H. Qed.

Lemma ledgerB_low : forall {LB} BW k X, ledgerB LB BW k X -> ds_sym_next X / 3 + ds_lookahead X <= zb_W X.
Proof. intros LB BW k X (_ & _ & _ & A & M & _). unfold zb_W. lia. Qed.

Lemma ledgerB_kle : forall {LB} BW BUD k X, ledgerB LB BW k X -> BW <= (LB - 1) * BUD -> k <= BUD.
Proof. intros LB BW BUD k X (HL & _ & K & _ & _ & _) B. nia. Qed.

Lemma ledgerB_step : forall {LB} BW k X Y, ledgerB LB BW k X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  zb_W Y <= zb_W X -> ledgerB LB BW k Y.
Proof. intros LB BW k X Y (HL & K & K2 & _ & _ & L) A M E. unfold ledgerB. lia. Qed.

Lemma ledgerB_flush : forall {LB} BW k X Y, ledgerB LB BW k X -> LB - 1 <= zb_W X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  zb_W Y + (LB - 1) <= zb_W X -> ledgerB LB BW (k + ZA_TRFB_COST) Y.
Proof. intros LB BW k X Y (HL & K & K2 & _ & _ & L) WX A M E. unfold ledgerB, ZA_TRFB_COST. nia. Qed.

Lemma ledgerB_credit : forall {LB} BW BUD k X, ledgerB LB BW k X -> BW <= (LB - 1) * BUD -> LB - 1 <= zb_W X -> k + ZA_TRFB_COST <= BUD.
Proof. intros LB BW BUD k X (HL & K & _ & _ & _ & L) B E. unfold ZA_TRFB_COST. nia. Qed.

Lemma ledgerB_ret : forall {LB} BW FO k X, ledgerB LB BW k X -> 0 <= FO -> retB LB BW FO k X.
Proof. intros LB BW FO k X (HL & K & K2 & _ & _ & L) F. unfold retB. nia. Qed.

Lemma ledgerB_tail : forall {LB} BW FO BUD k X Y, ledgerB LB BW k X -> BW + 3 * (LB - 1) * FO <= (LB - 1) * BUD -> 1 <= FO ->
  zb_W Y <= zb_W X -> k + ZA_TRFB_COST <= BUD /\ retB LB BW FO (k + ZA_TRFB_COST) Y.
Proof. intros LB BW FO BUD k X Y (HL & K & K2 & _ & _ & L) B F E. unfold retB, ZA_TRFB_COST. split; [nia|]. split; [exact HL|]. split; nia. Qed.

Lemma zb_same_credit : forall (RT : rt_sig) (Σ0 Σc : rts RT) k, za_same RT Σ0 Σc k -> rt_credit RT Σ0 - k <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc k H. unfold za_same in H. decompose [and] H. assumption. Qed.

Lemma zb_credit_of_same : forall (RT : rt_sig) (Σ0 Σc : rts RT) BUD k, za_same RT Σ0 Σc k -> BUD <= rt_credit RT Σ0 ->
  k + ZA_TRFB_COST <= BUD -> ZA_TRFB_COST <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc BUD k SAME H0 H1. pose proof (zb_same_credit RT Σ0 Σc k SAME). lia. Qed.

Lemma ledgerB_init : forall LB d, 2 <= LB -> 0 <= cs_avail_in (ds_strm d) -> 0 <= ds_match_available d -> 0 <= zb_W d ->
  ledgerB LB (3 * zb_W d) 0 d.
Proof. intros LB d HL A M W0. unfold ledgerB. lia. Qed.

Lemma zb_W_nonneg : forall X, 0 <= ds_sym_next X -> 0 <= ds_lookahead X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= ds_match_available X ->
  0 <= zb_W X.
Proof. intros X H1 H2 H3 H4. unfold zb_W. pose proof (Z.div_pos (ds_sym_next X) 3 H1 ltac:(lia)). lia. Qed.

(* zb_wpre / zb_wpost read the state's own lit_bufsize (DAB_Cost,      ); the walks' LB is that size *)
Lemma zb_wpre_budget : forall LB d fo, ds_lit_bufsize d = LB -> 2 <= LB ->
  3 * zb_W d + 3 * (LB - 1) * fo <= (LB - 1) * zb_wpre d fo.
Proof.
  intros LB d fo E HL. unfold zb_wpre. rewrite E.
  pose proof (Z.div_mod (3 * zb_W d + 3 * (LB - 1) * fo + (LB - 2)) (LB - 1) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (3 * zb_W d + 3 * (LB - 1) * fo + (LB - 2)) (LB - 1) ltac:(lia)) as M. lia.
Qed.

Lemma zb_wpost_of_ret : forall LB d d' fo k, ds_lit_bufsize d = LB -> 2 <= LB ->
  (LB - 1) * k + 3 * zb_W d' <= 3 * zb_W d + 3 * (LB - 1) * fo -> k <= zb_wpost d d' fo.
Proof. intros LB d d' fo k E HL H. unfold zb_wpost. rewrite E. apply Z.div_le_lower_bound; lia. Qed.

(* a walk's spend, from its return: within zb_wpost (the post) and within zb_wpre (the credit it was given) *)
Lemma zb_ret_cost : forall {LB} d d' fo k, retB LB (3 * zb_W d) fo k d' -> ds_lit_bufsize d = LB ->
  k <= Z.min (zb_wpost d d' fo) (zb_wpre d fo).
Proof.
  intros LB d d' fo k (HL & H1 & H2) E. apply Z.min_glb; [apply (zb_wpost_of_ret LB); assumption|].
  pose proof (zb_wpre_budget LB d fo E HL). nia.
Qed.

Lemma zb_tail_forced_one : forall t flush, flush = Z_FINISH \/ ds_sym_next t <> 0 -> zb_tail_forced t flush = 1.
Proof.
  intros t flush [H|H]; unfold zb_tail_forced; [rewrite H; reflexivity|].
  replace (ds_sym_next t =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). destruct (flush =? Z_FINISH); reflexivity.
Qed.

Lemma zb_tail_forced_range : forall t flush, 0 <= zb_tail_forced t flush <= 1.
Proof. intros t flush. unfold zb_tail_forced. destruct (_ || _); lia. Qed.

Lemma zb_loop_forced_range : forall r pre flush, 0 <= zb_loop_forced r pre flush <= 1.
Proof. intros r pre flush. unfold zb_loop_forced. destruct (snd r); [lia| apply zb_tail_forced_range]. Qed.

Lemma zb_W_same : forall X Y, ds_sym_next Y = ds_sym_next X -> ds_lookahead Y = ds_lookahead X ->
  cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> ds_match_available Y = ds_match_available X -> zb_W Y = zb_W X.
Proof. intros X Y E1 E2 E3 E4. unfold zb_W. rewrite E1, E2, E3, E4. reflexivity. Qed.

Lemma zb_W_sym3 : forall X Y, ds_sym_next Y = ds_sym_next X + 3 -> zb_W Y = zb_W X + 1 + (ds_lookahead Y - ds_lookahead X)
  + (cs_avail_in (ds_strm Y) - cs_avail_in (ds_strm X)) + (ds_match_available Y - ds_match_available X).
Proof.
  intros X Y E. unfold zb_W. rewrite E. replace (ds_sym_next X + 3) with (ds_sym_next X + 1 * 3) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

(** flush_block_only empties the symbol buffer and keeps lookahead, avail_in and the held literal *)
Definition LMAb (s : deflate_state) : Z * Z * Z := (ds_lookahead s, ds_match_available s, cs_avail_in (ds_strm s)).

Lemma keeps_LMAb : keeps LMAb true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma LMAb_tfb : forall u buf len last, LMAb (tr_flush_block u buf len last) = LMAb u.
Proof. intros. rewrite (k_tr_flush_block LMAb keeps_LMAb). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.

Lemma LMAb_tr_flush_bits : forall u, LMAb (tr_flush_bits u) = LMAb u.
Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Lemma LMAb_flush_pending : forall u, LMAb (flush_pending u) = LMAb u.
Proof.
  intros u. rewrite flush_pending_eq. cbv zeta. rewrite <- (LMAb_tr_flush_bits u). generalize (tr_flush_bits u). intros t.
  destruct (_ =? 0); [reflexivity|]. unfold fp_tail. cbv zeta. destruct (_ =? 0); reflexivity.
Qed.

Lemma LMAb_set_block_start : forall s v, LMAb (set_block_start s v) = LMAb s.
Proof. intros s v. reflexivity. Qed.

Lemma LMAb_fbo : forall X last, LMAb (flush_block_only X last) = LMAb X.
Proof. intros X last. rewrite fbo_unfold, LMAb_flush_pending, LMAb_set_block_start, LMAb_tfb. reflexivity. Qed.

Lemma W_fboB : forall X last, zb_W (flush_block_only X last) = zb_W X - ds_sym_next X / 3.
Proof.
  intros X last. pose proof (LMAb_fbo X last) as E. unfold LMAb in E. injection E as F1 F2 F3.
  unfold zb_W. rewrite SN_flush_block_only, F1, F2, F3. rewrite Z.div_0_l by lia. lia.
Qed.

Lemma AI_fboB : forall X last, cs_avail_in (ds_strm (flush_block_only X last)) = cs_avail_in (ds_strm X).
Proof. intros X last. pose proof (LMAb_fbo X last) as E. unfold LMAb in E. injection E as F1 F2 F3. exact F3. Qed.

Lemma LA_fboB : forall X last, ds_lookahead (flush_block_only X last) = ds_lookahead X /\ ds_match_available (flush_block_only X last) = ds_match_available X.
Proof. intros X last. pose proof (LMAb_fbo X last) as E. unfold LMAb in E. injection E as F1 F2 F3. split; assumption. Qed.

(** the rle model's steps ([GzDAA.DAA_RlTop]'s, over zb_W) *)
Lemma SNE_rl_fill : forall X fl, ds_sym_next (fst (rl_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (rl_fill X fl)) = ds_sym_end X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; decompose [and] K; split; assumption.
Qed.

Lemma W_rl_fill : forall X fl, zb_W (fst (rl_fill X fl)) = zb_W X /\ ds_match_available (fst (rl_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; (split; [unfold zb_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_rl_fill : forall {wsG hsG lbG : Z} X fl, (ds_lookahead X <= MAX_MATCH -> fw_wf wsG hsG X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (rl_fill X fl))).
Proof.
  intros wsG hsG lbG X fl FW A0. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts wsG hsG X (FW Hl) ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; lia.
Qed.

Lemma W_tlit1R : forall X, zb_W (tlit1 X) = zb_W X.
Proof.
  intros X. assert (E : ds_sym_next (tlit1 X) = ds_sym_next X + 3) by reflexivity.
  rewrite (zb_W_sym3 X _ E).
  assert (E2 : ds_lookahead (tlit1 X) = ds_lookahead X - 1) by reflexivity.
  assert (E3 : cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X)) by reflexivity.
  assert (E4 : ds_match_available (tlit1 X) = ds_match_available X) by reflexivity.
  rewrite E2, E3, E4. lia.
Qed.
Lemma AI_tlit1R : forall X, cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X). Proof. reflexivity. Qed.
Lemma MA_tlit1R : forall X, ds_match_available (tlit1 X) = ds_match_available X. Proof. reflexivity. Qed.
Lemma LA_tlit1R : forall X, ds_lookahead (tlit1 X) = ds_lookahead X - 1. Proof. reflexivity. Qed.

Lemma W_set_ml : forall X v, zb_W (set_match_length X v) = zb_W X.
Proof. intros X v. apply zb_W_same; reflexivity. Qed.
Lemma W_rl_scan : forall X, zb_W (rl_scan X) = zb_W X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. apply W_set_ml. Qed.
Lemma AI_rl_scan : forall X, cs_avail_in (ds_strm (rl_scan X)) = cs_avail_in (ds_strm X).
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.
Lemma MA_rl_scan : forall X, ds_match_available (rl_scan X) = ds_match_available X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.

(* the distance-1 match: one symbol in, match_length out of the lookahead *)
Lemma SN_rd : forall Y, ds_sym_next (rdist2 (rdist1 Y)) = ds_sym_next Y + 3. Proof. reflexivity. Qed.
Lemma LA_rd : forall Y, ds_lookahead (rdist2 (rdist1 Y)) = ds_lookahead Y - ds_match_length Y. Proof. reflexivity. Qed.
Lemma AI_rd : forall Y, cs_avail_in (ds_strm (rdist2 (rdist1 Y))) = cs_avail_in (ds_strm Y). Proof. reflexivity. Qed.
Lemma MA_rd : forall Y, ds_match_available (rdist2 (rdist1 Y)) = ds_match_available Y. Proof. reflexivity. Qed.
Lemma W_rd : forall Y, zb_W (rdist2 (rdist1 Y)) = zb_W Y + 1 - ds_match_length Y.
Proof. intros Y. rewrite (zb_W_sym3 Y _ (SN_rd Y)), LA_rd, AI_rd, MA_rd. lia. Qed.
