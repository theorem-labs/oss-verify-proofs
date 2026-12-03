(* W5BD clone (                         ,                       ): W5BR/G/Zg_slowA_ledger.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_slowA_ledger.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_slowA_ledger.v from live:BOBB/Zg_slowA_ledger.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FlushBlockModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BoundSlow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateOverlay.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored4.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored5.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(* The W ledger of the tier-1 walks (team            , forced as corrected at       ), at lit_bufsize LB (team lead
                 (1), EXACT: a full block holds LB - 1 symbols; at LB = 16384 it is the old ledger).  A walk at state
   X that has spent k credits keeps (LB - 1) * k + 3 * W X <= BW, BW = 3 * W d at the call's entry.  A full block
   lowers W by LB - 1 and costs 3, so the ledger stays; the tail block is paid by the call's forced part
   3 * (LB - 1) * FO.  The ledger also keeps (LB - 1) * k <= BW (so k stays within the credit), 0 <= avail_in and
   0 <= match_available, which bound W below at a block, and 2 <= LB (a block holds a symbol). *)
Definition ledgerW (LB BW k : Z) (X : deflate_state) : Prop :=
  2 <= LB /\ 0 <= k /\ (LB - 1) * k <= BW /\ 0 <= cs_avail_in (ds_strm X) /\ 0 <= ds_match_available X /\
  (LB - 1) * k + 3 * za_W X <= BW.
(* what a walk's return continuations get: the W bound, and the spend within the whole budget *)
Definition retW (LB BW FO k : Z) (X : deflate_state) : Prop :=
  2 <= LB /\ (LB - 1) * k <= BW + 3 * (LB - 1) * FO /\ (LB - 1) * k + 3 * za_W X <= BW + 3 * (LB - 1) * FO.

Lemma ledgerW_k : forall {LB} BW k X, ledgerW LB BW k X -> 0 <= k.
Proof. intros LB BW k X (_ & K & _ & _ & _ & _). exact K. Qed.

Lemma ledgerW_ai : forall {LB} BW k X, ledgerW LB BW k X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros LB BW k X (_ & _ & _ & A & _ & _). exact A. Qed.

Lemma ledgerW_ma : forall {LB} BW k X, ledgerW LB BW k X -> 0 <= ds_match_available X.
Proof. intros LB BW k X (_ & _ & _ & _ & M & _). exact M. Qed.

Lemma ledgerW_lb : forall {LB} BW k X, ledgerW LB BW k X -> 2 <= LB.
Proof. intros LB BW k X (H & _). exact H. Qed.

(* W at least its symbols and lookahead *)
Lemma ledgerW_low : forall {LB} BW k X, ledgerW LB BW k X -> ds_sym_next X / 3 + ds_lookahead X <= za_W X.
Proof. intros LB BW k X (_ & _ & _ & A & M & _). unfold za_W. lia. Qed.

Lemma ledgerW_kle : forall {LB} BW BUD k X, ledgerW LB BW k X -> BW <= (LB - 1) * BUD -> k <= BUD.
Proof. intros LB BW BUD k X (HL & _ & K & _ & _ & _) B. nia. Qed.

Lemma ledgerW_step : forall {LB} BW k X Y, ledgerW LB BW k X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  za_W Y <= za_W X -> ledgerW LB BW k Y.
Proof. intros LB BW k X Y (HL & K & K2 & _ & _ & L) A M E. unfold ledgerW. lia. Qed.

(* a full block: W lower by LB - 1, 3 credits *)
Lemma ledgerW_flush : forall {LB} BW k X Y, ledgerW LB BW k X -> LB - 1 <= za_W X -> 0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y ->
  za_W Y + (LB - 1) <= za_W X -> ledgerW LB BW (k + ZA_TRFB_COST) Y.
Proof. intros LB BW k X Y (HL & K & K2 & _ & _ & L) WX A M E. unfold ledgerW, ZA_TRFB_COST. nia. Qed.

Lemma ledgerW_credit : forall {LB} BW BUD k X, ledgerW LB BW k X -> BW <= (LB - 1) * BUD -> LB - 1 <= za_W X -> k + ZA_TRFB_COST <= BUD.
Proof. intros LB BW BUD k X (HL & K & _ & _ & _ & L) B E. unfold ZA_TRFB_COST. nia. Qed.

Lemma ledgerW_ret : forall {LB} BW FO k X, ledgerW LB BW k X -> 0 <= FO -> retW LB BW FO k X.
Proof. intros LB BW FO k X (HL & K & K2 & _ & _ & L) F. unfold retW. nia. Qed.

(* the tail block: paid by FO = 1 *)
Lemma ledgerW_tail : forall {LB} BW FO BUD k X Y, ledgerW LB BW k X -> BW + 3 * (LB - 1) * FO <= (LB - 1) * BUD -> 1 <= FO ->
  za_W Y <= za_W X -> k + ZA_TRFB_COST <= BUD /\ retW LB BW FO (k + ZA_TRFB_COST) Y.
Proof. intros LB BW FO BUD k X Y (HL & K & K2 & _ & _ & L) B F E. unfold retW, ZA_TRFB_COST. split; [nia|]. split; [exact HL|]. split; nia. Qed.
(* za_same's credit part, its last conjunct (at either width: RT_ART adds rt_vsh before it) *)
Lemma za_same_credit : forall (RT : rt_sig) (Σ0 Σc : rts RT) k, za_same RT Σ0 Σc k -> rt_credit RT Σ0 - k <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc k H. unfold za_same in H. decompose [and] H. assumption. Qed.

Lemma credit_of_same : forall (RT : rt_sig) (Σ0 Σc : rts RT) BUD k, za_same RT Σ0 Σc k -> BUD <= rt_credit RT Σ0 ->
  k + ZA_TRFB_COST <= BUD -> ZA_TRFB_COST <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc BUD k SAME H0 H1. pose proof (za_same_credit RT Σ0 Σc k SAME). lia. Qed.

Lemma ledgerW_init : forall LB d, 2 <= LB -> 0 <= cs_avail_in (ds_strm d) -> 0 <= ds_match_available d -> 0 <= za_W d ->
  ledgerW LB (3 * za_W d) 0 d.
Proof. intros LB d HL A M W0. unfold ledgerW. lia. Qed.

Lemma za_W_nonneg : forall X, 0 <= ds_sym_next X -> 0 <= ds_lookahead X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= ds_match_available X ->
  0 <= za_W X.
Proof. intros X H1 H2 H3 H4. unfold za_W. pose proof (Z.div_pos (ds_sym_next X) 3 H1 ltac:(lia)). lia. Qed.

(* za_wpre / za_wpost read the state's own lit_bufsize (Zg_defl_ifaceA); the walks' LB is that size *)
Lemma wpre_budget : forall LB d fo, ds_lit_bufsize d = LB -> 2 <= LB ->
  3 * za_W d + 3 * (LB - 1) * fo <= (LB - 1) * za_wpre d fo.
Proof.
  intros LB d fo E HL. unfold za_wpre. rewrite E.
  pose proof (Z.div_mod (3 * za_W d + 3 * (LB - 1) * fo + (LB - 2)) (LB - 1) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (3 * za_W d + 3 * (LB - 1) * fo + (LB - 2)) (LB - 1) ltac:(lia)) as M. lia.
Qed.

Lemma wpost_of_ret : forall LB d d' fo k, ds_lit_bufsize d = LB -> 2 <= LB ->
  (LB - 1) * k + 3 * za_W d' <= 3 * za_W d + 3 * (LB - 1) * fo -> k <= za_wpost d d' fo.
Proof. intros LB d d' fo k E HL H. unfold za_wpost. rewrite E. apply Z.div_le_lower_bound; lia. Qed.

(* a walk's spend, from its return: within za_wpost (the post) and within za_wpre (the credit it was given) *)
Lemma ret_cost : forall {LB} d d' fo k, retW LB (3 * za_W d) fo k d' -> ds_lit_bufsize d = LB ->
  k <= Z.min (za_wpost d d' fo) (za_wpre d fo).
Proof.
  intros LB d d' fo k (HL & H1 & H2) E. apply Z.min_glb; [apply (wpost_of_ret LB); assumption|].
  pose proof (wpre_budget LB d fo E HL). nia.
Qed.

Lemma tail_forced_one : forall t flush, flush = Z_FINISH \/ ds_sym_next t <> 0 -> tail_forced t flush = 1.
Proof.
  intros t flush [H|H]; unfold tail_forced; [rewrite H; reflexivity|].
  replace (ds_sym_next t =? 0) with false by (symmetry; apply Z.eqb_neq; exact H). destruct (flush =? Z_FINISH); reflexivity.
Qed.

Lemma tail_forced_range : forall t flush, 0 <= tail_forced t flush <= 1.
Proof. intros t flush. unfold tail_forced. destruct (_ || _); lia. Qed.

Lemma loop_forced_range : forall r pre flush, 0 <= loop_forced r pre flush <= 1.
Proof. intros r pre flush. unfold loop_forced. destruct (snd r); [lia| apply tail_forced_range]. Qed.

Lemma AI_SF : forall s s', SF s' = SF s -> cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s).
Proof. intros s s' E. unfold SF in E. congruence. Qed.

(* W of the model's steps *)
Lemma za_W_same : forall X Y, ds_sym_next Y = ds_sym_next X -> ds_lookahead Y = ds_lookahead X ->
  cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> ds_match_available Y = ds_match_available X -> za_W Y = za_W X.
Proof. intros X Y E1 E2 E3 E4. unfold za_W. rewrite E1, E2, E3, E4. reflexivity. Qed.

Lemma za_W_sym3 : forall X Y, ds_sym_next Y = ds_sym_next X + 3 -> za_W Y = za_W X + 1 + (ds_lookahead Y - ds_lookahead X)
  + (cs_avail_in (ds_strm Y) - cs_avail_in (ds_strm X)) + (ds_match_available Y - ds_match_available X).
Proof.
  intros X Y E. unfold za_W. rewrite E. replace (ds_sym_next X + 3) with (ds_sym_next X + 1 * 3) by lia.
  rewrite Z.div_add by lia. lia.
Qed.

Lemma W_avail0 : forall X, ds_match_available X = 0 -> za_W (avail0_st X) = za_W X.
Proof.
  intros X MA. unfold za_W.
  change (ds_sym_next (avail0_st X)) with (ds_sym_next X). change (ds_lookahead (avail0_st X)) with (ds_lookahead X - 1).
  change (cs_avail_in (ds_strm (avail0_st X))) with (cs_avail_in (ds_strm X)). change (ds_match_available (avail0_st X)) with 1. lia.
Qed.

Lemma W_ltail : forall X, za_W (ltail_st X) = za_W X - 1.
Proof.
  intros X. unfold za_W.
  change (ds_sym_next (ltail_st X)) with (ds_sym_next X). change (ds_lookahead (ltail_st X)) with (ds_lookahead X - 1).
  change (cs_avail_in (ds_strm (ltail_st X))) with (cs_avail_in (ds_strm X)).
  change (ds_match_available (ltail_st X)) with (ds_match_available X). lia.
Qed.

Lemma W_slit1 : forall X, za_W (slit1 X) = za_W X + 1.
Proof.
  intros X. rewrite (za_W_sym3 X (slit1 X) (proj1 (SNE_slit1 X))).
  change (ds_lookahead (slit1 X)) with (ds_lookahead X). change (cs_avail_in (ds_strm (slit1 X))) with (cs_avail_in (ds_strm X)).
  change (ds_match_available (slit1 X)) with (ds_match_available X). lia.
Qed.

(* Field facts are stated against the fields of a variable state: the kernel then checks them by reducing one side,
   never by comparing two large state terms (a `change` between two such terms passed the tactic check and then hung
   the kernel at Qed). *)
Lemma F_break1 : forall X, ds_lookahead (break1_st X) = ds_lookahead X /\ cs_avail_in (ds_strm (break1_st X)) = cs_avail_in (ds_strm X)
  /\ ds_match_available (break1_st X) = 0.
Proof. intros X. split; [reflexivity| split; reflexivity]. Qed.

Lemma SN_break1 : forall X, ds_sym_next (break1_st X) = ds_sym_next X + 3.
Proof. intros X. unfold break1_st, slit1. dsred. lia. Qed.

Lemma W_break1 : forall X, za_W (break1_st X) = za_W X + 1 - ds_match_available X.
Proof.
  intros X. destruct (F_break1 X) as (E1 & E2 & E3).
  rewrite (za_W_sym3 X _ (SN_break1 X)), E1, E2, E3. lia.
Qed.

Lemma F_ltail : forall X, ds_sym_next (ltail_st X) = ds_sym_next X /\ cs_avail_in (ds_strm (ltail_st X)) = cs_avail_in (ds_strm X)
  /\ ds_match_available (ltail_st X) = ds_match_available X.
Proof. intros X. split; [reflexivity| split; reflexivity]. Qed.

Lemma W_tail_st : forall X, za_W (tail_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_hash_st : forall X, za_W (hash_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_prev_st : forall X, za_W (prev_st X) = za_W X.
Proof. intros X. apply za_W_same; reflexivity. Qed.

Lemma W_st_lm : forall s hh, za_W (st_lm s hh) = za_W s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as (ms & E). rewrite E. destruct (sl_filter _); apply za_W_same; reflexivity.
Qed.

Lemma W_fill : forall X fl, za_W (fst (st_fill X fl)) = za_W X.
Proof.
  intros X fl. unfold st_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <? _); [| reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. unfold za_W. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; rewrite K8, K14; lia.
Qed.

Lemma MA_fill : forall X fl, ds_match_available (fst (st_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold st_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <? _); [| reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K14 & _).
  cbv zeta. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; exact K14.
Qed.

Lemma MA_st_lm : forall s hh, ds_match_available (st_lm s hh) = ds_match_available s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as (ms & E). rewrite E. destruct (sl_filter _); reflexivity.
Qed.

Lemma AI_fill : forall {wsG hsG lbG : Z} X fl, (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf wsG hsG X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (st_fill X fl))).
Proof.
  intros wsG hsG lbG X fl FW A0. unfold st_fill. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts wsG hsG X (FW Hl) Hl) as F. cbv zeta in F. destruct F as (HW' & _).
  pose proof (wf_ai _ _ _ HW') as AI. cbv zeta. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; lia.
Qed.

(* the fill that leaves lookahead 0 has read all the input (the tail's avail_in = 0, port-design's Q2) *)
Lemma AI_fill_break : forall {wsG hsG lbG : Z} X fl, (ds_lookahead X < MIN_LOOKAHEAD -> fw_wf wsG hsG X) ->
  snd (st_fill X fl) = Some LBreak -> ds_lookahead (fst (st_fill X fl)) = 0 /\ cs_avail_in (ds_strm (fst (st_fill X fl))) = 0.
Proof.
  intros wsG hsG lbG X fl FW. unfold st_fill. destruct (Z.ltb_spec (ds_lookahead X) MIN_LOOKAHEAD) as [Hl|Hl]; [| cbn [snd]; discriminate].
  pose proof (fill_window_facts wsG hsG X (FW Hl) Hl) as F. cbv zeta in F. destruct F as (_ & _ & _ & _ & _ & DR).
  cbv zeta. destruct (_ && _); [cbn [snd]; discriminate|].
  destruct (Z.eqb_spec (ds_lookahead (fill_window X)) 0) as [E|E]; cbn [fst snd]; [| discriminate].
  intros _. split; [exact E|]. apply DR. rewrite E. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH. lia.
Qed.

(* flush_block_only empties the symbol buffer and keeps lookahead, avail_in and the held literal *)
Definition LMA (s : deflate_state) : Z * Z * Z := (ds_lookahead s, ds_match_available s, cs_avail_in (ds_strm s)).

Lemma keeps_LMA : keeps LMA true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma LMA_tfb : forall u buf len last, LMA (tr_flush_block u buf len last) = LMA u.
Proof. intros. rewrite (k_tr_flush_block LMA keeps_LMA). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.

Lemma LMA_tr_flush_bits : forall u, LMA (tr_flush_bits u) = LMA u.
Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Lemma LMA_flush_pending : forall u, LMA (flush_pending u) = LMA u.
Proof.
  intros u. rewrite flush_pending_eq. cbv zeta. rewrite <- (LMA_tr_flush_bits u). generalize (tr_flush_bits u). intros t.
  destruct (_ =? 0); [reflexivity|]. unfold fp_tail. cbv zeta. destruct (_ =? 0); reflexivity.
Qed.

Lemma W_flush_pending : forall s, za_W (flush_pending s) = za_W s.
Proof.
  intros s. pose proof (LMA_flush_pending s) as E. pose proof (SN_flush_pending s) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. apply za_W_same; assumption.
Qed.

Lemma SNMA_flush_pending : forall s, ds_sym_next (flush_pending s) = ds_sym_next s /\ ds_match_available (flush_pending s) = ds_match_available s.
Proof.
  intros s. pose proof (LMA_flush_pending s) as E. pose proof (SN_flush_pending s) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. split; assumption.
Qed.

Lemma LMA_set_block_start : forall s v, LMA (set_block_start s v) = LMA s.
Proof. intros s v. reflexivity. Qed.

Lemma LMA_fbo : forall X last, LMA (flush_block_only X last) = LMA X.
Proof. intros X last. rewrite fbo_unfold, LMA_flush_pending, LMA_set_block_start, LMA_tfb. reflexivity. Qed.

Lemma W_fbo : forall X last, za_W (flush_block_only X last) = za_W X - ds_sym_next X / 3.
Proof.
  intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3.
  unfold za_W. rewrite SN_flush_block_only, F1, F2, F3. rewrite Z.div_0_l by lia. lia.
Qed.

Lemma AI_fbo : forall X last, cs_avail_in (ds_strm (flush_block_only X last)) = cs_avail_in (ds_strm X).
Proof. intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3. exact F3. Qed.

Lemma LA_fbo : forall X last, ds_lookahead (flush_block_only X last) = ds_lookahead X /\ ds_match_available (flush_block_only X last) = ds_match_available X.
Proof. intros X last. pose proof (LMA_fbo X last) as E. unfold LMA in E. injection E as F1 F2 F3. split; assumption. Qed.

(* the slow walk's match: tally_dist, lookahead - (prev_length - 1), the insert loop, match_available := 0 *)
Lemma LAAI_slow_insert : forall n s mi, ds_lookahead (deflate_slow_insert n s mi) = ds_lookahead s
  /\ ds_strm (deflate_slow_insert n s mi) = ds_strm s.
Proof.
  induction n as [|n IH]; intros s mi; [split; reflexivity|].
  cbn [deflate_slow_insert]. unfold insert_string.
  destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred; (destruct (negb _); [rewrite (proj1 (IH _ mi)), (proj2 (IH _ mi))|]; dsred; split; reflexivity).
Qed.

Lemma LA_tally_dist : forall X d l, ds_lookahead (fst (tr_tally_dist X d l)) = ds_lookahead X
  /\ ds_prev_length (fst (tr_tally_dist X d l)) = ds_prev_length X.
Proof. intros X d l. split; reflexivity. Qed.

Lemma LAMA_st_sdist : forall X, ds_lookahead (fst (st_sdist X)) = wrap32 (ds_lookahead X - (ds_prev_length X - 1))
  /\ ds_match_available (fst (st_sdist X)) = 0.
Proof.
  intros X. unfold st_sdist. destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET.
  destruct (LA_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) as [E1 E2].
  rewrite ET in E1, E2. cbn [fst] in E1, E2 |- *.
  split; [| reflexivity].
  match goal with |- ds_lookahead (set_strstart (set_match_length (set_match_available (deflate_slow_insert ?n ?s3 ?mi) 0) 2) _) = _ =>
    transitivity (ds_lookahead s3); [exact (proj1 (LAAI_slow_insert n s3 mi))|] end.
  transitivity (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))); [reflexivity|]. rewrite E1, E2. reflexivity.
Qed.

Lemma W_sdist : forall X, 0 <= ds_lookahead X - (ds_prev_length X - 1) < 2^32 ->
  za_W (fst (st_sdist X)) = za_W X + 2 - ds_prev_length X - ds_match_available X.
Proof.
  intros X R. destruct (LAMA_st_sdist X) as [E1 E2]. destruct (SNE_st_sdist X) as (E3 & _ & _).
  assert (E4 : cs_avail_in (ds_strm (fst (st_sdist X))) = cs_avail_in (ds_strm X)) by (pose proof (SF_st_sdist' X) as E; unfold SF in E; congruence).
  rewrite (za_W_sym3 X _ E3), E1, E2, E4. rewrite wrap32_id by exact R. lia.
Qed.

Lemma AI_sdist : forall X, cs_avail_in (ds_strm (fst (st_sdist X))) = cs_avail_in (ds_strm X).
Proof. intros X. pose proof (SF_st_sdist' X) as E. unfold SF in E. congruence. Qed.

(* deflate_stored keeps the lookahead, the symbols and the held literal, and only reads input: its W does not grow.
   SLE a X: X has a's lookahead, symbols and held literal, and at most a's input left.  The stage lemmas follow
   RefDeflStored6's decomposition of deflate_stored; each is stated on a state variable. *)
Definition GS (s : deflate_state) : Z * Z * Z := (ds_lookahead s, ds_sym_next s, ds_match_available s).

Lemma keeps_GS : keeps GS true false.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Definition SLE (a X : deflate_state) : Prop := GS X = GS a /\ 0 <= cs_avail_in (ds_strm X) <= cs_avail_in (ds_strm a).

Lemma SLE_refl : forall s, 0 <= cs_avail_in (ds_strm s) -> SLE s s.
Proof. intros s A. split; [reflexivity| lia]. Qed.
Lemma SLE_ai : forall a X, SLE a X -> 0 <= cs_avail_in (ds_strm X).
Proof. intros a X (_ & A & _). exact A. Qed.
Lemma SLE_trans : forall a b c, SLE a b -> SLE b c -> SLE a c.
Proof. intros a b c (E1 & A1 & B1) (E2 & A2 & B2). split; [congruence| lia]. Qed.
Lemma SLE_W : forall a X, SLE a X -> za_W X <= za_W a.
Proof. intros a X (E & A & B). unfold GS in E. injection E as E1 E2 E3. unfold za_W. rewrite E1, E2, E3. lia. Qed.

Lemma SLE_up : forall a X Y, SLE a X -> GS Y = GS X -> cs_avail_in (ds_strm Y) = cs_avail_in (ds_strm X) -> SLE a Y.
Proof. intros a X Y (E1 & A1 & B1) E2 E3. split; [congruence| lia]. Qed.

Lemma SLE_tsb : forall a X buf len last, SLE a X -> SLE a (tr_stored_block X buf len last).
Proof.
  intros a X buf len last H. apply (SLE_up a X _ H); [exact (k_tr_stored_block GS true false keeps_GS eq_refl X buf len last)|].
  rewrite (k_tr_stored_block ds_strm true true keeps_strm eq_refl X buf len last). reflexivity.
Qed.

Lemma SLE_fp : forall a X, SLE a X -> SLE a (flush_pending X).
Proof.
  intros a X H. pose proof (LMA_flush_pending X) as E. pose proof (SN_flush_pending X) as E4. unfold LMA in E. unfold SN in E4.
  injection E as E1 E2 E3. apply (SLE_up a X _ H); [unfold GS; rewrite E1, E2, E4; reflexivity| exact E3].
Qed.

Lemma SLE_bs : forall a X v, SLE a X -> SLE a (set_block_start X v).
Proof. intros a X v H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_patch : forall a X len, SLE a X -> SLE a (RefDeflStored2.sb_patch X len).
Proof. intros a X len H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_lcopy : forall a X len, SLE a X -> SLE a (RefDeflStored4.st_lcopy X len).
Proof. intros a X len H. apply (SLE_up a X _ H); reflexivity. Qed.

Lemma SLE_hw : forall a X, SLE a X -> SLE a (RefDeflStored5.hw_st X).
Proof. intros a X H. unfold RefDeflStored5.hw_st. destruct (_ <? _); [apply (SLE_up a X _ H); reflexivity| exact H]. Qed.

Lemma SLE_rb0 : forall X dst n, 0 <= n -> 0 <= cs_avail_in (ds_strm X) -> SLE X (fst (read_buf X dst n)).
Proof.
  intros X dst n N A. unfold read_buf. cbv zeta.
  destruct (Z.ltb_spec n (cs_avail_in (ds_strm X))) as [E1|E1]; cbv beta iota.
  - destruct (Z.eqb_spec n 0) as [E2|E2]; cbv beta iota; [apply SLE_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
  - destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [E2|E2]; cbv beta iota; [apply SLE_refl; exact A|].
    destruct dst; cbn [fst]; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      (split; [reflexivity| cbn; lia]).
Qed.

Lemma SLE_rb : forall a X dst n, SLE a X -> 0 <= n -> SLE a (fst (read_buf X dst n)).
Proof. intros a X dst n H N. exact (SLE_trans a X _ H (SLE_rb0 X dst n N (SLE_ai _ _ H))). Qed.

Lemma SLE_rdo : forall a X n, SLE a X -> 0 <= n -> SLE a (RefDeflStored6.st_rdo X n).
Proof.
  intros a X n H N. unfold RefDeflStored6.st_rdo. destruct (negb (n =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X RB_next_out n) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLE a Y) by (replace Y with (fst (read_buf X RB_next_out n)) by (rewrite ER; reflexivity); apply SLE_rb; assumption).
  apply (SLE_up a Y _ SY); reflexivity.
Qed.

Lemma SLE_fillw : forall a X have, SLE a X -> 0 <= have -> SLE a (RefDeflStored6.st_fillw X have).
Proof.
  intros a X have H N. unfold RefDeflStored6.st_fillw. destruct (negb (have =? 0)); [| exact H]. cbv zeta.
  destruct (read_buf X (RB_window (ds_strstart X)) have) as [Y m] eqn:ER. cbv beta iota.
  assert (SY : SLE a Y)
    by (replace Y with (fst (read_buf X (RB_window (ds_strstart X)) have)) by (rewrite ER; reflexivity); apply SLE_rb; assumption).
  apply (SLE_up a Y _ SY); reflexivity.
Qed.

Lemma SLE_emit1 : forall a X flush, SLE a X -> SLE a (RefDeflStored6.st_emit1 X flush).
Proof. intros a X flush H. unfold RefDeflStored6.st_emit1. apply SLE_fp. apply SLE_patch. apply SLE_tsb. exact H. Qed.

Lemma SLE_copy : forall a X left len, SLE a X -> 0 <= len ->
  SLE a (fst (RefDeflStored6.st_copy X left len)) /\ 0 <= snd (RefDeflStored6.st_copy X left len).
Proof.
  intros a X left len H N. unfold RefDeflStored6.st_copy. destruct (negb (left =? 0)); cbn [fst snd].
  - split; [apply SLE_lcopy; exact H|]. unfold RefDeflStored2.lc_len. destruct (Z.ltb_spec len left); cbv beta iota; lia.
  - split; [exact H| exact N].
Qed.

Lemma SLE_body : forall s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (fst (deflate_stored_body s flush mb))).
Proof.
  intros s flush mb A. rewrite RefDeflStored6.deflate_stored_body_eq.
  destruct (cs_avail_out (ds_strm s) <? RefDeflStored2.sb_hdr s) eqn:E1; [cbn [fst]; apply SLE_refl; exact A|].
  destruct (RefDeflStored2.sb_brk s flush mb); [cbn [fst]; apply SLE_refl; exact A|].
  apply Z.ltb_ge in E1.
  assert (L0 : 0 <= RefDeflStored2.sb_len s).
  { unfold RefDeflStored2.sb_len, RefDeflStored2.sb_len1. cbv zeta.
    pose proof (wrap32_range (RefDeflStored2.sb_left s + cs_avail_in (ds_strm s))) as WR.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. }
  pose proof (SLE_emit1 s s flush (SLE_refl s A)) as S3.
  destruct (SLE_copy s _ (RefDeflStored2.sb_left s) _ S3 L0) as [S4 L4]. cbv zeta.
  destruct (RefDeflStored6.st_copy (RefDeflStored6.st_emit1 s flush) (RefDeflStored2.sb_left s) (RefDeflStored2.sb_len s)) as [s4 len'] eqn:EC.
  cbn [fst snd] in S4, L4 |- *. apply SLE_rdo; assumption.
Qed.

Lemma SLE_loop : forall fuel s flush mb, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (deflate_stored_loop fuel s flush mb)).
Proof.
  induction fuel as [|f IH]; intros s flush mb A; [apply SLE_refl; exact A|].
  rewrite RefDeflStored6.sloop_S. pose proof (SLE_body s flush mb A) as SB.
  destruct (deflate_stored_body s flush mb) as [[s1 last] broke] eqn:EB. cbn [fst] in SB |- *.
  destruct broke; [exact SB|]. destruct (last =? 0); [| exact SB].
  apply (SLE_trans s s1 _ SB). apply IH. exact (SLE_ai _ _ SB).
Qed.

Lemma SLE_wupd : forall a X used, SLE a X -> SLE a (RefDeflStored6.st_wupd X used).
Proof.
  intros a X used H. unfold RefDeflStored6.st_wupd. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply (SLE_up a X _ H); reflexivity.
Qed.

Lemma SLE_slide3 : forall a X have, SLE a X -> 0 <= have ->
  SLE a (fst (RefDeflStored6.st_slide3 X have)) /\ 0 <= snd (RefDeflStored6.st_slide3 X have).
Proof.
  intros a X have H N. unfold RefDeflStored6.st_slide3. destruct (_ && _); cbv zeta; cbn [fst snd].
  - split; [| exact (proj1 (wrap32_range _))].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply (SLE_up a X _ H); reflexivity.
  - split; [exact H| exact N].
Qed.

Lemma SLE_final : forall a X flush, SLE a X -> SLE a (fst (RefDeflStored6.st_final X flush)).
Proof.
  intros a X flush H. unfold RefDeflStored6.st_final. cbv zeta.
  destruct (_ || _); cbn [fst]; [apply SLE_fp; apply SLE_bs; apply SLE_tsb; exact H| exact H].
Qed.

Lemma SLE_post_hw : forall a X last flush, SLE a X -> SLE a (fst (RefDeflStored6.post_hw X last flush)).
Proof.
  intros a X last flush H. rewrite RefDeflStored6.post_hw_eq.
  destruct (negb (last =? 0)); [exact H|].
  destruct (_ && _); [exact H|].
  destruct (SLE_slide3 a X (wrap32 (ds_window_size X - ds_strstart X)) H (proj1 (wrap32_range _))) as [S4 N4].
  destruct (RefDeflStored6.st_slide3 X (wrap32 (ds_window_size X - ds_strstart X))) as [s4 have] eqn:ES.
  cbn [fst snd] in S4, N4. cbv beta iota.
  rewrite RefDeflStored6.post_slide_eq. apply SLE_final. apply SLE_hw. apply SLE_fillw; [exact S4|].
  unfold RefDeflStored5.fmin. destruct (_ <? _); cbv beta iota; [exact (SLE_ai _ _ S4)| exact N4].
Qed.

Lemma SLE_stored : forall s flush, 0 <= cs_avail_in (ds_strm s) -> SLE s (fst (deflate_stored s flush)).
Proof.
  intros s flush A. rewrite RefDeflStored6.deflate_stored_eq1.
  pose proof (SLE_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) A) as S1.
  destruct (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))
    as [s1 last] eqn:EL.
  cbn [fst] in S1. rewrite RefDeflStored6.post_loop_eq. apply SLE_post_hw. apply SLE_hw. apply SLE_wupd. exact S1.
Qed.

Lemma W_stored : forall s flush, 0 <= cs_avail_in (ds_strm s) -> za_W (fst (deflate_stored s flush)) <= za_W s.
Proof. intros s flush A. exact (SLE_W _ _ (SLE_stored s flush A)). Qed.
