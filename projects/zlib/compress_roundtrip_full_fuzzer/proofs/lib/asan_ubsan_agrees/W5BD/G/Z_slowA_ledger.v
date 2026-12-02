(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_ledger.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_ledger.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_ledger.v from live:BOBB/Z_slowA_ledger.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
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

Definition ledger_ok (k sn : Z) (f : nat) : Prop := 0 <= k /\ k + 3 * ((Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat f) / 49149) + 3 <= ZA_SLOW_COST.

Definition SN (s : deflate_state) : Z := ds_sym_next s.
Definition SE (s : deflate_state) : Z := ds_sym_end s.

Lemma keeps_SE : keeps SE true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma keeps_SN : keeps SN true false.
Proof. constructor; intros; try discriminate; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma SE_tfb : forall u buf len last, SE (tr_flush_block u buf len last) = SE u.
Proof. intros. rewrite (k_tr_flush_block SE keeps_SE). unfold tfb_X0. destruct (_ && _); [destruct u|]; reflexivity. Qed.

Lemma SN_init_block : forall u, SN (init_block u) = 0.
Proof. intros u. unfold init_block, SN. dsred. reflexivity. Qed.

Lemma SN_tfb : forall u buf len last, SN (tr_flush_block u buf len last) = 0.
Proof.
  intros u buf len last. unfold tr_flush_block. cbv zeta.
  destruct (0 <? ds_level u).
  - destruct (build_bl_tree _) as [s5 mb]. cbv beta iota zeta.
    repeat match goal with |- SN (if ?c then _ else _) = 0 => destruct c end; rewrite ?(k_bi_windup SN true false keeps_SN eq_refl); apply SN_init_block.
  - cbv beta iota zeta.
    repeat match goal with |- SN (if ?c then _ else _) = 0 => destruct c end; rewrite ?(k_bi_windup SN true false keeps_SN eq_refl); apply SN_init_block.
Qed.

Lemma SN_tr_flush_bits : forall u, SN (tr_flush_bits u) = SN u.
Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.
Lemma SE_tr_flush_bits : forall u, SE (tr_flush_bits u) = SE u.
Proof. intros u. destruct (tr_flush_bits_cases u) as [E|[E|E]]; rewrite E; reflexivity. Qed.
Lemma SN_fp_tail : forall u len, SN (fp_tail u len) = SN u.
Proof. intros u len. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
Lemma SE_fp_tail : forall u len, SE (fp_tail u len) = SE u.
Proof. intros u len. unfold fp_tail. destruct (_ =? 0); reflexivity. Qed.
Lemma SN_flush_pending : forall u, SN (flush_pending u) = SN u.
Proof. intros u. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?SN_fp_tail; apply SN_tr_flush_bits. Qed.
Lemma SE_flush_pending : forall u, SE (flush_pending u) = SE u.
Proof. intros u. rewrite flush_pending_eq. cbv zeta. destruct (_ =? 0); rewrite ?SE_fp_tail; apply SE_tr_flush_bits. Qed.

Lemma fbo_unfold : forall s last,
  flush_block_only s last = flush_pending (set_block_start (tr_flush_block s (fb_buf s) (fb_len s) last) (ds_strstart (tr_flush_block s (fb_buf s) (fb_len s) last))).
Proof. reflexivity. Qed.
Lemma SN_eq : forall s, SN s = ds_sym_next s. Proof. reflexivity. Qed.
Lemma SE_eq : forall s, SE s = ds_sym_end s. Proof. reflexivity. Qed.
Lemma SN_set_block_start : forall s v, SN (set_block_start s v) = SN s.
Proof. intros s v. destruct s; reflexivity. Qed.
Lemma SE_set_block_start : forall s v, SE (set_block_start s v) = SE s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma SN_flush_block_only : forall x last, ds_sym_next (flush_block_only x last) = 0.
Proof.
  intros x last. rewrite <- (SN_eq (flush_block_only x last)). rewrite fbo_unfold.
  rewrite SN_flush_pending, SN_set_block_start. apply SN_tfb.
Qed.
Lemma SE_flush_block_only : forall x last, ds_sym_end (flush_block_only x last) = ds_sym_end x.
Proof.
  intros x last. rewrite <- (SE_eq (flush_block_only x last)), <- (SE_eq x). rewrite fbo_unfold.
  rewrite SE_flush_pending, SE_set_block_start. apply SE_tfb.
Qed.

Lemma SNE_fill : forall X fl, ds_sym_next (fst (st_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (st_fill X fl)) = ds_sym_end X
  /\ ds_lookahead (fst (st_fill X fl)) + cs_avail_in (ds_strm (fst (st_fill X fl))) = ds_lookahead X + cs_avail_in (ds_strm X).
Proof.
  intros X fl. unfold st_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <? _); [| repeat split; reflexivity].
  cbv zeta. destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; decompose [and] K; repeat split; assumption.
Qed.

Lemma SNE_hash_st : forall X, ds_sym_next (hash_st X) = ds_sym_next X /\ ds_sym_end (hash_st X) = ds_sym_end X.
Proof. intros X. unfold hash_st, RefDeflSlow2.ins_str. dsred. split; reflexivity. Qed.
Lemma SNE_prev_st : forall X, ds_sym_next (prev_st X) = ds_sym_next X /\ ds_sym_end (prev_st X) = ds_sym_end X.
Proof. intros X. unfold prev_st. dsred. split; reflexivity. Qed.
Lemma SNE_st_lm : forall s hh, ds_sym_next (st_lm s hh) = ds_sym_next s /\ ds_sym_end (st_lm s hh) = ds_sym_end s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| split; reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as (ms & E). rewrite E. destruct (sl_filter _); dsred; split; reflexivity.
Qed.
Lemma SNE_slit1 : forall X, ds_sym_next (slit1 X) = ds_sym_next X + 3 /\ ds_sym_end (slit1 X) = ds_sym_end X.
Proof. intros X. unfold slit1. dsred. split; [lia| reflexivity]. Qed.

Lemma SNE_avail0 : forall X, ds_sym_next (avail0_st X) = ds_sym_next X /\ ds_sym_end (avail0_st X) = ds_sym_end X.
Proof. intros X. unfold avail0_st. dsred. split; reflexivity. Qed.

Lemma SNE_ltail : forall X, ds_sym_next (ltail_st X) = ds_sym_next X /\ ds_sym_end (ltail_st X) = ds_sym_end X.
Proof. intros X. unfold ltail_st. dsred. split; reflexivity. Qed.

Lemma SE_slow_insert : forall n s mi, ds_sym_end (deflate_slow_insert n s mi) = ds_sym_end s.
Proof.
  induction n as [|n IH]; intros s mi; [reflexivity|].
  cbn [deflate_slow_insert]. unfold insert_string.
  destruct (ds_strstart (set_strstart s (ds_strstart s + 1)) <=? mi); dsred; (destruct (negb _); [rewrite IH|]; dsred; reflexivity).
Qed.

Lemma SN_set_tree_fc : forall s t a, ds_sym_next (set_tree_fc s t a) = ds_sym_next s.
Proof. intros s t a. destruct t; destruct s; reflexivity. Qed.
Lemma SE_set_tree_fc : forall s t a, ds_sym_end (set_tree_fc s t a) = ds_sym_end s.
Proof. intros s t a. destruct t; destruct s; reflexivity. Qed.
Lemma SNE_tally_dist : forall X d l, ds_sym_next (fst (tr_tally_dist X d l)) = ds_sym_next X + 3 /\ ds_sym_end (fst (tr_tally_dist X d l)) = ds_sym_end X
  /\ snd (tr_tally_dist X d l) = (ds_sym_next X + 3 =? ds_sym_end X).
Proof.
  intros X d l. unfold tr_tally_dist, sym_buf_set, set_Freq, Freq. cbv zeta. cbn [fst snd].
  rewrite !SN_set_tree_fc, !SE_set_tree_fc. dsred. split; [lia| split; [reflexivity| f_equal; lia]].
Qed.

Lemma SNE_st_sdist : forall X, ds_sym_next (fst (st_sdist X)) = ds_sym_next X + 3 /\ ds_sym_end (fst (st_sdist X)) = ds_sym_end X
  /\ snd (st_sdist X) = (ds_sym_next X + 3 =? ds_sym_end X).
Proof.
  intros X. destruct (SNE_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) as (T1 & T2 & T3).
  destruct (symview_fields _ _ (sdist_symview X)) as (_ & _ & E3). split; [rewrite E3; exact T1|].
  unfold st_sdist. destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET. cbv zeta. cbn [fst snd] in *. split; [| exact T3].
  dsred. rewrite SE_slow_insert. dsred. exact T2.
Qed.
