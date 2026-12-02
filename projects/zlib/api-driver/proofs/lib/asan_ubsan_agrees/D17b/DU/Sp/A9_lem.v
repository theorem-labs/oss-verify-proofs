(*                  , zlib 1.4: arm 9's model-level lemmas over the 1.4 rows (Api14.deflatePrime14_m,
   Api14.deflateReset14_m, DeflateApi2.deflatePending14_m), shared by DU/Sp/A9_dprime, DP/Sp/A9P and
   DUA/Sp/A9_dprimeA (which took them from A9_dprime, and so sat behind arm 9's U proof). No machine text is imported;
   every text Required here is already in the three consumers' closures. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Trees DeflateLz Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
Local Open Scope Z_scope.

(** deflatePrime keeps the state's blocks (ZArmsDef2.prime_facts without its legality premise): 1.4's pending move
    (Api14.pend_to_start) touches the pending buffer's content only (ZArmsDef2.pend_to_start_keep) *)
Lemma dprime_blks14 : forall ds bits value ds' rc, Api14.deflatePrime14_m ds bits value = (ds', rc) ->
  LibInvD.def_blks ds' = LibInvD.def_blks ds.
Proof.
  intros ds bits value ds' rc. unfold Api14.deflatePrime14_m. cbv zeta.
  (* name the loop's state BEFORE any equation is taken apart: an injection on a pair equation that still holds
     deflatePrime_loop 20 costs the kernel minutes at Qed (ZtKeepU.dprime_fst's note; build pend3 ran to its cap on it) *)
  destruct (ZArmsDef2.pend_to_start_keep ds) as (PB & _ & _). revert PB. generalize (Api14.pend_to_start ds). intros p PB.
  generalize (ZArmsDef2.prime_loop_shape 20 p bits value). generalize (DeflateApi2.deflatePrime_loop 20 p bits value).
  intros l [B _] E.
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; reflexivity|].
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; reflexivity|].
  lazymatch type of E with (if ?c then _ else _) = _ => destruct c end; injection E as <- _; [exact PB| rewrite B; exact PB].
Qed.

(** deflatePrime keeps the header id (the header key carries it: A_deffU.hpk_prime14) *)
Lemma dprime_gzhead14 : forall s bits value s' rc, Api14.deflatePrime14_m s bits value = (s', rc) -> ds_gzhead s' = ds_gzhead s.
Proof.
  intros s bits value s' rc E. pose proof (A_deffU.hpk_prime14 s bits value) as K. rewrite E in K. cbn [fst] in K.
  exact (ZdHdrpU.hp_gh _ _ K).
Qed.

(** deflatePending14_m on a checked state: a count of 0 read means nothing pending (the Z_BUF_ERROR row reports
    4294967295; 1.3.1's "the count read is the pending count" is false there) *)
Lemma pend_check14 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> Deflate.deflateStateCheck ds = false ->
  p = 0 -> ds_pending ds = 0.
Proof.
  intros ds rc p b E C P0. unfold DeflateApi2.deflatePending14_m in E. rewrite C in E. cbv beta iota in E.
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as _ E0 _;
    [rewrite <- E0 in P0; discriminate P0| rewrite E0; exact P0].
Qed.

(** _tr_init, CLEAR_HASH and lm_init leave the pending count alone; the reset's prefix clears it *)
Lemma tr_init_pending : forall s, ds_pending (Trees.tr_init s) = ds_pending s.
Proof.
  intros s. cbn [ds_pending Trees.tr_init Trees.init_block set_dyn_ltree_fc set_dyn_dtree_fc set_bl_tree_fc set_Freq set_opt_len
                 set_static_len set_sym_next set_matches set_bi_buf set_bi_valid]. reflexivity.
Qed.

Lemma clear_hash_pending : forall s, ds_pending (DeflateLz.clear_hash s) = ds_pending s.
Proof. intros s. unfold DeflateLz.clear_hash. cbn [ds_pending set_slid set_head]. reflexivity. Qed.

Lemma lm_init14_pending : forall s, ds_pending (Api14.lm_init14 s) = ds_pending s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c. destruct (DeflateLz.configuration_table (ds_level s)) as [[[g l] n] c].
  cbv beta iota zeta.
  generalize (clear_hash_pending (set_window_size s (2 * ds_w_size s))).
  generalize (DeflateLz.clear_hash (set_window_size s (2 * ds_w_size s))). intros ch Hc.
  cbn [ds_pending set_ins_h set_match_available set_match_length set_prev_length set_insert set_lookahead set_block_start
       set_strstart set_max_chain_length set_nice_match set_good_match set_max_lazy_match set_matches].
  rewrite Hc. reflexivity.
Qed.

Lemma rk_prefix_pending : forall s, ds_pending (Api14.rk_prefix s) = 0.
Proof. intros s. unfold Api14.rk_prefix. cbv zeta. destruct (_ <? 0); reflexivity. Qed.

Lemma resetkeep14_pending : forall s, Deflate.deflateStateCheck s = false -> ds_pending (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. cbv zeta. cbn [fst].
  (* NAME the prefix state and the _tr_init state as variables BEFORE any setter is taken off (A_deffU.rk14_keys's
     note). A conversion of `ds_pending (set_gzhead (rk_prefix s) 0)` with `ds_pending (rk_prefix s)` compares the two
     records field by field THROUGH rk_prefix, 60 fields at every setter level: builds pend3 / lem2 / lem3 ran to their
     900 s cap on it (as an `exact`, as a `rewrite .. in`, and at Qed after a cbn). Over a variable the same step is
     immediate. *)
  pose proof (rk_prefix_pending s) as RP. revert RP. generalize (Api14.rk_prefix s). intros R RP.
  pose proof (tr_init_pending (set_gzhead R 0)) as TP. revert TP. generalize (Trees.tr_init (set_gzhead R 0)). intros T TP.
  cbn [ds_pending set_match_available set_prev_length set_match_length set_lookahead set_block_start set_matches set_gzhead] in TP |- *.
  rewrite TP. exact RP.
Qed.

(** r6e: a deflateReset that returns Z_OK leaves nothing pending (deflateResetKeep sets pending 0; lm_init keeps it) *)
Lemma reset14_pending0 : forall ds zc dsr zr, Api14.deflateReset14_m ds zc = (dsr, zr) -> zr_rc zr = Z_OK -> ds_pending dsr = 0.
Proof.
  intros ds zc dsr zr E R. unfold Api14.deflateReset14_m, Api14.deflateReset14 in E.
  pose proof (resetkeep14_pending (set_strm ds (cstrm_of_call zc))) as KP.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call zc))) as KR.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rcv]. cbn [fst snd] in KP, KR. cbv beta iota in E.
  destruct (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc))); subst rcv.
  - change (Z_STREAM_ERROR =? Z_OK) with false in E. cbv beta iota in E. injection E as _ <-.
    unfold zret_of_cs in R. cbn [zr_rc] in R. unfold Z_OK, Z_STREAM_ERROR in R. discriminate R.
  - change (Z_OK =? Z_OK) with true in E. cbv beta iota in E. injection E as <- _.
    rewrite lm_init14_pending. exact (KP eq_refl).
Qed.
