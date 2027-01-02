(* [comment removed for export]









 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate AdlerModel DeflInitLib.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate AdlerModel DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the request of the DSL streams' hook for zalloc(items, size), and its range for the five deflate blocks *)
Lemma req_fa_range : forall items size, 0 <= items -> 0 <= size -> items * size <= 262112 -> 1 <= req_fa items size <= LIBREQ_MAX.
Proof. intros items size Hi Hs Hm. unfold req_fa, LIBREQ_MAX. nia. Qed.

Section Ghost.
  Variables (req : Z -> Z -> Z) (t sc : Z) (cf : list Z).
  #[local] Abbreviation HK := (hooksD req G0).
  Definition gtk (i : nat) : Z := ticks i t.
  Definition gden (i : nat) : bool := aef_bit sc (sched_ext cf) (gtk i).
  Definition ggr (i : nat) : option (N * (Z -> Z)) := if gden i then None else Some (Z.to_N (gtk i), G0 (gtk i)).
  Definition gev (i : nat) (r : Z) : zev := if gden i then ZD (gtk i) else ZA (Z.to_N (gtk i)) r.
  Definition ggh (i : nat) (L : list zev) : zghost := mkG (gtk i) sc cf L.

  Lemma zalloc_ggh : forall i L items size,
    zalloc HK items size (ggh i L) = Prog.MRet (ggr i, ggh (S i) (gev i (req items size) :: L)).
  Proof.
    intros i L items size. unfold ggh. rewrite (zalloc_run req G0). cbn [zg_tick zg_sched32 zg_cfg zg_log]. unfold ggr, gev, gden, gtk. cbn [ticks].
    destruct (aef_bit sc (sched_ext cf) (ticks i t)); reflexivity.
  Qed.

  Lemma deflateEnd_core_ggh : forall i L s,
    deflateEnd_core HK s (ggh i L) = Prog.MRet ((if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK), ggh i (dend_frees s ++ L)).
  Proof.
    intros i L s. unfold deflateEnd_core, dend_frees, try_free, ofree.
    destruct (ds_pending_buf_blk s) as [bb|]; destruct (ds_head_blk s) as [bh|]; destruct (ds_prev_blk s) as [bp|];
      destruct (ds_window_blk s) as [bw|]; reflexivity.
  Qed.

  Section Init.
    Variables (zc : ZCall) (lvl method wb ml st : Z) (L0 : list zev).
    Hypothesis Hok : di_bad lvl method wb ml st = false.
    Let cs := cs_init zc.
    (** the five requests *)
    Definition QS : Z := req 1 SIZEOF_deflate_state.
    Definition QW : Z := req (Z.shiftl 1 (di_wb9 wb)) 2.
    Definition QH : Z := req (Z.shiftl 1 (ml + 7)) 2.
    Definition QB : Z := req (Z.shiftl 1 (ml + 6)) LIT_BUFS.
    (** the five calls' events, newest first / oldest first *)
    Definition ginit_evs : list zev := [gev 4 QB; gev 3 QH; gev 2 QW; gev 1 QW; gev 0 QS].
    Definition ginit_issue : list zev := [gev 0 QS; gev 1 QW; gev 2 QW; gev 3 QH; gev 4 QB].
    Lemma rev_ginit_evs : rev ginit_evs = ginit_issue.  Proof. reflexivity. Qed.

    Definition gs1 : deflate_state := s_setup (G0 (gtk 0)) (Z.to_N (gtk 0)) cs (di_wrap wb) (di_wb9 wb) ml.
    Definition gs5 : deflate_state := s_pb (s_lbs (s_hd (s_prv (s_win gs1 (ggr 1)) (ggr 2)) (ggr 3)) ml) (ggr 4).
    (** the stream a full grant builds *)
    Definition gsOK : deflate_state :=
      sLM (G0 (gtk 0)) (G0 (gtk 1)) (G0 (gtk 2)) (G0 (gtk 3)) (G0 (gtk 4))
          (Z.to_N (gtk 0)) (Z.to_N (gtk 1)) (Z.to_N (gtk 2)) (Z.to_N (gtk 3)) (Z.to_N (gtk 4))
          cs (di_wrap wb) (di_wb9 wb) ml (di_level lvl) st method.

    (** parameter ranges behind [di_bad = false] *)
    Lemma di_ranges : 1 <= ml <= 9 /\ method = 8 /\ 9 <= di_wb9 wb <= 15 /\ 0 <= di_level lvl <= 9 /\ 0 <= st <= 4 /\ 0 <= di_wrap wb <= 2.
    Proof.
      pose proof (di_wrap_range wb) as HW. pose proof Hok as H.
      unfold di_bad, di_chk, MAX_MEM_LEVEL, Z_DEFLATED, Z_FIXED in H.
      repeat match goal with K : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in K; destruct K end.
      repeat match goal with K : (_ <? _) = false |- _ => apply Z.ltb_ge in K end.
      repeat match goal with K : negb _ = false |- _ => apply Bool.negb_false_iff in K; apply Z.eqb_eq in K end.
      unfold di_wb9. destruct (Z.eqb_spec (di_wb wb) 8); lia.
    Qed.

    Lemma ginit_granted : gden 0 = false ->
      deflateInit2_m HK zc lvl method wb ml st (ggh 0 L0) = dinit_k5 HK cs (di_level lvl) method st gs5 (ggh 5 (ginit_evs ++ L0)).
    Proof.
      intros F0. unfold deflateInit2_m. rewrite Hok. unfold dinit_body.
      rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 0 L0 1 SIZEOF_deflate_state)). unfold ggr at 1. rewrite F0.
      unfold dinit_k1. rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 1 _ _ _)).
      unfold dinit_k2. rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 2 _ _ _)).
      unfold dinit_k3. rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 3 _ _ _)).
      unfold dinit_k4. rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 4 _ _ _)).
      unfold ginit_evs, gs5, gs1, QS, QW, QH, QB.
      rewrite ?s_lbs_lit_bufsize, ?s_prv_hash_size, ?s_win_hash_size, ?s_win_w_size, ?s_setup_w_size, ?s_setup_hash_size. reflexivity.
    Qed.

    Lemma gk5_ok : gden 1 = false -> gden 2 = false -> gden 3 = false -> gden 4 = false -> forall L,
      dinit_k5 HK cs (di_level lvl) method st gs5 (ggh 5 L) = Prog.MRet ((Some gsOK, zret_of_cs (ds_strm gsOK) Z_OK), ggh 5 L).
    Proof.
      intros F1 F2 F3 F4 L. unfold gs5, ggr. rewrite F1, F2, F3, F4.
      unfold dinit_k5. rewrite s5_window_blk, s5_prev_blk, s5_head_blk, s5_pending_buf_blk. cbv beta iota delta [option_map fst].
      assert (EQ : sIF (G0 (gtk 0)) (G0 (gtk 1)) (G0 (gtk 2)) (G0 (gtk 3)) (G0 (gtk 4)) (Z.to_N (gtk 0)) (Z.to_N (gtk 1)) (Z.to_N (gtk 2)) (Z.to_N (gtk 3)) (Z.to_N (gtk 4))
                       cs (di_wrap wb) (di_wb9 wb) ml (di_level lvl) st method
                   = s_fin (s_pb (s_lbs (s_hd (s_prv (s_win gs1 (Some (Z.to_N (gtk 1), G0 (gtk 1)))) (Some (Z.to_N (gtk 2), G0 (gtk 2))))
                       (Some (Z.to_N (gtk 3), G0 (gtk 3)))) ml) (Some (Z.to_N (gtk 4), G0 (gtk 4)))) (di_level lvl) st method)
        by (unfold sIF, sI5, sI1, gs1; reflexivity).
      rewrite <- EQ. rewrite deflateReset_sIF by (pose proof (di_wrap_range wb); lia). reflexivity.
    Qed.

    Lemma gk5_fail : gden 1 || gden 2 || gden 3 || gden 4 = true -> forall L,
      dinit_k5 HK cs (di_level lvl) method st gs5 (ggh 5 L)
      = Prog.MRet ((None, zret_of_cs (cset_msg cs (MSG_ERR Z_MEM_ERROR)) Z_MEM_ERROR), ggh 5 (dend_frees (s_fail gs5) ++ L)).
    Proof.
      intros F L. unfold dinit_k5. unfold gs5 at 1 2 3 4. rewrite s5_window_blk, s5_prev_blk, s5_head_blk, s5_pending_buf_blk.
      assert (E : forall x, ds_strm (s_fail x) = cset_msg (ds_strm x) (MSG_ERR Z_MEM_ERROR)) by (intros x; destruct x; reflexivity).
      assert (E5 : ds_strm gs5 = cs) by (unfold gs5; rewrite s5_strm; unfold gs1; apply s_setup_strm).
      unfold ggr in F |- *.
      destruct (gden 1), (gden 2), (gden 3), (gden 4); cbn in F; try discriminate F; cbv beta iota delta [option_map fst];
        rewrite (sbind_run _ _ _ _ _ (deflateEnd_core_ggh 5 L _)); unfold sret; rewrite E, E5; reflexivity.
    Qed.

    Lemma ginit_fail0 : gden 0 = true ->
      deflateInit2_m HK zc lvl method wb ml st (ggh 0 L0) = Prog.MRet ((None, zret_of_cs cs Z_MEM_ERROR), ggh 1 (gev 0 QS :: L0)).
    Proof.
      intros F0. unfold deflateInit2_m. rewrite Hok. unfold dinit_body.
      rewrite (sbind_run _ _ _ _ _ (zalloc_ggh 0 L0 1 SIZEOF_deflate_state)). unfold ggr at 1. rewrite F0. reflexivity.
    Qed.

    Lemma gs5_is_sG5 : gs5 = sG5 (G0 (gtk 0)) (Z.to_N (gtk 0)) cs (di_wrap wb) (di_wb9 wb) ml (ggr 1) (ggr 2) (ggr 3) (ggr 4).
    Proof. reflexivity. Qed.

    (** facts about the success state *)
    Lemma gsOK_blks : def_blks gsOK = [Z.to_N (gtk 0); Z.to_N (gtk 1); Z.to_N (gtk 2); Z.to_N (gtk 3); Z.to_N (gtk 4)].
    Proof.
      pose proof (blks_LM (G0 (gtk 0)) (G0 (gtk 1)) (G0 (gtk 2)) (G0 (gtk 3)) (G0 (gtk 4)) (Z.to_N (gtk 0)) (Z.to_N (gtk 1)) (Z.to_N (gtk 2)) (Z.to_N (gtk 3)) (Z.to_N (gtk 4))
                    cs (di_wrap wb) (di_wb9 wb) ml (di_level lvl) st method) as (B0 & B1 & B2 & B3 & B4).
      unfold def_blks. fold gsOK in B0, B1, B2, B3, B4. rewrite B0, B1, B2, B3, B4. reflexivity.
    Qed.
    Lemma gsOK_dleg : dleg gsOK.
    Proof.
      pose proof (sizes_LM (G0 (gtk 0)) (G0 (gtk 1)) (G0 (gtk 2)) (G0 (gtk 3)) (G0 (gtk 4)) (Z.to_N (gtk 0)) (Z.to_N (gtk 1)) (Z.to_N (gtk 2)) (Z.to_N (gtk 3)) (Z.to_N (gtk 4))
                    cs (di_wrap wb) (di_wb9 wb) ml (di_level lvl) st method) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _).
      fold gsOK in ST. unfold dleg, deflateStateCheck. rewrite ST. unfold rk_status', INIT_STATE, GZIP_STATE. destruct (di_wrap wb =? 2); reflexivity.
    Qed.
    Lemma gsOK_zret : zr_rc (zret_of_cs (ds_strm gsOK) Z_OK) = Z_OK /\ zr_output (zret_of_cs (ds_strm gsOK) Z_OK) = [] /\ zr_consumed (zret_of_cs (ds_strm gsOK) Z_OK) = 0.
    Proof.
      assert (C1 : cs_next_in cs = 0) by (subst cs; unfold cs_init; destruct zc; reflexivity).
      assert (C2 : cs_out_rev cs = []) by (subst cs; unfold cs_init; destruct zc; reflexivity).
      pose proof (zret_LM (G0 (gtk 0)) (G0 (gtk 1)) (G0 (gtk 2)) (G0 (gtk 3)) (G0 (gtk 4)) (Z.to_N (gtk 0)) (Z.to_N (gtk 1)) (Z.to_N (gtk 2)) (Z.to_N (gtk 3)) (Z.to_N (gtk 4))
                    cs (di_wrap wb) (di_wb9 wb) ml (di_level lvl) st method Z_OK C1 C2) as (A & B & C & _).
      fold gsOK in A, B, C. auto.
    Qed.

    (** the requests are library-sized, for the DSL's hook [req_fa] and zlib's default [req_zc] alike *)
    Hypothesis Hreq : forall items size, 0 <= items -> 0 <= size -> items * size <= 262112 -> 1 <= req items size <= LIBREQ_MAX.
    Lemma pow2_shiftl k : 0 <= k -> Z.shiftl 1 k = 2 ^ k.
    Proof. intros Hk. rewrite Z.shiftl_1_l. reflexivity. Qed.
    Lemma req_QS : 1 <= QS <= LIBREQ_MAX.
    Proof. unfold QS. apply Hreq; [lia| |]; unfold SIZEOF_deflate_state; cbn; lia. Qed.
    Lemma req_QW : 1 <= QW <= LIBREQ_MAX.
    Proof.
      pose proof di_ranges as (_ & _ & HW & _). unfold QW. rewrite pow2_shiftl by lia.
      pose proof (pow2_range_9_15 (di_wb9 wb) HW). apply Hreq; lia.
    Qed.
    Lemma req_QH : 1 <= QH <= LIBREQ_MAX.
    Proof.
      pose proof di_ranges as (HM & _). unfold QH. rewrite pow2_shiftl by lia.
      pose proof (pow2_range_8_16 (ml + 7) ltac:(lia)). apply Hreq; lia.
    Qed.
    Lemma req_QB : 1 <= QB <= LIBREQ_MAX.
    Proof.
      pose proof di_ranges as (HM & _). unfold QB, LIT_BUFS. rewrite pow2_shiftl by lia.
      pose proof (pow2_range_7_15 (ml + 6) ltac:(lia)). apply Hreq; lia.
    Qed.

    Lemma gev_reqT i r : 1 <= r <= LIBREQ_MAX -> req_okT (gev i r).
    Proof. intros Hr. unfold gev. destruct (gden i); cbn; [exact I| exact Hr]. Qed.
    Lemma gev_alloc i r : match gev i r with ZF _ => False | _ => True end.
    Proof. unfold gev. destruct (gden i); exact I. Qed.
    Lemma ginit_issue_reqT : Forall req_okT ginit_issue.
    Proof. unfold ginit_issue. repeat constructor; apply gev_reqT; first [apply req_QS| apply req_QW| apply req_QH| apply req_QB]. Qed.
    Lemma ginit_issue_allocs : allocs_only ginit_issue.
    Proof. unfold allocs_only, ginit_issue. repeat constructor; apply gev_alloc. Qed.
    Lemma nZA_gev i r l : (nZA (gev i r :: l) <= S (nZA l))%nat.
    Proof. unfold gev. destruct (gden i); cbn; lia. Qed.
    Lemma ginit_issue_nZA : (nZA ginit_issue <= 5)%nat.
    Proof.
      unfold ginit_issue. pose proof (nZA_gev 0 QS [gev 1 QW; gev 2 QW; gev 3 QH; gev 4 QB]). pose proof (nZA_gev 1 QW [gev 2 QW; gev 3 QH; gev 4 QB]).
      pose proof (nZA_gev 2 QW [gev 3 QH; gev 4 QB]). pose proof (nZA_gev 3 QH [gev 4 QB]). pose proof (nZA_gev 4 QB []). cbn [nZA] in *. lia.
    Qed.
    Lemma frees_of_gevs : forall S, gden 0 = false ->
      ds_self_blk S = Z.to_N (gtk 0) -> ds_window_blk S = option_map fst (ggr 1) -> ds_prev_blk S = option_map fst (ggr 2) ->
      ds_head_blk S = option_map fst (ggr 3) -> ds_pending_buf_blk S = option_map fst (ggr 4) ->
      rev (dend_frees S) = frees_of ginit_issue.
    Proof.
      intros S F0 E0 E1 E2 E3 E4. unfold dend_frees, ginit_issue, gev, ggr, ofree in *. rewrite E0, E1, E2, E3, E4, F0.
      destruct (gden 1), (gden 2), (gden 3), (gden 4); reflexivity.
    Qed.
    (** THE RUN (parameters legal) from tick [t] over the log [L0] *)
    Theorem init_run_ok :
      exists r g', deflateInit2_m HK zc lvl method wb ml st (ggh 0 L0) = Prog.MRet (r, g')
        /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
        /\ ( (fst r = None /\ (L0 = [] -> logT 5 (ggh 0 L0) g'))
           \/ (gden 0 = false /\ gden 1 = false /\ gden 2 = false /\ gden 3 = false /\ gden 4 = false
               /\ fst r = Some gsOK /\ snd r = zret_of_cs (ds_strm gsOK) Z_OK /\ g' = ggh 5 (ginit_evs ++ L0)) ).
    Proof.
      destruct (gden 0) eqn:F0.
      { (* the state block denied *)
        rewrite (ginit_fail0 F0).
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [reflexivity|]. intros ->. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
        - exists 1%nat. split; [reflexivity| lia].
        - unfold gev. rewrite F0. repeat constructor.
        - unfold gev. rewrite F0. cbn; lia.
        - unfold gev. rewrite F0. intros ps bs _. reflexivity. }
      rewrite (ginit_granted F0).
      destruct (gden 1 || gden 2 || gden 3 || gden 4) eqn:F.
      { (* some array block denied: cleanup, Z_MEM_ERROR, balanced *)
        rewrite (gk5_fail F).
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [reflexivity|]. intros ->. rewrite app_nil_r.
        pose proof (s_fail_facts (G0 (gtk 0)) (Z.to_N (gtk 0)) cs (di_wrap wb) (di_wb9 wb) ml (ggr 1) (ggr 2) (ggr 3) (ggr 4)) as (_ & W1 & W2 & W3 & W4 & W0 & _).
        rewrite <- gs5_is_sG5 in W1, W2, W3, W4, W0.
        pose proof (frees_of_gevs _ F0 W0 W1 W2 W3 W4) as HF.
        constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
        - exists 5%nat. split; [reflexivity| lia].
        - apply Forall_app. split; [| rewrite <- (rev_involutive ginit_evs), rev_ginit_evs; apply Forall_rev, ginit_issue_reqT].
          rewrite <- (rev_involutive (dend_frees _)), HF. apply Forall_rev. apply frees_onlyZ_reqT, frees_of_onlyZ.
        - rewrite nZA_app, <- (nZA_rev (dend_frees _)), HF, <- (nZA_rev ginit_evs), rev_ginit_evs, (frees_onlyZ_nZA _ (frees_of_onlyZ _)).
          pose proof ginit_issue_nZA. lia.
        - eapply balanced_lifo; [apply ginit_issue_allocs|]. rewrite rev_app_distr, rev_ginit_evs, HF. reflexivity. }
      (* all granted *)
      apply Bool.orb_false_elim in F as [F F4]. apply Bool.orb_false_elim in F as [F F3]. apply Bool.orb_false_elim in F as [F1 F2].
      rewrite (gk5_ok F1 F2 F3 F4).
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst snd ggh]. split; [reflexivity|]. split; [reflexivity|].
      right. repeat split; try assumption; reflexivity.
    Qed.

    (** ... and the facts the arms consume about the success case *)
    Theorem init_ok_facts : gden 0 = false -> gden 1 = false -> gden 2 = false -> gden 3 = false -> gden 4 = false ->
      rev ginit_evs = [ZA (Z.to_N (gtk 0)) QS; ZA (Z.to_N (gtk 1)) QW; ZA (Z.to_N (gtk 2)) QW; ZA (Z.to_N (gtk 3)) QH; ZA (Z.to_N (gtk 4)) QB]
      /\ Forall req_okT ginit_evs /\ nZA ginit_evs = 5%nat
      /\ def_blks gsOK = [Z.to_N (gtk 0); Z.to_N (gtk 1); Z.to_N (gtk 2); Z.to_N (gtk 3); Z.to_N (gtk 4)] /\ dleg gsOK
      /\ zr_rc (zret_of_cs (ds_strm gsOK) Z_OK) = Z_OK.
    Proof.
      intros F0 F1 F2 F3 F4.
      split; [rewrite rev_ginit_evs; unfold ginit_issue, gev; rewrite F0, F1, F2, F3, F4; reflexivity|].
      split; [rewrite <- (rev_involutive ginit_evs), rev_ginit_evs; apply Forall_rev; apply ginit_issue_reqT|].
      split; [unfold ginit_evs, gev; rewrite F0, F1, F2, F3, F4; reflexivity|].
      split; [apply gsOK_blks|]. split; [apply gsOK_dleg| apply (proj1 gsOK_zret)].
    Qed.
  End Init.

  (* ------------------------------------------------------------------- *)
  (** *** THE RUN of deflateInit2_ from tick [t] with an empty log, any parameters *)
  (* ------------------------------------------------------------------- *)
  Theorem deflateInit2_run : forall zc lvl method wb ml st,
    (forall items size, 0 <= items -> 0 <= size -> items * size <= 262112 -> 1 <= req items size <= LIBREQ_MAX) ->
    exists r g', deflateInit2_m HK zc lvl method wb ml st (ggh 0 []) = Prog.MRet (r, g')
      /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
      /\ ( (fst r = None /\ logT 5 (ggh 0 []) g')
         \/ (di_bad lvl method wb ml st = false /\ gden 0 = false /\ gden 1 = false /\ gden 2 = false /\ gden 3 = false /\ gden 4 = false
             /\ fst r = Some (gsOK zc lvl method wb ml st) /\ snd r = zret_of_cs (ds_strm (gsOK zc lvl method wb ml st)) Z_OK
             /\ g' = ggh 5 (ginit_evs wb ml)) ).
  Proof.
    intros zc lvl method wb ml st Hreq.
    destruct (di_bad lvl method wb ml st) eqn:Hbad.
    { (* bad parameters: no call *)
      unfold deflateInit2_m. rewrite Hbad. cbn [sbind sret].
      eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [reflexivity|]. constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; try reflexivity.
      - exists 0%nat. split; [reflexivity| lia].
      - constructor.
      - cbn; lia.
      - intros ps bs _. reflexivity. }
    destruct (init_run_ok zc lvl method wb ml st [] Hbad Hreq) as (r & g' & E & Hs & Hc & CASES).
    exists r, g'. split; [exact E|]. split; [exact Hs|]. split; [exact Hc|].
    destruct CASES as [[N B]|OK]; [left; split; [exact N| apply B; reflexivity]| right].
    rewrite app_nil_r in OK. split; [reflexivity| exact OK].
  Qed.
End Ghost.

(** the DSL hook's request is library-sized for the deflate blocks *)
Lemma req_fa_ok : forall items size, 0 <= items -> 0 <= size -> items * size <= 262112 -> 1 <= req_fa items size <= LIBREQ_MAX.
Proof. exact req_fa_range. Qed.
