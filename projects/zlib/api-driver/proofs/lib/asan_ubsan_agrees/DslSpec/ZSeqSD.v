(*         (Part D, E17 row SEQ_inflateSetDictionary,          ): the twin congruence of the model's inflateSetDictionary
   under hooksD with two allocation oracles (         's ZGrel: the two runs end in the SAME ghost, the results related).
   updatewindow: efl's InflateIeqHarness.updatewindow_cong2 at St := zghost (hrel -> ModelRel.srel, hrel_zalloc ->
   ZGrel.srel_zalloc_hooksD). The state relation is SEQ (InflateIeq); inflateSetDictionary_m also reads state->check
   whenever mode = DICT, which SEQ ties only when wrap <> 0: hypothesis [CKD] until the SEQ respec (note       ).
   E1 respec (         ,           ): WDW's wbits is 0..23, so the allocation step uses InflateIeqApi.shl32_wbits23.
   CKD is now InflateIeq.SEQ_dict_check (the re-point is        's). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateGarbBase InflateInvKit
     InflateIeq InflateIeqKit InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD ZGrel.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** updatewindow's twin congruence under hooksD (efl's updatewindow_cong2 at zghost) *)
Lemma SEQ_updatewindowD : forall (req g1 g2 : Z -> Z -> Z) g s1 s2 src e copy,
  SEQX g s1 s2 -> 0 <= copy ->
  ModelRel.srel (fun o1 o2 => match o1, o2 with
                              | Some a, Some b => SEQX g a b /\ is_mode a = is_mode s1 /\ is_wrap a = is_wrap s1
                              | None, None => True
                              | _, _ => False
                              end)
    (updatewindow (hooksD req g1) s1 src e copy) (updatewindow (hooksD req g2) s2 src e copy).
Proof.
  intros req g1 g2 g s1 s2 src e copy SQ Hc. rewrite !(updatewindow_eq (hooksD req _)).
  eapply srel_bind with (Q := fun o1 o2 => match o1, o2 with
                     | Some a, Some b => SEQX g a b /\ (exists wb, is_window_blk a = Some wb) /\ is_mode a = is_mode s1 /\ is_wrap a = is_wrap s1
                     | None, None => True
                     | _, _ => False
                     end).
  - unfold UWalloc.
    replace (is_window_blk s2) with (is_window_blk s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    replace (is_wbits s2) with (is_wbits s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    destruct (is_window_blk s1) as [wb|] eqn:Ewb.
    + apply ModelRel.srel_ret. split; [exact SQ|]. split; [exists wb; exact Ewb|]. split; reflexivity.
    + eapply srel_bind; [apply srel_zalloc_hooksD|]. intros r r' Hr. apply ModelRel.srel_ret.
      destruct r as [[bk gi]|], r' as [[bk' gi']|]; cbn [AQD] in Hr; [subst bk' | contradiction | contradiction | exact I].
      pose proof SQ as SQ0. dstate1 s1. dstate2 s2. seq_open_keep SQ. cbn [is_window_blk is_wbits is_mode is_wrap] in *. subst f_window_blk.
      pose proof WW as WW0. unfold WDW in WW. proj_cbn_in WW. destruct WW as (Hwb & Hsane & Hwh & Hwn & Hdisc & HWS & HL1).
      wred0. split; [| split; [eexists; reflexivity | split; reflexivity]]. weq_auto.
      all: first [ solve [intros i Hi; reflexivity]
                 | solve [intros i Hi; exfalso; lia]
                 | solve [unfold iarr_u8_of; rewrite !arr_len_init; reflexivity]
                 | (unfold WDW; cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window];
                    unfold iarr_u8_of; rewrite arr_len_init, (shl32_wbits23 f_wbits Hwb);
                    repeat match goal with |- _ /\ _ => split end; first [assumption | lia | (left; assumption) | idtac]) ].
  - intros [a|] [b|] Ho; try contradiction.
    + destruct Ho as (SQ' & [wb Hwb] & Em & Ew). rewrite <- Em, <- Ew.
      eapply srel_mono; [| apply (uw_K g a b src e copy wb SQ' Hc Hwb)].
      intros [a'|] [b'|] H; cbn [UWR] in H; try contradiction. destruct H as (A & _ & B & C & _). split; [exact A | split; [exact B | exact C]].
    + apply ModelRel.srel_ret. exact I.
Qed.

(** the two state updates inflateSetDictionary_m makes after updatewindow keep the twin *)
Lemma SEQX_havedict : forall g a b v, SEQX g a b -> SEQX g (iset_havedict a v) (iset_havedict b v).
Proof.
  intros g a b v SQ. pose proof SQ as SQ0. dstate1 a. dstate2 b. seq_open_keep SQ. wred0. weq_auto.
Qed.

Lemma SEQ_mode_MEM : forall s1 s2, SEQ s1 s2 -> SEQ (iset_mode s1 MEM) (iset_mode s2 MEM).
Proof.
  intros s1 s2 SQ. unfold SEQ in *. apply (SEQX_mono (live_check s1)).
  - (* SEQ respec: at MEM check is live when wrap <> 0 and flags <> -1, and then it was live at the entry *)
    intros X. unfold live_check in X |- *. cbv zeta in X |- *. cbn [is_mode is_flags is_wrap iset_mode] in X.
    cbv [MEM DICT FLAGS HCRC HEAD BAD SYNC] in X.
    cbn [Z.eqb Z.leb Z.ltb Pos.eqb Z.compare Pos.compare Pos.compare_cont andb orb negb] in X.
    apply andb_prop in X as [XF XW]. rewrite XF, XW.
    destruct ((is_mode s1 =? DICT) || (FLAGS <=? is_mode s1) && (is_mode s1 <=? HCRC)); [reflexivity|].
    cbn [orb]. rewrite Bool.orb_true_r. reflexivity.
  - pose proof SQ as SQ0. dstate1 s1. dstate2 s2. seq_open_keep SQ. wred0. weq_auto.
Qed.

(** E17 SEQ_inflateSetDictionary: the twin congruence of the model call (same ghost, same ZRet, SEQ states) *)
Theorem SEQ_inflateSetDictionary : forall (req g1 g2 : Z -> Z -> Z) s1 s2 zc dc,
  SEQ s1 s2 -> (is_mode s1 = DICT -> is_check s2 = is_check s1) ->
  ModelRel.srel (fun r1 r2 => snd r2 = snd r1 /\ SEQ (fst r1) (fst r2))
    (inflateSetDictionary_m (hooksD req g1) s1 zc dc) (inflateSetDictionary_m (hooksD req g2) s2 zc dc).
Proof.
  intros req g1 g2 s1 s2 zc dc SQ CKD. unfold inflateSetDictionary_m.
  assert (Em : is_mode s2 = is_mode s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  assert (Ew : is_wrap s2 = is_wrap s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  replace (inflateStateCheck s2) with (inflateStateCheck s1) by (unfold inflateStateCheck; rewrite Em; reflexivity).
  destruct (inflateStateCheck s1); [apply ModelRel.srel_ret; split; [reflexivity| exact SQ]|].
  rewrite Em, Ew.
  destruct (negb (is_wrap s1 =? 0) && negb (is_mode s1 =? DICT)) eqn:GD; [apply ModelRel.srel_ret; split; [reflexivity| exact SQ]|].
  destruct (Z.eqb_spec (is_mode s1) DICT) as [ED|ND]; [rewrite (CKD ED)|].
  - destruct (negb (iadler32_upd iadler32_init dc =? is_check s1)); [apply ModelRel.srel_ret; split; [reflexivity| exact SQ]|].
    eapply srel_bind; [apply (SEQ_updatewindowD req g1 g2 (live_check s1) s1 s2); [exact SQ| unfold zlength; lia]|].
    intros [a|] [b|] Ho; try contradiction; apply ModelRel.srel_ret.
    + destruct Ho as (SQ' & Ema & Ewa). split; [reflexivity|]. cbn [fst]. unfold SEQ.
      (* SEQ respec: at DICT the live check is true on both sides *)
      replace (live_check (iset_havedict a 1)) with (live_check s1)
        by (unfold live_check; cbn [is_mode is_wrap is_flags iset_havedict]; rewrite Ema, Ewa, ED; reflexivity).
      apply SEQX_havedict. exact SQ'.
    + split; [reflexivity|]. cbn [fst]. apply SEQ_mode_MEM. exact SQ.
  - (* the guard: not DICT, so wrap = 0 *)
    assert (W0 : (is_wrap s1 =? 0) = true)
      by (cbn [negb] in GD; rewrite Bool.andb_true_r in GD; destruct (is_wrap s1 =? 0); [reflexivity| discriminate GD]).
    eapply srel_bind; [apply (SEQ_updatewindowD req g1 g2 (live_check s1) s1 s2); [exact SQ| unfold zlength; lia]|].
    intros [a|] [b|] Ho; try contradiction; apply ModelRel.srel_ret.
    + destruct Ho as (SQ' & Ema & Ewa). split; [reflexivity|]. cbn [fst]. unfold SEQ.
      (* SEQ respec: with wrap 0 the live check reads the mode only, the same on both sides *)
      replace (live_check (iset_havedict a 1)) with (live_check s1)
        by (unfold live_check; cbn [is_mode is_wrap is_flags iset_havedict]; rewrite Ema, Ewa, W0; cbn [negb];
            rewrite !andb_false_r; reflexivity).
      apply SEQX_havedict. exact SQ'.
    + split; [reflexivity|]. cbn [fst]. apply SEQ_mode_MEM. exact SQ.
Qed.
