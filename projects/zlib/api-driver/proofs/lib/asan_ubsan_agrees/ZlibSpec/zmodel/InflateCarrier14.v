(*                         (      's asks       ): the inflate carrier CAR over zlib 1.4's API rows of Api14, beside
   InflateCarrier (which keeps the 1.3.1 rows and does not load Api14, so its citers' cones are unchanged).
   - car_copy14: Api14.inflateCopy14_m. As InflateCarrier.car_copy, but on a granted window the copy's window is the
     source's first [whave] bytes over the new block's bytes (1.4's zmemcpy of [whave] bytes): car_copy_win14.
   - car_validate14: Api14.inflateValidate14_m = 1.3.1's inflateValidate, then reqwrap's bit 4; CAR does not read
     reqwrap, so it is InflateCarrier.car_validate through Api14.inflateValidate14_eq.
   - car_resetH / carw_resetH (      ,       's arm 15): the hooked 1.4 inflateReset keeps CAR given CARq and CARw
     (InflateCarReq), and keeps CARw.
   - car_sync14 / carw_sync14 (      ,       's arm 22): the same for 1.4's inflateSync (InflateSync.V14), whose
     full match runs the hooked reset; sync14_cases is its case form, free of any invariant. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inflate InflateApi2
  InflateInv InflateInvW InflateInvApi InflateLeave InflateSync InflateCarDef InflateCarReq InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
Local Open Scope Z_scope.

(** the 1.4 copy's window: [whave] bytes of the source over a fresh block of [2 ^ wbits] bytes *)
Lemma car_copy_win14 : forall s b wb g w0, CAR s -> is_window_blk s = Some w0 ->
  CAR (iset_window (iset_window_blk (iset_self_blk s b) (Some wb))
         (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))).
Proof.
  intros s b wb g w0 C EW.
  pose proof C as ((R & SI & B39 & _) & W & Wb & L). destruct R as (SR & (B & H) & WS).
  assert (Hwb : is_wbits s = 0 \/ 8 <= is_wbits s <= 23) by sr_get SR.
  cbn in WS. rewrite EW in WS. destruct WS as (WL & WZ).
  pose proof SI as (W1 & W2 & _).
  assert (BYs : forall j, 0 <= j < arr_len (is_window s) -> 0 <= arr_get (is_window s) j < 256)
    by (clear - SR; unfold SRNGq in SR; cbn in SR; decompose record SR; assumption).
  assert (AL : arr_len (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))
               = 2 ^ is_wbits s)
    by (rewrite arr_len_blit; unfold iarr_u8_of; rewrite arr_len_init; apply car_shl32; lia).
  assert (BY : forall i, 0 <= i < arr_len (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0
                                             (is_whave s)) ->
                 0 <= arr_get (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s)) i
                 < 256).
  { intros i Hi. rewrite arr_get_blit.
    destruct ((0 <=? i) && (i <? 0 + Z.max 0 (is_whave s))
              && arr_inb (iarr_u8_of g 0 (shl32 1 (is_wbits s))) i) eqn:K.
    - apply andb_true_iff in K as [K _]. apply andb_true_iff in K as [K1 K2].
      apply Z.leb_le in K1. apply Z.ltb_lt in K2.
      apply BYs. cbn in W1. destruct WZ as [WZ|WZ]; lia.
    - unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8. apply wrap8_range. }
  apply car_of; cbs.
  - change (iset_head (iset_window (iset_window_blk (iset_self_blk s b) (Some wb))
              (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))) 0)
      with (iset_window (iset_window_blk (iset_head (iset_self_blk s b) 0) (Some wb))
              (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))).
    apply SRNGq_wblk; [exact SR| exact BY| exact AL].
  - exact B.
  - exact H.
  - split; [exact AL| exact WZ].
  - apply (sinv_core (iset_head s 0)); [reflexivity| exact W1| exact W2| exact SI].
  - exact B39.
  - unfold WCL in *. cbs. intros H0. destruct (W H0) as (_ & _ & WN). rewrite EW in WN. discriminate WN.
  - exact Wb.
  - exact (proj1 L).
  - exact (proj2 L).
Qed.

Lemma car_copy14 : forall St (hooks : zhooks St) s st s' rc st',
  Api14.inflateCopy14_m hooks s st = MRet ((Some s', rc), st') -> CAR s -> CAR s'.
Proof.
  intros St hooks s st s' rc st' E C. unfold Api14.inflateCopy14_m in E.
  destruct (inflateStateCheck s); [unfold sret in E; discriminate E|].
  unfold sbind in E.
  destruct (zalloc hooks 1 SIZEOF_inflate_state st) as [[[[b g]|] st1]| | |]; cbn [mbind fst snd sbind] in E;
    try discriminate E.
  destruct (is_window_blk s) as [wb0|] eqn:EW.
  - unfold sbind in E.
    destruct (zalloc hooks (shl32 1 (is_wbits s)) 1 st1) as [[[[wb g2]|] st2]| | |]; cbn [mbind fst snd sbind] in E;
      try discriminate E.
    + unfold sret in E. injection E as <- _ _. exact (car_copy_win14 s b wb g2 wb0 C EW).
    + unfold sbind in E. destruct (zfree hooks b st2) as [[u st3]| | |]; cbn [mbind fst snd sbind sret] in E;
        discriminate E.
  - unfold sret in E. injection E as <- _ _. exact (car_self_blk s b C).
Qed.

Lemma car_validate14 : forall s check s' rc, Api14.inflateValidate14_m s check = (s', rc) -> CAR s -> CAR s'.
Proof.
  intros s check s' rc E C. rewrite Api14.inflateValidate14_eq in E.
  destruct (InflateApi2.inflateValidate_m s check) as [s1 rc1] eqn:E1.
  pose proof (car_validate s check s1 rc1 E1 C) as C1.
  cbv beta iota in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact C1|].
  destruct (_ && _); injection E as <- _; exact C1.
Qed.

(** ** zlib 1.4's hooked inflateReset (InflateSync.inflateResetH): wbits := reqbits (the window freed when they
    differ), wrap := reqwrap, then the pure reset.  CAR after it needs the requested pair's facts: CARq (ranges of
    the pair) and CARw's bound on reqwrap. *)
(* InflateCarrier.cbs in a hypothesis (cbs itself takes no `in`): the same projection / setter list *)
Ltac cbs_in H := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
  is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode
  is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was
  is_self_blk iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head
  iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset
  iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk
  is_reqwrap is_reqbits iset_reqwrap iset_reqbits] in H.

Lemma iset_wbits_eta : forall s, iset_wbits s (is_wbits s) = s.
Proof. intros []. reflexivity. Qed.

Lemma reset_reqwrap : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> is_reqwrap a = is_reqwrap t.
Proof.
  intros iv t z a b c E. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  destruct (inflateStateCheck t); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.

(*                   (the CARw package): the pure reset of a good state leaves flags = -1 (CARw's third conjunct) *)
Lemma reset_flags : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> inflateStateCheck t = false ->
  is_flags a = -1.
Proof.
  intros iv t z a b c E SC. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  rewrite SC in E. destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.

(*                   (       of         CARw's fourth conjunct, InflateCarReq.CARt = the table invariant): the pure
   reset of a good state makes both table pointers dynamic. reset_cart, and drain_tq / sync_pre_tq below, are LIGHT
   COPIES of spec/zmodel/InflateTabsCall's reset_td / drain_tq / sync_pre_tq over InflateCarReq's CARt / ctq: that
   text Requires this one, and stands on the kp frames, which this text's citers do not load *)
Lemma reset_cart : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> inflateStateCheck t = false -> CARt a.
Proof.
  intros iv t z a b c E SC. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  rewrite SC in E.
  destruct (iv_aux iv); injection E as <- _ _; (split; [reflexivity| intros _; split; reflexivity]).
Qed.

(** what the hooked reset does: nothing on a bad state; else the pure reset of the state with the pair moved in,
    the window freed when wbits differed *)
Lemma resetH_shape : forall iv St (hooks : zhooks St) s z st s' z' rc st',
  inflateResetH iv hooks s z st = MRet ((s', z', rc), st') ->
  (inflateStateCheck s = true /\ s' = s) \/
  (inflateStateCheck s = false /\ exists s1,
     (s1 = s \/ s1 = iset_window (iset_window_blk s None) (arr_make 0 0)) /\
     (is_window_blk s1 <> None -> is_wbits s = is_reqbits s) /\
     inflateReset iv (iset_wrap (iset_wbits s1 (is_reqbits s)) (is_reqwrap s)) z = (s', z', rc)).
Proof.
  intros iv St hooks s z st s' z' rc st' E. unfold inflateResetH, sbind, sret in E.
  destruct (inflateStateCheck s) eqn:SC; cbv beta iota zeta in E.
  - left. injection E as <- _ _ _. split; reflexivity.
  - right. split; [reflexivity|].
    destruct (negb (is_wbits s =? is_reqbits s)) eqn:NB; cbv beta iota zeta in E.
    + destruct (is_window_blk s) as [bk|] eqn:EB; cbv beta iota zeta in E.
      * destruct (zfree hooks bk st) as [[u st1]| | |] eqn:EZ; cbv beta iota zeta in E; try discriminate E.
        cbs_in E. injection E as E _.
        exists (iset_window (iset_window_blk s None) (arr_make 0 0)). split; [right; reflexivity|].
        split; [cbs; intros X; exfalso; apply X; reflexivity| exact E].
      * cbs_in E. injection E as E _.
        exists s. split; [left; reflexivity|]. split; [intros X; exfalso; apply X; exact EB| exact E].
    + apply Bool.negb_false_iff, Z.eqb_eq in NB. cbs_in E. injection E as E _.
      exists s. split; [left; reflexivity|]. split; [intros _; exact NB|].
      rewrite <- NB, iset_wbits_eta. exact E.
Qed.

Lemma carw_wrap_cases : forall w, 0 <= w < 8 -> (Z.land w 3 = 0 -> w = 0) ->
  w = 0 \/ w = 1 \/ w = 2 \/ w = 3 \/ w = 5 \/ w = 6 \/ w = 7.
Proof.
  intros w Hw Hl.
  assert (E : w = 0 \/ w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst w;
    first [lia | exfalso; specialize (Hl eq_refl); discriminate Hl].
Qed.

Lemma car_resetH_gen : forall iv St (hooks : zhooks St) s z st s' z' rc st', iv_aux iv = true ->
  inflateResetH iv hooks s z st = MRet ((s', z', rc), st') -> CAR s -> CARq s -> CARw s -> CAR s'.
Proof.
  intros iv St hooks s z st s' z' rc st' Haux E C (QB & QZ & Q15 & QL) (W8 & _).
  destruct (resetH_shape iv St hooks s z st s' z' rc st' E) as [(_ & ->)|(SC & s1 & Hs1 & Hkeep & ER)]; [exact C|].
  destruct (rpre_of_car s C) as ((_ & _ & RF0 & _) & WS & A & W & _).
  assert (WZ : is_wbits s = 0 -> is_window_blk s = None) by (intros H0; exact (proj2 (W H0))).
  pose proof (carw_wrap_cases (is_reqwrap s) W8 QL) as WC.
  assert (Hb : is_reqbits s = 0 \/ 8 <= is_reqbits s <= 15) by (unfold WBH in QB; lia).
  assert (SC1 : inflateStateCheck (iset_wrap (iset_wbits s1 (is_reqbits s)) (is_reqwrap s)) = false)
    by (destruct Hs1 as [->| ->]; exact SC).
  apply (car_reset_pre iv _ z s' z' rc Haux ER SC1).
  assert (R1 : RFLD0 s1) by (destruct Hs1 as [->| ->]; [exact RF0| exact (rfld0_free s RF0)]).
  assert (WS1 : WSH0 s1).
  { unfold WSH0 in *. destruct Hs1 as [->| ->]; [exact WS| cbs; rewrite arr_len_make; reflexivity]. }
  assert (Wq : is_wbits s1 = is_wbits s) by (destruct Hs1 as [->| ->]; reflexivity).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - unfold RFLD. cbs. split; [lia|]. split; [lia|]. split; [exact R1|].
    intros Hn. unfold WSH0 in WS1. destruct (is_window_blk s1) eqn:EB; [| exfalso; apply Hn; reflexivity].
    rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
  - unfold WSH0 in *. cbs. destruct (is_window_blk s1) eqn:EB; [| exact WS1].
    rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
  - destruct Hs1 as [->| ->]; cbs; exact A.
  - cbs. intros H0. split; [exact (QZ H0)|].
    destruct (is_window_blk s1) eqn:EB; [exfalso| reflexivity].
    assert (Hz : is_wbits s = 0) by (rewrite (Hkeep ltac:(discriminate)); exact H0).
    destruct Hs1 as [->| ->]; [rewrite (WZ Hz) in EB; discriminate EB| discriminate EB].
  - cbs. lia.
  - unfold WLOW. cbs. exact QL.
  - unfold LXWR. cbs. lia.
Qed.

Lemma carw_resetH_gen : forall iv St (hooks : zhooks St) s z st s' z' rc st',
  inflateResetH iv hooks s z st = MRet ((s', z', rc), st') -> CARw s -> CARw s'.
Proof.
  intros iv St hooks s z st s' z' rc st' E CW.
  destruct (resetH_shape iv St hooks s z st s' z' rc st' E) as [(_ & ->)|(SC & s1 & Hs1 & Hkeep & ER)]; [exact CW|].
  destruct CW as (W8 & _).
  pose proof (reset_reqwrap iv _ _ _ _ _ ER) as Eq. pose proof (reset_wrap iv _ _ _ _ _ ER) as Ew.
  cbs_in Eq. cbs_in Ew.
  assert (Eq' : is_reqwrap s' = is_reqwrap s) by (rewrite Eq; destruct Hs1 as [->| ->]; reflexivity).
  assert (SC1 : inflateStateCheck (iset_wrap (iset_wbits s1 (is_reqbits s)) (is_reqwrap s)) = false)
    by (destruct Hs1 as [->| ->]; exact SC).
  split; [rewrite Eq'; exact W8|]. split; [right; rewrite Ew, Eq'; reflexivity|].
  (* the third conjunct: the reset leaves flags = -1; the fourth: it makes both table pointers dynamic *)
  split; [intros _; exact (reset_flags iv _ _ _ _ _ ER SC1)| exact (reset_cart iv _ _ _ _ _ ER SC1)].
Qed.

(** the driver's OP_INF_RESET (InflateSync.inflateResetH_m = the hooked reset at the reference variant) *)
Lemma car_resetH : forall St (hooks : zhooks St) s z st s' z' rc st',
  inflateResetH_m hooks s z st = MRet ((s', z', rc), st') -> CAR s -> CARq s -> CARw s -> CAR s'.
Proof. intros St hooks s z st s' z' rc st' E. exact (car_resetH_gen ivar_ref St hooks s z st s' z' rc st' eq_refl E). Qed.

Lemma carw_resetH : forall St (hooks : zhooks St) s z st s' z' rc st',
  inflateResetH_m hooks s z st = MRet ((s', z', rc), st') -> CARw s -> CARw s'.
Proof. intros St hooks s z st s' z' rc st' E. exact (carw_resetH_gen ivar_ref St hooks s z st s' z' rc st' E). Qed.

(** ** zlib 1.4's inflateSync (InflateSync.V14.inflateSync_m;       's arm 22).  Its first half is 1.3.1's
    (V14.sync_enter = InflateCarrier.sync_pre, the two texts' search / drain Fixpoints being equal); a full match then
    runs the HOOKED reset (wrap := reqwrap, wbits := reqbits), and only after it puts the old flags back, masks the
    restored wrap (flags = -1 -> 0, else bit 2 cleared) and makes a never-seen window size 15.  So CAR after it needs
    CARq and CARw, as the hooked reset does; the gzip case (old flags a header's value) is where CARw's
    [land wrap 3 = land reqwrap 3] is used: the restored wrap keeps bit 1. *)
Lemma v14_loop_eq : forall buf got next, V14.syncsearch_loop buf got next = syncsearch_loop buf got next.
Proof.
  induction buf as [|b rest IH]; intros got next; cbn [V14.syncsearch_loop syncsearch_loop]; [reflexivity|].
  cbv zeta. destruct (got <? 4); [apply IH| reflexivity].
Qed.

Lemma v14_drain_eq : forall f s acc, V14.sync_drain f s acc = sync_drain f s acc.
Proof.
  induction f as [|f IH]; intros s acc; cbn [V14.sync_drain sync_drain]; [reflexivity|].
  cbv zeta. destruct (8 <=? is_bits s); [apply IH| reflexivity].
Qed.

Lemma v14_enter_eq : forall s, V14.sync_enter s = sync_pre s.
Proof.
  intros s. unfold V14.sync_enter, sync_pre. destruct (negb (is_mode s =? SYNC)); [| reflexivity].
  cbv zeta. rewrite v14_drain_eq.
  match goal with |- context [sync_drain ?f ?t []] => destruct (sync_drain f t []) as [d buf] end.
  unfold V14.syncsearch, syncsearch. rewrite v14_loop_eq. reflexivity.
Qed.

(* the search's first half writes mode, hold, bits and have only: the requested pair and wrap stay *)
Lemma drain_srq : forall f t acc,
  is_reqwrap (fst (sync_drain f t acc)) = is_reqwrap t /\ is_reqbits (fst (sync_drain f t acc)) = is_reqbits t
  /\ is_wrap (fst (sync_drain f t acc)) = is_wrap t.
Proof.
  induction f as [|f IH]; intros t acc; cbn [sync_drain].
  - refine (conj _ (conj _ _)); reflexivity.
  - destruct (8 <=? is_bits t); [| refine (conj _ (conj _ _)); reflexivity].
    cbv zeta.
    match goal with |- context [sync_drain f ?t1 ?a1] => destruct (IH t1 a1) as (A & B & C) end.
    refine (conj _ (conj _ _)); [exact A| exact B| exact C].
Qed.

Lemma sync_pre_srq : forall s,
  is_reqwrap (sync_pre s) = is_reqwrap s /\ is_reqbits (sync_pre s) = is_reqbits s
  /\ is_wrap (sync_pre s) = is_wrap s.
Proof.
  intros s. unfold sync_pre. destruct (negb (is_mode s =? SYNC)); [| refine (conj _ (conj _ _)); reflexivity].
  cbv zeta.
  match goal with |- context [sync_drain ?f ?t []] =>
    pose proof (drain_srq f t []) as (A & B & C); destruct (sync_drain f t []) as [d buf] eqn:ED end.
  rewrite ?ED in A, B, C. cbn [fst] in A, B, C.
  match goal with |- context [syncsearch ?h buf] => destruct (syncsearch h buf) as [g1 n1] end.
  refine (conj _ (conj _ _)); [exact A| exact B| exact C].
Qed.

(*                   (the CARw package): the search's first half does not write flags either *)
Lemma drain_flags : forall f t acc, is_flags (fst (sync_drain f t acc)) = is_flags t.
Proof.
  induction f as [|f IH]; intros t acc; cbn [sync_drain]; [reflexivity|].
  destruct (8 <=? is_bits t); [| reflexivity].
  cbv zeta.
  match goal with |- context [sync_drain f ?t1 ?a1] => rewrite (IH t1 a1) end. reflexivity.
Qed.
Lemma sync_pre_flags : forall s, is_flags (sync_pre s) = is_flags s.
Proof.
  intros s. unfold sync_pre. destruct (negb (is_mode s =? SYNC)); [| reflexivity].
  cbv zeta.
  match goal with |- context [sync_drain ?f ?t []] =>
    pose proof (drain_flags f t []) as A; destruct (sync_drain f t []) as [d buf] eqn:ED end.
  rewrite ?ED in A. cbn [fst] in A.
  match goal with |- context [syncsearch ?h buf] => destruct (syncsearch h buf) as [g1 n1] end.
  exact A.
Qed.

(*                   (CARw's fourth conjunct): the search's first half sets mode SYNC and writes hold, bits and have:
   the two table pointers stay (light copies, see reset_cart) *)
Lemma drain_tq : forall f t acc, ctq t (fst (sync_drain f t acc)).
Proof.
  induction f as [|f IH]; intros t acc; cbn [sync_drain]; [apply ctq_refl|].
  destruct (8 <=? is_bits t); [| apply ctq_refl].
  cbv zeta.
  match goal with |- context [sync_drain f ?t1 ?a1] => refine (ctq_trans _ _ _ _ (IH t1 a1)) end. ctq_c.
Qed.
Lemma sync_pre_tq : forall s, ctq s (sync_pre s).
Proof.
  intros s. unfold sync_pre. destruct (negb (is_mode s =? SYNC)); [| apply ctq_refl].
  cbv zeta.
  match goal with |- context [sync_drain ?f ?t []] =>
    pose proof (drain_tq f t []) as A; destruct (sync_drain f t []) as [d buf] eqn:ED end.
  rewrite ?ED in A. cbn [fst] in A.
  match goal with |- context [syncsearch ?h buf] => destruct (syncsearch h buf) as [g1 n1] end.
  refine (ctq_trans _ _ _ _ (ctq_trans _ _ _ A _)); ctq_c.
Qed.

Lemma reset_wblk : forall iv t z a b c, inflateReset iv t z = (a, b, c) -> is_window_blk a = is_window_blk t.
Proof.
  intros iv t z a b c E. unfold inflateReset, inflateResetKeep, auxp in E. cbv zeta in E.
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t) in E.
  destruct (inflateStateCheck t); [injection E as <- _ _; reflexivity|].
  destruct (iv_aux iv); injection E as <- _ _; reflexivity.
Qed.

(* the pure reset's state does not read wrap or wbits: setting them before or after is the same state *)
Lemma reset_ww : forall iv t z b w,
  fst (fst (inflateReset iv (iset_wrap (iset_wbits t b) w) z))
  = iset_wrap (iset_wbits (fst (fst (inflateReset iv t z))) b) w.
Proof.
  intros iv t z b w. unfold inflateReset, inflateResetKeep, auxp. cbv zeta.
  change (inflateStateCheck (iset_wrap (iset_wbits t b) w)) with (inflateStateCheck t).
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize (iset_wrap (iset_wbits t b) w) 0) 0) 0))
    with (inflateStateCheck t).
  change (inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (inflateStateCheck t).
  destruct (inflateStateCheck t); [reflexivity|].
  destruct (iv_aux iv); reflexivity.
Qed.

(* the state the hooked reset hands to the pure reset (resetH_shape's) meets the pure reset's premise *)
Lemma rpre_resetH : forall s s1, CAR s -> CARq s -> CARw s ->
  (s1 = s \/ s1 = iset_window (iset_window_blk s None) (arr_make 0 0)) ->
  (is_window_blk s1 <> None -> is_wbits s = is_reqbits s) ->
  RPRE (iset_wrap (iset_wbits s1 (is_reqbits s)) (is_reqwrap s)).
Proof.
  intros s s1 C (QB & QZ & Q15 & QL) (W8 & _) Hs1 Hkeep.
  destruct (rpre_of_car s C) as ((_ & _ & RF0 & _) & WS & A & W & _).
  assert (WZ : is_wbits s = 0 -> is_window_blk s = None) by (intros H0; exact (proj2 (W H0))).
  pose proof (carw_wrap_cases (is_reqwrap s) W8 QL) as WC.
  assert (Hb : is_reqbits s = 0 \/ 8 <= is_reqbits s <= 15) by (unfold WBH in QB; lia).
  assert (R1 : RFLD0 s1) by (destruct Hs1 as [->| ->]; [exact RF0| exact (rfld0_free s RF0)]).
  assert (WS1 : WSH0 s1).
  { unfold WSH0 in *. destruct Hs1 as [->| ->]; [exact WS| cbs; rewrite arr_len_make; reflexivity]. }
  assert (Wq : is_wbits s1 = is_wbits s) by (destruct Hs1 as [->| ->]; reflexivity).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - unfold RFLD. cbs. split; [lia|]. split; [lia|]. split; [exact R1|].
    intros Hn. unfold WSH0 in WS1. destruct (is_window_blk s1) eqn:EB; [| exfalso; apply Hn; reflexivity].
    rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
  - unfold WSH0 in *. cbs. destruct (is_window_blk s1) eqn:EB; [| exact WS1].
    rewrite WS1, Wq, (Hkeep ltac:(discriminate)). reflexivity.
  - destruct Hs1 as [->| ->]; cbs; exact A.
  - cbs. intros H0. split; [exact (QZ H0)|].
    destruct (is_window_blk s1) eqn:EB; [exfalso| reflexivity].
    assert (Hz : is_wbits s = 0) by (rewrite (Hkeep ltac:(discriminate)); exact H0).
    destruct Hs1 as [->| ->]; [rewrite (WZ Hz) in EB; discriminate EB| discriminate EB].
  - cbs. lia.
  - unfold WLOW. cbs. exact QL.
  - unfold LXWR. cbs. lia.
Qed.

(** what 1.4's inflateSync returns, by cases, with no invariant: the state untouched (bad state, or nothing to
    search); the searched state (no full match); or, after a full match, the hooked reset's state [s3] with the old
    flags, the masked wrap [w], and wbits 15 when the reset left 0 (the window freed if there was one), in TYPE *)
Lemma sync14_cases : forall iv St (hooks : zhooks St) s zc st s' r st',
  V14.inflateSync_m iv hooks s zc st = MRet ((s', r), st') ->
  s' = s \/
  (inflateStateCheck s = false /\
   exists g, g = fst (syncsearch (is_have (sync_pre s)) (zc_input zc)) /\
     (s' = iset_have (sync_pre s) g \/
      exists z2 s3 z3 rc3 st3 w X,
        inflateResetH iv hooks (iset_have (sync_pre s) g) z2 st = MRet ((s3, z3, rc3), st3) /\
        ((is_flags (sync_pre s) = -1 /\ w = 0) \/
         (is_flags (sync_pre s) <> -1 /\ w = Z.land (is_wrap s3) (Z.lnot 4))) /\
        ((is_wbits s3 <> 0 /\ X = iset_wrap (iset_flags s3 (is_flags (sync_pre s))) w) \/
         (is_wbits s3 = 0 /\ is_window_blk s3 = None /\
          X = iset_wbits (iset_wrap (iset_flags s3 (is_flags (sync_pre s))) w) 15) \/
         (is_wbits s3 = 0 /\ is_window_blk s3 <> None /\
          X = iset_wbits (iset_window (iset_window_blk (iset_wrap (iset_flags s3 (is_flags (sync_pre s))) w) None)
                            (arr_make 0 0)) 15)) /\
        s' = iset_mode X TYPE)).
Proof.
  intros iv St hooks s zc st s' r st' E. unfold V14.inflateSync_m in E. cbv zeta in E.
  destruct (inflateStateCheck s) eqn:SC;
    [left; unfold sret in E; cbv beta iota in E; injection E as <- _ _; reflexivity|].
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits s) 8);
    [left; unfold sret in E; cbv beta iota in E; injection E as <- _ _; reflexivity|].
  cbv beta iota in E.
  right. split; [reflexivity|].
  rewrite v14_enter_eq in E. unfold V14.syncsearch in E. rewrite v14_loop_eq in E.
  eexists. split; [reflexivity|]. unfold syncsearch.
  match type of E with context [syncsearch_loop ?a ?b ?c] => destruct (syncsearch_loop a b c) as [g len] end.
  cbn [fst]. cbv beta iota zeta in E.
  match type of E with context [negb ?c] => destruct (negb c) end;
    [left; unfold sret in E; cbv beta iota in E; injection E as <- _ _; reflexivity|].
  cbv beta iota in E. right. unfold sbind in E.
  match type of E with context [inflateResetH iv hooks ?a ?b st] =>
    destruct (inflateResetH iv hooks a b st) as [[[[s3 z3] rc3] st3]| | |] eqn:ER end;
    cbn [mbind fst snd] in E; try discriminate E.
  cbs_in E.
  match type of E with context [if ?c =? -1 then _ else _] => destruct (Z.eqb_spec c (-1)) as [EF|EF] end;
    cbv beta iota in E; cbs_in E;
    (match type of E with context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) as [Z0|Z0] end);
    cbv beta iota in E.
  - (* flags = -1, wbits 0 *)
    destruct (is_window_blk s3) as [bk|] eqn:EB; cbv beta iota in E.
    + match type of E with context [zfree hooks bk ?x] =>
        destruct (zfree hooks bk x) as [[u st4]| | |] eqn:EZ end; cbn [mbind fst snd] in E; try discriminate E.
      unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
      eexists. exists s3, z3, rc3, st3. eexists. eexists.
      refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
      2: { right; right. split; [exact Z0|]. split; [rewrite EB; discriminate| reflexivity]. }
      left. split; [exact EF| reflexivity].
    + unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
      eexists. exists s3, z3, rc3, st3. eexists. eexists.
      refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
      2: { right; left. split; [exact Z0|]. split; [exact EB| reflexivity]. }
      left. split; [exact EF| reflexivity].
  - (* flags = -1, wbits <> 0 *)
    unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
    eexists. exists s3, z3, rc3, st3. eexists. eexists.
    refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
    2: { left. split; [exact Z0| reflexivity]. }
    left. split; [exact EF| reflexivity].
  - (* flags <> -1, wbits 0 *)
    destruct (is_window_blk s3) as [bk|] eqn:EB; cbv beta iota in E.
    + match type of E with context [zfree hooks bk ?x] =>
        destruct (zfree hooks bk x) as [[u st4]| | |] eqn:EZ end; cbn [mbind fst snd] in E; try discriminate E.
      unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
      eexists. exists s3, z3, rc3, st3. eexists. eexists.
      refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
      2: { right; right. split; [exact Z0|]. split; [rewrite EB; discriminate| reflexivity]. }
      right. split; [exact EF| reflexivity].
    + unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
      eexists. exists s3, z3, rc3, st3. eexists. eexists.
      refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
      2: { right; left. split; [exact Z0|]. split; [exact EB| reflexivity]. }
      right. split; [exact EF| reflexivity].
  - (* flags <> -1, wbits <> 0 *)
    unfold sret in E. cbn [mbind fst snd] in E. injection E as <- _ _.
    eexists. exists s3, z3, rc3, st3. eexists. eexists.
    refine (conj ER (conj _ (conj _ _))); [ | | reflexivity].
    2: { left. split; [exact Z0| reflexivity]. }
    right. split; [exact EF| reflexivity].
Qed.

Lemma car_sync14_gen : forall iv St (hooks : zhooks St) s zc st s' r st', iv_aux iv = true ->
  V14.inflateSync_m iv hooks s zc st = MRet ((s', r), st') -> CAR s -> CARq s -> CARw s -> CAR s'.
Proof.
  intros iv St hooks s zc st s' r st' Haux E C CQ CW.
  destruct (sync14_cases iv St hooks s zc st s' r st' E) as [->|(SC & g & Eg & K)]; [exact C|].
  destruct (car_sync_pre s C) as [C1 M1].
  destruct (sync_pre_srq s) as (Q1 & Q2 & Q3). pose proof (sync_pre_flags s) as Q4.
  pose proof (sync_pre_tq s) as Q5.
  assert (SC1 : inflateStateCheck (sync_pre s) = false) by (unfold inflateStateCheck; rewrite M1; reflexivity).
  set (S1 := sync_pre s) in *. clearbody S1.
  assert (Hh1 : 0 <= is_have S1 < 2 ^ 32).
  { destruct C1 as ((R & _) & _). destruct R as (SR & _). unfold SRNGq in SR. cbn in SR. tauto. }
  assert (Hf : - 2 ^ 31 <= is_flags S1 < 2 ^ 31).
  { destruct C1 as ((R & _) & _). destruct R as (SR & _). unfold SRNGq in SR. cbn in SR. tauto. }
  assert (G : 0 <= g <= Z.max (is_have S1) 4)
    by (rewrite Eg; unfold syncsearch; apply syncsearch_loop_got; lia).
  pose proof (car_have_sync S1 g C1 M1 ltac:(lia)) as C2.
  destruct K as [->|(z2 & s3 & z3 & rc3 & st3 & w & X & ER & HWf & HX & ->)]; [exact C2|].
  pose proof C1 as (_ & _ & _ & _ & (_ & _ & Hf1' & _)).
  assert (CQ2 : CARq (iset_have S1 g)).
  { destruct CQ as (A1 & A2 & A3 & A4). unfold CARq. cbs. rewrite Q1, Q2. exact (conj A1 (conj A2 (conj A3 A4))). }
  assert (CW2 : CARw (iset_have S1 g)).
  { destruct CW as (A1 & A2 & A3 & A4). unfold CARw. cbs. rewrite Q1, Q3, Q4.
    refine (conj A1 (conj A2 (conj A3 (cart_ctq _ _ (ctq_trans _ _ _ Q5 _) A4)))). ctq_c. }
  assert (SC2 : inflateStateCheck (iset_have S1 g) = false) by exact SC1.
  assert (EW2 : is_wrap (iset_have S1 g) = is_wrap S1) by reflexivity.
  set (S2 := iset_have S1 g) in *. clearbody S2.
  destruct (resetH_shape iv St hooks S2 z2 st s3 z3 rc3 st3 ER) as [(SCt & _)|(_ & s1 & Hs1 & Hkeep & ERp)];
    [rewrite SC2 in SCt; discriminate SCt|].
  pose proof (rpre_resetH S2 s1 C2 CQ2 CW2 Hs1 Hkeep) as RP.
  assert (SCP : inflateStateCheck (iset_wrap (iset_wbits s1 (is_reqbits S2)) (is_reqwrap S2)) = false)
    by (destruct Hs1 as [->| ->]; exact SC2).
  set (P := iset_wrap (iset_wbits s1 (is_reqbits S2)) (is_reqwrap S2)) in *.
  assert (EPb : is_wbits P = is_reqbits S2) by reflexivity.
  assert (EPw : is_wrap P = is_reqwrap S2) by reflexivity.
  clearbody P.
  pose proof (reset_wbits iv _ _ _ _ _ ERp) as Ewb.
  pose proof (reset_wrap iv _ _ _ _ _ ERp) as Ewr.
  pose proof (reset_wblk iv _ _ _ _ _ ERp) as Ewk.
  destruct CQ2 as (QB & QZ & Q15 & QL). destruct CW2 as (W8 & WR & _). rewrite EW2 in WR.
  pose proof (carw_wrap_cases (is_reqwrap S2) W8 QL) as WC.
  assert (Hb : is_reqbits S2 = 0 \/ 8 <= is_reqbits S2 <= 15) by (unfold WBH in QB; lia).
  (* the masked wrap, by value *)
  assert (Hwv : (is_flags S1 = -1 /\ w = 0) \/
                (is_flags S1 <> -1 /\
                 (w = 0 /\ is_reqwrap S2 = 0 \/ w = 1 /\ (is_reqwrap S2 = 1 \/ is_reqwrap S2 = 5)
                  \/ w = 2 /\ (is_reqwrap S2 = 2 \/ is_reqwrap S2 = 6)
                  \/ w = 3 /\ (is_reqwrap S2 = 3 \/ is_reqwrap S2 = 7)))).
  { destruct HWf as [HF|(HF & Ew)]; [left; exact HF| right; split; [exact HF|]].
    rewrite Ew, Ewr, EPw. clear - WC.
    destruct WC as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E;
      match goal with |- context [Z.land ?a (Z.lnot ?c)] =>
        let v := eval vm_compute in (Z.land a (Z.lnot c)) in change (Z.land a (Z.lnot c)) with v end; lia. }
  assert (Hw03 : w = 0 \/ w = 1 \/ w = 2 \/ w = 3) by (clear - Hwv; lia).
  assert (Hw : 0 <= w < 16) by (clear - Hw03; lia).
  assert (Hlow : Z.land w 3 = 0 -> w = 0).
  { clear - Hw03. destruct Hw03 as [E|[E|[E|E]]]; subst w; intros X0;
      first [reflexivity | exfalso; cbv in X0; discriminate X0]. }
  assert (Hfx : is_flags S1 = 0 \/ (is_flags S1 = -1 /\ w = 0)
                \/ ((w = 2 \/ w = 3 \/ w = 6 \/ w = 7) /\ - 2 ^ 31 <= is_flags S1 < 2 ^ 31)).
  { destruct Hwv as [HF|(HF & Hc)]; [right; left; exact HF|].
    destruct Hf1' as [H0|[(H0 & _)|[(H0 & _)|(Hg & Hr)]]];
      [left; exact H0| exfalso; exact (HF H0)| exfalso; exact (HF H0)|].
    right; right. split; [| exact Hr]. clear - WR Hg WC Hc.
    destruct WR as [WR|WR]; [exfalso; lia|].
    destruct Hg as [G1|[G1|[G1|G1]]]; rewrite G1 in WR;
      destruct WC as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite E in WR, Hc; cbv in WR;
      first [discriminate WR | lia]. }
  assert (HP0 : is_wbits s3 = 0 -> is_window_blk s3 = None).
  { intros H0. rewrite Ewk. pose proof RP as (_ & _ & _ & W0 & _). apply W0. rewrite <- Ewb. exact H0. }
  destruct HX as [(ZN & ->)|[(Z0 & WN & ->)|(Z0 & WN & _)]]; [| | exfalso; exact (WN (HP0 Z0))].
  - (* the reset left a window size: X = the reset state with the old flags and the masked wrap *)
    assert (HbP : 8 <= is_wbits P <= 15) by (clear - EPb Hb Ewb ZN; lia).
    pose proof (reset_ww iv P z2 (is_wbits P) w) as EC.
    rewrite (iset_wbits_eta P) in EC. rewrite ERp in EC. cbn [fst] in EC.
    rewrite <- Ewb, (iset_wbits_eta s3) in EC.
    destruct (inflateReset iv (iset_wrap P w) z2) as [[t zt] rct] eqn:ERt.
    rewrite ?ERt in EC. cbn [fst] in EC. subst t.
    assert (RPt : RPRE (iset_wrap P w)).
    { apply rpre_wrap; [exact RP| exact Hw| intros H0; exfalso; clear - H0 HbP; lia| exact Hlow|].
      unfold LXWR. cbs. clear - Hw03 HbP. lia. }
    pose proof (car_reset_pre iv _ z2 _ zt rct Haux ERt SCP RPt) as C4.
    apply (car_type (iset_wrap s3 w) (is_flags S1)); [exact C4| exact Hf| cbs; exact ZN|].
    pose proof C4 as (_ & _ & _ & _ & (Hw4 & _ & _ & Hd4 & _)).
    apply (lxsw_type (iset_wrap s3 w) (is_flags S1));
      [exact Hd4| cbs; clear - Ewb HbP; lia| exact Hw4| exact Hfx].
  - (* the reset left wbits 0 (no window): wbits becomes 15 *)
    assert (WNP : is_window_blk P = None) by (rewrite <- Ewk; exact WN).
    pose proof (reset_ww iv P z2 15 w) as EC. rewrite ERp in EC. cbn [fst] in EC.
    destruct (inflateReset iv (iset_wrap (iset_wbits P 15) w) z2) as [[t zt] rct] eqn:ERt.
    rewrite ?ERt in EC. cbn [fst] in EC. subst t.
    assert (RPt : RPRE (iset_wrap (iset_wbits P 15) w)).
    { apply rpre_wrap; [exact (rpre_wbits15 P RP WNP)| exact Hw| cbs; intros X0; discriminate X0| exact Hlow|].
      unfold LXWR. cbs. clear - Hw03. lia. }
    pose proof (car_reset_pre iv _ z2 _ zt rct Haux ERt SCP RPt) as C4.
    apply (car_type (iset_wrap (iset_wbits s3 15) w) (is_flags S1)); [exact C4| exact Hf| cbs; discriminate|].
    pose proof C4 as (_ & _ & _ & _ & (Hw4 & _ & _ & Hd4 & _)).
    apply (lxsw_type (iset_wrap (iset_wbits s3 15) w) (is_flags S1));
      [exact Hd4| cbs; clear_all; lia| exact Hw4| exact Hfx].
Qed.

(*                   (the CARw package): the third conjunct after a full match. The old flags come back; with
   flags <> -1 the entry wrap's low two bits are not 0 (the conjunct at s), they are reqwrap's (the tie), and the
   restored wrap `reqwrap & ~4` keeps them (a refused reset leaves the entry wrap, masked the same way) *)
Lemma carw_sync14_gen : forall iv St (hooks : zhooks St) s zc st s' r st',
  V14.inflateSync_m iv hooks s zc st = MRet ((s', r), st') -> CARw s -> CARw s'.
Proof.
  intros iv St hooks s zc st s' r st' E CW.
  destruct (sync14_cases iv St hooks s zc st s' r st' E) as [->|(SC & g & Eg & K)]; [exact CW|].
  destruct (sync_pre_srq s) as (Q1 & _ & Q3). pose proof (sync_pre_flags s) as Q4.
  pose proof (sync_pre_tq s) as Q5.
  assert (CW2 : CARw (iset_have (sync_pre s) g)).
  { destruct CW as (A1 & A2 & A3 & A4). unfold CARw. cbs. rewrite Q1, Q3, Q4.
    refine (conj A1 (conj A2 (conj A3 (cart_ctq _ _ (ctq_trans _ _ _ Q5 _) A4)))). ctq_c. }
  destruct K as [->|(z2 & s3 & z3 & rc3 & st3 & w & X & ER & HWf & HX & ->)]; [exact CW2|].
  pose proof (carw_resetH_gen iv St hooks _ z2 st s3 z3 rc3 st3 ER CW2) as (W8 & WR & _ & T3).
  assert (CWt : CARw (iset_wrap (iset_flags s3 (is_flags (sync_pre s))) w)).
  { unfold CARw. cbs. split; [exact W8|]. split; [| split; [| exact T3]].
    - destruct HWf as [(_ & ->)|(_ & ->)]; [left; reflexivity|].
      destruct WR as [WR|WR]; [left; rewrite WR; reflexivity| right].
      rewrite <- WR, <- Z.land_assoc. reflexivity.
    - intros Wz. destruct HWf as [(HF & _)|(HF & Ew)]; [exact HF| exfalso].
      destruct CW as (R8 & A2 & A3 & _).
      assert (N3 : Z.land (is_wrap s) 3 <> 0) by (intros X0; apply HF; rewrite Q4; exact (A3 X0)).
      apply N3.
      destruct (resetH_shape iv St hooks _ z2 st s3 z3 rc3 st3 ER) as [(_ & E3)|(_ & s1 & Hs1 & Hkeep & ERp)].
      + (* the reset refused: s3 is the state it was given, with the entry wrap *)
        rewrite E3 in Ew. cbs_in Ew. rewrite Q3 in Ew.
        replace (Z.land (is_wrap s) 3) with (Z.land (Z.land (is_wrap s) (Z.lnot 4)) 3)
          by (rewrite <- Z.land_assoc; reflexivity).
        rewrite <- Ew. exact Wz.
      + pose proof (reset_wrap iv _ _ _ _ _ ERp) as Ewr. cbs_in Ewr. rewrite Ewr, Q1 in Ew.
        destruct A2 as [A2|A2]; [exfalso; apply N3; rewrite A2; reflexivity|].
        rewrite A2.
        replace (Z.land (is_reqwrap s) 3) with (Z.land (Z.land (is_reqwrap s) (Z.lnot 4)) 3)
          by (rewrite <- Z.land_assoc; reflexivity).
        rewrite <- Ew. exact Wz. }
  (* the tail writes wbits, the window and mode TYPE: the first three conjuncts read none of them; the fourth reads
     the mode, and TYPE is not CODELENS *)
  destruct CWt as (B1 & B2 & B3 & B4).
  destruct HX as [(_ & ->)|[(_ & _ & ->)|(_ & _ & ->)]];
    (refine (conj B1 (conj B2 (conj B3 (cart_ctq _ _ _ B4)))); ctq_c).
Qed.

(** the driver's OP_INF_SYNC (V14.inflateSync_m at ivar_16, the driver's variant) *)
Lemma car_sync14 : forall St (hooks : zhooks St) s zc st s' r st',
  V14.inflateSync_m ivar_16 hooks s zc st = MRet ((s', r), st') -> CAR s -> CARq s -> CARw s -> CAR s'.
Proof. intros St hooks s zc st s' r st' E. exact (car_sync14_gen ivar_16 St hooks s zc st s' r st' eq_refl E). Qed.

Lemma carw_sync14 : forall St (hooks : zhooks St) s zc st s' r st',
  V14.inflateSync_m ivar_16 hooks s zc st = MRet ((s', r), st') -> CARw s -> CARw s'.
Proof. intros St hooks s zc st s' r st' E. exact (carw_sync14_gen ivar_16 St hooks s zc st s' r st' E). Qed.
