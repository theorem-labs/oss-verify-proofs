(*        (Part D, the inflate DU lift at hp <> 0,           ; M1's wrapper): the model's header loop on a CAR state ist
   with a header (head id <> 0), against J6U's padded header loop from the head-erased twin with the head put back at
   hp <> 0 (ICall6h's hd'). From SEQ ist sT and F1's NAME / COMMENT length clause: the same stop, the same header
   record, and the exit states related up to the head (InflateIeqH.I_hloop on the padded records, the model's padding
   removed by InflateHPad.inf_loop_h_pad). F1's clause through one dispatch step is a named premise until pc-inflate
   lands SEQ_HLEN. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvW InflateInvC InflateInvCall InflateInvApi
  GzHeader InflateHead InflateIeq InflateIeqApi InflateIeqH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflatePHead InflatePad InfcCall InflateHPad
  InflateHmBridge.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** F1 through one step of InflateArms.dispatch, at every carrier frame (InflateIeqH.HLoop's IDISPC_HL) *)
Definition IDISP_HL (iv : ivariant) (flush : Z) : Prop :=
  forall NI NO WN TOT0 s1 s2 c d r, pinvc NI NO WN TOT0 (mkW s1 c r) -> SEQX (chk_guard s1 r) s1 s2 -> hlenq s1 s2 ->
    hlenq (w_s (InflateHmBridge.rstate (dispatch iv flush (mkW s1 c r))))
          (w_s (InflateHmBridge.rstate (dispatch iv flush (mkW s2 (cdt c d) r)))).

Lemma ih_entry : forall s, is_head (s_entryM s) = is_head s.
Proof. intros s. unfold s_entryM. destruct (_ =? TYPE); destruct s; reflexivity. Qed.
Lemma entry_head : forall s h, s_entryM (iset_head s h) = iset_head (s_entryM s) h.
Proof. exact InflatePHead.sent_head. Qed.
Lemma W1M_head : forall s c h, W1M (iset_head s h) c = InflatePHead.whd (W1M s c) h.
Proof. intros [] c h. unfold W1M, s_entryM, InflatePHead.whd. cbn. destruct (_ =? TYPE); reflexivity. Qed.
Lemma whd_wpad : forall w h, InflatePHead.whd (wpad w) h = wpad (InflatePHead.whd w h).
Proof. intros [s c r] h. reflexivity. Qed.

Lemma hlenq_entry : forall s1 s2, hlenq s1 s2 -> is_mode s2 = is_mode s1 -> hlenq (s_entryM s1) (s_entryM s2).
Proof.
  intros s1 s2 H EM. unfold hlenq, s_entryM in *. rewrite EM.
  destruct (is_mode s1 =? TYPE) eqn:E; [| exact H].
  apply Z.eqb_eq in E. destruct s1, s2. cbn in *. subst. intros X. exfalso. unfold hlenM in X. cbv in X. discriminate X.
Qed.

(** the two padded call entries, the second at a head with the first's zero test *)
Lemma WEQh_W1M : forall s1 s2 c h, SEQ s1 s2 -> hlenq s1 s2 -> (h =? 0) = (is_head s1 =? 0) ->
  WEQh (wpad (W1M s1 c)) (wpad (W1M (iset_head s2 h) c)).
Proof.
  intros s1 s2 c h SQ HL HZ.
  assert (EH : is_head s2 = is_head s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  assert (EM : is_mode s2 = is_mode s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  assert (Eho : is_hold s2 = is_hold s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  assert (Ebi : is_bits s2 = is_bits s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
  unfold WEQh. rewrite !InflatePad.wpad_eq. cbn [w_s w_c w_r]. unfold W1M. cbn [w_s w_c w_r].
  split; [destruct (InflatePad.padc c); reflexivity|].
  split.
  { rewrite !(proj1 (s_entryM_fields _)), !(proj1 (proj2 (s_entryM_fields _))).
    change (is_hold (iset_head s2 h)) with (is_hold s2). change (is_bits (iset_head s2 h)) with (is_bits s2).
    rewrite Eho, Ebi. reflexivity. }
  unfold SEQXh. rewrite !ih_entry, ih_is_head. split; [| split; [| exact HZ]].
  - rewrite entry_head, ih_head_head, <- EH, <- (ih_entry s2), ih_head_eta.
    pose proof (SEQ_entryM s1 s2 SQ) as SE. unfold SEQ in SE. eapply SEQX_mono; [| exact SE].
    unfold chk_guard. cbn [ir_out ir_left InflatePad.padr irset_in irset_next]. rewrite Z.eqb_refl. cbn [negb].
    rewrite Bool.andb_false_r, Bool.orb_false_r. intros X. exact X.
  - apply hlenq_entry; [exact HL | exact EM].
Qed.

(** inflate_hm's header record is its loop's *)
Lemma inflate_hm_hd : forall iv {St} (hooks : zhooks St) s zc flush hd (g g' : St) x,
  inflateStateCheck s = false -> inflate_hm iv hooks s zc flush hd g = MRet (x, g') ->
  snd x = snd (snd (inf_loop_h iv flush (InflateHmBridge.went s zc, hd))).
Proof.
  intros iv St hooks s zc flush hd g g' x Hc E.
  rewrite (InflateHmBridge.inflate_hm_went iv hooks s zc flush hd Hc) in E.
  destruct (inf_loop_h iv flush (InflateHmBridge.went s zc, hd)) as [stop [w h]]. cbn [fst snd].
  destruct stop as [|rc]; cbv beta iota in E.
  - unfold sbind in E. destruct (inf_leave_h hooks flush w g) as [[r g1]|bs k|c|k]; cbn [mbind] in E; try discriminate E.
    unfold sret in E. cbn [fst snd] in E. injection E as <- _. reflexivity.
  - unfold sret in E. injection E as <- _. reflexivity.
Qed.

(** THE WRAPPER *)
Theorem hloop_model_j6u : forall flush (ist sT : inflate_state) (zc : ZCall) (hd : gz_header) (hp : Z),
  IDISP_HL ivar_16 flush ->
  InflateCarDef.CAR ist -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  SEQ ist sT -> hlenq ist sT -> is_head ist <> 0 -> hp <> 0 ->
  let r1 := inf_loop_h ivar_16 flush (W1M ist (icall_of_zcall zc), hd) in
  let r2 := inf_loop_h ivar_16 flush (InflatePHead.whd (wpad (W1M (iset_head sT 0) (icall_of_zcall zc))) hp, hd) in
  fst r1 = fst r2 /\ snd (snd r1) = snd (snd r2) /\
  (*                        , zlib 1.4 (as rt14's InflatePad.inf_loop_pad_ex): the exit records related with r1's
     total_in, except on the need-dictionary return, where 1.4's DICT arm moves it (inflate.c l.709-712) *)
  exists t, HWEQ (wpad (InflatePad.tin_set (fst (snd r1)) t), snd (snd r1)) (snd r2) /\
            (fst r1 <> SRet Z_NEED_DICT -> t = ic_total_in (w_c (fst (snd r1)))).
Proof.
  intros flush ist sT zc hd hp IDH CARi ZC N4 SQ HL H0 HP0. cbv zeta.
  destruct CARi as (U & WC & _ & _).
  set (c0 := icall_of_zcall zc).
  assert (UT : UIc (iset_head ist 0)) by exact U. assert (WT : WCL (iset_head ist 0)) by exact WC.
  pose proof (InfcCall.entryc (iset_head ist 0) zc UT ZC N4 WT) as PI. fold c0 in PI.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  assert (HZ : (hp =? 0) = (is_head ist =? 0)) by (rewrite (proj2 (Z.eqb_neq _ _) HP0), (proj2 (Z.eqb_neq _ _) H0); reflexivity).
  assert (R0 : RH (zlength (zc_input zc) + 4) (zc_avail_out zc) (arr_len (is_window (iset_head ist 0))) (zs_total_out (zc_strm zc))
                  (wpad (W1M ist c0), hd) (InflatePHead.whd (wpad (W1M (iset_head sT 0) c0)) hp, hd)).
  { unfold RH. cbn [fst snd]. split; [| split].
    - unfold HWEQ. cbn [fst snd]. split; [reflexivity|].
      rewrite whd_wpad, <- W1M_head, ih_head_head. exact (WEQh_W1M ist sT c0 hp SQ HL HZ).
    - rewrite InflatePad.wpad_eq. unfold W1M. cbn [w_s]. rewrite ih_entry. exact H0.
    - rewrite whd_wpad, <- W1M_head. exact PI. }
  pose proof (I_hloop ivar_16 flush _ _ _ _ HNI4 HNO eq_refl (IDH _ _ _ _) _ _ R0) as [EF HW].
  (* 1.4: the padded model run relates to r1 by InflateHPad.HPRes (no longer an equation) *)
  pose proof (InflateHPad.inf_loop_h_pad_gen ivar_16 flush (W1M ist c0) hd) as G.
  destruct (inf_loop_h ivar_16 flush (wpad (W1M ist c0), hd)) as [pst [pw ph]].
  destruct (inf_loop_h ivar_16 flush (W1M ist c0, hd)) as [st1 [w1 h1]].
  unfold InflateHPad.HPRes in G. cbn [fst snd] in EF, HW, G |- *.
  destruct G as (F & Hh & D). subst ph. first [rewrite F in EF | rewrite <- F in EF].
  split; [exact EF|]. split; [destruct HW as [Eg _]; symmetry; exact Eg|].
  destruct D as [E|[ND E]].
  - exists (ic_total_in (w_c w1)). rewrite InflatePad.tin_set_id. split; [| intros _; reflexivity].
    rewrite <- E. exact HW.
  - exists (ic_total_in (w_c pw)). split; [rewrite <- E; exact HW | intros H; contradiction].
Qed.
