(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms
  Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvC InfcDispatchMono InflatePadOblivInput.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition OUT {A} (w : iw) (x : ares A) : Prop :=
  match x with
  | ALeave w' => w' = w \/ ir_next (w_r w) < ir_next (w_r w')
  | ARun _ w' => ir_next (w_r w) < ir_next (w_r w')
  | ARet _ w' => ir_next (w_r w) < ir_next (w_r w')
  end.

Ltac kmm :=
  repeat first
    [ progress cbv zeta
    | apply InfcDispatchMono.kMm_bind; [| intros ?]
    | apply InfcDispatchMono.kMm_if
    | apply InfcDispatchMono.kMm_NEEDBITS_k | apply InfcDispatchMono.kMm_NEEDBITS | apply InfcDispatchMono.kMm_PULLBYTE
    | apply InfcDispatchMono.kMm_HOLD | apply InfcDispatchMono.kMm_BITS
    | apply InfcDispatchMono.kMm_us | apply InfcDispatchMono.kMm_gs | apply InfcDispatchMono.kMm_gr
    | apply InfcDispatchMono.kMm_aret | apply InfcDispatchMono.kMm_aleave | apply InfcDispatchMono.kMm_areturn
    | apply InfcDispatchMono.kMm_INITBITS | apply InfcDispatchMono.kMm_DROPBITS | apply InfcDispatchMono.kMm_BYTEBITS
    | apply InfcDispatchMono.kMm_set_mode | apply InfcDispatchMono.kMm_set_msg | apply InfcDispatchMono.kMm_go_bad
    | apply InfcDispatchMono.kMm_CRC2 | apply InfcDispatchMono.kMm_CRC4 | apply InfcDispatchMono.kMm_set_adler_check
    | progress unfold aux ].

 
Lemma needbits_pull_eq : forall {A} k n (K : unit -> AM A) w, ir_bits (w_r w) < n ->
  abind (NEEDBITS_k (S k) n) K w
  = match PULLBYTE w with ARun _ w1 => abind (NEEDBITS_k k n) K w1 | ALeave w1 => ALeave w1 | ARet rc w1 => ARet rc w1 end.
Proof.
  intros A k n K w B. cbn [NEEDBITS_k]. unfold abind, gr, aret. cbv beta iota.
  rewrite (proj2 (Z.ltb_lt _ _) B).
  destruct (PULLBYTE w) as [[] w1|w1|rc w1]; reflexivity.
Qed.

Lemma pull_k : forall {A} k n (K : unit -> AM A) w, ir_bits (w_r w) < n ->
  InfcDispatchMono.kMm (abind (NEEDBITS_k k n) K) -> OUT w (abind (NEEDBITS_k (S k) n) K w).
Proof.
  intros A k n K w B M. rewrite (needbits_pull_eq k n K w B).
  unfold PULLBYTE. cbv zeta. destruct (ir_have (w_r w) =? 0).
  - cbn [OUT]. left. reflexivity.
  - set (w1 := wset_r w _).
    pose proof (InfcDispatchMono.kMm_ares _ M (ir_next (w_r w1)) (Z.min (ic_next_in (w_c w1)) (ir_next (w_r w1))) w1
                  (Z.le_min_r _ _) (conj (Z.le_refl _) (Z.le_min_l _ _))) as Mo.
    assert (N1 : ir_next (w_r w1) = ir_next (w_r w) + 1) by reflexivity.
    destruct (abind (NEEDBITS_k k n) K w1) as [a w2|w2|rc w2]; cbn [InflatePadOblivInput.ares_w] in Mo;
      destruct Mo as [Mo _]; cbn [OUT]; [lia | right; lia | lia].
Qed.

Lemma bind_gs : forall {A B} (f : inflate_state -> A) (k : A -> AM B) w, abind (gs f) k w = k (f (w_s w)) w.
Proof. reflexivity. Qed.

Section Steps.
  Variables (iv : ivariant) (flush : Z).

  Lemma typedo_step : forall w, is_last (w_s w) = 0 -> ir_bits (w_r w) = 0 -> OUT w (arm_TYPEDO iv flush w).
  Proof using.
    intros w L B. unfold arm_TYPEDO. rewrite bind_gs. cbv beta.
    rewrite L. cbn [Z.eqb negb].
    unfold NEEDBITS. apply pull_k; [lia|]. kmm.
  Qed.

  Lemma type_step : forall w, is_last (w_s w) = 0 -> ir_bits (w_r w) = 0 -> OUT w (arm_TYPE iv flush w).
  Proof using.
    intros w L B. unfold arm_TYPE. destruct (_ && _).
    - cbn [OUT aleave]. left. reflexivity.
    - exact (typedo_step w L B).
  Qed.

   
  Lemma head_step : forall w, ir_bits (w_r w) = 0 ->
    (is_wrap (w_s w) = 0 /\ arm_HEAD iv w = ARun tt (wset_s w (iset_mode (w_s w) TYPEDO)))
    \/ OUT w (arm_HEAD iv w).
  Proof using.
    intros w B. unfold arm_HEAD. rewrite bind_gs. cbv beta.
    destruct (is_wrap (w_s w) =? 0) eqn:EW.
    - left. split; [apply Z.eqb_eq; exact EW | reflexivity].
    - right. unfold NEEDBITS. apply pull_k; [lia|]. kmm.
  Qed.
End Steps.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateGarb InfcLoop.

Definition Sst (n : Z) (w : iw) : Prop :=
  n <= ir_next (w_r w)
  /\ (is_mode (w_s w) = HEAD \/ is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO)
  /\ is_last (w_s w) = 0 /\ ir_bits (w_r w) = 0 /\ ir_ret (w_r w) = Z_OK.
Definition Kn (n : Z) (w : iw) : Prop := n < ir_next (w_r w) \/ Sst n w.
Definition Fn (n : Z) (w : iw) : Prop := n < ir_next (w_r w) \/ ir_ret (w_r w) <> Z_STREAM_END.

Lemma K_F : forall n w, Kn n w -> Fn n w.
Proof.
  intros n w [N | (_ & _ & _ & _ & R)]; [left; exact N | right; rewrite R; unfold Z_OK, Z_STREAM_END; discriminate].
Qed.

Lemma dispatch_HEAD : forall iv flush w, is_mode (w_s w) = HEAD -> dispatch iv flush w = arm_HEAD iv w.
Proof. intros iv flush w M. unfold dispatch. rewrite bind_gs. cbv beta. rewrite M. reflexivity. Qed.
Lemma dispatch_TYPE : forall iv flush w, is_mode (w_s w) = TYPE -> dispatch iv flush w = arm_TYPE iv flush w.
Proof. intros iv flush w M. unfold dispatch. rewrite bind_gs. cbv beta. rewrite M. reflexivity. Qed.
Lemma dispatch_TYPEDO : forall iv flush w, is_mode (w_s w) = TYPEDO -> dispatch iv flush w = arm_TYPEDO iv flush w.
Proof. intros iv flush w M. unfold dispatch. rewrite bind_gs. cbv beta. rewrite M. reflexivity. Qed.

Lemma OUT_K : forall {A} n w (x : ares A), Sst n w -> OUT w x ->
  match x with ARun _ w' => Kn n w' | ALeave w' => Fn n w' | ARet _ w' => Fn n w' end.
Proof.
  intros A n w x (N & _ & _ & _ & R) O. destruct x as [u w'|w'|rc w']; cbn [OUT] in O.
  - left. lia.
  - destruct O as [-> | O]; [right; rewrite R; unfold Z_OK, Z_STREAM_END; discriminate | left; lia].
  - left. lia.
Qed.

Lemma step_K : forall iv flush NI NO WN TOT0 n w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  InflateInvC.pinvc NI NO WN TOT0 w -> Kn n w ->
  match dispatch iv flush w with ARun _ w' => Kn n w' | ALeave w' => Fn n w' | ARet _ w' => Fn n w' end.
Proof.
  intros iv flush NI NO WN TOT0 n w NI32 NO32 PI [N | S].
  - pose proof (InfcDispatchMono.dispatch_next_mono iv flush NI NO WN TOT0 w NI32 NO32 PI) as Mo.
    destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [InflatePadOblivInput.ares_w] in Mo; left; lia.
  - pose proof S as (N & M & L & B & R).
    destruct M as [M|[M|M]].
    + rewrite (dispatch_HEAD iv flush w M). destruct (head_step iv w B) as [(EW & E) | O].
      * rewrite E. right. destruct w as [s c r]. cbn [w_s w_r wset_s] in *.
        split; [exact N|]. split; [right; right; reflexivity|]. split; [exact L|]. split; [exact B | exact R].
      * exact (OUT_K n w _ S O).
    + rewrite (dispatch_TYPE iv flush w M). exact (OUT_K n w _ S (type_step iv flush w L B)).
    + rewrite (dispatch_TYPEDO iv flush w M). exact (OUT_K n w _ S (typedo_step iv flush w L B)).
Qed.

Lemma iterK_K : forall iv flush NI NO WN TOT0 n, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  forall k w, InflateInvC.pinvc NI NO WN TOT0 w -> Kn n w ->
  match iterK_nat k (InflateGarb.gstep iv flush) w with inl w' => Fn n w' | inr (_, w') => Fn n w' end.
Proof.
  intros iv flush NI NO WN TOT0 n NI32 NO32 k. induction k as [|k IH]; intros w PI H; [exact (K_F n w H)|].
  rewrite InflateGarb.iterK_gstep_S.
  pose proof (step_K iv flush NI NO WN TOT0 n w NI32 NO32 PI H) as S.
  destruct (InfcLoop.dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
  destruct (dispatch iv flush w) as [u w'|w'|rc w']; [| exact S | exact S].
  cbn [InflateInvC.apostc] in A. destruct A as [PI' _]. exact (IH w' PI' S).
Qed.

Lemma loop_F : forall iv flush NI NO WN TOT0 n w, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  InflateInvC.pinvc NI NO WN TOT0 w -> Kn n w -> Fn n (snd (inf_loop iv flush w)).
Proof.
  intros iv flush NI NO WN TOT0 n w NI32 NO32 PI H. rewrite InflateGarb.inf_loop_iter.
  pose proof (iterK_K iv flush NI NO WN TOT0 n NI32 NO32 (Z.to_nat (InflateGarb.gfuel w)) w PI H) as R.
  destruct (iterK_nat _ _ w) as [w'|[st w']]; exact R.
Qed.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInv InfcCall InflatePad InflatePHead InflateInvApi
  InflateInvCall InflateInvW InflateHmBridge HarnessFacts InflateRc InflateStuck InflateCarDef InflateHead GzHeader
  InflateSync.

Lemma exit_end : forall iv s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> is_mode s = HEAD -> is_last s = 0 -> is_bits s = 0 ->
  let r := w_r (snd (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc))) in
  0 < ir_next r \/ ir_ret r <> Z_STREAM_END.
Proof.
  intros iv s zc U ZC N4 WC MH ML MB.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  assert (K0 : Kn 4 (InflateInvC.wpad (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))).
  { right. unfold Sst, InflateInvC.wpad, InflateInvApi.W1M. cbn. unfold InflateInvApi.s_entryM.
    destruct (is_mode (iset_head s 0) =? TYPE); cbn; rewrite ?MH, ?ML, ?MB.
    - split; [lia|]. split; [right; right; reflexivity|]. split; [first [exact ML | reflexivity]|]. split; [first [exact MB | reflexivity] | reflexivity].
    - split; [lia|]. split; [left; reflexivity|]. split; [first [exact ML | reflexivity]|]. split; [first [exact MB | reflexivity] | reflexivity]. }
  pose proof (loop_F iv Z_NO_FLUSH _ _ _ _ 4 _ HNI4 HNO PI K0) as X.
  destruct (InflatePad.inf_loop_pad_ex iv Z_NO_FLUSH (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))
    as (t & EP & _).
  rewrite EP in X. cbn [fst snd] in X.
  change (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))
    with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in X.
  rewrite InflatePHead.inf_loop_entry_head in X. cbn [fst snd] in X.
  change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc) in X.
  cbv zeta.
  destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
  cbn [fst snd w_r w_s w_c] in X |- *.
  unfold Fn, InflatePHead.whd in X. cbn [w_s w_c w_r] in X.
  rewrite !InflatePad.tin_set_eq in X. rewrite InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  cbn [ir_next ir_ret InflatePad.padr irset_in irset_next] in X.
  destruct X as [X|X]; [left; lia | right; exact X].
Qed.
 
Lemma exit_codes : forall iv s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s ->
  let r := inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc) in
  match fst r with SLeave => InflateRc.RL (ir_ret (w_r (snd r))) | SRet rc => InflateRc.RR rc end.
Proof.
  intros iv s zc U ZC N4 WC.
  pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
  assert (RB0 : InflateRc.RB (InflateInvC.wpad (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))).
  { left. reflexivity. }
  pose proof (InfcLoop.inf_loop_rcc iv Z_NO_FLUSH _ _ _ _ HNI4 HNO _ PI RB0) as X.
  destruct (InflatePad.inf_loop_pad_ex iv Z_NO_FLUSH (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc)))
    as (t & EP & _).
  rewrite EP in X. cbv zeta in X. cbn [fst snd] in X.
  change (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))
    with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in X.
  rewrite InflatePHead.inf_loop_entry_head in X. cbn [fst snd] in X.
  change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc) in X.
  cbv zeta.
  destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
  cbn [fst snd w_r w_s w_c] in X |- *.
  destruct stop as [|rc]; [| exact X].
  unfold InflateRc.retw, InflatePHead.whd in X. cbn [w_s w_c w_r] in X.
  rewrite !InflatePad.tin_set_eq in X. rewrite InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
  cbn [ir_ret InflatePad.padr irset_in irset_next] in X.
  exact X.
Qed.

 
Lemma inflate_p_end : forall iv ans s zc,
  InflateInvC.UIc (iset_head s 0) -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateInvW.WCL s -> is_mode s = HEAD -> is_last s = 0 -> is_bits s = 0 ->
  let z := snd (fst (HarnessFacts.inflate_p iv ans s zc Z_NO_FLUSH)) in
  zr_rc z = Z_STREAM_END -> 0 < zr_consumed z.
Proof.
  intros iv ans s zc U ZC N4 WC MH ML MB. cbv zeta.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold HarnessFacts.inflate_p. rewrite Hc. cbn. intros E. discriminate E.
  - pose proof (exit_end iv s zc U ZC N4 WC MH ML MB) as X. cbv zeta in X.
    pose proof (exit_codes iv s zc U ZC N4 WC) as XR. cbv zeta in XR.
    rewrite (InflateHmBridge.inflate_p_went iv ans s zc Z_NO_FLUSH Hc).
    destruct (inf_loop iv Z_NO_FLUSH (InflateHmBridge.went s zc)) as [stop [s' c' r']].
    cbn [fst snd w_r] in X, XR.
    destruct stop as [|rc]; cbn [fst snd].
    + unfold HarnessFacts.inf_leave_p. cbv zeta.
      match goal with |- context [let '(so, asked) := ?e in _] => destruct e as [[s''|] asked] end.
      * cbn [fst]. pose proof (InflateStuck.leave_tail_fields Z_NO_FLUSH s'' (w_c (RESTORE (mkW s' c' r')))
                                 (w_r (RESTORE (mkW s' c' r')))) as (RC & CO & OU).
        cbv zeta in RC, CO, OU. rewrite RC, CO. cbn [RESTORE w_c w_r w_s icset_next_out icset_avail_out icset_next_in
          icset_avail_in ic_next_in ic_next_out ic_outbuf ic_avail_in ic_avail_out iset_hold iset_bits].
        match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end.
        { intros E. unfold Z_BUF_ERROR, Z_STREAM_END in E. discriminate E. }
        { intros E. destruct X as [X|X]; [exact X | contradiction]. }
      * cbn. intros E. discriminate E.
    + unfold zret_of_icall. cbn [zr_rc]. intros E. unfold InflateRc.RR in XR.
      unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR, Z_STREAM_END in XR, E. lia.
Qed.



Theorem hm_end_consumed : forall {St} (hooks : zhooks St) s zc hd st x st',
  InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateCarDef.CAR s ->
  is_mode s = HEAD -> is_last s = 0 -> is_bits s = 0 ->
  InflateHead.inflate_hm ivar_16 hooks s zc Z_NO_FLUSH hd st = MRet (x, st') ->
  zr_rc (snd (fst x)) = Z_STREAM_END -> 0 < zr_consumed (snd (fst x)).
Proof.
  intros St hooks s zc hd st x st' ZC N4 C MH ML MB H E.
  pose proof C as (Uc & WC & _).
  destruct (InflateHmBridge.inflate_hm_bridge ivar_16 hooks s zc Z_NO_FLUSH hd st x st' Uc ZC N4 WC H)
    as [ans [B| Dn]].
  - destruct B as (_ & _ & _ & B4). rewrite B4 in E |- *.
    exact (inflate_p_end ivar_16 ans s zc Uc ZC N4 WC MH ML MB E).
  - exfalso. destruct Dn as (wh & wp & _ & _ & _ & EX & _). rewrite EX in E. cbn in E. discriminate E.
Qed.


 
Lemma reset_fields : forall iv s z, inflateStateCheck s = false ->
  is_mode (fst (fst (inflateReset iv s z))) = HEAD /\ is_last (fst (fst (inflateReset iv s z))) = 0
  /\ is_bits (fst (fst (inflateReset iv s z))) = 0.
Proof.
  intros iv s z Hc. unfold inflateReset. rewrite Hc. unfold inflateResetKeep.
  assert (C0 : inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) = false) by exact Hc.
  rewrite C0. unfold auxp. destruct (iv_aux iv); cbn; repeat split; try reflexivity.
Qed.

Lemma reset_eq : forall iv s z s' z' r, inflateStateCheck s = false -> inflateReset iv s z = (s', z', r) ->
  is_mode s' = HEAD /\ is_last s' = 0 /\ is_bits s' = 0.
Proof.
  intros iv s z s' z' r Hc E. pose proof (reset_fields iv s z Hc) as RF. rewrite E in RF. exact RF.
Qed.



Lemma resetH_fresh : forall {St} (hooks : zhooks St) s z g s' z' r g',
  inflateStateCheck s = false ->
  InflateSync.inflateResetH_m hooks s z g = MRet ((s', z', r), g') ->
  is_mode s' = HEAD /\ is_last s' = 0 /\ is_bits s' = 0.
Proof.
  intros St hooks s z g s' z' r g' Hc E.
  unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH in E. rewrite Hc in E.
  unfold ZIface.sbind, ZIface.sret in E. cbv beta in E.
  destruct (negb (is_wbits s =? is_reqbits s)).
  - destruct (is_window_blk s) as [b|].
    + destruct (zfree hooks b g) as [[u g1]|bs k|code|k]; cbn [mbind] in E; try discriminate E.
      injection E as E1 _. eapply reset_eq; [| exact E1]; exact Hc.
    + cbn [mbind] in E. injection E as E1 _. eapply reset_eq; [| exact E1]; exact Hc.
  - cbn [mbind] in E. injection E as E1 _. eapply reset_eq; [| exact E1]; exact Hc.
Qed.

 
Lemma car_check : forall s, InflateCarDef.CAR s -> inflateStateCheck s = false.
Proof.
  intros s C. destruct C as ((CR & _) & _). destruct CR as (SR & _). destruct SR as (HM & _).
  cbn [is_mode iset_head] in HM. unfold inflateStateCheck. apply Bool.orb_false_iff.
  split; apply Z.ltb_ge; lia.
Qed.
